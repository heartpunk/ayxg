use futures::{executor::block_on, io::AllowStdIo, StreamExt};
use ipld_core::cid::multihash::Multihash;
use rs_car::{CarReader, Cid};
use sha2::{Digest, Sha256};
mod dag_cbor;
use std::{
    ffi::{c_char, c_void},
    fs::File,
    io::{self, BufReader, Read},
    mem::ManuallyDrop,
    panic::catch_unwind,
    slice, str,
    sync::atomic::{AtomicU64, Ordering},
};

type Obj = *mut c_void;

extern "C" {
    fn lean_mk_string_from_bytes(data: *const c_char, len: usize) -> Obj;
    fn ayxg_lean_bytes(data: *const u8, len: usize) -> Obj;
    fn ayxg_lean_ok(value: Obj) -> Obj;
    fn ayxg_lean_drop(value: Obj);
    fn ayxg_lean_failed(result: Obj) -> bool;
    fn ayxg_lean_take_ok(result: Obj) -> Obj;
    fn ayxg_lean_error(message: Obj) -> Obj;
    fn ayxg_lean_call_root(root: Obj, acc: Obj, cid: Obj) -> Obj;
    fn ayxg_lean_call_block(block: Obj, acc: Obj, cid: Obj, payload: Obj) -> Obj;
}

unsafe fn lean_string(value: &str) -> Obj {
    lean_mk_string_from_bytes(value.as_ptr().cast(), value.len())
}

unsafe fn lean_bytes(value: &[u8]) -> Obj {
    ayxg_lean_bytes(value.as_ptr(), value.len())
}

// The reader owns exactly one accumulator between calls. Rust drops it on
// file/verification errors or unwind; passing it to Lean transfers ownership.
struct Accumulator(Obj);

impl Accumulator {
    fn into_lean(self) -> Obj {
        ManuallyDrop::new(self).0
    }
}

impl Drop for Accumulator {
    fn drop(&mut self) {
        unsafe { ayxg_lean_drop(self.0) }
    }
}

struct CountedReader<'a, R> {
    inner: R,
    bytes: &'a AtomicU64,
}

const SHA2_256: u64 = 0x12;
const BLAKE2B_256: u64 = 0xb220;
const DAG_CBOR: u64 = 0x71;

fn canonical_cid(bytes: &[u8]) -> Option<Cid> {
    let cid = Cid::try_from(bytes).ok()?;
    // Cid::try_from accepts bytes following the CID.
    (cid.to_bytes() == bytes).then_some(cid)
}

#[no_mangle]
unsafe extern "C" fn ayxg_rs_cid_is_canonical(data: *const u8, len: usize) -> bool {
    canonical_cid(slice::from_raw_parts(data, len)).is_some()
}

#[no_mangle]
unsafe extern "C" fn ayxg_rs_verify_block(
    cid: *const u8,
    cid_len: usize,
    data: *const u8,
    len: usize,
) -> u8 {
    let Some(cid) = canonical_cid(slice::from_raw_parts(cid, cid_len)) else {
        return 1;
    };
    let payload = slice::from_raw_parts(data, len);
    let expected = cid.hash().digest();
    // Match the algorithms accepted by the pinned rs-car reader.
    let matches = match cid.hash().code() {
        0 => payload == expected,
        SHA2_256 => Sha256::digest(payload).as_slice() == expected,
        BLAKE2B_256 => {
            blake2b_simd::Params::new()
                .hash_length(32)
                .hash(payload)
                .as_bytes()
                == expected
        }
        _ => return 2,
    };
    if matches {
        0
    } else {
        3
    }
}

#[no_mangle]
unsafe extern "C" fn ayxg_rs_dag_cbor_cid(data: *const u8, len: usize) -> Obj {
    let digest = Sha256::digest(slice::from_raw_parts(data, len));
    let hash = Multihash::wrap(SHA2_256, &digest).expect("SHA-256 fills 32 bytes");
    let cid = Cid::new_v1(DAG_CBOR, hash);
    ayxg_lean_ok(lean_bytes(&cid.to_bytes()))
}

impl<R: Read> Read for CountedReader<'_, R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.inner.read(buf)?;
        self.bytes.fetch_add(n as u64, Ordering::Relaxed);
        Ok(n)
    }
}

/// Run the fold synchronously on the Lean caller's thread.
///
/// # Safety
/// `path` must point to `path_len` readable bytes, and the callbacks must be
/// borrowed Lean closures valid for the call. `initial` transfers one owned
/// Lean reference to the fold. The returned Lean IO result is owned.
#[no_mangle]
pub unsafe extern "C" fn ayxg_rs_car_fold(
    path: *const u8,
    path_len: usize,
    initial: Obj,
    root_callback: Obj,
    block_callback: Obj,
) -> Obj {
    let result = catch_unwind(|| -> Result<Obj, Box<dyn std::error::Error>> {
        let mut acc = Accumulator(initial);
        let path = str::from_utf8(slice::from_raw_parts(path, path_len))?;
        let consumed = AtomicU64::new(0);
        let mut file = AllowStdIo::new(CountedReader {
            inner: BufReader::new(File::open(path)?),
            bytes: &consumed,
        });
        block_on(async {
            let mut reader = CarReader::new(&mut file, true).await?;
            for root in &reader.header.roots {
                let cid = lean_bytes(&root.to_bytes());
                let result = ayxg_lean_call_root(root_callback, acc.into_lean(), cid);
                if ayxg_lean_failed(result) {
                    return Ok(result);
                }
                acc = Accumulator(ayxg_lean_take_ok(result));
            }
            loop {
                let before = consumed.load(Ordering::Relaxed);
                let Some(item) = reader.next().await else {
                    // rs-car 0.5 reports both a clean v1 EOF and a partially
                    // read final length as end-of-stream. Only the former is
                    // a valid end of a CAR. Count above the buffering layer.
                    if consumed.load(Ordering::Relaxed) != before {
                        return Err(io::Error::new(
                            io::ErrorKind::UnexpectedEof,
                            "truncated final CAR section length",
                        )
                        .into());
                    }
                    break;
                };
                let (cid, payload) = item?;
                let cid = lean_bytes(&cid.to_bytes());
                let data = lean_bytes(&payload);
                let result = ayxg_lean_call_block(block_callback, acc.into_lean(), cid, data);
                if ayxg_lean_failed(result) {
                    return Ok(result);
                }
                acc = Accumulator(ayxg_lean_take_ok(result));
            }
            Ok(ayxg_lean_ok(acc.into_lean()))
        })
    });
    let message = match result {
        Ok(Ok(result)) => return result,
        Ok(Err(err)) => err.to_string(),
        Err(_) => "CAR reader panicked".to_string(),
    };
    ayxg_lean_error(lean_string(&message))
}
