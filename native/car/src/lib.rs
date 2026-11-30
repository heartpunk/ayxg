use futures::{executor::block_on, io::AllowStdIo, StreamExt};
use rs_car::CarReader;
mod dag_cbor;
use std::{
    ffi::c_void,
    fs::File,
    io::{self, BufReader, Read},
    panic::catch_unwind,
    slice, str,
    sync::atomic::{AtomicU64, Ordering},
};

type Root = extern "C" fn(*mut c_void, *const u8, usize) -> bool;
type Block = extern "C" fn(*mut c_void, *const u8, usize, *const u8, usize) -> bool;
type Error = extern "C" fn(*mut c_void, *const u8, usize);

struct CountedReader<'a, R> {
    inner: R,
    bytes: &'a AtomicU64,
}

impl<R: Read> Read for CountedReader<'_, R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.inner.read(buf)?;
        self.bytes.fetch_add(n as u64, Ordering::Relaxed);
        Ok(n)
    }
}

/// Calls the Lean adapter synchronously, on its calling thread. All slices are
/// borrowed only for the duration of a callback. A false result propagates the
/// callback's own IO error, which is already stored by the adapter.
#[no_mangle]
pub unsafe extern "C" fn ayxg_rs_car_fold(
    path: *const u8,
    path_len: usize,
    state: *mut c_void,
    on_root: Root,
    on_block: Block,
    on_error: Error,
) {
    let result = catch_unwind(|| -> Result<(), Box<dyn std::error::Error>> {
        let path = str::from_utf8(slice::from_raw_parts(path, path_len))?;
        let consumed = AtomicU64::new(0);
        let mut file = AllowStdIo::new(CountedReader {
            inner: BufReader::new(File::open(path)?),
            bytes: &consumed,
        });
        block_on(async {
            let mut reader = CarReader::new(&mut file, true).await?;
            for root in &reader.header.roots {
                let cid = root.to_bytes();
                if !on_root(state, cid.as_ptr(), cid.len()) {
                    return Ok(());
                }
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
                let cid = cid.to_bytes();
                if !on_block(
                    state,
                    cid.as_ptr(),
                    cid.len(),
                    payload.as_ptr(),
                    payload.len(),
                ) {
                    break;
                }
            }
            Ok(())
        })
    });
    let message = match result {
        Ok(Ok(())) => return,
        Ok(Err(err)) => err.to_string(),
        Err(_) => "CAR reader panicked".to_string(),
    };
    on_error(state, message.as_ptr(), message.len());
}
