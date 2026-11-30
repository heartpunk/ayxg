use crate::{ayxg_lean_error, ayxg_lean_ok, lean_bytes, lean_string, Obj};
use ipld_core::ipld::Ipld;
use std::{io, panic::catch_unwind, slice};

extern "C" {
    fn ayxg_ipld_null(dummy: u8) -> Obj;
    fn ayxg_ipld_bool(b: u8) -> Obj;
    fn ayxg_ipld_int(negative: u8, magnitude_minus_one_if_negative: u64) -> Obj;
    fn ayxg_ipld_float(bits: u64) -> Obj;
    fn ayxg_ipld_bytes(bytes: Obj) -> Obj;
    fn ayxg_ipld_text(text: Obj) -> Obj;
    fn ayxg_ipld_link(bytes: Obj) -> Obj;
    fn ayxg_ipld_field(key: Obj, value: Obj) -> Obj;
    fn ayxg_ipld_array(elems: Obj) -> Obj;
    fn ayxg_ipld_map(fields: Obj) -> Obj;
    fn ayxg_lean_empty_array(capacity: usize) -> Obj;
    fn lean_array_push(array: Obj, item: Obj) -> Obj;
}

// Every constructor or push consumes its owned object arguments. Pointers into
// Rust buffers are copied by the Lean adapter before their owners are dropped.
unsafe fn to_lean(node: Ipld) -> Obj {
    match node {
        Ipld::Null => ayxg_ipld_null(0),
        Ipld::Bool(b) => ayxg_ipld_bool(b.into()),
        // DAG-CBOR represents negative integers as -1 minus an unsigned u64.
        Ipld::Integer(n) if n < 0 => ayxg_ipld_int(1, (-1 - n) as u64),
        Ipld::Integer(n) => ayxg_ipld_int(0, n as u64),
        Ipld::Float(x) => ayxg_ipld_float(x.to_bits()),
        Ipld::Bytes(b) => ayxg_ipld_bytes(lean_bytes(&b)),
        Ipld::String(s) => ayxg_ipld_text(lean_string(&s)),
        Ipld::Link(cid) => {
            let b = cid.to_bytes();
            ayxg_ipld_link(lean_bytes(&b))
        }
        Ipld::List(items) => {
            let mut out = ayxg_lean_empty_array(items.len());
            for item in items {
                out = lean_array_push(out, to_lean(item));
            }
            ayxg_ipld_array(out)
        }
        Ipld::Map(fields) => {
            let mut out = ayxg_lean_empty_array(fields.len());
            for (key, item) in fields {
                let key = lean_string(&key);
                out = lean_array_push(out, ayxg_ipld_field(key, to_lean(item)));
            }
            ayxg_ipld_map(out)
        }
    }
}

struct MatchInput<'a>(&'a [u8]);

impl io::Write for MatchInput<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let remaining = self.0.strip_prefix(bytes);
        self.0 = remaining.ok_or(io::ErrorKind::InvalidData)?;
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn decode_canonical(input: &[u8]) -> Result<Ipld, String> {
    let node = serde_ipld_dagcbor::from_slice(input).map_err(|err| err.to_string())?;
    // The decoder accepts some noncanonical spellings, including short floats.
    // Compare the canonical encoding to the input as it is written.
    let mut matched = MatchInput(input);
    if serde_ipld_dagcbor::to_writer(&mut matched, &node).is_err() || !matched.0.is_empty() {
        return Err("noncanonical DAG-CBOR".to_string());
    }
    Ok(node)
}

#[no_mangle]
pub unsafe extern "C" fn ayxg_rs_decode_dag_cbor(data: *const u8, len: usize) -> Obj {
    let result = catch_unwind(|| {
        decode_canonical(slice::from_raw_parts(data, len)).map(|node| ayxg_lean_ok(to_lean(node)))
    });
    let message = match result {
        Ok(Ok(obj)) => return obj,
        Ok(Err(message)) => message,
        Err(_) => "DAG-CBOR decoder panicked".to_string(),
    };
    ayxg_lean_error(lean_string(&message))
}
