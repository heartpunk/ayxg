use ipld_core::ipld::Ipld;
use std::{ffi::c_void, panic::catch_unwind, slice};

type Obj = *mut c_void;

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
    fn ayxg_lean_array_push(array: Obj, item: Obj) -> Obj;
    fn ayxg_lean_bytes(data: *const u8, len: usize) -> Obj;
    fn ayxg_lean_string(data: *const u8, len: usize) -> Obj;
    fn ayxg_lean_ok(value: Obj) -> Obj;
    fn ayxg_lean_error(msg: *const u8, len: usize) -> Obj;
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
        Ipld::Bytes(b) => ayxg_ipld_bytes(ayxg_lean_bytes(b.as_ptr(), b.len())),
        Ipld::String(s) => ayxg_ipld_text(ayxg_lean_string(s.as_ptr(), s.len())),
        Ipld::Link(cid) => {
            let b = cid.to_bytes();
            ayxg_ipld_link(ayxg_lean_bytes(b.as_ptr(), b.len()))
        }
        Ipld::List(items) => {
            let mut out = ayxg_lean_empty_array(items.len());
            for item in items {
                out = ayxg_lean_array_push(out, to_lean(item));
            }
            ayxg_ipld_array(out)
        }
        Ipld::Map(fields) => {
            let mut out = ayxg_lean_empty_array(fields.len());
            for (key, item) in fields {
                let key = ayxg_lean_string(key.as_ptr(), key.len());
                out = ayxg_lean_array_push(out, ayxg_ipld_field(key, to_lean(item)));
            }
            ayxg_ipld_map(out)
        }
    }
}

#[no_mangle]
pub unsafe extern "C" fn ayxg_rs_decode_dag_cbor(data: *const u8, len: usize) -> Obj {
    let result = catch_unwind(|| {
        serde_ipld_dagcbor::from_slice::<Ipld>(slice::from_raw_parts(data, len))
            .map(|node| ayxg_lean_ok(to_lean(node)))
    });
    let message = match result {
        Ok(Ok(obj)) => return obj,
        Ok(Err(e)) => e.to_string(),
        Err(_) => "DAG-CBOR decoder panicked".to_string(),
    };
    ayxg_lean_error(message.as_ptr(), message.len())
}
