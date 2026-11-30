#include <lean/lean.h>
#include <string.h>

extern lean_obj_res ayxg_rs_car_fold(const uint8_t *, size_t, lean_obj_arg, b_lean_obj_arg, b_lean_obj_arg);
extern lean_obj_res ayxg_rs_decode_dag_cbor(const uint8_t *, size_t);
extern bool ayxg_rs_cid_is_canonical(const uint8_t *, size_t);
extern uint8_t ayxg_rs_verify_block(const uint8_t *, size_t, const uint8_t *, size_t);
extern lean_obj_res ayxg_rs_dag_cbor_cid(const uint8_t *, size_t);

LEAN_EXPORT lean_obj_res ayxg_car_fold(b_lean_obj_arg path, lean_obj_arg initial,
                                      b_lean_obj_arg root, b_lean_obj_arg block) {
    return ayxg_rs_car_fold((const uint8_t *)lean_string_cstr(path), lean_string_size(path) - 1,
                            initial, root, block);
}

LEAN_EXPORT lean_obj_res ayxg_car_decode_dag_cbor(b_lean_obj_arg bytes) {
    return ayxg_rs_decode_dag_cbor(lean_sarray_cptr(bytes), lean_sarray_size(bytes));
}

LEAN_EXPORT uint8_t ayxg_car_cid_is_canonical(b_lean_obj_arg cid) {
    return ayxg_rs_cid_is_canonical(lean_sarray_cptr(cid), lean_sarray_size(cid));
}

LEAN_EXPORT uint8_t ayxg_car_verify_block(b_lean_obj_arg cid, b_lean_obj_arg payload) {
    return ayxg_rs_verify_block(lean_sarray_cptr(cid), lean_sarray_size(cid),
                                lean_sarray_cptr(payload), lean_sarray_size(payload));
}

LEAN_EXPORT lean_obj_res ayxg_car_dag_cbor_cid(b_lean_obj_arg payload) {
    return ayxg_rs_dag_cbor_cid(lean_sarray_cptr(payload), lean_sarray_size(payload));
}

/* Boxed IO closures take a world argument. lean_apply consumes the closure
   reference and the owned arguments. */
lean_obj_res ayxg_lean_call_root(b_lean_obj_arg root, lean_obj_arg acc, lean_obj_arg cid) {
    lean_inc(root);
    return lean_apply_3(root, acc, cid, lean_io_mk_world());
}

lean_obj_res ayxg_lean_call_block(b_lean_obj_arg block, lean_obj_arg acc,
                                 lean_obj_arg cid, lean_obj_arg payload) {
    lean_inc(block);
    return lean_apply_4(block, acc, cid, payload, lean_io_mk_world());
}

lean_obj_res ayxg_lean_bytes(const uint8_t *src, size_t len) {
    lean_obj_res result = lean_alloc_sarray(1, len, len);
    if (len) memcpy(lean_sarray_cptr(result), src, len);
    return result;
}

lean_obj_res ayxg_lean_empty_array(size_t n) { return lean_alloc_array(0, n); }
lean_obj_res ayxg_lean_ok(lean_obj_arg v) { return lean_io_result_mk_ok(v); }
lean_obj_res ayxg_lean_error(lean_obj_arg msg) { return lean_io_result_mk_error(lean_mk_io_user_error(msg)); }

void ayxg_lean_drop(lean_obj_arg v) { lean_dec(v); }
bool ayxg_lean_failed(b_lean_obj_arg r) { return lean_io_result_is_error(r); }
lean_obj_res ayxg_lean_take_ok(lean_obj_arg r) { return lean_io_result_take_value(r); }
