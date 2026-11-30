#include <lean/lean.h>
#include <string.h>

typedef struct {
    lean_object *acc;
    lean_object *on_root;
    lean_object *on_block;
    lean_object *failed;
} fold_state;

extern void ayxg_rs_car_fold(const uint8_t *, size_t, void *,
    bool (*)(void *, const uint8_t *, size_t),
    bool (*)(void *, const uint8_t *, size_t, const uint8_t *, size_t),
    void (*)(void *, const uint8_t *, size_t));

lean_object *ayxg_lean_bytes(const uint8_t *src, size_t len) {
    lean_object *result = lean_alloc_sarray(1, len, len);
    if (len) memcpy(lean_sarray_cptr(result), src, len);
    return result;
}

lean_object *ayxg_lean_empty_array(size_t n) { return lean_alloc_array(0, n); }
lean_object *ayxg_lean_array_push(lean_obj_arg a, lean_obj_arg v) { return lean_array_push(a, v); }
lean_object *ayxg_lean_string(const uint8_t *s, size_t n) {
    return lean_mk_string_from_bytes((const char *)s, n);
}
lean_object *ayxg_lean_ok(lean_obj_arg v) { return lean_io_result_mk_ok(v); }
lean_object *ayxg_lean_error(const uint8_t *s, size_t n) {
    return lean_io_result_mk_error(lean_mk_io_user_error(ayxg_lean_string(s, n)));
}

extern lean_object *ayxg_rs_decode_dag_cbor(const uint8_t *, size_t);
LEAN_EXPORT lean_obj_res ayxg_car_decode_dag_cbor(b_lean_obj_arg bytes) {
    return ayxg_rs_decode_dag_cbor(lean_sarray_cptr(bytes), lean_sarray_size(bytes));
}

static bool accept_result(fold_state *s, lean_object *result) {
    if (lean_io_result_is_error(result)) {
        s->failed = result;
        return false;
    }
    s->acc = lean_io_result_take_value(result);
    return true;
}

static bool root(void *ctx, const uint8_t *cid, size_t len) {
    fold_state *s = ctx;
    lean_inc(s->on_root);
    lean_object *acc = s->acc;
    s->acc = NULL;
    // Boxed Lean IO closures take the world argument even when direct calls
    // to their compiled implementations erase it.
    return accept_result(s, lean_apply_3(s->on_root, acc, ayxg_lean_bytes(cid, len),
                                         lean_io_mk_world()));
}

static bool block(void *ctx, const uint8_t *cid, size_t clen,
                  const uint8_t *payload, size_t plen) {
    fold_state *s = ctx;
    lean_inc(s->on_block);
    lean_object *acc = s->acc;
    s->acc = NULL;
    return accept_result(s, lean_apply_4(s->on_block, acc, ayxg_lean_bytes(cid, clen),
                                         ayxg_lean_bytes(payload, plen), lean_io_mk_world()));
}

static void fail(void *ctx, const uint8_t *msg, size_t len) {
    fold_state *s = ctx;
    if (s->acc) lean_dec(s->acc);
    s->acc = NULL;
    s->failed = lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string_from_bytes((const char *)msg, len)));
}

LEAN_EXPORT lean_obj_res ayxg_car_fold(b_lean_obj_arg path, lean_obj_arg initial,
                                       b_lean_obj_arg on_root, b_lean_obj_arg on_block) {
    fold_state state = {initial, on_root, on_block, NULL};
    ayxg_rs_car_fold((const uint8_t *)lean_string_cstr(path), lean_string_size(path) - 1,
                     &state, root, block, fail);
    return state.failed ? state.failed : lean_io_result_mk_ok(state.acc);
}
