/*
 * Zero-dependency static C99 runtime shim & 8-suite benchmark driver for
 * pre-validated pure-bytecode `Pack64VM` programs (`.p64`).
 *
 * Links directly with unmodified Lean-generated `Pack64VM.o`, `Pack64VMStep.o`,
 * `CallBank.o`, `VMStep.o`, `VM.o`, `VMTypes.o`, `LimbKernel.o`, `Frame.o`,
 * `Mem.o`, `ByteArrayLE.o`, `Descr.o`, `Word.o`, `Instr.o`, and `FiPack64Loader.o`
 * on BOTH `x86_64` and `aarch64` with `-static` (zero `libLean` / `libuv` / `libc++`
 * / `libgmp` dynamic or static toolchain dependencies).
 *
 * Every C0 suite (`Collatz`, `LRAT`, `UnionFind`, `BigNum`, `Arisca`, `Bitblast`,
 * `Cec`, `Kissat`) executes 100% pure `Pack64` bytecode loaded at runtime from
 * `bytecode/<suite>.p64` using the exact same VM binary.
 */
#define _POSIX_C_SOURCE 200809L
#include <lean/lean.h>
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ========================================================================= *
 * 1. Minimal Single-Threaded Lean 4 C Runtime Shim (`<lean/lean.h>`)
 * ========================================================================= */

#if defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__) && (__BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__)
#  error "fi_pack64_rt.c requires a little-endian host"
#endif

typedef struct {
  lean_object m_header;
  unsigned __int128 m_val;
} fi_mpz_object;

typedef struct {
  lean_object m_header;
  size_t m_size;
  size_t m_capacity;
  uint8_t m_data[8];
} fi_empty_sarray_t;

static fi_empty_sarray_t g_empty_ba_storage = {
  .m_header = { .m_rc = 0, .m_cs_sz = 0, .m_other = 1, .m_tag = LeanScalarArray },
  .m_size = 0,
  .m_capacity = 0,
  .m_data = { 0 }
};

LEAN_EXPORT lean_object *l_ByteArray_empty = (lean_object *)&g_empty_ba_storage;
LEAN_EXPORT lean_object *l_System_Platform_numBits = (lean_object *)(((size_t)64u << 1) | 1u);
extern lean_object *lp_LeanQbe_LeanQbe_T_FastInterp_Frame_regsZeros;

static void fi_oom(void) __attribute__((noreturn));
static void fi_oom(void) {
  fputs("FATAL: fi_pack64_rt out of memory\n", stderr);
  abort();
}

#define FI_SMALL_MAX_SZ 64u
#define FI_SMALL_BINS   (FI_SMALL_MAX_SZ / 8u)

static void *g_fi_small_free[FI_SMALL_BINS];

static __attribute__((noinline)) lean_object *fi_alloc_small_refill(unsigned bin, size_t asz) {
  size_t stride = (asz + 15u) & ~(size_t)15u;
  const size_t batch = 64u;
  uint8_t *blk = (uint8_t *)malloc(batch * stride);
  if (!blk) fi_oom();
  void *head = NULL;
  for (size_t i = batch - 1u; i >= 1u; i--) {
    void *cell = blk + i * stride;
    *(void **)cell = head;
    head = cell;
  }
  g_fi_small_free[bin] = head;
  lean_object *o = (lean_object *)blk;
  o->m_cs_sz = (uint16_t)asz;
  return o;
}

static inline void fi_free_obj(lean_object *o) {
  unsigned csz = o->m_cs_sz;
  if (LEAN_LIKELY(csz != 0u && csz <= FI_SMALL_MAX_SZ && (csz & 7u) == 0u)) {
    unsigned bin = (csz >> 3) - 1u;
    *(void **)o = g_fi_small_free[bin];
    g_fi_small_free[bin] = o;
    return;
  }
  free(o);
}

mi_decl_nodiscard mi_decl_export mi_decl_restrict void *mi_malloc(size_t size) mi_attr_noexcept {
  size_t n = size < sizeof(lean_object) ? sizeof(lean_object) : size;
  void *p = malloc(n);
  if (!p) fi_oom();
  ((lean_object *)p)->m_cs_sz = 0u;
  return p;
}

mi_decl_export void mi_free(void *p) mi_attr_noexcept {
  if (p) fi_free_obj((lean_object *)p);
}

LEAN_EXPORT LEAN_ATTR_MALLOC lean_object *lean_alloc_small_object_core(unsigned sz) {
  size_t asz = ((size_t)sz + 7u) & ~(size_t)7u;
  if (asz == 0u) asz = 8u;
  if (LEAN_LIKELY(asz <= FI_SMALL_MAX_SZ)) {
    unsigned bin = (unsigned)(asz >> 3) - 1u;
    void *head = g_fi_small_free[bin];
    if (LEAN_LIKELY(head != NULL)) {
      g_fi_small_free[bin] = *(void **)head;
      lean_object *o = (lean_object *)head;
      o->m_cs_sz = (uint16_t)asz;
      return o;
    }
    return fi_alloc_small_refill(bin, asz);
  }
  lean_object *o = (lean_object *)malloc(asz);
  if (!o) fi_oom();
  o->m_cs_sz = (uint16_t)(asz <= 0xffffu ? asz : 0xffffu);
  return o;
}

LEAN_EXPORT lean_object *lean_alloc_object(size_t sz) {
  size_t n = sz < sizeof(lean_object) ? sizeof(lean_object) : sz;
  lean_object *o = (lean_object *)malloc(n);
  if (!o) fi_oom();
  o->m_cs_sz = 0u;
  return o;
}

LEAN_EXPORT void lean_free_object(lean_object *o) {
  fi_free_obj(o);
}

LEAN_EXPORT void lean_inc_ref_huge_n(lean_object *o, size_t n) {
  if (!lean_is_scalar(o) && o->m_rc > 0) {
    uint64_t cur = (uint64_t)(unsigned int)o->m_rc;
    uint64_t lim = 0x7fffffffULL;
    o->m_rc = (n > (size_t)(lim - cur)) ? 0 : (int)(cur + (uint64_t)n);
  }
}

LEAN_EXPORT void lean_mark_persistent(lean_object *o) {
  if (lean_is_scalar(o) || o->m_rc == 0) return;
  o->m_rc = 0;
  uint8_t tag = o->m_tag;
  if (tag <= LeanMaxCtorTag) {
    unsigned n = o->m_other;
    lean_object **objs = lean_ctor_obj_cptr(o);
    for (unsigned i = 0; i < n; i++) lean_mark_persistent(objs[i]);
  } else if (tag == LeanArray) {
    lean_array_object *a = lean_to_array(o);
    for (size_t i = 0; i < a->m_size; i++) lean_mark_persistent(a->m_data[i]);
  } else if (tag == LeanClosure) {
    unsigned n = lean_closure_num_fixed(o);
    lean_object **objs = lean_closure_arg_cptr(o);
    for (unsigned i = 0; i < n; i++) lean_mark_persistent(objs[i]);
  }
}

LEAN_EXPORT void lean_dec_ref_cold(lean_object *o) {
  while (!lean_is_scalar(o)) {
    int rc = o->m_rc;
    if (rc <= 0) return;
    if (rc > 1) {
      o->m_rc = rc - 1;
      return;
    }
    uint8_t tag = o->m_tag;
    if (tag <= LeanMaxCtorTag) {
      unsigned n = o->m_other;
      lean_object **objs = lean_ctor_obj_cptr(o);
      if (n == 0u) {
        fi_free_obj(o);
        return;
      }
      for (unsigned i = 0; i + 1u < n; i++) {
        lean_dec(objs[i]);
      }
      lean_object *tail = objs[n - 1u];
      fi_free_obj(o);
      o = tail;
    } else if (tag == LeanClosure) {
      unsigned n = lean_closure_num_fixed(o);
      lean_object **objs = lean_closure_arg_cptr(o);
      if (n == 0u) {
        fi_free_obj(o);
        return;
      }
      for (unsigned i = 0; i + 1u < n; i++) {
        lean_dec(objs[i]);
      }
      lean_object *tail = objs[n - 1u];
      fi_free_obj(o);
      o = tail;
    } else if (tag == LeanArray) {
      lean_array_object *a = lean_to_array(o);
      for (size_t i = 0; i < a->m_size; i++) {
        lean_dec(a->m_data[i]);
      }
      fi_free_obj(o);
      return;
    } else {
      fi_free_obj(o);
      return;
    }
  }
}

LEAN_EXPORT lean_object *lean_obj_once_cold(
    lean_object **loc, lean_once_cell_t *tok, lean_object *(*init)(void)) {
  if (tok->state != 1) {
    lean_object *v = init();
    lean_mark_persistent(v);
    *loc = v;
    tok->state = 1;
  }
  return *loc;
}

LEAN_EXPORT uint8_t lean_uint8_once_cold(
    uint8_t *loc, lean_once_cell_t *tok, uint8_t (*init)(void)) {
  if (tok->state != 1) {
    *loc = init();
    tok->state = 1;
  }
  return *loc;
}

LEAN_EXPORT uint16_t lean_uint16_once_cold(
    uint16_t *loc, lean_once_cell_t *tok, uint16_t (*init)(void)) {
  if (tok->state != 1) {
    *loc = init();
    tok->state = 1;
  }
  return *loc;
}

LEAN_EXPORT uint32_t lean_uint32_once_cold(
    uint32_t *loc, lean_once_cell_t *tok, uint32_t (*init)(void)) {
  if (tok->state != 1) {
    *loc = init();
    tok->state = 1;
  }
  return *loc;
}

LEAN_EXPORT uint64_t lean_uint64_once_cold(
    uint64_t *loc, lean_once_cell_t *tok, uint64_t (*init)(void)) {
  if (tok->state != 1) {
    *loc = init();
    tok->state = 1;
  }
  return *loc;
}

LEAN_EXPORT size_t lean_usize_once_cold(
    size_t *loc, lean_once_cell_t *tok, size_t (*init)(void)) {
  if (tok->state != 1) {
    *loc = init();
    tok->state = 1;
  }
  return *loc;
}

LEAN_EXPORT void lean_initialize_runtime_module(void) {}

LEAN_EXPORT void lean_internal_panic(const char *msg) {
  fprintf(stderr, "LEAN_INTERNAL_PANIC: %s\n", msg ? msg : "(null)");
  abort();
}

LEAN_EXPORT void lean_internal_panic_out_of_memory(void) { fi_oom(); }
LEAN_EXPORT void lean_internal_panic_unreachable(void) {
  lean_internal_panic("unreachable");
}
LEAN_EXPORT void lean_internal_panic_rc_overflow(void) {
  lean_internal_panic("rc overflow");
}
LEAN_EXPORT void lean_internal_panic_overflow(void) {
  lean_internal_panic("size_t overflow");
}

LEAN_EXPORT lean_object *lean_panic_fn(lean_object *def_val, lean_object *msg) {
  if (!lean_is_scalar(msg)) lean_dec_ref(msg);
  return def_val;
}

/* --- Array & ByteArray Primitives --- */

LEAN_EXPORT __attribute__((cold, noinline)) lean_obj_res lean_copy_sarray(lean_obj_arg a, size_t cap) {
  unsigned esz = lean_sarray_elem_size(a);
  size_t sz = lean_sarray_size(a);
  if (cap < sz) cap = sz;
  lean_obj_res r = lean_alloc_sarray(esz, sz, cap);
  if (sz > 0u) {
    memcpy(lean_sarray_cptr(r), lean_sarray_cptr(a), sz * (size_t)esz);
  }
  lean_dec_ref(a);
  return r;
}

LEAN_EXPORT __attribute__((cold, noinline)) lean_obj_res lean_copy_sarray_nonlinear(lean_obj_arg a, size_t cap) {
  return lean_copy_sarray(a, cap);
}

LEAN_EXPORT lean_obj_res lean_copy_expand_array(lean_obj_arg a, bool expand) {
  size_t sz = lean_array_size(a);
  size_t cap = lean_array_capacity(a);
  if (expand) {
    if (cap > SIZE_MAX / 2u) fi_oom();
    cap = (cap == 0u) ? 4u : (cap * 2u);
  }
  if (cap < sz) cap = sz;
  lean_obj_res r = lean_alloc_array(sz, cap);
  lean_object **src = lean_array_cptr(a);
  lean_object **dst = lean_array_cptr(r);
  for (size_t i = 0; i < sz; i++) {
    lean_object *elem = src[i];
    lean_inc(elem);
    dst[i] = elem;
  }
  lean_dec_ref(a);
  return r;
}

LEAN_EXPORT lean_obj_res lean_copy_expand_array_nonlinear(lean_obj_arg a, bool expand) {
  return lean_copy_expand_array(a, expand);
}

LEAN_EXPORT lean_object *lean_array_push(lean_obj_arg a, lean_obj_arg v) {
  lean_object *r;
  if (lean_is_exclusive(a)) {
    if (lean_array_size(a) < lean_array_capacity(a)) r = a;
    else r = lean_copy_expand_array(a, true);
  } else {
    r = lean_copy_expand_array(a, lean_array_size(a) >= lean_array_capacity(a));
  }
  size_t sz = lean_array_size(r);
  lean_array_cptr(r)[sz] = v;
  lean_to_array(r)->m_size = sz + 1u;
  return r;
}

LEAN_EXPORT lean_object *lean_mk_array(lean_obj_arg n, lean_obj_arg v) {
  size_t sz = lean_is_scalar(n) ? lean_unbox(n) : 0u;
  if (!lean_is_scalar(n)) fi_oom();
  lean_obj_res r = lean_alloc_array(sz, sz);
  if (sz == 0u) {
    lean_dec(v);
  } else {
    if (sz > 1u) lean_inc_n(v, sz - 1u);
    lean_object **dst = lean_array_cptr(r);
    for (size_t i = 0; i < sz; i++) dst[i] = v;
  }
  return r;
}

LEAN_EXPORT lean_obj_res l_Array_append___redArg(lean_obj_arg as, b_lean_obj_arg bs) {
  size_t sz_b = lean_array_size(bs);
  if (sz_b == 0u) return as;
  size_t sz_a = lean_array_size(as);
  size_t cap = lean_array_capacity(as);
  lean_object **src_b = lean_array_cptr(bs);
  if (lean_is_exclusive(as) && sz_a <= cap && sz_b <= cap - sz_a) {
    lean_object **dst = lean_array_cptr(as) + sz_a;
    for (size_t i = 0u; i < sz_b; i++) {
      lean_object *el = src_b[i];
      lean_inc(el);
      dst[i] = el;
    }
    lean_to_array(as)->m_size = sz_a + sz_b;
    return as;
  }
  if (sz_b > SIZE_MAX - sz_a) fi_oom();
  size_t total = sz_a + sz_b;
  size_t ncap = (cap == 0u) ? 4u : cap;
  while (ncap < total) {
    ncap = (ncap > SIZE_MAX / 2u) ? total : (ncap * 2u);
  }
  lean_obj_res r = lean_alloc_array(total, ncap);
  lean_object **src_a = lean_array_cptr(as);
  lean_object **dst = lean_array_cptr(r);
  for (size_t i = 0u; i < sz_a; i++) {
    lean_object *el = src_a[i];
    lean_inc(el);
    dst[i] = el;
  }
  for (size_t i = 0u; i < sz_b; i++) {
    lean_object *el = src_b[i];
    lean_inc(el);
    dst[sz_a + i] = el;
  }
  lean_dec_ref(as);
  return r;
}

LEAN_EXPORT lean_obj_res lean_byte_array_mk(lean_obj_arg a) {
  size_t sz = lean_array_size(a);
  lean_obj_res r = lean_alloc_sarray(1u, sz, sz);
  lean_object **src = lean_array_cptr(a);
  uint8_t *dst = lean_sarray_cptr(r);
  for (size_t i = 0; i < sz; i++) {
    dst[i] = (uint8_t)lean_unbox(src[i]);
  }
  lean_dec_ref(a);
  return r;
}

LEAN_EXPORT lean_obj_res lean_byte_array_push(lean_obj_arg a, uint8_t b) {
  lean_obj_res r;
  size_t sz = lean_sarray_size(a);
  size_t cap = lean_sarray_capacity(a);
  if (lean_is_exclusive(a) && sz < cap) {
    r = a;
  } else {
    size_t ncap = (sz < cap) ? cap : (cap == 0u ? 8u : ((cap > SIZE_MAX / 2u) ? SIZE_MAX : (cap * 2u)));
    r = lean_copy_sarray(a, ncap);
  }
  lean_sarray_cptr(r)[sz] = b;
  lean_to_sarray(r)->m_size = sz + 1u;
  return r;
}

static size_t fi_nat_to_size_clamped(b_lean_obj_arg n, size_t hi) {
  if (lean_is_scalar(n)) {
    size_t v = lean_unbox(n);
    return v > hi ? hi : v;
  }
  return hi;
}

LEAN_EXPORT lean_object *lean_byte_array_copy_slice(
    b_lean_obj_arg src, b_lean_obj_arg src_off_o,
    lean_obj_arg dest, b_lean_obj_arg dest_off_o,
    b_lean_obj_arg len_o, uint8_t exact) {
  size_t s_sz = lean_sarray_size(src);
  size_t d_sz = lean_sarray_size(dest);
  size_t s_off = fi_nat_to_size_clamped(src_off_o, s_sz);
  size_t rem_s = s_sz - s_off;
  size_t cnt = fi_nat_to_size_clamped(len_o, rem_s);
  if (cnt == 0u) return dest;
  size_t d_off = fi_nat_to_size_clamped(dest_off_o, d_sz);
  if (cnt > SIZE_MAX - d_off) fi_oom();
  size_t end_off = d_off + cnt;
  size_t new_sz = (end_off > d_sz) ? end_off : d_sz;

  if (lean_is_exclusive(dest) && new_sz <= lean_sarray_capacity(dest)) {
    uint8_t *dp = lean_sarray_cptr(dest);
    const uint8_t *sp = lean_sarray_cptr(src);
    memmove(dp + d_off, sp + s_off, cnt);
    lean_to_sarray(dest)->m_size = new_sz;
    return dest;
  }

  size_t new_cap = new_sz;
  if (!exact && new_sz > d_sz) {
    new_cap = (new_sz > SIZE_MAX / 2u) ? SIZE_MAX : (new_sz * 2u);
  }
  lean_obj_res r = lean_alloc_sarray(1u, new_sz, new_cap);
  uint8_t *rp = lean_sarray_cptr(r);
  const uint8_t *dp = lean_sarray_cptr(dest);
  const uint8_t *sp = lean_sarray_cptr(src);
  if (d_off > 0u) memcpy(rp, dp, d_off);
  memcpy(rp + d_off, sp + s_off, cnt);
  if (end_off < d_sz) memcpy(rp + end_off, dp + end_off, d_sz - end_off);
  lean_dec_ref(dest);
  return r;
}

LEAN_EXPORT lean_object *l_ByteArray_extract(
    b_lean_obj_arg a, b_lean_obj_arg b, b_lean_obj_arg e) {
  size_t sz = lean_sarray_size(a);
  size_t b_idx = fi_nat_to_size_clamped(b, sz);
  size_t e_idx = fi_nat_to_size_clamped(e, sz);
  if (e_idx <= b_idx) {
    return lean_alloc_sarray(1u, 0u, 0u);
  }
  size_t n = e_idx - b_idx;
  lean_obj_res r = lean_alloc_sarray(1u, n, n);
  memcpy(lean_sarray_cptr(r), lean_sarray_cptr(a) + b_idx, n);
  return r;
}

LEAN_EXPORT lean_obj_res lean_mk_string_unchecked(const char *s, size_t sz, size_t len) {
  lean_string_object *o = (lean_string_object *)lean_alloc_object(sizeof(lean_string_object) + sz + 1u);
  lean_set_st_header((lean_object *)o, LeanString, 0u);
  o->m_size = sz + 1u;
  o->m_capacity = sz + 1u;
  o->m_length = len;
  if (sz > 0u) memcpy(o->m_data, s, sz);
  o->m_data[sz] = '\0';
  return (lean_object *)o;
}

/* --- 128-Bit `LeanMPZ` Big-Nat Fallback (for `2^64` bounds checks) --- */

static unsigned __int128 fi_unbox_u128(b_lean_obj_arg o) {
  if (lean_is_scalar(o)) return (unsigned __int128)lean_unbox(o);
  return ((const fi_mpz_object *)o)->m_val;
}

static lean_obj_res fi_box_u128(unsigned __int128 v) {
  if (v <= (unsigned __int128)LEAN_MAX_SMALL_NAT) {
    return lean_box((size_t)v);
  }
  fi_mpz_object *o = (fi_mpz_object *)lean_alloc_small_object(sizeof(fi_mpz_object));
  lean_set_st_header((lean_object *)o, LeanMPZ, 0u);
  o->m_val = v;
  return (lean_object *)o;
}

LEAN_EXPORT lean_obj_res lean_big_usize_to_nat(size_t n) {
  return fi_box_u128((unsigned __int128)n);
}

LEAN_EXPORT lean_obj_res lean_big_uint64_to_nat(uint64_t n) {
  return fi_box_u128((unsigned __int128)n);
}

static unsigned __int128 fi_add_u128_checked(unsigned __int128 a, unsigned __int128 b) {
  unsigned __int128 r = a + b;
  if (r < a) lean_internal_panic("fi_pack64_rt: 128-bit LeanMPZ add overflow");
  return r;
}

static unsigned __int128 fi_mul_u128_checked(unsigned __int128 a, unsigned __int128 b) {
  uint64_t ah = (uint64_t)(a >> 64), al = (uint64_t)a;
  uint64_t bh = (uint64_t)(b >> 64), bl = (uint64_t)b;
  if (ah && bh) lean_internal_panic("fi_pack64_rt: 128-bit LeanMPZ mul overflow");
  unsigned __int128 p0 = (unsigned __int128)al * (unsigned __int128)bl;
  unsigned __int128 p1 = (unsigned __int128)ah * (unsigned __int128)bl + (unsigned __int128)al * (unsigned __int128)bh;
  if (p1 > (unsigned __int128)0xffffffffffffffffULL) {
    lean_internal_panic("fi_pack64_rt: 128-bit LeanMPZ mul overflow");
  }
  unsigned __int128 hi = (p1 << 64);
  unsigned __int128 r = p0 + hi;
  if (r < p0) lean_internal_panic("fi_pack64_rt: 128-bit LeanMPZ mul overflow");
  return r;
}

LEAN_EXPORT lean_object *lean_nat_overflow_mul(size_t a1, size_t a2) {
  return fi_box_u128(fi_mul_u128_checked((unsigned __int128)a1, (unsigned __int128)a2));
}

LEAN_EXPORT lean_object *lean_nat_big_succ(lean_object *a) {
  return fi_box_u128(fi_add_u128_checked(fi_unbox_u128(a), 1u));
}

LEAN_EXPORT lean_object *lean_nat_big_add(lean_object *a1, lean_object *a2) {
  return fi_box_u128(fi_add_u128_checked(fi_unbox_u128(a1), fi_unbox_u128(a2)));
}

LEAN_EXPORT lean_object *lean_nat_big_sub(lean_object *a1, lean_object *a2) {
  unsigned __int128 v1 = fi_unbox_u128(a1);
  unsigned __int128 v2 = fi_unbox_u128(a2);
  return (v1 <= v2) ? lean_box(0u) : fi_box_u128(v1 - v2);
}

LEAN_EXPORT lean_object *lean_nat_big_mul(lean_object *a1, lean_object *a2) {
  return fi_box_u128(fi_mul_u128_checked(fi_unbox_u128(a1), fi_unbox_u128(a2)));
}

LEAN_EXPORT lean_obj_res lean_nat_pow(b_lean_obj_arg a1, b_lean_obj_arg a2) {
  unsigned __int128 base = fi_unbox_u128(a1);
  unsigned __int128 exp = fi_unbox_u128(a2);
  unsigned __int128 acc = 1u;
  while (exp > 0u) {
    if (exp & 1u) acc = fi_mul_u128_checked(acc, base);
    exp >>= 1u;
    if (exp > 0u) base = fi_mul_u128_checked(base, base);
  }
  return fi_box_u128(acc);
}

LEAN_EXPORT bool lean_nat_big_eq(lean_object *a1, lean_object *a2) {
  return fi_unbox_u128(a1) == fi_unbox_u128(a2);
}

LEAN_EXPORT bool lean_nat_big_le(lean_object *a1, lean_object *a2) {
  return fi_unbox_u128(a1) <= fi_unbox_u128(a2);
}

LEAN_EXPORT bool lean_nat_big_lt(lean_object *a1, lean_object *a2) {
  return fi_unbox_u128(a1) < fi_unbox_u128(a2);
}

LEAN_EXPORT uint64_t lean_uint64_of_big_nat(b_lean_obj_arg a) {
  return (uint64_t)fi_unbox_u128(a);
}

LEAN_EXPORT lean_obj_res lean_nat_big_shiftr(b_lean_obj_arg a1, b_lean_obj_arg a2) {
  unsigned __int128 v1 = fi_unbox_u128(a1);
  unsigned __int128 sh = fi_unbox_u128(a2);
  if (sh >= 128u) return lean_box(0u);
  return fi_box_u128(v1 >> (unsigned)sh);
}

LEAN_EXPORT lean_obj_res l_BitVec_ofNat(b_lean_obj_arg w, b_lean_obj_arg n) {
  unsigned __int128 bw = fi_unbox_u128(w);
  unsigned __int128 vn = fi_unbox_u128(n);
  if (bw == 0u) return lean_box(0u);
  if (bw < 128u) {
    unsigned __int128 mask = (((unsigned __int128)1u) << (unsigned)bw) - 1u;
    vn &= mask;
  }
  return fi_box_u128(vn);
}

extern void fi_init_pack64_vm_modules(void) __attribute__((weak));

/* Initialize all linked Lean `Pack64VM` runtime modules (or `Frame.regsZeros` when standalone) */
static void fi_runtime_init_once(void) {
  static int initialized = 0;
  if (initialized) return;
  initialized = 1;
  if (fi_init_pack64_vm_modules) {
    fi_init_pack64_vm_modules();
    return;
  }
  size_t zsz = 2048u;
  lean_object *z = lean_alloc_sarray(1u, zsz, zsz);
  memset(lean_sarray_cptr(z), 0, zsz);
  lean_mark_persistent(z);
  lp_LeanQbe_LeanQbe_T_FastInterp_Frame_regsZeros = z;
}

/* ========================================================================= *
 * 2. `.p64` Bytecode Loader Bridge & `Pack64VM` Execution Wrapper
 * ========================================================================= */

extern lean_object *fi_p64_decode_prog(lean_object *blob);
extern lean_object *lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(
    lean_object *pp, size_t pc, lean_object *hi, lean_object *mem,
    lean_object *stk, uint16_t ret_count);
extern void p64_v6_prewarm(lean_object *pp) __attribute__((weak));

typedef struct {
  lean_object *pp;       /* Persistent PackedProg */
  size_t entry_pc;
  uint16_t arity;
  uint16_t ret_count;
  uint16_t num_slots;
} LoadedP64;

static uint32_t read_u32_le(const uint8_t *p) {
  uint32_t v = 0;
  memcpy(&v, p, 4);
  return v;
}

static uint64_t read_u64_le(const uint8_t *p) {
  uint64_t v = 0;
  memcpy(&v, p, 8);
  return v;
}

static void write_u64_le(uint8_t *p, uint64_t v) {
  memcpy(p, &v, 8);
}

static uint8_t *read_bin_file(const char *path, size_t *out_len) {
  FILE *f = fopen(path, "rb");
  if (!f) {
    fprintf(stderr, "ERROR: cannot open '%s': %s\n", path, strerror(errno));
    exit(2);
  }
  if (fseek(f, 0, SEEK_END) != 0) exit(2);
  long sz = ftell(f);
  if (sz < 0) exit(2);
  rewind(f);
  size_t n = (size_t)sz;
  uint8_t *buf = (uint8_t *)malloc(n == 0u ? 1u : n);
  if (!buf) fi_oom();
  if (n > 0u && fread(buf, 1u, n, f) != n) {
    fprintf(stderr, "ERROR: short read on '%s'\n", path);
    exit(2);
  }
  fclose(f);
  *out_len = n;
  return buf;
}

static void load_p64_file(const char *path, LoadedP64 *out) {
  fi_runtime_init_once();
  size_t len = 0u;
  uint8_t *raw = read_bin_file(path, &len);
  if (len < 40u || memcmp(raw, "LQP64V01", 8u) != 0) {
    fprintf(stderr, "ERROR: '%s' is not a valid LQP64V01 .p64 bytecode file\n", path);
    free(raw);
    exit(2);
  }
  uint32_t entry_idx = read_u32_le(raw + 8u);
  uint32_t words_len = read_u32_le(raw + 16u);
  uint32_t consts_len = read_u32_le(raw + 20u);
  uint32_t fns_cnt = read_u32_le(raw + 24u);
  if (entry_idx >= fns_cnt) {
    fprintf(stderr, "ERROR: '%s': entry_idx=%u >= fns_cnt=%u\n", path, entry_idx, fns_cnt);
    free(raw);
    exit(2);
  }
  if ((size_t)words_len > len - 40u || (size_t)consts_len > (len - 40u) - (size_t)words_len) {
    fprintf(stderr, "ERROR: '%s': truncated header tables\n", path);
    free(raw);
    exit(2);
  }
  size_t fns_off = 40u + (size_t)words_len + (size_t)consts_len;
  if ((size_t)fns_cnt > (len - fns_off) / 16u) {
    fprintf(stderr, "ERROR: '%s': truncated fns table\n", path);
    free(raw);
    exit(2);
  }
  const uint8_t *fn_rec = raw + fns_off + (size_t)entry_idx * 16u;
  uint32_t entry_pc = read_u32_le(fn_rec + 0u);
  uint16_t arity = 0, ret_count = 0, num_slots = 0;
  memcpy(&arity, fn_rec + 8u, 2u);
  memcpy(&ret_count, fn_rec + 10u, 2u);
  memcpy(&num_slots, fn_rec + 12u, 2u);
  if (arity != 6u) {
    fprintf(stderr, "ERROR: '%s': expected entry arity=6, got %u\n", path, arity);
    free(raw);
    exit(2);
  }

  lean_object *ba = lean_alloc_sarray(1u, len, len);
  memcpy(lean_sarray_cptr(ba), raw, len);
  free(raw);

  lean_object *opt_pp = fi_p64_decode_prog(ba);
  if (lean_is_scalar(opt_pp) || lean_obj_tag(opt_pp) != 1u) {
    fprintf(stderr, "ERROR: fi_p64_decode_prog rejected '%s'\n", path);
    exit(2);
  }
  lean_object *pp = lean_ctor_get(opt_pp, 0);
  lean_inc(pp);
  lean_dec_ref(opt_pp);
  lean_mark_persistent(pp);

  out->pp = pp;
  out->entry_pc = (size_t)entry_pc;
  out->arity = arity;
  out->ret_count = ret_count;
  out->num_slots = num_slots;

  const char *no_prewarm = getenv("FI_V6_NO_PREWARM");
  if (p64_v6_prewarm && (!no_prewarm || no_prewarm[0] == '\0' || no_prewarm[0] == '0')) {
    p64_v6_prewarm(pp);
  }
}

static double elapsed_ms(struct timespec t0, struct timespec t1) {
  return (double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
         (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
}

static uint64_t run_pack64_best_of(
    const LoadedP64 *prog,
    const uint8_t *bs1, size_t len1,
    const uint8_t *bs2, size_t len2,
    size_t work_bytes, uint64_t iters, uint64_t reps,
    lean_object **final_mem_out,
    double *best_run_ms, double *best_init_ms) {
  if (iters == 0ULL) iters = 1ULL;
  if (reps == 0ULL) reps = 1ULL;
  if (prog->arity != 6u) {
    fprintf(stderr, "ERROR: run_pack64_best_of requires arity=6, got %u\n", prog->arity);
    exit(2);
  }
  if (len1 > SIZE_MAX - len2 || work_bytes > SIZE_MAX - (len1 + len2)) fi_oom();
  size_t total_mem = len1 + len2 + work_bytes;
  size_t frame_bytes = (size_t)prog->num_slots * 8u;
  if (frame_bytes < 48u) frame_bytes = 48u;

  uint64_t rc_ref = 0ULL;
  int have_ref = 0;
  double best_run = 1e30;
  double best_init = 1e30;
  lean_object *saved_mem = NULL;

  for (uint64_t r = 0ULL; r < reps; r++) {
    double sum_init = 0.0;
    double sum_run = 0.0;
    uint64_t rc = 0ULL;

    for (uint64_t it = 0ULL; it < iters; it++) {
      struct timespec t0, t1, t2;
      clock_gettime(CLOCK_MONOTONIC, &t0);

      lean_object *mem = lean_alloc_sarray(1u, total_mem, total_mem);
      uint8_t *mp = lean_sarray_cptr(mem);
      if (len1 > 0u) memcpy(mp, bs1, len1);
      if (len2 > 0u) memcpy(mp + len1, bs2, len2);
      if (work_bytes > 0u) memset(mp + len1 + len2, 0, work_bytes);

      lean_object *hi = lean_alloc_sarray(1u, frame_bytes, frame_bytes);
      uint8_t *hp = lean_sarray_cptr(hi);
      memset(hp, 0, frame_bytes);
      write_u64_le(hp + 0u, 0ULL);
      write_u64_le(hp + 8u, (uint64_t)len1);
      write_u64_le(hp + 16u, (uint64_t)len1);
      write_u64_le(hp + 24u, (uint64_t)len2);
      write_u64_le(hp + 32u, (uint64_t)(len1 + len2));
      write_u64_le(hp + 40u, (uint64_t)work_bytes);

      clock_gettime(CLOCK_MONOTONIC, &t1);
      lean_object *res = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(
          prog->pp, prog->entry_pc, hi, mem, lean_box(0u), prog->ret_count);
      clock_gettime(CLOCK_MONOTONIC, &t2);

      sum_init += elapsed_ms(t0, t1);
      sum_run += elapsed_ms(t1, t2);

      lean_object *rs_list = lean_ctor_get(res, 0);
      lean_object *mem_out = lean_ctor_get(res, 1);
      if (!lean_is_scalar(rs_list) && lean_obj_tag(rs_list) == 1u) {
        rc = lean_unbox_uint64(lean_ctor_get(rs_list, 0));
      } else {
        rc = 0ULL;
      }

      if (!have_ref) {
        rc_ref = rc;
        have_ref = 1;
      } else if (rc != rc_ref) {
        fprintf(stderr, "ERROR: non-deterministic Pack64VM rc (got %" PRIu64 ", expected %" PRIu64 ")\n",
                rc, rc_ref);
        exit(1);
      }

      if (final_mem_out && r + 1ULL == reps && it + 1ULL == iters) {
        lean_inc_ref(mem_out);
        saved_mem = mem_out;
      }
      lean_dec_ref(res);
    }

    if (sum_run < best_run) {
      best_run = sum_run;
      best_init = sum_init;
    }
  }

  *best_run_ms = best_run;
  *best_init_ms = best_init;
  if (final_mem_out) *final_mem_out = saved_mem;
  return rc_ref;
}

/* ========================================================================= *
 * 3. Input Builders, SAT Model Verifier, and 8-Suite CLI Modes
 * ========================================================================= */

static uint8_t *pack_fi_input1(uint64_t w0, uint64_t w1, const uint8_t *pay, size_t pay_len,
                               size_t *out_len) {
  size_t n = 16u + pay_len;
  uint8_t *b = (uint8_t *)malloc(n);
  if (!b) fi_oom();
  write_u64_le(b + 0u, w0);
  write_u64_le(b + 8u, w1);
  if (pay_len > 0u) memcpy(b + 16u, pay, pay_len);
  *out_len = n;
  return b;
}

static int verify_kissat_sat_model(
    const uint8_t *cnf, size_t cnf_len,
    size_t len1, size_t len2, lean_object *mem_obj) {
  size_t mem_sz = lean_sarray_size(mem_obj);
  const uint8_t *mp = lean_sarray_cptr(mem_obj);
  if (len1 > SIZE_MAX - len2 || (len1 + len2) > SIZE_MAX - 63u) return 0;
  size_t work_off = ((len1 + len2) + 63u) & ~(size_t)63u;
  if (work_off > mem_sz || 2376u > mem_sz - work_off) return 0;

  uint64_t mv = read_u64_le(mp + work_off + 2304u);
  uint64_t vals_ptr = read_u64_le(mp + work_off + 2368u);
  uint64_t work_ptr = (uint64_t)work_off;
  if (mv == 0ULL || mv > (uint64_t)(SIZE_MAX / 2u) || vals_ptr < work_ptr) return 0;
  uint64_t rel_vals = vals_ptr - work_ptr;
  if (rel_vals > (uint64_t)(mem_sz - work_off)) return 0;
  size_t vals_off = work_off + (size_t)rel_vals;
  size_t model_len = (size_t)(2ULL * mv);
  if (model_len > mem_sz - vals_off) return 0;
  const uint8_t *model = mp + vals_off;

  /* Verify every clause in DIMACS `cnf` has >= 1 satisfied literal */
  size_t i = 0u;
  int in_clause = 0;
  int clause_sat = 0;
  while (i < cnf_len) {
    uint8_t ch = cnf[i];
    if (ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n') {
      i++;
      continue;
    }
    if (ch == 'c' || ch == 'p') {
      while (i < cnf_len && cnf[i] != '\n') i++;
      continue;
    }
    int neg = 0;
    if (ch == '-') {
      neg = 1;
      i++;
    } else if (ch == '+') {
      i++;
    }
    if (i >= cnf_len || cnf[i] < '0' || cnf[i] > '9') return 0;
    uint64_t v = 0ULL;
    while (i < cnf_len && cnf[i] >= '0' && cnf[i] <= '9') {
      uint64_t d = (uint64_t)(cnf[i] - '0');
      if (v > (UINT64_MAX - d) / 10ULL) return 0;
      v = v * 10ULL + d;
      i++;
    }
    if (v == 0ULL) {
      if (in_clause && !clause_sat) return 0;
      else if (!in_clause && !clause_sat) return 0; /* empty clause `0` */
      in_clause = 0;
      clause_sat = 0;
    } else {
      in_clause = 1;
      if (!clause_sat) {
        int var_true = (v <= mv && (size_t)(2ULL * (v - 1ULL)) < model_len &&
                        model[2ULL * (v - 1ULL)] >= 1u && model[2ULL * (v - 1ULL)] <= 127u) ? 1 : 0;
        if (neg ? (!var_true) : var_true) clause_sat = 1;
      }
    }
  }
  if (in_clause && !clause_sat) return 0;
  return 1;
}

static void resolve_p64_path(
    const char *argv0, const char *bundle_dir_opt, const char *explicit_p64,
    const char *p64_stem, char *out_path, size_t cap) {
  if (explicit_p64 && explicit_p64[0]) {
    snprintf(out_path, cap, "%s", explicit_p64);
    return;
  }
  if (bundle_dir_opt && bundle_dir_opt[0]) {
    snprintf(out_path, cap, "%s/bytecode/%s.p64", bundle_dir_opt, p64_stem);
    return;
  }
  snprintf(out_path, cap, "bytecode/%s.p64", p64_stem);
  FILE *f = fopen(out_path, "rb");
  if (f) {
    fclose(f);
    return;
  }
  const char *slash = strrchr(argv0, '/');
  if (slash) {
    size_t dlen = (size_t)(slash - argv0);
    char bin_dir[1024];
    if (dlen < sizeof(bin_dir)) {
      memcpy(bin_dir, argv0, dlen);
      bin_dir[dlen] = '\0';
      snprintf(out_path, cap, "%s/../bytecode/%s.p64", bin_dir, p64_stem);
    }
  }
}

/* Built-in self-test fixtures matching c0_bench_driver.c & BenchMain.lean */
static const uint8_t NV_DIMACS_BYTES[] = "p cnf 1 2\n1 0\n-1 0\n";
static const uint8_t NV_LRAT_ACCEPT_BYTES[] = {
  'a', 6, 2, 0, 2, 0, 'd', 2, 0, 'a', 8, 0, 6, 4, 0
};
static const uint8_t MUL2_AIG_BYTES[] = {
  97, 105, 103, 32, 49, 52, 32, 52, 32, 48, 32, 52, 32, 49, 48, 10,
  49, 48, 10, 50, 50, 10, 50, 56, 10, 50, 52, 10,
  4, 4, 4, 6, 8, 2, 8, 4, 4, 2, 5, 2, 1, 2, 6, 2, 7, 2, 1, 2
};
static const uint32_t MUL2_ART_WORDS[] = {
  0x31545241u, 1u, 0u, 4u, 4u, 12u, 6u, 0u, 6u, 62u,
  2u, 4u, 6u, 8u, 10u, 12u, 14u, 16u, 18u, 22u, 24u, 28u,
  0u, 1u, 2u, 3u, 8u, 18u, 22u, 20u,
  1u, 4u, 0u, 4u, 1u, 5u, 0u, 6u, 1u, 6u, 2u, 4u, 1u, 7u, 2u, 6u,
  6u, 8u, 9u, 10u, 12u, 6u, 10u, 11u, 14u, 16u,
  22u, 18u, 14u, 12u, 10u, 8u
};
static const uint32_t TRIV_UNSAT_WORDS[] = {
  0x31505642u, 1u, 0u, 1u, 0u, 0u, 0u, 0u, 25u, 1u, 0u, 0u, 0u
};
static const uint8_t NV_CEC_PROB[] = {
  0x43, 0x45, 0x43, 0x32,
  2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
  1, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0
};

static uint8_t *mk_det_limbs_le(size_t n, uint64_t seed0, uint64_t mul_c) {
  uint8_t *out = (uint8_t *)malloc(8u * n);
  if (!out) fi_oom();
  for (size_t i = 0u; i < n; i++) {
    uint64_t v = seed0 ^ ((uint64_t)i * mul_c);
    write_u64_le(out + 8u * i, v);
  }
  return out;
}

static int cmd_collatz(const char *argv0, const char *bdir, const char *p64_arg,
                       int argc, char **argv) {
  uint64_t reps = 1ULL;
  int sweep = 0;
  int i = 0;
  while (i < argc && argv[i][0] == '-') {
    if (strcmp(argv[i], "--reps") == 0 && i + 1 < argc) {
      reps = strtoull(argv[i + 1], NULL, 10);
      i += 2;
    } else if (strcmp(argv[i], "--sweep") == 0) {
      sweep = 1;
      i++;
    } else {
      fprintf(stderr, "ERROR: collatz_fi: unknown flag '%s'\n", argv[i]);
      return 2;
    }
  }
  if (argc - i != 3) {
    fprintf(stderr, "usage: collatz_fi [--reps R] [--sweep] <n> <fuel> <iters>\n");
    return 2;
  }
  uint64_t n = strtoull(argv[i], NULL, 10);
  uint64_t fuel = strtoull(argv[i + 1], NULL, 10);
  uint64_t iters = strtoull(argv[i + 2], NULL, 10);

  char p64_path[1024];
  resolve_p64_path(argv0, bdir, p64_arg, sweep ? "collatz_sweep" : "collatz",
                   p64_path, sizeof(p64_path));
  LoadedP64 prog;
  load_p64_file(p64_path, &prog);

  uint8_t bs1[16];
  write_u64_le(bs1 + 0u, n);
  write_u64_le(bs1 + 8u, fuel);
  double run_ms = 0.0, init_ms = 0.0;
  uint64_t rc = run_pack64_best_of(&prog, bs1, 16u, NULL, 0u, 0u, iters, reps,
                                   NULL, &run_ms, &init_ms);
  printf("rc=%" PRIu64 " ms=%.3f init_ms=%.3f\n", rc, run_ms, init_ms);
  return 0;
}

static int cmd_lrat(const char *argv0, const char *bdir, const char *p64_arg,
                    int argc, char **argv) {
  uint64_t reps = 1ULL, iters = 1ULL;
  size_t work_bytes = 0u;
  int builtin_nv = 0;
  const char *cnf_path = NULL, *lrat_path = NULL;
  for (int i = 0; i < argc;) {
    if (strcmp(argv[i], "--reps") == 0 && i + 1 < argc) {
      reps = strtoull(argv[i + 1], NULL, 10); i += 2;
    } else if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) {
      iters = strtoull(argv[i + 1], NULL, 10); i += 2;
    } else if (strcmp(argv[i], "--work-bytes") == 0 && i + 1 < argc) {
      work_bytes = (size_t)strtoull(argv[i + 1], NULL, 10); i += 2;
    } else if (strcmp(argv[i], "--cnf") == 0 && i + 1 < argc) {
      cnf_path = argv[i + 1]; i += 2;
    } else if (strcmp(argv[i], "--lrat") == 0 && i + 1 < argc) {
      lrat_path = argv[i + 1]; i += 2;
    } else if (strcmp(argv[i], "--builtin-nv") == 0) {
      builtin_nv = 1; i++;
    } else {
      fprintf(stderr, "ERROR: lrat_fi: unknown arg '%s'\n", argv[i]);
      return 2;
    }
  }

  size_t cnf_len = 0u, prf_len = 0u;
  uint8_t *cnf = NULL, *prf = NULL;
  if (builtin_nv) {
    cnf_len = sizeof(NV_DIMACS_BYTES) - 1u;
    prf_len = sizeof(NV_LRAT_ACCEPT_BYTES);
    cnf = (uint8_t *)malloc(cnf_len);
    prf = (uint8_t *)malloc(prf_len);
    memcpy(cnf, NV_DIMACS_BYTES, cnf_len);
    memcpy(prf, NV_LRAT_ACCEPT_BYTES, prf_len);
    if (work_bytes == 0u) work_bytes = 512u;
  } else if (cnf_path && lrat_path) {
    cnf = read_bin_file(cnf_path, &cnf_len);
    prf = read_bin_file(lrat_path, &prf_len);
    if (work_bytes == 0u) {
      size_t s = 64u * (cnf_len + prf_len);
      work_bytes = (s < 65536u) ? 65536u : s;
    }
  } else {
    fprintf(stderr, "ERROR: lrat_fi requires --builtin-nv or --cnf + --lrat\n");
    return 2;
  }

  char p64_path[1024];
  resolve_p64_path(argv0, bdir, p64_arg, "lrat", p64_path, sizeof(p64_path));
  LoadedP64 prog;
  load_p64_file(p64_path, &prog);

  double run_ms = 0.0, init_ms = 0.0;
  uint64_t rc = run_pack64_best_of(&prog, cnf, cnf_len, prf, prf_len, work_bytes,
                                   iters, reps, NULL, &run_ms, &init_ms);
  printf("rc=%" PRIu64 " ms=%.3f init_ms=%.3f\n", rc, run_ms, init_ms);
  free(cnf);
  free(prf);
  return 0;
}

static int cmd_uf(const char *argv0, const char *bdir, const char *p64_arg,
                  int argc, char **argv) {
  uint64_t reps = 1ULL, iters = 1ULL;
  int i = 0;
  while (i < argc && argv[i][0] == '-') {
    if (strcmp(argv[i], "--reps") == 0 && i + 1 < argc) {
      reps = strtoull(argv[i + 1], NULL, 10); i += 2;
    } else if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) {
      iters = strtoull(argv[i + 1], NULL, 10); i += 2;
    } else {
      fprintf(stderr, "ERROR: uf_fi: unknown flag '%s'\n", argv[i]);
      return 2;
    }
  }
  if (argc - i != 3) {
    fprintf(stderr, "usage: uf_fi [--reps R] [--iters K] <call|inline> <n> <rounds>\n");
    return 2;
  }
  uint64_t use_inline = (strcmp(argv[i], "inline") == 0) ? 1ULL : 0ULL;
  uint64_t n = strtoull(argv[i + 1], NULL, 10);
  uint64_t rounds = strtoull(argv[i + 2], NULL, 10);

  char p64_path[1024];
  resolve_p64_path(argv0, bdir, p64_arg, "uf", p64_path, sizeof(p64_path));
  LoadedP64 prog;
  load_p64_file(p64_path, &prog);

  uint8_t bs1[64];
  memset(bs1, 0, sizeof(bs1));
  write_u64_le(bs1 + 0u, n);
  write_u64_le(bs1 + 8u, rounds);
  write_u64_le(bs1 + 16u, use_inline);
  size_t work_bytes = (size_t)(8ULL * n + 64ULL);

  double run_ms = 0.0, init_ms = 0.0;
  uint64_t rc = run_pack64_best_of(&prog, bs1, sizeof(bs1), NULL, 0u, work_bytes,
                                   iters, reps, NULL, &run_ms, &init_ms);
  printf("rc=%" PRIu64 " chk=0x%016" PRIx64 " ms=%.3f init_ms=%.3f\n",
         rc, rc, run_ms, init_ms);
  return 0;
}

static int cmd_bignum(const char *argv0, const char *bdir, const char *p64_arg,
                      int argc, char **argv) {
  uint64_t reps = 1ULL, iters_override = 0ULL;
  const char *filter = "all";
  for (int i = 0; i < argc;) {
    if (strcmp(argv[i], "--reps") == 0 && i + 1 < argc) {
      reps = strtoull(argv[i + 1], NULL, 10); i += 2;
    } else if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) {
      iters_override = strtoull(argv[i + 1], NULL, 10); i += 2;
    } else if (strcmp(argv[i], "--case") == 0 && i + 1 < argc) {
      filter = argv[i + 1]; i += 2;
    } else {
      fprintf(stderr, "ERROR: bignum_fi: unknown arg '%s'\n", argv[i]);
      return 2;
    }
  }

  char p64_path[1024];
  resolve_p64_path(argv0, bdir, p64_arg, "bignum", p64_path, sizeof(p64_path));
  LoadedP64 prog;
  load_p64_file(p64_path, &prog);

  struct {
    const char *name;
    uint64_t op;
    size_t na, nb;
    uint64_t def_iters;
  } cases[] = {
    { "bn_mul_16", 0ULL, 16u, 16u, 1000ULL },
    { "bn_mul_64", 0ULL, 64u, 64u, 100ULL },
    { "bn_add_64", 1ULL, 64u, 64u, 2000ULL },
    { "bn_divmod_64_32", 2ULL, 64u, 32u, 100ULL },
  };

  int matched = 0;
  for (size_t c = 0u; c < 4u; c++) {
    if (strcmp(filter, "all") != 0 && strcmp(filter, cases[c].name) != 0) continue;
    matched = 1;
    uint64_t iters = iters_override ? iters_override : cases[c].def_iters;
    size_t na = cases[c].na, nb = cases[c].nb;
    uint8_t *a_bytes = mk_det_limbs_le(na, 0x123456789abcdef0ULL, 0x9e3779b97f4a7c15ULL);
    uint8_t *b_bytes = mk_det_limbs_le(nb, 0xfedcba9876543210ULL, 0xbf58476d1ce4e5b9ULL);
    size_t len1 = 0u;
    uint8_t *bs1 = pack_fi_input1(cases[c].op, 0ULL, a_bytes, 8u * na, &len1);
    size_t len2 = 8u * nb;
    size_t work_bytes = 64u + 8u * (na + nb + 2u);

    lean_object *final_mem = NULL;
    double run_ms = 0.0, init_ms = 0.0;
    uint64_t rc = run_pack64_best_of(&prog, bs1, len1, b_bytes, len2, work_bytes,
                                     iters, reps, &final_mem, &run_ms, &init_ms);
    size_t w_off = ((len1 + len2) + 63u) & ~(size_t)63u;
    size_t out_cnt = (cases[c].op == 2ULL) ? (na + nb) : (size_t)rc;
    uint64_t chk = 0ULL;
    const uint8_t *mp = lean_sarray_cptr(final_mem);
    size_t msz = lean_sarray_size(final_mem);
    for (size_t j = 0u; j < out_cnt && w_off + 8u * (j + 1u) <= msz; j++) {
      chk ^= read_u64_le(mp + w_off + 8u * j);
    }
    lean_dec_ref(final_mem);
    printf("case=%s rc=%" PRIu64 " chk=0x%016" PRIx64 " ms=%.3f init_ms=%.3f\n",
           cases[c].name, rc, chk, run_ms, init_ms);
    free(bs1);
    free(a_bytes);
    free(b_bytes);
  }
  return matched ? 0 : 2;
}

static int cmd_arisca(const char *argv0, const char *bdir, const char *p64_arg,
                      int argc, char **argv) {
  uint64_t reps = 1ULL, iters = 1ULL;
  size_t work_bytes = 0u;
  int builtin_mul2 = 0;
  const char *aig_path = NULL, *art_path = NULL;
  for (int i = 0; i < argc;) {
    if (strcmp(argv[i], "--reps") == 0 && i + 1 < argc) {
      reps = strtoull(argv[i + 1], NULL, 10); i += 2;
    } else if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) {
      iters = strtoull(argv[i + 1], NULL, 10); i += 2;
    } else if (strcmp(argv[i], "--work-bytes") == 0 && i + 1 < argc) {
      work_bytes = (size_t)strtoull(argv[i + 1], NULL, 10); i += 2;
    } else if (strcmp(argv[i], "--aig") == 0 && i + 1 < argc) {
      aig_path = argv[i + 1]; i += 2;
    } else if (strcmp(argv[i], "--art") == 0 && i + 1 < argc) {
      art_path = argv[i + 1]; i += 2;
    } else if (strcmp(argv[i], "--builtin-mul2") == 0) {
      builtin_mul2 = 1; i++;
    } else {
      fprintf(stderr, "ERROR: arisca_fi: unknown arg '%s'\n", argv[i]);
      return 2;
    }
  }
  size_t aig_len = 0u, art_len = 0u;
  uint8_t *aig = NULL, *art = NULL;
  if (builtin_mul2) {
    aig_len = sizeof(MUL2_AIG_BYTES);
    art_len = sizeof(MUL2_ART_WORDS);
    aig = (uint8_t *)malloc(aig_len);
    art = (uint8_t *)malloc(art_len);
    memcpy(aig, MUL2_AIG_BYTES, aig_len);
    for (size_t j = 0u; j < sizeof(MUL2_ART_WORDS) / 4u; j++) {
      uint32_t w = MUL2_ART_WORDS[j];
      art[4u * j + 0u] = (uint8_t)(w & 0xffu);
      art[4u * j + 1u] = (uint8_t)((w >> 8) & 0xffu);
      art[4u * j + 2u] = (uint8_t)((w >> 16) & 0xffu);
      art[4u * j + 3u] = (uint8_t)((w >> 24) & 0xffu);
    }
    if (work_bytes == 0u) work_bytes = 16384u;
  } else if (aig_path && art_path) {
    aig = read_bin_file(aig_path, &aig_len);
    art = read_bin_file(art_path, &art_len);
    if (work_bytes == 0u) {
      size_t s = 64u * (aig_len + art_len);
      work_bytes = (s < 1048576u) ? 1048576u : s;
    }
  } else {
    fprintf(stderr, "ERROR: arisca_fi requires --builtin-mul2 or --aig + --art\n");
    return 2;
  }

  char p64_path[1024];
  resolve_p64_path(argv0, bdir, p64_arg, "arisca", p64_path, sizeof(p64_path));
  LoadedP64 prog;
  load_p64_file(p64_path, &prog);

  size_t len1 = 0u;
  uint8_t *bs1 = pack_fi_input1(0ULL, 0ULL, aig, aig_len, &len1);
  double run_ms = 0.0, init_ms = 0.0;
  uint64_t rc = run_pack64_best_of(&prog, bs1, len1, art, art_len, work_bytes,
                                   iters, reps, NULL, &run_ms, &init_ms);
  printf("rc=%" PRIu64 " ms=%.3f init_ms=%.3f\n", rc, run_ms, init_ms);
  free(bs1);
  free(aig);
  free(art);
  return 0;
}

static int cmd_bv(const char *argv0, const char *bdir, const char *p64_arg,
                  int argc, char **argv) {
  uint64_t reps = 1ULL, iters = 1ULL, fuel = 1000000ULL;
  size_t work_bytes = 0u;
  int builtin_triv = 0;
  const char *prog_path = NULL;
  for (int i = 0; i < argc;) {
    if (strcmp(argv[i], "--reps") == 0 && i + 1 < argc) {
      reps = strtoull(argv[i + 1], NULL, 10); i += 2;
    } else if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) {
      iters = strtoull(argv[i + 1], NULL, 10); i += 2;
    } else if (strcmp(argv[i], "--fuel") == 0 && i + 1 < argc) {
      fuel = strtoull(argv[i + 1], NULL, 10); i += 2;
    } else if (strcmp(argv[i], "--work-bytes") == 0 && i + 1 < argc) {
      work_bytes = (size_t)strtoull(argv[i + 1], NULL, 10); i += 2;
    } else if (strcmp(argv[i], "--prog") == 0 && i + 1 < argc) {
      prog_path = argv[i + 1]; i += 2;
    } else if (strcmp(argv[i], "--builtin-triv") == 0) {
      builtin_triv = 1; i++;
    } else {
      fprintf(stderr, "ERROR: bv_fi: unknown arg '%s'\n", argv[i]);
      return 2;
    }
  }
  size_t prog_len = 0u;
  uint8_t *bvp = NULL;
  if (builtin_triv) {
    prog_len = sizeof(TRIV_UNSAT_WORDS);
    bvp = (uint8_t *)malloc(prog_len);
    for (size_t j = 0u; j < sizeof(TRIV_UNSAT_WORDS) / 4u; j++) {
      uint32_t w = TRIV_UNSAT_WORDS[j];
      bvp[4u * j + 0u] = (uint8_t)(w & 0xffu);
      bvp[4u * j + 1u] = (uint8_t)((w >> 8) & 0xffu);
      bvp[4u * j + 2u] = (uint8_t)((w >> 16) & 0xffu);
      bvp[4u * j + 3u] = (uint8_t)((w >> 24) & 0xffu);
    }
    if (work_bytes == 0u) work_bytes = 4096u;
  } else if (prog_path) {
    bvp = read_bin_file(prog_path, &prog_len);
    if (work_bytes == 0u) work_bytes = 4u * 1024u * 1024u;
  } else {
    fprintf(stderr, "ERROR: bv_fi requires --builtin-triv or --prog\n");
    return 2;
  }

  char p64_path[1024];
  resolve_p64_path(argv0, bdir, p64_arg, "bv", p64_path, sizeof(p64_path));
  LoadedP64 prog;
  load_p64_file(p64_path, &prog);

  size_t len1 = 0u;
  uint8_t *bs1 = pack_fi_input1(fuel, 0ULL, bvp, prog_len, &len1);
  double run_ms = 0.0, init_ms = 0.0;
  uint64_t rc = run_pack64_best_of(&prog, bs1, len1, NULL, 0u, work_bytes,
                                   iters, reps, NULL, &run_ms, &init_ms);
  printf("rc=%" PRIu64 " ms=%.3f init_ms=%.3f\n", rc, run_ms, init_ms);
  free(bs1);
  free(bvp);
  return 0;
}

static int cmd_cec(const char *argv0, const char *bdir, const char *p64_arg,
                   int argc, char **argv) {
  uint64_t reps = 1ULL, iters = 1ULL;
  size_t work_bytes = 0u;
  int builtin_nv = 0;
  const char *prob_path = NULL, *hints_path = NULL;
  for (int i = 0; i < argc;) {
    if (strcmp(argv[i], "--reps") == 0 && i + 1 < argc) {
      reps = strtoull(argv[i + 1], NULL, 10); i += 2;
    } else if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) {
      iters = strtoull(argv[i + 1], NULL, 10); i += 2;
    } else if (strcmp(argv[i], "--work-bytes") == 0 && i + 1 < argc) {
      work_bytes = (size_t)strtoull(argv[i + 1], NULL, 10); i += 2;
    } else if (strcmp(argv[i], "--prob") == 0 && i + 1 < argc) {
      prob_path = argv[i + 1]; i += 2;
    } else if (strcmp(argv[i], "--hints") == 0 && i + 1 < argc) {
      hints_path = argv[i + 1]; i += 2;
    } else if (strcmp(argv[i], "--builtin-nv") == 0) {
      builtin_nv = 1; i++;
    } else {
      fprintf(stderr, "ERROR: cec_fi: unknown arg '%s'\n", argv[i]);
      return 2;
    }
  }
  size_t prob_len = 0u, hints_len = 0u;
  uint8_t *prob = NULL, *hints = NULL;
  if (builtin_nv) {
    prob_len = sizeof(NV_CEC_PROB);
    prob = (uint8_t *)malloc(prob_len);
    memcpy(prob, NV_CEC_PROB, prob_len);
    if (work_bytes == 0u) work_bytes = 4096u;
  } else if (prob_path && hints_path) {
    prob = read_bin_file(prob_path, &prob_len);
    hints = read_bin_file(hints_path, &hints_len);
    if (work_bytes == 0u) work_bytes = 4u * 1024u * 1024u;
  } else {
    fprintf(stderr, "ERROR: cec_fi requires --builtin-nv or --prob + --hints\n");
    return 2;
  }

  char p64_path[1024];
  resolve_p64_path(argv0, bdir, p64_arg, "cec", p64_path, sizeof(p64_path));
  LoadedP64 prog;
  load_p64_file(p64_path, &prog);

  size_t len1 = 0u;
  uint8_t *bs1 = pack_fi_input1(0ULL, 0ULL, prob, prob_len, &len1);
  double run_ms = 0.0, init_ms = 0.0;
  uint64_t rc = run_pack64_best_of(&prog, bs1, len1, hints, hints_len, work_bytes,
                                   iters, reps, NULL, &run_ms, &init_ms);
  printf("rc=%" PRIu64 " ms=%.3f init_ms=%.3f\n", rc, run_ms, init_ms);
  free(bs1);
  free(prob);
  free(hints);
  return 0;
}

static int cmd_kissat(const char *argv0, const char *bdir, const char *p64_arg,
                      int argc, char **argv) {
  if (argc < 3) {
    fprintf(stderr, "usage: kissat_fi <work_bytes> <fuel> <cnf1> [cnf2 ...]\n");
    return 2;
  }
  size_t work_bytes = (size_t)strtoull(argv[0], NULL, 10);
  uint64_t fuel = strtoull(argv[1], NULL, 10);

  char p64_path[1024];
  resolve_p64_path(argv0, bdir, p64_arg, "kissat", p64_path, sizeof(p64_path));
  LoadedP64 prog;
  load_p64_file(p64_path, &prog);

  for (int i = 2; i < argc; i++) {
    size_t cnf_len = 0u;
    uint8_t *cnf = read_bin_file(argv[i], &cnf_len);
    size_t len1 = 0u;
    uint8_t *bs1 = pack_fi_input1(fuel, 0ULL, cnf, cnf_len, &len1);
    lean_object *final_mem = NULL;
    double run_ms = 0.0, init_ms = 0.0;
    uint64_t rc = run_pack64_best_of(&prog, bs1, len1, NULL, 0u, work_bytes,
                                     1ULL, 1ULL, &final_mem, &run_ms, &init_ms);
    if (rc == 10ULL) {
      if (!verify_kissat_sat_model(cnf, cnf_len, len1, 0u, final_mem)) {
        fprintf(stderr, "ERROR (%s): Kissat SAT model verification failed!\n", argv[i]);
        lean_dec_ref(final_mem);
        free(bs1);
        free(cnf);
        return 1;
      }
    }
    lean_dec_ref(final_mem);
    printf("%s\t%" PRIu64 "\t%.3f\t%.3f\n", argv[i], rc, run_ms, init_ms);
    fflush(stdout);
    free(bs1);
    free(cnf);
  }
  return 0;
}

static int file_exists(const char *p) {
  FILE *f = fopen(p, "rb");
  if (!f) return 0;
  fclose(f);
  return 1;
}

static int cmd_self_test(const char *argv0, const char *bdir) {
  char p[1024];
  int tested = 0;

  resolve_p64_path(argv0, bdir, NULL, "collatz_sweep", p, sizeof(p));
  if (file_exists(p)) {
    LoadedP64 pr; load_p64_file(p, &pr);
    uint8_t bs1[16]; write_u64_le(bs1, 200ULL); write_u64_le(bs1 + 8u, 200ULL);
    double rm = 0, im = 0;
    uint64_t rc = run_pack64_best_of(&pr, bs1, 16u, NULL, 0u, 0u, 1ULL, 1ULL, NULL, &rm, &im);
    if (rc != 1ULL) { fprintf(stderr, "FAIL collatz_sweep: rc=%" PRIu64 "\n", rc); return 1; }
    tested++;
  }

  resolve_p64_path(argv0, bdir, NULL, "lrat", p, sizeof(p));
  if (file_exists(p)) {
    char *av[] = { "--builtin-nv" };
    if (cmd_lrat(argv0, bdir, p, 1, av) != 0) return 1;
    tested++;
  }

  resolve_p64_path(argv0, bdir, NULL, "uf", p, sizeof(p));
  if (file_exists(p)) {
    char *av[] = { "call", "64", "2" };
    if (cmd_uf(argv0, bdir, p, 3, av) != 0) return 1;
    tested++;
  }

  resolve_p64_path(argv0, bdir, NULL, "bignum", p, sizeof(p));
  if (file_exists(p)) {
    char *av[] = { "--case", "bn_mul_16", "--iters", "2" };
    if (cmd_bignum(argv0, bdir, p, 4, av) != 0) return 1;
    tested++;
  }

  resolve_p64_path(argv0, bdir, NULL, "arisca", p, sizeof(p));
  if (file_exists(p)) {
    LoadedP64 pr; load_p64_file(p, &pr);
    uint8_t art[sizeof(MUL2_ART_WORDS)];
    for (size_t j = 0u; j < sizeof(MUL2_ART_WORDS) / 4u; j++) {
      uint32_t w = MUL2_ART_WORDS[j];
      art[4u * j + 0u] = (uint8_t)(w & 0xffu);
      art[4u * j + 1u] = (uint8_t)((w >> 8) & 0xffu);
      art[4u * j + 2u] = (uint8_t)((w >> 16) & 0xffu);
      art[4u * j + 3u] = (uint8_t)((w >> 24) & 0xffu);
    }
    size_t l1 = 0u;
    uint8_t *bs1 = pack_fi_input1(0ULL, 0ULL, MUL2_AIG_BYTES, sizeof(MUL2_AIG_BYTES), &l1);
    double rm = 0, im = 0;
    uint64_t rc = run_pack64_best_of(&pr, bs1, l1, art, sizeof(art), 16384u, 1ULL, 1ULL, NULL, &rm, &im);
    free(bs1);
    if (rc != 20ULL) { fprintf(stderr, "FAIL arisca: rc=%" PRIu64 "\n", rc); return 1; }
    tested++;
  }

  resolve_p64_path(argv0, bdir, NULL, "bv", p, sizeof(p));
  if (file_exists(p)) {
    LoadedP64 pr; load_p64_file(p, &pr);
    uint8_t bvp[sizeof(TRIV_UNSAT_WORDS)];
    for (size_t j = 0u; j < sizeof(TRIV_UNSAT_WORDS) / 4u; j++) {
      uint32_t w = TRIV_UNSAT_WORDS[j];
      bvp[4u * j + 0u] = (uint8_t)(w & 0xffu);
      bvp[4u * j + 1u] = (uint8_t)((w >> 8) & 0xffu);
      bvp[4u * j + 2u] = (uint8_t)((w >> 16) & 0xffu);
      bvp[4u * j + 3u] = (uint8_t)((w >> 24) & 0xffu);
    }
    size_t l1 = 0u;
    uint8_t *bs1 = pack_fi_input1(16ULL, 0ULL, bvp, sizeof(bvp), &l1);
    double rm = 0, im = 0;
    uint64_t rc = run_pack64_best_of(&pr, bs1, l1, NULL, 0u, 4096u, 1ULL, 1ULL, NULL, &rm, &im);
    free(bs1);
    if (rc != 20ULL) { fprintf(stderr, "FAIL bv: rc=%" PRIu64 "\n", rc); return 1; }
    tested++;
  }

  resolve_p64_path(argv0, bdir, NULL, "cec", p, sizeof(p));
  if (file_exists(p)) {
    LoadedP64 pr; load_p64_file(p, &pr);
    size_t l1 = 0u;
    uint8_t *bs1 = pack_fi_input1(0ULL, 0ULL, NV_CEC_PROB, sizeof(NV_CEC_PROB), &l1);
    double rm = 0, im = 0;
    uint64_t rc = run_pack64_best_of(&pr, bs1, l1, NULL, 0u, 4096u, 1ULL, 1ULL, NULL, &rm, &im);
    free(bs1);
    if (rc != 20ULL) { fprintf(stderr, "FAIL cec: rc=%" PRIu64 "\n", rc); return 1; }
    tested++;
  }

  resolve_p64_path(argv0, bdir, NULL, "kissat", p, sizeof(p));
  if (file_exists(p)) {
    LoadedP64 pr; load_p64_file(p, &pr);
    const char *sat3 = "p cnf 3 3\n1 2 0\n-1 3 0\n-2 -3 0\n";
    size_t l1 = 0u;
    uint8_t *bs1 = pack_fi_input1(10000ULL, 0ULL, (const uint8_t *)sat3, strlen(sat3), &l1);
    lean_object *fmem = NULL;
    double rm = 0, im = 0;
    uint64_t rc = run_pack64_best_of(&pr, bs1, l1, NULL, 0u, 524288u, 1ULL, 1ULL, &fmem, &rm, &im);
    int mok = (rc == 10ULL) && verify_kissat_sat_model((const uint8_t *)sat3, strlen(sat3), l1, 0u, fmem);
    lean_dec_ref(fmem);
    free(bs1);
    if (!mok) { fprintf(stderr, "FAIL kissat sat3: rc=%" PRIu64 "\n", rc); return 1; }
    tested++;
  }

  if (tested == 0) {
    fprintf(stderr, "ERROR: self-test found 0 .p64 bytecode files\n");
    return 1;
  }
  printf("fi_pack64 self-test: PASS (%d suite bytecode programs verified)\n", tested);
  return 0;
}

static const char *infer_suite_from_argv0(const char *argv0) {
  const char *base = strrchr(argv0, '/');
  base = base ? (base + 1) : argv0;
  if (strncmp(base, "collatz", 7) == 0) return "collatz";
  if (strncmp(base, "lrat", 4) == 0) return "lrat";
  if (strncmp(base, "uf", 2) == 0) return "uf";
  if (strncmp(base, "bignum", 6) == 0) return "bignum";
  if (strncmp(base, "arisca", 6) == 0) return "arisca";
  if (strncmp(base, "bv", 2) == 0) return "bv";
  if (strncmp(base, "cec", 3) == 0) return "cec";
  if (strncmp(base, "kissat", 6) == 0) return "kissat";
  return NULL;
}

int main(int argc, char **argv) {
  fi_runtime_init_once();

  const char *suite = infer_suite_from_argv0(argv[0]);
  const char *bdir = NULL;
  const char *p64_arg = NULL;
  int argi = 1;

  while (argi < argc) {
    if (strcmp(argv[argi], "--fi-suite") == 0 && argi + 1 < argc) {
      suite = argv[argi + 1]; argi += 2;
    } else if (strcmp(argv[argi], "--fi-p64") == 0 && argi + 1 < argc) {
      p64_arg = argv[argi + 1]; argi += 2;
    } else if (strcmp(argv[argi], "--fi-bundle-dir") == 0 && argi + 1 < argc) {
      bdir = argv[argi + 1]; argi += 2;
    } else if (!suite && argi == 1 && argv[argi][0] != '-') {
      suite = argv[argi++];
    } else {
      break;
    }
  }

  if (!suite || strcmp(suite, "-h") == 0 || strcmp(suite, "--help") == 0) {
    fprintf(stderr,
            "usage: %s [--fi-suite <suite>] [--fi-p64 <path>] [--fi-bundle-dir <dir>] [suite_args...]\n"
            "  suites: collatz | lrat | uf | bignum | arisca | bv | cec | kissat | self-test\n",
            argv[0]);
    return (!suite) ? 2 : 0;
  }

  int rem_argc = argc - argi;
  char **rem_argv = argv + argi;

  if (strcmp(suite, "self-test") == 0) return cmd_self_test(argv[0], bdir);
  if (strcmp(suite, "collatz") == 0) return cmd_collatz(argv[0], bdir, p64_arg, rem_argc, rem_argv);
  if (strcmp(suite, "lrat") == 0) return cmd_lrat(argv[0], bdir, p64_arg, rem_argc, rem_argv);
  if (strcmp(suite, "uf") == 0) return cmd_uf(argv[0], bdir, p64_arg, rem_argc, rem_argv);
  if (strcmp(suite, "bignum") == 0 || strcmp(suite, "bn") == 0)
    return cmd_bignum(argv[0], bdir, p64_arg, rem_argc, rem_argv);
  if (strcmp(suite, "arisca") == 0) return cmd_arisca(argv[0], bdir, p64_arg, rem_argc, rem_argv);
  if (strcmp(suite, "bv") == 0 || strcmp(suite, "bitblast") == 0)
    return cmd_bv(argv[0], bdir, p64_arg, rem_argc, rem_argv);
  if (strcmp(suite, "cec") == 0) return cmd_cec(argv[0], bdir, p64_arg, rem_argc, rem_argv);
  if (strcmp(suite, "kissat") == 0) return cmd_kissat(argv[0], bdir, p64_arg, rem_argc, rem_argv);

  fprintf(stderr, "ERROR: unknown --fi-suite '%s'\n", suite);
  return 2;
}
