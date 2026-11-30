module

/-!
# Header-Free Inline FFI Bindings for Verified ARiSCA (`BvDecideQbe.AriscaFFI`)

Zero-`LeanQbe`-dependency leaf module replacing `c/arisca_ffi.c` with header-free
`@[extern c inline]` bindings directly invoking all four verified-assembler-linked symbols
exported by `libarisca_qbe` (`arisca_chk.o`):
- `bv_solve_bytes_art(prog, prog_len, art, art_len, work, work_cap) -> {0, 20}`
- `bv_bitblast_to_amit(prog, prog_len, work, work_cap, out, out_cap) -> u64`
- `arisca_check_bytes(aig, aig_len, art, art_len, work, work_len) -> {0, 20}`
- `arisca_check_amit_bytes(amit, amit_len, art, art_len, work, work_cap) -> {0, 20}`

All stubs use CoW exclusivity (`lean_copy_sarray`), pointer alias isolation, 64-byte work
alignment, and address-wraparound guards with zero `.c` files and zero host headers.
-/

set_option autoImplicit false

public section

namespace BvDecideQbe.AriscaFFI

/-- Alignment slack bytes reserved at the start of ARiSCA scratch workspaces. -/
def alignPad : Nat := 64

/-- Minimum scratch workspace payload required by `bv_solve_bytes_art` / `bv_bitblast_to_amit`. -/
def minWorkBytes : Nat := 16384

/-- Default scratch workspace size for `bvBitblastToAmit` (`128 MiB + 64 B`). -/
def defaultAmitWorkBytes : USize := (128 * 1024 * 1024 + 64).toUSize

/-- Maximum allowed serialized `AMIT` output size (`512 MiB`). -/
def maxAmitOutBytes : UInt64 := 512 * 1024 * 1024

/-- High-bit flag returned by `bv_bitblast_to_amit` in size-query mode (`out_cap = 0`). -/
def amitNeedBit : UInt64 := 0x8000000000000000

/-- Verified ARiSCA acceptance return code (`AR_ACCEPT = 20`). -/
def ariscaAcceptRc : UInt64 := 20

/-- Allocate an unzeroed scratch `ByteArray` of `n` bytes (lazy page commit). -/
@[extern c inline "lean_alloc_sarray(1, #1, #1)"]
opaque allocWorkBuf (n : USize) : ByteArray

/-- Header-free `@[extern c inline]` call to verified `bv_solve_bytes_art`.
Returns `(rc, work)` with `rc == 20` on verified accept, `0` otherwise. -/
@[extern c inline "({
  extern uint64_t bv_solve_bytes_art(
      const uint8_t*, uint64_t, const uint8_t*, uint64_t, uint8_t*, uint64_t);
  lean_object *orig_w = #3;
  lean_object *w = orig_w;
  size_t wl = lean_sarray_size(w);
  lean_object *res;
  if (wl < (size_t)(64u + 16384u)) {
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint64(0ULL));
    lean_ctor_set(pair, 1, w);
    res = lean_io_result_mk_ok(pair);
  } else {
    int alias = (w == #1 || w == #2);
    if (alias) {
      w = lean_alloc_sarray(1, wl, wl);
    } else if (!lean_is_exclusive(w)) {
      w = lean_copy_sarray(w, lean_sarray_capacity(w));
    }
    const uint8_t *pp = lean_sarray_cptr(#1);
    size_t pl = lean_sarray_size(#1);
    const uint8_t *ap = lean_sarray_cptr(#2);
    size_t al = lean_sarray_size(#2);
    uintptr_t raw_addr = (uintptr_t)lean_sarray_cptr(w);
    uintptr_t aligned = (raw_addr + (uintptr_t)63u) & ~(uintptr_t)63u;
    size_t work_cap = wl - 64u;
    uint8_t *wp = (uint8_t*)aligned;
    if ((uintptr_t)pp + pl < (uintptr_t)pp ||
        (uintptr_t)ap + al < (uintptr_t)ap ||
        aligned + work_cap < aligned) {
      lean_dec_ref(w);
      if (alias) lean_dec_ref(orig_w);
      res = lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string(\"arisca: bv_solve_bytes_art buffer address wraparound\")));
    } else {
      __builtin_memset(wp, 0, 4096u);
      uint64_t rc = bv_solve_bytes_art(
        pp, (uint64_t)pl, ap, (uint64_t)al, wp, (uint64_t)work_cap);
      if (alias) lean_dec_ref(orig_w);
      uint64_t out_rc = (rc == 20ULL) ? 20ULL : 0ULL;
      lean_object *pair = lean_alloc_ctor(0, 2, 0);
      lean_ctor_set(pair, 0, lean_box_uint64(out_rc));
      lean_ctor_set(pair, 1, w);
      res = lean_io_result_mk_ok(pair);
    }
  }
  res;
})"]
opaque bvSolveBytesArtRaw (prog : @& ByteArray) (art : @& ByteArray)
    (work : ByteArray) : IO (UInt64 × ByteArray)

/-- Header-free `@[extern c inline]` call to verified `bv_bitblast_to_amit`.
When `out.size == 0`, passes `(NULL, 0)` to query the required output byte size
(`need | amitNeedBit`). Returns `(rc, work, out)`. -/
@[extern c inline "({
  extern uint64_t bv_bitblast_to_amit(
      const uint8_t*, uint64_t, uint8_t*, uint64_t, uint8_t*, uint64_t);
  lean_object *orig_w = #2;
  lean_object *orig_o = #3;
  lean_object *w = orig_w;
  lean_object *o = orig_o;
  size_t wl = lean_sarray_size(w);
  size_t ol = lean_sarray_size(o);
  lean_object *res;
  if (wl < (size_t)(64u + 16384u)) {
    lean_object *p2 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p2, 0, w);
    lean_ctor_set(p2, 1, o);
    lean_object *p1 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p1, 0, lean_box_uint64(0ULL));
    lean_ctor_set(p1, 1, p2);
    res = lean_io_result_mk_ok(p1);
  } else {
    int w_alias = (orig_w == #1 || orig_w == orig_o);
    if (w_alias) {
      w = lean_alloc_sarray(1, wl, wl);
    } else if (!lean_is_exclusive(w)) {
      w = lean_copy_sarray(w, lean_sarray_capacity(w));
    }
    int o_alias = 0;
    uint8_t *op = (uint8_t*)0;
    if (ol > 0u) {
      o_alias = (orig_o == #1 || orig_o == orig_w);
      if (o_alias) {
        o = lean_alloc_sarray(1, ol, ol);
      } else if (!lean_is_exclusive(o)) {
        o = lean_copy_sarray(o, lean_sarray_capacity(o));
      }
      op = lean_sarray_cptr(o);
    }
    const uint8_t *pp = lean_sarray_cptr(#1);
    size_t pl = lean_sarray_size(#1);
    uintptr_t raw_addr = (uintptr_t)lean_sarray_cptr(w);
    uintptr_t aligned = (raw_addr + (uintptr_t)63u) & ~(uintptr_t)63u;
    size_t work_cap = wl - 64u;
    uint8_t *wp = (uint8_t*)aligned;
    if ((uintptr_t)pp + pl < (uintptr_t)pp ||
        aligned + work_cap < aligned ||
        (ol > 0u && (uintptr_t)op + ol < (uintptr_t)op)) {
      lean_dec_ref(w);
      if (w_alias) lean_dec_ref(orig_w);
      lean_dec_ref(o);
      if (o_alias) lean_dec_ref(orig_o);
      res = lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string(\"arisca: bv_bitblast_to_amit buffer address wraparound\")));
    } else {
      uint64_t rc = bv_bitblast_to_amit(
        pp, (uint64_t)pl, wp, (uint64_t)work_cap, op, (uint64_t)ol);
      if (w_alias) lean_dec_ref(orig_w);
      if (o_alias) lean_dec_ref(orig_o);
      lean_object *p2 = lean_alloc_ctor(0, 2, 0);
      lean_ctor_set(p2, 0, w);
      lean_ctor_set(p2, 1, o);
      lean_object *p1 = lean_alloc_ctor(0, 2, 0);
      lean_ctor_set(p1, 0, lean_box_uint64(rc));
      lean_ctor_set(p1, 1, p2);
      res = lean_io_result_mk_ok(p1);
    }
  }
  res;
})"]
opaque bvBitblastToAmitRaw (prog : @& ByteArray) (work : ByteArray)
    (out : ByteArray) : IO (UInt64 × ByteArray × ByteArray)

/-- Header-free `@[extern c inline]` call to verified `arisca_check_bytes`.
Returns `(rc, work)` with `rc == 20` on verified accept, `0` otherwise. -/
@[extern c inline "({
  extern uint64_t arisca_check_bytes(
      const uint8_t*, uint64_t, const uint8_t*, uint64_t, uint8_t*, uint64_t);
  lean_object *orig_w = #3;
  lean_object *w = orig_w;
  size_t wl = lean_sarray_size(w);
  lean_object *res;
  if (wl < 64u) {
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint64(0ULL));
    lean_ctor_set(pair, 1, w);
    res = lean_io_result_mk_ok(pair);
  } else {
    int alias = (w == #1 || w == #2);
    if (alias) {
      w = lean_alloc_sarray(1, wl, wl);
    } else if (!lean_is_exclusive(w)) {
      w = lean_copy_sarray(w, lean_sarray_capacity(w));
    }
    const uint8_t *gp = lean_sarray_cptr(#1);
    size_t gl = lean_sarray_size(#1);
    const uint8_t *ap = lean_sarray_cptr(#2);
    size_t al = lean_sarray_size(#2);
    uintptr_t raw_addr = (uintptr_t)lean_sarray_cptr(w);
    uintptr_t aligned = (raw_addr + (uintptr_t)63u) & ~(uintptr_t)63u;
    size_t work_cap = wl - 64u;
    uint8_t *wp = (uint8_t*)aligned;
    if ((uintptr_t)gp + gl < (uintptr_t)gp ||
        (uintptr_t)ap + al < (uintptr_t)ap ||
        aligned + work_cap < aligned) {
      lean_dec_ref(w);
      if (alias) lean_dec_ref(orig_w);
      res = lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string(\"arisca: arisca_check_bytes buffer address wraparound\")));
    } else {
      uint64_t rc = arisca_check_bytes(
        gp, (uint64_t)gl, ap, (uint64_t)al, wp, (uint64_t)work_cap);
      if (alias) lean_dec_ref(orig_w);
      lean_object *pair = lean_alloc_ctor(0, 2, 0);
      lean_ctor_set(pair, 0, lean_box_uint64(rc));
      lean_ctor_set(pair, 1, w);
      res = lean_io_result_mk_ok(pair);
    }
  }
  res;
})"]
opaque ariscaCheckBytesRaw (aig : @& ByteArray) (art : @& ByteArray)
    (work : ByteArray) : IO (UInt64 × ByteArray)

/-- Header-free `@[extern c inline]` call to verified `arisca_check_amit_bytes`.
Returns `(rc, work)` with `rc == 20` on verified accept, `0` otherwise. -/
@[extern c inline "({
  extern uint64_t arisca_check_amit_bytes(
      const uint8_t*, uint64_t, const uint8_t*, uint64_t, uint8_t*, uint64_t);
  lean_object *orig_w = #3;
  lean_object *w = orig_w;
  size_t wl = lean_sarray_size(w);
  lean_object *res;
  if (wl < 64u) {
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint64(0ULL));
    lean_ctor_set(pair, 1, w);
    res = lean_io_result_mk_ok(pair);
  } else {
    int alias = (w == #1 || w == #2);
    if (alias) {
      w = lean_alloc_sarray(1, wl, wl);
    } else if (!lean_is_exclusive(w)) {
      w = lean_copy_sarray(w, lean_sarray_capacity(w));
    }
    const uint8_t *mp = lean_sarray_cptr(#1);
    size_t ml = lean_sarray_size(#1);
    const uint8_t *ap = lean_sarray_cptr(#2);
    size_t al = lean_sarray_size(#2);
    uintptr_t raw_addr = (uintptr_t)lean_sarray_cptr(w);
    uintptr_t aligned = (raw_addr + (uintptr_t)63u) & ~(uintptr_t)63u;
    size_t work_cap = wl - 64u;
    uint8_t *wp = (uint8_t*)aligned;
    if ((uintptr_t)mp + ml < (uintptr_t)mp ||
        (uintptr_t)ap + al < (uintptr_t)ap ||
        aligned + work_cap < aligned) {
      lean_dec_ref(w);
      if (alias) lean_dec_ref(orig_w);
      res = lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string(\"arisca: arisca_check_amit_bytes buffer address wraparound\")));
    } else {
      uint64_t rc = arisca_check_amit_bytes(
        mp, (uint64_t)ml, ap, (uint64_t)al, wp, (uint64_t)work_cap);
      if (alias) lean_dec_ref(orig_w);
      lean_object *pair = lean_alloc_ctor(0, 2, 0);
      lean_ctor_set(pair, 0, lean_box_uint64(rc));
      lean_ctor_set(pair, 1, w);
      res = lean_io_result_mk_ok(pair);
    }
  }
  res;
})"]
opaque ariscaCheckAmitBytesRaw (amit : @& ByteArray) (art : @& ByteArray)
    (work : ByteArray) : IO (UInt64 × ByteArray)

/-- Check `BVP1` miter `prog` against an `ART v1.5` certificate `art` using verified
`bv_solve_bytes_art`. Returns `(accepted, reusedWork)`. -/
def solveBVBytesArt (prog : @& ByteArray) (art : @& ByteArray)
    (work : ByteArray) : IO (Bool × ByteArray) := do
  let (rc, work') ← bvSolveBytesArtRaw prog art work
  return (rc == ariscaAcceptRc, work')

/-- Bitblast a `BVP1` miter `prog` into `AMIT` v1 wire bytes using verified `bv_bitblast_to_amit`,
matching the former `leanqbe_bitblast_to_amit` C shim with zero `malloc`/`free`. -/
def bvBitblastToAmit (prog : @& ByteArray)
    (workBytes : USize := defaultAmitWorkBytes) : IO (Option ByteArray) := do
  if prog.size < 32 || (prog.size &&& 3) != 0 then
    return none
  let minSz := (alignPad + minWorkBytes).toUSize
  let work := allocWorkBuf (if workBytes < minSz then minSz else workBytes)
  let (q, work, _) ← bvBitblastToAmitRaw prog work ByteArray.empty
  if (q &&& amitNeedBit) == 0 then
    return none
  let need := q &&& (~~~amitNeedBit)
  if need == 0 || need > maxAmitOutBytes then
    return none
  let out := allocWorkBuf need.toUSize
  let (written, _, out) ← bvBitblastToAmitRaw prog work out
  if written != need then
    return none
  return some out

/-- Check an AIGER binary miter `aig` + `ART v1.5` certificate `art` via verified
`arisca_check_bytes`. Returns `(accepted, reusedWork)`. -/
def ariscaCheckBytes (aig : @& ByteArray) (art : @& ByteArray)
    (work : ByteArray) : IO (Bool × ByteArray) := do
  let (rc, work') ← ariscaCheckBytesRaw aig art work
  return (rc == ariscaAcceptRc, work')

/-- Check an `AMIT` v1 miter `amit` + `ART v1.5` certificate `art` via verified
`arisca_check_amit_bytes`. Returns `(accepted, reusedWork)`. -/
def ariscaCheckAmitBytes (amit : @& ByteArray) (art : @& ByteArray)
    (work : ByteArray) : IO (Bool × ByteArray) := do
  let (rc, work') ← ariscaCheckAmitBytesRaw amit art work
  return (rc == ariscaAcceptRc, work')

end BvDecideQbe.AriscaFFI
