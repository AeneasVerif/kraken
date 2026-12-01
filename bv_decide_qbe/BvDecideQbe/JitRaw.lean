module

/-!
# Header-Free Precompiled W^X JIT Primitives (`BvDecideQbe.JitRaw`)

Zero-`LeanQbe`-dependency leaf module compiled with `precompileModules := true` so `#eval`
and tactics load only this single tiny native dynlib without triggering a shared-library
build of `LeanQbe`.

Contains:
- Header-free `@[extern c inline]` W^X `mmap`/`mprotect`/`munmap`/`memcpy`/`memcmp` primitives
  (no `.c` files, no host headers, no host `cc`/GNU `as`/linker).
- CoW-exclusive, alias-safe 1-, 5-, 5-aligned-, and 6-argument `ByteArray` call stubs.
- Process-lifetime bounded RX mapping cache (`initialize` runs natively in both `#eval`
  and compiled executables).
-/

set_option autoImplicit false

public section

namespace BvDecideQbe.JitRaw

/-! ## 1. Host Platform Configuration -/

/-- Compiled C host architecture tag (`1` = x86-64, `2` = AArch64, `0` = unsupported).
Uses C99 `%:` preprocessor digraphs so Lean's `@[extern c inline]` `#n` substitution
preserves the compile-time `#if` directives verbatim. -/
@[extern c inline "({
  (void)#1;
%:if defined(__aarch64__)
  (uint8_t)2;
%:elif defined(__x86_64__)
  (uint8_t)1;
%:else
  (uint8_t)0;
%:endif
})"]
opaque compiledHostArchTag (u : Unit) : UInt8

/-- Whether host CPU target is AArch64 (`true`) or SysV x86-64 (`false`),
preferring the C compile-time macro check (`__aarch64__` vs `__x86_64__`). -/
def isHostAArch64 : Bool :=
  let tag := compiledHostArchTag ()
  if tag == 2 then
    true
  else if tag == 1 then
    false
  else
    System.Platform.target.startsWith "aarch64" ||
      System.Platform.target.startsWith "arm64"

/-- SysV x86-64 / AAPCS64 POSIX hosts are supported; Win64 and unknown arches are rejected. -/
def isSupportedHost : Bool :=
  !System.Platform.isWindows &&
    (compiledHostArchTag () == 1 || compiledHostArchTag () == 2)

/-- OS `mmap` flags: Linux `MAP_PRIVATE|MAP_ANON = 0x22`;
macOS `0x1002` (+ `MAP_JIT 0x800` on arm64). -/
def hostMapFlags : UInt32 :=
  if System.Platform.isOSX then
    if isHostAArch64 then 0x1802 else 0x1002
  else
    0x22

/-- Non-zero on Apple Silicon macOS where `MAP_JIT` is required instead of RW->RX `mprotect`. -/
def hostUseMapJit : UInt8 :=
  if System.Platform.isOSX && isHostAArch64 then 1 else 0

/-! ## 2. Header-Free `@[extern c inline]` Low-Level Primitives -/

/-- Map `code` into W^X `PROT_READ|PROT_EXEC` memory:
- Verifies `archTag` matches compiled host arch (`__x86_64__` = 1, `__aarch64__` = 2) before `mmap`.
- On macOS AArch64 (`__APPLE__ && __aarch64__`): uses `MAP_JIT`,
  `pthread_jit_write_protect_np(0/1)`, `sys_icache_invalidate`, and `memcmp` readback.
- On Linux/Intel: uses `mmap(RW)` -> `memcpy` -> `mprotect(RX)` -> `memcmp` readback,
  plus `__builtin___clear_cache` on `__aarch64__`.
- Enforces `< 2^63` address-range check (O3). -/
@[extern c inline "({
  extern void *mmap(void*, size_t, int, int, int, long);
  extern int mprotect(void*, size_t, int);
  extern int munmap(void*, size_t);
  extern void *memcpy(void*, const void*, size_t);
  extern int memcmp(const void*, const void*, size_t);
  size_t n = lean_sarray_size(#1);
  int jit = (int)#3;
  uint8_t req_arch = #4;
  uint8_t compiled_arch =
%:if defined(__aarch64__)
    (uint8_t)2;
%:elif defined(__x86_64__)
    (uint8_t)1;
%:else
    (uint8_t)0;
%:endif
  lean_object *res;
  if (compiled_arch == 0 || req_arch != compiled_arch) {
    res = lean_io_result_mk_error(lean_mk_io_user_error(
      lean_mk_string(\"jit: image arch does not match compiled host architecture\")));
  } else if (n == 0) {
    res = lean_io_result_mk_error(lean_mk_io_user_error(
      lean_mk_string(\"jit: empty code image\")));
  } else {
%:if defined(__APPLE__) && defined(__aarch64__)
    extern void pthread_jit_write_protect_np(int);
    extern void sys_icache_invalidate(void*, size_t);
    int mflags = (int)#2 | (jit ? 0x0800 : 0);
    void *p = mmap((void*)0, n, 7, mflags, -1, 0);
    if (p == (void*)(-1)) {
      res = lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(
        \"jit: mmap MAP_JIT failed (macOS hardened runtime / allow-jit denied?)\")));
    } else {
      uintptr_t base = (uintptr_t)p;
      uintptr_t end = base + (uintptr_t)n;
      if (end < base || end >= ((uintptr_t)1 << 63)) {
        munmap(p, n);
        res = lean_io_result_mk_error(lean_mk_io_user_error(
          lean_mk_string(\"jit: mapped address range exceeds 2^63\")));
      } else {
        pthread_jit_write_protect_np(0);
        memcpy(p, lean_sarray_cptr(#1), n);
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(p, n);
        if (memcmp(p, lean_sarray_cptr(#1), n) != 0) {
          munmap(p, n);
          res = lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string(\"jit: RX readback verification mismatch\")));
        } else {
          res = lean_io_result_mk_ok(lean_box_usize((size_t)base));
        }
      }
    }
%:else
    (void)jit;
    void *p = mmap((void*)0, n, 3, (int)#2, -1, 0);
    if (p == (void*)(-1)) {
      res = lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string(\"jit: mmap failed\")));
    } else {
      uintptr_t base = (uintptr_t)p;
      uintptr_t end = base + (uintptr_t)n;
      if (end < base || end >= ((uintptr_t)1 << 63)) {
        munmap(p, n);
        res = lean_io_result_mk_error(lean_mk_io_user_error(
          lean_mk_string(\"jit: mapped address range exceeds 2^63\")));
      } else {
        memcpy(p, lean_sarray_cptr(#1), n);
        if (mprotect(p, n, 5) != 0) {
          munmap(p, n);
          res = lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string(\"jit: mprotect RX denied (W^X policy?)\")));
        } else if (memcmp(p, lean_sarray_cptr(#1), n) != 0) {
          munmap(p, n);
          res = lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string(\"jit: RX readback verification mismatch\")));
        } else {
%:if defined(__aarch64__)
          __builtin___clear_cache((char*)p, (char*)p + n);
%:endif
          res = lean_io_result_mk_ok(lean_box_usize((size_t)base));
        }
      }
    }
%:endif
  }
  res;
})"]
opaque mapRxRaw (code : @& ByteArray) (flags : UInt32) (mapJit : UInt8)
    (archTag : UInt8) : IO USize

/-- Release an RX mapping created by `mapRxRaw`. -/
@[extern c inline "({
  extern int munmap(void*, size_t);
  lean_object *res;
  if (#1 != 0 && #2 != 0 && munmap((void*)#1, #2) != 0) {
    res = lean_io_result_mk_error(lean_mk_io_user_error(
      lean_mk_string(\"jit: munmap failed\")));
  } else {
    res = lean_io_result_mk_ok(lean_box(0));
  }
  res;
})"]
opaque unmapRxRaw (base len : USize) : IO Unit

/-- Allocate an uninitialized scratch `ByteArray` of `n` bytes (lazy page commit). -/
@[extern c inline "lean_alloc_sarray(1, #1, #1)"]
opaque allocWorkBuf (n : USize) : ByteArray

/-- Return the underlying byte pointer address of `buf` (for exclusivity/alignment checks). -/
@[extern c inline "lean_io_result_mk_ok(lean_box_usize((size_t)lean_sarray_cptr(#1)))"]
opaque byteArrayPtr (buf : @& ByteArray) : IO USize

/-- Call a 1-buffer kernel `void f(uint8_t *buf, size_t len)` with CoW exclusivity. -/
@[extern c inline "({
  lean_object *b = #2;
  if (!lean_is_exclusive(b)) {
    b = lean_copy_sarray(b, lean_sarray_capacity(b));
  }
  uint8_t *bp = lean_sarray_cptr(b);
  size_t bl = lean_sarray_size(b);
  lean_object *res;
  if ((uintptr_t)bp + bl < (uintptr_t)bp) {
    lean_dec_ref(b);
    res = lean_io_result_mk_error(lean_mk_io_user_error(
      lean_mk_string(\"jit: call1 buffer address wraparound\")));
  } else {
    ((void (*)(uint8_t*, size_t))(#1))(bp, bl);
    res = lean_io_result_mk_ok(b);
  }
  res;
})"]
opaque call1BufRaw (fn : USize) (buf : ByteArray) : IO ByteArray

/-- Call a 5-arg solver entry `u64 f(inp, inp_len, work, work_len, fuel)` with CoW
exclusivity and input-vs-work pointer alias isolation. -/
@[extern c inline "({
  extern void *memcpy(void*, const void*, size_t);
  lean_object *orig_w = #3;
  lean_object *w = orig_w;
  int alias = (w == #2);
  if (alias) {
    size_t sz = lean_sarray_size(w);
    lean_object *nw = lean_alloc_sarray(1, sz, sz);
    if (sz != 0) {
      memcpy(lean_sarray_cptr(nw), lean_sarray_cptr(w), sz);
    }
    w = nw;
  } else if (!lean_is_exclusive(w)) {
    w = lean_copy_sarray(w, lean_sarray_capacity(w));
  }
  const uint8_t *ip = lean_sarray_cptr(#2);
  size_t il = lean_sarray_size(#2);
  uint8_t *wp = lean_sarray_cptr(w);
  size_t wl = lean_sarray_size(w);
  lean_object *res;
  if ((uintptr_t)ip + il < (uintptr_t)ip || (uintptr_t)wp + wl < (uintptr_t)wp) {
    lean_dec_ref(w);
    if (alias) lean_dec_ref(orig_w);
    res = lean_io_result_mk_error(lean_mk_io_user_error(
      lean_mk_string(\"jit: call5 buffer address wraparound\")));
  } else {
    uint64_t rc =
      ((uint64_t (*)(const uint8_t*, uint64_t, uint8_t*, uint64_t, uint64_t))(#1))(
        ip, (uint64_t)il, wp, (uint64_t)wl, #4);
    if (alias) lean_dec_ref(orig_w);
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint64(rc));
    lean_ctor_set(pair, 1, w);
    res = lean_io_result_mk_ok(pair);
  }
  res;
})"]
opaque call5BytesRaw (fn : USize) (inp : @& ByteArray) (work : ByteArray)
    (fuel : UInt64) : IO (UInt64 × ByteArray)

/-- Call a 5-arg solver entry with 64-byte aligned `work` and `hdrZeroBytes` zeroed prefix.
Returns `(rc, alignOff, workAddr, work)`. -/
@[extern c inline "({
  lean_object *orig_w = #3;
  lean_object *w = orig_w;
  size_t wl = lean_sarray_size(w);
  size_t hdr_zero = #5;
  lean_object *res;
  if (wl < 64u || hdr_zero > wl - 64u) {
    lean_dec_ref(orig_w);
    res = lean_io_result_mk_error(lean_mk_io_user_error(
      lean_mk_string(\"jit: call5Aligned work buffer smaller than alignment + header\")));
  } else {
    int alias = (w == #2);
    if (alias) {
      w = lean_alloc_sarray(1, wl, wl);
    } else if (!lean_is_exclusive(w)) {
      w = lean_copy_sarray(w, lean_sarray_capacity(w));
    }
    const uint8_t *ip = lean_sarray_cptr(#2);
    size_t il = lean_sarray_size(#2);
    uintptr_t raw_addr = (uintptr_t)lean_sarray_cptr(w);
    uintptr_t aligned = (raw_addr + (uintptr_t)63u) & ~(uintptr_t)63u;
    size_t align_off = (size_t)(aligned - raw_addr);
    size_t work_cap = wl - 64u;
    uint8_t *wp = (uint8_t*)aligned;
    if ((uintptr_t)ip + il < (uintptr_t)ip || aligned + work_cap < aligned) {
      lean_dec_ref(w);
      if (alias) lean_dec_ref(orig_w);
      res = lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string(\"jit: call5Aligned buffer address wraparound\")));
    } else {
      if (hdr_zero != 0) {
        __builtin_memset(wp, 0, hdr_zero);
      }
      uint64_t rc =
        ((uint64_t (*)(const uint8_t*, uint64_t, uint8_t*, uint64_t, uint64_t))(#1))(
          ip, (uint64_t)il, wp, (uint64_t)work_cap, #4);
      if (alias) lean_dec_ref(orig_w);
      lean_object *p3 = lean_alloc_ctor(0, 2, 0);
      lean_ctor_set(p3, 0, lean_box_usize((size_t)aligned));
      lean_ctor_set(p3, 1, w);
      lean_object *p2 = lean_alloc_ctor(0, 2, 0);
      lean_ctor_set(p2, 0, lean_box_usize(align_off));
      lean_ctor_set(p2, 1, p3);
      lean_object *p1 = lean_alloc_ctor(0, 2, 0);
      lean_ctor_set(p1, 0, lean_box_uint64(rc));
      lean_ctor_set(p1, 1, p2);
      res = lean_io_result_mk_ok(p1);
    }
  }
  res;
})"]
opaque call5BytesAlignedRaw (fn : USize) (inp : @& ByteArray) (work : ByteArray)
    (fuel : UInt64) (hdrZeroBytes : USize) : IO (UInt64 × USize × USize × ByteArray)

/-- Call a 6-arg checker entry `u64 f(a, a_len, b, b_len, work, work_len)` with CoW
exclusivity, pointer alias isolation, and 8-byte alignment check on `work`. -/
@[extern c inline "({
  extern void *memcpy(void*, const void*, size_t);
  lean_object *orig_w = #4;
  lean_object *w = orig_w;
  int alias = (w == #2 || w == #3);
  if (alias) {
    size_t sz = lean_sarray_size(w);
    lean_object *nw = lean_alloc_sarray(1, sz, sz);
    if (sz != 0) {
      memcpy(lean_sarray_cptr(nw), lean_sarray_cptr(w), sz);
    }
    w = nw;
  } else if (!lean_is_exclusive(w)) {
    w = lean_copy_sarray(w, lean_sarray_capacity(w));
  }
  const uint8_t *ap = lean_sarray_cptr(#2);
  size_t al = lean_sarray_size(#2);
  const uint8_t *bp = lean_sarray_cptr(#3);
  size_t bl = lean_sarray_size(#3);
  uint8_t *wp = lean_sarray_cptr(w);
  size_t wl = lean_sarray_size(w);
  lean_object *res;
  if (((uintptr_t)wp & (uintptr_t)7u) != 0) {
    lean_dec_ref(w);
    if (alias) lean_dec_ref(orig_w);
    res = lean_io_result_mk_error(lean_mk_io_user_error(
      lean_mk_string(\"jit: call6 work buffer not 8-byte aligned\")));
  } else if ((uintptr_t)ap + al < (uintptr_t)ap ||
             (uintptr_t)bp + bl < (uintptr_t)bp ||
             (uintptr_t)wp + wl < (uintptr_t)wp) {
    lean_dec_ref(w);
    if (alias) lean_dec_ref(orig_w);
    res = lean_io_result_mk_error(lean_mk_io_user_error(
      lean_mk_string(\"jit: call6 buffer address wraparound\")));
  } else {
    uint64_t rc = ((uint64_t (*)(
        const uint8_t*, uint64_t, const uint8_t*, uint64_t, uint8_t*, uint64_t))(#1))(
      ap, (uint64_t)al, bp, (uint64_t)bl, wp, (uint64_t)wl);
    if (alias) lean_dec_ref(orig_w);
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint64(rc));
    lean_ctor_set(pair, 1, w);
    res = lean_io_result_mk_ok(pair);
  }
  res;
})"]
opaque call6BytesRaw (fn : USize) (a : @& ByteArray) (b : @& ByteArray)
    (work : ByteArray) : IO (UInt64 × ByteArray)

/-- Call a 6-arg bundled ARiSCA entry
`u64 bv_solve_bytes_arisca(prog, prog_len, vm_ctx, fuel, work, work_cap)` with 3-way pointer
alias isolation (`prog`, `wmem`, `work`), CoW exclusivity, 64-byte alignment, wraparound guards,
`[0 .. 0x110000)` low-memory reset, and stack-local `vm_ctx[3]`. -/
@[extern c inline "({
  lean_object *orig_m = #3;
  lean_object *orig_w = #6;
  lean_object *m = orig_m;
  lean_object *w = orig_w;
  size_t ml = lean_sarray_size(m);
  size_t wl = lean_sarray_size(w);
  lean_object *res;
  if (ml < (size_t)(64u + 0x120000u) || wl < (size_t)(64u + 16384u)) {
    lean_object *p2 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p2, 0, m);
    lean_ctor_set(p2, 1, w);
    lean_object *p1 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p1, 0, lean_box_uint64(0ULL));
    lean_ctor_set(p1, 1, p2);
    res = lean_io_result_mk_ok(p1);
  } else {
    int m_alias = (orig_m == #2 || orig_m == orig_w);
    int m_uniq = lean_is_exclusive(m) ||
      (lean_is_mt(m) &&
        atomic_load_explicit(lean_get_rc_mt_addr(m), memory_order_acquire) == -1);
    if (m_alias) {
      m = lean_alloc_sarray(1, ml, ml);
    } else if (!m_uniq) {
      m = lean_copy_sarray(m, lean_sarray_capacity(m));
    }
    int w_alias = (orig_w == #2 || orig_w == orig_m);
    int w_uniq = lean_is_exclusive(w) ||
      (lean_is_mt(w) &&
        atomic_load_explicit(lean_get_rc_mt_addr(w), memory_order_acquire) == -1);
    if (w_alias) {
      w = lean_alloc_sarray(1, wl, wl);
    } else if (!w_uniq) {
      w = lean_copy_sarray(w, lean_sarray_capacity(w));
    }
    const uint8_t *pp = lean_sarray_cptr(#2);
    size_t pl = lean_sarray_size(#2);
    uintptr_t m_raw = (uintptr_t)lean_sarray_cptr(m);
    uintptr_t m_aligned = (m_raw + (uintptr_t)63u) & ~(uintptr_t)63u;
    size_t mem_cap_raw = ml - 64u;
    uint64_t mem_cap = (uint64_t)mem_cap_raw;
    if (mem_cap > 0xFFFF0000ULL) mem_cap = 0xFFFF0000ULL;
    uint64_t mem_len = (#4 <= mem_cap) ? #4 : mem_cap;
    mem_len &= ~65535ULL;
    uintptr_t w_raw = (uintptr_t)lean_sarray_cptr(w);
    uintptr_t w_aligned = (w_raw + (uintptr_t)63u) & ~(uintptr_t)63u;
    size_t work_cap = wl - 64u;
    if ((uintptr_t)pp + pl < (uintptr_t)pp ||
        m_aligned + (size_t)mem_cap < m_aligned ||
        w_aligned + work_cap < w_aligned) {
      lean_dec_ref(m);
      if (m_alias) lean_dec_ref(orig_m);
      lean_dec_ref(w);
      if (w_alias) lean_dec_ref(orig_w);
      res = lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string(\"jit: call6Arisca buffer address wraparound\")));
    } else if (mem_len < 0x120000ULL) {
      if (m_alias) lean_dec_ref(orig_m);
      if (w_alias) lean_dec_ref(orig_w);
      lean_object *p2 = lean_alloc_ctor(0, 2, 0);
      lean_ctor_set(p2, 0, m);
      lean_ctor_set(p2, 1, w);
      lean_object *p1 = lean_alloc_ctor(0, 2, 0);
      lean_ctor_set(p1, 0, lean_box_uint64(0ULL));
      lean_ctor_set(p1, 1, p2);
      res = lean_io_result_mk_ok(p1);
    } else {
      __builtin_memset((void*)m_aligned, 0, 0x110000u);
      uint64_t vm_ctx[3];
      vm_ctx[0] = (uint64_t)m_aligned;
      vm_ctx[1] = mem_len;
      vm_ctx[2] = mem_cap;
      uint64_t rc = ((uint64_t (*)(
          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t))(#1))(
        (uint64_t)(uintptr_t)pp, (uint64_t)pl,
        (uint64_t)(uintptr_t)vm_ctx, #5,
        (uint64_t)w_aligned, (uint64_t)work_cap);
      if (m_alias) lean_dec_ref(orig_m);
      if (w_alias) lean_dec_ref(orig_w);
      uint64_t out_rc = (rc == 20ULL) ? 20ULL : 0ULL;
      lean_object *p2 = lean_alloc_ctor(0, 2, 0);
      lean_ctor_set(p2, 0, m);
      lean_ctor_set(p2, 1, w);
      lean_object *p1 = lean_alloc_ctor(0, 2, 0);
      lean_ctor_set(p1, 0, lean_box_uint64(out_rc));
      lean_ctor_set(p1, 1, p2);
      res = lean_io_result_mk_ok(p1);
    }
  }
  res;
})"]
opaque call6AriscaRaw (fn : USize) (prog : @& ByteArray) (wmem : ByteArray)
    (memInitLen : UInt64) (fuel : UInt64) (work : ByteArray) :
    IO (UInt64 × ByteArray × ByteArray)

/-- Return `true` iff `n` is an immediate unboxed scalar `Nat` (`< 2^63`), `false` iff heap MPZ.
Used to verify canonical `Nat` representation returned by `callLimbsRaw`. -/
@[extern c inline "(lean_is_scalar(#1) ? 1 : 0)"]
opaque isScalarNat (n : @& Nat) : Bool

/-- Buffer ABI B: invoke a pinned RX pure fixed-limb kernel
`void f(uint64_t *r, const uint64_t *a, const uint64_t *b)` on zero-padded 8-byte aligned
limb buffers (`na, nb, nr <= 64`, enforced in Lean before calling) and return a canonical
`Nat` (unboxed scalar via `lean_uint64_to_nat` when normalized limb count `<= 1`, else
`lean_alloc_mpz`, freeing all temporary GMP `mpz_t` allocations). -/
@[extern c inline "({
  extern void *memcpy(void*, const void*, size_t);
  extern void lean_extract_mpz_value(lean_object*, void*);
  extern lean_object *lean_alloc_mpz(void*);
  extern void __gmpz_init(void*);
  extern void __gmpz_clear(void*);
  extern size_t __gmpz_size(const void*);
  extern const uint64_t *__gmpz_limbs_read(const void*);
  extern uint64_t *__gmpz_limbs_write(void*, long);
  extern void __gmpz_limbs_finish(void*, long);
  size_t na = #2;
  size_t nb = #3;
  size_t nr = #4;
  lean_object *res;
  if (na > 64u || nb > 64u || nr > 64u || #1 == 0) {
    res = lean_box(0);
  } else {
    uint64_t ba[64];
    uint64_t bb[64];
    uint64_t br[64];
    if (na != 0) __builtin_memset(ba, 0, na * sizeof(uint64_t));
    if (nb != 0) __builtin_memset(bb, 0, nb * sizeof(uint64_t));
    if (nr != 0) __builtin_memset(br, 0, nr * sizeof(uint64_t));
    if (na != 0) {
      if (lean_is_scalar(#5)) {
        ba[0] = (uint64_t)lean_unbox(#5);
      } else {
        uint64_t za[8];
        __gmpz_init(za);
        lean_extract_mpz_value(#5, za);
        size_t sza = __gmpz_size(za);
        const uint64_t *lpa = __gmpz_limbs_read(za);
        size_t nca = sza < na ? sza : na;
        if (nca != 0) memcpy(ba, lpa, nca * sizeof(uint64_t));
        __gmpz_clear(za);
      }
    }
    if (nb != 0) {
      if (lean_is_scalar(#6)) {
        bb[0] = (uint64_t)lean_unbox(#6);
      } else {
        uint64_t zb[8];
        __gmpz_init(zb);
        lean_extract_mpz_value(#6, zb);
        size_t szb = __gmpz_size(zb);
        const uint64_t *lpb = __gmpz_limbs_read(zb);
        size_t ncb = szb < nb ? szb : nb;
        if (ncb != 0) memcpy(bb, lpb, ncb * sizeof(uint64_t));
        __gmpz_clear(zb);
      }
    }
    ((void (*)(uint64_t*, const uint64_t*, const uint64_t*))(#1))(br, ba, bb);
    size_t nnorm = nr;
    while (nnorm > 0 && br[nnorm - 1] == 0) {
      nnorm--;
    }
    if (nnorm == 0) {
      res = lean_box(0);
    } else if (nnorm == 1) {
      res = lean_uint64_to_nat(br[0]);
    } else {
      uint64_t zr[8];
      __gmpz_init(zr);
      uint64_t *dst = __gmpz_limbs_write(zr, (long)nnorm);
      memcpy(dst, br, nnorm * sizeof(uint64_t));
      __gmpz_limbs_finish(zr, (long)nnorm);
      res = lean_alloc_mpz(zr);
      __gmpz_clear(zr);
    }
  }
  res;
})"]
opaque callLimbsRaw (fn : USize) (na nb nr : USize) (a b : @& Nat) : Nat

/-! ## 3. Native-Speed Hot Loop Helper & Process-Lifetime Bounded RX Cache -/

/-- Run `call1BufRaw` `n` times in compiled native code, returning `(finalBuf, elapsedNs)`. -/
def benchCall1Raw (fn : USize) (buf : ByteArray) (n : Nat) : IO (ByteArray × Nat) := do
  let t0 ← IO.monoNanosNow
  let mut b := buf
  for _ in [:n] do
    b ← call1BufRaw fn b
  let t1 ← IO.monoNanosNow
  return (b, t1 - t0)

/-- Maximum number of simultaneously cached RX mappings in the process cache. -/
def maxJitCacheEntries : Nat := 64

private structure RawCacheEntry where
  archTag : UInt8
  digest : UInt64
  text : ByteArray
  entriesSig : ByteArray
  base : USize
  len : USize
  freedRef : IO.Ref Bool

private structure RawCacheState where
  entries : Array RawCacheEntry := #[]
  hits : Nat := 0
  misses : Nat := 0
  deriving Inhabited

private initialize rawCacheRef : IO.Ref RawCacheState ← IO.mkRef {}

/-- Look up or map an RX page in the bounded process cache keyed by `(digest, text.size)`
with exact `(archTag, text, entriesSig)` verification on hit. Returns `(base, freedRef)`. -/
def mapRxCached (archTag : UInt8) (digest : UInt64) (text : ByteArray)
    (entriesSig : ByteArray) : IO (USize × IO.Ref Bool) := do
  let st ← rawCacheRef.get
  for e in st.entries do
    if e.digest == digest && e.len.toNat == text.size && e.archTag == archTag &&
        e.entriesSig == entriesSig && e.text == text then
      if !(← e.freedRef.get) then
        rawCacheRef.modify fun s => { s with hits := s.hits + 1 }
        return (e.base, e.freedRef)
  let base ← mapRxRaw text hostMapFlags hostUseMapJit archTag
  let freedRef ← IO.mkRef false
  let entry : RawCacheEntry := {
    archTag := archTag
    digest := digest
    text := text
    entriesSig := entriesSig
    base := base
    len := text.size.toUSize
    freedRef := freedRef
  }
  rawCacheRef.modify fun s =>
    let entries' :=
      if s.entries.size < maxJitCacheEntries then s.entries.push entry else s.entries
    { s with entries := entries', misses := s.misses + 1 }
  return (base, freedRef)

/-- Return `(cachedCount, hits, misses)` statistics for the process RX cache. -/
def rawCacheStats : IO (Nat × Nat × Nat) := do
  let st ← rawCacheRef.get
  return (st.entries.size, st.hits, st.misses)

/-- Unmap and clear all process-cached RX mappings. -/
def clearRawCache : IO Unit := do
  let st ← rawCacheRef.modifyGet fun s => (s, {})
  for e in st.entries do
    let already ← e.freedRef.modifyGet fun f => (f, true)
    if !already then
      unmapRxRaw e.base e.len

end BvDecideQbe.JitRaw
