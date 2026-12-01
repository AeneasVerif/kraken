module

public import Std.Sync.Mutex

/-!
# Header-Free Inline FFI Bindings & Reusable `WasmArena` for Verified ARiSCA

Zero-`LeanQbe`-dependency precompiled leaf module invoking the verified-assembler-linked
bundled ARiSCA symbols exported by `libarisca_qbe` (`arisca_host.o` + `arisca_guest.o`):
- `bv_solve_bytes_arisca(prog, prog_len, vm_ctx, fuel, work, work_cap) -> {0, 20}`
- `arisca_check_bytes(aig, aig_len, art, art_len, work, work_len) -> {0, 20}`

Provides:
- `bvSolveBytesAriscaRaw`: header-free `@[extern c inline]` wrapper with 3-way pointer alias
  isolation (`prog`, `wmem`, `work`), CoW exclusivity (`lean_copy_sarray`), 64-byte alignment,
  address-wraparound guards, deterministic `[0 .. 0x110000)` Wasm low-memory reset between calls,
  and stack-local `uint64_t vm_ctx[3]`.
- `Std.Mutex`-guarded process-local reusable `WasmArena` (`gAriscaArena`) eliminating per-call
  `mmap`/`munmap` churn across tactic goals.
- 3-tier escalation (`Tier 1/2/3`, capped by `maxWorkBytes`) matching `WasmAriscaFullFfi.c`.
-/

set_option autoImplicit false

public section

namespace BvDecideQbe.AriscaFFI

/-- Alignment slack bytes reserved at the start of ARiSCA scratch workspaces. -/
def alignPad : Nat := 64

/-- Deterministic low-memory reset prefix (`1.0625 MiB = 0x110000` B) covering
`[0 .. AR_WASM_IN_BASE)`: Normalize `initFlagSlot @ 1016`, `spSlot @ 1020`, `1 MiB` C++
shadow stack, and `.data`/`.bss` statics. -/
def wasmLowMemResetBytes : Nat := 0x110000

/-- Minimum usable Wasm linear memory payload (`0x120000` B = `1.125 MiB`, strictly above
`AR_WASM_IN_BASE`). -/
def minWasmMemBytes : Nat := 0x120000

/-- Minimum host scratch workspace payload required by `bv_solve_bytes_arisca`. -/
def minWorkBytes : Nat := 16384

/-- Maximum Wasm32 linear memory capacity accepted by `arisca_full_solve_and_check_aig`. -/
def maxWasmMemCap : UInt64 := 0xFFFF0000

/-- Default maximum workspace cap (`1 GiB`), matching `QbeContext.maxWorkBytes`. -/
def defaultMaxWorkBytes : UInt64 := 1024 * 1024 * 1024

/-- Verified ARiSCA acceptance return code (`AR_ACCEPT = 20`). -/
def ariscaAcceptRc : UInt64 := 20

private def bvp1Magic : UInt32 := 0x31505642
private def bvp1Version : UInt32 := 1

/-- Resource tier for bundled Wasm-ARiSCA escalation. -/
structure AriscaTier where
  memInitBytes : UInt64
  memCapBytes : UInt64
  workBytes : UInt64
  fuel : UInt64
  deriving Repr, BEq, DecidableEq, Inhabited

/-- 3-tier ARiSCA escalation schedule matching `WasmAriscaFullFfi.c`:
- Tier 1: `(wmem: 32/64 MiB, work: 16 MiB, fuel: 2e9)`
- Tier 2: `(wmem: 256/512 MiB, work: 512 MiB, fuel: 4e9)`
- Tier 3: `(wmem: 512/1024 MiB, work: 1024 MiB, fuel: 16e9)` -/
def ariscaTiers : Array AriscaTier := #[
  { memInitBytes := 32 * 1024 * 1024
    memCapBytes := 64 * 1024 * 1024
    workBytes := 16 * 1024 * 1024
    fuel := 2000000000 },
  { memInitBytes := 256 * 1024 * 1024
    memCapBytes := 512 * 1024 * 1024
    workBytes := 512 * 1024 * 1024
    fuel := 4000000000 },
  { memInitBytes := 512 * 1024 * 1024
    memCapBytes := 1024 * 1024 * 1024
    workBytes := 1024 * 1024 * 1024
    fuel := 16000000000 }
]

/-- Process-local reusable Wasm linear-memory + host scratch workspace arena. -/
structure WasmArena where
  wmem : ByteArray
  work : ByteArray
  deriving Inhabited

/-- Diagnostic counters for ARiSCA FFI invocations and arena reuse. -/
structure AriscaStats where
  calls : Nat := 0
  accepts : Nat := 0
  arenaReuses : Nat := 0
  arenaAllocs : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Allocate an unzeroed scratch `ByteArray` of `n` bytes (lazy page commit). -/
@[extern c inline "lean_alloc_sarray(1, #1, #1)"]
opaque allocWorkBuf (n : USize) : ByteArray

/-- Return the raw data pointer address of `buf` (for reuse/exclusivity testing). -/
@[extern c inline "lean_io_result_mk_ok(lean_box_usize((size_t)lean_sarray_cptr(#1)))"]
opaque byteArrayPtr (buf : @& ByteArray) : IO USize

/-- Header-free `@[extern c inline]` call to verified bundled `bv_solve_bytes_arisca`:
- 3-way pointer alias isolation across `prog` (`#1`), `wmem` (`#2`), and `work` (`#5`).
- CoW exclusivity (`lean_is_exclusive` / `lean_copy_sarray`) on `wmem` and `work`.
- 64-byte alignment + address-wraparound guards on all three buffers.
- Deterministic `[0 .. 0x110000)` low-memory zeroing before every invocation so `__init_data`
  re-initializes `.data`, `.bss`, `spSlot`, and shadow stack cleanly even after a guest trap.
- Stack-local `uint64_t vm_ctx[3] = { mem_base, mem_len, mem_cap }` strictly disjoint from all
  three buffers.
Returns `(rc, wmem', work')` with `rc == 20` on verified accept, `0` otherwise. -/
@[extern c inline "({
  extern uint64_t bv_solve_bytes_arisca(
      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
  lean_object *orig_m = #2;
  lean_object *orig_w = #5;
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
    int m_alias = (orig_m == #1 || orig_m == orig_w);
    int m_uniq = lean_is_exclusive(m) ||
      (lean_is_mt(m) &&
        atomic_load_explicit(lean_get_rc_mt_addr(m), memory_order_acquire) == -1);
    if (m_alias) {
      m = lean_alloc_sarray(1, ml, ml);
    } else if (!m_uniq) {
      m = lean_copy_sarray(m, lean_sarray_capacity(m));
    }
    int w_alias = (orig_w == #1 || orig_w == orig_m);
    int w_uniq = lean_is_exclusive(w) ||
      (lean_is_mt(w) &&
        atomic_load_explicit(lean_get_rc_mt_addr(w), memory_order_acquire) == -1);
    if (w_alias) {
      w = lean_alloc_sarray(1, wl, wl);
    } else if (!w_uniq) {
      w = lean_copy_sarray(w, lean_sarray_capacity(w));
    }
    const uint8_t *pp = lean_sarray_cptr(#1);
    size_t pl = lean_sarray_size(#1);
    uintptr_t m_raw = (uintptr_t)lean_sarray_cptr(m);
    uintptr_t m_aligned = (m_raw + (uintptr_t)63u) & ~(uintptr_t)63u;
    size_t mem_cap_raw = ml - 64u;
    uint64_t mem_cap = (uint64_t)mem_cap_raw;
    if (mem_cap > 0xFFFF0000ULL) mem_cap = 0xFFFF0000ULL;
    uint64_t mem_len = (#3 <= mem_cap) ? #3 : mem_cap;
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
        lean_mk_string(\"arisca: bv_solve_bytes_arisca buffer address wraparound\")));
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
      uint64_t rc = bv_solve_bytes_arisca(
        (uint64_t)(uintptr_t)pp, (uint64_t)pl,
        (uint64_t)(uintptr_t)vm_ctx, #4,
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
opaque bvSolveBytesAriscaRaw (prog : @& ByteArray) (wmem : ByteArray)
    (memInitLen : UInt64) (fuel : UInt64) (work : ByteArray) :
    IO (UInt64 × ByteArray × ByteArray)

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

/-- Check an AIGER binary miter `aig` + `ART v1.5` certificate `art` via verified
`arisca_check_bytes`. Returns `(accepted, reusedWork)`. -/
def ariscaCheckBytes (aig : @& ByteArray) (art : @& ByteArray)
    (work : ByteArray) : IO (Bool × ByteArray) := do
  let (rc, work') ← ariscaCheckBytesRaw aig art work
  return (rc == ariscaAcceptRc, work')

private initialize gAriscaArena : Std.Mutex (Option WasmArena) ← Std.Mutex.new none
private initialize gAriscaStats : Std.Mutex AriscaStats ← Std.Mutex.new {}

/-- Read current process-local ARiSCA invocation and arena reuse counters. -/
def getAriscaStats : IO AriscaStats :=
  gAriscaStats.atomically get

/-- Reset process-local ARiSCA diagnostic counters (for tests). -/
def resetAriscaStats : IO Unit :=
  gAriscaStats.atomically (set ({} : AriscaStats))

/-- Release any cached process-local `WasmArena` buffers (for test teardown / hygiene). -/
def clearAriscaArena : IO Unit :=
  gAriscaArena.atomically (set (none : Option WasmArena))

/-- Inspect cached `WasmArena` sizes and backing addresses without taking ownership. -/
def inspectAriscaArena : IO (Option (Nat × Nat × USize × USize)) :=
  gAriscaArena.atomically do
    match ← get with
    | none => return none
    | some a =>
      let mp ← byteArrayPtr a.wmem
      let wp ← byteArrayPtr a.work
      return some (a.wmem.size, a.work.size, mp, wp)

private def takeAriscaArena : IO (Option WasmArena) :=
  gAriscaArena.atomically (modifyGet fun cur => (cur, (none : Option WasmArena)))

@[noinline] private def recordAriscaCall (reusedAll : Bool) : IO Unit :=
  gAriscaStats.atomically <| modify fun s => {
    s with
    calls := s.calls + 1
    arenaReuses := s.arenaReuses + (if reusedAll then 1 else 0)
    arenaAllocs := s.arenaAllocs + (if reusedAll then 0 else 1)
  }

@[noinline] private def recordAriscaAccept : IO Unit :=
  gAriscaStats.atomically <| modify fun s => { s with accepts := s.accepts + 1 }

private def putAriscaArena (arena : WasmArena) : IO Unit :=
  gAriscaArena.atomically do
    match ← get with
    | none => set (some arena)
    | some existing =>
      if arena.wmem.size + arena.work.size >= existing.wmem.size + existing.work.size then
        set (some arena)

@[inline] private def readU32LE (ba : ByteArray) (off : Nat) : UInt32 :=
  if off + 4 ≤ ba.size then
    let b0 := (ba.get! off).toUInt32
    let b1 := (ba.get! (off + 1)).toUInt32
    let b2 := (ba.get! (off + 2)).toUInt32
    let b3 := (ba.get! (off + 3)).toUInt32
    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
  else
    0

private def hasValidBvp1Header (prog : ByteArray) : Bool :=
  prog.size >= 32 && (prog.size &&& 3) == 0 &&
    readU32LE prog 0 == bvp1Magic && readU32LE prog 4 == bvp1Version

/-- Build deduplicated escalation tiers capped by `maxWorkBytes`. -/
def cappedAriscaTiers (maxWorkBytes : UInt64 := defaultMaxWorkBytes) : Array AriscaTier := Id.run do
  let cap := min maxWasmMemCap maxWorkBytes
  let mut out : Array AriscaTier := #[]
  for t in ariscaTiers do
    let effCap := min t.memCapBytes cap
    let effWork := min t.workBytes cap
    let effInit := (min t.memInitBytes effCap) &&& (~~~(65535 : UInt64))
    if effCap.toNat >= minWasmMemBytes && effInit.toNat >= minWasmMemBytes &&
        effWork.toNat >= minWorkBytes then
      let cur : AriscaTier := {
        memInitBytes := effInit
        memCapBytes := effCap
        workBytes := effWork
        fuel := t.fuel
      }
      if out.isEmpty || out[out.size - 1]! != cur then
        out := out.push cur
  return out

/-- Solve a packed `BVP1` miter via bundled verified `bv_solve_bytes_arisca` with
process-local `Std.Mutex`-guarded `WasmArena` reuse and 3-tier escalation capped by
`maxWorkBytes`. Returns `(accepted, workBytesUsed, attempts)`. -/
def solveBVBytesAriscaWithStats (prog : @& ByteArray)
    (maxWorkBytes : UInt64 := defaultMaxWorkBytes) : IO (Bool × Nat × Nat) := do
  if !hasValidBvp1Header prog then
    return (false, 0, 0)
  let tiers := cappedAriscaTiers maxWorkBytes
  if tiers.isEmpty then
    return (false, 0, 0)
  let (wmem0, work0) := match ← takeAriscaArena with
    | some a => (a.wmem, a.work)
    | none => (ByteArray.empty, ByteArray.empty)
  let mut wmem := wmem0
  let mut work := work0
  let mut attempts : Nat := 0
  let mut lastWorkUsed : Nat := 0
  let mut accepted : Bool := false
  for tier in tiers do
    let needWmem := tier.memCapBytes.toNat + alignPad
    let needWork := tier.workBytes.toNat + alignPad
    let reusedWmem := wmem.size >= needWmem
    let reusedWork := work.size >= needWork
    if !reusedWmem then
      wmem := allocWorkBuf needWmem.toUSize
    if !reusedWork then
      work := allocWorkBuf needWork.toUSize
    recordAriscaCall (reusedWmem && reusedWork)
    let curWmem := wmem
    let curWork := work
    wmem := ByteArray.empty
    work := ByteArray.empty
    let (rc, wmem', work') ←
      bvSolveBytesAriscaRaw prog curWmem tier.memInitBytes tier.fuel curWork
    wmem := wmem'
    work := work'
    attempts := attempts + 1
    lastWorkUsed := tier.workBytes.toNat
    if rc == ariscaAcceptRc then
      accepted := true
      recordAriscaAccept
      break
  if wmem.size >= minWasmMemBytes + alignPad && work.size >= minWorkBytes + alignPad then
    putAriscaArena { wmem := wmem, work := work }
  return (accepted, lastWorkUsed, attempts)

/-- Solve a packed `BVP1` miter via bundled verified `bv_solve_bytes_arisca`. Returns `true`
iff verified `bv_solve_bytes_arisca` returned `20` (`AR_ACCEPT`). -/
def solveBVBytesArisca (prog : @& ByteArray)
    (maxWorkBytes : UInt64 := defaultMaxWorkBytes) : IO Bool := do
  return (← solveBVBytesAriscaWithStats prog maxWorkBytes).1

end BvDecideQbe.AriscaFFI
