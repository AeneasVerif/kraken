module

public import Std.Sync.Mutex

/-!
# Header-Free Inline FFI Bindings & Reusable Arena for Verified CEC (`bv_decide_qbe.cec`)

Zero-`LeanQbe`-dependency precompiled leaf module invoking the verified-assembler-linked
closed CEC engine exported by `libcec_qbe` (`cec_solver.o` = `Cec.Build.<Arch>.EmitData`):
- `cec_check_bytes(prob_ptr, prob_len, hints_ptr, hints_len, work_ptr, work_cap) -> {0, 10, 20}`

Provides:
- `cecCheckBytesRaw`: header-free `@[extern c inline]` wrapper with 3-way pointer alias
  isolation (`prob`, `hints`, `work`), CoW exclusivity (`lean_copy_sarray`), 64-byte alignment,
  and address-wraparound guards.
- `Std.Mutex`-guarded process-local reusable `CecArena` eliminating per-call `mmap`/`munmap`
  churn across tactic goals.
- Deterministic workspace sizing matching `LeanQbe.T.Examples.Cec.Src.Driver.cec_compute_layout`
  with `2x` growth retry up to `maxWorkBytes`.
-/

set_option autoImplicit false

public section

namespace BvDecideQbe.CecFFI

/-- Alignment slack bytes reserved at the start of CEC scratch workspaces. -/
def alignPad : Nat := 64

/-- Minimum scratch workspace payload required by `cec_check_bytes`. -/
def minWorkBytes : Nat := 128 * 1024

/-- Default maximum CEC scratch workspace cap (`1 GiB`). -/
def defaultMaxWorkBytes : UInt64 := 1024 * 1024 * 1024

/-- Verified CEC acceptance return code (`CEC_ACCEPT = 20`: `MiterEquiv`). -/
def cecAcceptRc : UInt64 := 20

/-- Verified CEC counterexample return code (`CEC_SAT = 10`: `MiterNonEquiv`). -/
def cecSatRc : UInt64 := 10

/-- Verified CEC outcome returned by `cec_check_bytes`. -/
inductive CecStatus where
  | accept
  | sat
  | reject
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Diagnostic counters for CEC FFI invocations and arena reuse. -/
structure CecStats where
  calls : Nat := 0
  accepts : Nat := 0
  sats : Nat := 0
  rejects : Nat := 0
  arenaReuses : Nat := 0
  arenaAllocs : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Process-local reusable CEC scratch arena. -/
structure CecArena where
  work : ByteArray
  deriving Inhabited

/-- Allocate an unzeroed scratch `ByteArray` of `n` bytes (lazy page commit). -/
@[extern c inline "lean_alloc_sarray(1, #1, #1)"]
opaque allocWorkBuf (n : USize) : ByteArray

/-- Return the raw data pointer address of `buf` (for reuse/exclusivity testing). -/
@[extern c inline "lean_io_result_mk_ok(lean_box_usize((size_t)lean_sarray_cptr(#1)))"]
opaque byteArrayPtr (buf : @& ByteArray) : IO USize

/-- Header-free `@[extern c inline]` call to verified `cec_check_bytes`:
- 3-way pointer alias isolation across `prob` (`#1`), `hints` (`#2`), and `work` (`#3`).
- CoW exclusivity (`lean_is_exclusive` / `lean_copy_sarray`) on `work`.
- 64-byte alignment + address-wraparound guards on all three buffers.
Returns `(rc, work')` with `rc ∈ {0, 10, 20}`. -/
@[extern c inline "({
  extern uint64_t cec_check_bytes(
      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
  lean_object *orig_w = #3;
  lean_object *w = orig_w;
  size_t wl = lean_sarray_size(w);
  const uint8_t *pp = lean_sarray_cptr(#1);
  size_t pl = lean_sarray_size(#1);
  const uint8_t *hp = lean_sarray_cptr(#2);
  size_t hl = lean_sarray_size(#2);
  lean_object *res;
  if (wl < (size_t)(64u + 16384u) ||
      (pl != 0u && hl != 0u && (#1 == #2 || pp == hp))) {
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint64(0ULL));
    lean_ctor_set(pair, 1, w);
    res = lean_io_result_mk_ok(pair);
  } else {
    int w_alias = (orig_w == #1 || orig_w == #2);
    int w_uniq = lean_is_exclusive(w) ||
      (lean_is_mt(w) &&
        atomic_load_explicit(lean_get_rc_mt_addr(w), memory_order_acquire) == -1);
    if (w_alias) {
      w = lean_alloc_sarray(1, wl, wl);
    } else if (!w_uniq) {
      w = lean_copy_sarray(w, lean_sarray_capacity(w));
    }
    uintptr_t w_raw = (uintptr_t)lean_sarray_cptr(w);
    uintptr_t w_aligned = (w_raw + (uintptr_t)63u) & ~(uintptr_t)63u;
    size_t work_cap = wl - 64u;
    if ((uintptr_t)pp + pl < (uintptr_t)pp ||
        (uintptr_t)hp + hl < (uintptr_t)hp ||
        w_aligned + work_cap < w_aligned) {
      lean_dec_ref(w);
      if (w_alias) lean_dec_ref(orig_w);
      res = lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string(\"cec: cec_check_bytes buffer address wraparound\")));
    } else {
      uint64_t h_ptr = (hl == 0u) ? 0ULL : (uint64_t)(uintptr_t)hp;
      uint64_t rc = cec_check_bytes(
        (uint64_t)(uintptr_t)pp, (uint64_t)pl,
        h_ptr, (uint64_t)hl,
        (uint64_t)w_aligned, (uint64_t)work_cap);
      if (w_alias) lean_dec_ref(orig_w);
      uint64_t out_rc = (rc == 20ULL) ? 20ULL : ((rc == 10ULL) ? 10ULL : 0ULL);
      lean_object *pair = lean_alloc_ctor(0, 2, 0);
      lean_ctor_set(pair, 0, lean_box_uint64(out_rc));
      lean_ctor_set(pair, 1, w);
      res = lean_io_result_mk_ok(pair);
    }
  }
  res;
})"]
opaque cecCheckBytesRaw (prob : @& ByteArray) (hints : @& ByteArray) (work : ByteArray) :
    IO (UInt64 × ByteArray)

private def nextPow2 (n : Nat) : Nat :=
  if n <= 1 then 1 else 1 <<< (Nat.log2 (n - 1) + 1)

/-- Estimate scratch workspace payload in bytes from `CEC2` counts `(nPi, nGates, nOut)`
matching `cec_compute_layout` + `Kitten`/`DIMACS` sub-solver budget (`≥ minWorkBytes`). -/
def estimateCecWorkBytes (nPi nGates nOut : Nat) : Nat :=
  let origLen := nPi + 1 + nGates
  let newCap := ((origLen + 4 * nOut + 1) / 2) * 2
  let htCap := max 16 (nextPow2 (2 * newCap))
  let fixedAig := 1024 + origLen * 12 + newCap * 20 + htCap * 4 + nOut * 8
  let dimacsWant := min (128 * newCap + 128) (4 * 1024 * 1024)
  let kittenBudget := max (8 * 1024 * 1024) (64 * newCap + 4 * 1024 * 1024)
  nextPow2 (max minWorkBytes (fixedAig + dimacsWant + kittenBudget))

private structure GlobalCecState where
  arena? : Option CecArena := none
  stats : CecStats := {}
  deriving Inhabited

private initialize gCecArena : Std.Mutex GlobalCecState ← Std.Mutex.new {}

/-- Read current diagnostic counters for CEC FFI invocations and arena reuse. -/
def getCecStats : IO CecStats :=
  gCecArena.atomically do
    return (← get).stats

/-- Reset diagnostic counters (used by tests). -/
def resetCecStats : IO Unit :=
  gCecArena.atomically do
    modify fun st => { st with stats := {} }

/-- Inspect the currently cached reusable arena `(workSize, workPtr)` if initialized. -/
def inspectCecArena : IO (Option (Nat × USize)) :=
  gCecArena.atomically do
    match (← get).arena? with
    | none => return none
    | some a => return some (a.work.size, ← byteArrayPtr a.work)

/-- Release cached reusable arena (e.g., to reclaim RAM after large batches). -/
def clearCecArena : IO Unit :=
  gCecArena.atomically do
    modify fun st => { st with arena? := none }

private def acquireWorkBuf (needBytes : Nat) : IO ByteArray :=
  gCecArena.atomically do
    let st ← get
    let needRaw := alignPad + max minWorkBytes needBytes
    match st.arena? with
    | some a =>
      if a.work.size >= needRaw then
        set { st with
          arena? := none
          stats := { st.stats with arenaReuses := st.stats.arenaReuses + 1 } }
        return a.work
      else
        set { st with
          arena? := none
          stats := { st.stats with arenaAllocs := st.stats.arenaAllocs + 1 } }
        return allocWorkBuf needRaw.toUSize
    | none =>
      set { st with stats := { st.stats with arenaAllocs := st.stats.arenaAllocs + 1 } }
      return allocWorkBuf needRaw.toUSize

private def releaseWorkBuf (work : ByteArray) : IO Unit :=
  gCecArena.atomically do
    let st ← get
    let keep := match st.arena? with
      | none => work
      | some old => if work.size >= old.work.size then work else old.work
    set { st with arena? := some { work := keep } }

/-- Check a `CEC2` problem buffer against an untrusted `CEH2` hints buffer via verified
`cec_check_bytes`, reusing the `Std.Mutex`-guarded arena and retrying `2x` workspace up to
`min defaultMaxWorkBytes maxWorkBytes` on initial rejection when workspace may be undersized.
Returns `(status, workBytesUsed, attempts)`. -/
def checkCecBytesWithStats (prob hints : ByteArray)
    (initWorkBytes : Nat := minWorkBytes)
    (maxWorkBytes : UInt64 := defaultMaxWorkBytes) : IO (CecStatus × Nat × Nat) := do
  let clampedMax := min defaultMaxWorkBytes.toNat (max minWorkBytes maxWorkBytes.toNat)
  let initBytes := min clampedMax (max minWorkBytes initWorkBytes)
  let mut curBytes := initBytes
  let mut attempts := 0
  let mut lastStatus : CecStatus := .reject
  let mut usedBytes := curBytes
  for _ in [:6] do
    attempts := attempts + 1
    let work ← acquireWorkBuf curBytes
    let (rc, work') ← cecCheckBytesRaw prob hints work
    releaseWorkBuf work'
    usedBytes := curBytes
    if rc == cecAcceptRc then
      lastStatus := .accept
      break
    else if rc == cecSatRc then
      lastStatus := .sat
      break
    else
      lastStatus := .reject
      if curBytes >= clampedMax || curBytes >= initBytes * 8 then
        break
      curBytes := min clampedMax (curBytes * 2)
  gCecArena.atomically do
    modify fun st =>
      let s := st.stats
      { st with stats := {
          s with
          calls := s.calls + 1
          accepts := s.accepts + (if lastStatus == .accept then 1 else 0)
          sats := s.sats + (if lastStatus == .sat then 1 else 0)
          rejects := s.rejects + (if lastStatus == .reject then 1 else 0) } }
  return (lastStatus, usedBytes, attempts)

/-- Convenience wrapper returning only `CecStatus`. -/
def checkCecBytes (prob hints : ByteArray)
    (initWorkBytes : Nat := minWorkBytes)
    (maxWorkBytes : UInt64 := defaultMaxWorkBytes) : IO CecStatus := do
  return (← checkCecBytesWithStats prob hints initWorkBytes maxWorkBytes).1

end BvDecideQbe.CecFFI
