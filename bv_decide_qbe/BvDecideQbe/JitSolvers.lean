module

public import BvDecideQbe.JitRuntime
public import Std.Sync.Mutex

/-!
# Typed JIT Solver Wrappers (`BvDecideQbe.JitSolvers`)

Clean, lightweight typed `ByteArray`-buffer wrappers over `BvDecideQbe.JitRuntime` for the
five closed verified solver ABIs:
- `LratJit` / `lratCheckBytes`:
  `lrat_check_bytes(cnf, cnf_len, prf, prf_len, work, work_len) -> {0,1}`
- `KissatPlainJit` / `kissatPlainSolveBytes`:
  `kissat_solve_bytes(cnf, len, work, len, fuel) -> {0,10,20}`
- `KissatFidelityJit` / `kissatFidSolveBytes`:
  `kissat_solve_bytes(cnf, len, work, len, fuel) -> {0,10,20}`
- `BvSolveJit` / `bvSolveBytes`: `bv_solve_bytes(prog, len, work, cap, fuel) -> {0,10,20}` with
  pure-Lean header, model, timeout, and OOM decoding matching `BvDecideQbe.FFI` byte-for-byte.
- `BvAriscaJit`: `bv_solve_bytes_arisca(prog, len, vm_ctx, fuel, work, cap) -> {0,20}` over a
  combined host+guest `JitImage` with reusable `WasmArena` and 3-tier escalation.
-/

set_option autoImplicit false

public section

namespace BvDecideQbe.JitSolvers

open LeanQbe.T.Asm
open BvDecideQbe.JitRuntime

/-! ## 1. Common Return Types & Little-Endian Readers -/

/-- Decoded status code returned by `kissat_solve_bytes` (`0`, `10`, `20`). -/
inductive JitSolveRc where
  | unknown
  | sat
  | unsat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Decode raw Kissat/BV return code (`20` = UNSAT, `10` = SAT, else unknown). -/
def JitSolveRc.ofUInt64 : UInt64 → JitSolveRc
  | 20 => .unsat
  | 10 => .sat
  | _ => .unknown

/-- Decoded `bv_solve_bytes` outcome mirroring `BvDecideQbe.FFI.RawSolveResult`. -/
inductive JitBvResult where
  | unsat
  | sat (model : ByteArray)
  | unknown
  | workTooSmall
  | timeout
  deriving BEq, Inhabited

/-- Little-endian `UInt32` read at byte offset `off` (bounds-safe, `0` on OOB). -/
@[inline] def readU32LE (ba : ByteArray) (off : Nat) : UInt32 :=
  if off + 4 ≤ ba.size then
    let b0 := (ba.get! off).toUInt32
    let b1 := (ba.get! (off + 1)).toUInt32
    let b2 := (ba.get! (off + 2)).toUInt32
    let b3 := (ba.get! (off + 3)).toUInt32
    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
  else
    0

/-- Little-endian `UInt64` read at byte offset `off` (bounds-safe, `0` on OOB). -/
@[inline] def readU64LE (ba : ByteArray) (off : Nat) : UInt64 :=
  if off + 8 ≤ ba.size then
    let lo := (readU32LE ba off).toUInt64
    let hi := (readU32LE ba (off + 4)).toUInt64
    lo ||| (hi <<< 32)
  else
    0

/-! ## 2. LRAT Proof Checker (`lrat_check_bytes`) -/

/-- Pre-resolved JIT handle for verified `lrat_check_bytes`. -/
structure LratJit where
  private mk ::
  entry : JitEntryPoint

/-- Load a `JitImage` exporting `"lrat_check_bytes"` (cached by default). -/
def LratJit.load (img : JitImage) (cached : Bool := true) : IO LratJit := do
  let h ← if cached then loadJitImageCached img else loadJitImage img
  let ep ← h.resolve "lrat_check_bytes"
  return { entry := ep }

/-- Release underlying handle (no-op if loaded via process cache). -/
def LratJit.free (j : LratJit) : IO Unit :=
  j.entry.handle.free

/-- Check a binary LRAT proof against a DIMACS CNF; returns `(accepted, reusedWork)`. -/
@[inline] def LratJit.check (j : LratJit) (cnf : @& ByteArray) (prf : @& ByteArray)
    (work : ByteArray) : IO (Bool × ByteArray) := do
  let (rc, work') ← j.entry.call6Bytes cnf prf work
  return (rc == 1, work')

/-- Invoke `"lrat_check_bytes"` directly on a `JitExecHandle`. -/
def lratCheckBytes (h : JitExecHandle) (cnf : @& ByteArray) (prf : @& ByteArray)
    (work : ByteArray) : IO (Bool × ByteArray) := do
  let ep ← h.resolve "lrat_check_bytes"
  let (rc, work') ← ep.call6Bytes cnf prf work
  return (rc == 1, work')

/-! ## 3. KissatPlain & KissatFidelity (`kissat_solve_bytes`) -/

/-- Pre-resolved JIT handle for verified `KissatPlain` (`kissat_solve_bytes`). -/
structure KissatPlainJit where
  private mk ::
  entry : JitEntryPoint

/-- Load a `KissatPlain` `JitImage` exporting `"kissat_solve_bytes"` (cached by default). -/
def KissatPlainJit.load (img : JitImage) (cached : Bool := true) : IO KissatPlainJit := do
  let h ← if cached then loadJitImageCached img else loadJitImage img
  let ep ← h.resolve "kissat_solve_bytes"
  return { entry := ep }

/-- Release underlying handle (no-op if loaded via process cache). -/
def KissatPlainJit.free (j : KissatPlainJit) : IO Unit :=
  j.entry.handle.free

/-- Run `KissatPlain` on a DIMACS CNF byte buffer; returns `(status, reusedWork)`. -/
@[inline] def KissatPlainJit.solve (j : KissatPlainJit) (cnf : @& ByteArray)
    (work : ByteArray) (fuel : UInt64) : IO (JitSolveRc × ByteArray) := do
  let (rc, work') ← j.entry.call5Bytes cnf work fuel
  return (JitSolveRc.ofUInt64 rc, work')

/-- Invoke `KissatPlain` `"kissat_solve_bytes"` directly on a `JitExecHandle`. -/
def kissatPlainSolveBytes (h : JitExecHandle) (cnf : @& ByteArray)
    (work : ByteArray) (fuel : UInt64) : IO (JitSolveRc × ByteArray) := do
  let ep ← h.resolve "kissat_solve_bytes"
  let (rc, work') ← ep.call5Bytes cnf work fuel
  return (JitSolveRc.ofUInt64 rc, work')

/-- Pre-resolved JIT handle for verified `KissatFidelity` (`kissat_solve_bytes`, 418 fns). -/
structure KissatFidelityJit where
  private mk ::
  entry : JitEntryPoint

/-- Load a `KissatFidelity` `JitImage` exporting `"kissat_solve_bytes"` (cached by default). -/
def KissatFidelityJit.load (img : JitImage) (cached : Bool := true) : IO KissatFidelityJit := do
  let h ← if cached then loadJitImageCached img else loadJitImage img
  let ep ← h.resolve "kissat_solve_bytes"
  return { entry := ep }

/-- Release underlying handle (no-op if loaded via process cache). -/
def KissatFidelityJit.free (j : KissatFidelityJit) : IO Unit :=
  j.entry.handle.free

/-- Run `KissatFidelity` on a DIMACS CNF byte buffer; returns `(status, reusedWork)`. -/
@[inline] def KissatFidelityJit.solve (j : KissatFidelityJit) (cnf : @& ByteArray)
    (work : ByteArray) (fuel : UInt64) : IO (JitSolveRc × ByteArray) := do
  let (rc, work') ← j.entry.call5Bytes cnf work fuel
  return (JitSolveRc.ofUInt64 rc, work')

/-- Invoke `KissatFidelity` `"kissat_solve_bytes"` directly on a `JitExecHandle`. -/
def kissatFidSolveBytes (h : JitExecHandle) (cnf : @& ByteArray)
    (work : ByteArray) (fuel : UInt64) : IO (JitSolveRc × ByteArray) := do
  let ep ← h.resolve "kissat_solve_bytes"
  let (rc, work') ← ep.call5Bytes cnf work fuel
  return (JitSolveRc.ofUInt64 rc, work')

/-! ## 4. Bitblast + Kissat (`bv_solve_bytes`) with Pure-Lean Header Decoding -/

private def bvMagic : UInt32 := 0x31505642
private def bvVersion : UInt32 := 1
private def bvHdrBytes : Nat := 128
private def bvTrivialSatMagic : UInt64 := 0x4256545249565341
private def bvDimacsBound : Nat := 268435456
private def m6ExtBytes : Nat := 2304
private def m6HdrTotalBytes : Nat := 3456
private def m6HdrMagic : UInt64 := 0x4D36484452455831
private def bvAlignPad : Nat := 64

/-- Pure-Lean `bv_init_workspace` capacity check distinguishing invalid `BVP1` (`.unknown`)
from insufficient scratch capacity (`.workTooSmall`) when `BVHdr` remains uninitialized. -/
def isBvInitOom (prog : ByteArray) (avail : Nat) : Bool := Id.run do
  let progLen := prog.size
  if progLen < 32 || (progLen &&& 3) != 0 then
    return false
  let magic := readU32LE prog 0
  let ver := readU32LE prog 4
  if magic != bvMagic || ver != bvVersion then
    return false
  let nVars := (readU32LE prog 8).toNat
  let nNodes := (readU32LE prog 12).toNat
  let nCwords := (readU32LE prog 16).toNat
  let root := (readU32LE prog 20).toNat
  if nNodes == 0 || root >= nNodes then
    return false
  let totalWords := 8 + nVars * 2 + nCwords + nNodes * 5
  if totalWords * 4 != progLen then
    return false
  let mut atomEnd : Nat := 1
  for k in [:nVars] do
    let vw := (readU32LE prog ((8 + k * 2 + 1) * 4)).toNat
    if vw >= bvDimacsBound || atomEnd > bvDimacsBound - 1 - vw then
      return false
    atomEnd := atomEnd + vw
  let numAtoms := atomEnd - 1
  let atomBytes := (nVars * 4 + 7) &&& (Nat.pow 2 64 - 8)
  let sliceBytes := (nNodes * 4 + 7) &&& (Nat.pow 2 64 - 8)
  let fixedBytes := bvHdrBytes + atomBytes + sliceBytes
  if avail <= fixedBytes || avail - fixedBytes < 64 then
    return true
  let rem := avail - fixedBytes
  let mut acap := rem >>> 5
  if acap >= bvDimacsBound then
    acap := bvDimacsBound - 1
  if numAtoms >= acap then
    return true
  let aigBytes := acap * 8
  let htBudget := rem >>> 1
  let mut htSlots : Nat := 1
  while htSlots * 8 <= htBudget && htSlots < 0x40000000 do
    htSlots := htSlots * 2
  let htBytes := htSlots * 4
  return rem < aigBytes + htBytes

/-- Decode `(rc, alignOff, workAddr, work)` produced by `bv_solve_bytes` into `JitBvResult`,
matching `BvDecideQbe.FFI.decodeBvWorkResult` 1:1 without any C glue. -/
def decodeBvWorkResult (prog : ByteArray) (work : ByteArray) (rc : UInt64)
    (alignOff workAddr : Nat) : JitBvResult := Id.run do
  if work.size < bvAlignPad + m6HdrTotalBytes then
    return .workTooSmall
  let workCap := work.size - bvAlignPad
  if rc == 20 then
    return .unsat
  let ext0 := readU64LE work alignOff
  if rc == 10 then
    if ext0 == bvTrivialSatMagic then
      return .sat ByteArray.empty
    if ext0 != m6HdrMagic then
      return .unknown
    let hdrOff := alignOff + m6ExtBytes
    let mv := (readU64LE work hdrOff).toNat
    let valsPtr := (readU64LE work (hdrOff + 64)).toNat
    let wsLo := workAddr + m6HdrTotalBytes
    let wsHi := workAddr + workCap
    if valsPtr < wsLo || valsPtr > wsHi || mv > (wsHi - valsPtr) / 2 then
      return .unknown
    let valsOff := alignOff + (valsPtr - workAddr)
    if valsOff + mv * 2 > work.size then
      return .unknown
    let mut model := ByteArray.emptyWithCapacity mv
    for i in [:mv] do
      let b := work.get! (valsOff + 2 * i)
      -- Match C `int8_t vals[2*i] > 0` (signed 8-bit positive: 1..127)
      model := model.push (if b > 0 && b < 128 then 1 else 0)
    return .sat model
  if rc == 0 then
    if ext0 == m6HdrMagic then
      let hdrOff := alignOff + m6ExtBytes
      let pOom := readU64LE work (hdrOff + 95 * 8)
      let pFuel := readU64LE work (hdrOff + 21 * 8)
      let pEnd := (readU64LE work (hdrOff + 2 * 8)).toNat
      let pArenaCap := readU64LE work (hdrOff + 4 * 8)
      let pWcap := readU64LE work (hdrOff + 5 * 8)
      let pArenaLen := readU64LE work (hdrOff + 6 * 8)
      let pWlen := readU64LE work (hdrOff + 7 * 8)
      let pTmpLen := readU64LE work (hdrOff + 24 * 8)
      if pOom != 0 then
        return .workTooSmall
      if pFuel == 0 then
        return .timeout
      if pEnd != workAddr + workCap ||
          pArenaLen >= pArenaCap ||
          pTmpLen > pArenaCap - pArenaLen ||
          (pArenaCap - pArenaLen) - pTmpLen <= 16 ||
          pWlen >= pWcap ||
          pWcap - pWlen <= pWlen + 32 then
        return .workTooSmall
      return .unknown
    else
      let hdr32_30 := readU32LE work (alignOff + 30 * 4)
      let hdr32_31 := readU32LE work (alignOff + 31 * 4)
      let ext1 := readU64LE work (alignOff + 8)
      let ext8 := readU64LE work (alignOff + 64)
      if hdr32_31 != 0 || hdr32_30 != 0 ||
          (ext1 != 0 && ext8 != 0) ||
          (ext1 == 0 && isBvInitOom prog workCap) then
        return .workTooSmall
      return .unknown
  return .unknown

/-- Pre-resolved JIT handle for verified `bv_solve_bytes` (482 fns). -/
structure BvSolveJit where
  private mk ::
  entry : JitEntryPoint

/-- Load a `bv_solve` `JitImage` exporting `"bv_solve_bytes"` (cached by default). -/
def BvSolveJit.load (img : JitImage) (cached : Bool := true) : IO BvSolveJit := do
  let h ← if cached then loadJitImageCached img else loadJitImage img
  let ep ← h.resolve "bv_solve_bytes"
  return { entry := ep }

/-- Release underlying handle (no-op if loaded via process cache). -/
def BvSolveJit.free (j : BvSolveJit) : IO Unit :=
  j.entry.handle.free

/-- Single-shot JIT invocation of `bv_solve_bytes`, returning `(decodedResult, reusedWork)`. -/
def BvSolveJit.solve (j : BvSolveJit) (prog : @& ByteArray) (work : ByteArray)
    (fuel : UInt64) : IO (JitBvResult × ByteArray) := do
  if work.size < bvAlignPad + m6HdrTotalBytes then
    return (.workTooSmall, work)
  if fuel == 0 then
    return (.timeout, work)
  let (rc, alignOff, workAddr, work') ←
    j.entry.call5BytesAligned prog work fuel m6HdrTotalBytes.toUSize
  let res := decodeBvWorkResult prog work' rc alignOff.toNat workAddr.toNat
  return (res, work')

/-- Invoke `bv_solve_bytes` with deterministic `2x` workspace doubling on `.workTooSmall`.
Returns `(result, workBytesUsed, attempts)`. -/
def BvSolveJit.solveWithRetry (j : BvSolveJit) (prog : @& ByteArray)
    (initWorkBytes : UInt64 := 256 * 1024)
    (maxWorkBytes : UInt64 := 64 * 1024 * 1024)
    (fuel : UInt64 := 150000000) : IO (JitBvResult × Nat × Nat) := do
  let maxCap : UInt64 := 1024 * 1024 * 1024
  let clampedMax := min maxCap (max 1 maxWorkBytes)
  let clampedInit := min clampedMax (max 1 initWorkBytes)
  go clampedMax 32 clampedInit 1
where
  go (clampedMax : UInt64) : Nat → UInt64 → Nat → IO (JitBvResult × Nat × Nat)
    | 0, curWork, attempts => return (.workTooSmall, curWork.toNat, attempts)
    | steps + 1, curWork, attempts => do
      let work := allocWorkBuf curWork.toUSize
      let (res, _) ← j.solve prog work fuel
      match res with
      | .workTooSmall =>
        if curWork < clampedMax then
          let nextWork :=
            if curWork > clampedMax / 2 then clampedMax else curWork * 2
          if nextWork <= curWork then
            return (.workTooSmall, curWork.toNat, attempts)
          else
            go clampedMax steps nextWork (attempts + 1)
        else
          return (.workTooSmall, curWork.toNat, attempts)
      | other =>
        return (other, curWork.toNat, attempts)

/-- Invoke `"bv_solve_bytes"` directly on a `JitExecHandle`. -/
def bvSolveBytes (h : JitExecHandle) (prog : @& ByteArray) (work : ByteArray)
    (fuel : UInt64) : IO (JitBvResult × ByteArray) := do
  let ep ← h.resolve "bv_solve_bytes"
  let j : BvSolveJit := { entry := ep }
  j.solve prog work fuel

/-! ## 5. Bundled Bitblast + ARiSCA + WasmFull (`bv_solve_bytes_arisca`) -/

/-- Reusable Wasm linear-memory + host workspace arena for `BvAriscaJit`. -/
structure JitWasmArena where
  wmem : ByteArray
  work : ByteArray
  deriving Inhabited

/-- Pre-resolved JIT handle for combined host+guest `bv_solve_bytes_arisca` with a
`Std.Mutex`-guarded reusable `JitWasmArena`. -/
structure BvAriscaJit where
  private mk ::
  entry : JitEntryPoint
  arena : Std.Mutex (Option JitWasmArena)

/-- Load a combined host+guest `JitImage` exporting `"bv_solve_bytes_arisca"`. -/
def BvAriscaJit.load (img : JitImage) (cached : Bool := true) : IO BvAriscaJit := do
  let h ← if cached then loadJitImageCached img else loadJitImage img
  let ep ← h.resolve "bv_solve_bytes_arisca"
  let arena ← Std.Mutex.new none
  return { entry := ep, arena := arena }

/-- Release underlying handle (no-op if loaded via process cache) and drop cached arena. -/
def BvAriscaJit.free (j : BvAriscaJit) : IO Unit := do
  j.arena.atomically (set (none : Option JitWasmArena))
  j.entry.handle.free

/-- Single-shot JIT invocation of `bv_solve_bytes_arisca` with explicit buffers. -/
@[inline] def BvAriscaJit.solveOnce (j : BvAriscaJit) (prog : @& ByteArray)
    (wmem : ByteArray) (memInitLen : UInt64) (fuel : UInt64) (work : ByteArray) :
    IO (Bool × ByteArray × ByteArray) := do
  let (rc, wmem', work') ← j.entry.call6Arisca prog wmem memInitLen fuel work
  return (rc == 20, wmem', work')

private def jitAriscaTiers : Array (UInt64 × UInt64 × UInt64 × UInt64) := #[
  (32 * 1024 * 1024, 64 * 1024 * 1024, 16 * 1024 * 1024, 2000000000),
  (256 * 1024 * 1024, 512 * 1024 * 1024, 512 * 1024 * 1024, 4000000000),
  (512 * 1024 * 1024, 1024 * 1024 * 1024, 1024 * 1024 * 1024, 16000000000)
]

/-- Invoke `bv_solve_bytes_arisca` via JIT with reusable `JitWasmArena` and 3-tier escalation
capped by `maxWorkBytes`. Returns `true` iff `rc == 20` (`AR_ACCEPT`). -/
def BvAriscaJit.solve (j : BvAriscaJit) (prog : @& ByteArray)
    (maxWorkBytes : UInt64 := 1024 * 1024 * 1024) : IO Bool := do
  if prog.size < 32 || (prog.size &&& 3) != 0 ||
      readU32LE prog 0 != bvMagic || readU32LE prog 4 != bvVersion then
    return false
  let (wmem0, work0) :=
    match ← j.arena.atomically (modifyGet fun cur => (cur, (none : Option JitWasmArena))) with
    | some a => (a.wmem, a.work)
    | none => (ByteArray.empty, ByteArray.empty)
  let mut wmem := wmem0
  let mut work := work0
  let cap := min (0xFFFF0000 : UInt64) maxWorkBytes
  let mut accepted := false
  let mut prevTier? : Option (UInt64 × UInt64 × UInt64 × UInt64) := none
  for (tInit, tCap, tWork, tFuel) in jitAriscaTiers do
    let effCap := min tCap cap
    let effWork := min tWork cap
    let effInit := (min tInit effCap) &&& (~~~(65535 : UInt64))
    let curTier := (effInit, effCap, effWork, tFuel)
    if effCap.toNat >= 0x120000 && effInit.toNat >= 0x120000 &&
        effWork.toNat >= 16384 && prevTier? != some curTier then
      prevTier? := some curTier
      let needWmem := effCap.toNat + bvAlignPad
      let needWork := effWork.toNat + bvAlignPad
      if wmem.size < needWmem then
        wmem := allocWorkBuf needWmem.toUSize
      if work.size < needWork then
        work := allocWorkBuf needWork.toUSize
      let curWmem := wmem
      let curWork := work
      wmem := ByteArray.empty
      work := ByteArray.empty
      let (ok, wmem', work') ← j.solveOnce prog curWmem effInit tFuel curWork
      wmem := wmem'
      work := work'
      if ok then
        accepted := true
        break
  if wmem.size >= 0x120000 + bvAlignPad && work.size >= 16384 + bvAlignPad then
    j.arena.atomically do
      let next : Option JitWasmArena := some { wmem := wmem, work := work }
      match ← get with
      | none => set next
      | some ex =>
        if wmem.size + work.size >= ex.wmem.size + ex.work.size then
          set next
  return accepted

end BvDecideQbe.JitSolvers
