module

public import BvDecideQbe.Config
public import BvDecideQbe.CecEncode
public import BvDecideQbe.CecHints
public import Std.Sync.Mutex
public import Lean.Meta.Basic
public import Lean.Elab.DeclarationRange
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic

/-!
# Attested Execution Boundary for `bv_solve_bytes_buf` (`BvDecideQbe.FFI`)

Zero `@[extern]` C FFI shims, zero per-goal conclusion axiom minting, zero `libkissat_qbe.so` linking:
- Pure-Lean `BVP1` word packing (`packWordsU32LE` / `packWordsArrayU32LE`, proved equivalent to
  `BVProg.wordsToBytesLE` in `BvDecideQbe.FFIProof`), `BVP1` header validation, `fuel` 8-byte LE
  encoding, and Kissat/Bitblast `ProbeSlices` header/model/timeout/OOM decoding
  (`decodeBvWorkSlice` / `isBvInitOom`).
- `UnsatWitness` has a `private mk ::` constructor; every witness carries a `buildUnsatProof`
  continuation returning a kernel-valid proof of `reflectedExpr.Unsat` (`<= std3` via kernel
  `verifyBvpFraig`, or `<= std3 + LeanQbeAttest` via `LeanQbe.Attest.runExec`).
- `solveBVProg` / `solveBVProgWithStats` / `solveBVProgArrayWithStats` dispatch through
  `BvSolveRunExecHook` (installed by `BvDecideQbe.BvSolveRunExec`), which executes verified
  `bv_solve_bytes_buf` via `LeanQbe.Attest.probeExec` / `runExec` (`0` axioms on SAT/CEGAR/
  timeout/OOM probes, single pinned `_native_obs` or `_interp_obs` on UNSAT commit).
-/

set_option autoImplicit false

public section

namespace BvDecideQbe

open Lean
open Lean.Meta
open Std.Tactic.BVDecide

private def cecFraigStepName : Name :=
  `LeanQbe.T.Examples.Cec.FraigStep

private def cecUnsatOfVerifyBvpFraigName : Name :=
  `LeanQbe.T.Examples.Cec.unsat_of_verifyBvpFraig

@[expose] def bvProgU32Bound : Nat := 4294967296

/-- Canonical `BVP1` magic header word (`"BVP1"` little-endian). -/
@[expose] def bvp1Magic : UInt32 := 0x31505642

/-- Canonical `BVP1` format version (`1`). -/
@[expose] def bvp1Version : UInt32 := 1

/-- Read a little-endian `UInt32` from `ba` at byte offset `off`, returning `0` if out of bounds. -/
@[inline, expose] def readU32LE (ba : ByteArray) (off : Nat) : UInt32 :=
  if off + 4 ≤ ba.size then
    let b0 := (ba.get! off).toUInt32
    let b1 := (ba.get! (off + 1)).toUInt32
    let b2 := (ba.get! (off + 2)).toUInt32
    let b3 := (ba.get! (off + 3)).toUInt32
    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
  else
    0

/-- Check whether `prog` starts with a valid word-aligned `BVP1` v1 header (`>= 32` bytes). -/
@[expose] def hasValidBvp1Header (prog : ByteArray) : Bool :=
  prog.size >= 32 && (prog.size &&& 3) == 0 &&
    readU32LE prog 0 == bvp1Magic && readU32LE prog 4 == bvp1Version

/-- Encode a `UInt64` in canonical 8-byte little-endian order (for `bv_solve_bytes_buf`'s `cfg`
buffer). -/
@[inline, expose] def encodeU64LE (v : UInt64) : ByteArray :=
  ByteArray.mk #[
    v.toUInt8,
    (v >>> 8).toUInt8,
    (v >>> 16).toUInt8,
    (v >>> 24).toUInt8,
    (v >>> 32).toUInt8,
    (v >>> 40).toUInt8,
    (v >>> 48).toUInt8,
    (v >>> 56).toUInt8
  ]

/-- Decoded result from `bv_solve_bytes_buf` header/model `ProbeSlices` inspection. -/
inductive RawSolveResult where
  | unsat
  | sat (model : ByteArray)
  | unknown
  | workTooSmall
  | timeout
  deriving BEq, Inhabited

def bvHdrBytes : Nat := 128
def bvTrivialSatMagic : UInt64 := 0x4256545249565341
def bvDimacsBound : Nat := 268435456
def m6ExtBytes : Nat := 2304
def m6HdrTotalBytes : Nat := 3456
def m6HdrMagic : UInt64 := 0x4D36484452455831

@[inline] def readU64LE (ba : ByteArray) (off : Nat) : UInt64 :=
  if off + 8 ≤ ba.size then
    let lo := (readU32LE ba off).toUInt64
    let hi := (readU32LE ba (off + 4)).toUInt64
    lo ||| (hi <<< 32)
  else
    0

/-- Count the total primary-input atom bits declared in a `BVP1` header (`O(nVars)`). Used to size
minimal `ProbeSlices` readbacks (`3456 + 2 * (numAtoms + 1)` bytes) for SAT model extraction. -/
def countBvp1Atoms? (prog : ByteArray) : Option Nat := Id.run do
  if !hasValidBvp1Header prog then
    return none
  let nVars := (readU32LE prog 8).toNat
  if 32 + nVars * 8 > prog.size then
    return none
  let mut atomEnd : Nat := 1
  for k in [:nVars] do
    let vw := (readU32LE prog ((8 + k * 2 + 1) * 4)).toNat
    if vw >= bvDimacsBound || atomEnd > bvDimacsBound - 1 - vw then
      return none
    atomEnd := atomEnd + vw
  return some (atomEnd - 1)

/-- Replicates `bv_init_workspace` capacity checks in pure Lean to distinguish invalid `BVP1`
(`.unknown`) from insufficient workspace (`.workTooSmall`) when `BVHdr` is uninitialized. -/
def isBvInitOom (prog : ByteArray) (avail : Nat) : Bool := Id.run do
  let progLen := prog.size
  if progLen < 32 || (progLen &&& 3) != 0 then
    return false
  let magic := readU32LE prog 0
  let ver := readU32LE prog 4
  if magic != bvp1Magic || ver != bvp1Version then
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
  let atomBytes := ((nVars * 4 + 7) >>> 3) <<< 3
  let sliceBytes := ((nNodes * 4 + 7) >>> 3) <<< 3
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

/-- Decode `(rc, slice)` produced by `LeanQbe.Attest.probeExec` over `bv_solve_bytes_buf`
(where `work_ptr` is page/8-byte aligned so `work_base = work_ptr` and `h->values = work_base +
m6HdrTotalBytes`) into `RawSolveResult` in pure Lean. -/
def decodeBvWorkSlice (prog : ByteArray) (slice : ByteArray) (workCap : Nat) (rc : UInt64) :
    RawSolveResult := Id.run do
  if rc == 20 then
    return .unsat
  if workCap < m6HdrTotalBytes || slice.size < m6HdrTotalBytes then
    return .workTooSmall
  let ext0 := readU64LE slice 0
  if rc == 10 then
    if ext0 == bvTrivialSatMagic then
      return .sat ByteArray.empty
    if ext0 != m6HdrMagic then
      return .unknown
    let hdrOff := m6ExtBytes
    let mv := (readU64LE slice hdrOff).toNat
    let valsOff := m6HdrTotalBytes
    let availVars := min mv ((slice.size - valsOff) / 2)
    let mut model := ByteArray.emptyWithCapacity availVars
    for i in [:availVars] do
      let b := slice.get! (valsOff + 2 * i)
      model := model.push (if b > 0 && b < 128 then 1 else 0)
    return .sat model
  if rc == 0 then
    if ext0 == m6HdrMagic then
      let hdrOff := m6ExtBytes
      let valsPtr := (readU64LE slice (hdrOff + 64)).toNat
      let pOom := readU64LE slice (hdrOff + 95 * 8)
      let pFuel := readU64LE slice (hdrOff + 21 * 8)
      let pEnd := (readU64LE slice (hdrOff + 2 * 8)).toNat
      let pArenaCap := readU64LE slice (hdrOff + 4 * 8)
      let pWcap := readU64LE slice (hdrOff + 5 * 8)
      let pArenaLen := readU64LE slice (hdrOff + 6 * 8)
      let pWlen := readU64LE slice (hdrOff + 7 * 8)
      let pTmpLen := readU64LE slice (hdrOff + 24 * 8)
      if pOom != 0 then
        return .workTooSmall
      if pFuel == 0 then
        return .timeout
      let endMismatch :=
        if valsPtr >= m6HdrTotalBytes then
          let workAddr := valsPtr - m6HdrTotalBytes
          pEnd != workAddr + workCap
        else
          false
      if endMismatch ||
          pArenaLen >= pArenaCap ||
          pTmpLen > pArenaCap - pArenaLen ||
          (pArenaCap - pArenaLen) - pTmpLen <= 16 ||
          pWlen >= pWcap ||
          pWcap - pWlen <= pWlen + 32 then
        return .workTooSmall
      return .unknown
    else
      let hdr32_30 := readU32LE slice (30 * 4)
      let hdr32_31 := readU32LE slice (31 * 4)
      let ext1 := readU64LE slice 8
      let ext8 := readU64LE slice 64
      if hdr32_31 != 0 || hdr32_30 != 0 ||
          (ext1 != 0 && ext8 != 0) ||
          (ext1 == 0 && isBvInitOom prog workCap) then
        return .workTooSmall
      return .unknown
  return .unknown

/-- Default initial scratch workspace size (`256 KiB`; auto-doubles on `.workTooSmall`). -/
def defaultInitWorkBytes : UInt64 := 256 * 1024

/-- Default maximum scratch workspace size (`1 GiB`). -/
def defaultMaxWorkBytes : UInt64 := 1024 * 1024 * 1024

/-- Calibrated `KissatFidelity` propagation/search fuel units per second of wall-clock timeout. -/
def fuelPerSecond : UInt64 := 15000000

/-- Convert a wall-clock `timeout` in seconds into a deterministic `KissatFidelity` fuel budget
(`0` yields `0`, triggering an immediate `.timeout`). -/
def fuelOfTimeout (timeoutSec : Nat) : UInt64 :=
  if timeoutSec == 0 then
    0
  else
    let prod := timeoutSec * fuelPerSecond.toNat
    if prod >= UInt64.size then
      UInt64.ofNat (UInt64.size - 1)
    else
      prod.toUInt64

/-- Convert a millisecond probe duration into a deterministic `KissatFidelity` fuel budget
(`0` yields `0`). -/
def fuelOfMillis (timeoutMs : Nat) : UInt64 :=
  if timeoutMs == 0 then
    0
  else
    let prod := timeoutMs * (fuelPerSecond.toNat / 1000)
    if prod >= UInt64.size then
      UInt64.ofNat (UInt64.size - 1)
    else
      prod.toUInt64

/-- Default Kissat fuel budget (`10` seconds). -/
def defaultFuel : UInt64 := fuelOfTimeout 10

/-- Unforgeable UNSAT witness produced only by verified in-process checks (kernel `verifyBvpFraig`,
or `LeanQbe.Attest.runExec`-attested `bvSolveBufUnit` / `cecUnit` / `ariscaUnit` /
`shippedAriscaWasmUnit`). Constructor `UnsatWitness.mk` is `private` to `BvDecideQbe.FFI`. -/
structure UnsatWitness where
  private mk ::
  wordsArray : Array Nat
  wordCount : Nat
  packed : Nat
  buildUnsatProof : (reflectedExpr : Expr) →
    (axiomDeclRange? : Option Syntax) → MetaM (Name × Expr)

/-- Backward-compatible `List Nat` projection of `UnsatWitness.wordsArray`. -/
def UnsatWitness.words (w : UnsatWitness) : List Nat :=
  w.wordsArray.toList

/-- Outcome of an in-process verified `bv_solve_bytes_buf` invocation. -/
inductive VerifiedSolveResult where
  | unsat (witness : UnsatWitness)
  | sat (model : ByteArray)
  | unknown
  | workTooSmall
  | timeout

instance : Inhabited VerifiedSolveResult := ⟨.unknown⟩

/-- Full outcome + resource accounting returned by `solveBVProgWithStats`. -/
structure SolveOutcome where
  result : VerifiedSolveResult
  workBytesUsed : Nat
  attempts : Nat
  deriving Inhabited

private def smallNatLitExprs : Array Expr :=
  (Array.range 64).map mkRawNatLit

@[inline] private def mkCachedNatLit (w : Nat) : Expr :=
  if h : w < smallNatLitExprs.size then
    smallNatLitExprs[w]
  else
    mkRawNatLit w

/-- Build a closed `List Nat` expression directly from `Array Nat` without reversing a `List`. -/
def mkNatListExprArray (ws : Array Nat) : Expr := Id.run do
  let natTy := mkConst ``Nat
  let nil := mkApp (mkConst ``List.nil [0]) natTy
  let cons := mkApp (mkConst ``List.cons [0]) natTy
  let mut acc := nil
  let mut i := ws.size
  while i > 0 do
    i := i - 1
    acc := mkApp2 cons (mkCachedNatLit ws[i]!) acc
  return acc

/-- Build a closed `List Nat` expression using tail-recursive folding and raw `Nat` literals. -/
def mkNatListExpr (ws : List Nat) : Expr :=
  let natTy := mkConst ``Nat
  let nil := mkApp (mkConst ``List.nil [0]) natTy
  let cons := mkApp (mkConst ``List.cons [0]) natTy
  ws.reverse.foldl (fun acc w => mkApp2 cons (mkCachedNatLit w) acc) nil

/-- Append one 32-bit `Nat` word in canonical little-endian byte order onto `ba`. -/
@[expose, inline] def pushWordU32LE (ba : ByteArray) (w : Nat) : ByteArray :=
  let u := w.toUInt32
  (((ba.push u.toUInt8).push (u >>> 8).toUInt8).push (u >>> 16).toUInt8).push
    (u >>> 24).toUInt8

/-- Tail-recursive list loop backing `packWordsU32LE`. -/
@[expose] def packWordsU32LEGo : List Nat → ByteArray → Option ByteArray
  | [], ba => some ba
  | w :: ws, ba =>
    if w < bvProgU32Bound then
      packWordsU32LEGo ws (pushWordU32LE ba w)
    else
      none

/-- Pack `words : List Nat` into canonical little-endian 32-bit words inside the trusted boundary
so the solved bytes match `BVProg.wordsToBytesLE words` 1:1. Returns `none` if any word `≥ 2^32`. -/
@[expose] def packWordsU32LE (words : List Nat) : Option ByteArray :=
  packWordsU32LEGo words (ByteArray.emptyWithCapacity (words.length * 4))

/-- Indexed array loop backing `packWordsArrayU32LE`. -/
@[expose] def packWordsArrayU32LEGo (words : Array Nat) (i : Nat) (ba : ByteArray) :
    Option ByteArray :=
  if h : i < words.size then
    if words[i] < bvProgU32Bound then
      packWordsArrayU32LEGo words (i + 1) (pushWordU32LE ba words[i])
    else
      none
  else
    some ba
termination_by words.size - i

/-- Single-pass trusted packer from `Array Nat` into canonical little-endian 32-bit words.
Returns `none` if any word `≥ 2^32`. -/
@[expose] def packWordsArrayU32LE (words : Array Nat) : Option ByteArray :=
  packWordsArrayU32LEGo words 0 (ByteArray.emptyWithCapacity (words.size * 4))

private theorem byteArray_toList_loop_eq (bs : ByteArray) :
    ∀ (i : Nat) (r : List UInt8),
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro i r
  fun_induction ByteArray.toList.loop bs i r with
  | case1 i r hi ih =>
    rw [ih]
    have hltData : i < bs.data.size := by rw [ByteArray.size_data]; exact hi
    have hlt : i < bs.data.toList.length := by rw [Array.length_toList]; exact hltData
    have hget : bs.get! i = bs.data.toList[i]'hlt := by
      cases bs with
      | mk data =>
        simp only [ByteArray.get!, getElem!_pos data i hltData]
        rfl
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget,
      List.getElem_cons_drop]
  | case2 i r hge =>
    have hle : bs.data.toList.length ≤ i := by
      rw [Array.length_toList, ByteArray.size_data]
      exact Nat.le_of_not_lt hge
    have hdrop : bs.data.toList.drop i = [] := List.drop_eq_nil_of_le hle
    simp [hdrop]

/-- `ByteArray.toList` coincides with `bs.data.toList`. -/
theorem byteArray_toList_eq_data_toList (bs : ByteArray) :
    bs.toList = bs.data.toList := by
  simpa [ByteArray.toList] using byteArray_toList_loop_eq bs 0 []

private theorem uint8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem toUInt32_shr_toUInt8 {w k : Nat} (hw : w < bvProgU32Bound) (hk : k < 32) :
    ((w.toUInt32 >>> k.toUInt32).toUInt8) = ((w / 2 ^ k) % 256).toUInt8 := by
  apply uint8_eq_of_toNat_eq
  have hw32 : w < UInt32.size := hw
  have hk32 : k < UInt32.size := Nat.lt_trans hk (by decide)
  simp only [Nat.toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
    UInt32.toNat_ofNat_of_lt' hw32, UInt32.toNat_ofNat_of_lt' hk32, Nat.mod_eq_of_lt hk,
    Nat.shiftRight_eq_div_pow, Nat.toUInt8, UInt8.toNat_ofNat',
    Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 256)]

/-- Pushing one `< 2^32` word onto `ba` appends its exact 4 little-endian bytes. -/
theorem pushWordU32LE_toList (ba : ByteArray) {w : Nat} (hw : w < bvProgU32Bound) :
    (pushWordU32LE ba w).toList =
      ba.toList ++ [(w % 256).toUInt8, ((w / 256) % 256).toUInt8,
        ((w / 65536) % 256).toUInt8, ((w / 16777216) % 256).toUInt8] := by
  have hb0 : w.toUInt32.toUInt8 = (w % 256).toUInt8 := by
    apply uint8_eq_of_toNat_eq
    have hw32 : w < UInt32.size := hw
    simp only [Nat.toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_ofNat_of_lt' hw32,
      Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 256)]
  have hb1 : (w.toUInt32 >>> 8).toUInt8 = ((w / 256) % 256).toUInt8 :=
    toUInt32_shr_toUInt8 hw (by decide : 8 < 32)
  have hb2 : (w.toUInt32 >>> 16).toUInt8 = ((w / 65536) % 256).toUInt8 :=
    toUInt32_shr_toUInt8 hw (by decide : 16 < 32)
  have hb3 : (w.toUInt32 >>> 24).toUInt8 = ((w / 16777216) % 256).toUInt8 :=
    toUInt32_shr_toUInt8 hw (by decide : 24 < 32)
  simp only [byteArray_toList_eq_data_toList, pushWordU32LE, ByteArray.data_push,
    Array.toList_push, hb0, hb1, hb2, hb3, List.append_assoc, List.cons_append, List.nil_append]

private theorem packWordsArrayU32LEGo_eq (words : Array Nat) :
    ∀ (i : Nat) (ba : ByteArray),
      packWordsArrayU32LEGo words i ba = packWordsU32LEGo (words.toList.drop i) ba := by
  intro i ba
  fun_induction packWordsArrayU32LEGo words i ba with
  | case1 i ba hlt hw ih =>
    have hlt' : i < words.toList.length := by rw [Array.length_toList]; exact hlt
    have hdrop : words.toList.drop i = words[i] :: words.toList.drop (i + 1) := by
      simpa using (List.getElem_cons_drop hlt').symm
    rw [hdrop, packWordsU32LEGo, ih]
    simp [hw]
  | case2 i ba hlt hge =>
    have hlt' : i < words.toList.length := by rw [Array.length_toList]; exact hlt
    have hdrop : words.toList.drop i = words[i] :: words.toList.drop (i + 1) := by
      simpa using (List.getElem_cons_drop hlt').symm
    rw [hdrop, packWordsU32LEGo]
    simp [hge]
  | case3 i ba hge =>
    have hdrop : words.toList.drop i = [] :=
      List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact Nat.le_of_not_lt hge)
    rw [hdrop, packWordsU32LEGo]

/-- `packWordsArrayU32LE` is extensionally identical to `packWordsU32LE words.toList`. -/
theorem packWordsArrayU32LE_eq_packWordsU32LE (words : Array Nat) :
    packWordsArrayU32LE words = packWordsU32LE words.toList := by
  unfold packWordsArrayU32LE packWordsU32LE
  have hcap : ByteArray.emptyWithCapacity (words.size * 4) =
      ByteArray.emptyWithCapacity (words.toList.length * 4) := by
    simp
  rw [hcap]
  simpa using packWordsArrayU32LEGo_eq words 0
    (ByteArray.emptyWithCapacity (words.toList.length * 4))

private def mkFraigStepsExpr (steps : Array FraigProofStep) : Expr := Id.run do
  let natTy := mkConst ``Nat []
  let boolTy := mkConst ``Bool []
  let trueE := mkConst ``Bool.true []
  let falseE := mkConst ``Bool.false []
  let litTy := mkApp2 (mkConst ``Prod [0, 0]) natTy boolTy
  let litNil := mkApp (mkConst ``List.nil [0]) litTy
  let litCons := mkApp (mkConst ``List.cons [0]) litTy
  let clauseTy := mkApp (mkConst ``List [0]) litTy
  let clNil := mkApp (mkConst ``List.nil [0]) clauseTy
  let clCons := mkApp (mkConst ``List.cons [0]) clauseTy
  let mkClauseE := fun (cl : Array (Nat × Bool)) => Id.run do
    let mut acc := litNil
    let mut i := cl.size
    while i > 0 do
      i := i - 1
      let (nd, pol) := cl[i]!
      let le := mkApp4 (mkConst ``Prod.mk [0, 0]) natTy boolTy
        (mkCachedNatLit nd) (if pol then trueE else falseE)
      acc := mkApp2 litCons le acc
    return acc
  let mkRupLemsE := fun (lems : Array (Array (Nat × Bool))) => Id.run do
    let mut acc := clNil
    let mut i := lems.size
    while i > 0 do
      i := i - 1
      acc := mkApp2 clCons (mkClauseE lems[i]!) acc
    return acc
  let mkU32E := fun (u : UInt32) => mkApp (mkConst ``UInt32.ofNat []) (mkCachedNatLit u.toNat)
  let stepTy := mkConst cecFraigStepName []
  let stepNil := mkApp (mkConst ``List.nil [0]) stepTy
  let stepCons := mkApp (mkConst ``List.cons [0]) stepTy
  let mut acc := stepNil
  let mut k := steps.size
  while k > 0 do
    k := k - 1
    let se := match steps[k]! with
      | .strash count hints =>
        mkApp2 (mkConst (cecFraigStepName ++ `strash) [])
          (mkCachedNatLit count) (mkNatListExprArray hints)
      | .equivSat target refLit cone =>
        mkApp3 (mkConst (cecFraigStepName ++ `equivSat) [])
          (mkCachedNatLit target) (mkU32E refLit) (mkNatListExprArray cone)
      | .equivRup target refLit cone rupLems =>
        mkApp4 (mkConst (cecFraigStepName ++ `equivRup) [])
          (mkCachedNatLit target) (mkU32E refLit)
          (mkNatListExprArray cone) (mkRupLemsE rupLems)
      | .outputSat cone =>
        mkApp (mkConst (cecFraigStepName ++ `outputSat) []) (mkNatListExprArray cone)
      | .outputRup cone rupLems =>
        mkApp2 (mkConst (cecFraigStepName ++ `outputRup) [])
          (mkNatListExprArray cone) (mkRupLemsE rupLems)
    acc := mkApp2 stepCons se acc
  return acc

/-- Build a zero-axiom (`<= std3`) `UnsatWitness` closing via kernel `Cec.verifyBvpFraig`. -/
def mkFraigProofWitness (words : Array Nat) (propFuel : Nat)
    (steps : Array FraigProofStep) : UnsatWitness :=
  let buildFn := fun (reflectedExpr : Expr) (_axiomDeclRange? : Option Syntax) => do
    let wsExpr := mkNatListExprArray words
    let stepsExpr := mkFraigStepsExpr steps
    let bvLogTy := mkConst ``BVLogicalExpr []
    let optBvLogTy := mkApp (mkConst ``Option [0]) bvLogTy
    let someExpr := mkApp2 (mkConst ``Option.some [0]) bvLogTy reflectedExpr
    let hparse := mkApp2 (mkConst ``Eq.refl [1]) optBvLogTy someExpr
    let hver := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool []) (mkConst ``Bool.true [])
    let unsatPrf := mkApp6 (mkConst cecUnsatOfVerifyBvpFraigName [])
      (mkCachedNatLit propFuel) wsExpr stepsExpr reflectedExpr hver hparse
    return (.anonymous, unsatPrf)
  {
    wordsArray := words
    wordCount := words.size
    packed := 0
    buildUnsatProof := buildFn
  }

/-- Wrap an externally kernel-checked UNSAT proof builder (such as `LeanQbe.Attest.runExec`
over `bvSolveBufUnit`, `shippedAriscaWasmUnit`, `cecUnit`, or `ariscaUnit`) as an `UnsatWitness`.
Never mints any axiom here; `buildFn` must return a kernel-valid proof of
`reflectedExpr.Unsat`. -/
def mkAttestedWitness (words : Array Nat)
    (buildFn : (reflectedExpr : Expr) → (axiomDeclRange? : Option Syntax) →
      MetaM (Name × Expr)) :
    UnsatWitness :=
  {
    wordsArray := words
    wordCount := words.size
    packed := packU32WordsArray words
    buildUnsatProof := buildFn
  }

/-- Run an attestation `MetaM` action on a dedicated worker task with `maxHeartbeats := 0`,
propagating updated `Meta.State` and `Core.State` back to the caller. -/
def withAttestHeartbeats {α : Type} (act : MetaM α) : MetaM α := do
  let cctx ← readThe Core.Context
  let cstate ← getThe Core.State
  let mctx ← readThe Meta.Context
  let mstate ← getThe Meta.State
  let t ← (IO.asTask (prio := .dedicated) do
    (act.run mctx mstate).toIO { cctx with maxHeartbeats := 0 } cstate : IO _)
  match ← (IO.wait t : IO _) with
  | .ok ((val, mstate'), cstate') =>
    set (mstate' : Meta.State)
    set (cstate' : Core.State)
    return val
  | .error e =>
    throwError "{e}"

/-- Default AIG gate threshold up to which `cec_decide` replays `FraigStep`s in-kernel
with zero custom axioms (`<= std3`); larger miters certify via `LeanQbe.Attest.runExec`
over `cecProc` (`<= std3 + LeanQbeAttest`). -/
def defaultMaxKernelFraigGates : Nat := 256

/-- Outcome of `solveBvpCecWithStats`. -/
inductive CecSolveResult where
  | unsat (witness : UnsatWitness) (zeroAxiom : Bool)
  | sat (cexWords? : Option (Array UInt32))
  | reject
  deriving Inhabited

/-- Detailed metrics + outcome returned by `solveBvpCecWithStats`. -/
structure CecSolveOutcome where
  result : CecSolveResult
  nPi : Nat := 0
  aigGates : Nat := 0
  nOut : Nat := 0
  hintsBytes : Nat := 0
  nMerged : Nat := 0
  nOps : Nat := 0
  bitblastNs : Nat := 0
  hintGenNs : Nat := 0
  cecVerifyNs : Nat := 0
  workBytesUsed : Nat := 0
  attempts : Nat := 0
  deriving Inhabited

/-- `LeanQbe.Attest`-backed `bv_solve_bytes_buf` solver hook installed by
`BvDecideQbe.BvSolveRunExec`. Takes `(words, progBA, initWorkBytes, maxWorkBytes, fuel,
tryDirectRunExec)` and returns `SolveOutcome` (`0` axioms on non-UNSAT or probing). -/
abbrev BvSolveRunExecHook :=
  Array Nat → ByteArray → UInt64 → UInt64 → UInt64 → Bool → MetaM SolveOutcome

private initialize gBvSolveRunExecHook :
    Std.Mutex (Nat × Option BvSolveRunExecHook × Option BvSolveRunExecHook) ←
  Std.Mutex.new (0, none, none)

/-- Install or clear the default `LeanQbe.Attest`-backed `bv_solve_bytes_buf` hook. -/
def setBvSolveRunExecHook (h? : Option BvSolveRunExecHook) : IO Unit :=
  gBvSolveRunExecHook.atomically do
    let (depth, _, _) ← get
    set (depth, h?, h?)

private def getBvSolveRunExecHook : IO (Option BvSolveRunExecHook) :=
  gBvSolveRunExecHook.atomically do
    return (← get).2.1

/-- Run `act` with `hook` installed as the `runExec` `bv_solve_bytes_buf` hook across concurrent
elaboration threads, restoring the prior hook only when the outermost active scope exits. -/
def withBvSolveRunExecHook {m : Type → Type} [Monad m] [MonadLiftT IO m] [MonadFinally m]
    {α : Type} (hook : BvSolveRunExecHook) (act : m α) : m α := do
  (gBvSolveRunExecHook.atomically do
    let (depth, cur, saved) ← get
    let saved' := if depth == 0 then cur else saved
    set (depth + 1, some hook, saved') : IO Unit)
  try act
  finally
    (gBvSolveRunExecHook.atomically do
      let (depth, cur, saved) ← get
      if depth <= 1 then
        set (0, saved, (none : Option BvSolveRunExecHook))
      else
        set (depth - 1, cur, saved) : IO Unit)

/-- Solve a `BVP1` 32-bit `Array Nat` word stream via `LeanQbe.Attest` (`probeExec` / `runExec`
over `bvSolveBufProc`), with deterministic `2x` workspace retry on `.workTooSmall`.
When `tryDirectRunExec := false` (default), strictly zero axioms are emitted until
`witness.buildUnsatProof` is invoked on commit. -/
def solveBVProgArrayWithStats (words : Array Nat)
    (initWorkBytes : UInt64 := defaultInitWorkBytes)
    (maxWorkBytes : UInt64 := defaultMaxWorkBytes)
    (fuel : UInt64 := defaultFuel)
    (tryDirectRunExec : Bool := false) : MetaM SolveOutcome := do
  let some progBA := packWordsArrayU32LE words
    | return { result := .unknown, workBytesUsed := 0, attempts := 0 }
  let some hook ← (getBvSolveRunExecHook : IO _)
    | throwError "bv_decide_qbe: `BvDecideQbe.BvSolveRunExec` hook not initialized \
        (import `BvDecideQbe` or `BvDecideQbe.BvSolveRunExec`)"
  hook words progBA initWorkBytes maxWorkBytes fuel tryDirectRunExec

/-- Solve a `BVP1` 32-bit `List Nat` word stream via `LeanQbe.Attest`, returning `SolveOutcome`.
Zero axioms are emitted until `witness.buildUnsatProof` is invoked on commit. -/
def solveBVProgWithStats (words : List Nat)
    (initWorkBytes : UInt64 := defaultInitWorkBytes)
    (maxWorkBytes : UInt64 := defaultMaxWorkBytes)
    (fuel : UInt64 := defaultFuel)
    (tryDirectRunExec : Bool := false) : MetaM SolveOutcome :=
  solveBVProgArrayWithStats words.toArray initWorkBytes maxWorkBytes fuel tryDirectRunExec

/-- Solve a `BVP1` 32-bit `List Nat` word stream via `LeanQbe.Attest`. -/
def solveBVProg (words : List Nat)
    (initWorkBytes : UInt64 := defaultInitWorkBytes)
    (maxWorkBytes : UInt64 := defaultMaxWorkBytes)
    (fuel : UInt64 := defaultFuel) : MetaM VerifiedSolveResult := do
  return (← solveBVProgWithStats words initWorkBytes maxWorkBytes fuel).result

end BvDecideQbe
