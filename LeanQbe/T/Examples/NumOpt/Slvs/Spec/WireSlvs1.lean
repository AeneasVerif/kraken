/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.KrawczykMath
public import LeanQbe.T.Examples.BRep.Ref.Tier0
meta import LeanQbe.T.Native.Std3Guard
import Init.Grind

/-!
# `NumOpt.Slvs.Spec.WireSlvs1`: Frozen `SLVS1` Wire Format & Certified Witness

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`, zero C0/Proof imports) specification matching
`runtime/slvs1_krawczyk_abi.h`, `Src/c0/slvs1_krawczyk_checker.h`, and `Spec/KrawczykMath.lean`
verbatim:
1. Frozen `SLVS1` 64-byte header, 8-byte-aligned payload offsets (`slvs1ExpectedBytes`), scratch
   sizing (`slvs1ScratchBytes`), 48-byte `Slvs1CertOut`, and exact wire decoders
   (`decodeSlvs1Words`, `decodeSlvs1Bytes`, `decodeSlvs1OutWords`, `decodeSlvs1OutBytes`).
2. `Slvs1Problem` with canonical projection `toSlvsDag : SlvsDag` (`dagValid : SlvsDagValid`),
   parameter/active interval box `boxXIv`, and `fb64ToKrawIv` bridge from `BRep.Ref.Fb64Word`.
3. `Slvs1ResidualWitness`, `Slvs1KrawczykWitness`, and `Slvs1CheckBytesWitness` exposing
   `DagValIvOk`, `DagStrictValIvOk`, `DagSlopeIvOk`, `wIv`, `eIv`, contraction & centered
   Krawczyk box bounds directly compatible with `KrawczykMath.krawczyk_core` and `CertifyBox`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Spec

open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Frozen `SLVS1` Wire Constants & Sizing Helpers -/

abbrev slvs1Magic : Nat := 0x3153564C
abbrev slvs1Version : Nat := 1
abbrev slvs1MaxVars : Nat := 2048
abbrev slvs1MaxEqs : Nat := 2048
abbrev slvs1MaxNodes : Nat := 65536
abbrev slvs1MaxConsts : Nat := 65536
abbrev slvs1MaxGuards : Nat := 2048

abbrev slvs1HdrBytes : Nat := 64
abbrev slvs1OutBytes : Nat := 48
abbrev slvs1TmpBalls : Nat := 10
abbrev slvs1TmpBytes : Nat := 160

abbrev slvs1FlagResidualOnly : Nat := 1
abbrev slvs1FlagCheckBoxGdt : Nat := 2

def slvs1OkKrawczyk : BitVec 64 := 1#64
def slvs1OkResidual : BitVec 64 := 2#64
def slvs1ErrBadWire : BitVec 64 := 3#64
def slvs1ErrResidual : BitVec 64 := 4#64
def slvs1ErrRank : BitVec 64 := 5#64
def slvs1ErrKrawczyk : BitVec 64 := 6#64
def slvs1ErrDomain : BitVec 64 := 7#64
def slvs1ErrScratch : BitVec 64 := 8#64

/-- Round `x` up to the next multiple of `8`. -/
def slvs1Align8 (x : Nat) : Nat := ((x + 7) / 8) * 8

/-- Valid header dimensions & flags check matching `slvs1_expected_bytes`. -/
def slvs1ValidDims (flags nVars mEqs nNodes nConsts nGuards : Nat) : Bool :=
  let boxGdt := (flags / 2) % 2 == 1
  !(flags ≥ 4 ||
     nVars == 0 || nVars > slvs1MaxVars ||
     mEqs == 0 || mEqs > slvs1MaxEqs || mEqs > nVars ||
     nNodes == 0 || nNodes > slvs1MaxNodes ||
     nConsts > slvs1MaxConsts ||
     (if boxGdt then nGuards > slvs1MaxGuards else nGuards != 0))

/-- Raw payload size formula for validated `(flags, nVars, mEqs, nNodes, nConsts, nGuards)`. -/
def slvs1PayloadBytesRaw (flags nVars mEqs nNodes nConsts nGuards : Nat) : Nat :=
  let resOnly := flags % 2 == 1
  let boxGdt := (flags / 2) % 2 == 1
  let base := slvs1HdrBytes +
    16 * nNodes +
    8 * nConsts +
    slvs1Align8 (4 * mEqs) +
    slvs1Align8 (4 * mEqs) +
    8 * nVars +
    8 * mEqs +
    (if resOnly then 0 else 8 * mEqs * mEqs)
  if boxGdt then
    base + 8 * nVars + (if nGuards > 0 then slvs1Align8 (4 * nGuards) else 0)
  else
    base

/-- Exact `SLVS1` wire payload byte length (`0` on invalid header dimensions/flags), matching
`slvs1_expected_bytes` in `slvs1_krawczyk_checker.h`. -/
def slvs1ExpectedBytes (flags nVars mEqs nNodes nConsts nGuards : Nat) : Nat :=
  if slvs1ValidDims flags nVars mEqs nNodes nConsts nGuards then
    slvs1PayloadBytesRaw flags nVars mEqs nNodes nConsts nGuards
  else
    0

/-- Exact scratch byte requirement matching `slvs1_scratch_bytes` in `slvs1_krawczyk_checker.h`. -/
def slvs1ScratchBytes (flags nVars mEqs nNodes : Nat) : Nat :=
  let resOnly := flags % 2 == 1
  let base := slvs1TmpBytes + slvs1Align8 (4 * nVars) + 16 * nNodes + 16 * mEqs
  if resOnly then base else base + 16 * nNodes + 16 * mEqs * mEqs

/-- Little-endian 8-byte chunk to `BitVec 64`. -/
def slvs1LeBytes8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  BitVec.ofNat 64 (
    b0.toNat +
    b1.toNat * 2 ^ 8 +
    b2.toNat * 2 ^ 16 +
    b3.toNat * 2 ^ 24 +
    b4.toNat * 2 ^ 32 +
    b5.toNat * 2 ^ 40 +
    b6.toNat * 2 ^ 48 +
    b7.toNat * 2 ^ 56)

/-- Parse a little-endian byte list into 64-bit words (`none` if length is not a multiple of 8). -/
def slvs1BytesToWords64 (bs : List UInt8) : Option (List (BitVec 64)) :=
  if bs.length % 8 != 0 then none
  else
    some ((List.range (bs.length / 8)).map fun i =>
      slvs1LeBytes8
        (bs.getD (8 * i) 0) (bs.getD (8 * i + 1) 0)
        (bs.getD (8 * i + 2) 0) (bs.getD (8 * i + 3) 0)
        (bs.getD (8 * i + 4) 0) (bs.getD (8 * i + 5) 0)
        (bs.getD (8 * i + 6) 0) (bs.getD (8 * i + 7) 0))

/-- Extract a little-endian `u32` at 32-bit index `idx` starting from 64-bit word offset `w0`. -/
def slvs1GetU32 (ws : List (BitVec 64)) (w0 idx : Nat) : Nat :=
  let w := ws.getD (w0 + idx / 2) 0#64
  if idx % 2 == 0 then w.toNat % 2 ^ 32 else w.toNat / 2 ^ 32

/-! ## 2. Decoded `SLVS1` Problem & 48-Byte Output Struct -/

/-- Strict topological & unused-operand invariant for wire node `i`. -/
def SlvsNode.ValidWireAt (nVars nConsts i : Nat) (nd : SlvsNode) : Prop :=
  match nd.op with
  | .const => nd.a < nConsts ∧ nd.b = 0
  | .param => nd.a < nVars ∧ nd.b = 0
  | .add | .sub | .mul | .div => nd.a < i ∧ nd.b < i
  | .neg | .sqrt | .square => nd.a < i ∧ nd.b = 0

/-- Validated `SLVS1` constraint-certification instance decoded from a flat byte buffer. -/
structure Slvs1Problem where
  flags : Nat
  resOnly : Bool
  boxGdt : Bool
  nVars : Nat
  mEqs : Nat
  nNodes : Nat
  nConsts : Nat
  nGuards : Nat
  hflags : flags < 4 ∧
    resOnly = (flags % 2 == 1) ∧
    boxGdt = ((flags / 2) % 2 == 1)
  hnVars : 1 ≤ nVars ∧ nVars ≤ slvs1MaxVars
  hmEqs : 1 ≤ mEqs ∧ mEqs ≤ slvs1MaxEqs ∧ mEqs ≤ nVars
  hnNodes : 1 ≤ nNodes ∧ nNodes ≤ slvs1MaxNodes
  hnConsts : nConsts ≤ slvs1MaxConsts
  hnGuards : (boxGdt = true → nGuards ≤ slvs1MaxGuards) ∧ (boxGdt = false → nGuards = 0)
  epsRes : Rat
  hepsRes : 0 ≤ epsRes
  kappaMax : Rat
  hkappaMax : (resOnly = false → 0 < kappaMax) ∧ 0 ≤ kappaMax ∧ kappaMax < 1
  nodes : Fin nNodes → SlvsNode
  hnodes : ∀ i : Fin nNodes, (nodes i).ValidWireAt nVars nConsts i.val
  consts : Fin nConsts → Rat
  eqRoots : Fin mEqs → Fin nNodes
  freeIdx : Fin mEqs → Fin nVars
  hfreeInj : Function.Injective freeIdx
  xStar : Fin nVars → Rat
  boxRad : Fin mEqs → Rat
  hboxRad : ∀ c : Fin mEqs, (resOnly = false → 0 < boxRad c) ∧ 0 ≤ boxRad c
  rMat : Fin mEqs → Fin mEqs → Rat
  xRad : Fin nVars → Rat
  hxRad : (∀ k : Fin nVars, 0 ≤ xRad k) ∧
    (boxGdt = false → ∀ k : Fin nVars, xRad k = 0) ∧
    (∀ c : Fin mEqs, xRad (freeIdx c) = 0)
  guardRoots : Fin nGuards → Fin nNodes

/-- Canonical `KrawczykMath.SlvsDag` projection of a decoded `Slvs1Problem`. -/
def Slvs1Problem.toSlvsDag (P : Slvs1Problem) : SlvsDag where
  nVars := P.nVars
  nNodes := P.nNodes
  nConsts := P.nConsts
  nodes := P.nodes
  consts := P.consts

/-- Computable inverse lookup for active variable index `k`. -/
def Slvs1Problem.findFree? (P : Slvs1Problem) (k : Fin P.nVars) : Option (Fin P.mEqs) :=
  (List.finRange P.mEqs).find? (fun c => P.freeIdx c == k)

/-- Input variable interval box `xIv` (`useBoxRad = false` fixes active vars to `xStar`;
`useBoxRad = true` varies active var `freeIdx c` over `[xStar - boxRad c, xStar + boxRad c]`;
fixed vars always vary over `[xStar - xRad k, xStar + xRad k]`). -/
def Slvs1Problem.boxXIv (P : Slvs1Problem) (useBoxRad : Bool) (k : Fin P.nVars) : KrawIv :=
  match P.findFree? k with
  | some c =>
    if useBoxRad then ⟨P.xStar k - P.boxRad c, P.xStar k + P.boxRad c⟩
    else KrawIv.point (P.xStar k)
  | none =>
    ⟨P.xStar k - P.xRad k, P.xStar k + P.xRad k⟩

/-- 48-byte decoded `Slvs1CertOut` report (matching `slvs1_krawczyk_abi.h:90-97`). -/
structure Slvs1CertOut where
  status : BitVec 64
  dof : Nat
  maxAbsResBits : BitVec 64
  kappaInfBits : BitVec 64
  certRadiusBits : BitVec 64
  reserved : BitVec 64
  deriving DecidableEq, Repr

def Slvs1CertOut.maxAbsRes (o : Slvs1CertOut) : Rat := f64BitsToRat o.maxAbsResBits
def Slvs1CertOut.kappaInf (o : Slvs1CertOut) : Rat := f64BitsToRat o.kappaInfBits
def Slvs1CertOut.certRadius (o : Slvs1CertOut) : Rat := f64BitsToRat o.certRadiusBits

/-- Decode the 48-byte `Slvs1CertOut` from the first 6 little-endian 64-bit words. -/
def decodeSlvs1OutWords (ows : List (BitVec 64)) : Option Slvs1CertOut :=
  if ows.length < 6 then none
  else
    some {
      status := ows.getD 0 0#64
      dof := (ows.getD 1 0#64).toNat
      maxAbsResBits := ows.getD 2 0#64
      kappaInfBits := ows.getD 3 0#64
      certRadiusBits := ows.getD 4 0#64
      reserved := ows.getD 5 0#64
    }

def decodeSlvs1OutBytes (bs : List UInt8) : Option Slvs1CertOut :=
  if bs.length < slvs1OutBytes then none
  else
    match slvs1BytesToWords64 (bs.take slvs1OutBytes) with
    | some ows => decodeSlvs1OutWords ows
    | none => none

/-- Exact `KrawIv` projection of a non-indeterminate `Fb64Word`. -/
def fb64ToKrawIv (w : Fb64Word) : KrawIv :=
  { lo := dyadicVal (w.mid_m.toInt - Int.ofNat w.rad_m.toNat) w.exp.toInt
    hi := dyadicVal (w.mid_m.toInt + Int.ofNat w.rad_m.toNat) w.exp.toInt }

/-! ## 3. Exact `SLVS1` Wire Validator & Decoder (`decodeSlvs1Words`, `decodeSlvs1Bytes`) -/

def slvs1CheckNodeWord (ws : List (BitVec 64)) (nVars nConsts i : Nat) : Bool :=
  let op := slvs1GetU32 ws 8 (4 * i)
  let a := slvs1GetU32 ws 8 (4 * i + 1)
  let b := slvs1GetU32 ws 8 (4 * i + 2)
  let pad := slvs1GetU32 ws 8 (4 * i + 3)
  if pad != 0 || op > 8 then false
  else if op == 0 then decide (a < nConsts ∧ b = 0)
  else if op == 1 then decide (a < nVars ∧ b = 0)
  else if op ≥ 6 then decide (a < i ∧ b = 0)
  else decide (a < i ∧ b < i)

def slvs1ExtractNode (ws : List (BitVec 64)) (i : Nat) : SlvsNode :=
  let opN := slvs1GetU32 ws 8 (4 * i)
  let a := slvs1GetU32 ws 8 (4 * i + 1)
  let b := slvs1GetU32 ws 8 (4 * i + 2)
  { op := (SlvsOp.ofNat? opN).getD .const, a := a, b := b }

def slvs1F64IsNonneg (u : BitVec 64) : Bool :=
  f64BitsIsFinite u && (((u &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) || ((u >>> 63) == 0#64))

def slvs1F64IsPos (u : BitVec 64) : Bool :=
  f64BitsIsFinite u && ((u >>> 63) == 0#64) && (u != 0#64)

def slvs1F64IsZero (u : BitVec 64) : Bool :=
  (u &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64

def slvs1F64LtOne (u : BitVec 64) : Bool :=
  slvs1F64IsNonneg u && (slvs1F64IsZero u || decide (u < 0x3FF0000000000000#64))

/-- Validate DAG nodes, constants, `eq_roots`, `free_idx` bounds & distinctness. -/
def slvs1CheckPayloadCore (ws : List (BitVec 64)) (nVars mEqs nNodes nConsts : Nat) : Bool :=
  let wConsts := 8 + 2 * nNodes
  let wEq := wConsts + nConsts
  let wFree := wEq + slvs1Align8 (4 * mEqs) / 8
  (List.finRange nNodes).all (fun i => slvs1CheckNodeWord ws nVars nConsts i.val) &&
  (List.finRange nConsts).all (fun k => f64BitsIsFinite (ws.getD (wConsts + k.val) 0#64)) &&
  (List.finRange mEqs).all (fun r => decide (slvs1GetU32 ws wEq r.val < nNodes)) &&
  (List.finRange mEqs).all (fun c => decide (slvs1GetU32 ws wFree c.val < nVars)) &&
  (List.finRange mEqs).all (fun c1 =>
    (List.finRange mEqs).all (fun c2 =>
      decide (slvs1GetU32 ws wFree c1.val = slvs1GetU32 ws wFree c2.val → c1 = c2)))

/-- Validate `x_star`, `box_rad`, and optional `R_mat`. -/
def slvs1CheckPayloadBaseVecs (ws : List (BitVec 64))
    (resOnly : Bool) (nVars mEqs wXStar : Nat) : Bool :=
  let wBRad := wXStar + nVars
  let wRMat := wBRad + mEqs
  (List.finRange nVars).all (fun v => f64BitsIsFinite (ws.getD (wXStar + v.val) 0#64)) &&
  (List.finRange mEqs).all (fun c =>
    let rb := ws.getD (wBRad + c.val) 0#64
    if resOnly then slvs1F64IsNonneg rb else slvs1F64IsPos rb) &&
  (if resOnly then true
   else (List.finRange (mEqs * mEqs)).all
     (fun p => f64BitsIsFinite (ws.getD (wRMat + p.val) 0#64)))

/-- Validate optional `x_rad` and `guard_roots` in `CHECK_BOX_GDT` mode. -/
def slvs1CheckPayloadGdtVecs (ws : List (BitVec 64))
    (nVars mEqs nNodes nGuards wFree wXRad : Nat) : Bool :=
  let wGuard := wXRad + nVars
  (List.finRange nVars).all (fun k => slvs1F64IsNonneg (ws.getD (wXRad + k.val) 0#64)) &&
  (List.finRange mEqs).all (fun c =>
    slvs1F64IsZero (ws.getD (wXRad + slvs1GetU32 ws wFree c.val) 0#64)) &&
  (List.finRange nGuards).all (fun g => decide (slvs1GetU32 ws wGuard g.val < nNodes))

/-- Computable validator for the payload body of a header-checked `SLVS1` word stream. -/
def slvs1CheckPayload (ws : List (BitVec 64)) (flags nVars mEqs nNodes nConsts nGuards : Nat) :
    Bool :=
  let resOnly := flags % 2 == 1
  let boxGdt := (flags / 2) % 2 == 1
  let mU32Words := slvs1Align8 (4 * mEqs) / 8
  let wFree := 8 + 2 * nNodes + nConsts + mU32Words
  let wXStar := wFree + mU32Words
  let wXRad := wXStar + nVars + mEqs + (if resOnly then 0 else mEqs * mEqs)
  slvs1CheckPayloadCore ws nVars mEqs nNodes nConsts &&
  slvs1CheckPayloadBaseVecs ws resOnly nVars mEqs wXStar &&
  (if boxGdt then slvs1CheckPayloadGdtVecs ws nVars mEqs nNodes nGuards wFree wXRad else true)

/-- Pure boolean header validator matching `slvs1_check_krawczyk_iv64`. -/
def slvs1CheckHeader (ws : List (BitVec 64)) : Bool :=
  if ws.length < 8 then false
  else
    let magic := slvs1GetU32 ws 0 0
    let ver := slvs1GetU32 ws 0 1
    let flags := slvs1GetU32 ws 0 2
    let nVars := slvs1GetU32 ws 0 3
    let mEqs := slvs1GetU32 ws 0 4
    let nNodes := slvs1GetU32 ws 0 5
    let nConsts := slvs1GetU32 ws 0 6
    let nGuards := slvs1GetU32 ws 0 7
    let epsBits := ws.getD 4 0#64
    let kmaxBits := ws.getD 5 0#64
    let totalBytes := (ws.getD 6 0#64).toNat
    let reserved := ws.getD 7 0#64
    let resOnly := flags % 2 == 1
    let boxGdt := (flags / 2) % 2 == 1
    let expected := slvs1ExpectedBytes flags nVars mEqs nNodes nConsts nGuards
    decide (magic = slvs1Magic) &&
    decide (ver = slvs1Version) &&
    (reserved == 0#64) &&
    decide (flags < 4) &&
    decide (1 ≤ nVars ∧ nVars ≤ slvs1MaxVars) &&
    decide (1 ≤ mEqs ∧ mEqs ≤ slvs1MaxEqs ∧ mEqs ≤ nVars) &&
    decide (1 ≤ nNodes ∧ nNodes ≤ slvs1MaxNodes) &&
    decide (nConsts ≤ slvs1MaxConsts) &&
    (if boxGdt then decide (nGuards ≤ slvs1MaxGuards) else decide (nGuards = 0)) &&
    decide (expected ≠ 0 ∧ totalBytes = expected ∧ ws.length * 8 = expected) &&
    slvs1F64IsNonneg epsBits &&
    (if resOnly then true else slvs1F64IsPos kmaxBits) &&
    slvs1F64LtOne kmaxBits

end

/-! ### Decoding Soundness Lemmas -/

public section

theorem Slvs1Problem.dagValid (P : Slvs1Problem) : SlvsDagValid P.toSlvsDag := by
  intro i
  have h := P.hnodes i
  unfold SlvsNode.ValidWireAt at h
  dsimp only [Slvs1Problem.toSlvsDag]
  cases hop : (P.nodes i).op <;> simp only [hop] at h ⊢
  · exact h.1
  · exact h.1
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h.1
  · exact h.1
  · exact h.1

theorem Slvs1Problem.findFree?_freeIdx (P : Slvs1Problem) (c : Fin P.mEqs) :
    P.findFree? (P.freeIdx c) = some c := by
  unfold Slvs1Problem.findFree?
  cases h : (List.finRange P.mEqs).find? (fun c' => P.freeIdx c' == P.freeIdx c) with
  | none =>
    have hfalse := List.find?_eq_none.mp h c (List.mem_finRange c)
    simp at hfalse
  | some c' =>
    have hbeq := List.find?_some (p := fun c' => P.freeIdx c' == P.freeIdx c) h
    have heq : P.freeIdx c' = P.freeIdx c := eq_of_beq hbeq
    rw [P.hfreeInj heq]

theorem Slvs1Problem.findFree?_fixed (P : Slvs1Problem) (k : Fin P.nVars)
    (hfix : ∀ c : Fin P.mEqs, P.freeIdx c ≠ k) :
    P.findFree? k = none := by
  unfold Slvs1Problem.findFree?
  exact List.find?_eq_none.mpr fun c _ => by
    simp [beq_iff_eq, hfix c]

theorem Slvs1Problem.boxXIv_free (P : Slvs1Problem) (useBoxRad : Bool) (c : Fin P.mEqs) :
    P.boxXIv useBoxRad (P.freeIdx c) =
      if useBoxRad then ⟨P.xStar (P.freeIdx c) - P.boxRad c, P.xStar (P.freeIdx c) + P.boxRad c⟩
      else KrawIv.point (P.xStar (P.freeIdx c)) := by
  unfold Slvs1Problem.boxXIv
  rw [P.findFree?_freeIdx c]

theorem Slvs1Problem.boxXIv_fixed (P : Slvs1Problem) (useBoxRad : Bool) (k : Fin P.nVars)
    (hfix : ∀ c : Fin P.mEqs, P.freeIdx c ≠ k) :
    P.boxXIv useBoxRad k = ⟨P.xStar k - P.xRad k, P.xStar k + P.xRad k⟩ := by
  unfold Slvs1Problem.boxXIv
  rw [P.findFree?_fixed k hfix]

theorem slvs1_allFin_sound {n : Nat} (p : Fin n → Bool)
    (h : (List.finRange n).all p = true) : ∀ i : Fin n, p i = true := by
  intro i
  exact (List.all_eq_true.mp h) i (List.mem_finRange i)

private theorem slvs1_dyadicVal_nonneg {m : Int} (hm : 0 ≤ m) (e : Int) :
    (0 : Rat) ≤ dyadicVal m e := by
  unfold dyadicVal
  split
  · exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr hm) (Rat.le_of_lt (Rat.pow_pos (by decide)))
  · rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr hm)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide))))

private theorem slvs1_dyadicVal_pos {m : Int} (hm : 0 < m) (e : Int) :
    (0 : Rat) < dyadicVal m e := by
  unfold dyadicVal
  split
  · exact Rat.mul_pos (Rat.intCast_pos.mpr hm) (Rat.pow_pos (by decide))
  · rw [Rat.div_def]
    exact Rat.mul_pos (Rat.intCast_pos.mpr hm) (Rat.inv_pos.mpr (Rat.pow_pos (by decide)))

private theorem slvs1_f64SignBit_false_of_ushr {u : BitVec 64} (h : u >>> 63 = 0#64) :
    f64SignBit u = false := by
  unfold f64SignBit; simp [h]

theorem slvs1_f64BitsToRat_zero {u : BitVec 64} (hz : slvs1F64IsZero u = true) :
    f64BitsToRat u = 0 := by
  unfold slvs1F64IsZero at hz
  have hmask : u &&& 0x7FFFFFFFFFFFFFFF#64 = 0#64 := eq_of_beq hz
  have hmod : u.toNat % 2 ^ 63 = 0 := by
    have := congrArg BitVec.toNat hmask
    rw [BitVec.toNat_and, show (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod] at this
    exact this
  have hexp : f64ExpBits u = 0 := by
    unfold f64ExpBits
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have hlt := u.isLt; omega
  have hfrac : f64FracBits u = 0 := by
    unfold f64FracBits
    rw [BitVec.toNat_and, show (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  unfold f64BitsToRat
  rw [hexp, hfrac]
  have hd0 : dyadicVal 0 (-1074) = 0 := dyadicVal_zero (-1074)
  change (if f64SignBit u then -dyadicVal 0 (-1074) else dyadicVal 0 (-1074)) = 0
  rw [hd0]; split <;> decide

theorem slvs1_f64BitsToRat_nonneg {u : BitVec 64} (h : slvs1F64IsNonneg u = true) :
    0 ≤ f64BitsToRat u := by
  unfold slvs1F64IsNonneg at h
  have h1 := Bool.and_eq_true_iff.mp h
  rcases Bool.or_eq_true_iff.mp h1.2 with hz | hpos
  · rw [slvs1_f64BitsToRat_zero (by unfold slvs1F64IsZero; exact hz)]; decide
  · have hsign : f64SignBit u = false := slvs1_f64SignBit_false_of_ushr (eq_of_beq hpos)
    unfold f64BitsToRat
    simp only [hsign, Bool.false_eq_true, ↓reduceIte]
    split
    · exact slvs1_dyadicVal_nonneg (Int.natCast_nonneg _) _
    · exact slvs1_dyadicVal_nonneg (Int.natCast_nonneg _) _

theorem slvs1_f64BitsToRat_pos {u : BitVec 64} (h : slvs1F64IsPos u = true) :
    0 < f64BitsToRat u := by
  unfold slvs1F64IsPos at h
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have hsign : f64SignBit u = false := slvs1_f64SignBit_false_of_ushr (eq_of_beq h2.2)
  have hne : u.toNat ≠ 0 := fun h0 => (bne_iff_ne.mp h1.2) (BitVec.eq_of_toNat_eq h0)
  have hlt63 : u.toNat < 2 ^ 63 := by
    have hsh := congrArg BitVec.toNat (eq_of_beq h2.2)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hsh
    change u.toNat / 2 ^ 63 = 0 at hsh
    have := u.isLt; omega
  unfold f64BitsToRat
  simp only [hsign, Bool.false_eq_true, ↓reduceIte]
  by_cases he : f64ExpBits u = 0
  · simp only [he, beq_self_eq_true, ↓reduceIte]
    have hfracPos : 0 < f64FracBits u := by
      unfold f64ExpBits at he; unfold f64FracBits
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod] at he
      rw [BitVec.toNat_and, show (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    exact slvs1_dyadicVal_pos (Int.natCast_pos.mpr hfracPos) _
  · simp only [beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ↓reduceIte]
    have hmPos : 0 < (1 <<< 52) + f64FracBits u := by
      have : 0 < (1 <<< 52 : Nat) := by decide
      omega
    exact slvs1_dyadicVal_pos (Int.natCast_pos.mpr hmPos) _

private theorem rat_natCast_pow2 (k : Nat) : ((2 ^ k : Nat) : Rat) = (2 : Rat) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Rat.natCast_mul, Rat.pow_succ, ih]; rfl

private theorem nat_lt_pow2_of_le {a m n : Nat} (h1 : a < 2 ^ m) (h2 : m ≤ n) : a < 2 ^ n :=
  Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)

theorem slvs1_f64BitsToRat_lt_one {u : BitVec 64} (h : slvs1F64LtOne u = true) :
    0 ≤ f64BitsToRat u ∧ f64BitsToRat u < 1 := by
  unfold slvs1F64LtOne at h
  have h1 := Bool.and_eq_true_iff.mp h
  refine ⟨slvs1_f64BitsToRat_nonneg h1.1, ?_⟩
  rcases Bool.or_eq_true_iff.mp h1.2 with hz | hlt
  · rw [slvs1_f64BitsToRat_zero hz]; decide
  · have huLt : u.toNat < 1023 * 2 ^ 52 := by
      have := of_decide_eq_true hlt
      rw [BitVec.lt_def] at this
      exact this
    have hsign : f64SignBit u = false := by
      unfold f64SignBit
      rw [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      change u.toNat / 2 ^ 63 = 0; omega
    have hexpLt : f64ExpBits u < 1023 := by
      unfold f64ExpBits
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      omega
    have hfracLt : f64FracBits u < 2 ^ 52 := by
      unfold f64FracBits
      rw [BitVec.toNat_and, show (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos 52)
    unfold f64BitsToRat
    simp only [hsign, Bool.false_eq_true, ↓reduceIte]
    by_cases he : f64ExpBits u = 0
    · simp only [he, beq_self_eq_true, ↓reduceIte]
      unfold dyadicVal
      have hneg : ¬((0 : Int) ≤ -1074) := by decide
      simp only [hneg, ↓reduceIte]
      let k1074 : Nat := (-(-1074 : Int)).toNat
      have hk1074 : 52 ≤ k1074 := by decide
      have hden : (0 : Rat) < (2 : Rat) ^ k1074 := Rat.pow_pos (by decide)
      have h2lt : f64FracBits u < 2 ^ k1074 := nat_lt_pow2_of_le hfracLt hk1074
      have hnum : ((Int.ofNat (f64FracBits u)) : Rat) < (2 : Rat) ^ k1074 := by
        rw [Int.ofNat_eq_natCast, Rat.intCast_natCast, ← rat_natCast_pow2 k1074]
        exact Rat.natCast_lt_natCast.mpr h2lt
      have hmul := Rat.mul_lt_mul_of_pos_right hnum (Rat.inv_pos.mpr hden)
      rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hden)] at hmul
      change (Int.ofNat (f64FracBits u) : Rat) / (2 : Rat) ^ k1074 < 1
      rwa [Rat.div_def]
    · have hne : (f64ExpBits u == 0) = false := beq_eq_false_iff_ne.mpr he
      rw [hne, ite_eq_right (by decide)]
      unfold dyadicVal
      have hneg : ¬((0 : Int) ≤ Int.ofNat (f64ExpBits u) - 1075) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [ite_eq_right hneg]
      let k : Nat := (-(Int.ofNat (f64ExpBits u) - 1075)).toNat
      have hk : 53 ≤ k := by dsimp [k]; omega
      have hden : (0 : Rat) < (2 : Rat) ^ k := Rat.pow_pos (by decide)
      have h2lt : (1 <<< 52) + f64FracBits u < 2 ^ k := by
        have h1 : (1 <<< 52) + f64FracBits u < 2 ^ 53 := by
          have : (1 <<< 52 : Nat) = 2 ^ 52 := by decide
          omega
        exact nat_lt_pow2_of_le h1 hk
      have hnum : ((Int.ofNat ((1 <<< 52) + f64FracBits u)) : Rat) < (2 : Rat) ^ k := by
        rw [Int.ofNat_eq_natCast, Rat.intCast_natCast, ← rat_natCast_pow2 k]
        exact Rat.natCast_lt_natCast.mpr h2lt
      have hmul := Rat.mul_lt_mul_of_pos_right hnum (Rat.inv_pos.mpr hden)
      rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hden)] at hmul
      rwa [Rat.div_def]

theorem slvs1CheckNodeWord_sound {ws : List (BitVec 64)} {nVars nConsts i : Nat}
    (h : slvs1CheckNodeWord ws nVars nConsts i = true) :
    (slvs1ExtractNode ws i).ValidWireAt nVars nConsts i := by
  unfold slvs1CheckNodeWord at h
  unfold slvs1ExtractNode SlvsNode.ValidWireAt
  dsimp only at h ⊢
  generalize hop : slvs1GetU32 ws 8 (4 * i) = op at h ⊢
  by_cases hbad : (slvs1GetU32 ws 8 (4 * i + 3) != 0 || op > 8) = true
  · rw [hbad] at h; cases h
  · rw [ite_eq_right hbad] at h
    have hopLe : op ≤ 8 := by
      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hbad; omega
    match op with
    | 0 =>
      change slvs1GetU32 ws 8 (4 * i + 1) < nConsts ∧ slvs1GetU32 ws 8 (4 * i + 2) = 0
      exact of_decide_eq_true (by simpa using h)
    | 1 =>
      change slvs1GetU32 ws 8 (4 * i + 1) < nVars ∧ slvs1GetU32 ws 8 (4 * i + 2) = 0
      exact of_decide_eq_true (by simpa using h)
    | 2 | 3 | 4 | 5 =>
      change slvs1GetU32 ws 8 (4 * i + 1) < i ∧ slvs1GetU32 ws 8 (4 * i + 2) < i
      exact of_decide_eq_true (by simpa using h)
    | 6 | 7 | 8 =>
      change slvs1GetU32 ws 8 (4 * i + 1) < i ∧ slvs1GetU32 ws 8 (4 * i + 2) = 0
      exact of_decide_eq_true (by simpa using h)
    | _ + 9 => omega

theorem slvs1CheckHeader_sound {ws : List (BitVec 64)} (h : slvs1CheckHeader ws = true) :
    let flags := slvs1GetU32 ws 0 2
    let nVars := slvs1GetU32 ws 0 3
    let mEqs := slvs1GetU32 ws 0 4
    let nNodes := slvs1GetU32 ws 0 5
    let nConsts := slvs1GetU32 ws 0 6
    let nGuards := slvs1GetU32 ws 0 7
    let epsBits := ws.getD 4 0#64
    let kmaxBits := ws.getD 5 0#64
    let resOnly := flags % 2 == 1
    let boxGdt := (flags / 2) % 2 == 1
    flags < 4 ∧
    (1 ≤ nVars ∧ nVars ≤ slvs1MaxVars) ∧
    (1 ≤ mEqs ∧ mEqs ≤ slvs1MaxEqs ∧ mEqs ≤ nVars) ∧
    (1 ≤ nNodes ∧ nNodes ≤ slvs1MaxNodes) ∧
    nConsts ≤ slvs1MaxConsts ∧
    ((boxGdt = true → nGuards ≤ slvs1MaxGuards) ∧ (boxGdt = false → nGuards = 0)) ∧
    0 ≤ f64BitsToRat epsBits ∧
    ((resOnly = false → 0 < f64BitsToRat kmaxBits) ∧
      0 ≤ f64BitsToRat kmaxBits ∧ f64BitsToRat kmaxBits < 1) := by
  unfold slvs1CheckHeader at h
  by_cases hlt : ws.length < 8
  · rw [ite_eq_left hlt] at h; cases h
  · rw [ite_eq_right hlt] at h
    dsimp only at h ⊢
    simp only [Bool.and_eq_true] at h
    refine ⟨of_decide_eq_true h.1.1.1.1.1.1.1.1.1.2,
      of_decide_eq_true h.1.1.1.1.1.1.1.1.2,
      of_decide_eq_true h.1.1.1.1.1.1.1.2,
      of_decide_eq_true h.1.1.1.1.1.1.2,
      of_decide_eq_true h.1.1.1.1.1.2,
      ⟨fun hbg => by
          have hg := h.1.1.1.1.2; rw [ite_eq_left hbg] at hg; exact of_decide_eq_true hg,
       fun hnb => by
          have hg := h.1.1.1.1.2; rw [ite_eq_right (by rw [hnb]; decide)] at hg
          exact of_decide_eq_true hg⟩,
      slvs1_f64BitsToRat_nonneg h.1.1.2,
      ⟨fun hnr => by
          have hk := h.1.2; rw [ite_eq_right (by rw [hnr]; decide)] at hk
          exact slvs1_f64BitsToRat_pos hk,
       (slvs1_f64BitsToRat_lt_one h.2).1,
       (slvs1_f64BitsToRat_lt_one h.2).2⟩⟩

theorem slvs1CheckPayload_sound {ws : List (BitVec 64)}
    {flags nVars mEqs nNodes nConsts nGuards : Nat}
    (h : slvs1CheckPayload ws flags nVars mEqs nNodes nConsts nGuards = true) :
    let resOnly := flags % 2 == 1
    let boxGdt := (flags / 2) % 2 == 1
    let wConsts := 8 + 2 * nNodes
    let wEq := wConsts + nConsts
    let mU32Words := slvs1Align8 (4 * mEqs) / 8
    let wFree := wEq + mU32Words
    let wXStar := wFree + mU32Words
    let wBRad := wXStar + nVars
    let wRMat := wBRad + mEqs
    let wXRad := wRMat + (if resOnly then 0 else mEqs * mEqs)
    let wGuard := wXRad + (if boxGdt then nVars else 0)
    (∀ i : Fin nNodes, (slvs1ExtractNode ws i.val).ValidWireAt nVars nConsts i.val) ∧
    (∀ r : Fin mEqs, slvs1GetU32 ws wEq r.val < nNodes) ∧
    (∀ c : Fin mEqs, slvs1GetU32 ws wFree c.val < nVars) ∧
    (∀ c1 c2 : Fin mEqs, slvs1GetU32 ws wFree c1.val = slvs1GetU32 ws wFree c2.val → c1 = c2) ∧
    (∀ c : Fin mEqs,
      (resOnly = false → 0 < f64BitsToRat (ws.getD (wBRad + c.val) 0#64)) ∧
      0 ≤ f64BitsToRat (ws.getD (wBRad + c.val) 0#64)) ∧
    (∀ k : Fin nVars,
      0 ≤ (if boxGdt then f64BitsToRat (ws.getD (wXRad + k.val) 0#64) else 0)) ∧
    (∀ c : Fin mEqs,
      (if boxGdt then f64BitsToRat (ws.getD (wXRad + slvs1GetU32 ws wFree c.val) 0#64) else 0) =
        0) ∧
    (boxGdt = true → ∀ g : Fin nGuards, slvs1GetU32 ws wGuard g.val < nNodes) := by
  unfold slvs1CheckPayload slvs1CheckPayloadCore slvs1CheckPayloadBaseVecs
    slvs1CheckPayloadGdtVecs at h
  dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  have hC := h.1.1
  have hB := h.1.2
  have hG := h.2
  refine ⟨fun i => slvs1CheckNodeWord_sound (slvs1_allFin_sound _ hC.1.1.1.1 i),
    fun r => of_decide_eq_true (slvs1_allFin_sound _ hC.1.1.2 r),
    fun c => of_decide_eq_true (slvs1_allFin_sound _ hC.1.2 c),
    fun c1 c2 heq => of_decide_eq_true
      (slvs1_allFin_sound _ (slvs1_allFin_sound _ hC.2 c1) c2) heq,
    fun c => by
      have hc := slvs1_allFin_sound _ hB.1.2 c
      by_cases hro : (flags % 2 == 1) = true
      · rw [ite_eq_left hro] at hc
        exact ⟨fun hf => absurd hro (by rw [hf]; decide), slvs1_f64BitsToRat_nonneg hc⟩
      · rw [ite_eq_right hro] at hc
        have hp := slvs1_f64BitsToRat_pos hc
        exact ⟨fun _ => hp, Rat.le_of_lt hp⟩,
    fun k => by
      by_cases hbg : ((flags / 2) % 2 == 1) = true
      · rw [ite_eq_left hbg]
        rw [ite_eq_left hbg] at hG
        simp only [Bool.and_eq_true] at hG
        exact slvs1_f64BitsToRat_nonneg (slvs1_allFin_sound _ hG.1.1 k)
      · rw [ite_eq_right hbg]; decide,
    fun c => by
      by_cases hbg : ((flags / 2) % 2 == 1) = true
      · rw [ite_eq_left hbg]
        rw [ite_eq_left hbg] at hG
        simp only [Bool.and_eq_true] at hG
        exact slvs1_f64BitsToRat_zero (slvs1_allFin_sound _ hG.1.2 c)
      · rw [ite_eq_right hbg],
    fun hbg g => by
      rw [ite_eq_left hbg] at hG ⊢
      simp only [Bool.and_eq_true] at hG
      exact of_decide_eq_true (slvs1_allFin_sound _ hG.2 g)⟩

theorem slvs1_xrad_eq_zero_of_false {boxGdt : Bool} {v : Rat} (hnb : boxGdt = false) :
    (if boxGdt then v else 0) = 0 := by
  rw [hnb]; rfl

end

@[expose] public section

/-- Decode and validate a flat little-endian 64-bit word list into a `Slvs1Problem`. -/
noncomputable def decodeSlvs1Words (ws : List (BitVec 64)) : Option Slvs1Problem :=
  if hhdr : slvs1CheckHeader ws = true then
    let flags := slvs1GetU32 ws 0 2
    let nVars := slvs1GetU32 ws 0 3
    let mEqs := slvs1GetU32 ws 0 4
    let nNodes := slvs1GetU32 ws 0 5
    let nConsts := slvs1GetU32 ws 0 6
    let nGuards := slvs1GetU32 ws 0 7
    let epsBits := ws.getD 4 0#64
    let kmaxBits := ws.getD 5 0#64
    let resOnly := flags % 2 == 1
    let boxGdt := (flags / 2) % 2 == 1
    if hpay : slvs1CheckPayload ws flags nVars mEqs nNodes nConsts nGuards = true then
      let wConsts := 8 + 2 * nNodes
      let wEq := wConsts + nConsts
      let mU32Words := slvs1Align8 (4 * mEqs) / 8
      let wFree := wEq + mU32Words
      let wXStar := wFree + mU32Words
      let wBRad := wXStar + nVars
      let wRMat := wBRad + mEqs
      let wXRad := wRMat + (if resOnly then 0 else mEqs * mEqs)
      let wGuard := wXRad + (if boxGdt then nVars else 0)
      let hH := slvs1CheckHeader_sound hhdr
      let hP := slvs1CheckPayload_sound hpay
      some {
        flags := flags
        resOnly := resOnly
        boxGdt := boxGdt
        nVars := nVars
        mEqs := mEqs
        nNodes := nNodes
        nConsts := nConsts
        nGuards := nGuards
        hflags := ⟨hH.1, rfl, rfl⟩
        hnVars := hH.2.1
        hmEqs := hH.2.2.1
        hnNodes := hH.2.2.2.1
        hnConsts := hH.2.2.2.2.1
        hnGuards := hH.2.2.2.2.2.1
        epsRes := f64BitsToRat epsBits
        hepsRes := hH.2.2.2.2.2.2.1
        kappaMax := f64BitsToRat kmaxBits
        hkappaMax := hH.2.2.2.2.2.2.2
        nodes := fun i => slvs1ExtractNode ws i.val
        hnodes := hP.1
        consts := fun k => f64BitsToRat (ws.getD (wConsts + k.val) 0#64)
        eqRoots := fun r => ⟨slvs1GetU32 ws wEq r.val, hP.2.1 r⟩
        freeIdx := fun c => ⟨slvs1GetU32 ws wFree c.val, hP.2.2.1 c⟩
        hfreeInj := fun c1 c2 heq => hP.2.2.2.1 c1 c2 (congrArg Fin.val heq)
        xStar := fun v => f64BitsToRat (ws.getD (wXStar + v.val) 0#64)
        boxRad := fun c => f64BitsToRat (ws.getD (wBRad + c.val) 0#64)
        hboxRad := hP.2.2.2.2.1
        rMat := fun r c =>
          if resOnly then 0 else f64BitsToRat (ws.getD (wRMat + (r.val * mEqs + c.val)) 0#64)
        xRad := fun k =>
          if boxGdt then f64BitsToRat (ws.getD (wXRad + k.val) 0#64) else 0
        hxRad := ⟨hP.2.2.2.2.2.1, fun hnb _ => slvs1_xrad_eq_zero_of_false hnb, hP.2.2.2.2.2.2.1⟩
        guardRoots := fun g =>
          if hbg : boxGdt = true then ⟨slvs1GetU32 ws wGuard g.val, hP.2.2.2.2.2.2.2 hbg g⟩
          else False.elim (Nat.not_lt_zero g.val
            ((hH.2.2.2.2.2.1.2 (Bool.eq_false_iff.mpr hbg)) ▸ g.isLt))
      }
    else none
  else none

/-- Decode a flat little-endian byte buffer into a validated `Slvs1Problem`. -/
noncomputable def decodeSlvs1Bytes (bs : List UInt8) : Option Slvs1Problem :=
  match slvs1BytesToWords64 bs with
  | some ws => decodeSlvs1Words ws
  | none => none

/-! ## 4. Certified Residual & Krawczyk Witnesses (Directly Matching `KrawczykMath`) -/

/-- Certified `SLVS1_OK_RESIDUAL` witness exposing `DagValIvOk` over `(y*, [P])`. -/
structure Slvs1ResidualWitness (P : Slvs1Problem) (out : Slvs1CertOut) : Prop where
  statusEq : out.status = slvs1OkResidual
  maxResFin : f64BitsIsFinite out.maxAbsResBits = true
  maxResNonneg : 0 ≤ out.maxAbsRes
  maxResLeEps : out.maxAbsRes ≤ P.epsRes
  hasValIv : ∃ resValIv : Fin P.nNodes → KrawIv,
    DagValIvOk P.toSlvsDag (P.boxXIv false) resValIv ∧
    (∀ r : Fin P.mEqs, (resValIv (P.eqRoots r)).absMax ≤ out.maxAbsRes) ∧
    (P.boxGdt = true → ∀ g : Fin P.nGuards, (0 : Rat) < (resValIv (P.guardRoots g)).lo)

/-- Rational interval enclosure tables carried by a Krawczyk certification witness. -/
structure Slvs1KrawczykEncl (P : Slvs1Problem) where
  resValIv : Fin P.nNodes → KrawIv
  boxValIv : Fin P.nNodes → KrawIv
  slopeIv  : Fin P.nNodes → Fin P.mEqs → KrawIv
  wIv      : Fin P.mEqs → KrawIv
  eIv      : Fin P.mEqs → Fin P.mEqs → KrawIv

/-- Validity of `Slvs1KrawczykEncl` for `(P, out)` matching `KrawczykMath.krawczyk_core` and
`CertifyBox.certifyBox_sound` verbatim (zero impedance mismatch!). -/
structure Slvs1KrawczykEnclValid (P : Slvs1Problem) (out : Slvs1CertOut)
    (e : Slvs1KrawczykEncl P) : Prop where
  notResOnly : P.resOnly = false
  statusEq : out.status = slvs1OkKrawczyk
  dofEq : out.dof = P.nVars - P.mEqs
  maxResFin : f64BitsIsFinite out.maxAbsResBits = true
  maxResNonneg : 0 ≤ out.maxAbsRes
  maxResLeEps : out.maxAbsRes ≤ P.epsRes
  kappaFin : f64BitsIsFinite out.kappaInfBits = true
  kappaNonneg : 0 ≤ out.kappaInf
  kappaLeMax : out.kappaInf ≤ P.kappaMax
  kappaLtOne : out.kappaInf < 1
  certRadFin : f64BitsIsFinite out.certRadiusBits = true
  certRadGe : ∀ r : Fin P.mEqs, P.boxRad r ≤ out.certRadius
  resValOk : DagValIvOk P.toSlvsDag (P.boxXIv false) e.resValIv
  resBound : ∀ r : Fin P.mEqs, (e.resValIv (P.eqRoots r)).absMax ≤ out.maxAbsRes
  boxValOk : DagStrictValIvOk P.toSlvsDag (P.boxXIv true) e.boxValIv
  guardsPos : P.boxGdt = true → ∀ g : Fin P.nGuards, (0 : Rat) < (e.boxValIv (P.guardRoots g)).lo
  slopeOk : DagSlopeIvOk P.toSlvsDag P.freeIdx e.boxValIv e.slopeIv
  wEncl : ∀ (x : VecC P.nVars), (∀ k : Fin P.nVars, CReal.inIv (x k) (P.boxXIv false k)) →
    ∀ row : Fin P.mEqs,
      CReal.inIv
        (finSumC fun k => CReal.ofRat (P.rMat row k) * evalDag P.toSlvsDag x (P.eqRoots k))
        (e.wIv row)
  eEncl : ∀ (M : MatC P.mEqs P.mEqs),
    (∀ row col : Fin P.mEqs, CReal.inIv (M row col) (e.slopeIv (P.eqRoots row) col)) →
    ∀ row col : Fin P.mEqs,
      CReal.inIv
        ((if row = col then (1 : CReal) else 0) -
          finSumC fun k => CReal.ofRat (P.rMat row k) * M k col)
        (e.eIv row col)
  rowKappaLe : ∀ row : Fin P.mEqs, finSumRat (fun col => (e.eIv row col).absMax) ≤ out.kappaInf
  krawHi : ∀ row : Fin P.mEqs,
    (e.wIv row).hi + finSumRat (fun col => (e.eIv row col).absMax * P.boxRad col) ≤ P.boxRad row
  krawLo : ∀ row : Fin P.mEqs,
    -(e.wIv row).lo + finSumRat (fun col => (e.eIv row col).absMax * P.boxRad col) ≤ P.boxRad row

/-- Certified `SLVS1_OK_KRAWCZYK` witness (`∃` rational enclosure valid for `(P, out)`). -/
def Slvs1KrawczykWitness (P : Slvs1Problem) (out : Slvs1CertOut) : Prop :=
  ∃ e : Slvs1KrawczykEncl P, Slvs1KrawczykEnclValid P out e

/-- Top-level byte-buffer certification witness linking raw `inBs` and `outBs` to
`Slvs1ResidualWitness` / `Slvs1KrawczykWitness`. -/
def Slvs1CheckBytesWitness (rc : BitVec 64) (inBs outBs : List UInt8) : Prop :=
  (rc = slvs1OkKrawczyk →
    ∃ (P : Slvs1Problem) (out : Slvs1CertOut),
      decodeSlvs1Bytes inBs = some P ∧
      decodeSlvs1OutBytes outBs = some out ∧
      Slvs1KrawczykWitness P out) ∧
  (rc = slvs1OkResidual →
    ∃ (P : Slvs1Problem) (out : Slvs1CertOut),
      decodeSlvs1Bytes inBs = some P ∧
      decodeSlvs1OutBytes outBs = some out ∧
      Slvs1ResidualWitness P out)

end

#assert_std3 Slvs1Problem.dagValid
#assert_std3 Slvs1Problem.findFree?_freeIdx
#assert_std3 Slvs1Problem.findFree?_fixed
#assert_std3 Slvs1Problem.boxXIv_free
#assert_std3 Slvs1Problem.boxXIv_fixed
#assert_std3 slvs1_allFin_sound
#assert_std3 slvs1_f64BitsToRat_zero
#assert_std3 slvs1_f64BitsToRat_nonneg
#assert_std3 slvs1_f64BitsToRat_pos
#assert_std3 slvs1_f64BitsToRat_lt_one
#assert_std3 slvs1CheckHeader_sound
#assert_std3 slvs1CheckNodeWord_sound
#assert_std3 slvs1CheckPayload_sound
#assert_std3 slvs1_xrad_eq_zero_of_false
#assert_std3 Slvs1KrawczykWitness
#assert_std3 Slvs1CheckBytesWitness

end LeanQbe.T.Examples.NumOpt.Slvs.Spec
