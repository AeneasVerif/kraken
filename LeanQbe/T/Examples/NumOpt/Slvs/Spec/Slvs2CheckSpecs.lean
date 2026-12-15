/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck
public import LeanQbe.T.Examples.NumOpt.Slvs.Ref.Slvs2
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.WireSlvs1
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2Wire
public import LeanQbe.T.Examples.BRep.Spec.Tier0
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes

/-!
# `NumOpt.Slvs.Spec.Slvs2CheckSpecs`: Pure `[P-Spec]` Contracts for All 53 Pure-GPR `SLVS2` Fns

Strictly `[P-Spec]`-pure module (`0` theorems, `0` proofs, `0` `meta import`, `0` `Proof.*`
imports) defining the exit-free (`Spec.XFree`), FrameCalc V2.10 separation-logic contracts for
all `53` pure-GPR functions of `slvs2_krawczyk_checker.h`, plus `slvs2KrawczykFns`,
`slvs2KrawczykSpecs`, and `slvs2KrawczykEnv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck

@[expose] public section

/-! ## 1. Heap Predicates & Logical Scratch State (`512` B Temp = `32` `BrepFb64` Balls) -/

/-- Contiguous array of concrete 16-byte `Fb64Word` structs starting at `p`. -/
def Slvs2Fb64ArrayAt (p : BitVec 64) : List Fb64Word → Mem 64 → Prop
  | [] => emp
  | w :: rest => Fb64WordAt p w ⋆ Slvs2Fb64ArrayAt (p + 16#64) rest

/-- Default indeterminate `Fb64Word` sentinel. -/
def slvs2Fb64IndetWord : Fb64Word := ⟨0#64, fb64IndetRad, 0#32⟩

/-- Half-angle reduction `x / (1 + sqrt(1 + x^2))` (definitionally equal to `rtAtanHalve`). -/
noncomputable def slvs2AtanHalve (x : CReal) : CReal :=
  x / (1 + cSqrt (1 + x * x))

/-- Validated `SLVS2` (or backward-compatible `SLVS1` v1) input buffer + decoded problem. -/
def Slvs2ValidInput (ws : List (BitVec 64)) (P : Slvs2Problem) : Prop :=
  decodeSlvs2Words ws = some P

/-- Exact `var_to_free` lookup table invariant matching `P.freeIdx`. -/
def Slvs2V2fMatches (P : Slvs2Problem) (v2fWs : List (BitVec 32)) : Prop :=
  v2fWs.length = 2 * (slvs2Align8 (4 * P.nVars) / 8) ∧
  (∀ k : Fin P.nVars,
    (∀ c : Fin P.mEqs, P.freeIdx c ≠ k) → v2fWs.getD k.val 0#32 = 0xFFFFFFFF#32) ∧
  (∀ c : Fin P.mEqs, v2fWs.getD (P.freeIdx c).val 0#32 = BitVec.ofNat 32 c.val)

/-- Full structured scratch footprint of `scr_buf` for a decoded `Slvs2Problem` (`512` B tmp). -/
def Slvs2ScrMem (scrPtr : BitVec 64) (P : Slvs2Problem)
    (tmps : List Fb64Word) (v2fWs : List (BitVec 32))
    (valWs resWs dWs jWs : List Fb64Word) : Mem 64 → Prop :=
  Slvs2Fb64ArrayAt scrPtr tmps ⋆
  array (t := i32) (scrPtr + 512#64) v2fWs ⋆
  Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
  Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
  (if P.resOnly then emp
   else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
        Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs)

/-- Exact length invariants for the scratch slices of `Slvs2ScrMem`. -/
def Slvs2ScrLens (P : Slvs2Problem) (tmps : List Fb64Word) (v2fWs : List (BitVec 32))
    (valWs resWs dWs jWs : List Fb64Word) : Prop :=
  tmps.length = slvs2TmpBalls ∧
  v2fWs.length = 2 * (slvs2Align8 (4 * P.nVars) / 8) ∧
  valWs.length = P.nNodes ∧
  resWs.length = P.mEqs ∧
  (P.resOnly = false → dWs.length = P.nNodes ∧ jWs.length = P.mEqs * P.mEqs)

/-- Project an `Fb64Word` array into `Fin n → KrawIv`. -/
def slvs2Fb64ListToKrawIv (ws : List Fb64Word) {n : Nat} (i : Fin n) : KrawIv :=
  fb64ToKrawIv (ws.getD i.val slvs2Fb64IndetWord)

/-- Prefix forward-eval soundness matching `Slvs2DagValIvOk` for all `k < bound`. -/
def Slvs2ValNodeOkAt (P : Slvs2Problem) (useBoxRad : Bool) (valWs : List Fb64Word)
    (k : Fin P.nNodes) : Prop :=
  let w := valWs.getD k.val slvs2Fb64IndetWord
  let valIv : Fin P.nNodes → KrawIv := slvs2Fb64ListToKrawIv valWs
  let nd := P.nodes k
  w.Wf ∧ w.rad_m ≠ fb64IndetRad ∧
  match nd.op with
  | .const  => ∀ h : nd.a < P.nConsts, CReal.inIv (CReal.ofRat (P.consts ⟨nd.a, h⟩)) (valIv k)
  | .param  => ∀ h : nd.a < P.nVars, ∀ v : CReal,
      CReal.inIv v (slvs2BoxXIv P useBoxRad ⟨nd.a, h⟩) → CReal.inIv v (valIv k)
  | .add    => ∀ (ha : nd.a < P.nNodes) (hb : nd.b < P.nNodes) (u v : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
      CReal.inIv (u + v) (valIv k)
  | .sub    => ∀ (ha : nd.a < P.nNodes) (hb : nd.b < P.nNodes) (u v : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
      CReal.inIv (u - v) (valIv k)
  | .mul    => ∀ (ha : nd.a < P.nNodes) (hb : nd.b < P.nNodes) (u v : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
      CReal.inIv (u * v) (valIv k)
  | .div    => ∀ (ha : nd.a < P.nNodes) (hb : nd.b < P.nNodes),
      ((0 : Rat) < (valIv ⟨nd.b, hb⟩).lo ∨ (valIv ⟨nd.b, hb⟩).hi < 0) ∧
      ∀ u v : CReal, CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
        CReal.inIv (u / v) (valIv k)
  | .neg    => ∀ (ha : nd.a < P.nNodes) (u : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (-u) (valIv k)
  | .sqrt   => ∀ (ha : nd.a < P.nNodes),
      (0 : Rat) ≤ (valIv ⟨nd.a, ha⟩).lo ∧
      ∀ u : CReal, CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (cSqrt u) (valIv k)
  | .square => ∀ (ha : nd.a < P.nNodes) (u : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (u * u) (valIv k)
  | .sin    => ∀ (ha : nd.a < P.nNodes) (u : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (cSin u) (valIv k)
  | .cos    => ∀ (ha : nd.a < P.nNodes) (u : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (cCos u) (valIv k)
  | .asin   => ∀ (ha : nd.a < P.nNodes),
      ((-1 : Rat) < (valIv ⟨nd.a, ha⟩).lo ∧ (valIv ⟨nd.a, ha⟩).hi < 1) ∧
      ∀ u : CReal, CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (cAsin u) (valIv k)
  | .acos   => ∀ (ha : nd.a < P.nNodes),
      ((-1 : Rat) < (valIv ⟨nd.a, ha⟩).lo ∧ (valIv ⟨nd.a, ha⟩).hi < 1) ∧
      ∀ u : CReal, CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (cAcos u) (valIv k)

def Slvs2ValPrefixOk (P : Slvs2Problem) (useBoxRad : Bool) (valWs : List Fb64Word) (bound : Nat) :
    Prop :=
  ∀ k : Fin P.nNodes, k.val < bound → Slvs2ValNodeOkAt P useBoxRad valWs k

/-- Single-node forward-mode slope soundness matching `Slvs2DagSlopeIvOk` at `(k, col)`. -/
def Slvs2SlopeNodeOkAt (P : Slvs2Problem) (valWs dWs : List Fb64Word)
    (targetVar : Fin P.nVars) (k : Fin P.nNodes) : Prop :=
  let wd := dWs.getD k.val slvs2Fb64IndetWord
  let valIv : Fin P.nNodes → KrawIv := slvs2Fb64ListToKrawIv valWs
  let dIv : Fin P.nNodes → KrawIv := slvs2Fb64ListToKrawIv dWs
  let nd := P.nodes k
  wd.Wf ∧ wd.rad_m ≠ fb64IndetRad ∧
  match nd.op with
  | .const  => CReal.inIv (0 : CReal) (dIv k)
  | .param  => ∀ ha : nd.a < P.nVars,
      CReal.inIv (if targetVar = ⟨nd.a, ha⟩ then (1 : CReal) else 0) (dIv k)
  | .add    => ∀ (ha : nd.a < P.nNodes) (hb : nd.b < P.nNodes) (su sv : CReal),
      CReal.inIv su (dIv ⟨nd.a, ha⟩) → CReal.inIv sv (dIv ⟨nd.b, hb⟩) →
      CReal.inIv (su + sv) (dIv k)
  | .sub    => ∀ (ha : nd.a < P.nNodes) (hb : nd.b < P.nNodes) (su sv : CReal),
      CReal.inIv su (dIv ⟨nd.a, ha⟩) → CReal.inIv sv (dIv ⟨nd.b, hb⟩) →
      CReal.inIv (su - sv) (dIv k)
  | .mul    => ∀ (ha : nd.a < P.nNodes) (hb : nd.b < P.nNodes) (u v' su sv : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v' (valIv ⟨nd.b, hb⟩) →
      CReal.inIv su (dIv ⟨nd.a, ha⟩) → CReal.inIv sv (dIv ⟨nd.b, hb⟩) →
      CReal.inIv (v' * su + u * sv) (dIv k)
  | .div    => ∀ (ha : nd.a < P.nNodes) (hb : nd.b < P.nNodes) (u v v' su sv : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) →
      CReal.inIv v (valIv ⟨nd.b, hb⟩) → CReal.inIv v' (valIv ⟨nd.b, hb⟩) →
      CReal.inIv su (dIv ⟨nd.a, ha⟩) → CReal.inIv sv (dIv ⟨nd.b, hb⟩) →
      CReal.inIv ((v * su - u * sv) / (v * v')) (dIv k)
  | .neg    => ∀ (ha : nd.a < P.nNodes) (su : CReal),
      CReal.inIv su (dIv ⟨nd.a, ha⟩) → CReal.inIv (-su) (dIv k)
  | .sqrt   => ∀ (ha : nd.a < P.nNodes),
      (0 : Rat) < (valIv ⟨nd.a, ha⟩).lo ∧
      ∀ (u u' su : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv u' (valIv ⟨nd.a, ha⟩) →
        CReal.inIv su (dIv ⟨nd.a, ha⟩) →
        CReal.inIv (su / (cSqrt u' + cSqrt u)) (dIv k)
  | .square => ∀ (ha : nd.a < P.nNodes) (u u' su : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv u' (valIv ⟨nd.a, ha⟩) →
      CReal.inIv su (dIv ⟨nd.a, ha⟩) →
      CReal.inIv ((u' + u) * su) (dIv k)
  | .sin    => ∀ (ha : nd.a < P.nNodes) (u u' su : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv u' (valIv ⟨nd.a, ha⟩) →
      CReal.inIv su (dIv ⟨nd.a, ha⟩) →
      CReal.inIv (slopeSin u u' * su) (dIv k)
  | .cos    => ∀ (ha : nd.a < P.nNodes) (u u' su : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv u' (valIv ⟨nd.a, ha⟩) →
      CReal.inIv su (dIv ⟨nd.a, ha⟩) →
      CReal.inIv (slopeCos u u' * su) (dIv k)
  | .asin   => ∀ (ha : nd.a < P.nNodes) (u u' su : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv u' (valIv ⟨nd.a, ha⟩) →
      CReal.inIv su (dIv ⟨nd.a, ha⟩) →
      CReal.inIv (slopeAsin u u' * su) (dIv k)
  | .acos   => ∀ (ha : nd.a < P.nNodes) (u u' su : CReal),
      CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv u' (valIv ⟨nd.a, ha⟩) →
      CReal.inIv su (dIv ⟨nd.a, ha⟩) →
      CReal.inIv (slopeAcos u u' * su) (dIv k)

def Slvs2AdPrefixOk (P : Slvs2Problem) (valWs dWs : List Fb64Word)
    (targetVar : Fin P.nVars) (bound : Nat) : Prop :=
  ∀ k : Fin P.nNodes, k.val < bound → Slvs2SlopeNodeOkAt P valWs dWs targetVar k

/-- Jacobian columns `0 .. colBound - 1` soundly backed by a `Slvs2DagSlopeIvOk` column table. -/
def Slvs2JacColsOk (P : Slvs2Problem) (valWs jWs : List Fb64Word) (colBound : Nat) : Prop :=
  (∀ (row col : Fin P.mEqs), col.val < colBound →
    let w := jWs.getD (row.val * P.mEqs + col.val) slvs2Fb64IndetWord
    w.Wf ∧ w.rad_m ≠ fb64IndetRad) ∧
  (∀ col : Fin P.mEqs, col.val < colBound →
    ∃ dCol : List Fb64Word,
      Slvs2AdPrefixOk P valWs dCol (P.freeIdx col) P.nNodes ∧
      ∀ row : Fin P.mEqs,
        jWs.getD (row.val * P.mEqs + col.val) slvs2Fb64IndetWord =
          dCol.getD (P.eqRoots row).val slvs2Fb64IndetWord)

/-- Per-row Neumann & Krawczyk witness produced by `slvs2_krawczyk_row_check`. -/
def Slvs2KrawRowWitness (P : Slvs2Problem) (resWs jWs : List Fb64Word)
    (row : Fin P.mEqs) (kappaCap : Rat) : Prop :=
  ∃ (wIv : KrawIv) (eRow : Fin P.mEqs → KrawIv),
    (∀ (x : VecC P.nVars), (∀ k : Fin P.nVars, CReal.inIv (x k) (slvs2BoxXIv P false k)) →
      CReal.inIv
        (finSumC fun k => CReal.ofRat (P.rMat row k) * evalSlvs2Dag P.toSlvs2Dag x (P.eqRoots k))
        wIv) ∧
    (∀ (M : MatC P.mEqs P.mEqs),
      (∀ r c : Fin P.mEqs,
        CReal.inIv (M r c) (fb64ToKrawIv (jWs.getD (r.val * P.mEqs + c.val) slvs2Fb64IndetWord))) →
      ∀ col : Fin P.mEqs,
        CReal.inIv
          ((if row = col then (1 : CReal) else 0) -
            finSumC fun k => CReal.ofRat (P.rMat row k) * M k col)
          (eRow col)) ∧
    finSumRat (fun col => (eRow col).absMax) ≤ kappaCap ∧
    wIv.hi + finSumRat (fun col => (eRow col).absMax * P.boxRad col) ≤ P.boxRad row ∧
    -wIv.lo + finSumRat (fun col => (eRow col).absMax * P.boxRad col) ≤ P.boxRad row ∧
    (∀ k : Fin P.mEqs, (resWs.getD k.val slvs2Fb64IndetWord).rad_m ≠ fb64IndetRad)

/-! ## 2. Extended Pure-GPR Ball Primitive Contracts (`10`–`17`, Matching `SLVS1`) -/

def slvs2BallNonnegSpec : Spec [i64] [i64] :=
  fun (aPtr, ()) m Q _ =>
    ∃ (wa : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧ R m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → wa.rad_m ≠ fb64IndetRad ∧
          (0 : Rat) ≤ (fb64ToKrawIv wa).lo ∧
          ∀ x : CReal, wa.Encloses x → (0 : CReal) ≤ x) →
        Q (rc, ()) m

def slvs2BallFromF64RadSpec : Spec [i64, i64] [] :=
  fun (resPtr, bits, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf →
        (slvs1F64IsNonneg bits = true →
          ∀ x : CReal,
            CReal.ofRat (-f64BitsToRat bits) ≤ x →
            x ≤ CReal.ofRat (f64BitsToRat bits) →
            w.Encloses x) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

def slvs2BallAbsHiSpec : Spec [i64, i64] [] :=
  fun (resPtr, aPtr, ()) m Q _ =>
    ∃ (wa : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf →
        (wa.rad_m = fb64IndetRad → w.rad_m = fb64IndetRad) →
        (wa.rad_m ≠ fb64IndetRad →
          let U := dyadicVal (Int.ofNat (wa.mid_m.toInt.natAbs + wa.rad_m.toNat)) wa.exp.toInt
          0 ≤ U ∧
          (fb64ToKrawIv wa).absMax ≤ U ∧
          (∀ x : CReal, wa.Encloses x → CReal.ofRat (-U) ≤ x ∧ x ≤ CReal.ofRat U) ∧
          w.Encloses (CReal.ofRat U)) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

def slvs2DivPow2CeilSpec : Spec [i64, i64, i64] [i64] :=
  fun (k, d, roundUp, ()) m Q _ =>
    k.toNat ≤ 59 ∧
    2 ^ k.toNat ≤ d.toNat ∧
    d.toNat < 2 ^ 61 ∧
    ∀ q : BitVec 64,
      q.toNat ≤ 2 ^ 56 + 1 →
      (roundUp = 0#64 → q.toNat * d.toNat ≤ 2 ^ (k.toNat + 56)) →
      (roundUp ≠ 0#64 → 2 ^ (k.toNat + 56) ≤ q.toNat * d.toNat) →
      Q (q, ()) m

def slvs2BallInvSpec : Spec [i64, i64] [] :=
  fun (resPtr, bPtr, ()) m Q _ =>
    ∃ (wb : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m bPtr wb ∧
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf →
        (wb.rad_m = fb64IndetRad ∨ wb.mid_m.toInt.natAbs ≤ wb.rad_m.toNat →
          w.rad_m = fb64IndetRad) →
        (∀ x : CReal, wb.Encloses x → x ≠ 0 → w.Encloses x⁻¹) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

def slvs2IsqrtShlSpec : Spec [i64, i64, i64] [i64] :=
  fun (x, shift, roundUp, ()) m Q _ =>
    x.toNat < 2 ^ 61 ∧
    (shift.toNat = 56 ∨ shift.toNat = 57) ∧
    ∀ r : BitVec 64,
      r.toNat ≤ 2 ^ 59 →
      (roundUp = 0#64 →
        r.toNat * r.toNat ≤ x.toNat * 2 ^ shift.toNat ∧
        x.toNat * 2 ^ shift.toNat < (r.toNat + 1) * (r.toNat + 1)) →
      (roundUp ≠ 0#64 → x.toNat * 2 ^ shift.toNat ≤ r.toNat * r.toNat) →
      Q (r, ()) m

def slvs2BallSqrtSpec : Spec [i64, i64] [] :=
  fun (resPtr, aPtr, ()) m Q _ =>
    ∃ (wa : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf →
        (wa.rad_m = fb64IndetRad ∨ wa.mid_m.toInt < Int.ofNat wa.rad_m.toNat →
          w.rad_m = fb64IndetRad) →
        (∀ x : CReal, wa.Encloses x → (0 : CReal) ≤ x → w.Encloses (cSqrt x)) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

def slvs2BallAbsHiF64BitsSpec : Spec [i64] [i64] :=
  fun (aPtr, ()) m Q _ =>
    ∃ (wa : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧ R m ∧
      ∀ bits : BitVec 64,
        (wa.rad_m = fb64IndetRad → f64BitsIsFinite bits = false) →
        (wa.rad_m ≠ fb64IndetRad →
          let U := dyadicVal (Int.ofNat (wa.mid_m.toInt.natAbs + wa.rad_m.toNat)) wa.exp.toInt
          (f64BitsIsFinite bits = true →
            bits >>> 63 = 0#64 ∧ 0 ≤ f64BitsToRat bits ∧ U ≤ f64BitsToRat bits) ∧
          (∀ cap : BitVec 64, f64BitsIsFinite cap = true → cap >>> 63 = 0#64 →
            U ≤ f64BitsToRat cap →
            f64BitsIsFinite bits = true ∧ f64BitsToRat bits ≤ f64BitsToRat cap)) →
        Q (bits, ()) m

/-! ## 3. Pure-GPR `SLVS2` Transcendental Ball Contracts (`18`–`37`) -/

def slvs2BallErrFromAbsSpec : Spec [i64, i64] [] :=
  fun (errPtr, aPtr, ()) m Q _ =>
    ∃ (wa : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧
      (Fb64Slot errPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf →
        (∀ x δ : CReal, wa.Encloses x → cAbs δ ≤ cAbs x → w.Encloses δ) →
        (Fb64WordAt errPtr w ⋆ R) m' → Q () m'

def slvs2BallPackSignedSpec : Spec [i64, i64, i64, i64] [] :=
  fun (resPtr, mVal, rad, exp, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      Int.ofNat exp.toInt.natAbs ≤ 2 ^ 40 ∧
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf →
        (∀ x : CReal,
          CReal.ofRat (dyadicVal (mVal.toInt - Int.ofNat rad.toNat) exp.toInt) ≤ x →
          x ≤ CReal.ofRat (dyadicVal (mVal.toInt + Int.ofNat rad.toNat) exp.toInt) →
          w.Encloses x) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

def slvs2BallFromI64Spec : Spec [i64, i64] [] :=
  fun (resPtr, k, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf →
        w.Encloses (CReal.ofRat (k.toInt : Rat)) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

def slvs2BallUnitIntervalSpec : Spec [i64] [] :=
  fun (resPtr, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf →
        (∀ x : CReal, w.Encloses (cSin x)) →
        (∀ x : CReal, w.Encloses (cCos x)) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

def slvs2BallMidLtPow2Spec : Spec [i64, i64] [i64] :=
  fun (aPtr, lim, ()) m Q _ =>
    ∃ (wa : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧ R m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (lim = 0#64 → rc = 1#64 → (dyadicVal wa.mid_m.toInt wa.exp.toInt).abs < 1) →
        Q (rc, ()) m

def slvs2BallRadLtPow2Spec : Spec [i64, i64] [i64] :=
  fun (aPtr, _lim, ()) m Q _ =>
    ∃ (wa : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧ R m ∧
      ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) → Q (rc, ()) m

def slvs2BallMidFloorI64Spec : Spec [i64] [i64] :=
  fun (aPtr, ()) m Q _ =>
    ∃ (wa : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧ R m ∧
      ∀ k : BitVec 64, Q (k, ()) m

def slvs2BallAbsLtOneSpec : Spec [i64, i64] [i64] :=
  fun (aPtr, workPtr, ()) m Q _ =>
    ∃ (wa : Fb64Word) (wks : List Fb64Word) (R : Mem 64 → Prop),
      wa.Wf ∧
      wks.length = 2 ∧
      (Fb64WordAt aPtr wa ⋆ Slvs2Fb64ArrayAt workPtr wks ⋆ R) m ∧
      ∀ (rc : BitVec 64) (wks' : List Fb64Word) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        wks'.length = 2 →
        (Fb64WordAt aPtr wa ⋆ Slvs2Fb64ArrayAt workPtr wks' ⋆ R) m' →
        (rc = 1#64 → wa.rad_m ≠ fb64IndetRad ∧
          (-1 : Rat) < (fb64ToKrawIv wa).lo ∧
          (fb64ToKrawIv wa).hi < 1 ∧
          ∀ x : CReal, wa.Encloses x → -(1 : CReal) < x ∧ x < 1) →
        Q (rc, ()) m'

def slvs2BallSinCosReduceSpec : Spec [i64, i64, i64, i64] [] :=
  fun (rOutPtr, xmPtr, k, workPtr, ()) m Q _ =>
    ∃ (wxm : Fb64Word) (wks : List Fb64Word) (R : Mem 64 → Prop),
      wxm.Wf ∧
      wks.length = 3 ∧
      (Fb64Slot rOutPtr ⋆ Fb64WordAt xmPtr wxm ⋆ Slvs2Fb64ArrayAt workPtr wks ⋆ R) m ∧
      ∀ (wr : Fb64Word) (wks' : List Fb64Word) (m' : Mem 64),
        wr.Wf →
        wks'.length = 3 →
        (∀ x : CReal, wxm.Encloses x →
          wr.Encloses (x - CReal.ofRat (k.toInt : Rat) * (CReal.ofRat (1 / 2) * cPi))) →
        (Fb64WordAt rOutPtr wr ⋆ Fb64WordAt xmPtr wxm ⋆
          Slvs2Fb64ArrayAt workPtr wks' ⋆ R) m' → Q () m'

def slvs2BallSinTaylorSpec : Spec [i64, i64, i64, i64] [] :=
  fun (resPtr, uPtr, u2Ptr, workPtr, ()) m Q _ =>
    ∃ (wu wu2 : Fb64Word) (uq : Rat) (wks : List Fb64Word) (R : Mem 64 → Prop),
      wu.Wf ∧ wu2.Wf ∧
      uq.abs < 1 ∧
      wu.Encloses (CReal.ofRat uq) ∧
      wu2.Encloses (CReal.ofRat (uq * uq)) ∧
      wks.length = 3 ∧
      (Fb64Slot resPtr ⋆ Fb64WordAt uPtr wu ⋆ Fb64WordAt u2Ptr wu2 ⋆
        Slvs2Fb64ArrayAt workPtr wks ⋆ R) m ∧
      ∀ (wRes : Fb64Word) (wks' : List Fb64Word) (m' : Mem 64),
        wRes.Wf →
        wks'.length = 3 →
        wRes.Encloses (cSin (CReal.ofRat uq)) →
        (Fb64WordAt resPtr wRes ⋆ Fb64WordAt uPtr wu ⋆ Fb64WordAt u2Ptr wu2 ⋆
          Slvs2Fb64ArrayAt workPtr wks' ⋆ R) m' → Q () m'

def slvs2BallCosTaylorSpec : Spec [i64, i64, i64] [] :=
  fun (resPtr, u2Ptr, workPtr, ()) m Q _ =>
    ∃ (wu2 : Fb64Word) (uq : Rat) (wks : List Fb64Word) (R : Mem 64 → Prop),
      wu2.Wf ∧
      uq.abs < 1 ∧
      wu2.Encloses (CReal.ofRat (uq * uq)) ∧
      wks.length = 3 ∧
      (Fb64Slot resPtr ⋆ Fb64WordAt u2Ptr wu2 ⋆ Slvs2Fb64ArrayAt workPtr wks ⋆ R) m ∧
      ∀ (wRes : Fb64Word) (wks' : List Fb64Word) (m' : Mem 64),
        wRes.Wf →
        wks'.length = 3 →
        wRes.Encloses (cCos (CReal.ofRat uq)) →
        (Fb64WordAt resPtr wRes ⋆ Fb64WordAt u2Ptr wu2 ⋆
          Slvs2Fb64ArrayAt workPtr wks' ⋆ R) m' → Q () m'

def slvs2BallSinCosCoreSpec : Spec [i64, i64, i64, i64] [] :=
  fun (sOutPtr, cOutPtr, xPtr, workPtr, ()) m Q _ =>
    ∃ (wx : Fb64Word) (wks : List Fb64Word) (R : Mem 64 → Prop),
      wx.Wf ∧
      wks.length = 13 ∧
      (Fb64Slot sOutPtr ⋆ Fb64Slot cOutPtr ⋆ Fb64WordAt xPtr wx ⋆
        Slvs2Fb64ArrayAt workPtr wks ⋆ R) m ∧
      ∀ (ws wc : Fb64Word) (wks' : List Fb64Word) (m' : Mem 64),
        ws.Wf → wc.Wf →
        wks'.length = 13 →
        (∀ x : CReal, wx.Encloses x → ws.Encloses (cSin x) ∧ wc.Encloses (cCos x)) →
        (Fb64WordAt sOutPtr ws ⋆ Fb64WordAt cOutPtr wc ⋆ Fb64WordAt xPtr wx ⋆
          Slvs2Fb64ArrayAt workPtr wks' ⋆ R) m' → Q () m'

def slvs2BallSinCosSpec : Spec [i64, i64, i64, i64] [] :=
  fun (sOutPtr, cOutPtr, xPtr, workPtr, ()) m Q _ =>
    ∃ (wx : Fb64Word) (wks : List Fb64Word) (R : Mem 64 → Prop),
      wx.Wf ∧
      wks.length = 15 ∧
      ((if sOutPtr = 0#64 then emp else Fb64Slot sOutPtr) ⋆
       (if cOutPtr = 0#64 then emp else Fb64Slot cOutPtr) ⋆
       Fb64WordAt xPtr wx ⋆
       Slvs2Fb64ArrayAt workPtr wks ⋆ R) m ∧
      ∀ (ws wc : Fb64Word) (wks' : List Fb64Word) (m' : Mem 64),
        ws.Wf → wc.Wf →
        wks'.length = 15 →
        (∀ x : CReal, wx.Encloses x → ws.Encloses (cSin x) ∧ wc.Encloses (cCos x)) →
        ((if sOutPtr = 0#64 then emp else Fb64WordAt sOutPtr ws) ⋆
         (if cOutPtr = 0#64 then emp else Fb64WordAt cOutPtr wc) ⋆
         Fb64WordAt xPtr wx ⋆
         Slvs2Fb64ArrayAt workPtr wks' ⋆ R) m' → Q () m'

def slvs2BallAtanHalve4Spec : Spec [i64, i64, i64] [] :=
  fun (resPtr, xPtr, workPtr, ()) m Q _ =>
    ∃ (wx : Fb64Word) (wks : List Fb64Word) (R : Mem 64 → Prop),
      wx.Wf ∧
      wks.length = 7 ∧
      (Fb64Slot resPtr ⋆ Fb64WordAt xPtr wx ⋆ Slvs2Fb64ArrayAt workPtr wks ⋆ R) m ∧
      ∀ (wRes : Fb64Word) (wks' : List Fb64Word) (m' : Mem 64),
        wRes.Wf →
        wks'.length = 7 →
        (∀ t : CReal, wx.Encloses t →
          wRes.Encloses
            (slvs2AtanHalve (slvs2AtanHalve (slvs2AtanHalve (slvs2AtanHalve t))))) →
        (Fb64WordAt resPtr wRes ⋆ Fb64WordAt xPtr wx ⋆
          Slvs2Fb64ArrayAt workPtr wks' ⋆ R) m' → Q () m'

def slvs2BallAtanTaylorSpec : Spec [i64, i64, i64] [] :=
  fun (resPtr, wPtr, workPtr, ()) m Q _ =>
    ∃ (ww : Fb64Word) (wks : List Fb64Word) (R : Mem 64 → Prop),
      ww.Wf ∧
      wks.length = 7 ∧
      (Fb64Slot resPtr ⋆ Fb64WordAt wPtr ww ⋆ Slvs2Fb64ArrayAt workPtr wks ⋆ R) m ∧
      ∀ (wRes : Fb64Word) (wks' : List Fb64Word) (m' : Mem 64),
        wRes.Wf →
        wks'.length = 7 →
        (∀ t : CReal, ww.Encloses t → wRes.Encloses (CReal.ofRat 16 * cAtanHalf t)) →
        (Fb64WordAt resPtr wRes ⋆ Fb64WordAt wPtr ww ⋆
          Slvs2Fb64ArrayAt workPtr wks' ⋆ R) m' → Q () m'

def slvs2BallAtanPointSpec : Spec [i64, i64, i64] [] :=
  fun (resPtr, xPtr, workPtr, ()) m Q _ =>
    ∃ (wx : Fb64Word) (wks : List Fb64Word) (R : Mem 64 → Prop),
      wx.Wf ∧
      wks.length = 8 ∧
      (Fb64Slot resPtr ⋆ Fb64WordAt xPtr wx ⋆ Slvs2Fb64ArrayAt workPtr wks ⋆ R) m ∧
      ∀ (wRes : Fb64Word) (wks' : List Fb64Word) (m' : Mem 64),
        wRes.Wf →
        wks'.length = 8 →
        (∀ t : CReal, wx.Encloses t → wRes.Encloses (cAtan t)) →
        (Fb64WordAt resPtr wRes ⋆ Fb64WordAt xPtr wx ⋆
          Slvs2Fb64ArrayAt workPtr wks' ⋆ R) m' → Q () m'

def slvs2BallAsinPointSpec : Spec [i64, i64, i64] [] :=
  fun (resPtr, pPtr, workPtr, ()) m Q _ =>
    ∃ (wp : Fb64Word) (wks : List Fb64Word) (R : Mem 64 → Prop),
      wp.Wf ∧
      wks.length = 12 ∧
      (Fb64Slot resPtr ⋆ Fb64WordAt pPtr wp ⋆ Slvs2Fb64ArrayAt workPtr wks ⋆ R) m ∧
      ∀ (wRes : Fb64Word) (wks' : List Fb64Word) (m' : Mem 64),
        wRes.Wf →
        wks'.length = 12 →
        (∀ t : CReal, wp.Encloses t → -(1 : CReal) < t → t < 1 → wRes.Encloses (cAsin t)) →
        (Fb64WordAt resPtr wRes ⋆ Fb64WordAt pPtr wp ⋆
          Slvs2Fb64ArrayAt workPtr wks' ⋆ R) m' → Q () m'

def slvs2BallHullSpec : Spec [i64, i64, i64, i64] [] :=
  fun (resPtr, loPtr, hiPtr, workPtr, ()) m Q _ =>
    ∃ (wLo wHi : Fb64Word) (wks : List Fb64Word) (R : Mem 64 → Prop),
      wLo.Wf ∧ wHi.Wf ∧
      wks.length = 4 ∧
      (Fb64Slot resPtr ⋆ Fb64WordAt loPtr wLo ⋆ Fb64WordAt hiPtr wHi ⋆
        Slvs2Fb64ArrayAt workPtr wks ⋆ R) m ∧
      ∀ (wRes : Fb64Word) (wks' : List Fb64Word) (m' : Mem 64),
        wRes.Wf →
        wks'.length = 4 →
        (∀ x y z : CReal, wLo.Encloses x → wHi.Encloses y → x ≤ z → z ≤ y → wRes.Encloses z) →
        (Fb64WordAt resPtr wRes ⋆ Fb64WordAt loPtr wLo ⋆ Fb64WordAt hiPtr wHi ⋆
          Slvs2Fb64ArrayAt workPtr wks' ⋆ R) m' → Q () m'

def slvs2BallAsinSpec : Spec [i64, i64, i64] [] :=
  fun (resPtr, aPtr, workPtr, ()) m Q _ =>
    ∃ (wa : Fb64Word) (wks : List Fb64Word) (R : Mem 64 → Prop),
      wa.Wf ∧
      wks.length = 16 ∧
      (Fb64Slot resPtr ⋆ Fb64WordAt aPtr wa ⋆ Slvs2Fb64ArrayAt workPtr wks ⋆ R) m ∧
      ∀ (wRes : Fb64Word) (wks' : List Fb64Word) (m' : Mem 64),
        wRes.Wf →
        wks'.length = 16 →
        (∀ x : CReal, wa.Encloses x → -(1 : CReal) < x → x < 1 → wRes.Encloses (cAsin x)) →
        (Fb64WordAt resPtr wRes ⋆ Fb64WordAt aPtr wa ⋆
          Slvs2Fb64ArrayAt workPtr wks' ⋆ R) m' → Q () m'

def slvs2BallAcosSpec : Spec [i64, i64, i64] [] :=
  fun (resPtr, aPtr, workPtr, ()) m Q _ =>
    ∃ (wa : Fb64Word) (wks : List Fb64Word) (R : Mem 64 → Prop),
      wa.Wf ∧
      wks.length = 18 ∧
      (Fb64Slot resPtr ⋆ Fb64WordAt aPtr wa ⋆ Slvs2Fb64ArrayAt workPtr wks ⋆ R) m ∧
      ∀ (wRes : Fb64Word) (wks' : List Fb64Word) (m' : Mem 64),
        wRes.Wf →
        wks'.length = 18 →
        (∀ x : CReal, wa.Encloses x → -(1 : CReal) < x → x < 1 → wRes.Encloses (cAcos x)) →
        (Fb64WordAt resPtr wRes ⋆ Fb64WordAt aPtr wa ⋆
          Slvs2Fb64ArrayAt workPtr wks' ⋆ R) m' → Q () m'

/-! ## 4. `SLVS2` Wire Sizing, Validation, Eval, Residuals, Guards, AD, Krawczyk, & Main -/

def slvs2ExpectedBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (flags, nVars, mEqs, nNodes, nConsts, nGuards, ()) m Q _ =>
    Q (BitVec.ofNat 64
        (slvs2ExpectedBytes flags.toNat nVars.toNat mEqs.toNat
          nNodes.toNat nConsts.toNat nGuards.toNat), ()) m

def slvs2ScratchBytesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (flags, nVars, mEqs, nNodes, ()) m Q _ =>
    nVars.toNat ≤ slvs2MaxVars ∧ mEqs.toNat ≤ slvs2MaxEqs ∧ nNodes.toNat ≤ slvs2MaxNodes ∧
    Q (BitVec.ofNat 64
        (slvs2ScratchBytes flags.toNat nVars.toNat mEqs.toNat nNodes.toNat), ()) m

def slvs2ValidateDagSpec : Spec [i64, i64] [i64] :=
  fun (inPtr, maxOpBV, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ R) m ∧
      slvs2CheckHeader ws = true ∧
      maxOpBV.toNat = slvs2MaxOpOfWords ws ∧
      ∀ rc : BitVec 64,
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        (rc = 0#64 →
          let flags := slvs2GetU32 ws 0 2
          let nVars := slvs2GetU32 ws 0 3
          let mEqs := slvs2GetU32 ws 0 4
          let nNodes := slvs2GetU32 ws 0 5
          let nConsts := slvs2GetU32 ws 0 6
          let nGuards := slvs2GetU32 ws 0 7
          let resOnly := flags % 2 == 1
          let boxGdt := (flags / 2) % 2 == 1
          let wConsts := 8 + 2 * nNodes
          let wEq := wConsts + nConsts
          let wXRad := wEq + 2 * (slvs2Align8 (4 * mEqs) / 8) + nVars + mEqs +
            (if resOnly then 0 else mEqs * mEqs)
          let wGuard := wXRad + nVars
          (List.finRange nNodes).all
            (fun i => slvs2CheckNodeWord ws maxOpBV.toNat nVars nConsts i.val) = true ∧
          (List.finRange nConsts).all
            (fun k => f64BitsIsFinite (ws.getD (wConsts + k.val) 0#64)) = true ∧
          (List.finRange mEqs).all
            (fun r => decide (slvs2GetU32 ws wEq r.val < nNodes)) = true ∧
          (boxGdt = true →
            (List.finRange nGuards).all
              (fun g => decide (slvs2GetU32 ws wGuard g.val < nNodes)) = true)) →
        Q (rc, ()) m

def slvs2ValidateVarsSpec : Spec [i64, i64] [i64] :=
  fun (inPtr, scrPtr, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (v2fWs : List (BitVec 32)) (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆ R) m ∧
      slvs2CheckHeader ws = true ∧
      v2fWs.length = 2 * (slvs2Align8 (4 * slvs2GetU32 ws 0 3) / 8) ∧
      ∀ (rc : BitVec 64) (v2fWs' : List (BitVec 32)) (m' : Mem 64),
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        v2fWs'.length = v2fWs.length →
        (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 512#64) v2fWs' ⋆ R) m' →
        (rc = 0#64 →
          let flags := slvs2GetU32 ws 0 2
          let nVars := slvs2GetU32 ws 0 3
          let mEqs := slvs2GetU32 ws 0 4
          let nNodes := slvs2GetU32 ws 0 5
          let nConsts := slvs2GetU32 ws 0 6
          let resOnly := flags % 2 == 1
          let boxGdt := (flags / 2) % 2 == 1
          let mU32 := slvs2Align8 (4 * mEqs) / 8
          let wFree := 8 + 2 * nNodes + nConsts + mU32
          let wXStar := wFree + mU32
          let wXRad := wXStar + nVars + mEqs + (if resOnly then 0 else mEqs * mEqs)
          (List.finRange mEqs).all (fun c => decide (slvs2GetU32 ws wFree c.val < nVars)) = true ∧
          (List.finRange mEqs).all (fun c1 =>
            (List.finRange mEqs).all (fun c2 =>
              decide (slvs2GetU32 ws wFree c1.val = slvs2GetU32 ws wFree c2.val →
                c1 = c2))) = true ∧
          slvs2CheckPayloadBaseVecs ws resOnly nVars mEqs wXStar = true ∧
          (boxGdt = true →
            (List.finRange nVars).all
              (fun k => slvs2F64IsNonneg (ws.getD (wXRad + k.val) 0#64)) = true ∧
            (List.finRange mEqs).all
              (fun c =>
                slvs2F64IsZero (ws.getD (wXRad + slvs2GetU32 ws wFree c.val) 0#64)) = true) ∧
          (∀ k : Nat, k < nVars →
            (∀ c : Fin mEqs, slvs2GetU32 ws wFree c.val ≠ k) →
              v2fWs'.getD k 0#32 = 0xFFFFFFFF#32) ∧
          (∀ c : Fin mEqs,
            v2fWs'.getD (slvs2GetU32 ws wFree c.val) 0#32 = BitVec.ofNat 32 c.val)) →
        Q (rc, ()) m'

def slvs2EvalTrigNodeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (dstPtr, vaPtr, tmpPtr, opBV, ()) m Q _ =>
    ∃ (wInit wa : Fb64Word) (tmps : List Fb64Word) (R : Mem 64 → Prop),
      wa.Wf ∧
      tmps.length = slvs2TmpBalls ∧
      (opBV = 9#64 ∨ opBV = 10#64 ∨ opBV = 11#64 ∨ opBV = 12#64) ∧
      (Fb64WordAt dstPtr wInit ⋆ Fb64WordAt vaPtr wa ⋆ Slvs2Fb64ArrayAt tmpPtr tmps ⋆ R) m ∧
      ∀ (rc : BitVec 64) (w : Fb64Word) (tmps' : List Fb64Word) (m' : Mem 64),
        (rc = 0#64 ∨ rc = slvs1ErrDomain) →
        tmps'.length = slvs2TmpBalls →
        (Fb64WordAt dstPtr w ⋆ Fb64WordAt vaPtr wa ⋆ Slvs2Fb64ArrayAt tmpPtr tmps' ⋆ R) m' →
        (rc = 0#64 →
          w.Wf ∧
          (opBV = 9#64 → ∀ u : CReal, wa.Encloses u → w.Encloses (cSin u)) ∧
          (opBV = 10#64 → ∀ u : CReal, wa.Encloses u → w.Encloses (cCos u)) ∧
          (opBV = 11#64 →
            ((-1 : Rat) < (fb64ToKrawIv wa).lo ∧ (fb64ToKrawIv wa).hi < 1) ∧
            ∀ u : CReal, wa.Encloses u → w.Encloses (cAsin u)) ∧
          (opBV = 12#64 →
            ((-1 : Rat) < (fb64ToKrawIv wa).lo ∧ (fb64ToKrawIv wa).hi < 1) ∧
            ∀ u : CReal, wa.Encloses u → w.Encloses (cAcos u))) →
        Q (rc, ()) m'

def slvs2EvalNodeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (inPtr, scrPtr, idx, useBoxRadBV, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (P : Slvs2Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m ∧
      Slvs2ValidInput ws P ∧
      Slvs2ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      Slvs2V2fMatches P v2fWs ∧
      idx.toNat < P.nNodes ∧
      Slvs2ValPrefixOk P (useBoxRadBV != 0#64) valWs idx.toNat ∧
      ∀ (rc : BitVec 64) (tmps' valWs' : List Fb64Word) (m' : Mem 64),
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        tmps'.length = slvs2TmpBalls →
        valWs'.length = P.nNodes →
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs valWs' resWs dWs jWs ⋆ R) m' →
        (rc = 0#64 → Slvs2ValPrefixOk P (useBoxRadBV != 0#64) valWs' (idx.toNat + 1)) →
        Q (rc, ()) m'

def slvs2EvalDagSpec : Spec [i64, i64, i64] [i64] :=
  fun (inPtr, scrPtr, useBoxRadBV, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (P : Slvs2Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m ∧
      Slvs2ValidInput ws P ∧
      Slvs2ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      Slvs2V2fMatches P v2fWs ∧
      ∀ (rc : BitVec 64) (tmps' valWs' : List Fb64Word) (m' : Mem 64),
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        tmps'.length = slvs2TmpBalls →
        valWs'.length = P.nNodes →
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs valWs' resWs dWs jWs ⋆ R) m' →
        (rc = 0#64 →
          Slvs2ValPrefixOk P (useBoxRadBV != 0#64) valWs' P.nNodes ∧
          Slvs2DagValIvOk P.toSlvs2Dag (slvs2BoxXIv P (useBoxRadBV != 0#64))
            (slvs2Fb64ListToKrawIv valWs')) →
        Q (rc, ()) m'

def slvs2CheckResidualsSpec : Spec [i64, i64, i64] [i64] :=
  fun (inPtr, scrPtr, outPtr, ()) m Q _ =>
    ∃ (ws outWs : List (BitVec 64)) (P : Slvs2Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
        array64 outPtr outWs ⋆ R) m ∧
      Slvs2ValidInput ws P ∧
      Slvs2ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      outWs.length = 6 ∧
      Slvs2ValPrefixOk P false valWs P.nNodes ∧
      ∀ (rc : BitVec 64) (tmps' resWs' : List Fb64Word) (outWs' : List (BitVec 64))
        (m' : Mem 64),
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        tmps'.length = slvs2TmpBalls →
        resWs'.length = P.mEqs →
        outWs'.length = 6 →
        outWs'.getD 0 0#64 = outWs.getD 0 0#64 →
        outWs'.getD 1 0#64 = outWs.getD 1 0#64 →
        outWs'.getD 3 0#64 = outWs.getD 3 0#64 →
        outWs'.getD 4 0#64 = outWs.getD 4 0#64 →
        outWs'.getD 5 0#64 = outWs.getD 5 0#64 →
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs' dWs jWs ⋆
          array64 outPtr outWs' ⋆ R) m' →
        (rc = 0#64 →
          let maxBits := outWs'.getD 2 0#64
          f64BitsIsFinite maxBits = true ∧
          maxBits >>> 63 = 0#64 ∧
          0 ≤ f64BitsToRat maxBits ∧
          f64BitsToRat maxBits ≤ P.epsRes ∧
          (∀ r : Fin P.mEqs,
            resWs'.getD r.val slvs2Fb64IndetWord =
              valWs.getD (P.eqRoots r).val slvs2Fb64IndetWord ∧
            (fb64ToKrawIv (valWs.getD (P.eqRoots r).val slvs2Fb64IndetWord)).absMax ≤
              f64BitsToRat maxBits)) →
        Q (rc, ()) m'

def slvs2CheckGuardsSpec : Spec [i64, i64] [i64] :=
  fun (inPtr, scrPtr, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (P : Slvs2Problem) (useBoxRad : Bool)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m ∧
      Slvs2ValidInput ws P ∧
      Slvs2ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      P.boxGdt = true ∧
      Slvs2ValPrefixOk P useBoxRad valWs P.nNodes ∧
      ∀ rc : BitVec 64,
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        (rc = 0#64 →
          ∀ g : Fin P.nGuards,
            (0 : Rat) < (slvs2Fb64ListToKrawIv valWs (P.guardRoots g)).lo) →
        Q (rc, ()) m

def slvs2AdTrigNodeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (diPtr, vaPtr, daPtr, tmpPtr, opBV, ()) m Q _ =>
    ∃ (wdInit wa wda : Fb64Word) (tmps : List Fb64Word) (R : Mem 64 → Prop),
      wa.Wf ∧ wda.Wf ∧
      tmps.length = slvs2TmpBalls ∧
      (opBV = 9#64 ∨ opBV = 10#64 ∨ opBV = 11#64 ∨ opBV = 12#64) ∧
      (Fb64WordAt diPtr wdInit ⋆ Fb64WordAt vaPtr wa ⋆ Fb64WordAt daPtr wda ⋆
        Slvs2Fb64ArrayAt tmpPtr tmps ⋆ R) m ∧
      ∀ (rc : BitVec 64) (w : Fb64Word) (tmps' : List Fb64Word) (m' : Mem 64),
        (rc = 0#64 ∨ rc = slvs1ErrDomain) →
        tmps'.length = slvs2TmpBalls →
        (Fb64WordAt diPtr w ⋆ Fb64WordAt vaPtr wa ⋆ Fb64WordAt daPtr wda ⋆
          Slvs2Fb64ArrayAt tmpPtr tmps' ⋆ R) m' →
        (rc = 0#64 →
          w.Wf ∧
          (opBV = 9#64 → ∀ u u' su : CReal,
            CReal.inIv u (fb64ToKrawIv wa) → CReal.inIv u' (fb64ToKrawIv wa) →
            wda.Encloses su → w.Encloses (slopeSin u u' * su)) ∧
          (opBV = 10#64 → ∀ u u' su : CReal,
            CReal.inIv u (fb64ToKrawIv wa) → CReal.inIv u' (fb64ToKrawIv wa) →
            wda.Encloses su → w.Encloses (slopeCos u u' * su)) ∧
          (opBV = 11#64 → ∀ u u' su : CReal,
            CReal.inIv u (fb64ToKrawIv wa) → CReal.inIv u' (fb64ToKrawIv wa) →
            wda.Encloses su → w.Encloses (slopeAsin u u' * su)) ∧
          (opBV = 12#64 → ∀ u u' su : CReal,
            CReal.inIv u (fb64ToKrawIv wa) → CReal.inIv u' (fb64ToKrawIv wa) →
            wda.Encloses su → w.Encloses (slopeAcos u u' * su))) →
        Q (rc, ()) m'

def slvs2AdNodeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (inPtr, scrPtr, idx, targetVarBV, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (P : Slvs2Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m ∧
      Slvs2ValidInput ws P ∧
      P.resOnly = false ∧
      Slvs2ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      idx.toNat < P.nNodes ∧
      ∃ htv : targetVarBV.toNat < P.nVars,
      Slvs2ValPrefixOk P true valWs P.nNodes ∧
      Slvs2AdPrefixOk P valWs dWs ⟨targetVarBV.toNat, htv⟩ idx.toNat ∧
      ∀ (rc : BitVec 64) (tmps' dWs' : List Fb64Word) (m' : Mem 64),
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        tmps'.length = slvs2TmpBalls →
        dWs'.length = P.nNodes →
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs dWs' jWs ⋆ R) m' →
        (rc = 0#64 → Slvs2AdPrefixOk P valWs dWs' ⟨targetVarBV.toNat, htv⟩ (idx.toNat + 1)) →
        Q (rc, ()) m'

def slvs2AdColumnSpec : Spec [i64, i64, i64] [i64] :=
  fun (inPtr, scrPtr, colBV, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (P : Slvs2Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m ∧
      Slvs2ValidInput ws P ∧
      P.resOnly = false ∧
      Slvs2ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      colBV.toNat < P.mEqs ∧
      Slvs2ValPrefixOk P true valWs P.nNodes ∧
      Slvs2JacColsOk P valWs jWs colBV.toNat ∧
      ∀ (rc : BitVec 64) (tmps' dWs' jWs' : List Fb64Word) (m' : Mem 64),
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        tmps'.length = slvs2TmpBalls →
        dWs'.length = P.nNodes →
        jWs'.length = P.mEqs * P.mEqs →
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs dWs' jWs' ⋆ R) m' →
        (rc = 0#64 → Slvs2JacColsOk P valWs jWs' (colBV.toNat + 1)) →
        Q (rc, ()) m'

def slvs2AdJacobianSpec : Spec [i64, i64] [i64] :=
  fun (inPtr, scrPtr, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (P : Slvs2Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m ∧
      Slvs2ValidInput ws P ∧
      P.resOnly = false ∧
      Slvs2ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      Slvs2ValPrefixOk P true valWs P.nNodes ∧
      ∀ (rc : BitVec 64) (tmps' dWs' jWs' : List Fb64Word) (m' : Mem 64),
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        tmps'.length = slvs2TmpBalls →
        dWs'.length = P.nNodes →
        jWs'.length = P.mEqs * P.mEqs →
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs dWs' jWs' ⋆ R) m' →
        (rc = 0#64 →
          Slvs2JacColsOk P valWs jWs' P.mEqs ∧
          Slvs2DagStrictValIvOk P.toSlvs2Dag (slvs2BoxXIv P true)
            (slvs2Fb64ListToKrawIv valWs) ∧
          ∃ slopeIv : Fin P.nNodes → Fin P.mEqs → KrawIv,
            Slvs2DagSlopeIvOk P.toSlvs2Dag P.freeIdx (slvs2Fb64ListToKrawIv valWs) slopeIv ∧
            ∀ row col : Fin P.mEqs,
              slopeIv (P.eqRoots row) col =
                fb64ToKrawIv (jWs'.getD (row.val * P.mEqs + col.val) slvs2Fb64IndetWord)) →
        Q (rc, ()) m'

def slvs2KrawczykRowWSpec : Spec [i64, i64, i64] [] :=
  fun (inPtr, scrPtr, rowBV, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (P : Slvs2Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m ∧
      Slvs2ValidInput ws P ∧
      P.resOnly = false ∧
      Slvs2ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      ∃ hrow : rowBV.toNat < P.mEqs,
      (∀ k : Fin P.mEqs,
        let w := resWs.getD k.val slvs2Fb64IndetWord
        w.Wf ∧ ∀ (x : VecC P.nVars),
          (∀ j : Fin P.nVars, CReal.inIv (x j) (slvs2BoxXIv P false j)) →
          w.Encloses (evalSlvs2Dag P.toSlvs2Dag x (P.eqRoots k))) ∧
      ∀ (tmps' : List Fb64Word) (m' : Mem 64),
        tmps'.length = slvs2TmpBalls →
        (∀ t : Nat, 3 ≤ t → t < slvs2TmpBalls →
          tmps'.getD t slvs2Fb64IndetWord = tmps.getD t slvs2Fb64IndetWord) →
        (let w0 := tmps'.getD 0 slvs2Fb64IndetWord
         w0.Wf ∧
         ∀ (x : VecC P.nVars),
           (∀ j : Fin P.nVars, CReal.inIv (x j) (slvs2BoxXIv P false j)) →
           w0.Encloses
             (finSumC fun k => CReal.ofRat (P.rMat ⟨rowBV.toNat, hrow⟩ k) *
               evalSlvs2Dag P.toSlvs2Dag x (P.eqRoots k))) →
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs dWs jWs ⋆ R) m' →
        Q () m'

def slvs2KrawczykRjSpec : Spec [i64, i64, i64, i64] [] :=
  fun (inPtr, scrPtr, rowBV, colBV, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (P : Slvs2Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m ∧
      Slvs2ValidInput ws P ∧
      P.resOnly = false ∧
      Slvs2ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      ∃ (hrow : rowBV.toNat < P.mEqs) (hcol : colBV.toNat < P.mEqs),
      (∀ r c : Fin P.mEqs, (jWs.getD (r.val * P.mEqs + c.val) slvs2Fb64IndetWord).Wf) ∧
      ∀ (tmps' : List Fb64Word) (m' : Mem 64),
        tmps'.length = slvs2TmpBalls →
        (∀ t : Nat, t < 5 →
          tmps'.getD t slvs2Fb64IndetWord = tmps.getD t slvs2Fb64IndetWord) →
        (let w5 := tmps'.getD 5 slvs2Fb64IndetWord
         w5.Wf ∧
         ∀ (M : MatC P.mEqs P.mEqs),
           (∀ r c : Fin P.mEqs,
             (jWs.getD (r.val * P.mEqs + c.val) slvs2Fb64IndetWord).Encloses (M r c)) →
           w5.Encloses
             (finSumC fun k =>
               CReal.ofRat (P.rMat ⟨rowBV.toNat, hrow⟩ k) * M k ⟨colBV.toNat, hcol⟩)) →
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs dWs jWs ⋆ R) m' →
        Q () m'

def slvs2KrawczykRowCheckSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (inPtr, scrPtr, rowBV, outPtr, ()) m Q _ =>
    ∃ (ws outWs : List (BitVec 64)) (P : Slvs2Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
        array64 outPtr outWs ⋆ R) m ∧
      Slvs2ValidInput ws P ∧
      P.resOnly = false ∧
      Slvs2ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      outWs.length = 6 ∧
      f64BitsIsFinite (outWs.getD 3 0#64) = true ∧
      (outWs.getD 3 0#64) >>> 63 = 0#64 ∧
      f64BitsToRat (outWs.getD 3 0#64) ≤ P.kappaMax ∧
      f64BitsIsFinite (outWs.getD 4 0#64) = true ∧
      (outWs.getD 4 0#64) >>> 63 = 0#64 ∧
      (∀ k : Fin P.mEqs,
        let w := resWs.getD k.val slvs2Fb64IndetWord
        w.Wf ∧ w.rad_m ≠ fb64IndetRad ∧
        ∀ (x : VecC P.nVars),
          (∀ j : Fin P.nVars, CReal.inIv (x j) (slvs2BoxXIv P false j)) →
          w.Encloses (evalSlvs2Dag P.toSlvs2Dag x (P.eqRoots k))) ∧
      (∀ r c : Fin P.mEqs,
        let w := jWs.getD (r.val * P.mEqs + c.val) slvs2Fb64IndetWord
        w.Wf ∧ w.rad_m ≠ fb64IndetRad) ∧
      ∃ hrow : rowBV.toNat < P.mEqs,
      ∀ (rc : BitVec 64) (tmps' : List Fb64Word) (outWs' : List (BitVec 64)) (m' : Mem 64),
        rc ≠ slvs1OkKrawczyk →
        rc ≠ slvs1OkResidual →
        tmps'.length = slvs2TmpBalls →
        outWs'.length = 6 →
        outWs'.getD 0 0#64 = outWs.getD 0 0#64 →
        outWs'.getD 1 0#64 = outWs.getD 1 0#64 →
        outWs'.getD 2 0#64 = outWs.getD 2 0#64 →
        outWs'.getD 5 0#64 = outWs.getD 5 0#64 →
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs dWs jWs ⋆
          array64 outPtr outWs' ⋆ R) m' →
        (rc = 0#64 →
          let kBits' := outWs'.getD 3 0#64
          let rBits' := outWs'.getD 4 0#64
          f64BitsIsFinite kBits' = true ∧ kBits' >>> 63 = 0#64 ∧
          f64BitsToRat (outWs.getD 3 0#64) ≤ f64BitsToRat kBits' ∧
          f64BitsToRat kBits' ≤ P.kappaMax ∧
          f64BitsIsFinite rBits' = true ∧ rBits' >>> 63 = 0#64 ∧
          f64BitsToRat (outWs.getD 4 0#64) ≤ f64BitsToRat rBits' ∧
          P.boxRad ⟨rowBV.toNat, hrow⟩ ≤ f64BitsToRat rBits' ∧
          Slvs2KrawRowWitness P resWs jWs ⟨rowBV.toNat, hrow⟩ (f64BitsToRat kBits')) →
        Q (rc, ()) m'

def slvs2KrawczykVerifySpec : Spec [i64, i64, i64] [i64] :=
  fun (inPtr, scrPtr, outPtr, ()) m Q _ =>
    ∃ (ws outWs : List (BitVec 64)) (P : Slvs2Problem)
      (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
      (R : Mem 64 → Prop),
      (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
        array64 outPtr outWs ⋆ R) m ∧
      Slvs2ValidInput ws P ∧
      P.resOnly = false ∧
      Slvs2ScrLens P tmps v2fWs valWs resWs dWs jWs ∧
      outWs.length = 6 ∧
      outWs.getD 3 0#64 = 0#64 ∧
      outWs.getD 4 0#64 = 0#64 ∧
      (∀ k : Fin P.mEqs,
        let w := resWs.getD k.val slvs2Fb64IndetWord
        w.Wf ∧ w.rad_m ≠ fb64IndetRad ∧
        ∀ (x : VecC P.nVars),
          (∀ j : Fin P.nVars, CReal.inIv (x j) (slvs2BoxXIv P false j)) →
          w.Encloses (evalSlvs2Dag P.toSlvs2Dag x (P.eqRoots k))) ∧
      (∀ r c : Fin P.mEqs,
        let w := jWs.getD (r.val * P.mEqs + c.val) slvs2Fb64IndetWord
        w.Wf ∧ w.rad_m ≠ fb64IndetRad) ∧
      ∀ (rc : BitVec 64) (tmps' : List Fb64Word) (outWs' : List (BitVec 64)) (m' : Mem 64),
        rc ≠ slvs1OkResidual →
        tmps'.length = slvs2TmpBalls →
        outWs'.length = 6 →
        outWs'.getD 0 0#64 = outWs.getD 0 0#64 →
        outWs'.getD 1 0#64 = outWs.getD 1 0#64 →
        outWs'.getD 2 0#64 = outWs.getD 2 0#64 →
        outWs'.getD 5 0#64 = outWs.getD 5 0#64 →
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs dWs jWs ⋆
          array64 outPtr outWs' ⋆ R) m' →
        (rc = slvs1OkKrawczyk →
          let kBits' := outWs'.getD 3 0#64
          let rBits' := outWs'.getD 4 0#64
          f64BitsIsFinite kBits' = true ∧ kBits' >>> 63 = 0#64 ∧
          0 ≤ f64BitsToRat kBits' ∧ f64BitsToRat kBits' ≤ P.kappaMax ∧
          f64BitsIsFinite rBits' = true ∧ rBits' >>> 63 = 0#64 ∧
          (∀ row : Fin P.mEqs, P.boxRad row ≤ f64BitsToRat rBits') ∧
          (∀ row : Fin P.mEqs, Slvs2KrawRowWitness P resWs jWs row (f64BitsToRat kBits'))) →
        Q (rc, ()) m'

def slvs2CheckHeaderSpec : Spec [i64, i64] [i64] :=
  fun (inPtr, inLen, ()) m Q _ =>
    ∃ (inBs : List UInt8) (R : Mem 64 → Prop),
      (bytes inPtr inBs ⋆ R) m ∧
      inLen.toNat = inBs.length ∧
      inBs.length < 2 ^ 60 ∧
      ∀ maxOp : BitVec 64,
        (maxOp = 0#64 ∨ maxOp = 8#64 ∨ maxOp = 12#64) →
        (maxOp ≠ 0#64 →
          ∃ ws : List (BitVec 64),
            slvs2BytesToWords64 inBs = some ws ∧
            slvs2CheckHeader ws = true ∧
            maxOp.toNat = slvs2MaxOpOfWords ws ∧
            (array64 inPtr ws ⋆ R) m) →
        Q (maxOp, ()) m

def slvs2CheckKrawczykIv64Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (inPtr, inLen, scrPtr, scrLen, outPtr, outLen, ()) m Q _ =>
    ∃ (inBs scrBs outBs : List UInt8) (R : Mem 64 → Prop),
      (bytes inPtr inBs ⋆ bytes scrPtr scrBs ⋆ bytes outPtr outBs ⋆ R) m ∧
      inLen.toNat = inBs.length ∧
      scrLen.toNat = scrBs.length ∧
      outLen.toNat = outBs.length ∧
      inBs.length < 2 ^ 60 ∧
      scrBs.length < 2 ^ 60 ∧
      outBs.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (scrBs' outBs' : List UInt8) (m' : Mem 64),
        scrBs'.length = scrBs.length →
        outBs'.length = outBs.length →
        (bytes inPtr inBs ⋆ bytes scrPtr scrBs' ⋆ bytes outPtr outBs' ⋆ R) m' →
        Slvs2CheckBytesWitness rc inBs outBs' →
        Q (rc, ()) m'

/-! ## 5. Canonical 56-Function Table & Environment (`[P-Spec]` Pure) -/

def slvs2KrawczykFns : List Fn :=
  [ brep_fb64_set_indet
  , brep_fb64_pack
  , brep_fb64_from_f64_bits
  , brep_fb64_neg
  , brep_fb64_sgn
  , brep_fb64_add
  , brep_fb64_sub
  , brep_fb64_mul
  , brep_fb64_sqr
  , slvs_ball_nonneg
  , slvs_ball_from_f64_rad
  , slvs_ball_abs_hi
  , slvs_div_pow2_ceil
  , slvs_ball_inv
  , slvs_isqrt_shl
  , slvs_ball_sqrt
  , slvs_ball_abs_hi_f64_bits
  , slvs2_ball_err_from_abs
  , slvs2_ball_pack_signed
  , slvs2_ball_from_i64
  , slvs2_ball_unit_interval
  , slvs2_ball_mid_lt_pow2
  , slvs2_ball_rad_lt_pow2
  , slvs2_ball_mid_floor_i64
  , slvs2_ball_abs_lt_one
  , slvs2_ball_sin_cos_reduce
  , slvs2_ball_sin_taylor
  , slvs2_ball_cos_taylor
  , slvs2_ball_sin_cos_core
  , slvs2_ball_sin_cos
  , slvs2_ball_atan_halve4
  , slvs2_ball_atan_taylor
  , slvs2_ball_atan_point
  , slvs2_ball_asin_point
  , slvs2_ball_hull
  , slvs2_ball_asin
  , slvs2_ball_acos
  , slvs2_expected_bytes
  , slvs2_scratch_bytes
  , slvs2_validate_dag
  , slvs2_validate_vars
  , slvs2_eval_trig_node
  , slvs2_eval_node
  , slvs2_eval_dag
  , slvs2_check_residuals
  , slvs2_check_guards
  , slvs2_ad_trig_node
  , slvs2_ad_node
  , slvs2_ad_column
  , slvs2_ad_jacobian
  , slvs2_krawczyk_row_w
  , slvs2_krawczyk_rj
  , slvs2_krawczyk_row_check
  , slvs2_krawczyk_verify
  , slvs2_check_header
  , slvs2_check_krawczyk_iv64
  ]

def slvs2KrawczykSpecs : List SpecEntry :=
  [ { name := "brep_fb64_set_indet", as := [i64], rs := [], spec := brepFb64SetIndetSpec }
  , { name := "brep_fb64_pack", as := [i64, i64, i64, i64, i64], rs := [],
      spec := brepFb64PackSpec }
  , { name := "brep_fb64_from_f64_bits", as := [i64, i64], rs := [],
      spec := brepFb64FromF64BitsSpec }
  , { name := "brep_fb64_neg", as := [i64, i64], rs := [], spec := brepFb64NegSpec }
  , { name := "brep_fb64_sgn", as := [i64], rs := [i64], spec := brepFb64SgnSpec }
  , { name := "brep_fb64_add", as := [i64, i64, i64], rs := [], spec := brepFb64AddSpec }
  , { name := "brep_fb64_sub", as := [i64, i64, i64], rs := [], spec := brepFb64SubSpec }
  , { name := "brep_fb64_mul", as := [i64, i64, i64], rs := [], spec := brepFb64MulSpec }
  , { name := "brep_fb64_sqr", as := [i64, i64], rs := [], spec := brepFb64SqrSpec }
  , { name := "slvs_ball_nonneg", as := [i64], rs := [i64], spec := slvs2BallNonnegSpec }
  , { name := "slvs_ball_from_f64_rad", as := [i64, i64], rs := [],
      spec := slvs2BallFromF64RadSpec }
  , { name := "slvs_ball_abs_hi", as := [i64, i64], rs := [], spec := slvs2BallAbsHiSpec }
  , { name := "slvs_div_pow2_ceil", as := [i64, i64, i64], rs := [i64],
      spec := slvs2DivPow2CeilSpec }
  , { name := "slvs_ball_inv", as := [i64, i64], rs := [], spec := slvs2BallInvSpec }
  , { name := "slvs_isqrt_shl", as := [i64, i64, i64], rs := [i64], spec := slvs2IsqrtShlSpec }
  , { name := "slvs_ball_sqrt", as := [i64, i64], rs := [], spec := slvs2BallSqrtSpec }
  , { name := "slvs_ball_abs_hi_f64_bits", as := [i64], rs := [i64],
      spec := slvs2BallAbsHiF64BitsSpec }
  , { name := "slvs2_ball_err_from_abs", as := [i64, i64], rs := [],
      spec := slvs2BallErrFromAbsSpec }
  , { name := "slvs2_ball_pack_signed", as := [i64, i64, i64, i64], rs := [],
      spec := slvs2BallPackSignedSpec }
  , { name := "slvs2_ball_from_i64", as := [i64, i64], rs := [], spec := slvs2BallFromI64Spec }
  , { name := "slvs2_ball_unit_interval", as := [i64], rs := [],
      spec := slvs2BallUnitIntervalSpec }
  , { name := "slvs2_ball_mid_lt_pow2", as := [i64, i64], rs := [i64],
      spec := slvs2BallMidLtPow2Spec }
  , { name := "slvs2_ball_rad_lt_pow2", as := [i64, i64], rs := [i64],
      spec := slvs2BallRadLtPow2Spec }
  , { name := "slvs2_ball_mid_floor_i64", as := [i64], rs := [i64],
      spec := slvs2BallMidFloorI64Spec }
  , { name := "slvs2_ball_abs_lt_one", as := [i64, i64], rs := [i64],
      spec := slvs2BallAbsLtOneSpec }
  , { name := "slvs2_ball_sin_cos_reduce", as := [i64, i64, i64, i64], rs := [],
      spec := slvs2BallSinCosReduceSpec }
  , { name := "slvs2_ball_sin_taylor", as := [i64, i64, i64, i64], rs := [],
      spec := slvs2BallSinTaylorSpec }
  , { name := "slvs2_ball_cos_taylor", as := [i64, i64, i64], rs := [],
      spec := slvs2BallCosTaylorSpec }
  , { name := "slvs2_ball_sin_cos_core", as := [i64, i64, i64, i64], rs := [],
      spec := slvs2BallSinCosCoreSpec }
  , { name := "slvs2_ball_sin_cos", as := [i64, i64, i64, i64], rs := [],
      spec := slvs2BallSinCosSpec }
  , { name := "slvs2_ball_atan_halve4", as := [i64, i64, i64], rs := [],
      spec := slvs2BallAtanHalve4Spec }
  , { name := "slvs2_ball_atan_taylor", as := [i64, i64, i64], rs := [],
      spec := slvs2BallAtanTaylorSpec }
  , { name := "slvs2_ball_atan_point", as := [i64, i64, i64], rs := [],
      spec := slvs2BallAtanPointSpec }
  , { name := "slvs2_ball_asin_point", as := [i64, i64, i64], rs := [],
      spec := slvs2BallAsinPointSpec }
  , { name := "slvs2_ball_hull", as := [i64, i64, i64, i64], rs := [], spec := slvs2BallHullSpec }
  , { name := "slvs2_ball_asin", as := [i64, i64, i64], rs := [], spec := slvs2BallAsinSpec }
  , { name := "slvs2_ball_acos", as := [i64, i64, i64], rs := [], spec := slvs2BallAcosSpec }
  , { name := "slvs2_expected_bytes", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := slvs2ExpectedBytesSpec }
  , { name := "slvs2_scratch_bytes", as := [i64, i64, i64, i64], rs := [i64],
      spec := slvs2ScratchBytesSpec }
  , { name := "slvs2_validate_dag", as := [i64, i64], rs := [i64], spec := slvs2ValidateDagSpec }
  , { name := "slvs2_validate_vars", as := [i64, i64], rs := [i64], spec := slvs2ValidateVarsSpec }
  , { name := "slvs2_eval_trig_node", as := [i64, i64, i64, i64], rs := [i64],
      spec := slvs2EvalTrigNodeSpec }
  , { name := "slvs2_eval_node", as := [i64, i64, i64, i64], rs := [i64],
      spec := slvs2EvalNodeSpec }
  , { name := "slvs2_eval_dag", as := [i64, i64, i64], rs := [i64], spec := slvs2EvalDagSpec }
  , { name := "slvs2_check_residuals", as := [i64, i64, i64], rs := [i64],
      spec := slvs2CheckResidualsSpec }
  , { name := "slvs2_check_guards", as := [i64, i64], rs := [i64], spec := slvs2CheckGuardsSpec }
  , { name := "slvs2_ad_trig_node", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := slvs2AdTrigNodeSpec }
  , { name := "slvs2_ad_node", as := [i64, i64, i64, i64], rs := [i64], spec := slvs2AdNodeSpec }
  , { name := "slvs2_ad_column", as := [i64, i64, i64], rs := [i64], spec := slvs2AdColumnSpec }
  , { name := "slvs2_ad_jacobian", as := [i64, i64], rs := [i64], spec := slvs2AdJacobianSpec }
  , { name := "slvs2_krawczyk_row_w", as := [i64, i64, i64], rs := [],
      spec := slvs2KrawczykRowWSpec }
  , { name := "slvs2_krawczyk_rj", as := [i64, i64, i64, i64], rs := [],
      spec := slvs2KrawczykRjSpec }
  , { name := "slvs2_krawczyk_row_check", as := [i64, i64, i64, i64], rs := [i64],
      spec := slvs2KrawczykRowCheckSpec }
  , { name := "slvs2_krawczyk_verify", as := [i64, i64, i64], rs := [i64],
      spec := slvs2KrawczykVerifySpec }
  , { name := "slvs2_check_header", as := [i64, i64], rs := [i64], spec := slvs2CheckHeaderSpec }
  , { name := "slvs2_check_krawczyk_iv64", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := slvs2CheckKrawczykIv64Spec }
  ]

def slvs2KrawczykEnv : Env :=
  Env.ofTable slvs2KrawczykSpecs

end

end LeanQbe.T.Examples.NumOpt.Slvs.Spec
