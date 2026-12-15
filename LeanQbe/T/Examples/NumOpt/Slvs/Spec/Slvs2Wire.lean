/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Ref.Slvs2
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.CRealMat
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.KrawczykMath
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.WireSlvs1

/-!
# `NumOpt.Slvs.Spec.Slvs2Wire`: Pure `SLVS2` Interval-Enclosure & Certified Witness Specifications

Pure `[P-Spec]` module (`0` theorems, `0` proofs, `0` `meta import`, `0` `Proof.*` imports)
defining:
1. Conservative embedding `Slvs2Op.ofSlvsOp` / `Slvs2Dag.ofSlvsDag` from 9-op `SLVS1` to 13-op
   `SLVS2`.
2. Interval-enclosure predicates `Slvs2DagValIvOk`, `Slvs2DagStrictValIvOk`, and
   `Slvs2DagSlopeIvOk` for all 13 opcodes (`CONST..SQUARE` + `SIN`, `COS`, `ASIN`, `ACOS`).
3. Parametric box projection `Slvs2Problem.boxXIv` and certified witnesses
   `Slvs2ResidualWitness`, `Slvs2KrawczykEncl`, `Slvs2KrawczykEnclValid`,
   `Slvs2KrawczykWitness`, and `Slvs2CheckBytesWitness`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Spec

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Ref

@[expose] public section

/-! ## 1. Conservative Embedding from 9-Op `SlvsDag` to 13-Op `Slvs2Dag` -/

def Slvs2Op.ofSlvsOp : SlvsOp → Slvs2Op
  | .const  => .const
  | .param  => .param
  | .add    => .add
  | .sub    => .sub
  | .mul    => .mul
  | .div    => .div
  | .neg    => .neg
  | .sqrt   => .sqrt
  | .square => .square

def Slvs2Dag.ofSlvsDag (dag : SlvsDag) : Slvs2Dag where
  nVars := dag.nVars
  nNodes := dag.nNodes
  nConsts := dag.nConsts
  nodes := fun i =>
    let nd := dag.nodes i
    { op := Slvs2Op.ofSlvsOp nd.op, a := nd.a, b := nd.b }
  consts := dag.consts

/-! ## 2. 13-Op Forward Value & Interval-Slope Enclosure Predicates -/

/-- Non-strict forward interval soundness for 13-op `Slvs2Dag` (sufficient for residual mode;
enforces strict `(-1, 1)` domain guards on `ASIN` and `ACOS`). -/
def Slvs2DagValIvOk (dag : Slvs2Dag) (xIv : Fin dag.nVars → KrawIv)
    (valIv : Fin dag.nNodes → KrawIv) : Prop :=
  ∀ i : Fin dag.nNodes,
    let nd := dag.nodes i
    match nd.op with
    | .const  => ∀ h : nd.a < dag.nConsts,
        CReal.inIv (CReal.ofRat (dag.consts ⟨nd.a, h⟩)) (valIv i)
    | .param  => ∀ h : nd.a < dag.nVars, ∀ v : CReal,
        CReal.inIv v (xIv ⟨nd.a, h⟩) → CReal.inIv v (valIv i)
    | .add    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes) (u v : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
        CReal.inIv (u + v) (valIv i)
    | .sub    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes) (u v : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
        CReal.inIv (u - v) (valIv i)
    | .mul    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes) (u v : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
        CReal.inIv (u * v) (valIv i)
    | .div    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes),
        ((0 : Rat) < (valIv ⟨nd.b, hb⟩).lo ∨ (valIv ⟨nd.b, hb⟩).hi < 0) ∧
        ∀ u v : CReal, CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
          CReal.inIv (u / v) (valIv i)
    | .neg    => ∀ (ha : nd.a < dag.nNodes) (u : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (-u) (valIv i)
    | .sqrt   => ∀ (ha : nd.a < dag.nNodes),
        (0 : Rat) ≤ (valIv ⟨nd.a, ha⟩).lo ∧
        ∀ u : CReal, CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (cSqrt u) (valIv i)
    | .square => ∀ (ha : nd.a < dag.nNodes) (u : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (u * u) (valIv i)
    | .sin    => ∀ (ha : nd.a < dag.nNodes) (u : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (cSin u) (valIv i)
    | .cos    => ∀ (ha : nd.a < dag.nNodes) (u : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (cCos u) (valIv i)
    | .asin   => ∀ (ha : nd.a < dag.nNodes),
        ((-1 : Rat) < (valIv ⟨nd.a, ha⟩).lo ∧ (valIv ⟨nd.a, ha⟩).hi < 1) ∧
        ∀ u : CReal, CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (cAsin u) (valIv i)
    | .acos   => ∀ (ha : nd.a < dag.nNodes),
        ((-1 : Rat) < (valIv ⟨nd.a, ha⟩).lo ∧ (valIv ⟨nd.a, ha⟩).hi < 1) ∧
        ∀ u : CReal, CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (cAcos u) (valIv i)

/-- Strict forward interval soundness for 13-op `Slvs2Dag` (upgrades `sqrt` to `0 < lo`). -/
def Slvs2DagStrictValIvOk (dag : Slvs2Dag) (xIv : Fin dag.nVars → KrawIv)
    (valIv : Fin dag.nNodes → KrawIv) : Prop :=
  ∀ i : Fin dag.nNodes,
    let nd := dag.nodes i
    match nd.op with
    | .const  => ∀ h : nd.a < dag.nConsts,
        CReal.inIv (CReal.ofRat (dag.consts ⟨nd.a, h⟩)) (valIv i)
    | .param  => ∀ h : nd.a < dag.nVars, ∀ v : CReal,
        CReal.inIv v (xIv ⟨nd.a, h⟩) → CReal.inIv v (valIv i)
    | .add    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes) (u v : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
        CReal.inIv (u + v) (valIv i)
    | .sub    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes) (u v : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
        CReal.inIv (u - v) (valIv i)
    | .mul    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes) (u v : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
        CReal.inIv (u * v) (valIv i)
    | .div    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes),
        ((0 : Rat) < (valIv ⟨nd.b, hb⟩).lo ∨ (valIv ⟨nd.b, hb⟩).hi < 0) ∧
        ∀ u v : CReal, CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v (valIv ⟨nd.b, hb⟩) →
          CReal.inIv (u / v) (valIv i)
    | .neg    => ∀ (ha : nd.a < dag.nNodes) (u : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (-u) (valIv i)
    | .sqrt   => ∀ (ha : nd.a < dag.nNodes),
        (0 : Rat) < (valIv ⟨nd.a, ha⟩).lo ∧
        ∀ u : CReal, CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (cSqrt u) (valIv i)
    | .square => ∀ (ha : nd.a < dag.nNodes) (u : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (u * u) (valIv i)
    | .sin    => ∀ (ha : nd.a < dag.nNodes) (u : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (cSin u) (valIv i)
    | .cos    => ∀ (ha : nd.a < dag.nNodes) (u : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (cCos u) (valIv i)
    | .asin   => ∀ (ha : nd.a < dag.nNodes),
        ((-1 : Rat) < (valIv ⟨nd.a, ha⟩).lo ∧ (valIv ⟨nd.a, ha⟩).hi < 1) ∧
        ∀ u : CReal, CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (cAsin u) (valIv i)
    | .acos   => ∀ (ha : nd.a < dag.nNodes),
        ((-1 : Rat) < (valIv ⟨nd.a, ha⟩).lo ∧ (valIv ⟨nd.a, ha⟩).hi < 1) ∧
        ∀ u : CReal, CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv (cAcos u) (valIv i)

/-- Forward-mode interval-slope soundness for all 13 opcodes of `Slvs2Dag`. -/
def Slvs2DagSlopeIvOk (dag : Slvs2Dag) {m : Nat} (selIdx : Fin m → Fin dag.nVars)
    (valIv : Fin dag.nNodes → KrawIv)
    (slopeIv : Fin dag.nNodes → Fin m → KrawIv) : Prop :=
  ∀ (i : Fin dag.nNodes) (c : Fin m),
    let nd := dag.nodes i
    match nd.op with
    | .const  => CReal.inIv (0 : CReal) (slopeIv i c)
    | .param  => ∀ ha : nd.a < dag.nVars,
        CReal.inIv (if selIdx c = ⟨nd.a, ha⟩ then (1 : CReal) else 0) (slopeIv i c)
    | .add    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes) (su sv : CReal),
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) → CReal.inIv sv (slopeIv ⟨nd.b, hb⟩ c) →
        CReal.inIv (su + sv) (slopeIv i c)
    | .sub    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes) (su sv : CReal),
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) → CReal.inIv sv (slopeIv ⟨nd.b, hb⟩ c) →
        CReal.inIv (su - sv) (slopeIv i c)
    | .mul    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes) (u v' su sv : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv v' (valIv ⟨nd.b, hb⟩) →
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) → CReal.inIv sv (slopeIv ⟨nd.b, hb⟩ c) →
        CReal.inIv (v' * su + u * sv) (slopeIv i c)
    | .div    => ∀ (ha : nd.a < dag.nNodes) (hb : nd.b < dag.nNodes) (u v v' su sv : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) →
        CReal.inIv v (valIv ⟨nd.b, hb⟩) → CReal.inIv v' (valIv ⟨nd.b, hb⟩) →
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) → CReal.inIv sv (slopeIv ⟨nd.b, hb⟩ c) →
        CReal.inIv ((v * su - u * sv) / (v * v')) (slopeIv i c)
    | .neg    => ∀ (ha : nd.a < dag.nNodes) (su : CReal),
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) → CReal.inIv (-su) (slopeIv i c)
    | .sqrt   => ∀ (ha : nd.a < dag.nNodes) (u u' su : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv u' (valIv ⟨nd.a, ha⟩) →
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) →
        CReal.inIv (su / (cSqrt u' + cSqrt u)) (slopeIv i c)
    | .square => ∀ (ha : nd.a < dag.nNodes) (u u' su : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv u' (valIv ⟨nd.a, ha⟩) →
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) →
        CReal.inIv ((u' + u) * su) (slopeIv i c)
    | .sin    => ∀ (ha : nd.a < dag.nNodes) (u u' su : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv u' (valIv ⟨nd.a, ha⟩) →
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) →
        CReal.inIv (slopeSin u u' * su) (slopeIv i c)
    | .cos    => ∀ (ha : nd.a < dag.nNodes) (u u' su : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv u' (valIv ⟨nd.a, ha⟩) →
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) →
        CReal.inIv (slopeCos u u' * su) (slopeIv i c)
    | .asin   => ∀ (ha : nd.a < dag.nNodes) (u u' su : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv u' (valIv ⟨nd.a, ha⟩) →
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) →
        CReal.inIv (slopeAsin u u' * su) (slopeIv i c)
    | .acos   => ∀ (ha : nd.a < dag.nNodes) (u u' su : CReal),
        CReal.inIv u (valIv ⟨nd.a, ha⟩) → CReal.inIv u' (valIv ⟨nd.a, ha⟩) →
        CReal.inIv su (slopeIv ⟨nd.a, ha⟩ c) →
        CReal.inIv (slopeAcos u u' * su) (slopeIv i c)

/-! ## 3. Parametric Box Projection & Certified `SLVS2` Witnesses -/

/-- Input variable interval box `xIv` for a decoded `Slvs2Problem`. -/
def slvs2BoxXIv (P : Slvs2Problem) (useBoxRad : Bool) (k : Fin P.nVars) : KrawIv :=
  match P.findFree? k with
  | some c =>
    if useBoxRad then ⟨P.xStar k - P.boxRad c, P.xStar k + P.boxRad c⟩
    else KrawIv.point (P.xStar k)
  | none =>
    ⟨P.xStar k - P.xRad k, P.xStar k + P.xRad k⟩

/-- Certified `SLVS1_OK_RESIDUAL` witness for 13-op `SLVS2` (or backward-compatible `SLVS1`). -/
structure Slvs2ResidualWitness (P : Slvs2Problem) (out : Slvs1CertOut) : Prop where
  valid : P.Valid
  statusEq : out.status = slvs1OkResidual
  maxResFin : f64BitsIsFinite out.maxAbsResBits = true
  maxResNonneg : 0 ≤ out.maxAbsRes
  maxResLeEps : out.maxAbsRes ≤ P.epsRes
  hasValIv : ∃ resValIv : Fin P.nNodes → KrawIv,
    Slvs2DagValIvOk P.toSlvs2Dag (slvs2BoxXIv P false) resValIv ∧
    (∀ r : Fin P.mEqs, (resValIv (P.eqRoots r)).absMax ≤ out.maxAbsRes) ∧
    (P.boxGdt = true → ∀ g : Fin P.nGuards, (0 : Rat) < (resValIv (P.guardRoots g)).lo)

/-- Rational interval enclosure tables carried by an `SLVS2` Krawczyk certification witness. -/
structure Slvs2KrawczykEncl (P : Slvs2Problem) where
  resValIv : Fin P.nNodes → KrawIv
  boxValIv : Fin P.nNodes → KrawIv
  slopeIv  : Fin P.nNodes → Fin P.mEqs → KrawIv
  wIv      : Fin P.mEqs → KrawIv
  eIv      : Fin P.mEqs → Fin P.mEqs → KrawIv

/-- Validity of `Slvs2KrawczykEncl` for `(P, out)`. -/
structure Slvs2KrawczykEnclValid (P : Slvs2Problem) (out : Slvs1CertOut)
    (e : Slvs2KrawczykEncl P) : Prop where
  valid : P.Valid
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
  resValOk : Slvs2DagValIvOk P.toSlvs2Dag (slvs2BoxXIv P false) e.resValIv
  resBound : ∀ r : Fin P.mEqs, (e.resValIv (P.eqRoots r)).absMax ≤ out.maxAbsRes
  boxValOk : Slvs2DagStrictValIvOk P.toSlvs2Dag (slvs2BoxXIv P true) e.boxValIv
  guardsPos : P.boxGdt = true → ∀ g : Fin P.nGuards, (0 : Rat) < (e.boxValIv (P.guardRoots g)).lo
  slopeOk : Slvs2DagSlopeIvOk P.toSlvs2Dag P.freeIdx e.boxValIv e.slopeIv
  wEncl : ∀ (x : VecC P.nVars), (∀ k : Fin P.nVars, CReal.inIv (x k) (slvs2BoxXIv P false k)) →
    ∀ row : Fin P.mEqs,
      CReal.inIv
        (finSumC fun k => CReal.ofRat (P.rMat row k) * evalSlvs2Dag P.toSlvs2Dag x (P.eqRoots k))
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

/-- Certified `SLVS1_OK_KRAWCZYK` witness for 13-op `SLVS2` / `SLVS1`. -/
def Slvs2KrawczykWitness (P : Slvs2Problem) (out : Slvs1CertOut) : Prop :=
  ∃ e : Slvs2KrawczykEncl P, Slvs2KrawczykEnclValid P out e

/-- Top-level byte-buffer certification witness for `slvs2_check_krawczyk_iv64`. -/
def Slvs2CheckBytesWitness (rc : BitVec 64) (inBs outBs : List UInt8) : Prop :=
  (rc = slvs1OkKrawczyk →
    ∃ (P : Slvs2Problem) (out : Slvs1CertOut),
      decodeSlvs2Bytes inBs = some P ∧
      decodeSlvs1OutBytes outBs = some out ∧
      Slvs2KrawczykWitness P out) ∧
  (rc = slvs1OkResidual →
    ∃ (P : Slvs2Problem) (out : Slvs1CertOut),
      decodeSlvs2Bytes inBs = some P ∧
      decodeSlvs1OutBytes outBs = some out ∧
      Slvs2ResidualWitness P out)

end

end LeanQbe.T.Examples.NumOpt.Slvs.Spec
