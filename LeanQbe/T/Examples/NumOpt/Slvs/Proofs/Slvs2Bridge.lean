/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.NumOpt.Slvs.Ref.Slvs2
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.CRealMat
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.KrawczykMath
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.CertifyBox
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.WireSlvs1
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2Wire
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2KrawczykMath
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Wire
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.Slvs2Bridge`: End-to-End `SLVS2` Wire-to-`CReal` Krawczyk & `#certifyBox`

Zero-Mathlib (`<= std3`, `0` `sorry`, zero Brouwer topology) bridge connecting the 13-op `SLVS2`
(and backward-compatible `SLVS1` v1) wire witnesses (`Slvs2ResidualWitness`,
`Slvs2KrawczykWitness`, `Slvs2CheckBytesWitness`) directly to the transcendental `CReal` Krawczyk,
Neumann-series, Banach contraction, exact `DOF = n - m`, and high-`m` parametric GD&T `#certifyBox`
theorems (`Slvs2KrawczykMath.lean`):

1. `inParamBox_in_slvs2BoxXIv_false`, `embedActive_in_slvs2BoxXIv_true`.
2. `slvs2ResidualWitness_sound`, `slvs2CheckBytesWitness_residual_sound`.
3. `slvs2KrawczykWitness_sound`, `slvs2KrawczykWitness_point_sound`,
   `slvs2KrawczykWitness_root_sheet`, `slvs2CheckBytesWitness_krawczyk_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec

private theorem slvs2_inIv_of_cAbs_sub_le {x c r : CReal} {cq rq : Rat}
    (hc : c = CReal.ofRat cq) (hr : r = CReal.ofRat rq)
    (h : cAbs (x - c) ≤ r) : CReal.inIv x ⟨cq - rq, cq + rq⟩ := by
  have hb := cAbs_le_iff.mp h
  rw [hc, hr] at hb
  unfold CReal.inIv
  rw [CReal.ofRat_sub, CReal.ofRat_add]
  have h1 := hb.1; have h2 := hb.2
  clear hc hr h hb; grind

private theorem slvs2_pos_of_rat_lo_lt {x : CReal} {lo : Rat}
    (hlo : (0 : Rat) < lo) (hx : CReal.ofRat lo ≤ x) : (0 : CReal) < x := by
  have h0 : (0 : CReal) < CReal.ofRat lo := (CReal.ofRat_lt_iff 0 lo).mpr hlo
  clear hlo; grind

public section

/-- Any parameter vector `p ∈ [P]` lies inside `slvs2BoxXIv P false`. -/
theorem inParamBox_in_slvs2BoxXIv_false {P : Slvs2Problem} (hV : P.Valid) {p : VecC P.nVars}
    (hp : InParamBox P.freeIdx (fun k => CReal.ofRat (P.xStar k))
      (fun k => CReal.ofRat (P.xRad k)) p) :
    ∀ k : Fin P.nVars, CReal.inIv (p k) (slvs2BoxXIv P false k) := by
  intro k
  by_cases hex : ∃ c : Fin P.mEqs, P.freeIdx c = k
  · obtain ⟨c, rfl⟩ := hex
    rw [slvs2BoxXIv_free hV.hfreeInj false c, hp.1 c]
    exact CReal.inIv_point (P.xStar (P.freeIdx c))
  · have hfix : ∀ c : Fin P.mEqs, P.freeIdx c ≠ k := fun c hc => hex ⟨c, hc⟩
    rw [slvs2BoxXIv_fixed P false k hfix]
    exact slvs2_inIv_of_cAbs_sub_le rfl rfl (hp.2 k hex)

/-- Combining any `p ∈ [P]` and `y ∈ [Y]` via `embedActive` lands inside `slvs2BoxXIv P true`. -/
theorem embedActive_in_slvs2BoxXIv_true {P : Slvs2Problem} (hV : P.Valid)
    {p : VecC P.nVars} {y : VecC P.mEqs}
    (hp : InParamBox P.freeIdx (fun k => CReal.ofRat (P.xStar k))
      (fun k => CReal.ofRat (P.xRad k)) p)
    (hy : InBox (fun c => CReal.ofRat (P.xStar (P.freeIdx c)))
      (fun c => CReal.ofRat (P.boxRad c)) y) :
    ∀ k : Fin P.nVars, CReal.inIv (embedActive p P.freeIdx y k) (slvs2BoxXIv P true k) := by
  intro k
  by_cases hex : ∃ c : Fin P.mEqs, P.freeIdx c = k
  · obtain ⟨c, rfl⟩ := hex
    rw [slvs2BoxXIv_free hV.hfreeInj true c, embedActive_free p hV.hfreeInj y c]
    exact slvs2_inIv_of_cAbs_sub_le rfl rfl (hy c)
  · have hfix : ∀ c : Fin P.mEqs, P.freeIdx c ≠ k := fun c hc => hex ⟨c, hc⟩
    rw [slvs2BoxXIv_fixed P true k hfix, embedActive_fixed p P.freeIdx y hex]
    exact slvs2_inIv_of_cAbs_sub_le rfl rfl (hp.2 k hex)

/-- **Residual-Only Soundness (`SLVS1_OK_RESIDUAL`) for 13-Op `SLVS2` + `SLVS1` v1**. -/
theorem slvs2ResidualWitness_sound {P : Slvs2Problem} {out : Slvs1CertOut}
    (hW : Slvs2ResidualWitness P out) :
    out.status = slvs1OkResidual ∧
    out.maxAbsRes ≤ P.epsRes ∧
    ∀ p : VecC P.nVars,
      InParamBox P.freeIdx (fun k => CReal.ofRat (P.xStar k))
        (fun k => CReal.ofRat (P.xRad k)) p →
      Slvs2DagDomainOk P.toSlvs2Dag p ∧
      (∀ row : Fin P.mEqs,
        cAbs (evalSlvs2Dag P.toSlvs2Dag p (P.eqRoots row)) ≤ CReal.ofRat out.maxAbsRes ∧
        cAbs (evalSlvs2Dag P.toSlvs2Dag p (P.eqRoots row)) ≤ CReal.ofRat P.epsRes) ∧
      (∀ g : Fin P.nGuards, (0 : CReal) < evalSlvs2Dag P.toSlvs2Dag p (P.guardRoots g)) := by
  obtain ⟨resValIv, hValOk, hResBd, hGuards⟩ := hW.hasValIv
  refine ⟨hW.statusEq, hW.maxResLeEps, fun p hp => ?_⟩
  obtain ⟨hDom, hEval⟩ := slvs2Dag_iv_eval_sound P.toSlvs2Dag (slvs2Problem_dagValid hW.valid)
    (slvs2BoxXIv P false) resValIv hValOk (inParamBox_in_slvs2BoxXIv_false hW.valid hp)
  refine ⟨hDom, fun row => ?_, fun g => ?_⟩
  · have h1 := cAbs_le_of_inIv (hEval (P.eqRoots row))
    have h2 := CReal.le_trans h1 ((CReal.ofRat_le_iff _ _).mpr (hResBd row))
    exact ⟨h2, CReal.le_trans h2 ((CReal.ofRat_le_iff _ _).mpr hW.maxResLeEps)⟩
  · by_cases hbg : P.boxGdt = true
    · exact slvs2_pos_of_rat_lo_lt (hGuards hbg g) (hEval (P.guardRoots g)).1
    · have hg0 : P.nGuards = 0 := hW.valid.hnGuards.2 (Bool.eq_false_iff.mpr hbg)
      exact False.elim (Nat.not_lt_zero g.val (hg0 ▸ g.isLt))

/-- **Top-Level Byte-Buffer Soundness (`SLVS1_OK_RESIDUAL`) for `SLVS2`**. -/
theorem slvs2CheckBytesWitness_residual_sound {inBs outBs : List UInt8}
    (hBytes : Slvs2CheckBytesWitness slvs1OkResidual inBs outBs) :
    ∃ (P : Slvs2Problem) (out : Slvs1CertOut),
      decodeSlvs2Bytes inBs = some P ∧
      decodeSlvs1OutBytes outBs = some out ∧
      out.status = slvs1OkResidual ∧
      out.maxAbsRes ≤ P.epsRes ∧
      ∀ p : VecC P.nVars,
        InParamBox P.freeIdx (fun k => CReal.ofRat (P.xStar k))
          (fun k => CReal.ofRat (P.xRad k)) p →
        Slvs2DagDomainOk P.toSlvs2Dag p ∧
        (∀ row : Fin P.mEqs,
          cAbs (evalSlvs2Dag P.toSlvs2Dag p (P.eqRoots row)) ≤ CReal.ofRat out.maxAbsRes ∧
          cAbs (evalSlvs2Dag P.toSlvs2Dag p (P.eqRoots row)) ≤ CReal.ofRat P.epsRes) ∧
        (∀ g : Fin P.nGuards, (0 : CReal) < evalSlvs2Dag P.toSlvs2Dag p (P.guardRoots g)) := by
  obtain ⟨P, out, hIn, hOut, hWit⟩ := hBytes.2 rfl
  have hS := slvs2ResidualWitness_sound hWit
  exact ⟨P, out, hIn, hOut, hS.1, hS.2.1, hS.2.2⟩

/-- **Master `SLVS2` Krawczyk & High-`m` `#certifyBox` Soundness Theorem** (all 13 opcodes + v1). -/
theorem slvs2KrawczykWitness_sound {P : Slvs2Problem} {out : Slvs1CertOut}
    (hWit : Slvs2KrawczykWitness P out) :
    let xStarC : VecC P.nVars := fun k => CReal.ofRat (P.xStar k)
    let xRadC : VecC P.nVars := fun k => CReal.ofRat (P.xRad k)
    let yStar : VecC P.mEqs := fun c => CReal.ofRat (P.xStar (P.freeIdx c))
    let rC : VecC P.mEqs := fun c => CReal.ofRat (P.boxRad c)
    let R : MatC P.mEqs P.mEqs := fun r c => CReal.ofRat (P.rMat r c)
    ∃ hV : P.Valid,
    out.status = slvs1OkKrawczyk ∧
    out.dof = P.nVars - P.mEqs ∧
    out.maxAbsRes ≤ P.epsRes ∧
    out.kappaInf < 1 ∧
    (∀ p : VecC P.nVars, InParamBox P.freeIdx xStarC xRadC p →
      let Fp : VecC P.mEqs → VecC P.mEqs := fun y row =>
        evalSlvs2Dag P.toSlvs2Dag (embedActive p P.freeIdx y) (P.eqRoots row)
      let J_y_p : VecC P.mEqs → MatC P.mEqs P.mEqs := fun y row col =>
        derivSlvs2Dag P.toSlvs2Dag P.freeIdx (embedActive p P.freeIdx y) (P.eqRoots row) col
      let J_full_p : VecC P.mEqs → MatC P.mEqs P.nVars := fun y row k =>
        fullDerivSlvs2Dag P.toSlvs2Dag (embedActive p P.freeIdx y) (P.eqRoots row) k
      (∀ row : Fin P.mEqs,
        cAbs (evalSlvs2Dag P.toSlvs2Dag p (P.eqRoots row)) ≤ CReal.ofRat out.maxAbsRes) ∧
      (∃ y_exact : VecC P.mEqs,
        (InBox yStar rC y_exact ∧
          (∀ c : Fin P.mEqs, cAbs (y_exact c - yStar c) ≤ CReal.ofRat out.certRadius) ∧
          ∀ row : Fin P.mEqs, Fp y_exact row = 0) ∧
        ∀ y' : VecC P.mEqs, InBox yStar rC y' →
          (∀ row : Fin P.mEqs, Fp y' row = 0) → y' = y_exact) ∧
      (∀ y : VecC P.mEqs, InBox yStar rC y →
        ∃ J_inv : MatC P.mEqs P.mEqs,
          matMul (J_y_p y) J_inv = matId P.mEqs ∧ matMul J_inv (J_y_p y) = matId P.mEqs) ∧
      (∃ R_inv : MatC P.mEqs P.mEqs,
        matMul R R_inv = matId P.mEqs ∧ matMul R_inv R = matId P.mEqs) ∧
      (∀ y : VecC P.mEqs, InBox yStar rC y →
        (∀ b : VecC P.mEqs, ∃ dx : VecC P.nVars, matVecMul (J_full_p y) dx = b) ∧
        (∃ kerMap : VecC (P.nVars - P.mEqs) → VecC P.nVars,
          (∀ dz, matVecMul (J_full_p y) (kerMap dz) = vecZero P.mEqs) ∧
          (∀ dz, (fun k => kerMap dz (fixedIdx P.freeIdx hV.hfreeInj k)) = dz) ∧
          (∀ dx, matVecMul (J_full_p y) dx = vecZero P.mEqs →
            kerMap (fun k => dx (fixedIdx P.freeIdx hV.hfreeInj k)) = dx) ∧
          (∀ dz1 dz2, kerMap (vecAdd dz1 dz2) = vecAdd (kerMap dz1) (kerMap dz2)) ∧
          (∀ a dz, kerMap (vecSmul a dz) = vecSmul a (kerMap dz)))) ∧
      (∀ (g : Fin P.nGuards) (y : VecC P.mEqs), InBox yStar rC y →
        (0 : CReal) < evalSlvs2Dag P.toSlvs2Dag (embedActive p P.freeIdx y) (P.guardRoots g))) := by
  intro xStarC xRadC yStar rC R
  obtain ⟨e, hVal⟩ := hWit
  have hV := hVal.valid
  have hGuardsAll : ∀ g : Fin P.nGuards, (0 : Rat) < (e.boxValIv (P.guardRoots g)).lo := by
    intro g
    by_cases hbg : P.boxGdt = true
    · exact hVal.guardsPos hbg g
    · have hg0 : P.nGuards = 0 := hV.hnGuards.2 (Bool.eq_false_iff.mpr hbg)
      exact False.elim (Nat.not_lt_zero g.val (hg0 ▸ g.isLt))
  have hCert := slvs2CertifyBox_parametric_krawczyk P.toSlvs2Dag (slvs2Problem_dagValid hV)
    P.eqRoots P.guardRoots P.freeIdx hV.hfreeInj
    xStarC xRadC P.boxRad (fun c => (hV.hboxRad c).2)
    (slvs2BoxXIv P true) e.boxValIv e.slopeIv
    (fun p y hp hy => embedActive_in_slvs2BoxXIv_true hV hp hy)
    hVal.boxValOk hVal.slopeOk R e.wIv e.eIv out.kappaInf hVal.kappaLtOne
    (fun p hp row => hVal.wEncl p (inParamBox_in_slvs2BoxXIv_false hV hp) row)
    hVal.eEncl hVal.rowKappaLe hVal.krawHi hVal.krawLo hGuardsAll
  refine ⟨hV, hVal.statusEq, hVal.dofEq, hVal.maxResLeEps, hVal.kappaLtOne, fun p hp => ?_⟩
  obtain ⟨⟨y_exact, ⟨hyBox, hyRoot⟩, hUniq⟩, hReg, hRInv, hDof, hGd⟩ := hCert p hp
  have hResEval := (slvs2Dag_iv_eval_sound P.toSlvs2Dag (slvs2Problem_dagValid hV)
    (slvs2BoxXIv P false) e.resValIv hVal.resValOk (inParamBox_in_slvs2BoxXIv_false hV hp)).2
  refine ⟨fun row => CReal.le_trans (cAbs_le_of_inIv (hResEval (P.eqRoots row)))
      ((CReal.ofRat_le_iff _ _).mpr (hVal.resBound row)),
    ⟨y_exact, ⟨hyBox, fun c => CReal.le_trans (hyBox c)
        ((CReal.ofRat_le_iff _ _).mpr (hVal.certRadGe c)), hyRoot⟩, hUniq⟩,
    hReg, hRInv, hDof, hGd⟩

/-- **Top-Level Byte-Buffer Soundness (`SLVS1_OK_KRAWCZYK`) for `SLVS2` + `SLVS1` v1**. -/
theorem slvs2CheckBytesWitness_krawczyk_sound {inBs outBs : List UInt8}
    (hBytes : Slvs2CheckBytesWitness slvs1OkKrawczyk inBs outBs) :
    ∃ (P : Slvs2Problem) (hV : P.Valid) (out : Slvs1CertOut),
      decodeSlvs2Bytes inBs = some P ∧
      decodeSlvs1OutBytes outBs = some out ∧
      out.status = slvs1OkKrawczyk ∧
      out.dof = P.nVars - P.mEqs ∧
      out.maxAbsRes ≤ P.epsRes ∧
      out.kappaInf < 1 ∧
      let xStarC : VecC P.nVars := fun k => CReal.ofRat (P.xStar k)
      let xRadC : VecC P.nVars := fun k => CReal.ofRat (P.xRad k)
      let yStar : VecC P.mEqs := fun c => CReal.ofRat (P.xStar (P.freeIdx c))
      let rC : VecC P.mEqs := fun c => CReal.ofRat (P.boxRad c)
      ∀ p : VecC P.nVars, InParamBox P.freeIdx xStarC xRadC p →
        (∀ row : Fin P.mEqs,
          cAbs (evalSlvs2Dag P.toSlvs2Dag p (P.eqRoots row)) ≤ CReal.ofRat out.maxAbsRes) ∧
        (∃ y_exact : VecC P.mEqs,
          (InBox yStar rC y_exact ∧
            (∀ c : Fin P.mEqs, cAbs (y_exact c - yStar c) ≤ CReal.ofRat out.certRadius) ∧
            ∀ row : Fin P.mEqs,
              evalSlvs2Dag P.toSlvs2Dag (embedActive p P.freeIdx y_exact) (P.eqRoots row) = 0) ∧
          ∀ y' : VecC P.mEqs, InBox yStar rC y' →
            (∀ row : Fin P.mEqs,
              evalSlvs2Dag P.toSlvs2Dag (embedActive p P.freeIdx y') (P.eqRoots row) = 0) →
            y' = y_exact) ∧
        (∀ y : VecC P.mEqs, InBox yStar rC y →
          ∃ J_inv : MatC P.mEqs P.mEqs,
            matMul (fun row col =>
              derivSlvs2Dag P.toSlvs2Dag P.freeIdx (embedActive p P.freeIdx y) (P.eqRoots row) col)
              J_inv = matId P.mEqs ∧
            matMul J_inv (fun row col =>
              derivSlvs2Dag P.toSlvs2Dag P.freeIdx (embedActive p P.freeIdx y) (P.eqRoots row) col)
              = matId P.mEqs) ∧
        (∀ y : VecC P.mEqs, InBox yStar rC y →
          (∀ b : VecC P.mEqs, ∃ dx : VecC P.nVars,
            matVecMul (fun row k =>
              fullDerivSlvs2Dag P.toSlvs2Dag (embedActive p P.freeIdx y) (P.eqRoots row) k)
              dx = b) ∧
          (∃ kerMap : VecC (P.nVars - P.mEqs) → VecC P.nVars,
            (∀ dz, matVecMul (fun row k =>
              fullDerivSlvs2Dag P.toSlvs2Dag (embedActive p P.freeIdx y) (P.eqRoots row) k)
              (kerMap dz) = vecZero P.mEqs) ∧
            (∀ dz, (fun k => kerMap dz (fixedIdx P.freeIdx hV.hfreeInj k)) = dz) ∧
            (∀ dx, matVecMul (fun row k =>
              fullDerivSlvs2Dag P.toSlvs2Dag (embedActive p P.freeIdx y) (P.eqRoots row) k)
              dx = vecZero P.mEqs →
              kerMap (fun k => dx (fixedIdx P.freeIdx hV.hfreeInj k)) = dx) ∧
            (∀ dz1 dz2, kerMap (vecAdd dz1 dz2) = vecAdd (kerMap dz1) (kerMap dz2)) ∧
            (∀ a dz, kerMap (vecSmul a dz) = vecSmul a (kerMap dz)))) ∧
        (∀ (g : Fin P.nGuards) (y : VecC P.mEqs), InBox yStar rC y →
          (0 : CReal) <
            evalSlvs2Dag P.toSlvs2Dag (embedActive p P.freeIdx y) (P.guardRoots g)) := by
  obtain ⟨P, out, hIn, hOut, hWit⟩ := hBytes.1 rfl
  obtain ⟨hV, hSt, hDof, hEps, hKap, hUniv⟩ := slvs2KrawczykWitness_sound hWit
  refine ⟨P, hV, out, hIn, hOut, hSt, hDof, hEps, hKap, fun p hp => ?_⟩
  have hP := hUniv p hp
  exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2⟩

/-- **Parametric Sheet-Persistence & Global Lipschitz Root Map from `Slvs2KrawczykWitness`**. -/
theorem slvs2KrawczykWitness_root_sheet {P : Slvs2Problem} {out : Slvs1CertOut}
    (hWit : Slvs2KrawczykWitness P out)
    (hParamSlope : ∀ e : Slvs2KrawczykEncl P, ∀ hVal : Slvs2KrawczykEnclValid P out e,
      ∃ (paramSlopeIv : Fin P.nNodes → Fin (P.nVars - P.mEqs) → KrawIv) (L_p : Rat),
        (0 : Rat) ≤ L_p ∧
        Slvs2DagSlopeIvOk P.toSlvs2Dag (fixedIdx P.freeIdx hVal.valid.hfreeInj) e.boxValIv
          paramSlopeIv ∧
        ∀ row : Fin P.mEqs,
          finSumRat (fun k : Fin (P.nVars - P.mEqs) =>
            (paramSlopeIv (P.eqRoots row) k).absMax) ≤ L_p) :
    let xStarC : VecC P.nVars := fun k => CReal.ofRat (P.xStar k)
    let xRadC : VecC P.nVars := fun k => CReal.ofRat (P.xRad k)
    let yStar : VecC P.mEqs := fun c => CReal.ofRat (P.xStar (P.freeIdx c))
    let rC : VecC P.mEqs := fun c => CReal.ofRat (P.boxRad c)
    let R : MatC P.mEqs P.mEqs := fun r c => CReal.ofRat (P.rMat r c)
    ∃ (L_p : Rat) (ySheet : VecC P.nVars → VecC P.mEqs),
      (0 : Rat) ≤ L_p ∧
      (∀ p, InParamBox P.freeIdx xStarC xRadC p →
        InBox yStar rC (ySheet p) ∧
        (∀ row : Fin P.mEqs,
          evalSlvs2Dag P.toSlvs2Dag (embedActive p P.freeIdx (ySheet p)) (P.eqRoots row) = 0) ∧
        (∀ y', InBox yStar rC y' →
          (∀ row : Fin P.mEqs,
            evalSlvs2Dag P.toSlvs2Dag (embedActive p P.freeIdx y') (P.eqRoots row) = 0) →
          y' = ySheet p) ∧
        (∀ g : Fin P.nGuards,
          (0 : CReal) < evalSlvs2Dag P.toSlvs2Dag (embedActive p P.freeIdx (ySheet p))
            (P.guardRoots g))) ∧
      (∀ p1 p2, InParamBox P.freeIdx xStarC xRadC p1 → InParamBox P.freeIdx xStarC xRadC p2 →
        vecInfNorm (vecSub (ySheet p1) (ySheet p2)) ≤
          (matInfNorm R * CReal.ofRat L_p / (1 - CReal.ofRat out.kappaInf)) *
            vecInfNorm (vecSub p1 p2)) := by
  intro xStarC xRadC yStar rC R
  obtain ⟨e, hVal⟩ := hWit
  have hV := hVal.valid
  obtain ⟨paramSlopeIv, L_p, hLp0, hPSlope, hLpBd⟩ := hParamSlope e hVal
  have hGuardsAll : ∀ g : Fin P.nGuards, (0 : Rat) < (e.boxValIv (P.guardRoots g)).lo := by
    intro g
    by_cases hbg : P.boxGdt = true
    · exact hVal.guardsPos hbg g
    · have hg0 : P.nGuards = 0 := hV.hnGuards.2 (Bool.eq_false_iff.mpr hbg)
      exact False.elim (Nat.not_lt_zero g.val (hg0 ▸ g.isLt))
  have hSheet := slvs2CertifyBox_root_sheet P.toSlvs2Dag (slvs2Problem_dagValid hV)
    P.eqRoots P.guardRoots P.freeIdx hV.hfreeInj
    xStarC xRadC P.boxRad (fun c => (hV.hboxRad c).2)
    (slvs2BoxXIv P true) e.boxValIv e.slopeIv paramSlopeIv
    (fun p y hp hy => embedActive_in_slvs2BoxXIv_true hV hp hy)
    hVal.boxValOk hVal.slopeOk hPSlope R e.wIv e.eIv
    out.kappaInf L_p hVal.kappaLtOne hLp0
    (fun p hp row => hVal.wEncl p (inParamBox_in_slvs2BoxXIv_false hV hp) row)
    hVal.eEncl hVal.rowKappaLe hVal.krawHi hVal.krawLo hLpBd hGuardsAll
  have hMaxEq : max (0 : Rat) out.kappaInf = out.kappaInf := by
    have := hVal.kappaNonneg; grind
  rw [hMaxEq] at hSheet
  obtain ⟨ySheet, hProps, hLip⟩ := hSheet
  exact ⟨L_p, ySheet, hLp0, hProps, hLip⟩

end

#assert_std3 inParamBox_in_slvs2BoxXIv_false
#assert_std3 embedActive_in_slvs2BoxXIv_true
#assert_std3 slvs2ResidualWitness_sound
#assert_std3 slvs2CheckBytesWitness_residual_sound
#assert_std3 slvs2KrawczykWitness_sound
#assert_std3 slvs2CheckBytesWitness_krawczyk_sound
#assert_std3 slvs2KrawczykWitness_root_sheet

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs
