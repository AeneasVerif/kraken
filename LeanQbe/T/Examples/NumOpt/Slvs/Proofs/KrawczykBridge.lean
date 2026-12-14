/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.WireSlvs1
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.CRealMat
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.KrawczykMath
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.CertifyBox
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End `SLVS1` Wire-to-`CReal` Krawczyk & `#certifyBox` Soundness Bridge
  (`NumOpt/Slvs/Proofs/KrawczykBridge.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, zero Brouwer topology) bridge connecting the frozen `SLVS1`
wire witnesses (`Spec.WireSlvs1`: `Slvs1ResidualWitness`, `Slvs1KrawczykWitness`,
`Slvs1CheckBytesWitness`) directly to the mathematical Krawczyk, Neumann-series, Banach
contraction, exact `DOF = n - m`, and high-`m` parametric GD&T `#certifyBox` theorems over
`Flint.Ref.CReal` (`Spec.CRealMat`, `Spec.KrawczykMath`, `Spec.CertifyBox`):

1. **Box Membership Bridges**: `inParamBox_in_boxXIv_false`, `embedActive_in_boxXIv_true`.
2. **Residual Soundness (`SLVS1_OK_RESIDUAL`)**:
   - `slvs1ResidualWitness_sound`, `slvs1CheckBytesWitness_residual_sound`.
3. **Krawczyk + Parametric GD&T `#certifyBox` Soundness (`SLVS1_OK_KRAWCZYK`)**:
   - `slvs1KrawczykWitness_sound` (direct composition with `certifyBox_parametric_krawczyk`),
   - `slvs1KrawczykWitness_point_sound`
     (direct composition with `krawczyk_existence_uniqueness_dof`),
   - `slvs1KrawczykWitness_lipschitz` & `slvs1KrawczykWitness_root_sheet` (direct composition
     with `certifyBox_root_lipschitz` & `certifyBox_root_sheet`),
   - `slvs1CheckBytesWitness_krawczyk_sound` (top-level raw-byte theorem ready to compose in
     1 line with dual-arch `x86-64` + `AArch64` `byteSem` realizations of
     `slvs1_check_krawczyk_iv64`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Spec

/-! ## 1. `InParamBox` / `InBox` ↔ `Slvs1Problem.boxXIv` Bridges -/

private theorem inIv_of_cAbs_sub_le {x c r : CReal} {cq rq : Rat}
    (hc : c = CReal.ofRat cq) (hr : r = CReal.ofRat rq)
    (h : cAbs (x - c) ≤ r) : CReal.inIv x ⟨cq - rq, cq + rq⟩ := by
  have hb := cAbs_le_iff.mp h
  rw [hc, hr] at hb
  unfold CReal.inIv
  rw [CReal.ofRat_sub, CReal.ofRat_add]
  have h1 := hb.1; have h2 := hb.2
  clear hc hr h hb; grind

private theorem pos_of_rat_lo_lt {x : CReal} {lo : Rat}
    (hlo : (0 : Rat) < lo) (hx : CReal.ofRat lo ≤ x) : (0 : CReal) < x := by
  have h0 : (0 : CReal) < CReal.ofRat lo := (CReal.ofRat_lt_iff 0 lo).mpr hlo
  clear hlo; grind

public section

/-- Any parameter vector `p ∈ [P]` lies inside `P.boxXIv false`. -/
theorem inParamBox_in_boxXIv_false (P : Slvs1Problem) {p : VecC P.nVars}
    (hp : InParamBox P.freeIdx (fun k => CReal.ofRat (P.xStar k))
      (fun k => CReal.ofRat (P.xRad k)) p) :
    ∀ k : Fin P.nVars, CReal.inIv (p k) (P.boxXIv false k) := by
  intro k
  by_cases hex : ∃ c : Fin P.mEqs, P.freeIdx c = k
  · obtain ⟨c, rfl⟩ := hex
    rw [P.boxXIv_free false c, hp.1 c]
    exact CReal.inIv_point (P.xStar (P.freeIdx c))
  · have hfix : ∀ c : Fin P.mEqs, P.freeIdx c ≠ k := fun c hc => hex ⟨c, hc⟩
    rw [P.boxXIv_fixed false k hfix]
    exact inIv_of_cAbs_sub_le rfl rfl (hp.2 k hex)

/-- Combining any `p ∈ [P]` and `y ∈ [Y]` via `embedActive p P.freeIdx y` lands inside
`P.boxXIv true`. -/
theorem embedActive_in_boxXIv_true (P : Slvs1Problem) {p : VecC P.nVars} {y : VecC P.mEqs}
    (hp : InParamBox P.freeIdx (fun k => CReal.ofRat (P.xStar k))
      (fun k => CReal.ofRat (P.xRad k)) p)
    (hy : InBox (fun c => CReal.ofRat (P.xStar (P.freeIdx c)))
      (fun c => CReal.ofRat (P.boxRad c)) y) :
    ∀ k : Fin P.nVars, CReal.inIv (embedActive p P.freeIdx y k) (P.boxXIv true k) := by
  intro k
  by_cases hex : ∃ c : Fin P.mEqs, P.freeIdx c = k
  · obtain ⟨c, rfl⟩ := hex
    rw [P.boxXIv_free true c, embedActive_free p P.hfreeInj y c]
    exact inIv_of_cAbs_sub_le rfl rfl (hy c)
  · have hfix : ∀ c : Fin P.mEqs, P.freeIdx c ≠ k := fun c hc => hex ⟨c, hc⟩
    rw [P.boxXIv_fixed true k hfix, embedActive_fixed p P.freeIdx y hex]
    exact inIv_of_cAbs_sub_le rfl rfl (hp.2 k hex)

/-! ## 2. Residual-Only Certification Soundness (`SLVS1_OK_RESIDUAL`) -/

/-- **Residual-Only Soundness (`SLVS1_OK_RESIDUAL`)**: certifies domain validity, exact `CReal`
residual bounds `|F_i(p)| ≤ out.maxAbsRes ≤ P.epsRes`, and (in `CHECK_BOX_GDT` mode) strict
GD&T guard feasibility `g_j(p) > 0` for EVERY `p ∈ [P]`. -/
theorem slvs1ResidualWitness_sound {P : Slvs1Problem} {out : Slvs1CertOut}
    (hW : Slvs1ResidualWitness P out) :
    out.status = slvs1OkResidual ∧
    out.maxAbsRes ≤ P.epsRes ∧
    ∀ p : VecC P.nVars,
      InParamBox P.freeIdx (fun k => CReal.ofRat (P.xStar k))
        (fun k => CReal.ofRat (P.xRad k)) p →
      DagDomainOk P.toSlvsDag p ∧
      (∀ row : Fin P.mEqs,
        cAbs (evalDag P.toSlvsDag p (P.eqRoots row)) ≤ CReal.ofRat out.maxAbsRes ∧
        cAbs (evalDag P.toSlvsDag p (P.eqRoots row)) ≤ CReal.ofRat P.epsRes) ∧
      (∀ g : Fin P.nGuards, (0 : CReal) < evalDag P.toSlvsDag p (P.guardRoots g)) := by
  obtain ⟨resValIv, hValOk, hResBd, hGuards⟩ := hW.hasValIv
  refine ⟨hW.statusEq, hW.maxResLeEps, fun p hp => ?_⟩
  obtain ⟨hDom, hEval⟩ := dag_iv_eval_sound P.toSlvsDag P.dagValid (P.boxXIv false) resValIv
    hValOk (inParamBox_in_boxXIv_false P hp)
  refine ⟨hDom, fun row => ?_, fun g => ?_⟩
  · have h1 := cAbs_le_of_inIv (hEval (P.eqRoots row))
    have h2 := CReal.le_trans h1 ((CReal.ofRat_le_iff _ _).mpr (hResBd row))
    exact ⟨h2, CReal.le_trans h2 ((CReal.ofRat_le_iff _ _).mpr hW.maxResLeEps)⟩
  · by_cases hbg : P.boxGdt = true
    · exact pos_of_rat_lo_lt (hGuards hbg g) (hEval (P.guardRoots g)).1
    · have hg0 : P.nGuards = 0 := P.hnGuards.2 (Bool.eq_false_iff.mpr hbg)
      exact False.elim (Nat.not_lt_zero g.val (hg0 ▸ g.isLt))

/-- **Top-Level Byte-Buffer Soundness (`SLVS1_OK_RESIDUAL`)**. -/
theorem slvs1CheckBytesWitness_residual_sound {inBs outBs : List UInt8}
    (hBytes : Slvs1CheckBytesWitness slvs1OkResidual inBs outBs) :
    ∃ (P : Slvs1Problem) (out : Slvs1CertOut),
      decodeSlvs1Bytes inBs = some P ∧
      decodeSlvs1OutBytes outBs = some out ∧
      out.status = slvs1OkResidual ∧
      out.maxAbsRes ≤ P.epsRes ∧
      ∀ p : VecC P.nVars,
        InParamBox P.freeIdx (fun k => CReal.ofRat (P.xStar k))
          (fun k => CReal.ofRat (P.xRad k)) p →
        DagDomainOk P.toSlvsDag p ∧
        (∀ row : Fin P.mEqs,
          cAbs (evalDag P.toSlvsDag p (P.eqRoots row)) ≤ CReal.ofRat out.maxAbsRes ∧
          cAbs (evalDag P.toSlvsDag p (P.eqRoots row)) ≤ CReal.ofRat P.epsRes) ∧
        (∀ g : Fin P.nGuards, (0 : CReal) < evalDag P.toSlvsDag p (P.guardRoots g)) := by
  obtain ⟨P, out, hIn, hOut, hWit⟩ := hBytes.2 rfl
  have hS := slvs1ResidualWitness_sound hWit
  exact ⟨P, out, hIn, hOut, hS.1, hS.2.1, hS.2.2⟩

/-! ## 3. Master `SLVS1_OK_KRAWCZYK` & High-`m` `#certifyBox` Soundness Bridge -/

/-- **Master `SLVS1_OK_KRAWCZYK` Soundness Theorem (Standard + Parametric GD&T `#certifyBox`)**:
Directly composes `WireSlvs1.Slvs1KrawczykWitness` with `CertifyBox.certifyBox_parametric_krawczyk`
and `KrawczykMath.dag_iv_eval_sound` to certify, for **EVERY** parameter realization `p ∈ [P]`
simultaneously:
1. Residual bound `|F_i(p)| ≤ out.maxAbsRes ≤ P.epsRes`;
2. **Existence & Uniqueness** of an exact mathematical root `y_exact ∈ [Y]` with
   `F(y_exact, p) = 0` and `|y_exact c - yStar c| ≤ P.boxRad c ≤ out.certRadius`;
3. **Nonsingularity** of `J_y(y, p)` everywhere on `[Y]` and invertibility of `R`;
4. **Exact `DOF = P.nVars - P.mEqs = out.dof`** everywhere on `[Y]` (surjective full Jacobian
   + explicit linear isomorphism `VecC (P.nVars - P.mEqs) ≃ ker(J_full(y, p))`);
5. **Strict GD&T guard feasibility** `g_j(y, p) > 0` for all `j < P.nGuards` and all `y ∈ [Y]`. -/
theorem slvs1KrawczykWitness_sound {P : Slvs1Problem} {out : Slvs1CertOut}
    (hWit : Slvs1KrawczykWitness P out) :
    let xStarC : VecC P.nVars := fun k => CReal.ofRat (P.xStar k)
    let xRadC : VecC P.nVars := fun k => CReal.ofRat (P.xRad k)
    let yStar : VecC P.mEqs := fun c => CReal.ofRat (P.xStar (P.freeIdx c))
    let rC : VecC P.mEqs := fun c => CReal.ofRat (P.boxRad c)
    let R : MatC P.mEqs P.mEqs := fun r c => CReal.ofRat (P.rMat r c)
    out.status = slvs1OkKrawczyk ∧
    out.dof = P.nVars - P.mEqs ∧
    out.maxAbsRes ≤ P.epsRes ∧
    out.kappaInf < 1 ∧
    (∀ p : VecC P.nVars, InParamBox P.freeIdx xStarC xRadC p →
      let Fp : VecC P.mEqs → VecC P.mEqs := fun y row =>
        evalDag P.toSlvsDag (embedActive p P.freeIdx y) (P.eqRoots row)
      let J_y_p : VecC P.mEqs → MatC P.mEqs P.mEqs := fun y row col =>
        derivDag P.toSlvsDag P.freeIdx (embedActive p P.freeIdx y) (P.eqRoots row) col
      let J_full_p : VecC P.mEqs → MatC P.mEqs P.nVars := fun y row k =>
        fullDerivDag P.toSlvsDag (embedActive p P.freeIdx y) (P.eqRoots row) k
      -- (1) Residual bound
      (∀ row : Fin P.mEqs,
        cAbs (evalDag P.toSlvsDag p (P.eqRoots row)) ≤ CReal.ofRat out.maxAbsRes) ∧
      -- (2) Existence & Uniqueness + certified error radius
      (∃ y_exact : VecC P.mEqs,
        (InBox yStar rC y_exact ∧
          (∀ c : Fin P.mEqs, cAbs (y_exact c - yStar c) ≤ CReal.ofRat out.certRadius) ∧
          ∀ row : Fin P.mEqs, Fp y_exact row = 0) ∧
        ∀ y' : VecC P.mEqs, InBox yStar rC y' →
          (∀ row : Fin P.mEqs, Fp y' row = 0) → y' = y_exact) ∧
      -- (3) Nonsingularity everywhere on `[Y]`
      (∀ y : VecC P.mEqs, InBox yStar rC y →
        ∃ J_inv : MatC P.mEqs P.mEqs,
          matMul (J_y_p y) J_inv = matId P.mEqs ∧ matMul J_inv (J_y_p y) = matId P.mEqs) ∧
      -- (4) Invertibility of `R`
      (∃ R_inv : MatC P.mEqs P.mEqs,
        matMul R R_inv = matId P.mEqs ∧ matMul R_inv R = matId P.mEqs) ∧
      -- (5) Exact `DOF = P.nVars - P.mEqs` everywhere on `[Y]`
      (∀ y : VecC P.mEqs, InBox yStar rC y →
        (∀ b : VecC P.mEqs, ∃ dx : VecC P.nVars, matVecMul (J_full_p y) dx = b) ∧
        (∃ kerMap : VecC (P.nVars - P.mEqs) → VecC P.nVars,
          (∀ dz, matVecMul (J_full_p y) (kerMap dz) = vecZero P.mEqs) ∧
          (∀ dz, (fun k => kerMap dz (fixedIdx P.freeIdx P.hfreeInj k)) = dz) ∧
          (∀ dx, matVecMul (J_full_p y) dx = vecZero P.mEqs →
            kerMap (fun k => dx (fixedIdx P.freeIdx P.hfreeInj k)) = dx) ∧
          (∀ dz1 dz2, kerMap (vecAdd dz1 dz2) = vecAdd (kerMap dz1) (kerMap dz2)) ∧
          (∀ a dz, kerMap (vecSmul a dz) = vecSmul a (kerMap dz)))) ∧
      -- (6) Strict GD&T guard feasibility everywhere on `[Y]`
      (∀ (g : Fin P.nGuards) (y : VecC P.mEqs), InBox yStar rC y →
        (0 : CReal) < evalDag P.toSlvsDag (embedActive p P.freeIdx y) (P.guardRoots g))) := by
  intro xStarC xRadC yStar rC R
  obtain ⟨e, hVal⟩ := hWit
  have hGuardsAll : ∀ g : Fin P.nGuards, (0 : Rat) < (e.boxValIv (P.guardRoots g)).lo := by
    intro g
    by_cases hbg : P.boxGdt = true
    · exact hVal.guardsPos hbg g
    · have hg0 : P.nGuards = 0 := P.hnGuards.2 (Bool.eq_false_iff.mpr hbg)
      exact False.elim (Nat.not_lt_zero g.val (hg0 ▸ g.isLt))
  have hCert := certifyBox_parametric_krawczyk P.toSlvsDag P.dagValid
    P.eqRoots P.guardRoots P.freeIdx P.hfreeInj
    xStarC xRadC P.boxRad (fun c => (P.hboxRad c).2)
    (P.boxXIv true) e.boxValIv e.slopeIv
    (fun p y hp hy => embedActive_in_boxXIv_true P hp hy)
    hVal.boxValOk hVal.slopeOk R e.wIv e.eIv out.kappaInf hVal.kappaLtOne
    (fun p hp row => hVal.wEncl p (inParamBox_in_boxXIv_false P hp) row)
    hVal.eEncl hVal.rowKappaLe hVal.krawHi hVal.krawLo hGuardsAll
  refine ⟨hVal.statusEq, hVal.dofEq, hVal.maxResLeEps, hVal.kappaLtOne, fun p hp => ?_⟩
  obtain ⟨⟨y_exact, ⟨hyBox, hyRoot⟩, hUniq⟩, hReg, hRInv, hDof, hGd⟩ := hCert p hp
  have hResEval := (dag_iv_eval_sound P.toSlvsDag P.dagValid (P.boxXIv false) e.resValIv
    hVal.resValOk (inParamBox_in_boxXIv_false P hp)).2
  refine ⟨fun row => CReal.le_trans (cAbs_le_of_inIv (hResEval (P.eqRoots row)))
      ((CReal.ofRat_le_iff _ _).mpr (hVal.resBound row)),
    ⟨y_exact, ⟨hyBox, fun c => CReal.le_trans (hyBox c)
        ((CReal.ofRat_le_iff _ _).mpr (hVal.certRadGe c)), hyRoot⟩, hUniq⟩,
    hReg, hRInv, hDof, hGd⟩

/-- Nominal-point specialization of `slvs1KrawczykWitness_sound` at `xStar` (directly
instantiating `krawczyk_existence_uniqueness_dof` at the candidate point `xStar`). -/
theorem slvs1KrawczykWitness_point_sound {P : Slvs1Problem} {out : Slvs1CertOut}
    (hWit : Slvs1KrawczykWitness P out) :
    let xStarC : VecC P.nVars := fun k => CReal.ofRat (P.xStar k)
    let yStar : VecC P.mEqs := fun c => CReal.ofRat (P.xStar (P.freeIdx c))
    let rC : VecC P.mEqs := fun c => CReal.ofRat (P.boxRad c)
    out.dof = P.nVars - P.mEqs ∧
    (∃ y_exact : VecC P.mEqs,
      (InBox yStar rC y_exact ∧
        (∀ c : Fin P.mEqs, cAbs (y_exact c - yStar c) ≤ CReal.ofRat out.certRadius) ∧
        ∀ row : Fin P.mEqs, evalDag P.toSlvsDag (embedActive xStarC P.freeIdx y_exact)
          (P.eqRoots row) = 0) ∧
      ∀ y' : VecC P.mEqs, InBox yStar rC y' →
        (∀ row : Fin P.mEqs, evalDag P.toSlvsDag (embedActive xStarC P.freeIdx y')
          (P.eqRoots row) = 0) →
        y' = y_exact) ∧
    (∀ y : VecC P.mEqs, InBox yStar rC y →
      ∃ J_inv : MatC P.mEqs P.mEqs,
        matMul (fun row col =>
          derivDag P.toSlvsDag P.freeIdx (embedActive xStarC P.freeIdx y) (P.eqRoots row) col)
          J_inv = matId P.mEqs ∧
        matMul J_inv (fun row col =>
          derivDag P.toSlvsDag P.freeIdx (embedActive xStarC P.freeIdx y) (P.eqRoots row) col) =
          matId P.mEqs) := by
  intro xStarC yStar rC
  obtain ⟨e, hVal⟩ := hWit
  have hSelf : InParamBox P.freeIdx xStarC (fun k => CReal.ofRat (P.xRad k)) xStarC :=
    inParamBox_self P.freeIdx xStarC _ fun k _ => (CReal.ofRat_le_iff 0 _).mpr (P.hxRad.1 k)
  let R : MatC P.mEqs P.mEqs := fun r c => CReal.ofRat (P.rMat r c)
  have hK := krawczyk_existence_uniqueness_dof P.toSlvsDag P.dagValid P.eqRoots P.freeIdx
    P.hfreeInj xStarC P.boxRad (fun c => (P.hboxRad c).2)
    (P.boxXIv true) e.boxValIv e.slopeIv
    (fun y hy => embedActive_in_boxXIv_true P hSelf hy)
    hVal.boxValOk hVal.slopeOk R e.wIv e.eIv out.kappaInf hVal.kappaLtOne
    (hVal.wEncl xStarC (inParamBox_in_boxXIv_false P hSelf))
    hVal.eEncl hVal.rowKappaLe hVal.krawHi hVal.krawLo
  obtain ⟨⟨y_exact, ⟨hyBox, hyRoot⟩, hUniq⟩, hReg, _, _⟩ := hK
  exact ⟨hVal.dofEq,
    ⟨y_exact, ⟨hyBox, fun c => CReal.le_trans (hyBox c)
        ((CReal.ofRat_le_iff _ _).mpr (hVal.certRadGe c)), hyRoot⟩, hUniq⟩,
    hReg⟩

/-- **Top-Level Byte-Buffer Soundness (`SLVS1_OK_KRAWCZYK`)**:
Ready to compose in ONE line with dual-arch `x86-64` + `AArch64` `byteSem` proofs of
`slvs1_check_krawczyk_iv64`: whenever `rc = slvs1OkKrawczyk`, decodes `(P, out)` and
delivers universal existence, uniqueness, nonsingularity, exact `DOF = P.nVars - P.mEqs`,
residual & error radius bounds, and GD&T guard feasibility over `Flint.Ref.CReal`! -/
theorem slvs1CheckBytesWitness_krawczyk_sound {inBs outBs : List UInt8}
    (hBytes : Slvs1CheckBytesWitness slvs1OkKrawczyk inBs outBs) :
    ∃ (P : Slvs1Problem) (out : Slvs1CertOut),
      decodeSlvs1Bytes inBs = some P ∧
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
          cAbs (evalDag P.toSlvsDag p (P.eqRoots row)) ≤ CReal.ofRat out.maxAbsRes) ∧
        (∃ y_exact : VecC P.mEqs,
          (InBox yStar rC y_exact ∧
            (∀ c : Fin P.mEqs, cAbs (y_exact c - yStar c) ≤ CReal.ofRat out.certRadius) ∧
            ∀ row : Fin P.mEqs,
              evalDag P.toSlvsDag (embedActive p P.freeIdx y_exact) (P.eqRoots row) = 0) ∧
          ∀ y' : VecC P.mEqs, InBox yStar rC y' →
            (∀ row : Fin P.mEqs,
              evalDag P.toSlvsDag (embedActive p P.freeIdx y') (P.eqRoots row) = 0) →
            y' = y_exact) ∧
        (∀ y : VecC P.mEqs, InBox yStar rC y →
          ∃ J_inv : MatC P.mEqs P.mEqs,
            matMul (fun row col =>
              derivDag P.toSlvsDag P.freeIdx (embedActive p P.freeIdx y) (P.eqRoots row) col)
              J_inv = matId P.mEqs ∧
            matMul J_inv (fun row col =>
              derivDag P.toSlvsDag P.freeIdx (embedActive p P.freeIdx y) (P.eqRoots row) col) =
              matId P.mEqs) ∧
        (∀ y : VecC P.mEqs, InBox yStar rC y →
          (∀ b : VecC P.mEqs, ∃ dx : VecC P.nVars,
            matVecMul (fun row k =>
              fullDerivDag P.toSlvsDag (embedActive p P.freeIdx y) (P.eqRoots row) k) dx = b) ∧
          (∃ kerMap : VecC (P.nVars - P.mEqs) → VecC P.nVars,
            (∀ dz, matVecMul (fun row k =>
              fullDerivDag P.toSlvsDag (embedActive p P.freeIdx y) (P.eqRoots row) k)
              (kerMap dz) = vecZero P.mEqs) ∧
            (∀ dz, (fun k => kerMap dz (fixedIdx P.freeIdx P.hfreeInj k)) = dz) ∧
            (∀ dx, matVecMul (fun row k =>
              fullDerivDag P.toSlvsDag (embedActive p P.freeIdx y) (P.eqRoots row) k)
              dx = vecZero P.mEqs →
              kerMap (fun k => dx (fixedIdx P.freeIdx P.hfreeInj k)) = dx) ∧
            (∀ dz1 dz2, kerMap (vecAdd dz1 dz2) = vecAdd (kerMap dz1) (kerMap dz2)) ∧
            (∀ a dz, kerMap (vecSmul a dz) = vecSmul a (kerMap dz)))) ∧
        (∀ (g : Fin P.nGuards) (y : VecC P.mEqs), InBox yStar rC y →
          (0 : CReal) < evalDag P.toSlvsDag (embedActive p P.freeIdx y) (P.guardRoots g)) := by
  obtain ⟨P, out, hIn, hOut, hWit⟩ := hBytes.1 rfl
  have hS := slvs1KrawczykWitness_sound hWit
  refine ⟨P, out, hIn, hOut, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, fun p hp => ?_⟩
  have hP := hS.2.2.2.2 p hp
  exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2⟩

/-- **Parametric Sheet-Persistence & Global Lipschitz Root Map from `Slvs1KrawczykWitness`**:
Directly composes `Slvs1KrawczykWitness` with `CertifyBox.certifyBox_root_sheet` given any
sound parameter-slope enclosure `paramSlopeIv` (with `L_p ≥ 0` bounding its row sums). -/
theorem slvs1KrawczykWitness_root_sheet {P : Slvs1Problem} {out : Slvs1CertOut}
    (hWit : Slvs1KrawczykWitness P out)
    (hParamSlope : ∀ e : Slvs1KrawczykEncl P, Slvs1KrawczykEnclValid P out e →
      ∃ (paramSlopeIv : Fin P.nNodes → Fin (P.nVars - P.mEqs) → KrawIv) (L_p : Rat),
        (0 : Rat) ≤ L_p ∧
        DagSlopeIvOk P.toSlvsDag (fixedIdx P.freeIdx P.hfreeInj) e.boxValIv paramSlopeIv ∧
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
          evalDag P.toSlvsDag (embedActive p P.freeIdx (ySheet p)) (P.eqRoots row) = 0) ∧
        (∀ y', InBox yStar rC y' →
          (∀ row : Fin P.mEqs,
            evalDag P.toSlvsDag (embedActive p P.freeIdx y') (P.eqRoots row) = 0) →
          y' = ySheet p) ∧
        (∀ g : Fin P.nGuards,
          (0 : CReal) < evalDag P.toSlvsDag (embedActive p P.freeIdx (ySheet p))
            (P.guardRoots g))) ∧
      (∀ p1 p2, InParamBox P.freeIdx xStarC xRadC p1 → InParamBox P.freeIdx xStarC xRadC p2 →
        vecInfNorm (vecSub (ySheet p1) (ySheet p2)) ≤
          (matInfNorm R * CReal.ofRat L_p / (1 - CReal.ofRat out.kappaInf)) *
            vecInfNorm (vecSub p1 p2)) := by
  intro xStarC xRadC yStar rC R
  obtain ⟨e, hVal⟩ := hWit
  obtain ⟨paramSlopeIv, L_p, hLp0, hPSlope, hLpBd⟩ := hParamSlope e hVal
  have hGuardsAll : ∀ g : Fin P.nGuards, (0 : Rat) < (e.boxValIv (P.guardRoots g)).lo := by
    intro g
    by_cases hbg : P.boxGdt = true
    · exact hVal.guardsPos hbg g
    · have hg0 : P.nGuards = 0 := P.hnGuards.2 (Bool.eq_false_iff.mpr hbg)
      exact False.elim (Nat.not_lt_zero g.val (hg0 ▸ g.isLt))
  have hSheet := certifyBox_root_sheet P.toSlvsDag P.dagValid
    P.eqRoots P.guardRoots P.freeIdx P.hfreeInj
    xStarC xRadC P.boxRad (fun c => (P.hboxRad c).2)
    (P.boxXIv true) e.boxValIv e.slopeIv paramSlopeIv
    (fun p y hp hy => embedActive_in_boxXIv_true P hp hy)
    hVal.boxValOk hVal.slopeOk hPSlope R e.wIv e.eIv
    out.kappaInf L_p hVal.kappaLtOne hLp0
    (fun p hp row => hVal.wEncl p (inParamBox_in_boxXIv_false P hp) row)
    hVal.eEncl hVal.rowKappaLe hVal.krawHi hVal.krawLo hLpBd hGuardsAll
  have hMaxEq : max (0 : Rat) out.kappaInf = out.kappaInf := by
    have := hVal.kappaNonneg; grind
  rw [hMaxEq] at hSheet
  obtain ⟨ySheet, hProps, hLip⟩ := hSheet
  exact ⟨L_p, ySheet, hLp0, hProps, hLip⟩

end

/-! ## 4. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 inParamBox_in_boxXIv_false
#assert_std3 embedActive_in_boxXIv_true
#assert_std3 slvs1ResidualWitness_sound
#assert_std3 slvs1CheckBytesWitness_residual_sound
#assert_std3 slvs1KrawczykWitness_sound
#assert_std3 slvs1KrawczykWitness_point_sound
#assert_std3 slvs1CheckBytesWitness_krawczyk_sound
#assert_std3 slvs1KrawczykWitness_root_sheet

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs
