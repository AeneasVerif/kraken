/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Arm64.NativeSlvs1Krawczyk
public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckUnit
public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykBridge
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` `SLVS1` Krawczyk & `#certifyBox` Soundness

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
1. `slvs1Krawczyk_arm64_spec`: lifts `slvs1Krawczyk_callSpec` through `slvs1KrawczykReal` to a
   closed host-free AAPCS64 Arm64 `slvs1KrawczykImg.image.Spec byteSem` theorem.
2. `slvs1Krawczyk_arm64_total_returns`: unconditional halting & postcondition satisfaction under
   AAPCS64 Arm64 `byteSem`.
3. `slvs1Krawczyk_arm64_residual_sound`: observed Arm64 `Returns byteSem` with
   `obs.rc = slvs1OkResidual` implies exact `CReal` residual bounds & strict guard feasibility.
4. `slvs1Krawczyk_arm64_krawczyk_sound`: observed Arm64 `Returns byteSem` with
   `obs.rc = slvs1OkKrawczyk` implies exact `CReal` universal parametric Krawczyk root existence
   & uniqueness, uniform nonsingularity of `J_y(y, p)`, exact `DOF = nVars - m`, and strict GD&T
   guard feasibility across the entire parameter box `[P]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Arm64.NativeSlvs1KrawczykSoundness

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open LeanQbe.T.Examples.NumOpt.Arm64.NativeSlvs1Krawczyk

public section

/-- Closed host-free AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `slvs1_check_krawczyk_iv64`. -/
theorem slvs1Krawczyk_arm64_spec (scrLen : Nat) (outLen : Nat := 48) :
    slvs1KrawczykImg.image.Spec byteSem (slvs1KrawczykDom scrLen outLen)
      "slvs1_check_krawczyk_iv64" (slvs1KrawczykAbi scrLen outLen) slvs1KrawczykPost :=
  slvs1KrawczykReal.lift (by decide) (slvs1Krawczyk_callSpec scrLen outLen)

/-- Total halting & witness postcondition under AAPCS64 Arm64 `byteSem`. -/
theorem slvs1Krawczyk_arm64_total_returns (scrLen : Nat) (outLen : Nat := 48)
    (ins : NativeInputs) (hdom : slvs1KrawczykDom scrLen outLen ins = true) :
    ∃ obs : NativeObs,
      slvs1KrawczykImg.image.Returns byteSem "slvs1_check_krawczyk_iv64"
        (slvs1KrawczykAbi scrLen outLen) ins obs ∧
      slvs1KrawczykPost ins obs :=
  CodeImage.exists_returns_of_spec (slvs1Krawczyk_arm64_spec scrLen outLen) hdom

/-- End-to-end AAPCS64 Arm64 machine-code soundness for `SLVS1_OK_RESIDUAL` over `CReal`. -/
theorem slvs1Krawczyk_arm64_residual_sound (scrLen : Nat) (outLen : Nat := 48)
    (inBs : List UInt8) (obs : NativeObs)
    (hdom : slvs1KrawczykDom scrLen outLen #[inBs] = true)
    (hret : slvs1KrawczykImg.image.Returns byteSem "slvs1_check_krawczyk_iv64"
      (slvs1KrawczykAbi scrLen outLen) #[inBs] obs)
    (hrc : obs.rc = slvs1OkResidual) :
    ∃ (P : Slvs1Problem) (out : Slvs1CertOut) (outBs : List UInt8),
      obs.outs = #[outBs] ∧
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
  have hpost := CodeImage.post_of_returns (slvs1Krawczyk_arm64_spec scrLen outLen) hdom hret
  obtain ⟨outBs, houts, hwit⟩ := hpost (by simp)
  rw [hrc] at hwit
  obtain ⟨P, out, hIn, hOut, hSt, hEps, hUniv⟩ := slvs1CheckBytesWitness_residual_sound hwit
  exact ⟨P, out, outBs, houts, hIn, hOut, hSt, hEps, hUniv⟩

/-- **Crown-Jewel End-to-End AAPCS64 Arm64 `byteSem` Krawczyk & High-`m` `#certifyBox` Soundness**:
Whenever the compiled 33-function Arm64 `CodeImage` returns `SLVS1_OK_KRAWCZYK`, certifies over
`Flint.Ref.CReal` for EVERY parameter realization `p ∈ [P]` simultaneously: residual bound,
unique exact root `y_exact ∈ [Y]`, uniform nonsingularity of `J_y(y, p)`, exact
`DOF = P.nVars - P.mEqs`, and strict GD&T guard positivity `g_j(y, p) > 0`! -/
theorem slvs1Krawczyk_arm64_krawczyk_sound (scrLen : Nat) (outLen : Nat := 48)
    (inBs : List UInt8) (obs : NativeObs)
    (hdom : slvs1KrawczykDom scrLen outLen #[inBs] = true)
    (hret : slvs1KrawczykImg.image.Returns byteSem "slvs1_check_krawczyk_iv64"
      (slvs1KrawczykAbi scrLen outLen) #[inBs] obs)
    (hrc : obs.rc = slvs1OkKrawczyk) :
    ∃ (P : Slvs1Problem) (out : Slvs1CertOut) (outBs : List UInt8),
      obs.outs = #[outBs] ∧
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
  have hpost := CodeImage.post_of_returns (slvs1Krawczyk_arm64_spec scrLen outLen) hdom hret
  obtain ⟨outBs, houts, hwit⟩ := hpost (by simp)
  rw [hrc] at hwit
  obtain ⟨P, out, hIn, hOut, hSt, hDof, hEps, hKap, hUniv⟩ :=
    slvs1CheckBytesWitness_krawczyk_sound hwit
  exact ⟨P, out, outBs, houts, hIn, hOut, hSt, hDof, hEps, hKap, hUniv⟩

end

#assert_std3 slvs1Krawczyk_arm64_spec
#assert_std3 slvs1Krawczyk_arm64_total_returns
#assert_std3 slvs1Krawczyk_arm64_residual_sound
#assert_std3 slvs1Krawczyk_arm64_krawczyk_sound

end LeanQbe.T.Examples.NumOpt.Arm64.NativeSlvs1KrawczykSoundness
