/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Arm64.NativeSlvs2Krawczyk
public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckUnit
public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Bridge
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` `SLVS2` Transcendental Krawczyk & `#certifyBox` Soundness

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
1. `slvs2Krawczyk_arm64_spec`: lifts `slvs2Krawczyk_callSpec` through `slvs2KrawczykReal` to a
   closed host-free AAPCS64 Arm64 `slvs2KrawczykImg.image.Spec byteSem` theorem.
2. `slvs2Krawczyk_arm64_total_returns`: unconditional halting & postcondition satisfaction under
   AAPCS64 Arm64 `byteSem`.
3. `slvs2Krawczyk_arm64_residual_sound`: observed Arm64 `Returns byteSem` with
   `obs.rc = slvs1OkResidual` implies exact `CReal` residual bounds & strict guard feasibility for
   both 13-op `SLVS2` v2 and backward-compatible 9-op `SLVS1` v1 tapes.
4. `slvs2Krawczyk_arm64_krawczyk_sound`: observed Arm64 `Returns byteSem` with
   `obs.rc = slvs1OkKrawczyk` implies exact `CReal` universal parametric Krawczyk root existence
   & uniqueness, uniform nonsingularity of `J_y(y, p)`, exact `DOF = nVars - m`, and strict GD&T
   guard feasibility across the entire parameter box `[P]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Arm64.NativeSlvs2KrawczykSoundness

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open LeanQbe.T.Examples.NumOpt.Arm64.NativeSlvs2Krawczyk

public section

/-- Closed host-free AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `slvs2_check_krawczyk_iv64`. -/
theorem slvs2Krawczyk_arm64_spec (scrLen : Nat) (outLen : Nat := 48) :
    slvs2KrawczykImg.image.Spec byteSem (slvs2KrawczykDom scrLen outLen)
      "slvs2_check_krawczyk_iv64" (slvs2KrawczykAbi scrLen outLen) slvs2KrawczykPost :=
  slvs2KrawczykReal.lift (by decide) (slvs2Krawczyk_callSpec scrLen outLen)

/-- Total halting & witness postcondition under AAPCS64 Arm64 `byteSem`. -/
theorem slvs2Krawczyk_arm64_total_returns (scrLen : Nat) (outLen : Nat := 48)
    (ins : NativeInputs) (hdom : slvs2KrawczykDom scrLen outLen ins = true) :
    ∃ obs : NativeObs,
      slvs2KrawczykImg.image.Returns byteSem "slvs2_check_krawczyk_iv64"
        (slvs2KrawczykAbi scrLen outLen) ins obs ∧
      slvs2KrawczykPost ins obs :=
  CodeImage.exists_returns_of_spec (slvs2Krawczyk_arm64_spec scrLen outLen) hdom

/-- End-to-end AAPCS64 Arm64 machine-code soundness for `SLVS1_OK_RESIDUAL` over `CReal`. -/
theorem slvs2Krawczyk_arm64_residual_sound (scrLen : Nat) (outLen : Nat := 48)
    (inBs : List UInt8) (obs : NativeObs)
    (hdom : slvs2KrawczykDom scrLen outLen #[inBs] = true)
    (hret : slvs2KrawczykImg.image.Returns byteSem "slvs2_check_krawczyk_iv64"
      (slvs2KrawczykAbi scrLen outLen) #[inBs] obs)
    (hrc : obs.rc = slvs1OkResidual) :
    ∃ (P : Slvs2Problem) (out : Slvs1CertOut) (outBs : List UInt8),
      obs.outs = #[outBs] ∧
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
  have hpost := CodeImage.post_of_returns (slvs2Krawczyk_arm64_spec scrLen outLen) hdom hret
  obtain ⟨outBs, houts, hwit⟩ := hpost (by simp)
  rw [hrc] at hwit
  obtain ⟨P, out, hIn, hOut, hSt, hEps, hUniv⟩ := slvs2CheckBytesWitness_residual_sound hwit
  exact ⟨P, out, outBs, houts, hIn, hOut, hSt, hEps, hUniv⟩

/-- **Crown-Jewel End-to-End AAPCS64 Arm64 `byteSem` Transcendental Krawczyk & `#certifyBox`
Soundness**: Whenever the compiled 56-function Arm64 `CodeImage` returns `SLVS1_OK_KRAWCZYK`,
certifies over `Flint.Ref.CReal` for EVERY parameter realization `p ∈ [P]` simultaneously:
residual bound, unique exact root `y_exact ∈ [Y]`, uniform nonsingularity of `J_y(y, p)`, exact
`DOF = P.nVars - P.mEqs`, and strict GD&T guard positivity `g_j(y, p) > 0` across all 13 `SLVS2`
opcodes (including `SIN`, `COS`, `ASIN`, `ACOS`) and backward-compatible `SLVS1` v1! -/
theorem slvs2Krawczyk_arm64_krawczyk_sound (scrLen : Nat) (outLen : Nat := 48)
    (inBs : List UInt8) (obs : NativeObs)
    (hdom : slvs2KrawczykDom scrLen outLen #[inBs] = true)
    (hret : slvs2KrawczykImg.image.Returns byteSem "slvs2_check_krawczyk_iv64"
      (slvs2KrawczykAbi scrLen outLen) #[inBs] obs)
    (hrc : obs.rc = slvs1OkKrawczyk) :
    ∃ (P : Slvs2Problem) (hV : P.Valid) (out : Slvs1CertOut) (outBs : List UInt8),
      obs.outs = #[outBs] ∧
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
              fullDerivSlvs2Dag P.toSlvs2Dag (embedActive p P.freeIdx y) (P.eqRoots row) k) dx = b)
          ∧ (∃ kerMap : VecC (P.nVars - P.mEqs) → VecC P.nVars,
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
  have hpost := CodeImage.post_of_returns (slvs2Krawczyk_arm64_spec scrLen outLen) hdom hret
  obtain ⟨outBs, houts, hwit⟩ := hpost (by simp)
  rw [hrc] at hwit
  obtain ⟨P, hV, out, hIn, hOut, hSt, hDof, hEps, hKap, hUniv⟩ :=
    slvs2CheckBytesWitness_krawczyk_sound hwit
  exact ⟨P, hV, out, outBs, houts, hIn, hOut, hSt, hDof, hEps, hKap, hUniv⟩

end

#assert_std3 slvs2Krawczyk_arm64_spec
#assert_std3 slvs2Krawczyk_arm64_total_returns
#assert_std3 slvs2Krawczyk_arm64_residual_sound
#assert_std3 slvs2Krawczyk_arm64_krawczyk_sound

end LeanQbe.T.Examples.NumOpt.Arm64.NativeSlvs2KrawczykSoundness
