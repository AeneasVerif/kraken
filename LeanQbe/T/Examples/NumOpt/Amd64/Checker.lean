/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Examples.NumOpt.Amd64.CheckerImg
public import LeanQbe.T.Examples.NumOpt.Proc.Convex
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import Init.Grind
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free x86-64 `byteSem` Realization of `bwenCheckerUnit` (`39` fns)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- `bwenCheckerReal : Realization byteSem bwenCheckerUnit` (`@[native_realization]`, auto-discovered
  by `LeanQbe.Attest.runExec` under `Tier1.Host.X64`).
- `bwenCheckerX64_spec` / `bwenCheckerOutX64_spec`: closed host-free x86-64 `CodeImage.Spec`
  under `byteSem`.
- `bwenCheckerX64_total_returns` / `bwenCheckerOutX64_total_returns`: total halting under
  `byteSem` via `Realization.exists_returns`.
- `bwenCheckerX64_duality_sound` / `bwenCheckerX64_unified_dual_sphere`: Tier-1 + Tier-2
  optimality gap and unconditional `UnifiedProb` dual sphere (`BWEN`, `ELITIST_L12`, `GROUP_SGL`).
- `bwenCheckerX64_archimedean_opt` / `bwenCheckerX64_primal_dist_sq_le`: direct x86-64 `byteSem`
  to any `[ArchimedeanField R]` (`ℝ`, `CReal`, `ℚ`) optimality and sharp strong-convexity primal
  distance `ρMin * ‖β - β*‖₂² ≤ 2 * tol`!
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Amd64.Checker

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.NumOpt.Amd64.Convex
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.GrindCheckers.Common

public theorem bwenCheckerImg_ok : ImageOk bwenCheckerImg ["bwen_check_bytes"] :=
  ImageOk.of_checkValidNat bwenCheckerImg.valid

/-- Closed host-free x86-64 `byteSem` realization of `bwenCheckerUnit` (`39` fns, `abiClean`,
`<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def bwenCheckerReal :
    Realization byteSem bwenCheckerUnit :=
  realizeLinked_inlinePlan bwenCheckerUnit numOptInlPlan bwenCheckerCert (by decide)
    bwenCheckerImg ["bwen_check_bytes"] bwenCheckerImg_ok
    bwenCheckerImg.hostOf bwenCheckerImg.loaded bwenChecker_abiClean bwenChecker_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for zero-copyback `bwen_check_bytes`. -/
public theorem bwenCheckerX64_spec (workLen : Nat) :
    bwenCheckerImg.Spec byteSem (bwenCheckerDom workLen) "bwen_check_bytes"
      (bwenCheckerAbi workLen) bwenCheckerPost :=
  bwenCheckerReal.lift List.mem_cons_self (bwenChecker_callSpec workLen)

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for header-readback `bwen_check_bytes`. -/
public theorem bwenCheckerOutX64_spec (workLen : Nat) (outLen : Nat := 64)
    (hout : outLen ≤ workLen := by omega) :
    bwenCheckerImg.Spec byteSem (bwenCheckerOutDom workLen outLen) "bwen_check_bytes"
      (bwenCheckerOutAbi workLen outLen) (bwenCheckerOutPost outLen) :=
  bwenCheckerReal.lift List.mem_cons_self (bwenCheckerOut_callSpec workLen outLen hout)

/-- **Total Termination (`<= std3`):** On every admitted input, `bwenCheckerImg` terminates under
x86-64 `byteSem` and satisfies `bwenCheckerPost`. -/
public theorem bwenCheckerX64_total_returns (workLen : Nat) {ins : NativeInputs}
    (hdom : bwenCheckerDom workLen ins = true) :
    ∃ obs, bwenCheckerImg.Returns byteSem "bwen_check_bytes" (bwenCheckerAbi workLen) ins obs ∧
      (bwenCheckerProc workLen).Returns ins obs ∧ bwenCheckerPost ins obs :=
  bwenCheckerReal.exists_returns (P := bwenCheckerProc workLen) List.mem_cons_self hdom

/-- **Total Termination (Header-Readback, `<= std3`):** On every admitted input, `bwenCheckerImg`
terminates under x86-64 `byteSem` and satisfies `bwenCheckerOutPost outLen`. -/
public theorem bwenCheckerOutX64_total_returns (workLen : Nat) (outLen : Nat := 64)
    (hout : outLen ≤ workLen := by omega) {ins : NativeInputs}
    (hdom : bwenCheckerOutDom workLen outLen ins = true) :
    ∃ obs, bwenCheckerImg.Returns byteSem "bwen_check_bytes"
        (bwenCheckerOutAbi workLen outLen) ins obs ∧
      (bwenCheckerOutProc workLen outLen hout).Returns ins obs ∧
      bwenCheckerOutPost outLen ins obs :=
  bwenCheckerReal.exists_returns (P := bwenCheckerOutProc workLen outLen hout)
    List.mem_cons_self hdom

/-- **Closed x86-64 Machine-Code `BWN1` Duality Soundness (`<= std3`):** -/
public theorem bwenCheckerX64_duality_sound {workLen : Nat} {ins : NativeInputs}
    {obs : NativeObs} {pws cws : List (BitVec 64)} {P : UnifiedProb} {ci : CertInput}
    (hdom : bwenCheckerDom workLen ins = true)
    (hret : bwenCheckerImg.Returns byteSem "bwen_check_bytes" (bwenCheckerAbi workLen) ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) (hdecC : decodeCertWords P.n P.p cws = some ci) :
    let β : RVec P.p := fun j => f64ValRat (ci.betaBits.getD j.val 0#64)
    (∃ sβ : Fin P.effNg → Rat, P.BoxFeas β ∧ P.NormBounds β sβ ∧
      ∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
        P.unifiedObj β sβ - P.unifiedObj β' s' ≤ ci.tol) ∧
    (∀ (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (_hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0),
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      ∃ θ : RVec P.n, B.BoxFeas β ∧
        (∀ β' : RVec P.p, B.BoxFeas β' → B.obj β - B.obj β' ≤ ci.tol) ∧
        (∀ βstar : RVec P.p, B.BoxFeas βstar → (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) →
          normSq (vecSub (B.res βstar) θ) ≤ 2 * ci.tol)) :=
  bwen_checker_duality_sound
    (bwenCheckerReal.returns (P := bwenCheckerProc workLen) List.mem_cons_self hdom hret)
    hrc hi hpBytes hdecP hcBytes hdecC

/-- **Closed x86-64 Unconditional `UnifiedProb` Universal Dual Sphere (`BWEN` + `ELITIST_L12` +
`GROUP_SGL`, `<= std3`):** -/
public theorem bwenCheckerX64_unified_dual_sphere {workLen : Nat} {ins : NativeInputs}
    {obs : NativeObs} {pws cws : List (BitVec 64)} {P : UnifiedProb} {ci : CertInput}
    (hdom : bwenCheckerDom workLen ins = true)
    (hret : bwenCheckerImg.Returns byteSem "bwen_check_bytes" (bwenCheckerAbi workLen) ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) (hdecC : decodeCertWords P.n P.p cws = some ci) :
    let β : RVec P.p := fun j => f64ValRat (ci.betaBits.getD j.val 0#64)
    ∃ (sβ : Fin P.effNg → Rat) (θ : RVec P.n),
      P.BoxFeas β ∧ P.NormBounds β sβ ∧
      (∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
        P.unifiedObj β sβ - P.unifiedObj β' s' ≤ ci.tol) ∧
      (∀ (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
        P.BoxFeas βstar → P.NormBounds βstar sStar →
        (∀ γ sγ, P.BoxFeas γ → P.NormBounds γ sγ → P.unifiedObj βstar sStar ≤ P.unifiedObj γ sγ) →
        normSq (vecSub (P.res βstar) θ) ≤ 2 * ci.tol) :=
  bwen_checker_unified_dual_sphere
    (bwenCheckerReal.returns (P := bwenCheckerProc workLen) List.mem_cons_self hdom hret)
    hrc hi hpBytes hdecP hcBytes hdecC

/-- **Closed x86-64 `byteSem` → `[ArchimedeanField R]` Unified Optimality (`<= std3`):**
Directly lifts `bwenCheckerImg` x86-64 acceptance (`rc = 1#64`) from `ℚ^p` to **any**
`[ArchimedeanField R]` (Mathlib `ℝ`, constructive `CReal`, or `ℚ`) across all 3 block kinds
(`BWEN`, `ELITIST_L12`, `GROUP_SGL`) and arbitrary box bounds! -/
public theorem bwenCheckerX64_archimedean_opt {R : Type u} [ArchimedeanField R]
    {workLen : Nat} {ins : NativeInputs} {obs : NativeObs}
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {ci : CertInput}
    (hdom : bwenCheckerDom workLen ins = true)
    (hret : bwenCheckerImg.Returns byteSem "bwen_check_bytes" (bwenCheckerAbi workLen) ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) (hdecC : decodeCertWords P.n P.p cws = some ci) :
    let βR : Fin P.p → R := fun j => ofRat (f64ValRat (ci.betaBits.getD j.val 0#64))
    ∃ sβ : Fin P.effNg → Rat,
      P.BoxFeasR βR ∧ P.NormBoundsR βR (fun g => ofRat (sβ g)) ∧
      ∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R), P.BoxFeasR β' → P.NormBoundsR β' s' →
        P.objR βR (fun g => ofRat (sβ g)) - P.objR β' s' ≤ ofRat ci.tol := by
  obtain ⟨⟨sβ, hβ, hsβ, hgap⟩, _⟩ :=
    bwenCheckerX64_duality_sound hdom hret hrc hi hpBytes hdecP hcBytes hdecC
  let β : RVec P.p := fun j => f64ValRat (ci.betaBits.getD j.val 0#64)
  refine ⟨sβ, (P.boxFeasR_ofRat_iff β).mpr hβ, (P.normBoundsR_ofRat_iff β sβ).mpr hsβ,
    fun β' s' hβ' hs' => ?_⟩
  have hlift := P.lift_rat_opt_to_archimedean (R := R) (bound := P.unifiedObj β sβ - ci.tol)
    (fun γ sγ hγ hsγ => by have := hgap γ sγ hγ hsγ; grind) β' s' hβ' hs'
  rw [ofRat_sub, ← P.objR_ofRat] at hlift
  have h1 := add_le_add_right hlift (ofRat (R := R) ci.tol)
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  have h2 := add_le_add_right h1 (-P.objR β' s')
  rw [← sub_eq_add_neg, add_comm (P.objR β' s'), add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

/-- **Closed x86-64 `byteSem` → `[ArchimedeanField R]` Sharp Strong-Convexity Primal Distance
(`ρMin * ‖β - β*‖₂² ≤ 2 * tol`, `<= std3`):** -/
public theorem bwenCheckerX64_primal_dist_sq_le {R : Type u} [ArchimedeanField R]
    {workLen : Nat} {ins : NativeInputs} {obs : NativeObs}
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {ci : CertInput} {ρMin : Rat}
    (hdom : bwenCheckerDom workLen ins = true)
    (hret : bwenCheckerImg.Returns byteSem "bwen_check_bytes" (bwenCheckerAbi workLen) ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) (hdecC : decodeCertWords P.n P.p cws = some ci)
    (hρPos : 0 < ρMin) (hρ : ∀ j : Fin P.p, ρMin ≤ P.rho j)
    {βStar : Fin P.p → R} {sStar : Fin P.effNg → R}
    (hStar : P.BoxFeasR βStar) (hsStar : P.NormBoundsR βStar sStar)
    (hmin : ∀ (z : Fin P.p → R) (s : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z s → P.objR βStar sStar ≤ P.objR z s) :
    let βR : Fin P.p → R := fun j => ofRat (f64ValRat (ci.betaBits.getD j.val 0#64))
    ofRat (R := R) ρMin * normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * ci.tol) ∧
    normSqR (fun j => βR j - βStar j) ≤ ofRat (2 * ci.tol / ρMin) := by
  obtain ⟨⟨sβ, hβ, hsβ, hgap⟩, _⟩ :=
    bwenCheckerX64_duality_sound hdom hret hrc hi hpBytes hdecP hcBytes hdecC
  exact P.primal_dist_sq_le_of_rat_opt hβ hsβ hgap hStar hsStar hmin hρPos hρ

/-- **Closed x86-64 `byteSem` → `[ArchimedeanField R]` Gap-Safe `screen[p]` Soundness
(`<= std3`):** -/
public theorem bwenCheckerX64_screen_archimedean {R : Type u} [ArchimedeanField R]
    {workLen : Nat} {ins : NativeInputs} {obs : NativeObs}
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {ci : CertInput}
    (hdom : bwenCheckerDom workLen ins = true)
    (hret : bwenCheckerImg.Returns byteSem "bwen_check_bytes" (bwenCheckerAbi workLen) ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) (hdecC : decodeCertWords P.n P.p cws = some ci)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0) :
    ∃ θ : RVec P.n,
      ∀ (rad : Rat) (scrBs : List (BitVec 8)),
        0 ≤ rad → 2 * ci.tol ≤ ratSq rad → ScreenFlagCert P θ rad scrBs →
        ∀ (βstar : Fin P.p → R) (sStar : Fin P.effNg → R),
          P.BoxFeasR βstar → P.NormBoundsR βstar sStar →
          (∀ γ sγ, P.BoxFeasR γ → P.NormBoundsR γ sγ → P.objR βstar sStar ≤ P.objR γ sγ) →
          ∀ j : Fin P.p,
            (scrBs.getD j.val 0#8 = 1#8 → βstar j = 0) ∧
            (scrBs.getD j.val 0#8 = 2#8 → ∃ l : Rat, P.lo j = some l ∧ βstar j = ofRat l) ∧
            (scrBs.getD j.val 0#8 = 3#8 → ∃ h : Rat, P.hi j = some h ∧ βstar j = ofRat h) :=
  bwen_checker_screen_archimedean
    (bwenCheckerReal.returns (P := bwenCheckerProc workLen) List.mem_cons_self hdom hret)
    hrc hi hpBytes hdecP hcBytes hdecC hbwen

/-- **Closed x86-64 `byteSem` Rational Gap-Safe `screen[p]` Soundness (`<= std3`):** -/
public theorem bwenCheckerX64_screen_sound {workLen : Nat} {ins : NativeInputs} {obs : NativeObs}
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {ci : CertInput}
    (hdom : bwenCheckerDom workLen ins = true)
    (hret : bwenCheckerImg.Returns byteSem "bwen_check_bytes" (bwenCheckerAbi workLen) ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) (hdecC : decodeCertWords P.n P.p cws = some ci)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0) :
    ∃ θ : RVec P.n,
      ∀ (rad : Rat) (scrBs : List (BitVec 8)),
        0 ≤ rad → 2 * ci.tol ≤ ratSq rad → ScreenFlagCert P θ rad scrBs →
        ∀ (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
          P.BoxFeas βstar → P.NormBounds βstar sStar →
          (∀ γ sγ, P.BoxFeas γ → P.NormBounds γ sγ → P.unifiedObj βstar sStar ≤ P.unifiedObj γ sγ) →
          ∀ j : Fin P.p,
            (scrBs.getD j.val 0#8 = 1#8 → βstar j = 0) ∧
            (scrBs.getD j.val 0#8 = 2#8 → ∃ l : Rat, P.lo j = some l ∧ βstar j = l) ∧
            (scrBs.getD j.val 0#8 = 3#8 → ∃ h : Rat, P.hi j = some h ∧ βstar j = h) :=
  bwen_checker_screen_sound
    (bwenCheckerReal.returns (P := bwenCheckerProc workLen) List.mem_cons_self hdom hret)
    hrc hi hpBytes hdecP hcBytes hdecC hbwen

#assert_std3 bwenCheckerReal
#assert_std3 bwenCheckerX64_spec
#assert_std3 bwenCheckerOutX64_spec
#assert_std3 bwenCheckerX64_total_returns
#assert_std3 bwenCheckerOutX64_total_returns
#assert_std3 bwenCheckerX64_duality_sound
#assert_std3 bwenCheckerX64_unified_dual_sphere
#assert_std3 bwenCheckerX64_archimedean_opt
#assert_std3 bwenCheckerX64_primal_dist_sq_le
#assert_std3 bwenCheckerX64_screen_archimedean
#assert_std3 bwenCheckerX64_screen_sound

end LeanQbe.T.Examples.NumOpt.Amd64.Checker
