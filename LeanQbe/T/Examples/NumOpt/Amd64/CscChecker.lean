/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Examples.NumOpt.Amd64.CscCheckerImg
public import LeanQbe.T.Examples.NumOpt.Proc.Csc
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import Init.Grind
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free x86-64 `byteSem` Realization of `bwenCscCheckerUnit` (`33` fns)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- `bwenCscCheckerReal : Realization byteSem bwenCscCheckerUnit` (`@[native_realization]`,
  auto-discovered by `LeanQbe.Attest.runExec` under `Tier1.Host.X64`).
- `bwenCscCheckerX64_spec` / `bwenCscCheckerOutX64_spec`: closed host-free x86-64 `CodeImage.Spec`
  under `byteSem`.
- `bwenCscCheckerX64_total_returns` / `bwenCscCheckerOutX64_total_returns`: total halting under
  `byteSem` via `Realization.exists_returns`.
- `bwenCscCheckerX64_duality_sound`: closed x86-64 machine-code Tier-1 + Tier-2 weak-duality
  optimality gap & dual-sphere soundness directly on `BWN2` sparse CSC buffers!
- `bwenCscCheckerX64_archimedean_opt` / `bwenCscCheckerX64_primal_dist_sq_le`: direct x86-64
  `byteSem` → `[ArchimedeanField R]` optimality and sharp strong-convexity primal distance!
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Amd64.CscChecker

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.NumOpt.Amd64.Csc
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.GrindCheckers.Common

public theorem bwenCscCheckerImg_ok : ImageOk bwenCscCheckerImg ["bwen_csc_check_bytes"] :=
  ImageOk.of_checkValidNat bwenCscCheckerImg.valid

/-- Closed host-free x86-64 `byteSem` realization of `bwenCscCheckerUnit` (`33` fns, `abiClean`,
`<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def bwenCscCheckerReal :
    Realization byteSem bwenCscCheckerUnit :=
  realizeLinked_inlinePlan bwenCscCheckerUnit cscInlPlan bwenCscCheckerCert (by decide)
    bwenCscCheckerImg ["bwen_csc_check_bytes"] bwenCscCheckerImg_ok
    bwenCscCheckerImg.hostOf bwenCscCheckerImg.loaded
    bwenCscChecker_abiClean bwenCscChecker_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for zero-copyback
`bwen_csc_check_bytes`. -/
public theorem bwenCscCheckerX64_spec (workLen : Nat) :
    bwenCscCheckerImg.Spec byteSem (bwenCscCheckerDom workLen) "bwen_csc_check_bytes"
      (bwenCscCheckerAbi workLen) bwenCscCheckerPost :=
  bwenCscCheckerReal.lift List.mem_cons_self (bwenCscChecker_callSpec workLen)

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for header-readback
`bwen_csc_check_bytes`. -/
public theorem bwenCscCheckerOutX64_spec (workLen : Nat) (outLen : Nat := 64)
    (hout : outLen ≤ workLen := by omega) :
    bwenCscCheckerImg.Spec byteSem (bwenCscCheckerOutDom workLen outLen) "bwen_csc_check_bytes"
      (bwenCscCheckerOutAbi workLen outLen) (bwenCscCheckerOutPost outLen) :=
  bwenCscCheckerReal.lift List.mem_cons_self (bwenCscCheckerOut_callSpec workLen outLen hout)

/-- **Total Termination (`<= std3`):** On every admitted `BWN2` input, `bwenCscCheckerImg`
terminates under x86-64 `byteSem` and satisfies `bwenCscCheckerPost`. -/
public theorem bwenCscCheckerX64_total_returns (workLen : Nat) {ins : NativeInputs}
    (hdom : bwenCscCheckerDom workLen ins = true) :
    ∃ obs, bwenCscCheckerImg.Returns byteSem "bwen_csc_check_bytes"
        (bwenCscCheckerAbi workLen) ins obs ∧
      (bwenCscCheckerProc workLen).Returns ins obs ∧ bwenCscCheckerPost ins obs :=
  bwenCscCheckerReal.exists_returns (P := bwenCscCheckerProc workLen) List.mem_cons_self hdom

/-- **Total Termination (Header-Readback, `<= std3`):** -/
public theorem bwenCscCheckerOutX64_total_returns (workLen : Nat) (outLen : Nat := 64)
    (hout : outLen ≤ workLen := by omega) {ins : NativeInputs}
    (hdom : bwenCscCheckerOutDom workLen outLen ins = true) :
    ∃ obs, bwenCscCheckerImg.Returns byteSem "bwen_csc_check_bytes"
        (bwenCscCheckerOutAbi workLen outLen) ins obs ∧
      (bwenCscCheckerOutProc workLen outLen hout).Returns ins obs ∧
      bwenCscCheckerOutPost outLen ins obs :=
  bwenCscCheckerReal.exists_returns (P := bwenCscCheckerOutProc workLen outLen hout)
    List.mem_cons_self hdom

/-- **Closed x86-64 Machine-Code `BWN2` Sparse CSC Duality Soundness (`<= std3`):**
Whenever `bwenCscCheckerImg` runs under `byteSem` on an admitted `(prob_bwn2, cert)` input and
returns `obs.rc = 1#64`, the decoded primal vector `β` satisfies both Tier-2 unified weak-duality
optimality (`≤ ci.tol`) and Tier-1 `BwenProblem` optimality + dual-sphere certification! -/
public theorem bwenCscCheckerX64_duality_sound {workLen : Nat} {ins : NativeInputs}
    {obs : NativeObs} {pws cws : List (BitVec 64)} {P : UnifiedProb} {ci : CertInput}
    (hdom : bwenCscCheckerDom workLen ins = true)
    (hret : bwenCscCheckerImg.Returns byteSem "bwen_csc_check_bytes"
      (bwenCscCheckerAbi workLen) ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeBwn2ProbWords pws = some P)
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
  bwen_csc_checker_duality_sound
    (bwenCscCheckerReal.returns (P := bwenCscCheckerProc workLen) List.mem_cons_self hdom hret)
    hrc hi hpBytes hdecP hcBytes hdecC

/-- **Closed x86-64 `byteSem` `BWN2` Sparse CSC → `[ArchimedeanField R]` Optimality
(`<= std3`):** -/
public theorem bwenCscCheckerX64_archimedean_opt {R : Type u} [ArchimedeanField R]
    {workLen : Nat} {ins : NativeInputs} {obs : NativeObs}
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {ci : CertInput}
    (hdom : bwenCscCheckerDom workLen ins = true)
    (hret : bwenCscCheckerImg.Returns byteSem "bwen_csc_check_bytes"
      (bwenCscCheckerAbi workLen) ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeBwn2ProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) (hdecC : decodeCertWords P.n P.p cws = some ci) :
    let βR : Fin P.p → R := fun j => ofRat (f64ValRat (ci.betaBits.getD j.val 0#64))
    ∃ sβ : Fin P.effNg → Rat,
      P.BoxFeasR βR ∧ P.NormBoundsR βR (fun g => ofRat (sβ g)) ∧
      ∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R), P.BoxFeasR β' → P.NormBoundsR β' s' →
        P.objR βR (fun g => ofRat (sβ g)) - P.objR β' s' ≤ ofRat ci.tol := by
  obtain ⟨⟨sβ, hβ, hsβ, hgap⟩, _⟩ :=
    bwenCscCheckerX64_duality_sound hdom hret hrc hi hpBytes hdecP hcBytes hdecC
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

/-- **Closed x86-64 `byteSem` `BWN2` Sparse CSC → `[ArchimedeanField R]` Sharp Primal Distance
(`ρMin * ‖β - β*‖₂² ≤ 2 * tol`, `<= std3`):** -/
public theorem bwenCscCheckerX64_primal_dist_sq_le {R : Type u} [ArchimedeanField R]
    {workLen : Nat} {ins : NativeInputs} {obs : NativeObs}
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {ci : CertInput} {ρMin : Rat}
    (hdom : bwenCscCheckerDom workLen ins = true)
    (hret : bwenCscCheckerImg.Returns byteSem "bwen_csc_check_bytes"
      (bwenCscCheckerAbi workLen) ins obs)
    (hrc : obs.rc = 1#64) (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeBwn2ProbWords pws = some P)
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
    bwenCscCheckerX64_duality_sound hdom hret hrc hi hpBytes hdecP hcBytes hdecC
  exact P.primal_dist_sq_le_of_rat_opt hβ hsβ hgap hStar hsStar hmin hρPos hρ

#assert_std3 bwenCscCheckerReal
#assert_std3 bwenCscCheckerX64_spec
#assert_std3 bwenCscCheckerOutX64_spec
#assert_std3 bwenCscCheckerX64_total_returns
#assert_std3 bwenCscCheckerOutX64_total_returns
#assert_std3 bwenCscCheckerX64_duality_sound
#assert_std3 bwenCscCheckerX64_archimedean_opt
#assert_std3 bwenCscCheckerX64_primal_dist_sq_le

end LeanQbe.T.Examples.NumOpt.Amd64.CscChecker
