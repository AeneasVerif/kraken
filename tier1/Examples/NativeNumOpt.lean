/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proc
public import LeanQbe.T.Examples.GrindCheckers.Common.Wire64
public import LeanQbeAttest
public import Tier1.Host.None
public import Tier1.PostKit
public import Bench.NumOpt.Cases
import LeanQbe.T.FlatLemmas
import Init.Grind
public meta import Lean
public meta import LeanQbeAttest
public meta import LeanQbe.T.Native.InterpCodec
public meta import LeanQbe.T.Examples.NumOpt.Proc
public meta import LeanQbe.T.Examples.NumOpt.Src.Convex.Checker
public meta import LeanQbe.T.Examples.NumOpt.Src.Convex.VerifiedSolver
public meta import Tier1.Host.None
public meta import Tier1.PostKit
public meta import Bench.NumOpt.Cases

/-!
# End-to-End Mechanism-Agnostic Verified NumOpt Showcase (`Examples.NativeNumOpt`)

Arch-free verified numeric optimization tactics (`native_bwen_check`, `native_bwen_vsolv`,
`native_bwen_vsolv_opt`, `native_bwen_solve_check`), audit helper (`auditNumOptDemo`), and
`Tier1.Host.None` (`.interp` fallback) showcase theorems covering:
- Tier-1 LASSO certified via `bwenCheckerProc` (2-stage `probeExec` + zero-copyback `runExec`).
- Tier-1 Box-Asymmetric Elastic Net solved & certified via `bwenVerifiedSolverProc`.
- Tier-2 Elitist `L_{1,2}` LASSO certified via `bwenCheckerProc`.
- Tier-2 Sparse-Group LASSO solved & certified via `bwenVerifiedSolverProc`.
- **Adversarial warm-start rollback**: poisoned `NaN`/`±1e200`/box-violating `beta_prop` (both
  `warm_start = 1u` and `warm_start = 2u`) safely rejected via `P_hi <= P_lo` and recovered to
  certified `gap_hi ≤ tol`.
- Three hostile rejection tests (`box-infeasible`, `gap > tol`, `corrupt BWN1 magic`, `0` obs
  axioms, `<= std3`).

Native x86-64 W^X JIT showcases live in `Examples.NativeNumOptX64`.
-/

set_option autoImplicit false

namespace NumOptDemo

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.GrindCheckers.Common
open Bench.NumOpt

/-! ## 1. Pre-Encoded `InterpRealization`s (Checked Once by Kernel) -/

elab "bwen_checker_flat_nat%" : term =>
  return Lean.mkRawNatLit
    (encodeModuleToNat LeanQbe.T.Examples.NumOpt.Src.Checker.bwenCheckerMod)

set_option maxRecDepth 200000 in
public theorem bwenCheckerFlatNat_eq :
    bwen_checker_flat_nat% = encodeModuleToNat bwenCheckerUnit.mod := by
  t_kernel_rfl

/-- Pre-reduced `InterpRealization` for `bwenCheckerUnit` (`39` fns, checked once by kernel). -/
@[expose, interp_realization] public noncomputable def bwenCheckerInterpRealLit :
    InterpRealization bwenCheckerUnit :=
  .ofEncodedNat bwenCheckerUnit bwen_checker_flat_nat% rfl bwenCheckerFlatNat_eq

elab "bwen_vsolv_flat_nat%" : term =>
  return Lean.mkRawNatLit
    (encodeModuleToNat LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver.bwenVerifiedSolverMod)

set_option maxRecDepth 200000 in
public theorem bwenVerifiedSolverFlatNat_eq :
    bwen_vsolv_flat_nat% = encodeModuleToNat bwenVerifiedSolverUnit.mod := by
  t_kernel_rfl

/-- Pre-reduced `InterpRealization` for `bwenVerifiedSolverUnit` (`58` fns, checked once). -/
@[expose, interp_realization] public noncomputable def bwenVerifiedSolverInterpRealLit :
    InterpRealization bwenVerifiedSolverUnit :=
  .ofEncodedNat bwenVerifiedSolverUnit bwen_vsolv_flat_nat% rfl bwenVerifiedSolverFlatNat_eq

/-! ## 2. Semantic Optimality Predicates & `O(1)` Kernel Postcondition Bridges (`<= std3`) -/

@[expose] public section

/-- IEEE-754 `binary64` bit pattern for tolerance `1e-10`. -/
def tol1e10Bits : BitVec 64 := 0x3ddb7cdfd9d7bdbb#64

/-- Certified global optimality gap + Tier-1 universal dual sphere for a `BWN1` wire problem
`probSb` and certificate `certSb`, directly witnessing the exact rational `UnifiedProb` decoded
from `probSb` and `(β, tol)` decoded from `certSb`. -/
def BwenCheckerCertified (probSb certSb : SizedBytes) : Prop :=
  ∃ (pws cws : List (BitVec 64)) (P : UnifiedProb) (ci : CertInput),
    bytes64 pws = probSb.toList ∧
    decodeProbWords pws = some P ∧
    bytes64 cws = certSb.toList ∧
    decodeCertWords P.n P.p cws = some ci ∧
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
        (∀ βstar : RVec P.p, B.BoxFeas βstar →
          (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) →
          normSq (vecSub (B.res βstar) θ) ≤ 2 * ci.tol))

/-- Certified global optimality gap + universal dual sphere for a `BWN1` wire problem `probSb`,
certificate `certSb`, and concrete attested checker output header bytes `outSb` (`outSb[0..64)`),
binding `hdr` (`status = 1`, `errCode = 0`, `n = P.n`, `p = P.p`, `gap_hi ≤ ci.tol`) directly to
the attested output slab (matching `BwenVsolvOutCertified`). -/
def BwenCheckerOutCertified (probSb certSb outSb : SizedBytes) : Prop :=
  ∃ (pws cws ows : List (BitVec 64)) (P : UnifiedProb) (ci : CertInput) (hdr : OutHdr),
    bytes64 pws = probSb.toList ∧
    decodeProbWords pws = some P ∧
    bytes64 cws = certSb.toList ∧
    decodeCertWords P.n P.p cws = some ci ∧
    bytes64 ows = outSb.toList.take bwenOutHdrBytes ∧
    decodeOutHdr ows = some hdr ∧
    hdr.status = 1#64 ∧ hdr.errCode = bwenErrOk ∧
    hdr.n.toNat = P.n ∧ hdr.p.toNat = P.p ∧
    f64ValRat hdr.gap_hi ≤ ci.tol ∧
    let β : RVec P.p := fun j => f64ValRat (ci.betaBits.getD j.val 0#64)
    (∃ sβ : Fin P.effNg → Rat, P.BoxFeas β ∧ P.NormBounds β sβ ∧
      ∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
        P.unifiedObj β sβ - P.unifiedObj β' s' ≤ f64ValRat hdr.gap_hi) ∧
    (∀ (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (_hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0),
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      ∃ θ : RVec P.n, B.BoxFeas β ∧
        (∀ β' : RVec P.p, B.BoxFeas β' → B.obj β - B.obj β' ≤ f64ValRat hdr.gap_hi) ∧
        (∀ βstar : RVec P.p, B.BoxFeas βstar →
          (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) →
          normSq (vecSub (B.res βstar) θ) ≤ 2 * f64ValRat hdr.gap_hi))

/-- Certified global optimality gap + Tier-1 universal dual sphere for a `BWN1` wire problem
`probSb` solved & certified by `bwenVerifiedSolverProc` under config/warm-start `auxSb`, tying
the decoded output header `hdr` (`outSb[0..64)`) and finite solution vector `betaWs`
(`outSb[64..64+8*P.p)`) directly to the concrete attested output bytes `outSb`. -/
def BwenVsolvOutCertified (probSb auxSb outSb : SizedBytes) : Prop :=
  ∃ (pws aws ows betaWs : List (BitVec 64)) (P : UnifiedProb) (hdr : OutHdr),
    bytes64 pws = probSb.toList ∧
    decodeProbWords pws = some P ∧
    bytes64 aws = auxSb.toList ∧
    bytes64 ows = outSb.toList.take bwenOutHdrBytes ∧
    decodeOutHdr ows = some hdr ∧
    betaWs.length = P.p ∧
    bytes64 betaWs = (outSb.toList.drop bwenOutHdrBytes).take (8 * P.p) ∧
    (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
    f64ValRat hdr.gap_hi ≤ f64ValRat (vsolvEffTolBits aws) ∧
    let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    (∃ sβ : Fin P.effNg → Rat, P.BoxFeas β ∧ P.NormBounds β sβ ∧
      ∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
        P.unifiedObj β sβ - P.unifiedObj β' s' ≤ f64ValRat hdr.gap_hi) ∧
    (∀ (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (_hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0),
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      ∃ θ : RVec P.n, B.BoxFeas β ∧
        (∀ β' : RVec P.p, B.BoxFeas β' → B.obj β - B.obj β' ≤ f64ValRat hdr.gap_hi) ∧
        (∀ βstar : RVec P.p, B.BoxFeas βstar →
          (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) →
          normSq (vecSub (B.res βstar) θ) ≤ 2 * f64ValRat hdr.gap_hi))

/-- Certified global optimality gap + Tier-1 universal dual sphere for a `BWN1` wire problem
`probSb` solved & certified by `bwenVerifiedSolverProc` under config/warm-start `auxSb`,
witnessed by concrete attested output bytes `outSb` (`BwenVsolvOutCertified`). -/
def BwenVsolvCertified (probSb auxSb : SizedBytes) : Prop :=
  ∃ outSb : SizedBytes, BwenVsolvOutCertified probSb auxSb outSb

/-- Certified global optimality existence for `BWN1` problem `probSb` at tolerance `tolBits`:
`probSb` decodes to a valid `UnifiedProb` `P`, and there exists a box-feasible `β : RVec P.p`
with global optimality gap `≤ f64ValRat tolBits` (both Tier-2 `unifiedObj` and Tier-1
`BwenProblem` + universal dual sphere). -/
def BwenProbOptCertified (probSb : SizedBytes) (tolBits : BitVec 64) : Prop :=
  ∃ (pws : List (BitVec 64)) (P : UnifiedProb),
    bytes64 pws = probSb.toList ∧
    decodeProbWords pws = some P ∧
    ∃ β : RVec P.p,
      (∃ sβ : Fin P.effNg → Rat, P.BoxFeas β ∧ P.NormBounds β sβ ∧
        ∀ (β' : RVec P.p) (s' : Fin P.effNg → Rat), P.BoxFeas β' → P.NormBounds β' s' →
          P.unifiedObj β sβ - P.unifiedObj β' s' ≤ f64ValRat tolBits) ∧
      (∀ (loVal hiVal : RVec P.p)
        (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
        (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
        (_hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0),
        let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
        ∃ θ : RVec P.n, B.BoxFeas β ∧
          (∀ β' : RVec P.p, B.BoxFeas β' → B.obj β - B.obj β' ≤ f64ValRat tolBits) ∧
          (∀ βstar : RVec P.p, B.BoxFeas βstar →
            (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) →
            normSq (vecSub (B.res βstar) θ) ≤ 2 * f64ValRat tolBits))

end

public theorem bytes64_inj {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) :
    xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

/-- `O(1)` kernel extraction of word `k` from a `SizedBytes` literal without unfolding bytes. -/
public theorem bytes64_word_toNat_eq_land {sb : SizedBytes} {ws : List (BitVec 64)}
    (h : bytes64 ws = sb.toList) {k : Nat} (hk : k < ws.length) :
    (ws.getD k 0#64).toNat = Nat.land (Nat.shiftRight sb.n (64 * k)) mask64 := by
  have hmod : sb.n % 2 ^ (64 * ws.length) = streamOf ws := by
    rw [sizedBytes_mod_limbsVal h, limbsVal_eq_streamOf]
  have hshrMod : Nat.shiftRight (sb.n % 2 ^ (64 * ws.length)) (64 * k) =
      Nat.shiftRight sb.n (64 * k) % 2 ^ (64 * (ws.length - k)) := by
    change (sb.n % 2 ^ (64 * ws.length)) >>> (64 * k) =
      (sb.n >>> (64 * k)) % 2 ^ (64 * (ws.length - k))
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      show 64 * ws.length = 64 * k + 64 * (ws.length - k) by omega, Nat.pow_add]
    have hb : 0 < 2 ^ (64 * k) := Nat.two_pow_pos _
    have hc : 0 < 2 ^ (64 * (ws.length - k)) := Nat.two_pow_pos _
    have hlt : sb.n % (2 ^ (64 * k) * 2 ^ (64 * (ws.length - k))) / 2 ^ (64 * k) <
        2 ^ (64 * (ws.length - k)) :=
      Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hb hc))
    have hdiv : sb.n / 2 ^ (64 * k) =
        2 ^ (64 * (ws.length - k)) * (sb.n / (2 ^ (64 * k) * 2 ^ (64 * (ws.length - k)))) +
        sb.n % (2 ^ (64 * k) * 2 ^ (64 * (ws.length - k))) / 2 ^ (64 * k) := by
      have hsplit := Nat.div_add_mod sb.n (2 ^ (64 * k) * 2 ^ (64 * (ws.length - k)))
      conv => lhs; rw [← hsplit]
      rw [Nat.mul_assoc, Nat.mul_add_div hb]
    rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hland := nat_mod_land_mask64 (s := Nat.shiftRight sb.n (64 * k))
    (rem := ws.length - k) (by omega)
  have hget := streamOf_getD_eq ws k hk
  have hgetD : ws.getD k 0#64 = ws[k]'hk := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  rw [hgetD, ← hget, ← hmod, hshrMod]
  exact hland

/-- `O(1)` kernel extraction of word `0` from a `SizedBytes` literal without unfolding bytes. -/
public theorem bytes64_word0_toNat_eq_land {sb : SizedBytes} {ws : List (BitVec 64)}
    (h : bytes64 ws = sb.toList) (hpos : 1 ≤ ws.length) :
    (ws.getD 0 0#64).toNat = Nat.land sb.n mask64 := by
  simpa [Nat.shiftRight] using bytes64_word_toNat_eq_land h (k := 0) (by omega)

private theorem decodeProbWords_p_eq {pws : List (BitVec 64)} {P : UnifiedProb}
    (hdec : decodeProbWords pws = some P) :
    3 < pws.length ∧ (pws.getD 3 0#64).toNat = P.p := by
  unfold decodeProbWords buildUnifiedProbFromValidated at hdec
  split at hdec
  · cases hdec
  · dsimp only at hdec
    split at hdec
    · rename_i hge _
      split at hdec
      · cases hdec; exact ⟨by omega, rfl⟩
      · cases hdec
    · cases hdec

public theorem bwenCheckerCertified_of_post {probSb certSb : SizedBytes}
    {outs : NativeOutputs}
    (hpost : bwenCheckerPost (sizedInputs #[probSb, certSb]) ⟨1#64, outs⟩) :
    BwenCheckerCertified probSb certSb := by
  obtain ⟨wb', pws, cws, ows, P, ci, hdr, hp, hdecP, hc, hdecC, _, _, _, _, _, _, hw⟩ :=
    hpost.2 rfl (by simp [sizedInputs])
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] at hp hc
  have htolEq : f64ValRat ci.tolBits = ci.tol := by
    simp +zetaHave only [decodeCertWords] at hdecC
    by_cases h1 : cws.length < 2
    · rw [ite_eq_left h1] at hdecC; cases hdecC
    · rw [ite_eq_right h1] at hdecC
      by_cases h2 : cws.length ≠
          2 + P.p + if ((cws.getD 1 0#64 &&& 1#64) != 0#64) = true then P.n else 0
      · rw [ite_eq_left h2] at hdecC; cases hdecC
      · rw [ite_eq_right h2] at hdecC
        by_cases h3 : f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64)
        · rw [dite_eq_left h3] at hdecC; cases hdecC; rfl
        · rw [dite_eq_right h3] at hdecC; cases hdecC
  refine ⟨pws, cws, P, ci, hp, hdecP, hc, hdecC, ?_, ?_⟩
  · obtain ⟨sβ, hβ, hsβ, hgap⟩ := hw.unified_opt_gap
    exact ⟨sβ, hβ, hsβ, fun β' s' hβ' hs' => by
      have ⟨h1, h2⟩ := hgap β' s' hβ' hs'; rw [htolEq] at h2; grind⟩
  · intro loVal hiVal hlo hhi hcurv hbwen
    obtain ⟨θ, hβ, hgap, hsph⟩ := hw.tier1_gap_and_sphere loVal hiVal hlo hhi hcurv hbwen
    have hgt : f64ValRat hdr.gap_hi ≤ ci.tol := by
      have := hw.2.2.2.2.2.2.2.1; rwa [htolEq] at this
    refine ⟨θ, hβ, fun β' hβ' => ?_, fun βstar hstar hmin => ?_⟩
    · have ⟨h1, h2⟩ := hgap β' hβ'; rw [htolEq] at h2; grind
    · have h1 := hsph βstar hstar hmin; grind

public theorem bwenCheckerOutCertified_of_post {outLen : Nat}
    {probSb certSb outSb : SizedBytes}
    (houtFit : bwenOutHdrBytes ≤ outLen)
    (hpost : bwenCheckerOutPost outLen
      (sizedInputs #[probSb, certSb]) ⟨1#64, sizedOutputs #[outSb]⟩) :
    BwenCheckerOutCertified probSb certSb outSb := by
  obtain ⟨outBs, wb', houts, houtEq, pws, cws, ows, P, ci, hdr, hp, hdecP, hc, hdecC,
    hows, hdecO, hstat, herr, hnEq, hpEq, hw⟩ :=
    hpost.2 rfl (by simp [sizedInputs])
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] at hp hc
  have houtBsEq : outBs = outSb.toList := by
    have h1 := congrArg (fun a => a[0]?.getD []) houts
    simpa [sizedOutputs] using h1.symm
  have htakeHdr : outSb.toList.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [← houtBsEq, houtEq, List.take_take, Nat.min_eq_left houtFit]
  have htolEq : f64ValRat ci.tolBits = ci.tol := by
    simp +zetaHave only [decodeCertWords] at hdecC
    by_cases h1 : cws.length < 2
    · rw [ite_eq_left h1] at hdecC; cases hdecC
    · rw [ite_eq_right h1] at hdecC
      by_cases h2 : cws.length ≠
          2 + P.p + if ((cws.getD 1 0#64 &&& 1#64) != 0#64) = true then P.n else 0
      · rw [ite_eq_left h2] at hdecC; cases hdecC
      · rw [ite_eq_right h2] at hdecC
        by_cases h3 : f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64)
        · rw [dite_eq_left h3] at hdecC; cases hdecC; rfl
        · rw [dite_eq_right h3] at hdecC; cases hdecC
  have hgapLe : f64ValRat hdr.gap_hi ≤ ci.tol := by
    have := hw.2.2.2.2.2.2.2.1; rwa [htolEq] at this
  refine ⟨pws, cws, ows, P, ci, hdr, hp, hdecP, hc, hdecC, htakeHdr ▸ hows, hdecO,
    hstat, herr, hnEq, hpEq, hgapLe, ?_, ?_⟩
  · obtain ⟨sβ, hβ, hsβ, hgap⟩ := hw.unified_opt_gap
    exact ⟨sβ, hβ, hsβ, fun β' s' hβ' hs' => (hgap β' s' hβ' hs').1⟩
  · intro loVal hiVal hlo hhi hcurv hbwen
    obtain ⟨θ, hβ, hgap, hsph⟩ := hw.tier1_gap_and_sphere loVal hiVal hlo hhi hcurv hbwen
    exact ⟨θ, hβ, fun β' hβ' => (hgap β' hβ').1, hsph⟩

public theorem bwenCheckerOutCertified_of_post_eq {outLen : Nat}
    {in0 in1 out0 probSb certSb outSb : SizedBytes}
    (h0 : in0 = probSb) (h1 : in1 = certSb) (ho : out0 = outSb)
    (houtFit : bwenOutHdrBytes ≤ outLen)
    (hpost : bwenCheckerOutPost outLen
      (sizedInputs #[in0, in1]) ⟨1#64, sizedOutputs #[out0]⟩) :
    BwenCheckerOutCertified probSb certSb outSb := by
  subst h0; subst h1; subst ho
  exact bwenCheckerOutCertified_of_post houtFit hpost

public theorem BwenCheckerOutCertified.to_checkerCertified {probSb certSb outSb : SizedBytes}
    (h : BwenCheckerOutCertified probSb certSb outSb) :
    BwenCheckerCertified probSb certSb := by
  obtain ⟨pws, cws, _, P, ci, hdr, hp, hdecP, hc, hdecC, _, _, _, _, _, _, hgapLe,
    ⟨sβ, hβ, hsβ, hU⟩, hT1⟩ := h
  refine ⟨pws, cws, P, ci, hp, hdecP, hc, hdecC,
    ⟨sβ, hβ, hsβ, fun β' s' hβ' hs' => Rat.le_trans (hU β' s' hβ' hs') hgapLe⟩,
    fun loVal hiVal hlo hhi hcurv hbwen => ?_⟩
  obtain ⟨θ, hβB, hgapB, hsphB⟩ := hT1 loVal hiVal hlo hhi hcurv hbwen
  refine ⟨θ, hβB, fun β' hβ' => Rat.le_trans (hgapB β' hβ') hgapLe, fun βstar hstar hmin => ?_⟩
  have h1 := hsphB βstar hstar hmin; grind

public theorem bwenCheckerCertified_of_post_eq
    {in0 in1 probSb certSb : SizedBytes} {outs : NativeOutputs}
    (h0 : in0 = probSb) (h1 : in1 = certSb)
    (hpost : bwenCheckerPost (sizedInputs #[in0, in1]) ⟨1#64, outs⟩) :
    BwenCheckerCertified probSb certSb := by
  subst h0; subst h1
  exact bwenCheckerCertified_of_post hpost

/-- Specialize `BwenCheckerCertified` to any externally decoded `(P, ci)` via `bytes64_inj`,
matching `bwen_checker_duality_sound`. -/
public theorem bwenCheckerCertified_elim {probSb certSb : SizedBytes}
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {ci : CertInput}
    (hcert : BwenCheckerCertified probSb certSb)
    (hpBytes : bytes64 pws = probSb.toList) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = certSb.toList) (hdecC : decodeCertWords P.n P.p cws = some ci) :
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
        (∀ βstar : RVec P.p, B.BoxFeas βstar →
          (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) →
          normSq (vecSub (B.res βstar) θ) ≤ 2 * ci.tol)) := by
  obtain ⟨pws', cws', P', ci', hp', hdecP', hc', hdecC', hU, hT1⟩ := hcert
  have hpEq : pws' = pws := bytes64_inj (hp'.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdecP'
  subst hdecP'
  have hcEq : cws' = cws := bytes64_inj (hc'.trans hcBytes.symm)
  rw [hcEq, hdecC, Option.some.injEq] at hdecC'
  subst hdecC'
  exact ⟨hU, hT1⟩

public theorem bwenVsolvOutCertified_of_post {outLen pNat : Nat}
    {probSb auxSb outSb : SizedBytes}
    (hpWord : Nat.land (Nat.shiftRight probSb.n 192) mask64 = pNat)
    (hfit : bwenOutHdrBytes + 8 * pNat ≤ outLen)
    (hpost : bwenVerifiedSolverPost outLen
      (sizedInputs #[probSb, auxSb]) ⟨1#64, sizedOutputs #[outSb]⟩) :
    BwenVsolvOutCertified probSb auxSb outSb := by
  obtain ⟨_, outBs, wb', houts, houtEq, hCert, _⟩ := hpost
  obtain ⟨pws, aws, ows, betaWs, P, hdr, hp, hdecP, ha, hows, hdecO,
    _, _, _, hbl, hbetaB, hw⟩ := hCert rfl (by simp [sizedInputs])
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] at hp ha
  have houtBsEq : outBs = outSb.toList := by
    have h1 := congrArg (fun a => a[0]?.getD []) houts
    simpa [sizedOutputs] using h1.symm
  have ⟨h3lt, hpEq⟩ := decodeProbWords_p_eq hdecP
  have hpLand : P.p = pNat :=
    hpEq.symm.trans ((bytes64_word_toNat_eq_land hp (k := 3) h3lt).trans hpWord)
  have houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen := by rw [hpLand]; exact hfit
  have htakeHdr : outSb.toList.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [← houtBsEq, houtEq, List.take_take, Nat.min_eq_left (by omega)]
  have htakeBeta : (outSb.toList.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [← houtBsEq, houtEq, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  refine ⟨pws, aws, ows, betaWs, P, hdr, hp, hdecP, ha, htakeHdr ▸ hows, hdecO, hbl,
    htakeBeta ▸ hbetaB, hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · obtain ⟨sβ, hβ, hsβ, hgap⟩ := hw.unified_opt_gap
    exact ⟨sβ, hβ, hsβ, fun β' s' hβ' hs' => (hgap β' s' hβ' hs').1⟩
  · intro loVal hiVal hlo hhi hcurv hbwen
    obtain ⟨θ, hβ, hgap, hsph⟩ := hw.tier1_gap_and_sphere loVal hiVal hlo hhi hcurv hbwen
    exact ⟨θ, hβ, fun β' hβ' => (hgap β' hβ').1, hsph⟩

public theorem bwenVsolvOutCertified_of_post_eq {outLen pNat : Nat}
    {in0 in1 probSb auxSb outSb : SizedBytes}
    (h0 : in0 = probSb) (h1 : in1 = auxSb)
    (hpWord : Nat.land (Nat.shiftRight probSb.n 192) mask64 = pNat)
    (hfit : bwenOutHdrBytes + 8 * pNat ≤ outLen)
    (hpost : bwenVerifiedSolverPost outLen
      (sizedInputs #[in0, in1]) ⟨1#64, sizedOutputs #[outSb]⟩) :
    BwenVsolvOutCertified probSb auxSb outSb := by
  subst h0; subst h1
  exact bwenVsolvOutCertified_of_post hpWord hfit hpost

public theorem bwenVsolvCertified_of_post {outLen pNat : Nat} {probSb auxSb outSb : SizedBytes}
    (hpWord : Nat.land (Nat.shiftRight probSb.n 192) mask64 = pNat)
    (hfit : bwenOutHdrBytes + 8 * pNat ≤ outLen)
    (hpost : bwenVerifiedSolverPost outLen
      (sizedInputs #[probSb, auxSb]) ⟨1#64, sizedOutputs #[outSb]⟩) :
    BwenVsolvCertified probSb auxSb :=
  ⟨outSb, bwenVsolvOutCertified_of_post hpWord hfit hpost⟩

public theorem bwenVsolvCertified_of_post_eq {outLen pNat : Nat}
    {in0 in1 probSb auxSb outSb : SizedBytes}
    (h0 : in0 = probSb) (h1 : in1 = auxSb)
    (hpWord : Nat.land (Nat.shiftRight probSb.n 192) mask64 = pNat)
    (hfit : bwenOutHdrBytes + 8 * pNat ≤ outLen)
    (hpost : bwenVerifiedSolverPost outLen
      (sizedInputs #[in0, in1]) ⟨1#64, sizedOutputs #[outSb]⟩) :
    BwenVsolvCertified probSb auxSb := by
  subst h0; subst h1
  exact bwenVsolvCertified_of_post hpWord hfit hpost

/-- `O(1)` kernel lift from `bwenCheckerPost` + word-0 tolerance match to `BwenProbOptCertified`. -/
public theorem bwenProbOptCertified_of_checker_post
    {in0 probSb certSb : SizedBytes} {tolBits : BitVec 64} {outs : NativeOutputs}
    (h0 : in0 = probSb)
    (htol : Nat.land certSb.n mask64 = tolBits.toNat)
    (hpost : bwenCheckerPost (sizedInputs #[in0, certSb]) ⟨1#64, outs⟩) :
    BwenProbOptCertified probSb tolBits := by
  subst h0
  obtain ⟨pws, cws, P, ci, hp, hdecP, hc, hdecC, hU, hT1⟩ :=
    bwenCheckerCertified_of_post hpost
  have hciTol : ci.tol = f64ValRat tolBits := by
    have hciParts : 2 ≤ cws.length ∧ ci.tol = f64ValRat (cws.getD 0 0#64) := by
      simp +zetaHave only [decodeCertWords] at hdecC
      by_cases h1 : cws.length < 2
      · rw [ite_eq_left h1] at hdecC; cases hdecC
      · rw [ite_eq_right h1] at hdecC
        by_cases h2 : cws.length ≠
            2 + P.p + if ((cws.getD 1 0#64 &&& 1#64) != 0#64) = true then P.n else 0
        · rw [ite_eq_left h2] at hdecC; cases hdecC
        · rw [ite_eq_right h2] at hdecC
          by_cases h3 : f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64)
          · rw [dite_eq_left h3] at hdecC; cases hdecC; exact ⟨by omega, rfl⟩
          · rw [dite_eq_right h3] at hdecC; cases hdecC
    have hw0 : (cws.getD 0 0#64).toNat = tolBits.toNat :=
      (bytes64_word0_toNat_eq_land hc (by omega)).trans htol
    have hbv : cws.getD 0 0#64 = tolBits := BitVec.eq_of_toNat_eq hw0
    rw [hciParts.2, hbv]
  rw [hciTol] at hU hT1
  exact ⟨pws, P, hp, hdecP, fun j => f64ValRat (ci.betaBits.getD j.val 0#64), hU, hT1⟩

/-- `O(1)` kernel lift from `bwenVerifiedSolverPost` + word-0 tolerance match to
`BwenProbOptCertified`. -/
public theorem bwenProbOptCertified_of_vsolv_post {outLen : Nat}
    {in0 in1 probSb auxSb outSb : SizedBytes} {tolBits : BitVec 64}
    (h0 : in0 = probSb) (h1 : in1 = auxSb)
    (hlen : 8 ≤ auxSb.len)
    (htol : Nat.land auxSb.n mask64 = tolBits.toNat)
    (hpost : bwenVerifiedSolverPost outLen
      (sizedInputs #[in0, in1]) ⟨1#64, sizedOutputs #[outSb]⟩) :
    BwenProbOptCertified probSb tolBits := by
  rcases h0.symm with rfl; rcases h1.symm with rfl
  obtain ⟨_, outBs, wb', _, _, hCert, _⟩ := hpost
  obtain ⟨pws, aws, ows, betaWs, P, hdr, hp, hdecP, ha, _, _, _, _, _, _, _, hw⟩ :=
    hCert rfl (by simp [sizedInputs])
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] at hp ha
  have hgapLe : f64ValRat hdr.gap_hi ≤ f64ValRat (vsolvEffTolBits aws) := hw.2.2.2.2.2.2.2.1
  have hawsLen : 8 * aws.length = auxSb.len := by
    have hl := congrArg List.length ha
    rw [bytes64_length_eq, SizedBytes.toList_length] at hl
    exact hl
  have hawsPos : 1 ≤ aws.length := by omega
  have heff : vsolvEffTolBits aws = tolBits := by
    unfold vsolvEffTolBits
    simp only [hawsPos, ↓reduceIte]
    exact BitVec.eq_of_toNat_eq ((bytes64_word0_toNat_eq_land ha hawsPos).trans htol)
  rw [heff] at hgapLe
  refine ⟨pws, P, hp, hdecP, fun j => f64ValRat (betaWs.getD j.val 0#64), ?_, ?_⟩
  · obtain ⟨sβ, hβ, hsβ, hgap⟩ := hw.unified_opt_gap
    exact ⟨sβ, hβ, hsβ, fun β' s' hβ' hs' => by
      have h1 := (hgap β' s' hβ' hs').1; grind⟩
  · intro loVal hiVal hlo hhi hcurv hbwen
    obtain ⟨θ, hβ, hgap, hsph⟩ := hw.tier1_gap_and_sphere loVal hiVal hlo hhi hcurv hbwen
    refine ⟨θ, hβ, fun β' hβ' => ?_, fun βstar hstar hmin => ?_⟩
    · have h1 := (hgap β' hβ').1; grind
    · have h1 := hsph βstar hstar hmin; grind

/-! ## 3. Deterministic Demo Problem Builders, Runners & Audit (`public meta`) -/

public meta section

def demoLassoProbBA : ByteArray :=
  let base := Cases.BwenProbData.build 6 8 101 0.0 2
  let lam := 0.25 * base.maxXty
  Cases.encodeBwenProbBytes {
    base with
    lamPos := Array.replicate 8 lam
    lamNeg := Array.replicate 8 lam
  }

def demoBoxEnetProbBA : ByteArray :=
  let base := Cases.BwenProbData.build 6 8 202 0.3 3
  let lmax := base.maxXty
  Cases.encodeBwenProbBytes {
    base with
    lamPos := Array.replicate 8 (0.15 * lmax)
    lamNeg := Array.replicate 8 (0.25 * lmax)
    rho := Array.replicate 8 0.25
    lo := Array.replicate 8 (-0.5)
    hi := Array.replicate 8 0.5
  }

def demoElitistProbBA : ByteArray :=
  let base := Cases.BwenProbData.build 6 8 303 0.2 3
  let lam := 0.05 * base.maxXty
  Cases.encodeBwenProbBytes {
    base with
    nGroups := 2
    lamPos := Array.replicate 8 lam
    lamNeg := Array.replicate 8 lam
    rho := Array.replicate 8 0.10
    groupPtr := #[0, 4, 8]
    groupKind := #[Cases.bwenKindElitist, Cases.bwenKindElitist]
    groupW := #[0.25, 0.25]
  }

def demoGroupSglProbBA : ByteArray :=
  let base := Cases.BwenProbData.build 6 8 404 0.2 3
  let lmax := base.maxXty
  Cases.encodeBwenProbBytes {
    base with
    nGroups := 2
    lamPos := Array.replicate 8 (0.10 * lmax)
    lamNeg := Array.replicate 8 (0.10 * lmax)
    rho := Array.replicate 8 0.10
    groupPtr := #[0, 4, 8]
    groupKind := #[Cases.bwenKindGroupSgl, Cases.bwenKindGroupSgl]
    groupW := #[0.25 * lmax, 0.25 * lmax]
  }

def demoStdAuxBA : ByteArray :=
  Cases.encodeBwenVsolvAuxBytes 1e-10 5000 true 5

def demoPoisonedBeta : Array Float :=
  #[Cases.f64QNaN, 1e200, -1e200, 100.0, -100.0, Cases.f64PosInf, Cases.f64NegInf, 42.0]

def demoPoisonedTheta : Array Float :=
  #[Cases.f64QNaN, 1e100, -1e100, 0.0, 5.0, -5.0]

/-- Adversarial `warm_start = 1u` payload with `NaN`, `±Inf`, `±1e200`, and box-violating
`±100` proposals (must be rejected by `P_hi <= P_lo` and rolled back cleanly!). -/
def demoPoisonedNanAuxBA : ByteArray :=
  Cases.encodeBwenVsolvAuxBytes 1e-10 5000 true 5 (some demoPoisonedBeta) none

/-- Adversarial `warm_start = 2u` payload with poisoned `(beta_prop, theta_prop)`. -/
def demoPoisonedDualAuxBA : ByteArray :=
  Cases.encodeBwenVsolvAuxBytes 1e-10 5000 true 5 (some demoPoisonedBeta) (some demoPoisonedTheta)

/-- Adversarial finite box-feasible suboptimal `beta_prop` (`P_hi > P_lo(0)`). -/
def demoPoisonedSuboptAuxBA : ByteArray :=
  Cases.encodeBwenVsolvAuxBytes 1e-10 5000 true 5
    (some #[-0.5, 0.5, -0.5, 0.5, -0.5, 0.5, -0.5, 0.5]) none

/-- Hostile certificate #1: `beta[0] = 1.0` violates `hi = 0.5` on `demoBoxEnetProbBA`. -/
def demoHostileBoxBetaCertBA : ByteArray :=
  Cases.encodeBwenCertBytes 1e-10 #[1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0] none

/-- Hostile certificate #2: finite feasible `beta` with duality gap well above `tol = 1e-12`. -/
def demoHostileBadGapCertBA : ByteArray :=
  Cases.encodeBwenCertBytes 1e-12 #[0.5, -0.5, 0.5, -0.5, 0.5, -0.5, 0.5, -0.5] none

/-- Hostile certificate #3: `NaN` tolerance (unsatisfiable under `BwenCheckerCertified`). -/
def demoHostileNanTolCertBA : ByteArray :=
  Cases.encodeBwenCertBytes Cases.f64QNaN #[0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0] none

/-- Hostile problem #3: `demoLassoProbBA` with corrupted `BWN1` magic header byte. -/
def demoHostileCorruptMagicProbBA : ByteArray :=
  demoLassoProbBA.set! 0 0x00

/-- Minimal `1×1` OLS problem (`X = [[1]]`, `y = [1]`, `λ⁺ = λ⁻ = ρ = 0`, `[-∞, +∞]`) whose exact
global optimum is `β* = [1]` (`obj = 0`), while `β = [0]` has `obj = 1/2`. -/
def demoBadGapProbBA : ByteArray :=
  Cases.encodeBwenProbBytes {
    n := 1, p := 1, nGroups := 0
    X := #[1.0], y := #[1.0]
    lamPos := #[0.0], lamNeg := #[0.0], rho := #[0.0]
    lo := #[Cases.f64NegInf], hi := #[Cases.f64PosInf]
  }

/-- Box-feasible suboptimal certificate on `demoBadGapProbBA`: `β = [0]` with `tol = 0.25`
(`obj(0) - obj(1) = 1/2 > 1/4`), provably unsatisfiable under `BwenCheckerCertified`. -/
def demoBadGapCertBA : ByteArray :=
  Cases.encodeBwenCertBytes 0.25 #[0.0] none

def natLitOfExpr? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | _ => none

def evalSizedBytes (e : Expr) : MetaM (SizedBytes × ByteArray) := do
  let w ← whnf e
  let (``SizedBytes.mk, #[lenE, nE]) := w.consumeMData.getAppFnArgs
    | throwError "expected SizedBytes.mk literal, got {w}"
  let some len := natLitOfExpr? (← whnf lenE)
    | throwError "expected Nat literal for SizedBytes.len, got {lenE}"
  let some n := natLitOfExpr? (← whnf nE)
    | throwError "expected Nat literal for SizedBytes.n, got {nE}"
  let sb : SizedBytes := ⟨len, n⟩
  let ba := sb.toByteArray
  unless ba.size == len && encodeByteArray ba == n do
    throwError "invalid non-canonical SizedBytes (len={len})"
  return (sb, ba)

def evalBitVec64 (e : Expr) : MetaM UInt64 := do
  let w ← Meta.reduce (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) e)
  let some n := natLitOfExpr? w
    | throwError "expected concrete BitVec 64 literal, got {w}"
  return UInt64.ofNat n

def parseProbDims (probBA : ByteArray) : Nat × Nat × Nat :=
  if probBA.size < Cases.bwenWireHdrBytes then (1, 1, 0)
  else
    let n := (Cases.readU64LE probBA 16).toNat
    let p := (Cases.readU64LE probBA 24).toNat
    let ng := (Cases.readU64LE probBA 32).toNat
    if n == 0 || p == 0 || n > Cases.bwenMaxDim || p > Cases.bwenMaxDim || ng > p then
      (1, 1, 0)
    else
      (n, p, ng)

def mkVsolvProcExpr (workLen outLen : Nat) : MetaM Expr := do
  let hout ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit outLen, mkNatLit workLen])
  return mkApp3 (mkConst ``bwenVerifiedSolverProc) (mkNatLit workLen) (mkNatLit outLen) hout

def mkCheckerOutProcExpr (workLen outLen : Nat := Cases.bwenOutHdrBytes) : MetaM Expr := do
  let hout ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit outLen, mkNatLit workLen])
  return mkApp3 (mkConst ``bwenCheckerOutProc) (mkNatLit workLen) (mkNatLit outLen) hout

def closeCheckOutGoal (probSbE certSbE : Expr) (outSbE? : Option Expr := none) : MetaM Expr := do
  let (_, probBA) ← evalSizedBytes probSbE
  let (_, certBA) ← evalSizedBytes certSbE
  let (n, _, _) := parseProbDims probBA
  let workLen := Cases.bwenCheckWorkBytes (max 1 (min n Cases.bwenMaxDim))
  let outLen := Cases.bwenOutHdrBytes
  let procE ← mkCheckerOutProcExpr workLen outLen
  let (res, hPost) ← withCurrHeartbeats <| LeanQbe.Attest.runExec procE #[probBA, certBA]
  unless res.rc == 1 && res.outputs.size == 1 do
    throwError "native_bwen_check_out: certificate rejected (rc={res.rc})"
  let parts ← Tier1.PostKit.destructNativePost hPost 2 (some 1)
  let some outSbs := parts.outSbs?
    | throwError "native_bwen_check_out: missing output SizedBytes"
  let out0E := outSbs[0]!
  let h0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) parts.inSbs[0]! probSbE
  let h1 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) parts.inSbs[1]! certSbE
  let houtFit ← mkDecideProof (← mkAppM ``LE.le #[mkConst ``bwenOutHdrBytes, mkNatLit outLen])
  match outSbE? with
  | some outSbE =>
    let ho := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) out0E outSbE
    mkAppM ``bwenCheckerOutCertified_of_post_eq #[h0, h1, ho, houtFit, hPost]
  | none =>
    let ho ← mkEqRefl out0E
    let body ← mkAppM ``bwenCheckerOutCertified_of_post_eq #[h0, h1, ho, houtFit, hPost]
    mkAppM ``Exists.intro #[out0E, body]

def closeCheckGoal (probSbE certSbE : Expr) : MetaM Expr := do
  let (_, probBA) ← evalSizedBytes probSbE
  let (_, certBA) ← evalSizedBytes certSbE
  let (n, _, _) := parseProbDims probBA
  let workLen := Cases.bwenCheckWorkBytes (max 1 (min n Cases.bwenMaxDim))
  let procE := mkApp (mkConst ``bwenCheckerProc) (mkNatLit workLen)
  let (res, hPost) ← withCurrHeartbeats <| LeanQbe.Attest.runExec procE #[probBA, certBA]
  unless res.rc == 1 do
    throwError "native_bwen_check: certificate rejected (rc={res.rc})"
  let parts ← Tier1.PostKit.destructNativePost hPost 2 none
  let h0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) parts.inSbs[0]! probSbE
  let h1 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) parts.inSbs[1]! certSbE
  mkAppM ``bwenCheckerCertified_of_post_eq #[h0, h1, hPost]

def closeVsolvGoal (probSbE auxSbE : Expr) : MetaM Expr := do
  let (_, probBA) ← evalSizedBytes probSbE
  let (_, auxBA) ← evalSizedBytes auxSbE
  let (n, p, ng) := parseProbDims probBA
  let workLen := max 368 (Cases.bwenVsolvWorkBytes n p ng)
  let outLen := Cases.bwenOutHdrBytes + 8 * p
  let procE ← mkVsolvProcExpr workLen outLen
  let (res, hPost) ← withCurrHeartbeats <| LeanQbe.Attest.runExec procE #[probBA, auxBA]
  unless res.rc == 1 && res.outputs.size == 1 do
    throwError "native_bwen_vsolv: solver failed to certify (rc={res.rc})"
  let parts ← Tier1.PostKit.destructNativePost hPost 2 (some 1)
  let h0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) parts.inSbs[0]! probSbE
  let h1 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) parts.inSbs[1]! auxSbE
  let pWord := mkApp2 (mkConst ``Nat.land)
    (mkApp2 (mkConst ``Nat.shiftRight) (mkApp (mkConst ``SizedBytes.n) probSbE) (mkNatLit 192))
    (mkConst ``mask64)
  let hpWord := Tier1.PostKit.mkDefEqRefl (mkConst ``Nat) pWord (mkNatLit p)
  let mul8 ← mkAppM ``HMul.hMul #[mkNatLit 8, mkNatLit p]
  let lhsFit ← mkAppM ``HAdd.hAdd #[mkConst ``bwenOutHdrBytes, mul8]
  let hfit ← mkDecideProof (← mkAppM ``LE.le #[lhsFit, mkNatLit outLen])
  mkAppM ``bwenVsolvCertified_of_post_eq #[h0, h1, hpWord, hfit, hPost]

def closeVsolvOptGoal (probSbE tolBitsE : Expr) : MetaM Expr := do
  let (_, probBA) ← evalSizedBytes probSbE
  let tolU64 ← evalBitVec64 tolBitsE
  let tolF := Float.ofBits tolU64
  let (n, p, ng) := parseProbDims probBA
  let workLen := max 368 (Cases.bwenVsolvWorkBytes n p ng)
  let auxBA := Cases.encodeBwenVsolvAuxBytes tolF 5000 true 5
  let procE ← mkVsolvProcExpr workLen Cases.bwenOutHdrBytes
  let (res, hPost) ← withCurrHeartbeats <| LeanQbe.Attest.runExec procE #[probBA, auxBA]
  unless res.rc == 1 && res.outputs.size == 1 do
    throwError "native_bwen_vsolv_opt: solver failed to certify (rc={res.rc})"
  let parts ← Tier1.PostKit.destructNativePost hPost 2 (some 1)
  let in0E := parts.inSbs[0]!
  let auxSbE := parts.inSbs[1]!
  let h0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) in0E probSbE
  let h1 ← mkEqRefl auxSbE
  let hlen ← mkDecideProof
    (← mkAppM ``LE.le #[mkNatLit 8, mkApp (mkConst ``SizedBytes.len) auxSbE])
  let lhsTol := mkApp2 (mkConst ``Nat.land)
    (mkApp (mkConst ``SizedBytes.n) auxSbE) (mkConst ``mask64)
  let rhsTol := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) tolBitsE
  let htol := Tier1.PostKit.mkDefEqRefl (mkConst ``Nat) lhsTol rhsTol
  mkAppM ``bwenProbOptCertified_of_vsolv_post #[h0, h1, hlen, htol, hPost]

/-- Two-stage attested solver + checker tactic:
1. Stage-1 (`0` axioms): `probeExec bwenVerifiedSolverProc` extracts `(beta, theta)`.
2. Stage-2 (`1` narrow zero-copyback obs axiom): `runExec bwenCheckerProc` independently certifies
   `(prob, beta, theta)` and closes `BwenProbOptCertified probSb tolBits` in `O(1)` kernel time. -/
def closeSolveCheckGoal (probSbE tolBitsE : Expr) : MetaM Expr := do
  let (_, probBA) ← evalSizedBytes probSbE
  let tolU64 ← evalBitVec64 tolBitsE
  let tolF := Float.ofBits tolU64
  let (n, p, ng) := parseProbDims probBA
  let vWorkLen := max 368 (Cases.bwenVsolvWorkBytes n p ng)
  let sliceLen := Cases.bwenOutHdrBytes + (p + n) * 8
  unless sliceLen ≤ vWorkLen do
    throwError "native_bwen_solve_check: invalid problem dims ({n}x{p})"
  let auxBA := Cases.encodeBwenVsolvAuxBytes tolF 5000 true 5
  let vProcE ← mkVsolvProcExpr vWorkLen Cases.bwenOutHdrBytes
  let stage1 ← withCurrHeartbeats <|
    LeanQbe.Attest.probeExec vProcE #[probBA, auxBA] #[(0, 0, sliceLen)]
  unless stage1.rc == 1 && stage1.outputs.size == 1 do
    throwError "native_bwen_solve_check: Stage-1 solver failed (rc={stage1.rc})"
  let certBA := Cases.encodeBwenCertFromWork tolF n p stage1.outputs[0]!
  let cWorkLen := Cases.bwenCheckWorkBytes (max 1 (min n Cases.bwenMaxDim))
  let cProcE := mkApp (mkConst ``bwenCheckerProc) (mkNatLit cWorkLen)
  let (res, hPost) ← withCurrHeartbeats <| LeanQbe.Attest.runExec cProcE #[probBA, certBA]
  unless res.rc == 1 do
    throwError "native_bwen_solve_check: Stage-2 checker rejected (rc={res.rc})"
  let parts ← Tier1.PostKit.destructNativePost hPost 2 none
  let in0E := parts.inSbs[0]!
  let certSbE := parts.inSbs[1]!
  let h0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) in0E probSbE
  let lhsTol := mkApp2 (mkConst ``Nat.land)
    (mkApp (mkConst ``SizedBytes.n) certSbE) (mkConst ``mask64)
  let rhsTol := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) tolBitsE
  let htol := Tier1.PostKit.mkDefEqRefl (mkConst ``Nat) lhsTol rhsTol
  mkAppM ``bwenProbOptCertified_of_checker_post #[h0, htol, hPost]

open LeanQbe.T.Native.Std3Guard in
def auditNumOptDemo (posThms rejThms : List Name) (expectNativeOnX64 : Bool := false) :
    MetaM Unit := do
  let isNatObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  let isIntObs (n : Name) : Bool :=
    (n.toString.splitOn "_interp_obs").length > 1
  let isObs (n : Name) : Bool := isNatObs n || isIntObs n

  let imgsBefore ← LeanQbe.Attest.loadedImages
  let chkWork := Cases.bwenCheckWorkBytes 6
  let chkOutProc ← mkCheckerOutProcExpr chkWork Cases.bwenOutHdrBytes
  let vWork := Cases.bwenVsolvWorkBytes 6 8 0
  let vSlice := Cases.bwenOutHdrBytes + (8 + 6) * 8
  let vProc ← mkVsolvProcExpr vWork Cases.bwenOutHdrBytes

  -- 1. Runtime adversarial checker rejections with exact error codes (0 axioms via probeExec)
  let rBox ← LeanQbe.Attest.probeExec chkOutProc #[demoBoxEnetProbBA, demoHostileBoxBetaCertBA]
    #[(0, 0, Cases.bwenOutHdrBytes)]
  let some hBox := Cases.decodeBwenOutHeader (rBox.outputs[0]?.getD ByteArray.empty)
    | throwError "auditNumOptDemo: missing header on box-infeasible check"
  unless rBox.rc == 0 && hBox.itersOrErr == Cases.bwenErrPrimalInfeas do
    throwError "expected box-infeasible rc=0 err=2, got rc={rBox.rc} err={hBox.itersOrErr}"

  let rGap ← LeanQbe.Attest.probeExec chkOutProc #[demoLassoProbBA, demoHostileBadGapCertBA]
    #[(0, 0, Cases.bwenOutHdrBytes)]
  let some hGap := Cases.decodeBwenOutHeader (rGap.outputs[0]?.getD ByteArray.empty)
    | throwError "auditNumOptDemo: missing header on gap>tol check"
  unless rGap.rc == 0 && hGap.itersOrErr == Cases.bwenErrGapAboveTol do
    throwError "expected gap>tol rc=0 err=6, got rc={rGap.rc} err={hGap.itersOrErr}"

  let rMag ← LeanQbe.Attest.probeExec chkOutProc
    #[demoHostileCorruptMagicProbBA, demoHostileBadGapCertBA] #[(0, 0, Cases.bwenOutHdrBytes)]
  let some hMag := Cases.decodeBwenOutHeader (rMag.outputs[0]?.getD ByteArray.empty)
    | throwError "auditNumOptDemo: missing header on corrupt-magic check"
  unless rMag.rc == 0 && hMag.itersOrErr == Cases.bwenErrBadProb do
    throwError "expected corrupt-magic rc=0 err=1, got rc={rMag.rc} err={hMag.itersOrErr}"

  -- 2. Cold-start solve + 0-cycle warm_start=2u fast cert + primal-only (flags=0) cert
  let rClean ← LeanQbe.Attest.probeExec vProc #[demoBoxEnetProbBA, demoStdAuxBA]
    #[(0, 0, vSlice)]
  unless rClean.rc == 1 && rClean.outputs.size == 1 do
    throwError "auditNumOptDemo: cold-start vsolv failed (rc={rClean.rc})"
  let some hdrClean := Cases.decodeBwenOutHeader rClean.outputs[0]!
    | throwError "auditNumOptDemo: missing cold-start header"

  let warm2Aux := Cases.encodeBwenVsolvAuxFromWork 1e-10 5000 6 8 rClean.outputs[0]! true 5
  let rFast ← LeanQbe.Attest.probeExec vProc #[demoBoxEnetProbBA, warm2Aux]
    #[(0, 0, Cases.bwenOutHdrBytes)]
  let some hdrFast := Cases.decodeBwenOutHeader (rFast.outputs[0]?.getD ByteArray.empty)
    | throwError "auditNumOptDemo: missing warm_start=2u header"
  unless rFast.rc == 1 && hdrFast.itersOrErr == 0 &&
      hdrFast.dLoBits == hdrClean.dLoBits && hdrFast.pHiBits == hdrClean.pHiBits &&
      hdrFast.gapHiBits == hdrClean.gapHiBits do
    throwError "expected 0-cycle warm_start=2u parity, got rc={rFast.rc} iters={hdrFast.itersOrErr}"

  let primalCert := Cases.encodeBwenCertPrimalOnlyFromWork 1e-10 8 rClean.outputs[0]!
  let rPrimal ← LeanQbe.Attest.probeExec chkOutProc #[demoBoxEnetProbBA, primalCert]
    #[(0, 0, Cases.bwenOutHdrBytes)]
  unless rPrimal.rc == 1 do
    throwError "auditNumOptDemo: primal-only (flags=0) checker failed (rc={rPrimal.rc})"

  -- 3. Adversarial warm-start rollback verification (NaN/1e200, dual-poison, finite subopt)
  for (tag, badAux) in #[
      ("poison_nan_ws1", demoPoisonedNanAuxBA),
      ("poison_dual_ws2", demoPoisonedDualAuxBA),
      ("poison_subopt_ws1", demoPoisonedSuboptAuxBA)] do
    let rRec ← LeanQbe.Attest.probeExec vProc #[demoBoxEnetProbBA, badAux]
      #[(0, 0, Cases.bwenOutHdrBytes)]
    let some hdrRec := Cases.decodeBwenOutHeader (rRec.outputs[0]?.getD ByteArray.empty)
      | throwError "auditNumOptDemo: missing header on {tag}"
    unless rRec.rc == 1 && hdrRec.itersOrErr > 0 &&
        hdrRec.dLoBits == hdrClean.dLoBits && hdrRec.pHiBits == hdrClean.pHiBits &&
        hdrRec.gapHiBits == hdrClean.gapHiBits do
      throwError "rollback failed on {tag}: rc={rRec.rc} iters={hdrRec.itersOrErr}"

  -- 4. Mechanism consistency, shared W^X mmap count, and strict axiom audit
  let cMech := rBox.mechanism
  let vMech := rClean.mechanism
  unless cMech == vMech do
    throwError "inconsistent mechanisms between checker ({repr cMech}) and vsolv ({repr vMech})"
  if expectNativeOnX64 && LeanQbe.Native.hostArch? == some .x86_64 then
    unless cMech == .native .x86_64 do
      throwError "expected .native .x86_64 on x86-64 host, got {repr cMech}"
  let imgsAfter ← LeanQbe.Attest.loadedImages
  let expectNat := cMech matches .native _
  if expectNat then
    unless imgsBefore == 2 && imgsAfter == 2 do
      throwError "expected 2 shared W^X images (checker+vsolv): {imgsBefore} -> {imgsAfter}"
  else
    unless imgsBefore == 0 && imgsAfter == 0 do
      throwError "expected 0 loadedImages for {repr cMech}, got {imgsBefore} -> {imgsAfter}"

  for thm in posThms do
    let axs ← collectAxioms thm
    if expectNat then
      unless axs.any isNatObs && !axs.any isIntObs do
        throwError "{thm}: expected _native_obs axiom, got {axs}"
    else if cMech == .interp then
      unless axs.any isIntObs && !axs.any isNatObs do
        throwError "{thm}: expected _interp_obs axiom, got {axs}"
    for ax in axs do
      unless isObs ax || allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom {ax}"
  for thm in rejThms do
    let axs ← collectAxioms thm
    for ax in axs do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom {ax}"

  IO.println ("NumOptDemo (mechanism=" ++ s!"{repr cMech}" ++
    s!", shared_mmap_images={imgsAfter}" ++
    s!", warm2_iters={hdrFast.itersOrErr}" ++
    s!", rollback_iters={hdrClean.itersOrErr}" ++
    ", hostile_errs=[2,6,1]) -> PASS")

end

/-! ## 4. Mechanism-Agnostic Attested Tactics -/

public section

/-- Close `BwenCheckerCertified probSb certSb` via zero-copyback `bwenCheckerProc`. -/
syntax "native_bwen_check" : tactic

/-- Close `BwenCheckerOutCertified probSb certSb outSb` (or `∃ outSb, ...`) via
`bwenCheckerOutProc`. -/
syntax "native_bwen_check_out" : tactic

/-- Close `BwenVsolvCertified probSb auxSb` via `bwenVerifiedSolverProc`. -/
syntax "native_bwen_vsolv" : tactic

/-- Close `BwenProbOptCertified probSb tolBits` directly via `bwenVerifiedSolverProc`. -/
syntax "native_bwen_vsolv_opt" : tactic

/-- Close `BwenProbOptCertified probSb tolBits` via 2-stage `probeExec bwenVerifiedSolverProc`
(`0` axioms) + zero-copyback attested `runExec bwenCheckerProc` (`1` narrow obs axiom). -/
syntax "native_bwen_solve_check" : tactic

end

public meta section

elab_rules : tactic
  | `(tactic| native_bwen_check) => withMainContext do
    let gTy ← instantiateMVars (← getMainTarget)
    let_expr BwenCheckerCertified probSbE certSbE := gTy
      | throwError "native_bwen_check: expected `BwenCheckerCertified probSb certSb`, got {gTy}"
    let pf ← closeCheckGoal probSbE certSbE
    closeMainGoal `native_bwen_check pf
  | `(tactic| native_bwen_check_out) => withMainContext do
    let gTy ← instantiateMVars (← getMainTarget)
    match gTy with
    | .app (.app (.app (.const ``BwenCheckerOutCertified _) probSbE) certSbE) outSbE =>
      let pf ← closeCheckOutGoal probSbE certSbE (some outSbE)
      closeMainGoal `native_bwen_check_out pf
    | .app (.app (.const ``Exists _) _) (.lam _ _
        (.app (.app (.app (.const ``BwenCheckerOutCertified _) probSbE) certSbE) (.bvar 0)) _) =>
      let pf ← closeCheckOutGoal probSbE certSbE none
      closeMainGoal `native_bwen_check_out pf
    | _ =>
      throwError
        "native_bwen_check_out: expected `BwenCheckerOutCertified probSb certSb outSb`, got {gTy}"
  | `(tactic| native_bwen_vsolv) => withMainContext do
    let gTy ← instantiateMVars (← getMainTarget)
    let_expr BwenVsolvCertified probSbE auxSbE := gTy
      | throwError "native_bwen_vsolv: expected `BwenVsolvCertified probSb auxSb`, got {gTy}"
    let pf ← closeVsolvGoal probSbE auxSbE
    closeMainGoal `native_bwen_vsolv pf
  | `(tactic| native_bwen_vsolv_opt) => withMainContext do
    let gTy ← instantiateMVars (← getMainTarget)
    let_expr BwenProbOptCertified probSbE tolBitsE := gTy
      | throwError
          "native_bwen_vsolv_opt: expected `BwenProbOptCertified probSb tolBits`, got {gTy}"
    let pf ← closeVsolvOptGoal probSbE tolBitsE
    closeMainGoal `native_bwen_vsolv_opt pf
  | `(tactic| native_bwen_solve_check) => withMainContext do
    let gTy ← instantiateMVars (← getMainTarget)
    let_expr BwenProbOptCertified probSbE tolBitsE := gTy
      | throwError
          "native_bwen_solve_check: expected `BwenProbOptCertified probSb tolBits`, got {gTy}"
    let pf ← closeSolveCheckGoal probSbE tolBitsE
    closeMainGoal `native_bwen_solve_check pf

end

/-! ## 5. Materialized `SizedBytes` Demo Fixtures (`O(1)` Kernel Literals) -/

elab "demo_lasso_prob_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoLassoProbBA
elab "demo_box_enet_prob_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoBoxEnetProbBA
elab "demo_elitist_prob_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoElitistProbBA
elab "demo_group_sgl_prob_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoGroupSglProbBA
elab "demo_std_aux_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoStdAuxBA
elab "demo_poisoned_nan_aux_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoPoisonedNanAuxBA
elab "demo_poisoned_dual_aux_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoPoisonedDualAuxBA
elab "demo_poisoned_subopt_aux_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoPoisonedSuboptAuxBA
elab "demo_hostile_box_beta_cert_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoHostileBoxBetaCertBA
elab "demo_hostile_bad_gap_cert_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoHostileBadGapCertBA
elab "demo_hostile_nan_tol_cert_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoHostileNanTolCertBA
elab "demo_hostile_corrupt_magic_prob_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoHostileCorruptMagicProbBA
elab "demo_bad_gap_prob_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoBadGapProbBA
elab "demo_bad_gap_cert_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoBadGapCertBA

@[expose] public section

def demoLassoProbSb : SizedBytes := demo_lasso_prob_sb%
def demoBoxEnetProbSb : SizedBytes := demo_box_enet_prob_sb%
def demoElitistProbSb : SizedBytes := demo_elitist_prob_sb%
def demoGroupSglProbSb : SizedBytes := demo_group_sgl_prob_sb%
def demoStdAuxSb : SizedBytes := demo_std_aux_sb%
def demoPoisonedNanAuxSb : SizedBytes := demo_poisoned_nan_aux_sb%
def demoPoisonedDualAuxSb : SizedBytes := demo_poisoned_dual_aux_sb%
def demoPoisonedSuboptAuxSb : SizedBytes := demo_poisoned_subopt_aux_sb%
def demoHostileBoxBetaCertSb : SizedBytes := demo_hostile_box_beta_cert_sb%
def demoHostileBadGapCertSb : SizedBytes := demo_hostile_bad_gap_cert_sb%
def demoHostileNanTolCertSb : SizedBytes := demo_hostile_nan_tol_cert_sb%
def demoHostileCorruptMagicProbSb : SizedBytes := demo_hostile_corrupt_magic_prob_sb%
def demoBadGapProbSb : SizedBytes := demo_bad_gap_prob_sb%
def demoBadGapCertSb : SizedBytes := demo_bad_gap_cert_sb%

end

/-! ## 6. Arch-Free (`Tier1.Host.None` → `.interp`) Certified Showcase Theorems -/

public section

set_option maxHeartbeats 800000 in
/-- Tier-1 LASSO (`6×8`) certified via 2-stage solve + zero-copyback `bwenCheckerProc`. -/
theorem bwen_lasso_certified :
    BwenProbOptCertified demoLassoProbSb tol1e10Bits := by
  native_bwen_solve_check

set_option maxHeartbeats 600000 in
/-- Tier-1 Box-Asymmetric Elastic Net (`6×8`, `[-0.5, 0.5]`, `λ⁺ ≠ λ⁻`, `ρ = 0.25`) solved &
certified directly via `bwenVerifiedSolverProc`. -/
theorem bwen_box_asym_enet_certified :
    BwenVsolvCertified demoBoxEnetProbSb demoStdAuxSb := by
  native_bwen_vsolv

set_option maxHeartbeats 600000 in
/-- Tier-2 Elitist `L_{1,2}` LASSO (`6×8`, `2` groups × `4`) certified via `bwenCheckerProc`. -/
theorem bwen_elitist_certified :
    BwenProbOptCertified demoElitistProbSb tol1e10Bits := by
  native_bwen_solve_check

set_option maxHeartbeats 600000 in
/-- Tier-2 Sparse-Group LASSO (`6×8`, `2` groups × `4`) solved & certified via
`bwenVerifiedSolverProc`. -/
theorem bwen_group_sgl_certified :
    BwenProbOptCertified demoGroupSglProbSb tol1e10Bits := by
  native_bwen_vsolv_opt

set_option maxHeartbeats 600000 in
/-- **Adversarial Warm-Start Rollback (`warm_start = 1u`)**: feeds poisoned `NaN` / `±1e200` /
box-violating `beta_prop` to `bwenVerifiedSolverProc`, proving safe rollback via `P_hi <= P_lo`
and full convergence to certified `gap_hi ≤ 1e-10`. -/
theorem bwen_poisoned_warmstart_recovered :
    BwenVsolvCertified demoBoxEnetProbSb demoPoisonedNanAuxSb := by
  native_bwen_vsolv

set_option maxHeartbeats 600000 in
/-- **Adversarial Warm-Start Rollback (`warm_start = 2u`)**: feeds poisoned `(beta_prop,
theta_prop)` to `bwenVerifiedSolverProc`, proving both 0-cycle fast-check rejection and
`P_hi <= P_lo` rollback recovery to certified `gap_hi ≤ 1e-10`. -/
theorem bwen_poisoned_dual_warmstart_recovered :
    BwenVsolvCertified demoBoxEnetProbSb demoPoisonedDualAuxSb := by
  native_bwen_vsolv

/-- Negative test #1 (`0` obs axioms, `<= std3`): box-infeasible `beta` (`1.0 > 0.5`) rejected. -/
theorem bwen_hostile_infeasible_beta_rejected : True := by
  fail_if_success
    have : BwenCheckerCertified demoBoxEnetProbSb demoHostileBoxBetaCertSb := by
      native_bwen_check
  trivial

/-- Negative test #2 (`0` obs axioms, `<= std3`): duality gap above `tol = 1e-12` rejected. -/
theorem bwen_hostile_bad_gap_rejected : True := by
  fail_if_success
    have : BwenCheckerCertified demoLassoProbSb demoHostileBadGapCertSb := by
      native_bwen_check
  trivial

/-- Negative test #3 (`0` obs axioms, `<= std3`): corrupted `BWN1` header magic rejected. -/
theorem bwen_hostile_corrupt_magic_rejected : True := by
  fail_if_success
    have : BwenCheckerCertified demoHostileCorruptMagicProbSb demoHostileBadGapCertSb := by
      native_bwen_check
  trivial

/-- Non-vacuity (`0` obs axioms, `<= std3`): empty `probSb` is provably unsatisfiable under
`BwenCheckerCertified` for EVERY `certSb`. -/
theorem bwen_checker_empty_prob_impossible (certSb : SizedBytes) :
    ¬ BwenCheckerCertified ⟨0, 0⟩ certSb := by
  intro h
  obtain ⟨pws, _, P, _, hp, hdecP, _⟩ := h
  have hlen := congrArg List.length hp
  rw [bytes64_length_eq, SizedBytes.toList_length] at hlen
  change 8 * pws.length = 0 at hlen
  have h0 : pws.length < 8 := by omega
  unfold decodeProbWords at hdecP
  simp [h0] at hdecP

/-- Non-vacuity (`0` obs axioms, `<= std3`): empty `certSb` is provably unsatisfiable under
`BwenCheckerCertified` for EVERY `probSb`. -/
theorem bwen_checker_empty_cert_impossible (probSb : SizedBytes) :
    ¬ BwenCheckerCertified probSb ⟨0, 0⟩ := by
  intro h
  obtain ⟨_, cws, P, ci, _, _, hc, hdecC, _⟩ := h
  have hlen := congrArg List.length hc
  rw [bytes64_length_eq, SizedBytes.toList_length] at hlen
  change 8 * cws.length = 0 at hlen
  have h0 : cws.length < 2 := by omega
  unfold decodeCertWords at hdecC
  simp [h0] at hdecC

/-- Non-vacuity / output-binding soundness (`0` obs axioms, `<= std3`): empty `outSb` is provably
unsatisfiable under `BwenCheckerOutCertified` for EVERY `probSb` and `certSb`. -/
theorem bwen_checker_out_empty_out_impossible (probSb certSb : SizedBytes) :
    ¬ BwenCheckerOutCertified probSb certSb ⟨0, 0⟩ := by
  intro h
  obtain ⟨_, _, ows, _, _, _, _, _, _, _, hows, hdecO, _⟩ := h
  have hlen := congrArg List.length hows
  rw [bytes64_length_eq, List.length_take, SizedBytes.toList_length] at hlen
  change 8 * ows.length = min bwenOutHdrBytes 0 at hlen
  have h0 : ows.length < 8 := by omega
  unfold decodeOutHdr at hdecO
  simp [h0] at hdecO

/-- Non-vacuity (`0` obs axioms, `<= std3`): corrupted `BWN1` magic
(`demoHostileCorruptMagicProbSb`) is provably unsatisfiable under `BwenCheckerCertified` for EVERY
`certSb`. -/
theorem bwen_checker_corrupt_magic_impossible (certSb : SizedBytes) :
    ¬ BwenCheckerCertified demoHostileCorruptMagicProbSb certSb := by
  intro h
  obtain ⟨pws, _, P, _, hp, hdecP, _⟩ := h
  have h8 : 8 ≤ pws.length := by
    by_cases hlt : pws.length < 8
    · unfold decodeProbWords at hdecP; simp [hlt] at hdecP
    · omega
  have hw0 := bytes64_word0_toNat_eq_land hp (by omega)
  have hmag : pws.getD 0 0#64 = bwenWireMagic := by
    unfold decodeProbWords at hdecP
    have hnot : ¬pws.length < 8 := by omega
    rw [ite_eq_right hnot] at hdecP
    dsimp only at hdecP
    split at hdecP
    · rename_i hhdr; exact hhdr.1
    · cases hdecP
  rw [hmag] at hw0
  have hne : bwenWireMagic.toNat ≠ Nat.land demoHostileCorruptMagicProbSb.n mask64 := by decide
  exact hne hw0

private theorem decodeCertWords_fields {n p : Nat} {cws : List (BitVec 64)} {ci : CertInput}
    (hdecC : decodeCertWords n p cws = some ci) :
    2 ≤ cws.length ∧
    ci.tolBits = cws.getD 0 0#64 ∧
    ci.betaBits = (cws.drop 2).take p ∧
    ci.tol = f64ValRat (cws.getD 0 0#64) := by
  simp +zetaHave only [decodeCertWords] at hdecC
  by_cases h1 : cws.length < 2
  · rw [ite_eq_left h1] at hdecC; cases hdecC
  · rw [ite_eq_right h1] at hdecC
    by_cases h2 : cws.length ≠
        2 + p + if ((cws.getD 1 0#64 &&& 1#64) != 0#64) = true then n else 0
    · rw [ite_eq_left h2] at hdecC; cases hdecC
    · rw [ite_eq_right h2] at hdecC
      by_cases h3 : f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64)
      · rw [dite_eq_left h3] at hdecC; cases hdecC; exact ⟨by omega, rfl, rfl, rfl⟩
      · rw [dite_eq_right h3] at hdecC; cases hdecC

/-- Non-vacuity (`0` obs axioms, `<= std3`): `NaN` tolerance (`demoHostileNanTolCertSb`) is
provably unsatisfiable under `BwenCheckerCertified` for EVERY `probSb`. -/
theorem bwen_checker_nan_tol_impossible (probSb : SizedBytes) :
    ¬ BwenCheckerCertified probSb demoHostileNanTolCertSb := by
  intro h
  obtain ⟨_, cws, P, ci, _, _, hc, hdecC, _⟩ := h
  obtain ⟨h2, htolEq, _⟩ := decodeCertWords_fields hdecC
  have hw0 : (cws.getD 0 0#64).toNat = (0x7ff8000000000000#64 : BitVec 64).toNat := by
    rw [bytes64_word0_toNat_eq_land hc (by omega)]; rfl
  have hbv : cws.getD 0 0#64 = 0x7ff8000000000000#64 := BitVec.eq_of_toNat_eq hw0
  have hfin := ci.htolFin
  rw [htolEq, hbv] at hfin
  have hnan : f64IsFinite 0x7ff8000000000000#64 = false := rfl
  rw [hnan] at hfin
  cases hfin

/-- Non-vacuity (`0` obs axioms, `<= std3`): box-infeasible certificate
(`beta[0] = 1.0 > hi[0] = 0.5`) on `demoBoxEnetProbSb` is provably unsatisfiable under
`BwenCheckerCertified`! -/
theorem bwen_checker_infeasible_box_beta_impossible :
    ¬ BwenCheckerCertified demoBoxEnetProbSb demoHostileBoxBetaCertSb := by
  intro h
  obtain ⟨pws, cws, P, ci, hp, hdecP, hc, hdecC, ⟨_, hβ, _, _⟩, _⟩ := h
  have hpLen : pws.length = 102 := by
    have h1 := congrArg List.length hp
    rw [bytes64_length_eq, SizedBytes.toList_length] at h1
    have h816 : demoBoxEnetProbSb.len = 816 := rfl
    omega
  have hcLen : cws.length = 10 := by
    have h1 := congrArg List.length hc
    rw [bytes64_length_eq, SizedBytes.toList_length] at h1
    have h80 : demoHostileBoxBetaCertSb.len = 80 := rfl
    omega
  have hwn : (pws.getD 2 0#64).toNat = 6 := by
    rw [bytes64_word_toNat_eq_land hp (k := 2) (by omega)]; rfl
  have hwp : (pws.getD 3 0#64).toNat = 8 := by
    rw [bytes64_word_toNat_eq_land hp (k := 3) (by omega)]; rfl
  have hwhi0 : pws.getD 94 0#64 = 0x3fe0000000000000#64 :=
    BitVec.eq_of_toNat_eq (by rw [bytes64_word_toNat_eq_land hp (k := 94) (by omega)]; rfl)
  have hwb0 : cws.getD 2 0#64 = 0x3ff0000000000000#64 :=
    BitVec.eq_of_toNat_eq (by rw [bytes64_word_toNat_eq_land hc (k := 2) (by omega)]; rfl)
  have hPprops : P.p = 8 ∧
      ∀ h0 : 0 < P.p, P.hi ⟨0, h0⟩ = (decodeHiBound (pws.getD 94 0#64)).getD none := by
    unfold decodeProbWords at hdecP
    have hnot : ¬pws.length < 8 := by omega
    rw [ite_eq_right hnot] at hdecP
    dsimp only at hdecP
    split at hdecP
    · unfold buildUnifiedProbFromValidated at hdecP
      dsimp only at hdecP
      split at hdecP
      · cases hdecP
        refine ⟨hwp, fun _ => ?_⟩
        have hoff : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
            (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + 0 = 94 := by
          rw [hwn, hwp]
        simp only [hoff]
      · cases hdecP
    · cases hdecP
  obtain ⟨_, _, hbetaEq, _⟩ := decodeCertWords_fields hdecC
  have hci0 : ci.betaBits.getD 0 0#64 = cws.getD 2 0#64 := by
    rw [hbetaEq]
    have hpos : 0 < P.p := by omega
    have hlt : 2 < cws.length := by omega
    simp [List.getD_eq_getElem?_getD, hpos, hlt]
  have hhiSat := (hβ ⟨0, by omega⟩).2
  rw [hPprops.2 (by omega), hwhi0] at hhiSat
  change hiSat ((decodeHiBound 0x3fe0000000000000#64).getD none)
    (f64ValRat (ci.betaBits.getD 0 0#64)) at hhiSat
  rw [hci0, hwb0] at hhiSat
  have hdecHi : (decodeHiBound 0x3fe0000000000000#64).getD none =
      some (f64ValRat 0x3fe0000000000000#64) := rfl
  rw [hdecHi] at hhiSat
  change f64ValRat 0x3ff0000000000000#64 ≤ f64ValRat 0x3fe0000000000000#64 at hhiSat
  have hhalf : f64ValRat 0x3fe0000000000000#64 = ((2 ^ 52 : Nat) : Rat) * pow2Z (-53) := by
    unfold f64ValRat f64MagRat
    have hs : f64Sign 0x3fe0000000000000#64 = false := rfl
    have he : f64Exp 0x3fe0000000000000#64 = 1022 := rfl
    have hm : f64Mant 0x3fe0000000000000#64 = 0 := rfl
    rw [hs, he, hm]; rfl
  have hone : f64ValRat 0x3ff0000000000000#64 = ((2 ^ 52 : Nat) : Rat) * pow2Z (-52) := by
    unfold f64ValRat f64MagRat
    have hs : f64Sign 0x3ff0000000000000#64 = false := rfl
    have he : f64Exp 0x3ff0000000000000#64 = 1023 := rfl
    have hm : f64Mant 0x3ff0000000000000#64 = 0 := rfl
    rw [hs, he, hm]; rfl
  have hgt : f64ValRat 0x3fe0000000000000#64 < f64ValRat 0x3ff0000000000000#64 := by
    rw [hhalf, hone]
    have hsucc : pow2Z (-52) = 2 * pow2Z (-53) := by
      rw [show (-52 : Int) = -53 + 1 by decide]
      exact pow2Z_add_one (-53)
    have hpos : (0 : Rat) < ((2 ^ 52 : Nat) : Rat) * pow2Z (-53) :=
      Rat.mul_pos (by decide) (pow2Z_pos (-53))
    rw [hsucc]; grind
  exact (Rat.not_le.mpr hgt) hhiSat

/-- Non-vacuity (`0` obs axioms, `<= std3`): box-feasible suboptimal certificate (`β = [0]`,
`tol = 1/4` on `1×1` OLS `½(1 - β)²`, where feasible `β' = [1]` achieves `obj(1) = 0`, so
`obj(0) - obj(1) = 1/2 > 1/4`) is provably unsatisfiable under `BwenCheckerCertified`! -/
theorem bwen_checker_suboptimal_gap_impossible :
    ¬ BwenCheckerCertified demoBadGapProbSb demoBadGapCertSb := by
  intro h
  obtain ⟨pws, cws, P, ci, hp, hdecP, hc, hdecC, ⟨sβ, _, _, hgap⟩, _⟩ := h
  have hpLen : pws.length = 15 := by
    have h1 := congrArg List.length hp
    rw [bytes64_length_eq, SizedBytes.toList_length] at h1
    have h120 : demoBadGapProbSb.len = 120 := rfl; omega
  have hcLen : cws.length = 3 := by
    have h1 := congrArg List.length hc
    rw [bytes64_length_eq, SizedBytes.toList_length] at h1
    have h24 : demoBadGapCertSb.len = 24 := rfl; omega
  have hwn : (pws.getD 2 0#64).toNat = 1 := by
    rw [bytes64_word_toNat_eq_land hp (k := 2) (by omega)]; rfl
  have hwp : (pws.getD 3 0#64).toNat = 1 := by
    rw [bytes64_word_toNat_eq_land hp (k := 3) (by omega)]; rfl
  have hwng : (pws.getD 4 0#64).toNat = 0 := by
    rw [bytes64_word_toNat_eq_land hp (k := 4) (by omega)]; rfl
  have hwX : pws.getD 8 0#64 = 0x3ff0000000000000#64 :=
    BitVec.eq_of_toNat_eq (by rw [bytes64_word_toNat_eq_land hp (k := 8) (by omega)]; rfl)
  have hwY : pws.getD 9 0#64 = 0x3ff0000000000000#64 :=
    BitVec.eq_of_toNat_eq (by rw [bytes64_word_toNat_eq_land hp (k := 9) (by omega)]; rfl)
  have hwLp : pws.getD 10 0#64 = 0#64 :=
    BitVec.eq_of_toNat_eq (by rw [bytes64_word_toNat_eq_land hp (k := 10) (by omega)]; rfl)
  have hwLn : pws.getD 11 0#64 = 0#64 :=
    BitVec.eq_of_toNat_eq (by rw [bytes64_word_toNat_eq_land hp (k := 11) (by omega)]; rfl)
  have hwRho : pws.getD 12 0#64 = 0#64 :=
    BitVec.eq_of_toNat_eq (by rw [bytes64_word_toNat_eq_land hp (k := 12) (by omega)]; rfl)
  have hwLo : pws.getD 13 0#64 = 0xfff0000000000000#64 :=
    BitVec.eq_of_toNat_eq (by rw [bytes64_word_toNat_eq_land hp (k := 13) (by omega)]; rfl)
  have hwHi : pws.getD 14 0#64 = 0x7ff0000000000000#64 :=
    BitVec.eq_of_toNat_eq (by rw [bytes64_word_toNat_eq_land hp (k := 14) (by omega)]; rfl)
  have hwtol : cws.getD 0 0#64 = 0x3fd0000000000000#64 :=
    BitVec.eq_of_toNat_eq (by rw [bytes64_word_toNat_eq_land hc (k := 0) (by omega)]; rfl)
  have hwb0 : cws.getD 2 0#64 = 0#64 :=
    BitVec.eq_of_toNat_eq (by rw [bytes64_word_toNat_eq_land hc (k := 2) (by omega)]; rfl)
  have hf0 : f64ValRat 0#64 = 0 := f64ValRat_zero
  have hf1 : f64ValRat 0x3ff0000000000000#64 = 1 := by
    unfold f64ValRat f64MagRat
    have hs : f64Sign 0x3ff0000000000000#64 = false := rfl
    have he : f64Exp 0x3ff0000000000000#64 = 1023 := rfl
    have hm : f64Mant 0x3ff0000000000000#64 = 0 := rfl
    rw [hs, he, hm]
    change ((2 ^ 52 : Nat) : Rat) * pow2Z (-52) = 1
    rw [← pow2Nat_eq_natCast 52]
    have hpos : (0 : Rat) < pow2Nat 52 := pow2Nat_pos 52
    have h52 : pow2Z (-52) = 1 / pow2Nat 52 := rfl
    rw [h52]; grind
  have hfQuarter : f64ValRat 0x3fd0000000000000#64 = 1 / 4 := by
    unfold f64ValRat f64MagRat
    have hs : f64Sign 0x3fd0000000000000#64 = false := rfl
    have he : f64Exp 0x3fd0000000000000#64 = 1021 := rfl
    have hm : f64Mant 0x3fd0000000000000#64 = 0 := rfl
    rw [hs, he, hm]
    change ((2 ^ 52 : Nat) : Rat) * pow2Z (-54) = 1 / 4
    have h52 : pow2Z (-52) = 4 * pow2Z (-54) := by
      have h1 : pow2Z (-52) = 2 * pow2Z (-53) := by
        rw [show (-52 : Int) = -53 + 1 by decide]; exact pow2Z_add_one (-53)
      have h2 : pow2Z (-53) = 2 * pow2Z (-54) := by
        rw [show (-53 : Int) = -54 + 1 by decide]; exact pow2Z_add_one (-54)
      rw [h1, h2]; grind
    have h1 : ((2 ^ 52 : Nat) : Rat) * pow2Z (-52) = 1 := by
      rw [← pow2Nat_eq_natCast 52]
      have hpos : (0 : Rat) < pow2Nat 52 := pow2Nat_pos 52
      have h52' : pow2Z (-52) = 1 / pow2Nat 52 := rfl
      rw [h52']; grind
    rw [h52] at h1; grind
  have htolEq : ci.tol = 1 / 4 ∧ ci.betaBits.getD 0 0#64 = 0#64 := by
    obtain ⟨_, _, hbetaW, htolV⟩ := decodeCertWords_fields hdecC
    have hpos : 0 < P.p := P.hp.1
    have hlt2 : 2 < cws.length := by omega
    refine ⟨?_, ?_⟩
    · rw [htolV, hwtol, hfQuarter]
    · have hci0 : ci.betaBits.getD 0 0#64 = cws.getD 2 0#64 := by
        rw [hbetaW]; simp [List.getD_eq_getElem?_getD, hpos, hlt2]
      rw [hci0, hwb0]
  have hP : P.n = 1 ∧ P.p = 1 ∧ P.ng = 0 ∧
      (∀ i j, P.X i j = 1) ∧ (∀ i, P.y i = 1) ∧
      (∀ j, P.lamPos j = 0) ∧ (∀ j, P.lamNeg j = 0) ∧ (∀ j, P.rho j = 0) ∧
      (∀ j, P.lo j = none) ∧ (∀ j, P.hi j = none) ∧
      (∀ g, P.gKind g = .bwen) := by
    unfold decodeProbWords at hdecP
    have hnot8 : ¬pws.length < 8 := by omega
    rw [ite_eq_right hnot8] at hdecP
    dsimp only at hdecP
    split at hdecP
    · unfold buildUnifiedProbFromValidated at hdecP
      dsimp only at hdecP
      split at hdecP
      · cases hdecP
        refine ⟨hwn, hwp, hwng, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i j
          have hi0 : i.val = 0 := by have h := i.isLt; dsimp only at h; omega
          have hj0 : j.val = 0 := by have h := j.isLt; dsimp only at h; omega
          have hmul : j.val * (pws.getD 2 0#64).toNat = 0 := by rw [hj0]; exact Nat.zero_mul _
          have hoff : 8 + j.val * (pws.getD 2 0#64).toNat + i.val = 8 := by omega
          dsimp only; rw [hoff, hwX, hf1]
        · intro i
          have hi0 : i.val = 0 := by have h := i.isLt; dsimp only at h; omega
          have hoff : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat + i.val = 9 := by
            have h1 : (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat = 1 := by rw [hwn, hwp]
            omega
          dsimp only; rw [hoff, hwY, hf1]
        · intro j
          have hj0 : j.val = 0 := by have h := j.isLt; dsimp only at h; omega
          have hoff : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
              (pws.getD 2 0#64).toNat + j.val = 10 := by
            have h1 : (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat = 1 := by rw [hwn, hwp]
            omega
          dsimp only; rw [hoff, hwLp, hf0]
        · intro j
          have hj0 : j.val = 0 := by have h := j.isLt; dsimp only at h; omega
          have hoff : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
              (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + j.val = 11 := by
            have h1 : (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat = 1 := by rw [hwn, hwp]
            omega
          dsimp only; rw [hoff, hwLn, hf0]
        · intro j
          have hj0 : j.val = 0 := by have h := j.isLt; dsimp only at h; omega
          have hoff : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
              (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
              j.val = 12 := by
            have h1 : (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat = 1 := by rw [hwn, hwp]
            omega
          dsimp only; rw [hoff, hwRho, hf0]
        · intro j
          have hj0 : j.val = 0 := by have h := j.isLt; dsimp only at h; omega
          have hoff : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
              (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
              (pws.getD 3 0#64).toNat + j.val = 13 := by
            have h1 : (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat = 1 := by rw [hwn, hwp]
            omega
          dsimp only; rw [hoff, hwLo]; rfl
        · intro j
          have hj0 : j.val = 0 := by have h := j.isLt; dsimp only at h; omega
          have hoff : 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
              (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
              (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + j.val = 14 := by
            have h1 : (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat = 1 := by rw [hwn, hwp]
            omega
          dsimp only; rw [hoff, hwHi]; rfl
        · intro g; unfold probGKindOpt; simp only [hwng, beq_self_eq_true, ↓reduceIte]; rfl
      · cases hdecP
    · cases hdecP
  rcases hP with ⟨hPn, hPp, hPng, hPX, hPy, hPlp, hPln, hPrho, hPlo, hPhi, hPgk⟩
  have hfin1 : ∀ (n : Nat) (_hn : n = 1) (f : Fin n → Rat), finSum f = f ⟨0, by omega⟩ := by
    intro n hn f; subst hn; unfold finSum
    have hfr : List.finRange 1 = [⟨0, Nat.zero_lt_one⟩] := rfl
    rw [hfr]; exact Rat.zero_add _
  have heff1 : P.effNg = 1 := by unfold UnifiedProb.effNg; rw [hPng]; rfl
  have hsub := hgap (fun _ => (1 : Rat)) (fun _ => (1 : Rat))
    (fun j => ⟨by dsimp only [loSat]; rw [hPlo j]; trivial,
               by dsimp only [hiSat]; rw [hPhi j]; trivial⟩)
    (fun g => ⟨by dsimp only; grind, by
      unfold rangeSum; rw [hfin1 _ hPp]
      split
      · exact Rat.le_refl
      · exact ratSq_nonneg 1⟩)
  have hpen0 : ∀ (g : Fin P.effNg) (β : RVec P.p) (sv : Rat), P.blockPen g β sv = 0 :=
    fun g β sv => by
      unfold UnifiedProb.blockPen UnifiedProb.penCoord rangeSum
      rw [hPgk g]; dsimp only
      rw [hfin1 _ hPp, hPlp, hPln, hPrho]
      split <;> simp [ratSq] <;> grind
  unfold UnifiedProb.unifiedObj normSq UnifiedProb.res vecSub UnifiedProb.matVec at hsub
  rw [hfin1 _ hPn, hfin1 _ hPn, hfin1 _ heff1, hfin1 _ heff1, hpen0, hpen0,
    hfin1 _ hPp, hfin1 _ hPp] at hsub
  rw [hPy, hPX, htolEq.1] at hsub
  dsimp only at hsub
  rw [htolEq.2, hf0] at hsub
  unfold ratSq at hsub
  grind

end

set_option maxHeartbeats 3000000 in
run_meta do
  auditNumOptDemo
    [``bwen_lasso_certified, ``bwen_box_asym_enet_certified,
     ``bwen_elitist_certified, ``bwen_group_sgl_certified,
     ``bwen_poisoned_warmstart_recovered, ``bwen_poisoned_dual_warmstart_recovered]
    [``bwen_hostile_infeasible_beta_rejected,
     ``bwen_hostile_bad_gap_rejected,
     ``bwen_hostile_corrupt_magic_rejected,
     ``bwen_checker_empty_prob_impossible,
     ``bwen_checker_empty_cert_impossible,
     ``bwen_checker_out_empty_out_impossible,
     ``bwen_checker_corrupt_magic_impossible,
     ``bwen_checker_nan_tol_impossible,
     ``bwen_checker_infeasible_box_beta_impossible,
     ``bwen_checker_suboptimal_gap_impossible]

#print axioms bwen_lasso_certified
#print axioms bwen_box_asym_enet_certified
#print axioms bwen_elitist_certified
#print axioms bwen_group_sgl_certified
#print axioms bwen_poisoned_warmstart_recovered
#print axioms bwen_poisoned_dual_warmstart_recovered
#print axioms bwen_hostile_infeasible_beta_rejected
#print axioms bwen_hostile_bad_gap_rejected
#print axioms bwen_hostile_corrupt_magic_rejected

end NumOptDemo
