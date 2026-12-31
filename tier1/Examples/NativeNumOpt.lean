/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proc
public import LeanQbe.T.Examples.NumOpt.Proc.DualShard
public import LeanQbe.T.Examples.NumOpt.Proc.L0CardChecker
public import LeanQbe.T.Examples.GrindCheckers.Common.Wire64
public import LeanQbeAttest
public import LeanQbe.T.Native.Qbe3WpElab
public import LeanQbe.T.Native.Qbe3WpDetFloatMod
public import Tier1.Host.None
public import Tier1.PostKit
public import Bench.NumOpt.Cases
public import Examples.NativeNumOptInterpLit
import LeanQbe.T.FlatLemmas
import Init.Grind
public meta import Lean
public meta import LeanQbeAttest
public meta import LeanQbe.T.Native.Qbe3WpElab
public meta import LeanQbe.T.Examples.NumOpt.Proc
public meta import LeanQbe.T.Examples.NumOpt.Proc.DualShard
public meta import LeanQbe.T.Examples.NumOpt.Proc.L0CardChecker
public meta import Tier1.Host.None
public meta import Tier1.PostKit
public meta import Bench.NumOpt.Cases
public meta import Examples.NativeNumOptInterpLit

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

/-! ## 1. `O(1)` `noStackAlloc` & `detFloatMod` Registrations for `Qbe3WpElab` (`<= std3`) -/

@[qbe_no_stack_alloc] public theorem bwenCheckerUnit_noStackAlloc :
    bwenCheckerUnit.mod.noStackAlloc = true :=
  qbeUnit_noStackAlloc_of_exprNoStackAlloc bwenCheckerUnit (by t_kernel_rfl)

@[expose, qbe_det_float_mod] public def bwenCheckerDetFloatMod : LeanQbe.T.Module :=
  detFloatMod bwenCheckerUnit.mod

@[qbe_no_stack_alloc] public theorem bwenVerifiedSolverUnit_noStackAlloc :
    bwenVerifiedSolverUnit.mod.noStackAlloc = true :=
  qbeUnit_noStackAlloc_of_exprNoStackAlloc bwenVerifiedSolverUnit (by t_kernel_rfl)

@[expose, qbe_det_float_mod] public def bwenVerifiedSolverDetFloatMod : LeanQbe.T.Module :=
  detFloatMod bwenVerifiedSolverUnit.mod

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
    hdr.status = 1#64 ∧ hdr.n.toNat = P.n ∧ hdr.p.toNat = P.p ∧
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

private theorem decodeProbWords_np_eq {pws : List (BitVec 64)} {P : UnifiedProb}
    (hdec : decodeProbWords pws = some P) :
    3 < pws.length ∧ (pws.getD 2 0#64).toNat = P.n ∧ (pws.getD 3 0#64).toNat = P.p := by
  unfold decodeProbWords buildUnifiedProbFromValidated at hdec
  split at hdec
  · cases hdec
  · dsimp only at hdec
    split at hdec
    · rename_i hge _
      split at hdec
      · cases hdec; exact ⟨by omega, rfl, rfl⟩
      · cases hdec
    · cases hdec

private theorem decodeProbWords_p_eq {pws : List (BitVec 64)} {P : UnifiedProb}
    (hdec : decodeProbWords pws = some P) :
    3 < pws.length ∧ (pws.getD 3 0#64).toNat = P.p :=
  ⟨(decodeProbWords_np_eq hdec).1, (decodeProbWords_np_eq hdec).2.2⟩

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
    hStat, hN, hP, hbl, hbetaB, hw⟩ := hCert rfl (by simp [sizedInputs])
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
  refine ⟨pws, aws, ows, betaWs, P, hdr, hp, hdecP, ha, htakeHdr ▸ hows, hdecO,
    hStat, hN, hP, hbl, htakeBeta ▸ hbetaB, hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, ?_, ?_⟩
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

/-! ## 2b. Zero-Concurrency-Axiom Multi-Shard `DualShard` & `L0C1` Proof-Tree Kernel Bridges -/

public theorem sb_slice_eq {a b : SizedBytes} {offA offB len : Nat}
    (ha : offA + len ≤ a.len) (hb : offB + len ≤ b.len)
    (h : natSlice a.n offA len = natSlice b.n offB len) :
    (a.toList.drop offA).take len = (b.toList.drop offB).take len := by
  unfold SizedBytes.toList
  rw [slice_decodeBytesAux a.n ha, slice_decodeBytesAux b.n hb,
    ← decodeBytesAux_mod (a.n >>> (8 * offA)) len,
    ← decodeBytesAux_mod (b.n >>> (8 * offB)) len]
  unfold natSlice at h
  rw [h]

public theorem sb_drop_eq {a b : SizedBytes} {offA offB len : Nat}
    (ha : a.len = offA + len) (hb : b.len = offB + len)
    (h : natSlice a.n offA len = natSlice b.n offB len) :
    a.toList.drop offA = b.toList.drop offB := by
  unfold SizedBytes.toList
  rw [drop_decodeBytesAux, drop_decodeBytesAux,
    show a.len - offA = len by omega, show b.len - offB = len by omega,
    ← decodeBytesAux_mod (a.n >>> (8 * offA)) len,
    ← decodeBytesAux_mod (b.n >>> (8 * offB)) len]
  unfold natSlice at h
  rw [h]

section MultiShardAndL0C1Bridges
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ParBridge

/-- **`O(1)` Zero-Concurrency-Axiom 2-Shard Kernel Bridge (`<= std3`):**
Composes two `bwenDualShardWorkerProc.Returns` observations (`[0, p/2)` and `[p/2, p)`) and one
`bwenDualShardReduceProc.Returns` observation directly via `bwen_dual_shard_reduce_sound` into
`BwenProbOptCertified probSb tolBits`, with ZERO concurrency axioms and ZERO byte unfolding! -/
public theorem bwenProbOptCertified_of_dual_shard_2way_returns
    {wLenW outLenW wLenR outLenR : Nat}
    {houtW : outLenW ≤ wLenW} {houtR : outLenR ≤ wLenR}
    (houtW64 : bwenDsShardHdrBytes ≤ outLenW)
    {inR0 inR1 outR probSb redSb : SizedBytes}
    {inW0_0 inW0_1 outW0 req0Sb : SizedBytes}
    {inW1_0 inW1_1 outW1 req1Sb : SizedBytes}
    {tolBits : BitVec 64}
    (hR0 : inR0 = probSb) (hR1 : inR1 = redSb)
    (hW0_0 : inW0_0 = probSb) (hW0_1 : inW0_1 = req0Sb)
    (hW1_0 : inW1_0 = probSb) (hW1_1 : inW1_1 = req1Sb)
    (htol : Nat.land redSb.n mask64 = tolBits.toNat)
    (hT2 : Nat.land (Nat.shiftRight redSb.n 64) mask64 = 2)
    (hOutW0Len : 64 ≤ outW0.len) (hOutW1Len : 64 ≤ outW1.len)
    (hRedHdrFit : 152 ≤ redSb.len)
    (hHdr0 : natSlice outW0.n 0 64 = natSlice redSb.n 24 64)
    (hHdr1 : natSlice outW1.n 0 64 = natSlice redSb.n 88 64)
    (hVec0Len : req0Sb.len = 32 + (redSb.len - 152))
    (hVec1Len : req1Sb.len = 32 + (redSb.len - 152))
    (hVec0 : natSlice req0Sb.n 32 (redSb.len - 152) = natSlice redSb.n 152 (redSb.len - 152))
    (hVec1 : natSlice req1Sb.n 32 (redSb.len - 152) = natSlice redSb.n 152 (redSb.len - 152))
    (hRed : (bwenDualShardReduceProc wLenR outLenR houtR).Returns
      (sizedInputs #[inR0, inR1]) ⟨1#64, sizedOutputs #[outR]⟩)
    (hWork0 : (bwenDualShardWorkerProc wLenW outLenW houtW).Returns
      (sizedInputs #[inW0_0, inW0_1]) ⟨1#64, sizedOutputs #[outW0]⟩)
    (hWork1 : (bwenDualShardWorkerProc wLenW outLenW houtW).Returns
      (sizedInputs #[inW1_0, inW1_1]) ⟨1#64, sizedOutputs #[outW1]⟩) :
    BwenProbOptCertified probSb tolBits := by
  subst inR0; subst inR1; subst inW0_0; subst inW0_1; subst inW1_0; subst inW1_1
  let insR : NativeInputs := sizedInputs #[probSb, redSb]
  let obsR : NativeObs := ⟨1#64, sizedOutputs #[outR]⟩
  let insW : Fin 2 → NativeInputs := fun t =>
    if t.val = 0 then sizedInputs #[probSb, req0Sb] else sizedInputs #[probSb, req1Sb]
  let obsW : Fin 2 → NativeObs := fun t =>
    if t.val = 0 then ⟨1#64, sizedOutputs #[outW0]⟩ else ⟨1#64, sizedOutputs #[outW1]⟩
  have hiR : 1 < insR.size := by simp [insR, sizedInputs]
  have hWork : ∀ t : Fin 2,
      (bwenDualShardWorkerProc wLenW outLenW houtW).Returns (insW t) (obsW t) := fun t => by
    by_cases ht : t.val = 0 <;> simp only [insW, obsW, ht, ↓reduceIte]
    · exact hWork0
    · exact hWork1
  have hrcW : ∀ t : Fin 2, (obsW t).rc = 1#64 := fun t => by
    dsimp only [obsW]; split <;> rfl
  have hiW : ∀ t : Fin 2, 1 < (insW t).size := fun t => by
    dsimp only [insW]; split <;> simp [sizedInputs]
  have hSameProb : ∀ t : Fin 2, (insW t)[0]'(by have := hiW t; omega) = insR[0] := fun t => by
    by_cases ht : t.val = 0 <;> simp only [insW, insR, ht, ↓reduceIte, sizedInputs,
      List.map_toArray, List.map_cons, List.getElem_toArray, List.getElem_cons_zero]
  have hHdrMatch : ∀ t : Fin 2, ∀ outBsW, (obsW t).outs = #[outBsW] →
      outBsW.take bwenDsShardHdrBytes =
        (insR[1].drop (bwenDsRedHdrBytes + t.val * bwenDsShardHdrBytes)).take
          bwenDsShardHdrBytes := by
    intro t outBsW houts
    have hinsR1 : insR[1] = redSb.toList := by simp [insR, sizedInputs]
    rw [hinsR1]
    by_cases ht0 : t.val = 0
    · simp only [obsW, ht0, ↓reduceIte, sizedOutputs, List.map_toArray, List.map_cons,
        List.map_nil] at houts
      have houtEq : outBsW = outW0.toList := (List.cons.inj (congrArg Array.toList houts)).1.symm
      rw [houtEq, ht0, Nat.zero_mul, Nat.add_zero]
      change (outW0.toList.drop 0).take 64 = (redSb.toList.drop 24).take 64
      exact sb_slice_eq (by omega) (by omega) hHdr0
    · have ht1 : t.val = 1 := by have := t.isLt; omega
      simp only [obsW, ht0, ↓reduceIte, sizedOutputs, List.map_toArray, List.map_cons,
        List.map_nil] at houts
      have houtEq : outBsW = outW1.toList := (List.cons.inj (congrArg Array.toList houts)).1.symm
      rw [houtEq, ht1]
      change (outW1.toList.drop 0).take 64 = (redSb.toList.drop 88).take 64
      exact sb_slice_eq (by omega) (by omega) hHdr1
  have hVecMatch : ∀ t : Fin 2,
      ((insW t)[1]'(hiW t)).drop bwenDsReqHdrBytes =
        insR[1].drop (bwenDsRedHdrBytes + 2 * bwenDsShardHdrBytes) := fun t => by
    have hinsR1 : insR[1] = redSb.toList := by simp [insR, sizedInputs]
    rw [hinsR1]
    by_cases ht0 : t.val = 0
    · have hw1 : (insW t)[1]'(hiW t) = req0Sb.toList := by
        simp only [insW, ht0, ↓reduceIte, sizedInputs, List.map_toArray, List.map_cons,
          List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hw1]
      change req0Sb.toList.drop 32 = redSb.toList.drop 152
      exact sb_drop_eq hVec0Len (by omega) hVec0
    · have hw1 : (insW t)[1]'(hiW t) = req1Sb.toList := by
        simp only [insW, ht0, ↓reduceIte, sizedInputs, List.map_toArray, List.map_cons,
          List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hw1]
      change req1Sb.toList.drop 32 = redSb.toList.drop 152
      exact sb_drop_eq hVec1Len (by omega) hVec1
  -- Extract `pws, rwsRed, P` from `compose_workers_and_reduce` without unfolding `probSb`
  obtain ⟨_, wbRed', _, _, hRedWit⟩ := (NativeProc.post_of_returns hRed).2 rfl hiR
  have hrEx : ∃ rwsRed : List (BitVec 64),
      bytes64 rwsRed = insR[1] ∧ (rwsRed.getD 1 0#64).toNat = 2 := by
    rcases hRedWit with ⟨_, rws0, _, _, _, _, _, _, hrB0, _⟩
    have hinsR1 : insR[1] = redSb.toList := by simp [insR, sizedInputs]
    have hrB0' : bytes64 rws0 = redSb.toList := hrB0.trans hinsR1
    have hlen : 8 * rws0.length = redSb.len := by
      have hl := congrArg List.length hrB0'
      rwa [bytes64_length_eq, SizedBytes.toList_length] at hl
    exact ⟨rws0, hrB0, (bytes64_word_toNat_eq_land hrB0' (k := 1) (by omega)).trans hT2⟩
  have hWEx : ∀ t : Fin 2, ∃ (outBsW wbW' : List UInt8),
      (obsW t).outs = #[outBsW] ∧ outBsW = wbW'.take outLenW ∧
      BwenDsWorkerWitness insR[0] ((insW t)[1]'(hiW t)) wbW' := fun t => by
    obtain ⟨outBsW, wbW', h1, h2, h3⟩ :=
      (NativeProc.post_of_returns (hWork t)).2 (hrcW t) (hiW t)
    rw [hSameProb t] at h3
    exact ⟨outBsW, wbW', h1, h2, h3⟩
  let wbW' : Fin 2 → List UInt8 := fun t => Classical.choose (Classical.choose_spec (hWEx t))
  have hWbSpec : ∀ t : Fin 2,
      (wbW' t).take bwenDsShardHdrBytes =
        (insR[1].drop (bwenDsRedHdrBytes + t.val * bwenDsShardHdrBytes)).take
          bwenDsShardHdrBytes ∧
      BwenDsWorkerWitness insR[0] ((insW t)[1]'(hiW t)) (wbW' t) := fun t => by
    have h1 := Classical.choose_spec (Classical.choose_spec (hWEx t))
    have htake : (wbW' t).take bwenDsShardHdrBytes =
        (Classical.choose (hWEx t)).take bwenDsShardHdrBytes := by
      rw [h1.2.1, List.take_take, Nat.min_eq_left houtW64]
    exact ⟨htake.trans (hHdrMatch t _ h1.1), h1.2.2⟩
  obtain ⟨pws, rwsRed, _, P, _, hpBytes, hdecP, hrBytes, _⟩ :=
    compose_workers_and_reduce hRedWit hrEx
      (fun t => (hWbSpec t).2) (fun t => (hWbSpec t).1) hVecMatch
  -- Compose the 3 pure observations directly through `bwen_dual_shard_reduce_sound`!
  have ⟨hU, hT1⟩ := bwen_dual_shard_reduce_sound (T := 2) (houtW64 := houtW64)
    hRed rfl hiR hWork hrcW hiW hSameProb hpBytes hdecP hrBytes
    (by
      obtain ⟨rws0, hr0, hT0⟩ := hrEx
      have heq := bytes64_inj (hrBytes.trans hr0.symm)
      rwa [heq])
    hHdrMatch hVecMatch
  have hinsR0 : insR[0] = probSb.toList := by simp [insR, sizedInputs]
  have hinsR1 : insR[1] = redSb.toList := by simp [insR, sizedInputs]
  have hrSb : bytes64 rwsRed = redSb.toList := hrBytes.trans hinsR1
  have hlenR : 8 * rwsRed.length = redSb.len := by
    have hl := congrArg List.length hrSb
    rwa [bytes64_length_eq, SizedBytes.toList_length] at hl
  have htolEq : rwsRed.getD 0 0#64 = tolBits :=
    BitVec.eq_of_toNat_eq ((bytes64_word0_toNat_eq_land hrSb (by omega)).trans htol)
  dsimp only at hU hT1
  rw [htolEq] at hU hT1
  exact ⟨pws, P, hpBytes.trans hinsR0, hdecP,
    fun j => f64ValRat (((rwsRed.drop (3 + 8 * 2)).take P.p).getD j.val 0#64), hU, hT1⟩

@[expose] public def sbWord64Nat (sb : SizedBytes) (k : Nat) : Nat :=
  Nat.land (Nat.shiftRight sb.n (64 * k)) mask64

@[expose] public def sbWord64 (sb : SizedBytes) (k : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (sbWord64Nat sb k)

@[expose] public def sbU32Word (sb : SizedBytes) (w0 idx : Nat) : Nat :=
  let w := sbWord64Nat sb (w0 + idx / 2)
  if idx % 2 == 0 then w % 2 ^ 32 else w / 2 ^ 32

@[expose] public def sbAllRange (lo : Nat) : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f lo && sbAllRange (lo + 1) k f

@[expose] public def f64BitsZero (b : BitVec 64) : Bool :=
  (b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64

@[expose] public def f64BitsNonneg (b : BitVec 64) : Bool :=
  !f64Sign b || f64BitsZero b

/-- Pure `BitVec 64` box-bound order validator (zero `f64ValRat` kernel unfolding!). -/
@[expose] public def sbBoxPairOk (wLo wHi : BitVec 64) : Bool :=
  let loFin := f64IsFinite wLo
  let hiFin := f64IsFinite wHi
  let loOk := loFin || wLo == 0xFFF0000000000000#64
  let hiOk := hiFin || wHi == 0x7FF0000000000000#64
  loOk && hiOk &&
    (!(loFin && hiFin) ||
     wLo == wHi ||
     (!f64BitsNonneg wLo && f64BitsNonneg wHi) ||
     (f64BitsZero wLo && f64BitsNonneg wHi))

/-- Pure `O(1)`-unfolding `SizedBytes` validator certifying `∃ P, decodeProbWords pws = some P`
for any `bytes64 pws = sb.toList` without unfolding `sb.toList`. -/
@[expose] public def sbDecodeProbOk (sb : SizedBytes) : Bool :=
  if sb.len < 64 || sb.len % 8 != 0 then false
  else
    let magic := sbWord64 sb 0
    let ver := sbWord64 sb 1
    let n := sbWord64Nat sb 2
    let p := sbWord64Nat sb 3
    let ng := sbWord64Nat sb 4
    let flags := sbWord64 sb 5
    let totalBytes := sbWord64Nat sb 7
    let expected := bwenProbBytesSize n p ng
    if !(magic == bwenWireMagic && ver == bwenWireVersion && flags == 0#64 &&
        1 ≤ n && n ≤ bwenMaxDim && 1 ≤ p && p ≤ bwenMaxDim && ng ≤ p &&
        expected != 0 && totalBytes == expected && sb.len == expected) then false
    else
      let offX := 8
      let offY := offX + n * p
      let offLp := offY + n
      let offLn := offLp + p
      let offRho := offLn + p
      let offLo := offRho + p
      let offHi := offLo + p
      let offGPtr := offHi + p
      let offGKind := offGPtr + bwenAlign8 ((ng + 1) * 4) / 8
      let offGW := offGKind + bwenAlign8 (ng * 4) / 8
      let xOk := sbAllRange offX (n * p) (fun k => f64IsFinite (sbWord64 sb k))
      let yOk := sbAllRange offY n (fun k => f64IsFinite (sbWord64 sb k))
      let lpOk := sbAllRange offLp p (fun k =>
        let w := sbWord64 sb k; f64IsFinite w && f64BitsNonneg w)
      let lnOk := sbAllRange offLn p (fun k =>
        let w := sbWord64 sb k; f64IsFinite w && f64BitsNonneg w)
      let rhoOk := sbAllRange offRho p (fun k =>
        let w := sbWord64 sb k; f64IsFinite w && f64BitsNonneg w)
      let boxOk := sbAllRange 0 p (fun j =>
        sbBoxPairOk (sbWord64 sb (offLo + j)) (sbWord64 sb (offHi + j)))
      let grpOk :=
        if ng == 0 then true
        else
          decide (sbU32Word sb offGPtr 0 = 0) &&
          decide (sbU32Word sb offGPtr ng = p) &&
          sbAllRange 0 ng (fun g =>
            decide (sbU32Word sb offGPtr g < sbU32Word sb offGPtr (g + 1)) &&
            (decodeBlockKind (sbU32Word sb offGKind g)).isSome &&
            (let w := sbWord64 sb (offGW + g); f64IsFinite w && f64BitsNonneg w))
      xOk && yOk && lpOk && lnOk && rhoOk && boxOk && grpOk

private theorem sbAllRange_sound {lo cnt : Nat} {f : Nat → Bool}
    (h : sbAllRange lo cnt f = true) : ∀ i, i < cnt → f (lo + i) = true := by
  induction cnt generalizing lo with
  | zero => intro i hi; omega
  | succ k ih =>
    unfold sbAllRange at h
    have ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    cases i with
    | zero => simpa using h0
    | succ i' =>
      have h1 := ih hrest i' (by omega)
      rwa [show lo + 1 + i' = lo + (i' + 1) by omega] at h1

private theorem sbWord64_eq {sb : SizedBytes} {ws : List (BitVec 64)}
    (h : bytes64 ws = sb.toList) {k : Nat} (hk : k < ws.length) :
    ws.getD k 0#64 = sbWord64 sb k := by
  have hw := bytes64_word_toNat_eq_land h hk
  apply BitVec.eq_of_toNat_eq
  have hlt : sbWord64Nat sb k < 2 ^ 64 := by
    unfold sbWord64Nat; rw [land_mask64]; exact Nat.mod_lt _ (by decide)
  unfold sbWord64
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact hw

private theorem f64MagRat_nonneg_local (b : BitVec 64) : 0 ≤ f64MagRat b := by
  have hpowPos : ∀ k : Nat, (0 : Rat) < pow2Nat k := fun k => by
    induction k with
    | zero => decide
    | succ k ih => unfold pow2Nat; exact Rat.mul_pos (by decide) ih
  have hinvNN : ∀ x : Rat, 0 < x → (0 : Rat) ≤ 1 / x := fun x hx => by
    have hmul : (1 / x) * x = 1 := Rat.div_mul_cancel (by grind)
    by_cases h0 : (0 : Rat) ≤ 1 / x
    · exact h0
    · exfalso
      have hneg : 0 < -(1 / x) := by grind
      have hp := Rat.mul_pos hneg hx
      have heq : (-(1 / x)) * x = -((1 / x) * x) := by grind
      rw [heq, hmul] at hp
      exact absurd hp (by decide)
  unfold f64MagRat; dsimp only
  split
  · exact Rat.mul_nonneg Rat.natCast_nonneg (by unfold pow2Z; exact hinvNN _ (hpowPos _))
  · unfold pow2Z
    split
    · exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (hpowPos _))
    · exact Rat.mul_nonneg Rat.natCast_nonneg (hinvNN _ (hpowPos _))

private theorem f64ValRat_zero_of_f64BitsZero {b : BitVec 64}
    (hzero : f64BitsZero b = true) : f64ValRat b = 0 := by
  have hz : (b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 := eq_of_beq hzero
  have he0 : f64Exp b = 0 := by
    unfold f64Exp
    have h1 : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = 0 := by rw [hz]; rfl
    have h2 : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = b.toNat % 2 ^ 63 := by
      have hm : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
      rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    have hm11 : (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 := by decide
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hm11, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
    have hdiv : (b.toNat / 2 ^ 52) % 2 ^ 11 = (b.toNat % 2 ^ 63) / 2 ^ 52 := by
      rw [hpow, Nat.mod_mul_right_div_self]
    rw [hdiv, ← h2, h1]
  have hm0 : f64Mant b = 0 := by
    unfold f64Mant
    have h1 : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = 0 := by rw [hz]; rfl
    have h2 : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = b.toNat % 2 ^ 63 := by
      have hm : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
      rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    have hm52 : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := by decide
    rw [BitVec.toNat_and, hm52, Nat.and_two_pow_sub_one_eq_mod]
    have hpow : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
    have hmod : b.toNat % 2 ^ 52 = (b.toNat % 2 ^ 63) % 2 ^ 52 := by
      rw [hpow, Nat.mod_mul_right_mod]
    rw [hmod, ← h2, h1]
  have hmag0 : f64MagRat b = 0 := by unfold f64MagRat; rw [he0, hm0]; simp
  unfold f64ValRat; rw [hmag0]; split <;> decide

private theorem f64ValRat_nonneg_of_f64BitsNonneg {b : BitVec 64}
    (h : f64BitsNonneg b = true) : 0 ≤ f64ValRat b := by
  unfold f64BitsNonneg at h
  rcases Bool.or_eq_true_iff.mp h with hns | hzero
  · have hs : f64Sign b = false := by cases h1 : f64Sign b <;> simp [h1] at hns ⊢
    unfold f64ValRat; simp [hs, f64MagRat_nonneg_local b]
  · rw [f64ValRat_zero_of_f64BitsZero hzero]; decide

private theorem f64ValRat_nonpos_of_not_f64BitsNonneg {b : BitVec 64}
    (h : (!f64BitsNonneg b) = true) : f64ValRat b ≤ 0 := by
  have hnf : f64BitsNonneg b = false := by cases h1 : f64BitsNonneg b <;> simp [h1] at h ⊢
  unfold f64BitsNonneg at hnf
  have hs : f64Sign b = true := by cases h1 : f64Sign b <;> simp [h1] at hnf ⊢
  unfold f64ValRat; rw [hs]
  have hm := f64MagRat_nonneg_local b
  grind

private theorem sbBoxPairOk_sound {wLo wHi : BitVec 64} (h : sbBoxPairOk wLo wHi = true) :
    (match decodeLoBound wLo, decodeHiBound wHi with
     | some l, some h => optBoundLe l h
     | _, _ => false) = true := by
  unfold sbBoxPairOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hLoOk, hHiOk⟩, hOrd⟩
  unfold decodeLoBound decodeHiBound
  cases hlf : f64IsFinite wLo <;> cases hhf : f64IsFinite wHi
  · simp only [hlf, Bool.false_eq_true, false_or] at hLoOk
    simp only [hhf, Bool.false_eq_true, false_or] at hHiOk
    simp [hLoOk, hHiOk, optBoundLe]
  · simp only [hlf, Bool.false_eq_true, false_or] at hLoOk
    simp [hLoOk, optBoundLe]
  · simp only [hhf, Bool.false_eq_true, false_or] at hHiOk
    simp [hHiOk, optBoundLe]
  · simp only [↓reduceIte, optBoundLe, decide_eq_true_eq]
    simp only [hlf, hhf, Bool.and_self, Bool.not_true, Bool.false_eq_true, false_or] at hOrd
    rcases hOrd with (heq | ⟨hnlo, hnhi⟩) | ⟨hzlo, hnhi⟩
    · subst heq; exact Rat.le_refl
    · exact Rat.le_trans (f64ValRat_nonpos_of_not_f64BitsNonneg hnlo)
        (f64ValRat_nonneg_of_f64BitsNonneg hnhi)
    · rw [f64ValRat_zero_of_f64BitsZero hzlo]
      exact f64ValRat_nonneg_of_f64BitsNonneg hnhi

private theorem decodeProbWords_exists_of_sbDecodeProbOk {sb : SizedBytes} {pws : List (BitVec 64)}
    (hpSb : bytes64 pws = sb.toList) (hok : sbDecodeProbOk sb = true) :
    ∃ P : UnifiedProb, decodeProbWords pws = some P := by
  have hlen : pws.length * 8 = sb.len := by
    have hl := congrArg List.length hpSb
    rw [bytes64_length_eq, SizedBytes.toList_length] at hl
    omega
  unfold sbDecodeProbOk at hok
  split at hok
  · cases hok
  · rename_i hlenOk
    have hge8 : 8 ≤ pws.length := by
      have : ¬(sb.len < 64) := by
        intro hlt; apply hlenOk; simp [hlt]
      omega
    dsimp only at hok
    split at hok
    · cases hok
    · rename_i hhdrNot
      have hhdrB :
          (sbWord64 sb 0 == bwenWireMagic && sbWord64 sb 1 == bwenWireVersion &&
           sbWord64 sb 5 == 0#64 &&
           decide (1 ≤ sbWord64Nat sb 2) && decide (sbWord64Nat sb 2 ≤ bwenMaxDim) &&
           decide (1 ≤ sbWord64Nat sb 3) && decide (sbWord64Nat sb 3 ≤ bwenMaxDim) &&
           decide (sbWord64Nat sb 4 ≤ sbWord64Nat sb 3) &&
           (bwenProbBytesSize (sbWord64Nat sb 2) (sbWord64Nat sb 3) (sbWord64Nat sb 4) != 0) &&
           (sbWord64Nat sb 7 ==
             bwenProbBytesSize (sbWord64Nat sb 2) (sbWord64Nat sb 3) (sbWord64Nat sb 4)) &&
           (sb.len ==
             bwenProbBytesSize (sbWord64Nat sb 2) (sbWord64Nat sb 3) (sbWord64Nat sb 4))) =
            true := by
        cases h : (sbWord64 sb 0 == bwenWireMagic && sbWord64 sb 1 == bwenWireVersion &&
           sbWord64 sb 5 == 0#64 &&
           decide (1 ≤ sbWord64Nat sb 2) && decide (sbWord64Nat sb 2 ≤ bwenMaxDim) &&
           decide (1 ≤ sbWord64Nat sb 3) && decide (sbWord64Nat sb 3 ≤ bwenMaxDim) &&
           decide (sbWord64Nat sb 4 ≤ sbWord64Nat sb 3) &&
           (bwenProbBytesSize (sbWord64Nat sb 2) (sbWord64Nat sb 3) (sbWord64Nat sb 4) != 0) &&
           (sbWord64Nat sb 7 ==
             bwenProbBytesSize (sbWord64Nat sb 2) (sbWord64Nat sb 3) (sbWord64Nat sb 4)) &&
           (sb.len ==
             bwenProbBytesSize (sbWord64Nat sb 2) (sbWord64Nat sb 3) (sbWord64Nat sb 4)))
        · exact absurd (by simp [h]) hhdrNot
        · rfl
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hhdrB
      rcases hhdrB with
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hMag, hVer⟩, hFl⟩, hn1⟩, hnMax⟩, hp1⟩, hpMax⟩, hngLe⟩, hexpNe⟩, htot⟩, hsbExp⟩
      let n := sbWord64Nat sb 2
      let p := sbWord64Nat sb 3
      let ng := sbWord64Nat sb 4
      change 1 ≤ n at hn1; change n ≤ bwenMaxDim at hnMax
      change 1 ≤ p at hp1; change p ≤ bwenMaxDim at hpMax; change ng ≤ p at hngLe
      change bwenProbBytesSize n p ng ≠ 0 at hexpNe
      change sbWord64Nat sb 7 = bwenProbBytesSize n p ng at htot
      change sb.len = bwenProbBytesSize n p ng at hsbExp
      have hw0 := sbWord64_eq hpSb (k := 0) (by omega)
      have hw1 := sbWord64_eq hpSb (k := 1) (by omega)
      have hw2 := bytes64_word_toNat_eq_land hpSb (k := 2) (by omega)
      have hw3 := bytes64_word_toNat_eq_land hpSb (k := 3) (by omega)
      have hw4 := bytes64_word_toNat_eq_land hpSb (k := 4) (by omega)
      have hw5 := sbWord64_eq hpSb (k := 5) (by omega)
      have hw7 := bytes64_word_toNat_eq_land hpSb (k := 7) (by omega)
      have hlenWords : pws.length = bwenProbBytesSize n p ng / 8 := by omega
      have hexpDef : bwenProbBytesSize n p ng =
          (bwenWireHdrBytes + n * p * 8 + n * 8 + p * 40) +
          (if ng > 0 then bwenAlign8 ((ng + 1) * 4) + bwenAlign8 (ng * 4) + ng * 8 else 0) := by
        unfold bwenProbBytesSize
        have hcond : (n == 0 || p == 0 || n > bwenMaxDim || p > bwenMaxDim || ng > p) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
        rw [ite_eq_right (by rw [hcond]; exact Bool.false_ne_true)]
        by_cases hng : ng > 0
        · simp only [hng, ↓reduceIte]; omega
        · simp only [hng, ↓reduceIte, Nat.add_zero]
      have hbaseLe : 8 + n * p + n + 5 * p ≤ pws.length := by
        unfold bwenWireHdrBytes at hexpDef
        split at hexpDef <;> omega
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨⟨⟨⟨hxOk, hyOk⟩, hlpOk⟩, hlnOk⟩, hrhoOk⟩, hboxOk⟩, hgrpOk⟩
      unfold decodeProbWords
      rw [ite_eq_right (by omega)]
      dsimp only
      have hhdrProp : pws.getD 0 0#64 = bwenWireMagic ∧ pws.getD 1 0#64 = bwenWireVersion ∧
          pws.getD 5 0#64 = 0#64 ∧
          1 ≤ (pws.getD 2 0#64).toNat ∧ (pws.getD 2 0#64).toNat ≤ bwenMaxDim ∧
          1 ≤ (pws.getD 3 0#64).toNat ∧ (pws.getD 3 0#64).toNat ≤ bwenMaxDim ∧
          (pws.getD 4 0#64).toNat ≤ (pws.getD 3 0#64).toNat ∧
          bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
            (pws.getD 4 0#64).toNat ≠ 0 ∧
          (pws.getD 7 0#64).toNat =
            bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
              (pws.getD 4 0#64).toNat ∧
          pws.length * 8 =
            bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
              (pws.getD 4 0#64).toNat := by
        rw [hw0, hw1, hw2, hw3, hw4, hw5, hw7]
        exact ⟨hMag, hVer, hFl, hn1, hnMax, hp1, hpMax, hngLe, hexpNe, htot, hlen.trans hsbExp⟩
      rw [dite_eq_left hhdrProp]
      unfold buildUnifiedProbFromValidated
      dsimp only
      have hxOk' : ((List.finRange n).all fun i =>
          (List.finRange p).all fun j =>
            f64IsFinite (pws.getD (8 + j.val * n + i.val) 0#64)) = true := by
        rw [List.all_eq_true]; intro i _
        rw [List.all_eq_true]; intro j _
        have hidx : j.val * n + i.val < n * p := by
          have hmul := Nat.mul_le_mul_right n (show j.val + 1 ≤ p by omega)
          have hj := j.isLt; have hi := i.isLt
          calc j.val * n + i.val < j.val * n + n := by omega
            _ = (j.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ p * n := hmul
            _ = n * p := Nat.mul_comm p n
        have hk := sbAllRange_sound hxOk (j.val * n + i.val) hidx
        rw [sbWord64_eq hpSb (k := 8 + j.val * n + i.val) (by omega)]
        simpa only [Nat.add_assoc] using hk
      have hyOk' : probYOk pws n (8 + n * p) = true := by
        unfold probYOk; rw [List.all_eq_true]; intro i _
        have hk := sbAllRange_sound hyOk i.val i.isLt
        rwa [sbWord64_eq hpSb (k := 8 + n * p + i.val) (by have := i.isLt; omega)]
      have hnnOf : ∀ (off : Nat) (hbound : off + p ≤ pws.length),
          sbAllRange off p
            (fun k => let w := sbWord64 sb k; f64IsFinite w && f64BitsNonneg w) = true →
          probNonnegVecOk pws p off = true := fun off hbound hr => by
        unfold probNonnegVecOk; rw [List.all_eq_true]; intro j _
        have hk := Bool.and_eq_true_iff.mp (sbAllRange_sound hr j.val j.isLt)
        rw [sbWord64_eq hpSb (k := off + j.val) (by have := j.isLt; omega)]
        exact Bool.and_eq_true_iff.mpr
          ⟨hk.1, decide_eq_true (f64ValRat_nonneg_of_f64BitsNonneg hk.2)⟩
      have hlpOk' := hnnOf (8 + n * p + n) (by omega) hlpOk
      have hlnOk' := hnnOf (8 + n * p + n + p) (by omega) hlnOk
      have hrhoOk' := hnnOf (8 + n * p + n + p + p) (by omega) hrhoOk
      have hboxOk' : probBoxOk pws p (8 + n * p + n + p + p + p)
          (8 + n * p + n + p + p + p + p) = true := by
        unfold probBoxOk; rw [List.all_eq_true]; intro j _
        have hk := sbAllRange_sound hboxOk j.val j.isLt
        simp only [Nat.zero_add] at hk
        rw [sbWord64_eq hpSb (k := 8 + n * p + n + p + p + p + j.val) (by have := j.isLt; omega),
            sbWord64_eq hpSb (k := 8 + n * p + n + p + p + p + p + j.val)
              (by have := j.isLt; omega)]
        exact sbBoxPairOk_sound hk
      have hgrpOk' : probGrpOk pws p ng (8 + n * p + n + p + p + p + p + p)
          (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8)
          (8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
            bwenAlign8 (ng * 4) / 8) = true := by
        unfold probGrpOk
        by_cases hng0 : ng = 0
        · have hngT : (ng == 0) = true := beq_iff_eq.mpr hng0
          simp only [hngT, ↓reduceIte, probGPtrFn, probGKindOpt, Option.isSome_some,
            Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨rfl, rfl⟩, ?_⟩
          rw [List.all_eq_true]; intro g _
          have hgLt : g.val < 1 := by simpa only [hngT, ↓reduceIte] using g.isLt
          have hg0 : g.val = 0 := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hg0, beq_self_eq_true, ↓reduceIte,
            Nat.zero_add, show (1 == 0) = false from rfl, Bool.false_eq_true]
          exact decide_eq_true (Nat.lt_of_lt_of_le Nat.zero_lt_one hp1)
        · have hngPos : 0 < ng := by omega
          have hngF : (ng == 0) = false := beq_eq_false_iff_ne.mpr hng0
          change (if (ng == 0) = true then true else _) = true at hgrpOk
          simp only [hngF, Bool.false_eq_true, ↓reduceIte] at hgrpOk ⊢
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hgrpOk
          rcases hgrpOk with ⟨⟨hg0, hglast⟩, hgall⟩
          have halignLe : 8 + n * p + n + 5 * p + bwenAlign8 ((ng + 1) * 4) / 8 +
              bwenAlign8 (ng * 4) / 8 + ng ≤ pws.length := by
            unfold bwenWireHdrBytes at hexpDef
            unfold bwenAlign8 at hexpDef ⊢
            rw [ite_eq_left hngPos] at hexpDef
            omega
          have hu32Eq : ∀ (w0 idx : Nat), w0 + idx / 2 < pws.length →
              getU32Word pws w0 idx = sbU32Word sb w0 idx := fun w0 idx hlt => by
            unfold getU32Word sbU32Word; dsimp only
            rw [bytes64_word_toNat_eq_land hpSb hlt]; rfl
          have hptrLen : ∀ idx, idx ≤ ng →
              8 + n * p + n + p + p + p + p + p + idx / 2 < pws.length := fun idx hle => by
            unfold bwenAlign8 at halignLe; omega
          have hkindLen : ∀ idx, idx < ng →
              8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 + idx / 2 <
                pws.length := fun idx hlt => by
            unfold bwenAlign8 at halignLe ⊢; omega
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · unfold probGPtrFn; simp only [hngF, Bool.false_eq_true, ↓reduceIte]
            rw [hu32Eq _ 0 (hptrLen 0 (by omega))]; exact hg0
          · unfold probGPtrFn; simp only [hngF, Bool.false_eq_true, ↓reduceIte]
            rw [hu32Eq _ ng (hptrLen ng (by omega))]; exact hglast
          · rw [List.all_eq_true]; intro g _
            have hgLt : g.val < ng := by
              simpa only [hngF, Bool.false_eq_true, ↓reduceIte] using g.isLt
            have hgi := sbAllRange_sound hgall g.val hgLt
            simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hgi
            simp only [Bool.and_eq_true, decide_eq_true_eq, probGPtrFn, probGKindOpt,
              hngF, Bool.false_eq_true, ↓reduceIte, Fin.val_castSucc, Fin.val_succ]
            rw [hu32Eq _ g.val (hptrLen g.val (by omega)),
                hu32Eq _ (g.val + 1) (hptrLen (g.val + 1) (by omega)),
                hu32Eq _ g.val (hkindLen g.val hgLt),
                sbWord64_eq hpSb (k := 8 + n * p + n + p + p + p + p + p +
                  bwenAlign8 ((ng + 1) * 4) / 8 + bwenAlign8 (ng * 4) / 8 + g.val)
                  (by omega)]
            exact ⟨⟨hgi.1.1, hgi.1.2⟩, hgi.2.1, f64ValRat_nonneg_of_f64BitsNonneg hgi.2.2⟩
      let n' := (pws.getD 2 0#64).toNat
      let p' := (pws.getD 3 0#64).toNat
      let ng' := (pws.getD 4 0#64).toNat
      have h7 :
          ((List.finRange n').all fun i =>
            (List.finRange p').all fun j =>
              f64IsFinite (pws.getD (8 + j.val * n' + i.val) 0#64)) = true ∧
          probYOk pws n' (8 + n' * p') = true ∧
          probNonnegVecOk pws p' (8 + n' * p' + n') = true ∧
          probNonnegVecOk pws p' (8 + n' * p' + n' + p') = true ∧
          probNonnegVecOk pws p' (8 + n' * p' + n' + p' + p') = true ∧
          probBoxOk pws p' (8 + n' * p' + n' + p' + p' + p')
            (8 + n' * p' + n' + p' + p' + p' + p') = true ∧
          probGrpOk pws p' ng' (8 + n' * p' + n' + p' + p' + p' + p' + p')
            (8 + n' * p' + n' + p' + p' + p' + p' + p' +
              bwenAlign8 ((ng' + 1) * 4) / 8)
            (8 + n' * p' + n' + p' + p' + p' + p' + p' +
              bwenAlign8 ((ng' + 1) * 4) / 8 + bwenAlign8 (ng' * 4) / 8) = true := by
        dsimp only [n', p', ng']
        rw [hw2, hw3, hw4]
        exact ⟨hxOk', hyOk', hlpOk', hlnOk', hrhoOk', hboxOk', hgrpOk'⟩
      rw [dite_eq_left h7]
      exact ⟨_, rfl⟩

@[expose] public def sbL0c1PoolM (certSb : SizedBytes) : Nat :=
  l0c1PoolM (BitVec.ofNat 64 (sbWord64Nat certSb 3))

/-- Certified Best-`M` Rashomon & `M = 1` Global Optimality for an `L0C1` proof-tree certificate
`certSb` checked by `bwenL0CardCheckerProc` (`bwenL0CardCheckerImg`) on `probSb` producing
attested output `outSb` (`<= std3`). -/
@[expose] public def BwenL0C1CheckerCertified (probSb certSb outSb : SizedBytes) : Prop :=
  ∃ (pws cws ows : List (BitVec 64))
    (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64)
    (poolM poolLen : Nat),
    bytes64 pws = probSb.toList ∧
    bytes64 cws = certSb.toList ∧
    bytes64 ows = outSb.toList.take bwenOutHdrBytes ∧
    cws.length ≥ l0c1HdrWords ∧
    cws.getD 0 0#64 = l0c1Magic ∧ cws.getD 1 0#64 = l0c1Version ∧
    cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
    cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
    cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
    f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
    (flagsBit &&& 0xFFFFFFFF00000080#64) = 0#64 ∧
    poolM = l0c1PoolM flagsBit ∧ 1 ≤ poolM ∧ poolM ≤ l0c1MaxM ∧
    (if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧ 0 < f64ValRat dminBit
     else dminBit = 0#64) ∧
    1 ≤ poolLen ∧ poolLen ≤ poolM ∧
    ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
    f64IsFinite (ows.getD 1 0#64) = true ∧
    f64IsFinite (ows.getD 2 0#64) = true ∧
    f64IsFinite (ows.getD 3 0#64) = true ∧
    ows.getD 4 0#64 = 0#64 ∧
    0 < (ows.getD 5 0#64).toNat ∧
    ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
    ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
    ∃ P : UnifiedProb, decodeProbWords pws = some P ∧
      kBit.toNat ≤ P.p ∧
      (∀ j : Fin P.p, f64IsFinite (cws.getD (l0c1HdrWords + j.val) 0#64) = true) ∧
      ∃ pHiWs pBetaWs : List (BitVec 64),
        bytes64 pHiWs = (outSb.toList.drop bwenOutHdrBytes).take (8 * poolM) ∧
        bytes64 pBetaWs =
          (outSb.toList.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
        pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
        PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
        let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
        let compId : Fin P.p → Nat := fun j =>
          if l0c1HasCompDist flagsBit then
            (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
          else 0
        let pool := decodePool P.p pHiWs pBetaWs poolLen
        L0C1ValidProb P lam0 flagsBit nCompsBit.toNat compId ∧
        L0C1PoolValid P lam0 flagsBit kBit.toNat (f64ValRat dminBit) compId poolM pool ∧
        (∀ β : RVec P.p, L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
          (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
          pool.len = poolM ∧ 0 < poolM ∧
            pool.pHi (poolM - 1) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
            unifiedL0Obj P lam0 (pool.beta (poolM - 1)) - unifiedL0Obj P lam0 β ≤
              f64ValRat tolBit) ∧
        (∀ a : Nat, a < pool.len →
          ∀ β : RVec P.p, L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
            suppEq β (pool.beta a) →
            pool.pHi a - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
              unifiedL0Obj P lam0 (pool.beta a) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) ∧
        (∀ f : Fin poolM → RVec P.p,
          (∀ i : Fin poolM, L0C1Feas P flagsBit kBit.toNat (f64ValRat dminBit) compId (f i)) →
          (∀ i j : Fin poolM, i ≠ j → ¬ suppEq (f i) (f j)) →
          pool.len = poolM)

/-- **`O(1)` Kernel Bridge for Verified `L0C1` Proof-Tree Checker (`<= std3`):**
Lifts `bwenL0CardCheckerProc.Returns` directly via `l0_card_checker_rashomon_sound` to
`BwenL0C1CheckerCertified probSb certSb outSb` with ZERO byte unfolding! -/
public theorem bwenL0C1CheckerCertified_of_returns_eq {workLen outLen : Nat}
    {hout : outLen ≤ workLen}
    {in0 in1 out0 probSb certSb outSb : SizedBytes}
    (h0 : in0 = probSb) (h1 : in1 = certSb) (ho : out0 = outSb)
    (hprobOk : sbDecodeProbOk probSb = true)
    (hNoShard : l0c1IsSharded (sbWord64 certSb 3) = false)
    (houtHdrFit : bwenOutHdrBytes ≤ outLen)
    (houtFit : bwenOutHdrBytes + 8 * sbL0c1PoolM certSb +
      8 * (sbL0c1PoolM certSb * sbWord64Nat probSb 3) ≤ outLen)
    (hret : (bwenL0CardCheckerProc workLen outLen hout).Returns
      (sizedInputs #[in0, in1]) ⟨1#64, sizedOutputs #[out0]⟩) :
    BwenL0C1CheckerCertified probSb certSb outSb := by
  subst in0; subst in1; subst out0
  have hi : 1 < (sizedInputs #[probSb, certSb]).size := by simp [sizedInputs]
  obtain ⟨_, outBs0, wb0, houts0, houtEq0, hW0⟩ := NativeProc.post_of_returns hret
  obtain ⟨pws, cws, ows, _, _, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
    poolLen, poolM, _, hpB, hcB, hows0, hcLen, hMag, hVer, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    hTolF, hTolNN, hFMask, hMDef, hM1, hMM, _, _, hDmOk, howL, how0, how1, how2, how3, how4, how5,
    how6, how7, hpl1, hplM, _⟩ := hW0 rfl hi
  have hpSb : bytes64 pws = probSb.toList := by simpa [sizedInputs] using hpB
  have hcSb : bytes64 cws = certSb.toList := by simpa [sizedInputs] using hcB
  obtain ⟨P, hdecP⟩ := decodeProbWords_exists_of_sbDecodeProbOk hpSb hprobOk
  have houtBs0Eq : outBs0 = outSb.toList := by
    have h1 : #[outBs0] = #[outSb.toList] := by simpa [sizedOutputs] using houts0.symm
    exact (List.cons.inj (congrArg Array.toList h1)).1
  have htakeHdr0 : outSb.toList.take bwenOutHdrBytes = wb0.take bwenOutHdrBytes := by
    rw [← houtBs0Eq, houtEq0, List.take_take, Nat.min_eq_left houtHdrFit]
  have hPoolMSb : sbL0c1PoolM certSb = poolM := by
    have hw3 := bytes64_word_toNat_eq_land hcSb (k := 3) (by unfold l0c1HdrWords at hcLen; omega)
    have hbv3 : cws.getD 3 0#64 = BitVec.ofNat 64 (sbWord64Nat certSb 3) := by
      apply BitVec.eq_of_toNat_eq
      have hlt : sbWord64Nat certSb 3 < 2 ^ 64 := by
        unfold sbWord64Nat; rw [land_mask64]; exact Nat.mod_lt _ (by decide)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      exact hw3
    rw [hMDef, ← hFlagsW, hbv3]; rfl
  have hNoShCws : l0c1IsSharded (cws.getD 3 0#64) = false := by
    rw [sbWord64_eq hcSb (k := 3) (by unfold l0c1HdrWords at hcLen; omega)]; exact hNoShard
  have hNoShF : l0c1IsSharded flagsBit = false := by rwa [← hFlagsW]
  refine ⟨pws, cws, ows, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit, poolM, poolLen,
    hpSb, hcSb, htakeHdr0 ▸ hows0, hcLen, hMag, hVer, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
    hTolF, hTolNN, hFMask.1, hMDef, hM1, hMM, hDmOk, hpl1, hplM, howL, how0, how1, how2, how3,
    how4, how5 hNoShF, how6, how7, P, hdecP, ?_⟩
  have ⟨h3lt, hpEq⟩ := decodeProbWords_p_eq hdecP
  have hpSbEq : sbWord64Nat probSb 3 = P.p :=
    (bytes64_word_toNat_eq_land hpSb (k := 3) h3lt).symm.trans hpEq
  have hFitP : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen := by
    rw [← hPoolMSb, ← hpSbEq]; exact houtFit
  obtain ⟨outBs, ows', pHiWs, pBetaWs, tolBit', flagsBit', kBit', dminBit', nCompsBit', _,
    poolLen', _, houts, hows', hpHi, hpBeta, _, _, _, hTolW', hFlagsW', hKW', hDmW', hNcW', _,
    _, _, _, _, _, _, _, _, _, hkLeP, _, _, _, _, _, _, _, _, how6', _,
    hpHiL, hpBetaL, _, _, hPFin, hValid, hLamF, hPV, hDom, hPerS, hComp⟩ :=
    l0_card_checker_rashomon_sound workLen outLen hout hi hpB hdecP hcB
      (hMDef.trans (congrArg l0c1PoolM hFlagsW.symm)) hNoShCws hFitP hret rfl
  have houtEq : outBs = outSb.toList := by
    have h1 : #[outBs] = #[outSb.toList] := by simpa [sizedOutputs] using houts.symm
    exact (List.cons.inj (congrArg Array.toList h1)).1
  have howsEq : ows' = ows := bytes64_inj (hows'.trans (houtEq ▸ (htakeHdr0 ▸ hows0).symm))
  subst howsEq
  have hplEq : poolLen' = poolLen := by
    have h6 : BitVec.ofNat 64 poolLen' = BitVec.ofNat 64 poolLen := how6'.symm.trans how6
    have hm1 := hMM
    have h1 := congrArg BitVec.toNat h6
    unfold l0c1MaxM at hm1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  subst hplEq
  have hTEq : tolBit' = tolBit := hTolW'.symm.trans hTolW
  have hFEq : flagsBit' = flagsBit := hFlagsW'.symm.trans hFlagsW
  have hKEq : kBit' = kBit := hKW'.symm.trans hKW
  have hDEq : dminBit' = dminBit := hDmW'.symm.trans hDmW
  have hNEq : nCompsBit' = nCompsBit := hNcW'.symm.trans hNcW
  subst hTEq; subst hFEq; subst hKEq; subst hDEq; subst hNEq
  exact ⟨hkLeP, hLamF, pHiWs, pBetaWs, houtEq ▸ hpHi, houtEq ▸ hpBeta, hpHiL, hpBetaL, hPFin,
    hValid, hPV, hDom, hPerS, hComp⟩

@[expose] public def sbWord64Z (sb : SizedBytes) (k : Nat) : BitVec 64 :=
  if 8 * (k + 1) ≤ sb.len then sbWord64 sb k else 0#64

private theorem sbWord64Z_eq {sb : SizedBytes} {ws : List (BitVec 64)}
    (h : bytes64 ws = sb.toList) (k : Nat) : ws.getD k 0#64 = sbWord64Z sb k := by
  have hlen : 8 * ws.length = sb.len := by
    have hl := congrArg List.length h; rwa [bytes64_length_eq, SizedBytes.toList_length] at hl
  unfold sbWord64Z
  by_cases hk : k < ws.length
  · rw [ite_eq_left (by omega)]; exact sbWord64_eq h hk
  · rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)]; rfl

@[expose] public def sbL0c1OpBodyWords (n p : Nat) (sb : SizedBytes)
    (tag : BitVec 64) (pos : Nat) : Nat :=
  if tag = 1#64 then 1 + 2 * (sbWord64Z sb pos).toNat
  else if tag = 2#64 then 1
  else if tag = 3#64 || tag = 4#64 then 2 + (sbWord64Z sb (pos + 1)).toNat
  else if tag = 5#64 then 2
  else if tag = 6#64 || tag = 7#64 || tag = 8#64 then 0
  else if tag = 9#64 || tag = 10#64 then 1 + n
  else if tag = 11#64 then 2 + (sbWord64Z sb (pos + 1)).toNat + n
  else if tag = 12#64 then 2 + (sbWord64Z sb (pos + 1)).toNat
  else if tag = 13#64 then let t := (sbWord64Z sb (pos + 1)).toNat; 2 + t + t * n
  else if tag = 14#64 then
    let t := (sbWord64Z sb (pos + 1)).toNat; 3 + t + (sbWord64Z sb (pos + 2)).toNat + t * n
  else if tag = 15#64 then
    let mode := sbWord64Z sb pos
    if mode = 2#64 then 3 + n + 2 * (sbWord64Z sb (pos + 2)).toNat
    else 2 + (if mode = 0#64 then n else 0)
  else if tag = 16#64 then 2 + bwenAlign8 p / 8
  else 0

@[expose] public def sbL0c1DeferPosAux (n p : Nat) (sb : SizedBytes) : Nat → Nat → List Nat
  | 0, _ => []
  | ev + 1, pos =>
    let tag := sbWord64Z sb pos; let bp := pos + 1
    let rest := sbL0c1DeferPosAux n p sb ev (bp + sbL0c1OpBodyWords n p sb tag bp)
    if tag = 16#64 then bp :: rest else rest

@[expose] public def sbL0c1DeferPos (n p : Nat) (sb : SizedBytes) : List Nat :=
  let fl := sbWord64Z sb 3
  if !l0c1HasShardDefer fl then []
  else sbL0c1DeferPosAux n p sb (sbWord64Z sb 7).toNat (l0c1StreamStart p fl)

@[expose] public def sbL0c1ShardHdrMatches (p : Nat) (rootSb shardSb : SizedBytes) : Bool :=
  let rf := sbWord64Z rootSb 3; let sf := sbWord64Z shardSb 3
  (sbWord64Z shardSb 2 == sbWord64Z rootSb 2) && (l0c1CoreFlags sf == l0c1CoreFlags rf) &&
  (sbWord64Z shardSb 4 == sbWord64Z rootSb 4) && (sbWord64Z shardSb 5 == sbWord64Z rootSb 5) &&
  sbAllRange 0 p (fun j => sbWord64Z shardSb (l0c1HdrWords + j) ==
    sbWord64Z rootSb (l0c1HdrWords + j)) &&
  (!l0c1HasCompDist rf || sbAllRange 0 p (fun j =>
    sbWord64Z shardSb (l0c1HdrWords + p + j) == sbWord64Z rootSb (l0c1HdrWords + p + j)))

@[expose] public def sbL0c1ShardInitMatchesPos (p : Nat) (rootSb shardSb : SizedBytes)
    (bp : Nat) : Bool :=
  let sf := sbWord64Z shardSb 3
  let ht := l0c1HdrWords + p + (if l0c1HasCompDist sf then p else 0)
  l0c1HasShardInit sf && (sbWord64Z shardSb ht == sbWord64Z rootSb (bp + 1)) &&
  sbAllRange 0 (bwenAlign8 p / 8) (fun w =>
    sbWord64Z shardSb (ht + 1 + w) == sbWord64Z rootSb (bp + 2 + w))

private theorem sbL0c1DeferPos_sound {n p : Nat} {sb : SizedBytes} {cws : List (BitVec 64)}
    (hc : bytes64 cws = sb.toList) :
    l0c1DeferredNodes n p cws = (sbL0c1DeferPos n p sb).map (l0c1DeferNodeAt p cws) := by
  have haux : ∀ nev pos, l0c1ExtractDefersAux n p cws nev pos =
      (sbL0c1DeferPosAux n p sb nev pos).map (l0c1DeferNodeAt p cws) := by
    intro nev; induction nev with
    | zero => intro _; rfl
    | succ k ih =>
      intro pos
      have hbw : ∀ t q, l0c1OpBodyWords n p cws t q = sbL0c1OpBodyWords n p sb t q := fun t q => by
        unfold l0c1OpBodyWords sbL0c1OpBodyWords; simp only [sbWord64Z_eq hc]
      unfold l0c1ExtractDefersAux sbL0c1DeferPosAux; dsimp only
      rw [sbWord64Z_eq hc pos, hbw, ih]; split <;> simp
  unfold l0c1DeferredNodes sbL0c1DeferPos; dsimp only
  rw [sbWord64Z_eq hc 3, sbWord64Z_eq hc 7]; split
  · rfl
  · exact haux _ _

@[expose] public def sbL0c1ParShardOk (p poolM : Nat)
    (rootCertSb rootOutSb shardCertSb shardOutSb : SizedBytes) (bp : Nat) : Bool :=
  l0c1HasShardInit (sbWord64Z shardCertSb 3) && !l0c1HasShardDefer (sbWord64Z shardCertSb 3) &&
  sbL0c1ShardHdrMatches p rootCertSb shardCertSb &&
  sbL0c1ShardInitMatchesPos p rootCertSb shardCertSb bp &&
  decide (bwenOutHdrBytes + 8 * poolM + 8 * (poolM * p) ≤ shardOutSb.len) &&
  (natSlice shardOutSb.n 48 8 == natSlice rootOutSb.n 48 8) &&
  (natSlice shardOutSb.n bwenOutHdrBytes (8 * poolM) ==
    natSlice rootOutSb.n bwenOutHdrBytes (8 * poolM)) &&
  (natSlice shardOutSb.n (bwenOutHdrBytes + 8 * poolM) (8 * (poolM * p)) ==
    natSlice rootOutSb.n (bwenOutHdrBytes + 8 * poolM) (8 * (poolM * p)))

/-- **Certified Parallel Multi-Shard `L0C1` Frontier-Forest Best-`M` Rashomon Optimality** over
`ℚ^p` AND EVERY `[ArchimedeanField R]` (`ℝ^p`), `S ≥ 2` shards (`0` concurrency axioms). -/
@[expose] public def BwenL0C1ParFrontierCertified (probSb rootCertSb rootOutSb : SizedBytes) :
    Prop :=
  ∃ (pws rootCws ows pHiWs pBetaWs : List (BitVec 64)) (P : UnifiedProb) (poolM poolLen : Nat),
    bytes64 pws = probSb.toList ∧ decodeProbWords pws = some P ∧
    bytes64 rootCws = rootCertSb.toList ∧ poolM = l0c1PoolM (rootCws.getD 3 0#64) ∧
    l0c1HasShardInit (rootCws.getD 3 0#64) = false ∧
    l0c1HasShardDefer (rootCws.getD 3 0#64) = true ∧
    2 ≤ (l0c1DeferredNodes P.n P.p rootCws).length ∧
    bytes64 ows = rootOutSb.toList.take bwenOutHdrBytes ∧
    bytes64 pHiWs = (rootOutSb.toList.drop bwenOutHdrBytes).take (8 * poolM) ∧
    bytes64 pBetaWs =
      (rootOutSb.toList.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
    ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = 0#64 ∧
    ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧ ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
    pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
    1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
    let flagsBit := rootCws.getD 3 0#64
    let lam0 : RVec P.p := fun j => f64ValRat (rootCws.getD (l0c1HdrWords + j.val) 0#64)
    let compId : Fin P.p → Nat := fun j =>
      if l0c1HasCompDist flagsBit then (rootCws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0
    let cfg := l0c1ToParSpec P lam0 flagsBit (rootCws.getD 4 0#64).toNat
      (f64ValRat (rootCws.getD 5 0#64)) compId
    let pool := decodePool P.p pHiWs pBetaWs poolLen
    ParTopMRashomonOpt P cfg poolM pool (f64ValRat (rootCws.getD 2 0#64)) ∧
    ∀ {R : Type} [ArchimedeanField R],
      ParTopMRashomonOptR (R := R) P cfg poolM pool (f64ValRat (rootCws.getD 2 0#64))

/-- **`O(1)` Zero-Concurrency-Axiom Parallel `L0C1` Frontier-Forest Kernel Bridge (`<= std3`):**
Composes `T_root` and `S ≥ 2` concurrent worker observations via `l0_topm_frontier_union_sound`. -/
public theorem bwenL0C1ParFrontierCertified_of_returns {S rWorkLen rOutLen wWorkLen wOutLen : Nat}
    {hROut : rOutLen ≤ rWorkLen} {hWOut : wOutLen ≤ wWorkLen}
    {probSb rootCertSb rootOutSb : SizedBytes}
    (shardCertSbs shardOutSbs : Fin S → SizedBytes) (hS2 : 2 ≤ S)
    (hprobOk : sbDecodeProbOk probSb = true)
    (hRootOk : l0c1HasShardInit (sbWord64Z rootCertSb 3) = false ∧
      l0c1HasShardDefer (sbWord64Z rootCertSb 3) = true ∧
      (sbL0c1DeferPos (sbWord64Nat probSb 2) (sbWord64Nat probSb 3) rootCertSb).length = S ∧
      bwenOutHdrBytes + 8 * sbL0c1PoolM rootCertSb +
        8 * (sbL0c1PoolM rootCertSb * sbWord64Nat probSb 3) ≤
        min rOutLen (min wOutLen rootOutSb.len))
    (hShAll : (List.finRange S).all (fun s =>
      sbL0c1ParShardOk (sbWord64Nat probSb 3) (sbL0c1PoolM rootCertSb) rootCertSb rootOutSb
        (shardCertSbs s) (shardOutSbs s)
        ((sbL0c1DeferPos (sbWord64Nat probSb 2) (sbWord64Nat probSb 3) rootCertSb).getD s.val 0))
      = true)
    (hRootRet : (bwenL0CardCheckerProc rWorkLen rOutLen hROut).Returns
      (sizedInputs #[probSb, rootCertSb]) ⟨1#64, sizedOutputs #[rootOutSb]⟩)
    (hShRet : ∀ s : Fin S, (bwenL0CardCheckerProc wWorkLen wOutLen hWOut).Returns
      (sizedInputs #[probSb, shardCertSbs s]) ⟨1#64, sizedOutputs #[shardOutSbs s]⟩) :
    BwenL0C1ParFrontierCertified probSb rootCertSb rootOutSb := by
  rcases hRootOk with ⟨hRootNoInit, hRootDef, hSLen, hMinFit⟩
  have hiR : 1 < (sizedInputs #[probSb, rootCertSb]).size := by simp [sizedInputs]
  have hiW : ∀ s : Fin S, 1 < (sizedInputs #[probSb, shardCertSbs s]).size := fun _ => by
    simp [sizedInputs]
  obtain ⟨_, _, _, _, _, hRW⟩ := NativeProc.post_of_returns hRootRet
  obtain ⟨pws, rootCws, _, _, _, _, _, _, _, _, _, _, poolM, _, hpB, hRootB, _, hrcLen, _, _, _,
    hFlW, _, _, _, _, _, _, _, hMDef, _⟩ := hRW rfl hiR
  have hpSb : bytes64 pws = probSb.toList := by simpa [sizedInputs] using hpB
  have hRootSb : bytes64 rootCws = rootCertSb.toList := by simpa [sizedInputs] using hRootB
  obtain ⟨P, hdecP⟩ := decodeProbWords_exists_of_sbDecodeProbOk hpSb hprobOk
  have ⟨h3lt, hnEq, hpEq⟩ := decodeProbWords_np_eq hdecP
  have hnSb : sbWord64Nat probSb 2 = P.n :=
    (bytes64_word_toNat_eq_land hpSb (k := 2) (by omega)).symm.trans hnEq
  have hpSbNat : sbWord64Nat probSb 3 = P.p :=
    (bytes64_word_toNat_eq_land hpSb (k := 3) h3lt).symm.trans hpEq
  have hPoolMSb : sbL0c1PoolM rootCertSb = poolM := by
    rw [hMDef, ← hFlW, sbWord64_eq hRootSb (k := 3) (by unfold l0c1HdrWords at hrcLen; omega)]; rfl
  have hMRoot : poolM = l0c1PoolM (rootCws.getD 3 0#64) := by rw [hMDef, ← hFlW]
  have hShCwsEx : ∀ s : Fin S, ∃ scws : List (BitVec 64),
      bytes64 scws = (sizedInputs #[probSb, shardCertSbs s])[1]'(hiW s) := fun s => by
    obtain ⟨_, _, _, _, _, hSW⟩ := NativeProc.post_of_returns (hShRet s)
    obtain ⟨_, scws, _, _, _, _, _, _, _, _, _, _, _, _, _, hScB, _⟩ := hSW rfl (hiW s)
    exact ⟨scws, hScB⟩
  let shardCws : Fin S → List (BitVec 64) := fun s => Classical.choose (hShCwsEx s)
  have hShB : ∀ s, bytes64 (shardCws s) = (sizedInputs #[probSb, shardCertSbs s])[1]'(hiW s) :=
    fun s => Classical.choose_spec (hShCwsEx s)
  have hShSb : ∀ s : Fin S, bytes64 (shardCws s) = (shardCertSbs s).toList := fun s => by
    simpa [sizedInputs] using hShB s
  have hShOk : ∀ s : Fin S, sbL0c1ParShardOk P.p poolM rootCertSb rootOutSb (shardCertSbs s)
      (shardOutSbs s) ((sbL0c1DeferPos P.n P.p rootCertSb)[s.val]'(by
        rw [← hnSb, ← hpSbNat]; omega)) = true := fun s => by
    have h1 := List.all_eq_true.mp hShAll s (List.mem_finRange s)
    rw [hnSb, hpSbNat, hPoolMSb, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [← hnSb, ← hpSbNat]; omega), Option.getD_some] at h1
    exact h1
  have hDefEq := sbL0c1DeferPos_sound (n := P.n) (p := P.p) hRootSb
  have hSLen' : S = (l0c1DeferredNodes P.n P.p rootCws).length := by
    rw [hDefEq, List.length_map, ← hnSb, ← hpSbNat]; exact hSLen.symm
  rw [hPoolMSb, hpSbNat] at hMinFit
  have hShParts : ∀ s : Fin S,
      l0c1HasShardInit ((shardCws s).getD 3 0#64) = true ∧
      l0c1HasShardDefer ((shardCws s).getD 3 0#64) = false ∧
      l0c1InitNode P.p ((shardCws s).getD 3 0#64) (shardCws s) =
        (l0c1DeferredNodes P.n P.p rootCws)[s.val]'(by omega) ∧
      L0C1ShardMatchesRoot P.p poolM rootCws (shardCws s) rootOutSb.toList
        (shardOutSbs s).toList := fun s => by
    have hk := hShOk s
    simp only [sbL0c1ParShardOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      decide_eq_true_eq] at hk
    rcases hk with ⟨⟨⟨⟨⟨⟨⟨hIn, hNd⟩, hHd⟩, hInM⟩, hSL⟩, hEqLen⟩, hEqPHi⟩, hEqPB⟩
    have hInC : l0c1HasShardInit ((shardCws s).getD 3 0#64) = true := by
      rw [sbWord64Z_eq (hShSb s) 3]; exact hIn
    have hNdC : l0c1HasShardDefer ((shardCws s).getD 3 0#64) = false := by
      rw [sbWord64Z_eq (hShSb s) 3]; exact hNd
    refine ⟨hInC, hNdC, ?_, ?_⟩
    · simp only [sbL0c1ShardInitMatchesPos, Bool.and_eq_true, beq_iff_eq] at hInM
      simp only [hDefEq, List.getElem_map]; unfold l0c1InitNode l0c1DeferNodeAt
      simp only [hInC, ↓reduceIte]; congr 1
      · funext j; unfold l0c1ByteOfWords
        have hw := beq_iff_eq.mp (sbAllRange_sound hInM.2 (j.val / 8)
          (by unfold bwenAlign8; have := j.isLt; omega))
        simp only [Nat.zero_add] at hw
        simp only [sbWord64Z_eq (hShSb s), sbWord64Z_eq hRootSb]; rw [hw]
      · simp only [sbWord64Z_eq (hShSb s), sbWord64Z_eq hRootSb]; exact hInM.1.2
    · simp only [sbL0c1ShardHdrMatches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hHd
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
        sb_slice_eq (by omega) (by omega) hEqPHi,
        sb_slice_eq (by omega) (by omega) hEqPB,
        sb_slice_eq (by unfold bwenOutHdrBytes at hSL; omega)
          (by unfold bwenOutHdrBytes at hMinFit; omega) hEqLen⟩
      · rw [sbWord64Z_eq (hShSb s) 2, sbWord64Z_eq hRootSb 2]; exact hHd.1.1.1.1.1
      · rw [sbWord64Z_eq (hShSb s) 3, sbWord64Z_eq hRootSb 3]; exact hHd.1.1.1.1.2
      · rw [sbWord64Z_eq (hShSb s) 4, sbWord64Z_eq hRootSb 4]; exact hHd.1.1.1.2
      · rw [sbWord64Z_eq (hShSb s) 5, sbWord64Z_eq hRootSb 5]; exact hHd.1.1.2
      · intro j; have hj := beq_iff_eq.mp (sbAllRange_sound hHd.1.2 j.val j.isLt)
        simp only [Nat.zero_add] at hj; rw [sbWord64Z_eq (hShSb s), sbWord64Z_eq hRootSb]; exact hj
      · intro hcd j; rw [sbWord64Z_eq hRootSb 3] at hcd
        rcases hHd.2 with hno | hall
        · rw [hcd] at hno; cases hno
        · have hj := beq_iff_eq.mp (sbAllRange_sound hall j.val j.isLt)
          simp only [Nat.zero_add] at hj
          rw [sbWord64Z_eq (hShSb s), sbWord64Z_eq hRootSb]; exact hj
  obtain ⟨outBs, ows, pHiWs, pBetaWs, poolLen, houts, hows, hpHi, hpBeta, howL, how0, how4,
    how6, how7, hpHiL, hpBetaL, hpl1, hplM, hPFin, hOptQ, hOptR⟩ :=
    l0_card_checker_frontier_forest_sound.{0} hiR hpB hdecP hRootB hMRoot
      (by rw [sbWord64Z_eq hRootSb 3]; exact hRootNoInit)
      (by rw [sbWord64Z_eq hRootSb 3]; exact hRootDef) (by omega) hRootRet rfl hSLen'
      (fun _ => wWorkLen) (fun _ => wOutLen) (fun _ => hWOut)
      (fun s => sizedInputs #[probSb, shardCertSbs s])
      (fun s => ⟨1#64, sizedOutputs #[shardOutSbs s]⟩) shardCws hiW (fun _ => by simp [sizedInputs])
      hShB (fun s => (hShParts s).1) (fun s => (hShParts s).2.1) (fun s => (hShParts s).2.2.1)
      (fun _ => by omega) hShRet (fun _ => rfl) fun s rB wB hR hW => by
        have hrEq : rB = rootOutSb.toList := by symm; simpa [sizedOutputs] using hR
        have hwEq : wB = (shardOutSbs s).toList := by symm; simpa [sizedOutputs] using hW
        subst hrEq; subst hwEq; exact (hShParts s).2.2.2
  have houtEq : outBs = rootOutSb.toList := by symm; simpa [sizedOutputs] using houts
  subst houtEq
  exact ⟨pws, rootCws, ows, pHiWs, pBetaWs, P, poolM, poolLen, hpSb, hdecP, hRootSb, hMRoot,
    by rw [sbWord64Z_eq hRootSb 3]; exact hRootNoInit,
    by rw [sbWord64Z_eq hRootSb 3]; exact hRootDef,
    by omega, hows, hpHi, hpBeta, howL, how0, how4, how6, how7, hpHiL, hpBetaL,
    hpl1, hplM, hPFin, hOptQ, fun {_} _ => hOptR⟩

end MultiShardAndL0C1Bridges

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

def mkDsProcExpr (procName : Name) (workLen outLen : Nat) : MetaM Expr := do
  let hout ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit outLen, mkNatLit workLen])
  return mkApp3 (mkConst procName) (mkNatLit workLen) (mkNatLit outLen) hout

def extractReturnsOfPost (what : String) (hPost : Expr) : MetaM Expr := do
  let_expr NativeProc.post_of_returns _ _ _ hRet := hPost.consumeMData
    | throwError "{what}: expected NativeProc.post_of_returns, got{indentExpr hPost}"
  return hRet

def l0c1CheckerWorkBytesHost (n p poolM maxDepth : Nat) : Nat :=
  let stride := Cases.align8 p
  64 + poolM * 8 + poolM * p * 8 + 80 + 312 + 2 * n * 8 + p * 8 + stride +
    maxDepth * stride + maxDepth * 8 + 16 * stride + 16 * n * 8 +
    128 * 8 + 32 * 8 + 16 * p * 8 + 16 * 64 * 16 + p * 8 + p * 8

def closeL0C1CheckerGoal (probSbE certSbE : Expr) : MetaM Expr := do
  let (_, probBA) ← evalSizedBytes probSbE
  let (_, certBA) ← evalSizedBytes certSbE
  let (n, p, _) := parseProbDims probBA
  unless certBA.size >= 64 do throwError "native_bwen_l0c1_check: cert < 64 B"
  let flags2 := Cases.readU64LE certBA 24
  let poolM := max 1 (((flags2 >>> 8) &&& 255).toNat)
  let maxD := max 1 (min (p + 2) (((flags2 >>> 16) &&& 65535).toNat))
  let obbtExtra := if (flags2 &&& 8) != 0 then p * 8 else 0
  let workLen := max 512 (l0c1CheckerWorkBytesHost n p poolM maxD + obbtExtra)
  let outLen := Cases.bwenOutHdrBytes + 8 * poolM + 8 * poolM * p
  let procE ← mkDsProcExpr ``bwenL0CardCheckerProc workLen outLen
  let (res, hPost) ← LeanQbe.Attest.runExec procE #[probBA, certBA]
  unless res.rc == 1 && res.outputs.size == 1 do
    throwError "native_bwen_l0c1_check: rejected (rc={res.rc})"
  let parts ← Tier1.PostKit.destructNativePost hPost 2 (some 1)
  let some outSbs := parts.outSbs? | throwError "native_bwen_l0c1_check: missing out"
  let out0E := outSbs[0]!
  let hRet ← extractReturnsOfPost "l0c1_check" hPost
  let sbTy := mkConst ``SizedBytes
  let h0 := Tier1.PostKit.mkDefEqRefl sbTy parts.inSbs[0]! probSbE
  let h1 := Tier1.PostKit.mkDefEqRefl sbTy parts.inSbs[1]! certSbE
  let ho ← mkEqRefl out0E
  let hprobOk ← mkDecideProof
    (← mkAppM ``Eq #[← mkAppM ``sbDecodeProbOk #[probSbE], mkConst ``true])
  let hNoShard ← mkDecideProof
    (← mkAppM ``Eq #[← mkAppM ``LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs.l0c1IsSharded
      #[← mkAppM ``sbWord64 #[certSbE, mkNatLit 3]], mkConst ``false])
  let houtHdrFit ← mkDecideProof (← mkAppM ``LE.le #[mkConst ``bwenOutHdrBytes, mkNatLit outLen])
  let poolME ← mkAppM ``sbL0c1PoolM #[certSbE]
  let probPE ← mkAppM ``sbWord64Nat #[probSbE, mkNatLit 3]
  let fitLhs ← mkAppM ``HAdd.hAdd
    #[← mkAppM ``HAdd.hAdd #[mkConst ``bwenOutHdrBytes, ← mkAppM ``HMul.hMul #[mkNatLit 8, poolME]],
      ← mkAppM ``HMul.hMul #[mkNatLit 8, ← mkAppM ``HMul.hMul #[poolME, probPE]]]
  let houtFit ← mkDecideProof (← mkAppM ``LE.le #[fitLhs, mkNatLit outLen])
  mkAppM ``Exists.intro #[out0E,
    ← mkAppM ``bwenL0C1CheckerCertified_of_returns_eq
      #[h0, h1, ho, hprobOk, hNoShard, houtHdrFit, houtFit, hRet]]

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
  let vk ← LeanQbe.Attest.isVerifiedKernelMode
  let isNatObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  let isIntObs (n : Name) : Bool := (n.toString.splitOn "_interp_obs").length > 1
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
    if vk then
      unless (axs.filter isObs).isEmpty do
        throwError "{thm}: expected 0 obs axioms (<= std3), got {axs}"
      for ax in axs do
        unless allowedStd3Axioms.contains ax do throwError "{thm}: unexpected axiom {ax}"
    else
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
  have hwn : (pws.getD 2 0#64).toNat = 1 :=
    (bytes64_word_toNat_eq_land hp (k := 2) (by omega)).trans rfl
  have hwp : (pws.getD 3 0#64).toNat = 1 :=
    (bytes64_word_toNat_eq_land hp (k := 3) (by omega)).trans rfl
  have hwng : (pws.getD 4 0#64).toNat = 0 :=
    (bytes64_word_toNat_eq_land hp (k := 4) (by omega)).trans rfl
  have hpW : ∀ k (v : BitVec 64), k < pws.length →
      Nat.land (Nat.shiftRight demoBadGapProbSb.n (64 * k)) mask64 = v.toNat →
      pws.getD k 0#64 = v := fun k v hk hv =>
    BitVec.eq_of_toNat_eq ((bytes64_word_toNat_eq_land hp hk).trans hv)
  have hwX := hpW 8 0x3ff0000000000000#64 (by omega) rfl
  have hwY := hpW 9 0x3ff0000000000000#64 (by omega) rfl
  have hwLp := hpW 10 0#64 (by omega) rfl; have hwLn := hpW 11 0#64 (by omega) rfl
  have hwRho := hpW 12 0#64 (by omega) rfl
  have hwLo := hpW 13 0xfff0000000000000#64 (by omega) rfl
  have hwHi := hpW 14 0x7ff0000000000000#64 (by omega) rfl
  have hwtol : cws.getD 0 0#64 = 0x3fd0000000000000#64 :=
    BitVec.eq_of_toNat_eq (by rw [bytes64_word_toNat_eq_land hc (k := 0) (by omega)]; rfl)
  have hwb0 : cws.getD 2 0#64 = 0#64 :=
    BitVec.eq_of_toNat_eq (by rw [bytes64_word_toNat_eq_land hc (k := 2) (by omega)]; rfl)
  have hf0 : f64ValRat 0#64 = 0 := f64ValRat_zero
  have hf1 : f64ValRat 0x3ff0000000000000#64 = 1 := by
    unfold f64ValRat f64MagRat
    rw [show f64Sign 0x3ff0000000000000#64 = false from rfl,
      show f64Exp 0x3ff0000000000000#64 = 1023 from rfl,
      show f64Mant 0x3ff0000000000000#64 = 0 from rfl]
    change ((2 ^ 52 : Nat) : Rat) * pow2Z (-52) = 1
    rw [← pow2Nat_eq_natCast 52, show pow2Z (-52) = 1 / pow2Nat 52 from rfl]
    have hpos : (0 : Rat) < pow2Nat 52 := pow2Nat_pos 52; grind
  have hfQuarter : f64ValRat 0x3fd0000000000000#64 = 1 / 4 := by
    unfold f64ValRat f64MagRat
    rw [show f64Sign 0x3fd0000000000000#64 = false from rfl,
      show f64Exp 0x3fd0000000000000#64 = 1021 from rfl,
      show f64Mant 0x3fd0000000000000#64 = 0 from rfl]
    change ((2 ^ 52 : Nat) : Rat) * pow2Z (-54) = 1 / 4
    have h52 : pow2Z (-52) = 4 * pow2Z (-54) := by
      have h1 : pow2Z (-52) = 2 * pow2Z (-53) := by
        rw [show (-52 : Int) = -53 + 1 by decide]; exact pow2Z_add_one (-53)
      have h2 : pow2Z (-53) = 2 * pow2Z (-54) := by
        rw [show (-53 : Int) = -54 + 1 by decide]; exact pow2Z_add_one (-54)
      rw [h1, h2]; grind
    have h1 : ((2 ^ 52 : Nat) : Rat) * pow2Z (-52) = 1 := by
      rw [← pow2Nat_eq_natCast 52, show pow2Z (-52) = 1 / pow2Nat 52 from rfl]
      have hpos : (0 : Rat) < pow2Nat 52 := pow2Nat_pos 52; grind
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
        have hnp : (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat = 1 := by rw [hwn, hwp]
        refine ⟨hwn, hwp, hwng, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i j; have hi0 : i.val = 0 := by have h := i.isLt; dsimp only at h; omega
          have hj0 : j.val = 0 := by have h := j.isLt; dsimp only at h; omega
          dsimp only; rw [show 8 + j.val * (pws.getD 2 0#64).toNat + i.val = 8 by
            rw [hj0, hi0]; omega, hwX, hf1]
        · intro i; have hi0 : i.val = 0 := by have h := i.isLt; dsimp only at h; omega
          dsimp only; rw [show 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat + i.val = 9
            by omega, hwY, hf1]
        · intro j; have hj0 : j.val = 0 := by have h := j.isLt; dsimp only at h; omega
          dsimp only; rw [show 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
            (pws.getD 2 0#64).toNat + j.val = 10 by omega, hwLp, hf0]
        · intro j; have hj0 : j.val = 0 := by have h := j.isLt; dsimp only at h; omega
          dsimp only; rw [show 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
            (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + j.val = 11 by omega, hwLn, hf0]
        · intro j; have hj0 : j.val = 0 := by have h := j.isLt; dsimp only at h; omega
          dsimp only; rw [show 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
            (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + j.val = 12
            by omega, hwRho, hf0]
        · intro j; have hj0 : j.val = 0 := by have h := j.isLt; dsimp only at h; omega
          dsimp only; rw [show 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
            (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            (pws.getD 3 0#64).toNat + j.val = 13 by omega, hwLo]; rfl
        · intro j; have hj0 : j.val = 0 := by have h := j.isLt; dsimp only at h; omega
          dsimp only; rw [show 8 + (pws.getD 2 0#64).toNat * (pws.getD 3 0#64).toNat +
            (pws.getD 2 0#64).toNat + (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat +
            (pws.getD 3 0#64).toNat + (pws.getD 3 0#64).toNat + j.val = 14 by omega, hwHi]; rfl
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
      rw [hPgk g]; dsimp only; rw [hfin1 _ hPp, hPlp, hPln, hPrho]
      split <;> simp [ratSq] <;> grind
  unfold UnifiedProb.unifiedObj normSq UnifiedProb.res vecSub UnifiedProb.matVec at hsub
  rw [hfin1 _ hPn, hfin1 _ hPn, hfin1 _ heff1, hfin1 _ heff1, hpen0, hpen0, hfin1 _ hPp,
    hfin1 _ hPp, hPy, hPX, htolEq.1] at hsub
  dsimp only at hsub; rw [htolEq.2, hf0] at hsub; unfold ratSq at hsub; grind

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
