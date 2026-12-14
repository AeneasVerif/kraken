/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2FpKit
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.Tier2PreNormRate`: Tier-2 `GrpFrobOk` Precompute-Norms WP (`<= std3`)

Verifies `bwen_vsolv_precompute_norms` against `bwenVsolvPrecomputeNormsTier2Spec`, delivering:
- `ColNormHiOk P sb'.cnhWs` (unchanged from Tier 1),
- `ColNorm2Ok` + `ColNorm2Tier2Ok P sb'.cn2Ws`, and
- `GrpFrobOk P M_X sb'.gfrobWs` (`∑_{j ∈ g} ‖X_j‖₂² ≤ grp_frob[g] ≤ 64 n p M_X² + 66 p`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem f64ValRat_zero0' : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero

private theorem rat_abs_nn {a : Rat} (h : 0 ≤ a) : a.abs = a := by
  rw [rat_abs_eq]; simp [h]

private theorem pow2Z_neg_nat' (k : Nat) (hk : 0 < k) :
    pow2Z (-(k : Int)) = 1 / ((2 ^ k : Nat) : Rat) := by
  have hlt : ¬((0 : Int) ≤ -(k : Int)) := by omega
  unfold pow2Z
  simp only [hlt, ↓reduceIte, Int.neg_neg, Int.toNat_natCast, pow2Nat_eq_natCast]

private theorem pow2Z_pos_nat' (k : Nat) : pow2Z (k : Int) = ((2 ^ k : Nat) : Rat) := by
  rw [pow2Z_ofNat, pow2Nat_eq_natCast]

private theorem dim_le_pow2Z20 {m : Nat} (h : m ≤ bwenMaxDim) : (m : Rat) ≤ pow2Z 20 := by
  unfold bwenMaxDim at h
  have h20 : pow2Z 20 = ((1048576 : Nat) : Rat) := pow2Z_pos_nat' 20
  rw [h20]; exact Rat.natCast_le_natCast.mpr h

private theorem ratSq_le_pow2Z200 {M_X : Rat} (h0 : 0 ≤ M_X) (h100 : M_X ≤ pow2Z 100) :
    ratSq M_X ≤ pow2Z 200 := by
  have h := rat_sq_le_sq_of_abs_le (a := M_X) (b := pow2Z 100)
    (by rw [rat_abs_nn h0, rat_abs_nn (Rat.le_of_lt (pow2Z_pos 100))]; exact h100)
  have h200 : ratSq (pow2Z 100) = pow2Z 200 := by unfold ratSq; rw [← pow2Z_add]; rfl
  rwa [h200] at h

private theorem four_u64_le_tenth : 4 * u64 ≤ 1 / 10 := by
  unfold u64; have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -6 by omega)
  have h2 : pow2Z (-6) = 1 / 64 := pow2Z_neg_nat' 6 (by omega)
  rw [h2] at h1; grind

private theorem four_eta64_le_tenth : 4 * eta64 ≤ 1 / 10 := by
  unfold eta64; have h1 := pow2Z_le_of_le (show (-1075 : Int) ≤ -6 by omega)
  have h2 : pow2Z (-6) = 1 / 64 := pow2Z_neg_nat' 6 (by omega)
  rw [h2] at h1; grind

private theorem twenty_n_MX2_le_pow2Z230 {n : Nat} {M_X : Rat}
    (hn : n ≤ bwenMaxDim) (h0 : 0 ≤ M_X) (h100 : M_X ≤ pow2Z 100) :
    20 * (n : Rat) * ratSq M_X + 23 ≤ pow2Z 230 := by
  have hn20 := dim_le_pow2Z20 hn
  have hMX2 := ratSq_le_pow2Z200 h0 h100
  have h1 := Rat.mul_le_mul_of_nonneg_right hn20 (ratSq_nonneg M_X)
  have h2 := Rat.mul_le_mul_of_nonneg_left hMX2 (Rat.le_of_lt (pow2Z_pos 20))
  rw [← pow2Z_add] at h2
  have h32 : pow2Z 5 = (32 : Rat) := pow2Z_pos_nat' 5
  have h3 : 20 * pow2Z (20 + 200) ≤ pow2Z 225 := by
    have hle : (20 : Rat) ≤ pow2Z 5 := by rw [h32]; grind
    have hm := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt (pow2Z_pos 220))
    rw [← pow2Z_add] at hm; grind
  have h23 : (23 : Rat) ≤ pow2Z 225 :=
    Rat.le_trans (by rw [h32]; grind : (23 : Rat) ≤ pow2Z 5) (pow2Z_le_of_le (by omega))
  have h226 : 2 * pow2Z 225 = pow2Z 226 := by rw [← pow2Z_add_one]; rfl
  have h230 : pow2Z 226 ≤ pow2Z 230 := pow2Z_le_of_le (by omega)
  grind

/-! ## 4. Tier-2 `bwen_vsolv_precompute_norms` Spec (`GrpFrobOk`) & WP Proof -/

/-- Tier-2 column-norm accuracy predicate directly on `UnifiedProb`. -/
@[expose] public def ColNorm2Tier2Ok (P : UnifiedProb) (cn2Ws : List (BitVec 64)) : Prop :=
  cn2Ws.length = P.p ∧
  ∀ j : Fin P.p,
    let w := cn2Ws.getD j.val 0#64
    f64IsFinite w = true ∧ 0 ≤ f64ValRat w ∧
    (f64ValRat w - P.colSq j).abs ≤ 2 * (P.n : Rat) * u64 * P.colSq j + 2 * (P.n : Rat) * eta64

/-- Certified Frobenius group-Lipschitz predicate for `st->grp_frob[0..effNg)`. -/
@[expose] public def GrpFrobOk (P : UnifiedProb) (M_X : Rat) (gfrobWs : List (BitVec 64)) : Prop :=
  gfrobWs.length = P.effNg ∧
  ∀ g : Fin P.effNg,
    let w := gfrobWs.getD g.val 0#64
    f64IsFinite w = true ∧
    rangeSum (P.g0 g) (P.g1 g) (fun j => P.colSq j) ≤ f64ValRat w ∧
    f64ValRat w ≤ 64 * (P.n : Rat) * (P.p : Rat) * ratSq M_X + 66 * (P.p : Rat)

/-- Strengthened contract for `bwen_vsolv_precompute_norms` adding `GrpFrobOk` and
`ColNorm2Tier2Ok` while preserving the original `bwenVsolvPrecomputeNormsSpec` postconditions. -/
@[expose] public def bwenVsolvPrecomputeNormsTier2Spec : Spec [i64, i64] [.bool] :=
  fun (probPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
        st'.pBeta = st.pBeta → st'.pTheta = st.pTheta → st'.pScreen = st.pScreen →
        st'.pColNorm2 = st.pColNorm2 → st'.pColNormHi = st.pColNormHi →
        st'.pGrpFrob = st.pGrpFrob → st'.pR = st.pR → st'.pWork2n = st.pWork2n →
        st'.pBetaPrev = st.pBetaPrev → st'.pBetaTmp = st.pBetaTmp →
        st'.pRTmp = st.pRTmp → st'.iters = st.iters →
        st'.cert.D_lo = st.cert.D_lo → st'.cert.P_hi = st.cert.P_hi →
        st'.cert.gap_hi = st.cert.gap_hi → st'.cert.rad_hi = st.cert.rad_hi →
        sb'.betaWs = sb.betaWs → sb'.thetaWs = sb.thetaWs → sb'.scrBs = sb.scrBs →
        sb'.rWs = sb.rWs → sb'.w2nWs = sb.w2nWs → sb'.betaPrevWs = sb.betaPrevWs →
        sb'.betaTmpWs = sb.betaTmpWs → sb'.rTmpWs = sb.rTmpWs →
        VsolvBufsWf P.n P.p P.ng st' sb' →
        (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st' sb' ⋆ R) m' →
        ((∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) → ok = true) →
        (ok = true →
          ColNormHiOk P sb'.cnhWs ∧
          (∀ (loVal hiVal : RVec P.p)
            (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
            (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j),
            (∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) →
            ColNorm2Ok (P.toBwenProblem loVal hiVal hlo hhi hcurv) sb'.cn2Ws) ∧
          ((∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) →
            ColNorm2Tier2Ok P sb'.cn2Ws) ∧
          (∀ M_X : Rat, 0 ≤ M_X → M_X ≤ pow2Z 100 →
            (∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ M_X) →
            GrpFrobOk P M_X sb'.gfrobWs)) →
        Q (ok, ()) m'

private theorem wp_join_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs m', P xs m' → J xs m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', P xs m' →
      wp Γ Q X ((bodies (J, ())).get Member.here xs) m') :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group P hbody hentry

private theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry

private def probRestMem (p : BitVec 64) (ps : BwenProbStruct) : Mem 64 → Prop :=
  array64 (p + 32#64) [ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
  array64 (p + 88#64) [ps.pGroupKind, ps.pGroupW]

private theorem bwenProbMem_split_norms (p : BitVec 64) (ps : BwenProbStruct) :
    BwenProbMem p ps =
      (cell64 p ps.n ⋆ cell64 (p + 8#64) ps.p ⋆ cell64 (p + 16#64) ps.nGroups ⋆
        cell64 (p + 24#64) ps.pX ⋆ cell64 (p + 80#64) ps.pGroupPtr ⋆ probRestMem p ps) := by
  unfold BwenProbMem BwenProbStruct.toWords probRestMem
  rw [array64_split_at p _ 4 (by simp), array64_split_add p _ 4 6 (by simp),
    array64_split_add p _ 10 1 (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change ((cell64 p ps.n ⋆ (cell64 (p + 8#64) ps.p ⋆
      (cell64 (p + 8#64 + 8#64) ps.nGroups ⋆ (cell64 (p + 8#64 + 8#64 + 8#64) ps.pX ⋆ emp)))) ⋆
      (array64 (p + 32#64) [ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
        ((cell64 (p + 80#64) ps.pGroupPtr ⋆ emp) ⋆
          array64 (p + 88#64) [ps.pGroupKind, ps.pGroupW]))) = _
  rw [show p + 8#64 + 8#64 = p + 16#64 by wnf_omega,
    show p + 16#64 + 8#64 = p + 24#64 by wnf_omega, sep_emp, sep_emp]
  fperm

private def stateRestMem (p : BitVec 64) (s : BwenVsolvStateStruct) : Mem 64 → Prop :=
  array64 p [s.cert.D_lo, s.cert.P_hi, s.cert.gap_hi, s.cert.rad_hi] ⋆
  array64 (p + 48#64)
    [s.cert.certified, s.cert.screenedCount, s.cert.errCode, s.pBeta, s.pTheta, s.pScreen] ⋆
  array64 (p + 120#64) [s.pR, s.pWork2n, s.pBetaPrev, s.pBetaTmp, s.pRTmp, s.iters]

private theorem bwenVsolvStateMem_split_norms (p : BitVec 64) (s : BwenVsolvStateStruct) :
    BwenVsolvStateMem p s =
      (cell64 (p + 32#64) s.cert.tmp_lo ⋆ cell64 (p + 40#64) s.cert.tmp_hi ⋆
        cell64 (p + 96#64) s.pColNorm2 ⋆ cell64 (p + 104#64) s.pColNormHi ⋆
        cell64 (p + 112#64) s.pGrpFrob ⋆ stateRestMem p s) := by
  unfold BwenVsolvStateMem BwenVsolvStateStruct.toWords BwenCertOutStruct.toWords stateRestMem
  rw [array64_split_at p _ 4 (by simp), array64_split_add p _ 4 2 (by simp),
    array64_split_add p _ 6 6 (by simp), array64_split_add p _ 12 3 (by simp)]
  simp only [List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero]
  change (array64 p [s.cert.D_lo, s.cert.P_hi, s.cert.gap_hi, s.cert.rad_hi] ⋆
      ((cell64 (p + 32#64) s.cert.tmp_lo ⋆ (cell64 (p + 32#64 + 8#64) s.cert.tmp_hi ⋆ emp)) ⋆
       (array64 (p + 48#64)
          [s.cert.certified, s.cert.screenedCount, s.cert.errCode, s.pBeta, s.pTheta, s.pScreen] ⋆
        ((cell64 (p + 96#64) s.pColNorm2 ⋆
          (cell64 (p + 96#64 + 8#64) s.pColNormHi ⋆
            (cell64 (p + 96#64 + 8#64 + 8#64) s.pGrpFrob ⋆ emp))) ⋆
         array64 (p + 120#64) [s.pR, s.pWork2n, s.pBetaPrev, s.pBetaTmp, s.pRTmp, s.iters])))) = _
  rw [show p + 32#64 + 8#64 = p + 40#64 by wnf_omega,
    show p + 96#64 + 8#64 = p + 104#64 by wnf_omega,
    show p + 104#64 + 8#64 = p + 112#64 by wnf_omega, sep_emp, sep_emp]
  fperm

private def setTmp (s : BwenVsolvStateStruct) (lo hi : BitVec 64) : BwenVsolvStateStruct :=
  { s with cert := { s.cert with tmp_lo := lo, tmp_hi := hi } }

private def setNormBufs (sb : VsolvBufs) (cn2 cnh gf : List (BitVec 64)) : VsolvBufs :=
  { sb with cn2Ws := cn2, cnhWs := cnh, gfrobWs := gf }

private def PreNormCtx (n : Nat) (etaN inv1mcHi : BitVec 64) : Prop :=
  ∃ nuHi denomLo coeffHi oneMcLo : BitVec 64,
    (n : Rat) * u64 ≤ f64ValRat nuHi ∧
    f64ValRat denomLo ≤ 1 - f64ValRat nuHi ∧
    0 < f64ValRat denomLo ∧
    f64ValRat nuHi / f64ValRat denomLo ≤ f64ValRat coeffHi ∧
    ((n : Rat) * eta64) / f64ValRat denomLo ≤ f64ValRat etaN ∧
    f64ValRat oneMcLo ≤ 1 - f64ValRat coeffHi ∧
    0 < f64ValRat oneMcLo ∧
    1 / f64ValRat oneMcLo ≤ f64ValRat inv1mcHi ∧
    0 ≤ f64ValRat inv1mcHi

private def PreNormGood (n : Nat) (etaN inv1mcHi : BitVec 64) : Prop :=
  f64IsFinite etaN = true ∧ f64IsFinite inv1mcHi = true ∧
  0 ≤ f64ValRat etaN ∧ f64ValRat etaN ≤ 1 ∧
  0 ≤ f64ValRat inv1mcHi ∧ f64ValRat inv1mcHi ≤ 2 ∧
  PreNormCtx n etaN inv1mcHi

private theorem colNormSq_le_of_vsolv_dot {n : Nat} {a : RVec n}
    {c2 etaN inv1mcHi sumHi c2Hi : BitVec 64}
    (hctx : PreNormCtx n etaN inv1mcHi)
    (hX : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat c2 - normSq a).abs ≤ (ratPow (1 + u64) d - 1) * normSq a + c_eta * eta64)
    (hSum : f64ValRat c2 + f64ValRat etaN ≤ f64ValRat sumHi)
    (hMul : f64ValRat inv1mcHi * f64ValRat sumHi ≤ f64ValRat c2Hi) :
    normSq a ≤ f64ValRat c2Hi := by
  obtain ⟨nuHi, denomLo, coeffHi, oneMcLo, hnu, hden, hdenPos, hcoeff, hetaN,
    honeMc, honeMcPos, hinv, hinvNN⟩ := hctx
  obtain ⟨hnu_lt1, hcf, heta_bd⟩ := norm_coeff_hi_bound hnu hden hdenPos hcoeff
  obtain ⟨dX, cX, hdX, hcX, hbdX⟩ := hX
  have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heta0 : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have hpowX : ratPow (1 + u64) dX ≤ ratPow (1 + u64) n :=
    ratPow_mono_of_ge_one (by grind) hdX
  have hgam := one_add_pow_sub_one_le_gamma hu0 n hnu_lt1
  unfold highamGamma at hgam
  have hpow_n : ratPow (1 + u64) n ≤ 1 / (1 - (n : Rat) * u64) := by
    have hne : 1 - (n : Rat) * u64 ≠ 0 := by grind
    have heq : ((n : Rat) * u64) / (1 - (n : Rat) * u64) + 1 = 1 / (1 - (n : Rat) * u64) := by
      grind
    grind
  have hcx_le : cX * eta64 ≤ f64ValRat etaN := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hpowX hpow_n)
      (Rat.natCast_nonneg (a := n))
    have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hcX h1) heta0
    have heq : (n : Rat) * (1 / (1 - (n : Rat) * u64)) * eta64 =
        ((n : Rat) * eta64) / (1 - (n : Rat) * u64) := by grind
    grind
  have hna_nn : 0 ≤ normSq a := normSq_nonneg a
  have hmul_na := Rat.mul_le_mul_of_nonneg_right
    (show ratPow (1 + u64) dX - 1 ≤ f64ValRat coeffHi by grind) hna_nn
  rw [rat_abs_le_iff] at hbdX
  have h1mc_na : f64ValRat oneMcLo * normSq a ≤ f64ValRat c2 + f64ValRat etaN := by
    have h1 := Rat.mul_le_mul_of_nonneg_right honeMc hna_nn; grind
  have h1 := Rat.mul_le_mul_of_nonneg_left h1mc_na
    (rat_div_nonneg (a := (1 : Rat)) (by decide) honeMcPos)
  have h2 : (1 / f64ValRat oneMcLo) * (f64ValRat oneMcLo * normSq a) = normSq a := by
    have hne : f64ValRat oneMcLo ≠ 0 := by grind
    grind
  have hsum_nn : 0 ≤ f64ValRat c2 + f64ValRat etaN := by
    have := Rat.mul_nonneg (Rat.le_of_lt honeMcPos) hna_nn; grind
  have h3 := Rat.mul_le_mul_of_nonneg_right hinv hsum_nn
  have h4 := Rat.mul_le_mul_of_nonneg_left hSum hinvNN
  grind

private def NormsMem (probPtr stPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (st : BwenVsolvStateStruct) (grpPtrMem Rconst : Mem 64 → Prop)
    (tmpLo tmpHi : BitVec 64) (cn2Ws cnhWs gfrobWs : List (BitVec 64)) (m0 : Mem 64) : Prop :=
  (cell64 probPtr ps.n ⋆ cell64 (probPtr + 8#64) ps.p ⋆
   cell64 (probPtr + 16#64) ps.nGroups ⋆ cell64 (probPtr + 24#64) ps.pX ⋆
   cell64 (probPtr + 80#64) ps.pGroupPtr ⋆
   cell64 (stPtr + 32#64) tmpLo ⋆ cell64 (stPtr + 40#64) tmpHi ⋆
   cell64 (stPtr + 96#64) st.pColNorm2 ⋆ cell64 (stPtr + 104#64) st.pColNormHi ⋆
   cell64 (stPtr + 112#64) st.pGrpFrob ⋆
   array64 ps.pX pb.xWs ⋆ array64 st.pColNorm2 cn2Ws ⋆
   array64 st.pColNormHi cnhWs ⋆ array64 st.pGrpFrob gfrobWs ⋆
   grpPtrMem ⋆ Rconst) m0

private c0_subexpr! normsLoop1Sub from bwen_vsolv_precompute_norms_body at
  [to_group, body 0, to_group, body 0]

private c0_subexpr! normsLoop2Sub from normsLoop1Sub at
  [to_group, body 0, to_jnz, jnzF]

private theorem frob_step_bound {n p k : Nat} {M_X acc sq : Rat}
    (hn : n ≤ bwenMaxDim) (hp : p ≤ bwenMaxDim) (hk : k < p)
    (hMX0 : 0 ≤ M_X) (hMX100 : M_X ≤ pow2Z 100)
    (hacc0 : 0 ≤ acc) (hsq0 : 0 ≤ sq)
    (haccLe : acc ≤ ratPow (1 + 4 * u64) k * ((k : Rat) * (20 * (n : Rat) * ratSq M_X + 23)))
    (hsqLe : sq ≤ 20 * (n : Rat) * ratSq M_X + 22) :
    acc + sq ≤ pow2Z 800 ∧
    (acc + sq) + 4 * u64 * (acc + sq).abs + 4 * eta64 ≤
      ratPow (1 + 4 * u64) (k + 1) *
        (((k + 1 : Nat) : Rat) * (20 * (n : Rat) * ratSq M_X + 23)) := by
  have hp20 := dim_le_pow2Z20 hp
  have h4uP : 4 * (p : Rat) * u64 ≤ 1 / 2 := by
    have h4 : (4 : Rat) * pow2Z 20 * u64 = pow2Z (-31) := by
      unfold u64
      have h4eq : (4 : Rat) = pow2Z 2 := (pow2Z_pos_nat' 2).symm
      rw [h4eq, ← pow2Z_add, ← pow2Z_add]; rfl
    have hm := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 4)) (Rat.le_of_lt u64_pos)
    have hle := pow2Z_le_of_le (show (-31 : Int) ≤ -1 by omega)
    rw [pow2Z_neg_one] at hle; grind
  have h4uk : (k : Rat) * (4 * u64) < 1 := by
    have hkp : (k : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt hk)
    have hm := Rat.mul_le_mul_of_nonneg_right hkp (by have := u64_pos; grind : 0 ≤ 4 * u64)
    grind
  have hgam := one_add_pow_sub_one_le_gamma (by have := u64_pos; grind : 0 ≤ 4 * u64) k h4uk
  unfold highamGamma at hgam
  have hpow2 : ratPow (1 + 4 * u64) k ≤ 2 := by
    have hden : 0 < 1 - (k : Rat) * (4 * u64) := by grind
    have h1 : (k : Rat) * (4 * u64) ≤ 1 / 2 := by
      have hkp : (k : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt hk)
      have hm := Rat.mul_le_mul_of_nonneg_right hkp (by have := u64_pos; grind : 0 ≤ 4 * u64)
      grind
    have h2 : (k : Rat) * (4 * u64) / (1 - (k : Rat) * (4 * u64)) ≤ 1 := by
      rw [rat_div_le_iff hden]; grind
    grind
  have hpow1 : 1 ≤ ratPow (1 + 4 * u64) k := by
    have := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + 4 * u64) (Nat.zero_le k)
    rwa [ratPow_zero] at this
  have h4eta1 : 4 * eta64 ≤ 1 := by have := four_eta64_le_tenth; grind
  have hBnn : 0 ≤ 20 * (n : Rat) * ratSq M_X + 23 := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 20)
      (Rat.natCast_nonneg (a := n))) (ratSq_nonneg M_X)
    grind
  have hsumLe800 : acc + sq ≤ pow2Z 800 := by
    have hB := twenty_n_MX2_le_pow2Z230 hn hMX0 hMX100
    have hkp : (k : Rat) ≤ pow2Z 20 :=
      Rat.le_trans (Rat.natCast_le_natCast.mpr (Nat.le_of_lt hk)) hp20
    have hacc252 : acc ≤ pow2Z 252 := by
      have h1 := Rat.mul_le_mul_of_nonneg_right hpow2
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) hBnn)
      have h2 := Rat.mul_le_mul_of_nonneg_right hkp hBnn
      have h3 := Rat.mul_le_mul_of_nonneg_left hB (Rat.le_of_lt (pow2Z_pos 20))
      rw [← pow2Z_add] at h3
      have h251 : 2 * pow2Z (20 + 230) = pow2Z 251 := by rw [← pow2Z_add_one]; rfl
      have h252 : pow2Z 251 ≤ pow2Z 252 := pow2Z_le_of_le (by omega)
      grind
    have hsq230 : sq ≤ pow2Z 230 := by grind
    have h252b : pow2Z 230 ≤ pow2Z 252 := pow2Z_le_of_le (by omega)
    have h253 : 2 * pow2Z 252 = pow2Z 253 := by rw [← pow2Z_add_one]; rfl
    have h800 : pow2Z 253 ≤ pow2Z 800 := pow2Z_le_of_le (by omega)
    grind
  refine ⟨hsumLe800, ?_⟩
  rw [rat_abs_nn (by grind : 0 ≤ acc + sq)]
  have hstep1 : acc + sq + 4 * u64 * (acc + sq) + 4 * eta64 ≤
      (1 + 4 * u64) * (acc + sq + 1) := by
    have := u64_pos; grind
  have hstep2 : acc + sq + 1 ≤
      ratPow (1 + 4 * u64) k * (((k + 1 : Nat) : Rat) * (20 * (n : Rat) * ratSq M_X + 23)) := by
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
    rw [hcast]
    have h1 := Rat.mul_le_mul_of_nonneg_right hpow1 hBnn
    grind
  have hstep3 := Rat.mul_le_mul_of_nonneg_left hstep2 (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
  rw [ratPow_succ]; grind

private theorem frob_final_le {n p sz : Nat} {M_X : Rat}
    (hp : p ≤ bwenMaxDim) (hsz : sz ≤ p) :
    ratPow (1 + 4 * u64) sz * ((sz : Rat) * (20 * (n : Rat) * ratSq M_X + 23)) ≤
      64 * (n : Rat) * (p : Rat) * ratSq M_X + 66 * (p : Rat) := by
  have hp20 := dim_le_pow2Z20 hp
  have h4uP : 4 * (p : Rat) * u64 ≤ 1 / 2 := by
    have h4 : (4 : Rat) * pow2Z 20 * u64 = pow2Z (-31) := by
      unfold u64
      have h4eq : (4 : Rat) = pow2Z 2 := (pow2Z_pos_nat' 2).symm
      rw [h4eq, ← pow2Z_add, ← pow2Z_add]; rfl
    have hm := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 4)) (Rat.le_of_lt u64_pos)
    have hle := pow2Z_le_of_le (show (-31 : Int) ≤ -1 by omega)
    rw [pow2Z_neg_one] at hle; grind
  have hszp : (sz : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hsz
  have h4usz : (sz : Rat) * (4 * u64) ≤ 1 / 2 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hszp (by have := u64_pos; grind : 0 ≤ 4 * u64)
    grind
  have hgam := one_add_pow_sub_one_le_gamma (by have := u64_pos; grind : 0 ≤ 4 * u64) sz (by grind)
  unfold highamGamma at hgam
  have hpow2 : ratPow (1 + 4 * u64) sz ≤ 2 := by
    have hden : 0 < 1 - (sz : Rat) * (4 * u64) := by grind
    have h2 : (sz : Rat) * (4 * u64) / (1 - (sz : Rat) * (4 * u64)) ≤ 1 := by
      rw [rat_div_le_iff hden]; grind
    grind
  have hBnn : 0 ≤ 20 * (n : Rat) * ratSq M_X + 23 := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 20)
      (Rat.natCast_nonneg (a := n))) (ratSq_nonneg M_X)
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_right hpow2
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := sz)) hBnn)
  have h2 := Rat.mul_le_mul_of_nonneg_right hszp hBnn
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Rat) ≤ 2)
  have h4 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
    (Rat.natCast_nonneg (a := p))) (ratSq_nonneg M_X)
  have h5 := Rat.natCast_nonneg (a := p)
  grind

private theorem frob_inner_step_pure {n p k : Nat} {M_X colSq accLo : Rat}
    {frobHi cn sqHi frobHi' : BitVec 64}
    (hn : n ≤ bwenMaxDim) (hp : p ≤ bwenMaxDim) (hk : k < p)
    (hMX0 : 0 ≤ M_X) (hMX100 : M_X ≤ pow2Z 100)
    (hfAcc : f64IsFinite frobHi = true) (hAccNN : 0 ≤ f64ValRat frobHi)
    (hAccLo : accLo ≤ f64ValRat frobHi)
    (hAccHi : f64ValRat frobHi ≤
      ratPow (1 + 4 * u64) k * ((k : Rat) * (20 * (n : Rat) * ratSq M_X + 23)))
    (hcnF : f64IsFinite cn = true)
    (hcnLo : colSq ≤ ratSq (f64ValRat cn))
    (hcnHi : ratSq (f64ValRat cn) ≤ 18 * (n : Rat) * ratSq M_X + 19)
    (hSqS : f64IsFinite sqHi = true →
      f64IsFinite cn = true ∧ f64IsFinite cn = true ∧
      f64ValRat cn * f64ValRat cn ≤ f64ValRat sqHi)
    (hSqC : f64IsFinite cn = true → f64IsFinite cn = true →
      (f64ValRat cn * f64ValRat cn).abs ≤ pow2Z 800 →
      f64IsFinite sqHi = true ∧
      f64ValRat sqHi ≤ f64ValRat cn * f64ValRat cn +
        4 * u64 * (f64ValRat cn * f64ValRat cn).abs + 4 * eta64)
    (hAddS : f64IsFinite frobHi' = true →
      f64IsFinite frobHi = true ∧ f64IsFinite sqHi = true ∧
      f64ValRat frobHi + f64ValRat sqHi ≤ f64ValRat frobHi')
    (hAddC : f64IsFinite frobHi = true → f64IsFinite sqHi = true →
      (f64ValRat frobHi + f64ValRat sqHi).abs ≤ pow2Z 800 →
      f64IsFinite frobHi' = true ∧
      f64ValRat frobHi' ≤ f64ValRat frobHi + f64ValRat sqHi +
        4 * u64 * (f64ValRat frobHi + f64ValRat sqHi).abs + 4 * eta64) :
    f64IsFinite frobHi' = true ∧ 0 ≤ f64ValRat frobHi' ∧
    accLo + colSq ≤ f64ValRat frobHi' ∧
    f64ValRat frobHi' ≤ ratPow (1 + 4 * u64) (k + 1) *
      (((k + 1 : Nat) : Rat) * (20 * (n : Rat) * ratSq M_X + 23)) := by
  have hnn0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg M_X)
  have hnnSq : 0 ≤ f64ValRat cn * f64ValRat cn := ratSq_nonneg _
  have hsqBd800 : (f64ValRat cn * f64ValRat cn).abs ≤ pow2Z 800 := by
    rw [rat_abs_nn hnnSq]
    have hB := twenty_n_MX2_le_pow2Z230 hn hMX0 hMX100
    have h800 : pow2Z 230 ≤ pow2Z 800 := pow2Z_le_of_le (by omega)
    change f64ValRat cn * f64ValRat cn ≤ 18 * (n : Rat) * ratSq M_X + 19 at hcnHi
    grind
  have ⟨hsqF, hsqUpper⟩ := hSqC hcnF hcnF hsqBd800
  have hsqLower := (hSqS hsqF).2.2
  have hsqNN : 0 ≤ f64ValRat sqHi := Rat.le_trans hnnSq hsqLower
  have hsq20 : f64ValRat sqHi ≤ 20 * (n : Rat) * ratSq M_X + 22 := by
    have h4u := four_u64_le_tenth
    have h4e := four_eta64_le_tenth
    rw [rat_abs_nn hnnSq] at hsqUpper
    have hm := Rat.mul_le_mul_of_nonneg_right h4u hnnSq
    change f64ValRat cn * f64ValRat cn ≤ 18 * (n : Rat) * ratSq M_X + 19 at hcnHi
    grind
  have ⟨hsum800, hstepHi⟩ := frob_step_bound hn hp hk hMX0 hMX100 hAccNN hsqNN hAccHi hsq20
  have hsumAbs : (f64ValRat frobHi + f64ValRat sqHi).abs ≤ pow2Z 800 := by
    rw [rat_abs_nn (by grind : 0 ≤ f64ValRat frobHi + f64ValRat sqHi)]; exact hsum800
  have ⟨hf', hAddHiBd⟩ := hAddC hfAcc hsqF hsumAbs
  have hAddLoBd := (hAddS hf').2.2
  unfold ratSq at hcnLo
  exact ⟨hf', by grind, by grind, Rat.le_trans hAddHiBd hstepHi⟩

private theorem rangeSum_prefix_succ {p g0 k : Nat} (hk : k < p) (hg0 : g0 ≤ k) (f : Fin p → Rat) :
    rangeSum g0 (k + 1) f = rangeSum g0 k f + f ⟨k, hk⟩ := by
  unfold rangeSum
  have hc : finSum (fun j : Fin p => if g0 ≤ j.val ∧ j.val < k + 1 then f j else 0) =
      finSum (fun j : Fin p =>
        (if g0 ≤ j.val ∧ j.val < k then f j else 0) +
        (if j = ⟨k, hk⟩ then f ⟨k, hk⟩ else 0)) :=
    finSum_congr fun j => by
      by_cases hj : j = ⟨k, hk⟩
      · subst hj; simp only [hg0, Nat.lt_succ_self, and_self, ↓reduceIte, Nat.lt_irrefl, and_false]
        grind
      · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
        by_cases hr : g0 ≤ j.val ∧ j.val < k
        · have hr' : g0 ≤ j.val ∧ j.val < k + 1 := ⟨hr.1, by omega⟩
          simp only [hr, hr', hj, ↓reduceIte]; grind
        · have hr' : ¬(g0 ≤ j.val ∧ j.val < k + 1) := by omega
          simp only [hr, hr', hj, ↓reduceIte]; grind
  rw [hc, finSum_add, finSum_ite_eq]

private theorem norms_loop2_tier2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr j tmpLo tmpHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {Rconst : Mem 64 → Prop} {cn2Ws cnhWs : List (BitVec 64)} {m1 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiTier2Spec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiTier2Spec)
    (hVal : ValidatedProb ps pb P)
    (hcnhL : cnhWs.length = P.p) (hgfL0 : sb.gfrobWs.length = P.effNg)
    (hcnhSound : ∀ M_X : Rat, 0 ≤ M_X → M_X ≤ pow2Z 100 →
      (∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ M_X) →
      ∀ k : Fin P.p,
        let wh := cnhWs.getD k.val 0#64
        f64IsFinite wh = true ∧ 0 ≤ f64ValRat wh ∧
        P.colSq k ≤ ratSq (f64ValRat wh) ∧
        ratSq (f64ValRat wh) ≤ 18 * (P.n : Rat) * ratSq M_X + 19)
    (hm1 : NormsMem probPtr stPtr ps pb st
      (if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs)
      Rconst tmpLo tmpHi cn2Ws cnhWs sb.gfrobWs m1)
    (hDone : ∀ (gfrobWs : List (BitVec 64)) (m2 : Mem 64),
      gfrobWs.length = P.effNg →
      NormsMem probPtr stPtr ps pb st
        (if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs)
        Rconst tmpLo tmpHi cn2Ws cnhWs gfrobWs m2 →
      (∀ M_X : Rat, 0 ≤ M_X → M_X ≤ pow2Z 100 →
        (∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ M_X) →
        GrpFrobOk P M_X gfrobWs) →
      Q (true, ()) m2) :
    wp Γ Q X (normsLoop2Sub probPtr stPtr j) m1 := by
  unfold normsLoop2Sub
  rcases hVal with ⟨_, hPp, hPng, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hgL, _, _, _, hGpos, hGzero⟩
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hEffNgLe : P.effNg ≤ bwenMaxDim := by
    unfold UnifiedProb.effNg; have := P.hp.1; have := P.hng; split <;> omega
  let grpPtrMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs
  refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.effNg)
    (fun Jng hJng => ?_) (fun _ (ng, ()) hngEq => ?_)
  · dsimp only [NormsMem] at hm1
    sym =>
      fsteps_nogrp
      · tactic =>
          have hP0 : P.ng = 0 := by rw [← hPng, show ps.nGroups = 0#64 by assumption]; rfl
          simp [hP0]
      · tactic =>
          have hne : ps.nGroups ≠ 0#64 := by assumption
          have hPne : P.ng ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl))
          simp [beq_false_of_ne hPne, hPng]
  · peel_blocks
    dsimp only at hngEq
    refine wp_loop_inv (ts := [i64, i64])
      (fun (_, g, ()) m2 => g.toNat ≤ P.effNg ∧
        ∃ gfrobWs : List (BitVec 64),
          gfrobWs.length = P.effNg ∧
          NormsMem probPtr stPtr ps pb st grpPtrMem Rconst tmpLo tmpHi cn2Ws cnhWs gfrobWs m2 ∧
          ∀ M_X : Rat, 0 ≤ M_X → M_X ≤ pow2Z 100 →
            (∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ M_X) →
            ∀ g0F : Fin P.effNg, g0F.val < g.toNat →
              let w := gfrobWs.getD g0F.val 0#64
              f64IsFinite w = true ∧
              rangeSum (P.g0 g0F) (P.g1 g0F) (fun c => P.colSq c) ≤ f64ValRat w ∧
              f64ValRat w ≤ 64 * (P.n : Rat) * (P.p : Rat) * ratSq M_X + 66 * (P.p : Rat))
      (fun (_, g, ()) _ => P.effNg - g.toNat)
      (fun J2 hJ2 => ?_) (fun J2 (_, g, ()) m2 hinv2 ih2 => ?_)
    · sym =>
        fsteps
        tactic => exact ⟨Nat.zero_le _, sb.gfrobWs, hgfL0, hm1, fun _ _ _ _ _ h => by simp at h⟩
    · clear hm1
      rcases hinv2 with ⟨hgLe, gfrobWs, hgfL, hm2, hGrpInv⟩
      dsimp only [NormsMem] at hm2
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hgLt : g.toNat < P.effNg := by unfold UnifiedProb.effNg; rw [← hngEq]; assumption
            let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
            have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
            have hg1Max : P.g1 gF ≤ bwenMaxDim := Nat.le_trans hg1p hPpMax
            have hngPosIff : ps.nGroups ≠ 0#64 → 0 < P.ng := fun hne => by
              have : ps.nGroups.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz); omega
            have hng0Iff : ps.nGroups = 0#64 → P.ng = 0 := fun h0 => by rw [← hPng, h0]; rfl
            have hEffLt : ps.nGroups ≠ 0#64 → g.toNat < P.ng := fun hne => by
              have hpos := hngPosIff hne
              have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
              unfold UnifiedProb.effNg at hgLt
              simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hgLt
              exact hgLt
            refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g0 gF)
              (fun Jg0 hJg0 => ?_) (fun _ (g0, ()) hg0Eq => ?_)
            · by_cases hng0 : ps.nGroups = 0#64
              · sym =>
                  fsteps
                  tactic =>
                    have hP0 := hng0Iff hng0
                    have hg0Val : gF.val = 0 := by
                      have := gF.isLt; simp only [hP0, beq_self_eq_true, ↓reduceIte] at this; omega
                    have hEq0 : gF.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simp [hg0Val])
                    unfold UnifiedProb.g0; rw [hEq0, (hGzero hP0).1]; rfl
              · have hPngPos := hngPosIff hng0
                have ⟨hgpL, _, _⟩ := hgL hPngPos
                have hgLtNg := hEffLt hng0
                have hm2g := hm2; clear hm2
                dsimp only [grpPtrMem] at hm2g; simp only [hng0, ↓reduceIte] at hm2g
                sym =>
                  fsteps
                  tactic =>
                    rw [setWidth64_toNat_32,
                      getElem_eq_getD pb.gPtrWs 0#32 (i := g.toNat) (j := g.toNat)
                        (hgpL.symm ▸ Nat.lt_succ_of_lt hgLtNg) rfl]
                    exact (hGpos hPngPos).1 gF.castSucc
            · peel_blocks
              dsimp only at hg0Eq
              refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g1 gF)
                (fun Jg1 hJg1 => ?_) (fun _ (g1, ()) hg1Eq => ?_)
              · by_cases hng0 : ps.nGroups = 0#64
                · sym =>
                    fsteps
                    tactic =>
                      have hP0 := hng0Iff hng0
                      have hg0Val : gF.val = 0 := by
                        have := gF.isLt
                        simp only [hP0, beq_self_eq_true, ↓reduceIte] at this; omega
                      have hEqS : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
                        apply Fin.ext; unfold UnifiedProb.effNg
                        simp only [Fin.val_succ, hg0Val, hP0, beq_self_eq_true, ↓reduceIte]
                      unfold UnifiedProb.g1; rw [hEqS, (hGzero hP0).2.1, hPp]
                · have hPngPos := hngPosIff hng0
                  have ⟨hgpL, _, _⟩ := hgL hPngPos
                  have hgLtNg := hEffLt hng0
                  have hg1Add : (g + 1#64).toNat = g.toNat + 1 :=
                    bv64_add1_toNat g (by unfold bwenMaxDim at hEffNgLe; omega)
                  have hm2g := hm2; clear hm2
                  dsimp only [grpPtrMem] at hm2g; simp only [hng0, ↓reduceIte] at hm2g
                  sym =>
                    fsteps
                    tactic =>
                      rw [setWidth64_toNat_32,
                        getElem_eq_getD pb.gPtrWs 0#32 (i := g.toNat + 1) (j := g.toNat + 1)
                          (hgpL.symm ▸ Nat.succ_lt_succ hgLtNg) rfl]
                      exact (hGpos hPngPos).1 gF.succ
              · peel_blocks
                dsimp only at hg1Eq
                have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
                refine wp_loop_inv_same (ts := [i64, f64])
                  (fun (jIn, frobHi, ()) => P.g0 gF ≤ jIn.toNat ∧ jIn.toNat ≤ P.g1 gF ∧
                    ∀ M_X : Rat, 0 ≤ M_X → M_X ≤ pow2Z 100 →
                      (∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ M_X) →
                      f64IsFinite frobHi = true ∧ 0 ≤ f64ValRat frobHi ∧
                      rangeSum (P.g0 gF) jIn.toNat (fun c => P.colSq c) ≤ f64ValRat frobHi ∧
                      f64ValRat frobHi ≤
                        ratPow (1 + 4 * u64) (jIn.toNat - P.g0 gF) *
                          (((jIn.toNat - P.g0 gF : Nat) : Rat) *
                            (20 * (P.n : Rat) * ratSq M_X + 23)))
                  (fun (jIn, _, ()) => P.g1 gF - jIn.toNat)
                  (fun Jin hJin => ?_) (fun Jin (jIn, frobHi, ()) hinvIn ihIn => ?_)
                · sym =>
                    fsteps
                    tactic =>
                      refine ⟨hg0Eq ▸ Nat.le_refl _, hg0Eq.symm ▸ hg01, fun M_X _ _ _ => ?_⟩
                      have h0sum : rangeSum (P.g0 gF) g0.toNat (fun c => P.colSq c) = 0 := by
                        rw [hg0Eq]; unfold rangeSum
                        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun c => by
                          have : ¬(P.g0 gF ≤ c.val ∧ c.val < P.g0 gF) := by omega
                          simp [this]), finSum_zero]
                      rw [h0sum, hg0Eq, Nat.sub_self, ratPow_zero, f64ValRat_zero0']
                      exact ⟨f64IsFinite_zero, by decide, by decide, by simp⟩
                · rcases hinvIn with ⟨hg0j, hjLe1, hFrobInv⟩
                  sym =>
                    fsteps_nogrp
                    · fcall hMulHi; rename_i sqHi hSqHiS hSqHiC
                      fsteps_nogrp
                      fcall hAddHi; rename_i frobHi' hAddFrobS hAddFrobC
                      fsteps_nogrp
                      · tactic =>
                          have hjInLt : jIn.toNat < P.g1 gF := hg1Eq ▸ (by assumption)
                          have hj1 := bv64_add1_toNat jIn (by unfold bwenMaxDim at hg1Max; omega)
                          rw [hj1]; omega
                      · tactic =>
                          have hjInLt : jIn.toNat < P.g1 gF := hg1Eq ▸ (by assumption)
                          have hjInP : jIn.toNat < P.p := Nat.lt_of_lt_of_le hjInLt hg1p
                          have hj1 := bv64_add1_toNat jIn (by unfold bwenMaxDim at hg1Max; omega)
                          refine ⟨by rw [hj1]; omega, by rw [hj1]; omega,
                            fun M_X hMX0 hMX100 hXbd => ?_⟩
                          have ⟨hfAcc, hAccNN, hAccLo, hAccHi⟩ := hFrobInv M_X hMX0 hMX100 hXbd
                          have hcnEq : cnhWs[jIn.toNat]'(by omega) = cnhWs.getD jIn.toNat 0#64 :=
                            getElem_eq_getD cnhWs 0#64 (by omega) rfl
                          have ⟨hcnF, _, hcnLo, hcnHi⟩ := hcnhSound M_X hMX0 hMX100 hXbd
                            ⟨jIn.toNat, hjInP⟩
                          rw [← hcnEq] at hcnF hcnLo hcnHi
                          rw [hj1, show jIn.toNat + 1 - P.g0 gF = (jIn.toNat - P.g0 gF) + 1 by
                            omega, rangeSum_prefix_succ hjInP hg0j]
                          exact frob_inner_step_pure hPnMax hPpMax
                            (show jIn.toNat - P.g0 gF < P.p by omega) hMX0 hMX100 hfAcc hAccNN
                            hAccLo hAccHi hcnF hcnLo hcnHi hSqHiS hSqHiC hAddFrobS hAddFrobC
                    · ftactic =>
                        have hjEq : jIn.toNat = P.g1 gF := by
                          have hnot : ¬(jIn.toNat < g1.toNat) := by assumption
                          omega
                        refine wp_join_same_eb (ts := [f64])
                          (fun (valF, ()) =>
                            ∀ M_X : Rat, 0 ≤ M_X → M_X ≤ pow2Z 100 →
                              (∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ M_X) →
                              f64IsFinite valF = true ∧
                              rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.colSq c) ≤ f64ValRat valF ∧
                              f64ValRat valF ≤
                                64 * (P.n : Rat) * (P.p : Rat) * ratSq M_X + 66 * (P.p : Rat))
                          (fun Jf hJf => ?_) (fun _ (valF, ()) hValF => ?_)
                        · sym =>
                            fsteps_nogrp
                            · tactic =>
                                intro M_X hMX0 hMX100 hXbd
                                have ⟨hf, _, hlo, hhi⟩ := hFrobInv M_X hMX0 hMX100 hXbd
                                rw [hjEq] at hlo hhi
                                exact ⟨hf, hlo, Rat.le_trans hhi
                                  (frob_final_le hPpMax (P.blockSize_le_p gF))⟩
                            · tactic =>
                                intro M_X hMX0 hMX100 hXbd
                                have ⟨hf, _, _, _⟩ := hFrobInv M_X hMX0 hMX100 hXbd
                                exact absurd (by assumption)
                                  ((f64IsFinite_iff_expMask frobHi).mp hf)
                        · peel_blocks
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hg1 := bv64_add1_toNat g
                                  (by unfold bwenMaxDim at hEffNgLe; omega)
                                rw [hg1]; omega
                            · tactic =>
                                have hg1 := bv64_add1_toNat g
                                  (by unfold bwenMaxDim at hEffNgLe; omega)
                                refine ⟨by rw [hg1]; omega, gfrobWs.set g.toNat valF,
                                  by simp [hgfL], ?_, fun M_X hMX0 hMX100 hXbd g0F hg0Lt => ?_⟩
                                · dsimp only [NormsMem]; framecalc
                                · rw [hg1] at hg0Lt
                                  by_cases heq : g0F.val = g.toNat
                                  · have hge : g0F = gF := Fin.ext heq
                                    subst hge
                                    rw [getD_set_self gfrobWs g.toNat valF 0#64 (hgfL.symm ▸ hgLt)]
                                    exact hValF M_X hMX0 hMX100 hXbd
                                  · rw [getD_set_ne gfrobWs g.toNat g0F.val valF 0#64 heq]
                                    exact hGrpInv M_X hMX0 hMX100 hXbd g0F (by omega)
        · tactic =>
            have hgEq : g.toNat = P.effNg := by
              have hnot : ¬(g.toNat < ng.toNat) := by assumption
              dsimp only [UnifiedProb.effNg] at hngEq ⊢; omega
            exact hDone gfrobWs m2 hgfL hm2 fun M_X hMX0 hMX100 hXbd =>
              ⟨hgfL, fun g0F => hGrpInv M_X hMX0 hMX100 hXbd g0F (hgEq.symm ▸ g0F.isLt)⟩

private theorem colSlice_props {n n' : Nat} (hn : n' = n) {xCol : RVec n}
    {xjWs : List (BitVec 64)}
    (hx : ∀ i : Fin n, f64IsFinite (xjWs.getD i.val 0#64) = true ∧
      f64ValRat (xjWs.getD i.val 0#64) = xCol i) :
    (∀ i : Fin n', f64IsFinite (xjWs.getD i.val 0#64) = true) ∧
    dot (fun i : Fin n' => f64ValRat (xjWs.getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (xjWs.getD i.val 0#64)) =
      finSum (fun i : Fin n => ratSq (xCol i)) ∧
    finSum (fun i : Fin n' =>
      (f64ValRat (xjWs.getD i.val 0#64) * f64ValRat (xjWs.getD i.val 0#64)).abs) =
      finSum (fun i : Fin n => ratSq (xCol i)) ∧
    normSq (fun i : Fin n' => f64ValRat (xjWs.getD i.val 0#64)) =
      finSum (fun i : Fin n => ratSq (xCol i)) ∧
    (∀ i : Fin n', 0 ≤ f64ValRat (xjWs.getD i.val 0#64) * f64ValRat (xjWs.getD i.val 0#64)) := by
  subst hn
  refine ⟨fun i => (hx i).1, ?_, ?_, ?_, fun i => ratSq_nonneg _⟩
  · unfold dot; exact finSum_congr fun i => by dsimp only; rw [(hx i).2]; rfl
  · refine finSum_congr fun i => ?_
    rw [(hx i).2]; exact rat_abs_nn (ratSq_nonneg (xCol i))
  · unfold normSq; exact finSum_congr fun i => by dsimp only; rw [(hx i).2]

private theorem colSlice_abs_bound {n n' : Nat} (hn : n' = n) (hnM : n ≤ bwenMaxDim)
    {xCol : RVec n} {xjWs : List (BitVec 64)}
    (hx : ∀ i : Fin n, f64ValRat (xjWs.getD i.val 0#64) = xCol i)
    (hb : ∀ i : Fin n, (xCol i).abs ≤ pow2Z 200) :
    2 * finSum (fun i : Fin n' =>
      (f64ValRat (xjWs.getD i.val 0#64) * f64ValRat (xjWs.getD i.val 0#64)).abs) +
      2 * (n' : Rat) * eta64 < pow2Z 900 := by
  subst hn
  have hEq : finSum (fun i : Fin n' =>
      (f64ValRat (xjWs.getD i.val 0#64) * f64ValRat (xjWs.getD i.val 0#64)).abs) =
      finSum (fun i : Fin n' => (xCol i * xCol i).abs) :=
    finSum_congr fun i => by rw [hx i]
  rw [hEq]; exact colSq_dot_bound_of_pow200 hnM hb

private theorem col_norm_hi_pure (P : UnifiedProb) (jF : Fin P.p) {M_X : Rat}
    {c2 etaN inv1mcHi sumHi c2Hi sHi : BitVec 64}
    (hMX0 : 0 ≤ M_X) (hMX100 : M_X ≤ pow2Z 100)
    (hXbd : ∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ M_X)
    (hc2F : f64IsFinite c2 = true) (hc2NN : 0 ≤ f64ValRat c2)
    (hc2Err : (f64ValRat c2 - P.colSq jF).abs ≤
      2 * (P.n : Rat) * u64 * P.colSq jF + 2 * (P.n : Rat) * eta64)
    (hc2DotSnd : ∃ d : Nat, ∃ c : Rat, d ≤ P.n ∧ c ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat c2 - normSq (P.col jF)).abs ≤
        (ratPow (1 + u64) d - 1) * normSq (P.col jF) + c * eta64)
    (hetaF : f64IsFinite etaN = true) (hetaNN : 0 ≤ f64ValRat etaN) (hetaLe1 : f64ValRat etaN ≤ 1)
    (hinvF : f64IsFinite inv1mcHi = true) (hinvNN : 0 ≤ f64ValRat inv1mcHi)
    (hinvLe2 : f64ValRat inv1mcHi ≤ 2) (hPreCtx : PreNormCtx P.n etaN inv1mcHi)
    (hSumS : f64IsFinite sumHi = true →
      f64IsFinite c2 = true ∧ f64IsFinite etaN = true ∧
      f64ValRat c2 + f64ValRat etaN ≤ f64ValRat sumHi)
    (hSumC : f64IsFinite c2 = true → f64IsFinite etaN = true →
      (f64ValRat c2 + f64ValRat etaN).abs ≤ pow2Z 800 →
      f64IsFinite sumHi = true ∧
      f64ValRat sumHi ≤ f64ValRat c2 + f64ValRat etaN +
        4 * u64 * (f64ValRat c2 + f64ValRat etaN).abs + 4 * eta64)
    (hC2S : f64IsFinite c2Hi = true →
      f64IsFinite inv1mcHi = true ∧ f64IsFinite sumHi = true ∧
      f64ValRat inv1mcHi * f64ValRat sumHi ≤ f64ValRat c2Hi)
    (hC2C : f64IsFinite inv1mcHi = true → f64IsFinite sumHi = true →
      (f64ValRat inv1mcHi * f64ValRat sumHi).abs ≤ pow2Z 800 →
      f64IsFinite c2Hi = true ∧
      f64ValRat c2Hi ≤ f64ValRat inv1mcHi * f64ValRat sumHi +
        4 * u64 * (f64ValRat inv1mcHi * f64ValRat sumHi).abs + 4 * eta64)
    (hSqrtC : f64IsFinite c2Hi = true → 0 ≤ f64ValRat c2Hi → f64ValRat c2Hi ≤ pow2Z 800 →
      f64IsFinite sHi = true ∧ 0 ≤ f64ValRat sHi ∧
      f64ValRat c2Hi ≤ ratSq (f64ValRat sHi) ∧
      ratSq (f64ValRat sHi) ≤ 3 * f64ValRat c2Hi + 1) :
    f64IsFinite sHi = true ∧ 0 ≤ f64ValRat sHi ∧
    P.colSq jF ≤ ratSq (f64ValRat sHi) ∧
    ratSq (f64ValRat sHi) ≤ 18 * (P.n : Rat) * ratSq M_X + 19 := by
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hcolLe : P.colSq jF ≤ (P.n : Rat) * ratSq M_X := by
    unfold UnifiedProb.colSq normSq UnifiedProb.col
    rw [← finSum_const (n := P.n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_nn hMX0]; exact hXbd i jF
  have hn20 := dim_le_pow2Z20 hPnMax
  have h2nu : 2 * (P.n : Rat) * u64 ≤ 1 := by
    have hm := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hn20 (by decide : (0 : Rat) ≤ 2)) (Rat.le_of_lt u64_pos)
    have h1 : 2 * pow2Z 20 * u64 = pow2Z (-32) := by
      unfold u64; rw [← pow2Z_add_one, ← pow2Z_add]; rfl
    have h2 : pow2Z (-32) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    grind
  have h2ne : 2 * (P.n : Rat) * eta64 ≤ 1 := by
    have hm := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hn20 (by decide : (0 : Rat) ≤ 2)) (Rat.le_of_lt eta64_pos)
    have h1 : 2 * pow2Z 20 * eta64 = pow2Z (-1054) := by
      unfold eta64; rw [← pow2Z_add_one, ← pow2Z_add]; rfl
    have h2 : pow2Z (-1054) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    grind
  have hc2Le : f64ValRat c2 ≤ 2 * (P.n : Rat) * ratSq M_X + 1 := by
    rw [rat_abs_le_iff] at hc2Err
    have h1 := Rat.mul_le_mul_of_nonneg_right h2nu (normSq_nonneg (P.col jF))
    change 2 * (P.n : Rat) * u64 * P.colSq jF ≤ 1 * P.colSq jF at h1; grind
  have hnn0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg M_X)
  have hnMX800 : 18 * (P.n : Rat) * ratSq M_X + 20 ≤ pow2Z 800 := by
    have hB := twenty_n_MX2_le_pow2Z230 hPnMax hMX0 hMX100
    have h800 : pow2Z 230 ≤ pow2Z 800 := pow2Z_le_of_le (by omega)
    grind
  have h4u := four_u64_le_tenth
  have h4e := four_eta64_le_tenth
  have hsumAbs : (f64ValRat c2 + f64ValRat etaN).abs ≤ pow2Z 800 := by
    rw [rat_abs_nn (by grind : 0 ≤ f64ValRat c2 + f64ValRat etaN)]; grind
  have ⟨hsumF, hsumUp⟩ := hSumC hc2F hetaF hsumAbs
  have hsumLo := (hSumS hsumF).2.2
  have hsumNN : 0 ≤ f64ValRat sumHi := by grind
  have hsumLe : f64ValRat sumHi ≤ (11 / 10) * (2 * (P.n : Rat) * ratSq M_X + 2) + 1 / 10 := by
    rw [rat_abs_nn (by grind : 0 ≤ f64ValRat c2 + f64ValRat etaN)] at hsumUp
    have hm := Rat.mul_le_mul_of_nonneg_right h4u (by grind : 0 ≤ f64ValRat c2 + f64ValRat etaN)
    grind
  have hmulAbs : (f64ValRat inv1mcHi * f64ValRat sumHi).abs ≤ pow2Z 800 := by
    rw [rat_abs_nn (Rat.mul_nonneg hinvNN hsumNN)]
    have hm := Rat.mul_le_mul_of_nonneg_right hinvLe2 hsumNN; grind
  have ⟨hc2HiF, hc2HiUp⟩ := hC2C hinvF hsumF hmulAbs
  have hc2HiLo := (hC2S hc2HiF).2.2
  have hc2HiNN : 0 ≤ f64ValRat c2Hi := Rat.le_trans (Rat.mul_nonneg hinvNN hsumNN) hc2HiLo
  have hc2HiLe : f64ValRat c2Hi ≤ 6 * (P.n : Rat) * ratSq M_X + 6 := by
    rw [rat_abs_nn (Rat.mul_nonneg hinvNN hsumNN)] at hc2HiUp
    have hm1 := Rat.mul_le_mul_of_nonneg_right h4u (Rat.mul_nonneg hinvNN hsumNN)
    have hm2 := Rat.mul_le_mul_of_nonneg_right hinvLe2 hsumNN; grind
  have hc2Hi800 : f64ValRat c2Hi ≤ pow2Z 800 := by grind
  have ⟨hsF, hsNN, hsqGe, hsqLe⟩ := hSqrtC hc2HiF hc2HiNN hc2Hi800
  have hLe := colNormSq_le_of_vsolv_dot (a := P.col jF) hPreCtx hc2DotSnd hsumLo hc2HiLo
  exact ⟨hsF, hsNN, Rat.le_trans hLe hsqGe, by grind⟩

set_option maxHeartbeats 400000 in
private theorem norms_loop1_tier2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr etaN inv1mcHi : BitVec 64} {haveBound : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {Rconst : Mem 64 → Prop} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiTier2Spec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiTier2Spec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiTier2Spec)
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hVal : ValidatedProb ps pb P)
    (hcn2L0 : sb.cn2Ws.length = P.p) (hcnhL0 : sb.cnhWs.length = P.p)
    (hgfL0 : sb.gfrobWs.length = P.effNg)
    (hHaveTrue : haveBound = true ∧ PreNormGood P.n etaN inv1mcHi)
    (hm0 : NormsMem probPtr stPtr ps pb st
      (if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs)
      Rconst st.cert.tmp_lo st.cert.tmp_hi sb.cn2Ws sb.cnhWs sb.gfrobWs mem)
    (hRetFalse : ∀ tmpLo tmpHi cn2Ws cnhWs m0,
      cn2Ws.length = P.p → cnhWs.length = P.p →
      NormsMem probPtr stPtr ps pb st
        (if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs)
        Rconst tmpLo tmpHi cn2Ws cnhWs sb.gfrobWs m0 →
      ¬(∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) →
      Q (false, ()) m0)
    (hRetTrue : ∀ tmpLo tmpHi cn2Ws cnhWs gfrobWs m2,
      cn2Ws.length = P.p → cnhWs.length = P.p → gfrobWs.length = P.effNg →
      NormsMem probPtr stPtr ps pb st
        (if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs)
        Rconst tmpLo tmpHi cn2Ws cnhWs gfrobWs m2 →
      (∀ k : Fin P.p,
        let w2 := cn2Ws.getD k.val 0#64
        let wh := cnhWs.getD k.val 0#64
        f64IsFinite w2 = true ∧ 0 ≤ f64ValRat w2 ∧
        ((∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ pow2Z 200) →
          (f64ValRat w2 - P.colSq k).abs ≤
            2 * (P.n : Rat) * u64 * P.colSq k + 2 * (P.n : Rat) * eta64) ∧
        (f64IsFinite wh = true → 0 ≤ f64ValRat wh ∧ P.colSq k ≤ ratSq (f64ValRat wh))) →
      (∀ M_X : Rat, 0 ≤ M_X → M_X ≤ pow2Z 100 →
        (∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ M_X) →
        GrpFrobOk P M_X gfrobWs) →
      Q (true, ()) m2) :
    wp Γ Q X (normsLoop1Sub probPtr stPtr ps.n ps.p etaN inv1mcHi haveBound) mem := by
  unfold normsLoop1Sub
  have hVal0 := hVal
  rcases hVal with ⟨hPn, hPp, _, _, _, _, _, _, _, _, _, hxL, _, _, _, _, _, _, _, hX, _, _, _, _⟩
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  rcases hHaveTrue with ⟨hHbEq, hetaF, hinvF, hetaNN, hetaLe1, hinvNN, hinvLe2, hPreCtx⟩
  let grpPtrMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs
  let MemState := NormsMem probPtr stPtr ps pb st grpPtrMem Rconst
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) ml => j.toNat ≤ P.p ∧
          ∃ (tmpLo tmpHi : BitVec 64) (cn2Ws cnhWs : List (BitVec 64)),
            cn2Ws.length = P.p ∧ cnhWs.length = P.p ∧
            MemState tmpLo tmpHi cn2Ws cnhWs sb.gfrobWs ml ∧
            ∀ k : Fin P.p, k.val < j.toNat →
              let w2 := cn2Ws.getD k.val 0#64
              let wh := cnhWs.getD k.val 0#64
              f64IsFinite w2 = true ∧ 0 ≤ f64ValRat w2 ∧
              ((∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ pow2Z 200) →
                (f64ValRat w2 - P.colSq k).abs ≤
                  2 * (P.n : Rat) * u64 * P.colSq k + 2 * (P.n : Rat) * eta64) ∧
              (f64IsFinite wh = true → 0 ≤ f64ValRat wh ∧ P.colSq k ≤ ratSq (f64ValRat wh)) ∧
              (∀ M_X : Rat, 0 ≤ M_X → M_X ≤ pow2Z 100 →
                (∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ M_X) →
                f64IsFinite wh = true ∧ 0 ≤ f64ValRat wh ∧
                P.colSq k ≤ ratSq (f64ValRat wh) ∧
                ratSq (f64ValRat wh) ≤ 18 * (P.n : Rat) * ratSq M_X + 19))
        (fun (j, ()) _ => P.p - j.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (j, ()) m1 hinv1 ih1 => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨Nat.zero_le _, st.cert.tmp_lo, st.cert.tmp_hi, sb.cn2Ws, sb.cnhWs,
              hcn2L0, hcnhL0, hm0, fun _ h => by simp at h⟩
      · clear hm0
        rcases hinv1 with ⟨hjLe, tmpLo, tmpHi, cn2Ws, cnhWs, hcn2L, hcnhL, hm1, hColInv⟩
        dsimp only [MemState, NormsMem] at hm1
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hjLt : j.toNat < P.p := hPp ▸ (by assumption)
              let jF : Fin P.p := ⟨j.toNat, hjLt⟩
              let xjOff : Nat := j.toNat * P.n
              have hxjMul : (j * ps.n).toNat = xjOff := by
                rw [BitVec.toNat_mul, hPn]
                have h1 := Nat.mul_le_mul
                  (show j.toNat ≤ 1048576 by unfold bwenMaxDim at hPpMax; omega)
                  (show P.n ≤ 1048576 by unfold bwenMaxDim at hPnMax; omega)
                exact Nat.mod_eq_of_lt (by omega)
              have hxjAddr : ps.pX + BitVec.ofNat 64 (8 * xjOff) = ps.pX + (j * ps.n) * 8#64 :=
                (addr_mul8 ps.pX (j * ps.n) xjOff hxjMul).symm
              have hxjBound : xjOff + P.n ≤ pb.xWs.length := by
                have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega
              let xjWs : List (BitVec 64) := (pb.xWs.drop xjOff).take P.n
              have hxjWsL : xjWs.length = P.n := by dsimp only [xjWs]; simp; omega
              have hxjGetD :
                  ∀ i : Fin P.n, xjWs.getD i.val 0#64 = pb.xWs.getD (xjOff + i.val) 0#64 :=
                fun i => by
                  dsimp only [xjWs]
                  rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
                    getElem_eq_getD pb.xWs 0#64 (by omega) rfl]
              obtain ⟨Rxj, hRxjDef⟩ : ∃ Rxj : Mem 64 → Prop, Rxj =
                (array64 ps.pX (pb.xWs.take xjOff) ⋆
                  array64 (ps.pX + BitVec.ofNat 64 (8 * (xjOff + P.n)))
                    (pb.xWs.drop (xjOff + P.n))) := ⟨_, rfl⟩
              have hSliceEq : array64 ps.pX pb.xWs =
                  (array64 (ps.pX + (j * ps.n) * 8#64) xjWs ⋆ Rxj) := by
                dsimp only [xjWs]; rw [hRxjDef]
                rw [array64_slice_out ps.pX pb.xWs xjOff P.n hxjBound, hxjAddr]
              clear hRxjDef
              have hxjVal : ∀ i : Fin P.n,
                  f64IsFinite (xjWs.getD i.val 0#64) = true ∧
                  f64ValRat (xjWs.getD i.val 0#64) = P.X i jF := fun i => by
                rw [hxjGetD i]; exact hX i jF
              have ⟨hxjFin, hxjDot, hxjAbsDot, hxjNormSq, hxjProdNN⟩ :=
                colSlice_props hPn hxjVal
              have hDotMem : ∀ mR, MemState tmpLo tmpHi cn2Ws cnhWs sb.gfrobWs mR →
                  (∃ Ra, (array64 (ps.pX + (j * ps.n) * 8#64) xjWs ⋆ Ra) mR) ∧
                  (∃ Rb, (array64 (ps.pX + (j * ps.n) * 8#64) xjWs ⋆ Rb) mR) := by
                intro mR hmR
                dsimp only [MemState, NormsMem] at hmR; rw [hSliceEq] at hmR
                have h1 : ∃ Ra, (array64 (ps.pX + (j * ps.n) * 8#64) xjWs ⋆ Ra) mR :=
                  ⟨cell64 probPtr ps.n ⋆ cell64 (probPtr + 8#64) ps.p ⋆
                    cell64 (probPtr + 16#64) ps.nGroups ⋆ cell64 (probPtr + 24#64) ps.pX ⋆
                    cell64 (probPtr + 80#64) ps.pGroupPtr ⋆
                    cell64 (stPtr + 32#64) tmpLo ⋆ cell64 (stPtr + 40#64) tmpHi ⋆
                    cell64 (stPtr + 96#64) st.pColNorm2 ⋆ cell64 (stPtr + 104#64) st.pColNormHi ⋆
                    cell64 (stPtr + 112#64) st.pGrpFrob ⋆
                    Rxj ⋆ array64 st.pColNorm2 cn2Ws ⋆ array64 st.pColNormHi cnhWs ⋆
                    array64 st.pGrpFrob sb.gfrobWs ⋆ grpPtrMem ⋆ Rconst,
                   sep_cast hmR (by fperm)⟩
                exact ⟨h1, h1⟩
              refine head_wp_call
                (vs := (ps.pX + (j * ps.n) * 8#64, ps.pX + (j * ps.n) * 8#64, ps.n, ())) rfl
                (hDot (ps.pX + (j * ps.n) * 8#64, ps.pX + (j * ps.n) * 8#64, ps.n, ()) m1 _ X
                  ⟨xjWs, xjWs, MemState tmpLo tmpHi cn2Ws cnhWs sb.gfrobWs, hm1, hDotMem,
                    hxjWsL.trans hPn.symm, hxjWsL.trans hPn.symm,
                    by unfold bwenMaxDim at hPnMax; omega,
                    fun c2 hc2 hc2Snd => ?_⟩)
              have hc2OfBound : (∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ pow2Z 200) →
                  f64IsFinite c2 = true ∧
                  (f64ValRat c2 - P.colSq jF).abs ≤
                    2 * (P.n : Rat) * u64 * P.colSq jF + 2 * (P.n : Rat) * eta64 ∧
                  0 ≤ f64ValRat c2 := by
                intro hB
                have hres := hc2 (hPn.symm ▸ hPnMax) (fun i => ⟨hxjFin i, hxjFin i⟩)
                  (colSlice_abs_bound hPn hPnMax (fun i => (hxjVal i).2) (fun i => hB i jF))
                have hnn := hres.2.2 hxjProdNN
                have herr := hres.2.1; rw [hxjDot, hxjAbsDot, hPn] at herr
                exact ⟨hres.1, herr, hnn⟩
              sym =>
                fsteps_nogrp
                · tactic =>
                    refine hRetFalse tmpLo tmpHi cn2Ws cnhWs m1 hcn2L hcnhL hm1 fun hB => ?_
                    have ⟨hF, _, hNN⟩ := hc2OfBound hB
                    have hlt : f64ValRat c2 < 0 := (fcmpLeaf_lt_zero_iff hF).mp (by assumption)
                    grind
                · ftactic =>
                    have hc2F : f64IsFinite c2 = true :=
                      (f64IsFinite_iff_expMask c2).mpr (by assumption)
                    have hc2LtFalse : fcmpLeaf .lt .d c2 0#64 = false := by assumption
                    have hc2NN : 0 ≤ f64ValRat c2 := by
                      have hnot : ¬(f64ValRat c2 < 0) := fun hlt => by
                        have ht := (fcmpLeaf_lt_zero_iff hc2F).mpr hlt
                        rw [hc2LtFalse] at ht; nomatch ht
                      grind
                    let cn2Ws' : List (BitVec 64) := cn2Ws.set j.toNat c2
                    have hcn2L' : cn2Ws'.length = P.p := by dsimp only [cn2Ws']; simp [hcn2L]
                    clear hm1
                    refine wp_join_eb (ts := [f64])
                      (fun (cnHi, ()) mJ =>
                        ∃ tmpLo' tmpHi' : BitVec 64,
                          MemState tmpLo' tmpHi' cn2Ws' cnhWs sb.gfrobWs mJ ∧
                          (f64IsFinite cnHi = true →
                            0 ≤ f64ValRat cnHi ∧ P.colSq jF ≤ ratSq (f64ValRat cnHi)) ∧
                          (∀ M_X : Rat, 0 ≤ M_X → M_X ≤ pow2Z 100 →
                            (∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ M_X) →
                            f64IsFinite cnHi = true ∧ 0 ≤ f64ValRat cnHi ∧
                            P.colSq jF ≤ ratSq (f64ValRat cnHi) ∧
                            ratSq (f64ValRat cnHi) ≤ 18 * (P.n : Rat) * ratSq M_X + 19))
                      (fun Jc hJc => ?_) (fun _ (cnHi, ()) mJ hJinv => ?_)
                    · sym =>
                        fsteps_nogrp
                        · fcall hAddHi; rename_i sumHi hSumHiS hSumHiC
                          fsteps_nogrp
                          fcall hMulHi; rename_i c2Hi hC2HiS hC2HiC
                          fsteps_nogrp
                          fcall hSqrtHi; rename_i sHi hSqrtS hSqrtC
                          fsteps_nogrp
                          ftactic =>
                            have hsHiGood : ∀ M_X : Rat, 0 ≤ M_X → M_X ≤ pow2Z 100 →
                                (∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ M_X) →
                                f64IsFinite sHi = true ∧ 0 ≤ f64ValRat sHi ∧
                                P.colSq jF ≤ ratSq (f64ValRat sHi) ∧
                                ratSq (f64ValRat sHi) ≤ 18 * (P.n : Rat) * ratSq M_X + 19 := by
                              intro M_X hMX0 hMX100 hXbd
                              have hX200 : ∀ (i : Fin P.n) (c : Fin P.p),
                                  (P.X i c).abs ≤ pow2Z 200 := fun i c =>
                                Rat.le_trans (hXbd i c)
                                  (Rat.le_trans hMX100 (pow2Z_le_of_le (by omega)))
                              have ⟨_, hc2Err, _⟩ := hc2OfBound hX200
                              have hSnd := (hc2Snd hc2F).2; dsimp only at hSnd
                              rw [hxjDot, hxjAbsDot, hPn] at hSnd
                              exact col_norm_hi_pure P jF hMX0 hMX100 hXbd hc2F hc2NN hc2Err
                                hSnd hetaF hetaNN hetaLe1 hinvF hinvNN hinvLe2 hPreCtx
                                hSumHiS hSumHiC hC2HiS hC2HiC hSqrtC
                            refine wp_join_same_eb (ts := [f64])
                              (fun (cnHi, ()) =>
                                (f64IsFinite cnHi = true →
                                  0 ≤ f64ValRat cnHi ∧ P.colSq jF ≤ ratSq (f64ValRat cnHi)) ∧
                                (∀ M_X : Rat, 0 ≤ M_X → M_X ≤ pow2Z 100 →
                                  (∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ M_X) →
                                  f64IsFinite cnHi = true ∧ 0 ≤ f64ValRat cnHi ∧
                                  P.colSq jF ≤ ratSq (f64ValRat cnHi) ∧
                                  ratSq (f64ValRat cnHi) ≤ 18 * (P.n : Rat) * ratSq M_X + 19))
                              (fun Js hJs => ?_) (fun _ (cnHi, ()) hOk => ?_)
                            · sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have hsF : f64IsFinite sHi = true :=
                                      (f64IsFinite_iff_expMask sHi).mpr (by assumption)
                                    obtain ⟨hc2HiF, _, hsNN, hsqGe⟩ := hSqrtS hsF
                                    obtain ⟨_, hsumF, hmulLe⟩ := hC2HiS hc2HiF
                                    obtain ⟨_, _, hsumLe⟩ := hSumHiS hsumF
                                    have hSnd := (hc2Snd hc2F).2; dsimp only at hSnd
                                    rw [hxjDot, hxjAbsDot, hPn] at hSnd
                                    have hLe := colNormSq_le_of_vsolv_dot
                                      (a := fun i : Fin P.n => P.X i jF) hPreCtx hSnd hsumLe hmulLe
                                    exact ⟨fun _ => ⟨hsNN, Rat.le_trans hLe hsqGe⟩, hsHiGood⟩
                                · tactic =>
                                    refine ⟨fun h => ?_, fun M_X hMX0 hMX100 hXbd => ?_⟩
                                    · change f64IsFinite ivPInfBits = true at h
                                      rw [f64IsFinite_pinf] at h; nomatch h
                                    · have hsF := (hsHiGood M_X hMX0 hMX100 hXbd).1
                                      exact absurd (by assumption)
                                        ((f64IsFinite_iff_expMask sHi).mp hsF)
                            · peel_blocks
                              sym =>
                                fsteps_nogrp
                                tactic =>
                                  refine ⟨tmpLo, tmpHi, ?_, hOk.1, hOk.2⟩
                                  dsimp only [MemState, NormsMem, cn2Ws']; framecalc
                    · peel_blocks
                      rcases hJinv with ⟨tmpLo', tmpHi', hmJ, hcnHiOk, hcnHiGood⟩
                      dsimp only [MemState, NormsMem] at hmJ
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hPpMax; omega)
                            rw [hj1]; omega
                        · tactic =>
                            have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hPpMax; omega)
                            let cnhWs' : List (BitVec 64) := cnhWs.set j.toNat cnHi
                            have hcnhL' : cnhWs'.length = P.p := by
                              dsimp only [cnhWs']; simp [hcnhL]
                            refine ⟨by rw [hj1]; omega, tmpLo', tmpHi', cn2Ws', cnhWs',
                              hcn2L', hcnhL', ?_, fun k hk => ?_⟩
                            · dsimp only [MemState, NormsMem, cnhWs']; framecalc
                            · rw [hj1] at hk
                              by_cases hkj : k.val = j.toNat
                              · have hkEq : k = jF := Fin.ext hkj; subst hkEq
                                rw [getD_set_self cn2Ws j.toNat c2 0#64 (hcn2L.symm ▸ hjLt),
                                  getD_set_self cnhWs j.toNat cnHi 0#64 (hcnhL.symm ▸ hjLt)]
                                exact ⟨hc2F, hc2NN, fun hB => (hc2OfBound hB).2.1,
                                  hcnHiOk, hcnHiGood⟩
                              · rw [getD_set_ne cn2Ws j.toNat k.val c2 0#64 hkj,
                                  getD_set_ne cnhWs j.toNat k.val cnHi 0#64 hkj]
                                exact hColInv k (by omega)
                · tactic =>
                    refine hRetFalse tmpLo tmpHi cn2Ws cnhWs m1 hcn2L hcnhL hm1 fun hB => ?_
                    have hF := (hc2OfBound hB).1
                    exact (f64IsFinite_iff_expMask c2).mp hF (by assumption)
          · ftactic =>
              have hjEq : j.toNat = P.p := by
                have hnot : ¬(j.toNat < ps.p.toNat) := by assumption
                omega
              dsimp only
              fsplit_wp (norms_loop2_tier2_wp (j := j) hAddHi hMulHi hVal0 hcnhL hgfL0
                (fun M_X hMX0 hMX100 hXbd k =>
                  (hColInv k (hjEq.symm ▸ k.isLt)).2.2.2.2 M_X hMX0 hMX100 hXbd) hm1
                (fun gfrobWs m2 hgfL hm2 hGrpOk =>
                  hRetTrue tmpLo tmpHi cn2Ws cnhWs gfrobWs m2 hcn2L hcnhL hgfL hm2
                    (fun k =>
                      let hk := hColInv k (hjEq.symm ▸ k.isLt)
                      ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1⟩) hGrpOk))

private theorem precompute_nu_denom_pure {n : Nat} {nf nuHi denomLo : BitVec 64}
    (hn : n ≤ bwenMaxDim) (hnfF : f64IsFinite nf = true) (hnfV : f64ValRat nf = (n : Rat))
    (hNuS : f64IsFinite nuHi = true →
      f64IsFinite nf = true ∧ f64IsFinite (4368491638549381120 : BitVec 64) = true ∧
      f64ValRat nf * f64ValRat (4368491638549381120 : BitVec 64) ≤ f64ValRat nuHi)
    (hNuC : f64IsFinite nf = true → f64IsFinite (4368491638549381120 : BitVec 64) = true →
      (f64ValRat nf * f64ValRat (4368491638549381120 : BitVec 64)).abs ≤ pow2Z 800 →
      f64IsFinite nuHi = true ∧
      f64ValRat nuHi ≤ f64ValRat nf * f64ValRat (4368491638549381120 : BitVec 64) +
        4 * u64 * (f64ValRat nf * f64ValRat (4368491638549381120 : BitVec 64)).abs + 4 * eta64)
    (hDenS : f64IsFinite denomLo = true →
      f64IsFinite (4607182418800017408 : BitVec 64) = true ∧ f64IsFinite nuHi = true ∧
      f64ValRat denomLo ≤ f64ValRat (4607182418800017408 : BitVec 64) - f64ValRat nuHi)
    (hDenC : f64IsFinite (4607182418800017408 : BitVec 64) = true → f64IsFinite nuHi = true →
      (f64ValRat (4607182418800017408 : BitVec 64) - f64ValRat nuHi).abs ≤ pow2Z 800 →
      f64IsFinite denomLo = true ∧
      f64ValRat (4607182418800017408 : BitVec 64) - f64ValRat nuHi -
        (4 * u64 * (f64ValRat (4607182418800017408 : BitVec 64) - f64ValRat nuHi).abs +
          4 * eta64) ≤ f64ValRat denomLo) :
    f64IsFinite nuHi = true ∧ (n : Rat) * u64 ≤ f64ValRat nuHi ∧ f64ValRat nuHi ≤ pow2Z (-32) ∧
    f64IsFinite denomLo = true ∧ f64ValRat denomLo ≤ 1 - f64ValRat nuHi ∧
    3 / 4 ≤ f64ValRat denomLo ∧ 0 < f64ValRat denomLo := by
  have hn20 := dim_le_pow2Z20 hn
  have hOneF : f64IsFinite (4607182418800017408 : BitVec 64) = true := by decide
  have hOneV : f64ValRat (4607182418800017408 : BitVec 64) = 1 := f64ValRat_one
  have hUF : f64IsFinite (4368491638549381120 : BitVec 64) = true := by decide
  have hUV : f64ValRat (4368491638549381120 : BitVec 64) = u64 := f64ValRat_u64
  have h4uSmall : 4 * u64 ≤ pow2Z (-50) := by
    unfold u64; have : 4 * pow2Z (-53) = pow2Z (-51) := by
      rw [show (-51 : Int) = -53 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
    have := pow2Z_le_of_le (show (-51 : Int) ≤ -50 by omega); grind
  have h4eSmall : 4 * eta64 ≤ pow2Z (-1000) := by
    unfold eta64; have : 4 * pow2Z (-1075) = pow2Z (-1073) := by
      rw [show (-1073 : Int) = -1075 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
    have := pow2Z_le_of_le (show (-1073 : Int) ≤ -1000 by omega); grind
  have hneg4 : pow2Z (-4) = 1 / 16 := pow2Z_neg_nat' 4 (by omega)
  have hnuExact : 0 ≤ (n : Rat) * u64 ∧ (n : Rat) * u64 ≤ pow2Z (-33) := by
    refine ⟨Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos), ?_⟩
    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt u64_pos)
    unfold u64 at hm ⊢; rw [← pow2Z_add] at hm; exact hm
  have hnuBd800 : (f64ValRat nf * f64ValRat (4368491638549381120 : BitVec 64)).abs ≤ pow2Z 800 := by
    rw [hnfV, hUV, rat_abs_nn hnuExact.1]
    exact Rat.le_trans hnuExact.2 (pow2Z_le_of_le (by omega))
  have ⟨hnuF, hnuUp⟩ := hNuC hnfF hUF hnuBd800
  have hnuLo : (n : Rat) * u64 ≤ f64ValRat nuHi := by
    have := (hNuS hnuF).2.2; rwa [hnfV, hUV] at this
  have hnuLe : f64ValRat nuHi ≤ pow2Z (-32) := by
    rw [hnfV, hUV, rat_abs_nn hnuExact.1] at hnuUp
    have h1 : 4 * u64 * ((n : Rat) * u64) ≤ pow2Z (-50) * pow2Z (-33) :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h4uSmall hnuExact.1)
        (Rat.mul_le_mul_of_nonneg_left hnuExact.2 (Rat.le_of_lt (pow2Z_pos (-50))))
    rw [← pow2Z_add] at h1
    have h2 : pow2Z (-50 + -33) ≤ pow2Z (-34) := pow2Z_le_of_le (by omega)
    have h3 : pow2Z (-1000) ≤ pow2Z (-34) := pow2Z_le_of_le (by omega)
    have h4 : pow2Z (-33) + pow2Z (-34) + pow2Z (-34) = pow2Z (-32) := by
      have ha : 2 * pow2Z (-34) = pow2Z (-33) := by rw [← pow2Z_add_one]; rfl
      have hb : 2 * pow2Z (-33) = pow2Z (-32) := by rw [← pow2Z_add_one]; rfl
      grind
    grind
  have hdenNN : 0 ≤ 1 - f64ValRat nuHi := by
    have : pow2Z (-32) ≤ 1 / 2 := by rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
    grind
  have hdenAbs :
      (f64ValRat (4607182418800017408 : BitVec 64) - f64ValRat nuHi).abs ≤ pow2Z 800 := by
    rw [hOneV, rat_abs_nn hdenNN]
    have h1 : 1 - f64ValRat nuHi ≤ 1 := by grind
    exact Rat.le_trans h1 (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega))
  have ⟨hdenF, hdenLoBd⟩ := hDenC hOneF hnuF hdenAbs
  have hdenLe : f64ValRat denomLo ≤ 1 - f64ValRat nuHi := by
    have := (hDenS hdenF).2.2; rwa [hOneV] at this
  have hdenGeHalf : 3 / 4 ≤ f64ValRat denomLo := by
    rw [hOneV, rat_abs_nn hdenNN] at hdenLoBd
    have h1 : pow2Z (-32) ≤ 1 / 16 := by
      have h := pow2Z_le_of_le (show (-32 : Int) ≤ -4 by omega); rw [hneg4] at h; exact h
    have h2 : 4 * u64 * (1 - f64ValRat nuHi) ≤ pow2Z (-50) := by
      have := Rat.mul_le_mul_of_nonneg_left (show 1 - f64ValRat nuHi ≤ 1 by grind)
        (by have := u64_pos; grind : 0 ≤ 4 * u64)
      grind
    have h3 : pow2Z (-50) ≤ 1 / 16 := by
      have h := pow2Z_le_of_le (show (-50 : Int) ≤ -4 by omega); rw [hneg4] at h; exact h
    have h4 : pow2Z (-1000) ≤ 1 / 16 := by
      have h := pow2Z_le_of_le (show (-1000 : Int) ≤ -4 by omega); rw [hneg4] at h; exact h
    grind
  exact ⟨hnuF, hnuLo, hnuLe, hdenF, hdenLe, hdenGeHalf, by grind⟩

private theorem precompute_mid_pure {n : Nat}
    {nf nuHi denomLo coeffHi nEtaHi etaN oneMcLo : BitVec 64}
    (hn : n ≤ bwenMaxDim) (hnfF : f64IsFinite nf = true) (hnfV : f64ValRat nf = (n : Rat))
    (hnuF : f64IsFinite nuHi = true) (hnuLo : (n : Rat) * u64 ≤ f64ValRat nuHi)
    (hnuLe : f64ValRat nuHi ≤ pow2Z (-32))
    (hdenF : f64IsFinite denomLo = true) (hdenGeHalf : 3 / 4 ≤ f64ValRat denomLo)
    (hdenPos : 0 < f64ValRat denomLo)
    (hCfS : f64IsFinite coeffHi = true →
      f64IsFinite nuHi = true ∧ f64IsFinite denomLo = true ∧ f64ValRat denomLo ≠ 0 ∧
      f64ValRat nuHi / f64ValRat denomLo ≤ f64ValRat coeffHi)
    (hCfC : f64IsFinite nuHi = true → f64IsFinite denomLo = true → f64ValRat denomLo ≠ 0 →
      (f64ValRat nuHi / f64ValRat denomLo).abs ≤ pow2Z 800 →
      f64IsFinite coeffHi = true ∧
      f64ValRat coeffHi ≤ f64ValRat nuHi / f64ValRat denomLo +
        4 * u64 * (f64ValRat nuHi / f64ValRat denomLo).abs + 4 * eta64)
    (hNES : f64IsFinite nEtaHi = true →
      f64IsFinite nf = true ∧ f64IsFinite (1 : BitVec 64) = true ∧
      f64ValRat nf * f64ValRat (1 : BitVec 64) ≤ f64ValRat nEtaHi)
    (hNEC : f64IsFinite nf = true → f64IsFinite (1 : BitVec 64) = true →
      (f64ValRat nf * f64ValRat (1 : BitVec 64)).abs ≤ pow2Z 800 →
      f64IsFinite nEtaHi = true ∧
      f64ValRat nEtaHi ≤ f64ValRat nf * f64ValRat (1 : BitVec 64) +
        4 * u64 * (f64ValRat nf * f64ValRat (1 : BitVec 64)).abs + 4 * eta64)
    (hEtaS : f64IsFinite etaN = true →
      f64IsFinite nEtaHi = true ∧ f64IsFinite denomLo = true ∧ f64ValRat denomLo ≠ 0 ∧
      f64ValRat nEtaHi / f64ValRat denomLo ≤ f64ValRat etaN)
    (hEtaC : f64IsFinite nEtaHi = true → f64IsFinite denomLo = true → f64ValRat denomLo ≠ 0 →
      (f64ValRat nEtaHi / f64ValRat denomLo).abs ≤ pow2Z 800 →
      f64IsFinite etaN = true ∧
      f64ValRat etaN ≤ f64ValRat nEtaHi / f64ValRat denomLo +
        4 * u64 * (f64ValRat nEtaHi / f64ValRat denomLo).abs + 4 * eta64)
    (hOmcS : f64IsFinite oneMcLo = true →
      f64IsFinite (4607182418800017408 : BitVec 64) = true ∧ f64IsFinite coeffHi = true ∧
      f64ValRat oneMcLo ≤ f64ValRat (4607182418800017408 : BitVec 64) - f64ValRat coeffHi)
    (hOmcC : f64IsFinite (4607182418800017408 : BitVec 64) = true → f64IsFinite coeffHi = true →
      (f64ValRat (4607182418800017408 : BitVec 64) - f64ValRat coeffHi).abs ≤ pow2Z 800 →
      f64IsFinite oneMcLo = true ∧
      f64ValRat (4607182418800017408 : BitVec 64) - f64ValRat coeffHi -
        (4 * u64 * (f64ValRat (4607182418800017408 : BitVec 64) - f64ValRat coeffHi).abs +
          4 * eta64) ≤ f64ValRat oneMcLo) :
    f64ValRat nuHi / f64ValRat denomLo ≤ f64ValRat coeffHi ∧
    f64IsFinite etaN = true ∧ 0 ≤ f64ValRat etaN ∧ f64ValRat etaN ≤ 1 ∧
    ((n : Rat) * eta64) / f64ValRat denomLo ≤ f64ValRat etaN ∧
    f64IsFinite oneMcLo = true ∧ f64ValRat oneMcLo ≤ 1 - f64ValRat coeffHi ∧
    3 / 4 ≤ f64ValRat oneMcLo ∧ 0 < f64ValRat oneMcLo := by
  have hn20 := dim_le_pow2Z20 hn
  have hOneF : f64IsFinite (4607182418800017408 : BitVec 64) = true := by decide
  have hOneV : f64ValRat (4607182418800017408 : BitVec 64) = 1 := f64ValRat_one
  have hEtaF : f64IsFinite (1 : BitVec 64) = true := by decide
  have hEtaV : f64ValRat (1 : BitVec 64) = 2 * eta64 := f64ValRat_ivEta
  have h4uSmall : 4 * u64 ≤ pow2Z (-50) := by
    unfold u64; have : 4 * pow2Z (-53) = pow2Z (-51) := by
      rw [show (-51 : Int) = -53 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
    have := pow2Z_le_of_le (show (-51 : Int) ≤ -50 by omega); grind
  have h4eSmall : 4 * eta64 ≤ pow2Z (-1000) := by
    unfold eta64; have : 4 * pow2Z (-1075) = pow2Z (-1073) := by
      rw [show (-1073 : Int) = -1075 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
    have := pow2Z_le_of_le (show (-1073 : Int) ≤ -1000 by omega); grind
  have hneg4 : pow2Z (-4) = 1 / 16 := pow2Z_neg_nat' 4 (by omega)
  have hneg5 : pow2Z (-5) = 1 / 32 := pow2Z_neg_nat' 5 (by omega)
  have hneg2 : pow2Z (-2) = 1 / 4 := pow2Z_neg_nat' 2 (by omega)
  have hnuNN : 0 ≤ f64ValRat nuHi :=
    Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) hnuLo
  have hcfExact : 0 ≤ f64ValRat nuHi / f64ValRat denomLo ∧
      f64ValRat nuHi / f64ValRat denomLo ≤ pow2Z (-31) := by
    refine ⟨rat_div_nonneg hnuNN hdenPos, ?_⟩
    rw [rat_div_le_iff hdenPos]
    have h31 : 2 * pow2Z (-32) = pow2Z (-31) := by rw [← pow2Z_add_one]; rfl
    have := Rat.mul_le_mul_of_nonneg_left hdenGeHalf (Rat.le_of_lt (pow2Z_pos (-31)))
    grind
  have hcfAbs : (f64ValRat nuHi / f64ValRat denomLo).abs ≤ pow2Z 800 := by
    rw [rat_abs_nn hcfExact.1]; exact Rat.le_trans hcfExact.2 (pow2Z_le_of_le (by omega))
  have ⟨hcfF, hcfUp⟩ := hCfC hnuF hdenF (by grind) hcfAbs
  have hcfLo := (hCfS hcfF).2.2.2
  have hcfLe : f64ValRat coeffHi ≤ 1 / 8 := by
    rw [rat_abs_nn hcfExact.1] at hcfUp
    have h1 : pow2Z (-31) ≤ 1 / 32 := by
      have h := pow2Z_le_of_le (show (-31 : Int) ≤ -5 by omega); rw [hneg5] at h; exact h
    have h2 : 4 * u64 * (f64ValRat nuHi / f64ValRat denomLo) ≤ 1 / 32 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hcfExact.2 (by have := u64_pos; grind : 0 ≤ 4 * u64)
      have h50 : pow2Z (-50) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have hm2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h4uSmall h50)
        (Rat.le_of_lt (pow2Z_pos (-31)))
      grind
    have h3 : pow2Z (-1000) ≤ 1 / 32 := by
      have h := pow2Z_le_of_le (show (-1000 : Int) ≤ -5 by omega); rw [hneg5] at h; exact h
    grind
  have hnEtaExact : 0 ≤ (n : Rat) * (2 * eta64) ∧ (n : Rat) * (2 * eta64) ≤ pow2Z (-1050) := by
    refine ⟨Rat.mul_nonneg Rat.natCast_nonneg (by have := eta64_pos; grind), ?_⟩
    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (by have := eta64_pos; grind : 0 ≤ 2 * eta64)
    have h1 : pow2Z 20 * (2 * eta64) = pow2Z (-1054) := by
      rw [two_mul_eta64]; unfold minSubnormal64; rw [← pow2Z_add]; rfl
    have h2 : pow2Z (-1054) ≤ pow2Z (-1050) := pow2Z_le_of_le (by omega)
    grind
  have hnEtaAbs : (f64ValRat nf * f64ValRat (1 : BitVec 64)).abs ≤ pow2Z 800 := by
    rw [hnfV, hEtaV, rat_abs_nn hnEtaExact.1]
    exact Rat.le_trans hnEtaExact.2 (pow2Z_le_of_le (by omega))
  have ⟨hnEtaF, hnEtaUp⟩ := hNEC hnfF hEtaF hnEtaAbs
  have hnEtaLo : (n : Rat) * (2 * eta64) ≤ f64ValRat nEtaHi := by
    have := (hNES hnEtaF).2.2; rwa [hnfV, hEtaV] at this
  have hnEtaLe : f64ValRat nEtaHi ≤ 1 / 4 := by
    rw [hnfV, hEtaV, rat_abs_nn hnEtaExact.1] at hnEtaUp
    have h1 : pow2Z (-1050) ≤ 1 / 16 := by
      have h := pow2Z_le_of_le (show (-1050 : Int) ≤ -4 by omega); rw [hneg4] at h; exact h
    have h2 : 4 * u64 * ((n : Rat) * (2 * eta64)) ≤ 1 / 16 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hnEtaExact.2
        (by have := u64_pos; grind : 0 ≤ 4 * u64)
      have h50 : pow2Z (-50) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have hm2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h4uSmall h50)
        (Rat.le_of_lt (pow2Z_pos (-1050)))
      grind
    have h3 : pow2Z (-1000) ≤ 1 / 16 := by
      have h := pow2Z_le_of_le (show (-1000 : Int) ≤ -4 by omega); rw [hneg4] at h; exact h
    grind
  have hetaNExact : 0 ≤ f64ValRat nEtaHi / f64ValRat denomLo ∧
      f64ValRat nEtaHi / f64ValRat denomLo ≤ 1 / 2 := by
    refine ⟨rat_div_nonneg (by grind) hdenPos, ?_⟩
    rw [rat_div_le_iff hdenPos]; grind
  have hetaNAbs : (f64ValRat nEtaHi / f64ValRat denomLo).abs ≤ pow2Z 800 := by
    rw [rat_abs_nn hetaNExact.1]
    exact Rat.le_trans hetaNExact.2 (by rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega))
  have ⟨hetaNF, hetaNUp⟩ := hEtaC hnEtaF hdenF (by grind) hetaNAbs
  have hetaNLo := (hEtaS hetaNF).2.2.2
  have hetaNLe1 : f64ValRat etaN ≤ 1 := by
    rw [rat_abs_nn hetaNExact.1] at hetaNUp
    have h1 : 4 * u64 * (f64ValRat nEtaHi / f64ValRat denomLo) ≤ 1 / 4 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hetaNExact.2
        (by have := u64_pos; grind : 0 ≤ 4 * u64)
      have h50 : pow2Z (-50) ≤ 1 / 2 := by rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
      grind
    have h2 : pow2Z (-1000) ≤ 1 / 4 := by
      have h := pow2Z_le_of_le (show (-1000 : Int) ≤ -2 by omega); rw [hneg2] at h; exact h
    grind
  have hetaNBd : ((n : Rat) * eta64) / f64ValRat denomLo ≤ f64ValRat etaN := by
    have h1 : (n : Rat) * eta64 ≤ f64ValRat nEtaHi := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos); grind
    have hdiv := rat_div_le_div_of_nonneg_right h1 hdenPos; grind
  have homcExact : 7 / 8 ≤ 1 - f64ValRat coeffHi ∧ 1 - f64ValRat coeffHi ≤ 1 := by grind
  have homcAbs :
      (f64ValRat (4607182418800017408 : BitVec 64) - f64ValRat coeffHi).abs ≤ pow2Z 800 := by
    rw [hOneV, rat_abs_nn (by grind : 0 ≤ 1 - f64ValRat coeffHi)]
    exact Rat.le_trans homcExact.2 (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega))
  have ⟨homcF, homcLoBd⟩ := hOmcC hOneF hcfF homcAbs
  have homcLe : f64ValRat oneMcLo ≤ 1 - f64ValRat coeffHi := by
    have := (hOmcS homcF).2.2; rwa [hOneV] at this
  have homcGe : 3 / 4 ≤ f64ValRat oneMcLo := by
    rw [hOneV, rat_abs_nn (by grind : 0 ≤ 1 - f64ValRat coeffHi)] at homcLoBd
    have h1 : 4 * u64 * (1 - f64ValRat coeffHi) ≤ pow2Z (-50) := by
      have := Rat.mul_le_mul_of_nonneg_left homcExact.2 (by have := u64_pos; grind : 0 ≤ 4 * u64)
      grind
    have h2 : pow2Z (-50) ≤ 1 / 16 := by
      have h := pow2Z_le_of_le (show (-50 : Int) ≤ -4 by omega); rw [hneg4] at h; exact h
    have h3 : pow2Z (-1000) ≤ 1 / 16 := by
      have h := pow2Z_le_of_le (show (-1000 : Int) ≤ -4 by omega); rw [hneg4] at h; exact h
    grind
  exact ⟨hcfLo, hetaNF, by grind, hetaNLe1, hetaNBd, homcF, homcLe, homcGe, by grind⟩

private theorem precompute_inv_pure {n : Nat}
    {nuHi denomLo coeffHi oneMcLo etaN inv1mcHi : BitVec 64}
    (hnuLo : (n : Rat) * u64 ≤ f64ValRat nuHi)
    (hdenLe : f64ValRat denomLo ≤ 1 - f64ValRat nuHi) (hdenPos : 0 < f64ValRat denomLo)
    (hcfLo : f64ValRat nuHi / f64ValRat denomLo ≤ f64ValRat coeffHi)
    (hetaNF : f64IsFinite etaN = true) (hetaNN : 0 ≤ f64ValRat etaN)
    (hetaLe1 : f64ValRat etaN ≤ 1)
    (hetaNBd : ((n : Rat) * eta64) / f64ValRat denomLo ≤ f64ValRat etaN)
    (homcF : f64IsFinite oneMcLo = true) (homcLe : f64ValRat oneMcLo ≤ 1 - f64ValRat coeffHi)
    (homcGe : 3 / 4 ≤ f64ValRat oneMcLo) (homcPos : 0 < f64ValRat oneMcLo)
    (hInvS : f64IsFinite inv1mcHi = true →
      f64IsFinite (4607182418800017408 : BitVec 64) = true ∧ f64IsFinite oneMcLo = true ∧
      f64ValRat oneMcLo ≠ 0 ∧
      f64ValRat (4607182418800017408 : BitVec 64) / f64ValRat oneMcLo ≤ f64ValRat inv1mcHi)
    (hInvC : f64IsFinite (4607182418800017408 : BitVec 64) = true → f64IsFinite oneMcLo = true →
      f64ValRat oneMcLo ≠ 0 →
      (f64ValRat (4607182418800017408 : BitVec 64) / f64ValRat oneMcLo).abs ≤ pow2Z 800 →
      f64IsFinite inv1mcHi = true ∧
      f64ValRat inv1mcHi ≤ f64ValRat (4607182418800017408 : BitVec 64) / f64ValRat oneMcLo +
        4 * u64 * (f64ValRat (4607182418800017408 : BitVec 64) / f64ValRat oneMcLo).abs +
        4 * eta64) :
    PreNormGood n etaN inv1mcHi := by
  have hOneF : f64IsFinite (4607182418800017408 : BitVec 64) = true := by decide
  have hOneV : f64ValRat (4607182418800017408 : BitVec 64) = 1 := f64ValRat_one
  have h4uSmall : 4 * u64 ≤ pow2Z (-50) := by
    unfold u64; have : 4 * pow2Z (-53) = pow2Z (-51) := by
      rw [show (-51 : Int) = -53 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
    have := pow2Z_le_of_le (show (-51 : Int) ≤ -50 by omega); grind
  have h4eSmall : 4 * eta64 ≤ pow2Z (-1000) := by
    unfold eta64; have : 4 * pow2Z (-1075) = pow2Z (-1073) := by
      rw [show (-1073 : Int) = -1075 + 1 + 1 by omega, pow2Z_add_one, pow2Z_add_one]; grind
    have := pow2Z_le_of_le (show (-1073 : Int) ≤ -1000 by omega); grind
  have hneg2 : pow2Z (-2) = 1 / 4 := pow2Z_neg_nat' 2 (by omega)
  have hinvExact : 0 ≤ 1 / f64ValRat oneMcLo ∧ 1 / f64ValRat oneMcLo ≤ 4 / 3 := by
    refine ⟨rat_div_nonneg (by decide) homcPos, ?_⟩
    rw [rat_div_le_iff homcPos]; grind
  have hinvAbs : (f64ValRat (4607182418800017408 : BitVec 64) /
      f64ValRat oneMcLo).abs ≤ pow2Z 800 := by
    rw [hOneV, rat_abs_nn hinvExact.1]
    have h2 : pow2Z 1 = (2 : Rat) := pow2Z_pos_nat' 1
    exact Rat.le_trans hinvExact.2
      (Rat.le_trans (by rw [h2]; grind : (4 / 3 : Rat) ≤ pow2Z 1) (pow2Z_le_of_le (by omega)))
  have ⟨hinvF, hinvUp⟩ := hInvC hOneF homcF (by grind) hinvAbs
  have hinvLo : 1 / f64ValRat oneMcLo ≤ f64ValRat inv1mcHi := by
    have := (hInvS hinvF).2.2.2; rwa [hOneV] at this
  have hinvLe2 : f64ValRat inv1mcHi ≤ 2 := by
    rw [hOneV, rat_abs_nn hinvExact.1] at hinvUp
    have h1 : 4 * u64 * (1 / f64ValRat oneMcLo) ≤ 1 / 3 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hinvExact.2 (by have := u64_pos; grind : 0 ≤ 4 * u64)
      have h50 : pow2Z (-50) ≤ 1 / 4 := by
        have h := pow2Z_le_of_le (show (-50 : Int) ≤ -2 by omega); rw [hneg2] at h; exact h
      grind
    have h2 : pow2Z (-1000) ≤ 1 / 3 := by
      have h := pow2Z_le_of_le (show (-1000 : Int) ≤ -2 by omega); rw [hneg2] at h; grind
    grind
  exact ⟨hetaNF, hinvF, hetaNN, hetaLe1, by grind, hinvLe2,
    ⟨nuHi, denomLo, coeffHi, oneMcLo, hnuLo, hdenLe, hdenPos,
     hcfLo, hetaNBd, homcLe, homcPos, hinvLo, by grind⟩⟩

/-- **Tier-2 Strengthened `bwen_vsolv_precompute_norms` WP Theorem (`<= std3`):**
Proves `GrpFrobOk P M_X sb'.gfrobWs` (`∑_{j ∈ g} ‖X_j‖₂² ≤ grp_frob[g] ≤ 64 n p M_X² + 66 p`)
alongside `ColNormHiOk`, `ColNorm2Ok`, and `ColNorm2Tier2Ok`! -/
public theorem bwen_vsolv_precompute_norms_tier2_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiTier2Spec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoTier2Spec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiTier2Spec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiTier2Spec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiTier2Spec)
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec) :
    ∀ xs m Q X, bwenVsolvPrecomputeNormsTier2Spec xs m Q X →
      Func.wp Γ bwen_vsolv_precompute_norms_body xs m Q X := by
  rintro ⟨probPtr, stPtr, ⟨⟩⟩ mem Q X ⟨ps, pb, P, st, sb, R, hm, hVal, hwf, hQ⟩
  unfold Func.wp bwen_vsolv_precompute_norms_body
  have hVal0 := hVal
  rcases hVal with ⟨hPn, hPp, hPng, _, _, _, _, _, _, _, _,
    hxL, _, _, _, _, _, _, hgL, hX, _, _, hGpos, hGzero⟩
  rcases hwf with ⟨hbL, hthL, hscL, hcn2L0, hcnhL0, hgfL0, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  let grpPtrMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs
  let grpRestMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp
    else array (t := i32) ps.pGroupKind pb.gKindWs ⋆ array64 ps.pGroupW pb.gWws
  obtain ⟨Rconst, hRconstDef⟩ : ∃ Rconst : Mem 64 → Prop, Rconst =
    (probRestMem probPtr ps ⋆ stateRestMem stPtr st ⋆
      array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      grpRestMem ⋆ array64 st.pBeta sb.betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
      array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pR sb.rWs ⋆
      array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
      array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R) := ⟨_, rfl⟩
  let MemState := NormsMem probPtr stPtr ps pb st grpPtrMem Rconst
  have hGrpSplit :
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) = (grpPtrMem ⋆ grpRestMem) := by
    dsimp only [grpPtrMem, grpRestMem]
    by_cases h0 : ps.nGroups = 0#64
    · simp only [h0, ↓reduceIte, sep_emp]
    · simp only [h0, ↓reduceIte]; fperm
  have hMemEq : ∀ tmpLo tmpHi cn2Ws cnhWs gfrobWs m0,
      (ProbMem probPtr ps pb ⋆
        VsolvStateMem stPtr (setTmp st tmpLo tmpHi) (setNormBufs sb cn2Ws cnhWs gfrobWs) ⋆ R) m0 ↔
      MemState tmpLo tmpHi cn2Ws cnhWs gfrobWs m0 := by
    intro tmpLo tmpHi cn2Ws cnhWs gfrobWs m0
    unfold ProbMem VsolvStateMem
    rw [bwenProbMem_split_norms, bwenVsolvStateMem_split_norms, hGrpSplit]
    dsimp only [setTmp, setNormBufs, stateRestMem, MemState, NormsMem]
    rw [hRconstDef]; dsimp only [stateRestMem]
    constructor <;> intro h <;> exact sep_cast h (by fperm)
  clear hRconstDef hGrpSplit
  have hWfOf : ∀ tmpLo tmpHi cn2Ws cnhWs gfrobWs,
      cn2Ws.length = P.p → cnhWs.length = P.p → gfrobWs.length = P.effNg →
      VsolvBufsWf P.n P.p P.ng (setTmp st tmpLo tmpHi) (setNormBufs sb cn2Ws cnhWs gfrobWs) :=
    fun _ _ _ _ _ h2 hh hgf => ⟨hbL, hthL, hscL, h2, hh, hgf, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  have hRetFalse : ∀ tmpLo tmpHi cn2Ws cnhWs m0,
      cn2Ws.length = P.p → cnhWs.length = P.p →
      MemState tmpLo tmpHi cn2Ws cnhWs sb.gfrobWs m0 →
      ¬(∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) → Q (false, ()) m0 :=
    fun tmpLo tmpHi cn2Ws cnhWs m0 h2 hh hm0 hnotB =>
      hQ false (setTmp st tmpLo tmpHi) (setNormBufs sb cn2Ws cnhWs sb.gfrobWs) m0
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl
        (hWfOf tmpLo tmpHi cn2Ws cnhWs sb.gfrobWs h2 hh hgfL0)
        ((hMemEq tmpLo tmpHi cn2Ws cnhWs sb.gfrobWs m0).mpr hm0)
        (fun hB => absurd hB hnotB) (fun h => nomatch h)
  have hm0 := (hMemEq st.cert.tmp_lo st.cert.tmp_hi sb.cn2Ws sb.cnhWs sb.gfrobWs mem).mp hm
  dsimp only [MemState, NormsMem] at hm0; clear hm
  -- A priori numerical bounds for `n ≤ 2^20`: guarantees `have_bound = true` & `PreNormGood`!
  have hnf := uitofp64_exact_lt_2_53 ps.n.toNat (by unfold bwenMaxDim at hPnMax; omega)
  have hnfF : f64IsFinite (f64OfInt (ps.n.toNat : Int)) = true := hnf.1
  have hnfV : f64ValRat (f64OfInt (ps.n.toNat : Int)) = (P.n : Rat) := by rw [hnf.2, hPn]
  sym =>
    fsteps_nogrp
    fcall hMulHi; rename_i nuHi hNuHiS hNuHiC
    fsteps_nogrp
    fcall hSubLo; rename_i denomLo hDenomLoS hDenomLoC
    fsteps_nogrp
    ftactic =>
      have ⟨hnuF, hnuLo, hnuLe, hdenF, hdenLe, hdenGeHalf, hdenPos⟩ :=
        precompute_nu_denom_pure hPnMax hnfF hnfV hNuHiS hNuHiC hDenomLoS hDenomLoC
      refine wp_join_same_eb (ts := [f64, f64])
        (fun (etaN, inv1mcHi, ()) => PreNormGood P.n etaN inv1mcHi)
        (fun Jctx hJctx => ?_) (fun _ (etaN, inv1mcHi, ()) hPreGood => ?_)
      · sym =>
          fsteps_nogrp
          · fcall hDivHi; rename_i coeffHi hCoeffHiS hCoeffHiC
            fsteps_nogrp
            fcall hMulHi; rename_i nEtaHi hNEtaHiS hNEtaHiC
            fsteps_nogrp
            fcall hDivHi; rename_i etaN hEtaNS hEtaNC
            fsteps_nogrp
            fcall hSubLo; rename_i oneMcLo hOneMcLoS hOneMcLoC
            fsteps_nogrp
            ftactic =>
              have ⟨hcfLo, hetaNF, hetaNN, hetaLe1, hetaNBd, homcF, homcLe, homcGe, homcPos⟩ :=
                precompute_mid_pure hPnMax hnfF hnfV hnuF hnuLo hnuLe hdenF hdenGeHalf hdenPos
                  hCoeffHiS hCoeffHiC hNEtaHiS hNEtaHiC hEtaNS hEtaNC hOneMcLoS hOneMcLoC
              refine wp_join_same_eb (ts := [f64])
                (fun (inv1mcHi, ()) => PreNormGood P.n etaN inv1mcHi)
                (fun Jomc hJomc => ?_) (fun _ (inv1mcHi, ()) hOk => ?_)
              · sym =>
                  fsteps_nogrp
                  · fcall hDivHi; rename_i inv1mcHi hInv1mcHiS hInv1mcHiC
                    fsteps_nogrp
                    tactic =>
                      exact precompute_inv_pure hnuLo hdenLe hdenPos hcfLo hetaNF hetaNN hetaLe1
                        hetaNBd homcF homcLe homcGe homcPos hInv1mcHiS hInv1mcHiC
                  · tactic =>
                      have hgt := (fcmpLeaf_gt_zero_iff homcF).mpr homcPos
                      have hne : fcmpLeaf .gt .d oneMcLo 0#64 = false := by assumption
                      rw [hgt] at hne; cases hne
                  · tactic =>
                      exact absurd (by assumption) ((f64IsFinite_iff_expMask oneMcLo).mp homcF)
              · peel_blocks
                sym => fsteps_nogrp; tactic => exact hOk
          · tactic =>
              have hgt := (fcmpLeaf_gt_zero_iff hdenF).mpr hdenPos
              have hne : fcmpLeaf .gt .d denomLo 0#64 = false := by assumption
              rw [hgt] at hne; cases hne
          · tactic =>
              exact absurd (by assumption) ((f64IsFinite_iff_expMask denomLo).mp hdenF)
      · peel_blocks
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_same_eb (ts := [.bool])
              (fun (haveBound, ()) => haveBound = true ∧ PreNormGood P.n etaN inv1mcHi)
              (fun Jhb hJhb => ?_) (fun _ (haveBound, ()) hHaveTrue => ?_)
            · sym =>
                fsteps_nogrp
                · tactic => exact ⟨rfl, hPreGood⟩
                · tactic =>
                    exact absurd (by assumption) ((f64IsFinite_iff_expMask etaN).mp hPreGood.1)
                · tactic =>
                    exact absurd (by assumption)
                      ((f64IsFinite_iff_expMask inv1mcHi).mp hPreGood.2.1)
            · peel_blocks
              dsimp only
              fsplit_wp (norms_loop1_tier2_wp hAddHi hMulHi hSqrtHi hDot hVal0 hcn2L0 hcnhL0 hgfL0
                hHaveTrue hm0 hRetFalse (fun tmpLo tmpHi cn2Ws cnhWs gfrobWs m2 hcn2L hcnhL hgfL
                  hm2 hColAll hGrpOk =>
                hQ true (setTmp st tmpLo tmpHi) (setNormBufs sb cn2Ws cnhWs gfrobWs) m2
                  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  (hWfOf tmpLo tmpHi cn2Ws cnhWs gfrobWs hcn2L hcnhL hgfL)
                  ((hMemEq tmpLo tmpHi cn2Ws cnhWs gfrobWs m2).mpr hm2)
                  (fun _ => rfl) fun _ =>
                  ⟨⟨hcnhL, fun k => (hColAll k).2.2.2⟩,
                   fun _ _ _ _ _ hXbd => ⟨hcn2L, fun k =>
                     let hk := hColAll k; ⟨hk.1, hk.2.1, hk.2.2.1 hXbd⟩⟩,
                   fun hXbd => ⟨hcn2L, fun k =>
                     let hk := hColAll k; ⟨hk.1, hk.2.1, hk.2.2.1 hXbd⟩⟩,
                   hGrpOk⟩))

public theorem bwenVsolvPrecomputeNormsTier2Spec_implies {xs m Q X}
    (h : bwenVsolvPrecomputeNormsSpec xs m Q X) :
    bwenVsolvPrecomputeNormsTier2Spec xs m Q X := by
  rcases xs with ⟨probPtr, stPtr, ⟨⟩⟩
  rcases h with ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hQ⟩
  exact ⟨ps, pb, P, st, sb, R, hm, hVal, hWf,
    fun ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
      h17 h18 h19 h20 h21 h22 h23 h24 hWf' hm' hComp hOk =>
      hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
        h17 h18 h19 h20 h21 h22 h23 h24 hWf' hm' hComp
        (fun hT => let h := hOk hT; ⟨h.1, h.2.1⟩)⟩

#assert_std3 bwen_vsolv_precompute_norms_tier2_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
