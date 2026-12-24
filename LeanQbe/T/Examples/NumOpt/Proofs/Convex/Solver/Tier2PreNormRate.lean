/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2FpKit
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.CoreMath
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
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
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore.Kit (bv64_addr_idx bv64_addr_idx4
  colSlice_abs_bound colSlice_len_getD colSlice_props col_off_bound eq_of_le_of_not_ult
  list_lt lt_of_lt_succ_ne lt_pow64_sub1_of_lt_dim mul_toNat_col nat_sub_succ_lt pow2Z_neg_nat
  r_add_div r_add_le r_al r_an r_ar r_div_mul_cancel r_e_nn r_le_add_comm_of_sub r_le_add_l
  r_le_add_r r_le_lt r_le_one_mul r_lt_le r_ml r_mn r_mr r_mul_one_div r_mul_sub r_nadd r_nadd_q
  r_nat_pos r_nle r_nmul r_nmul_q r_nn r_p2_mul4_eq r_qadd_n r_qeq_n r_qle r_qle_n r_qlt_n
  r_qmul_n r_qmul_q r_qnn r_sub_le r_sub_le_self r_sub_mul r_sub_nn r_sub_pos r_tr r_two_mul
  r_u_mul_le r_u_nn rat_abs_of_nonneg store_array64_f64 wp_jnz_f wp_jnz_split wp_jnz_t
  wp_join_same_eb)

/-! ## 1. Pure `Rat` & `pow2Z` Micro-Helpers -/

private theorem pow2Z_pos_nat' (k : Nat) : pow2Z (k : Int) = ((2 ^ k : Nat) : Rat) := by
  rw [pow2Z_ofNat, pow2Nat_eq_natCast]

private theorem r_qeq_q (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && (a * d == c * b)) = true) :
    (OfNat.ofNat a : Rat) / OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat d :=
  Rat.le_antisymm
    (r_qle a b c d (by
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h ⊢
      exact ⟨⟨h.1.1, h.1.2⟩, Nat.le_of_eq h.2⟩))
    (r_qle c d a b (by
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, Nat.le_of_eq h.2.symm⟩))

private theorem r_qsub_q (a b d c : Nat) (h : c + b = a) :
    (OfNat.ofNat a : Rat) / OfNat.ofNat d - OfNat.ofNat b / OfNat.ofNat d =
      OfNat.ofNat c / OfNat.ofNat d := by
  have ha : (OfNat.ofNat c : Rat) + OfNat.ofNat b = OfNat.ofNat a := by
    change ((c : Nat) : Rat) + ((b : Nat) : Rat) = ((a : Nat) : Rat)
    rw [← Rat.natCast_add, h]
  rw [← ha, ← r_add_div, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private theorem dim_le_pow2Z20 {m : Nat} (h : m ≤ bwenMaxDim) : (m : Rat) ≤ pow2Z 20 := by
  rw [show (20 : Int) = ((20 : Nat) : Int) from rfl, pow2Z_pos_nat' 20]
  exact Rat.natCast_le_natCast.mpr h

private theorem ratSq_le_pow2Z200 {M_X : Rat} (h0 : 0 ≤ M_X) (h100 : M_X ≤ pow2Z 100) :
    ratSq M_X ≤ pow2Z 200 := by
  have h := rat_sq_le_sq_of_abs_le (a := M_X) (b := pow2Z 100)
    (by rw [rat_abs_of_nonneg h0, rat_abs_of_nonneg (Rat.le_of_lt (pow2Z_pos 100))]; exact h100)
  have h200 : ratSq (pow2Z 100) = pow2Z 200 := by unfold ratSq; rw [← pow2Z_add]; rfl
  rwa [h200] at h

private theorem r_p2_le_q (e : Int) (k a b : Nat) (he : e ≤ -(k : Int)) (hk : 0 < k)
    (hq : (Nat.ble 1 (2 ^ k) && Nat.ble 1 b && Nat.ble (1 * b) (a * 2 ^ k)) = true) :
    pow2Z e ≤ OfNat.ofNat a / OfNat.ofNat b :=
  r_tr (pow2Z_le_of_le he) (by rw [pow2Z_neg_nat k hk]; exact r_qle 1 (2 ^ k) a b hq)

private theorem four_u64_le_tenth : 4 * u64 ≤ 1 / 10 := r_u_mul_le 4 1 10 rfl

private theorem four_u64_le_pow2Z_neg50 : 4 * u64 ≤ pow2Z (-50) := by
  unfold u64; rw [r_p2_mul4_eq]; exact pow2Z_le_of_le (by decide)

private theorem four_eta64_le_pow2Z_neg1000 : 4 * eta64 ≤ pow2Z (-1000) := by
  unfold eta64; rw [r_p2_mul4_eq]; exact pow2Z_le_of_le (by decide)

private theorem four_eta64_le_tenth : 4 * eta64 ≤ 1 / 10 :=
  r_tr four_eta64_le_pow2Z_neg1000 (r_p2_le_q (-1000) 4 1 10 (by decide) (by decide) rfl)

private theorem zero_le_four_u64 : (0 : Rat) ≤ 4 * u64 := r_mn (r_nle 0 4 rfl) r_u_nn

private theorem one_le_one_add_four_u64 : (1 : Rat) ≤ 1 + 4 * u64 := r_le_add_r zero_le_four_u64

private theorem zero_le_one_add_four_u64 : (0 : Rat) ≤ 1 + 4 * u64 :=
  r_tr (r_nle 0 1 rfl) one_le_one_add_four_u64

private theorem zero_le_two_eta64 : (0 : Rat) ≤ 2 * eta64 := r_mn (r_nle 0 2 rfl) r_e_nn

private theorem rat_pos_of_ge_three_fourths {a : Rat} (h : 3 / 4 ≤ a) : 0 < a :=
  r_lt_le (rat_div_pos (r_nat_pos (n := 3) rfl) (r_nat_pos (n := 4) rfl)) h

private theorem r_hi_tenth {x y : Rat} (hx : 0 ≤ x)
    (hy : y ≤ x + 4 * u64 * x + 4 * eta64) : y ≤ (11 / 10) * x + 1 / 10 := by
  have h1 : x + 4 * u64 * x + 4 * eta64 ≤ x + (1 / 10) * x + 1 / 10 :=
    r_add_le (r_al (r_mr four_u64_le_tenth hx)) four_eta64_le_tenth
  have h2 : x + (1 / 10 : Rat) * x = (11 / 10) * x := by
    rw [show x + (1 / 10 : Rat) * x = (1 + 1 / 10) * x by rw [Rat.add_mul, Rat.one_mul],
      r_nadd_q 1 1 10 11 rfl]
  exact r_tr hy (h2 ▸ h1)

private theorem r_hi_small {x y b : Rat} (hx0 : 0 ≤ x) (hxb : x ≤ b)
    (hy : y ≤ x + 4 * u64 * x + 4 * eta64) : y ≤ b + pow2Z (-50) * b + pow2Z (-1000) :=
  r_tr hy (r_add_le (r_add_le hxb
    (r_tr (r_mr four_u64_le_pow2Z_neg50 hx0) (r_ml hxb (Rat.le_of_lt (pow2Z_pos (-50))))))
    four_eta64_le_pow2Z_neg1000)

private theorem r_lo_small {x y : Rat} (hx1 : x ≤ 1)
    (hy : x - (4 * u64 * x + 4 * eta64) ≤ y) :
    x - (pow2Z (-50) + pow2Z (-1000)) ≤ y := by
  have hm : 4 * u64 * x ≤ pow2Z (-50) := by
    have h1 := r_ml hx1 zero_le_four_u64
    rw [Rat.mul_one] at h1; exact r_tr h1 four_u64_le_pow2Z_neg50
  exact r_tr (r_sub_le Rat.le_refl (r_add_le hm four_eta64_le_pow2Z_neg1000)) hy

private theorem r_le_sub_of_add_le {a b c : Rat} (h : a + b ≤ c) : a ≤ c - b := by
  have h1 := r_ar (c := -b) h
  rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1

private theorem r_sub_le_add_of_neg_le_sub {a b c d : Rat} (h : -(a + b) ≤ c - d) :
    d - a ≤ c + b := by
  have h1 : d - (a + b) ≤ c := by
    have h2 := r_ar (c := d) h
    rw [Rat.sub_add_cancel, Rat.add_comm, ← Rat.sub_eq_add_neg] at h2
    exact h2
  have h2 := r_ar (c := b) h1
  rwa [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, Rat.add_assoc, Rat.neg_add_cancel,
    Rat.add_zero, ← Rat.sub_eq_add_neg] at h2

private theorem twenty_n_MX2_le_pow2Z230 {n : Nat} {M_X : Rat}
    (hn : n ≤ bwenMaxDim) (h0 : 0 ≤ M_X) (h100 : M_X ≤ pow2Z 100) :
    20 * (n : Rat) * ratSq M_X + 23 ≤ pow2Z 230 := by
  have h1 := r_mr (dim_le_pow2Z20 hn) (ratSq_nonneg M_X)
  have h2 := r_ml (ratSq_le_pow2Z200 h0 h100) (Rat.le_of_lt (pow2Z_pos 20))
  rw [← pow2Z_add] at h2
  have h20 : (20 : Rat) ≤ pow2Z 5 := by
    rw [show (5 : Int) = ((5 : Nat) : Int) from rfl, pow2Z_pos_nat' 5]; exact r_nle 20 32 rfl
  have h3 : 20 * pow2Z (20 + 200) ≤ pow2Z 225 := by
    have hm := r_mr h20 (Rat.le_of_lt (pow2Z_pos 220))
    rwa [← pow2Z_add] at hm
  have hprod : 20 * (n : Rat) * ratSq M_X ≤ pow2Z 225 := by
    rw [Rat.mul_assoc]; exact r_tr (r_ml (r_tr h1 h2) (r_nle 0 20 rfl)) h3
  have h23 : (23 : Rat) ≤ pow2Z 225 :=
    r_tr (by
      rw [show (5 : Int) = ((5 : Nat) : Int) from rfl, pow2Z_pos_nat' 5]; exact r_nle 23 32 rfl)
      (pow2Z_le_of_le (a := 5) (by decide))
  have hsum := r_add_le hprod h23
  rw [← r_two_mul, ← pow2Z_add_one] at hsum
  exact r_tr hsum (pow2Z_le_of_le (by decide))

private theorem pow_one_add_four_u64_le_two {p k : Nat}
    (hp : p ≤ bwenMaxDim) (hk : k ≤ p) : ratPow (1 + 4 * u64) k ≤ 2 := by
  have h4uP : (p : Rat) * (4 * u64) ≤ 1 / 2 := by
    have hm := r_mr (dim_le_pow2Z20 hp) zero_le_four_u64
    have h4 : pow2Z 20 * (4 * u64) = pow2Z (-31) := by
      unfold u64; rw [r_p2_mul4_eq, ← pow2Z_add]; rfl
    exact r_tr hm (h4 ▸ by rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide))
  have h4uk : (k : Rat) * (4 * u64) ≤ 1 / 2 :=
    r_tr (r_mr (Rat.natCast_le_natCast.mpr hk) zero_le_four_u64) h4uP
  have h4uk1 : (k : Rat) * (4 * u64) < 1 := r_le_lt h4uk (r_qlt_n 1 2 1 rfl)
  have hgam := one_add_pow_sub_one_le_gamma zero_le_four_u64 k h4uk1
  unfold highamGamma at hgam
  have hden : 0 < 1 - (k : Rat) * (4 * u64) := r_sub_pos h4uk1
  have hdiv : (k : Rat) * (4 * u64) / (1 - (k : Rat) * (4 * u64)) ≤ 1 := by
    rw [rat_div_le_iff hden, Rat.one_mul]
    have hsum : (k : Rat) * (4 * u64) + (k : Rat) * (4 * u64) ≤ 1 := by
      have h := r_add_le h4uk h4uk
      rwa [r_add_div, r_nadd 1 1 2 rfl, r_qeq_n 2 2 1 rfl] at h
    exact r_le_sub_of_add_le hsum
  have hle := r_le_add_comm_of_sub (r_tr hgam hdiv)
  rwa [r_nadd 1 1 2 rfl] at hle

/-! ## 2. Public Tier-2 Specifications (`ColNorm2Tier2Ok`, `GrpFrobOk`, Spec) -/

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

/-! ## 3. Pure Precompute, Column-Norm, & Frobenius Bounds -/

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

private def ColNormHiSound (P : UnifiedProb) (k : Fin P.p) (wh : BitVec 64) : Prop :=
  ∀ M_X : Rat, 0 ≤ M_X → M_X ≤ pow2Z 100 →
    (∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ M_X) →
    f64IsFinite wh = true ∧ 0 ≤ f64ValRat wh ∧
    P.colSq k ≤ ratSq (f64ValRat wh) ∧
    ratSq (f64ValRat wh) ≤ 18 * (P.n : Rat) * ratSq M_X + 19

private def ColEntryOk (P : UnifiedProb) (k : Fin P.p) (w2 wh : BitVec 64) : Prop :=
  f64IsFinite w2 = true ∧ 0 ≤ f64ValRat w2 ∧
  ((∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ pow2Z 200) →
    (f64ValRat w2 - P.colSq k).abs ≤
      2 * (P.n : Rat) * u64 * P.colSq k + 2 * (P.n : Rat) * eta64) ∧
  (f64IsFinite wh = true → 0 ≤ f64ValRat wh ∧ P.colSq k ≤ ratSq (f64ValRat wh))

private def GrpFrobEntryOk (P : UnifiedProb) (gF : Fin P.effNg) (valF : BitVec 64) : Prop :=
  ∀ M_X : Rat, 0 ≤ M_X → M_X ≤ pow2Z 100 →
    (∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ M_X) →
    f64IsFinite valF = true ∧
    rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.colSq c) ≤ f64ValRat valF ∧
    f64ValRat valF ≤ 64 * (P.n : Rat) * (P.p : Rat) * ratSq M_X + 66 * (P.p : Rat)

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
  have hpowX : ratPow (1 + u64) dX ≤ ratPow (1 + u64) n :=
    ratPow_mono_of_ge_one (r_le_add_r r_u_nn) hdX
  have hgam := one_add_pow_sub_one_le_gamma r_u_nn n hnu_lt1
  unfold highamGamma at hgam
  have hdenNuNe : 1 - (n : Rat) * u64 ≠ 0 := Rat.ne_of_gt (r_sub_pos hnu_lt1)
  have hpow_n : ratPow (1 + u64) n ≤ 1 / (1 - (n : Rat) * u64) := by
    have heq : 1 + ((n : Rat) * u64) / (1 - (n : Rat) * u64) = 1 / (1 - (n : Rat) * u64) := by
      have h1 : (1 : Rat) = (1 - (n : Rat) * u64) / (1 - (n : Rat) * u64) := by
        rw [Rat.div_def, Rat.mul_inv_cancel _ hdenNuNe]
      conv => lhs; lhs; rw [h1]
      rw [r_add_div, Rat.sub_add_cancel]
    exact heq ▸ r_le_add_comm_of_sub hgam
  have hcx_le : cX * eta64 ≤ f64ValRat etaN := by
    have h1 := r_ml (r_tr hpowX hpow_n) (r_nn (n := n))
    have h2 := r_mr (r_tr hcX h1) r_e_nn
    have heq : (n : Rat) * (1 / (1 - (n : Rat) * u64)) * eta64 =
        ((n : Rat) * eta64) / (1 - (n : Rat) * u64) := by
      rw [r_mul_one_div, Rat.div_def, Rat.div_def, Rat.mul_assoc,
        Rat.mul_comm ((1 - (n : Rat) * u64)⁻¹), ← Rat.mul_assoc]
    exact r_tr h2 (heq ▸ r_tr heta_bd hetaN)
  have hna_nn : 0 ≤ normSq a := normSq_nonneg a
  have hmul_na := r_mr (r_tr (r_sub_le hpowX Rat.le_refl) (r_tr hgam hcf)) hna_nn
  have hbdL := (rat_abs_le_iff.mp hbdX).1
  have h1mc_na : f64ValRat oneMcLo * normSq a ≤ f64ValRat c2 + f64ValRat etaN := by
    have h1 := r_mr honeMc hna_nn
    rw [r_sub_mul, Rat.one_mul] at h1
    have h2 : normSq a - f64ValRat coeffHi * normSq a ≤
        normSq a - (ratPow (1 + u64) dX - 1) * normSq a := r_sub_le Rat.le_refl hmul_na
    have h3 : normSq a - (ratPow (1 + u64) dX - 1) * normSq a ≤ f64ValRat c2 + cX * eta64 :=
      r_sub_le_add_of_neg_le_sub hbdL
    exact r_tr h1 (r_tr h2 (r_tr h3 (r_al hcx_le)))
  have h1 := r_ml h1mc_na (rat_div_nonneg (r_nle 0 1 rfl) honeMcPos)
  have h2 : (1 / f64ValRat oneMcLo) * (f64ValRat oneMcLo * normSq a) = normSq a := by
    rw [← Rat.mul_assoc, r_div_mul_cancel (Rat.ne_of_gt honeMcPos), Rat.one_mul]
  have hsum_nn : 0 ≤ f64ValRat c2 + f64ValRat etaN :=
    r_tr (r_mn (Rat.le_of_lt honeMcPos) hna_nn) h1mc_na
  have h3 := r_mr hinv hsum_nn
  have h4 := r_ml hSum hinvNN
  exact r_tr (h2 ▸ h1) (r_tr h3 (r_tr h4 hMul))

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
  have hpow2 : ratPow (1 + 4 * u64) k ≤ 2 := pow_one_add_four_u64_le_two hp (Nat.le_of_lt hk)
  have hpow1 : 1 ≤ ratPow (1 + 4 * u64) k := by
    have h := ratPow_mono_of_ge_one one_le_one_add_four_u64 (Nat.zero_le k)
    rwa [ratPow_zero] at h
  have h4eta1 : 4 * eta64 ≤ 1 := r_tr four_eta64_le_tenth (r_qle_n 1 10 1 rfl)
  let B : Rat := 20 * (n : Rat) * ratSq M_X + 23
  have hBnn : 0 ≤ B := r_an (r_mn (r_mn (r_nle 0 20 rfl) r_nn) (ratSq_nonneg M_X)) (r_nle 0 23 rfl)
  have hsumLe800 : acc + sq ≤ pow2Z 800 := by
    have hB : B ≤ pow2Z 230 := twenty_n_MX2_le_pow2Z230 hn hMX0 hMX100
    have hkp : (k : Rat) ≤ pow2Z 20 :=
      r_tr (Rat.natCast_le_natCast.mpr (Nat.le_of_lt hk)) (dim_le_pow2Z20 hp)
    have hacc252 : acc ≤ pow2Z 252 := by
      have h1 := r_mr hpow2 (r_mn (r_nn (n := k)) hBnn)
      have h2 := r_ml (r_tr (r_mr hkp hBnn) (r_ml hB (Rat.le_of_lt (pow2Z_pos 20)))) (r_nle 0 2 rfl)
      rw [← pow2Z_add, ← pow2Z_add_one] at h2
      exact r_tr haccLe (r_tr h1 (r_tr h2 (pow2Z_le_of_le (by decide))))
    have hsq252 : sq ≤ pow2Z 252 :=
      r_tr hsqLe (r_tr (r_al (r_nle 22 23 rfl)) (r_tr hB (pow2Z_le_of_le (by decide))))
    have hsum := r_add_le hacc252 hsq252
    rw [← r_two_mul, ← pow2Z_add_one] at hsum
    exact r_tr hsum (pow2Z_le_of_le (by decide))
  refine ⟨hsumLe800, ?_⟩
  rw [rat_abs_of_nonneg (r_an hacc0 hsq0)]
  have hstep1 : acc + sq + 4 * u64 * (acc + sq) + 4 * eta64 ≤ (1 + 4 * u64) * (acc + sq + 1) := by
    have heq : (1 + 4 * u64) * (acc + sq + 1) =
        (acc + sq + 4 * u64 * (acc + sq) + 1) + 4 * u64 := by
      rw [Rat.mul_add, Rat.mul_one, Rat.add_mul, Rat.one_mul, ← Rat.add_assoc]
    rw [heq]
    exact r_tr (r_al h4eta1) (r_le_add_r zero_le_four_u64)
  have hstep2 : acc + sq + 1 ≤ ratPow (1 + 4 * u64) k * (((k + 1 : Nat) : Rat) * B) := by
    have hsq1 : sq + 1 ≤ B := by
      have h := r_ar (c := (1 : Rat)) hsqLe
      rwa [Rat.add_assoc, r_nadd 22 1 23 rfl] at h
    have h1 : sq + 1 ≤ ratPow (1 + 4 * u64) k * B := by
      have hm := r_mr hpow1 hBnn; rw [Rat.one_mul] at hm; exact r_tr hsq1 hm
    have h2 := r_add_le haccLe h1
    rw [Rat.add_assoc]
    have hrhs : ratPow (1 + 4 * u64) k * ((k : Rat) * B) + ratPow (1 + 4 * u64) k * B =
        ratPow (1 + 4 * u64) k * (((k + 1 : Nat) : Rat) * B) := by
      rw [← Rat.mul_add, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
        Rat.add_mul, Rat.one_mul]
    exact hrhs ▸ h2
  have hstep3 := r_ml hstep2 zero_le_one_add_four_u64
  rw [← Rat.mul_assoc, ← ratPow_succ] at hstep3
  exact r_tr hstep1 hstep3

private theorem frob_final_le {n p sz : Nat} {M_X : Rat}
    (hp : p ≤ bwenMaxDim) (hsz : sz ≤ p) :
    ratPow (1 + 4 * u64) sz * ((sz : Rat) * (20 * (n : Rat) * ratSq M_X + 23)) ≤
      64 * (n : Rat) * (p : Rat) * ratSq M_X + 66 * (p : Rat) := by
  let B : Rat := 20 * (n : Rat) * ratSq M_X + 23
  have hBnn : 0 ≤ B := r_an (r_mn (r_mn (r_nle 0 20 rfl) r_nn) (ratSq_nonneg M_X)) (r_nle 0 23 rfl)
  have h1 := r_mr (pow_one_add_four_u64_le_two hp hsz) (r_mn (r_nn (n := sz)) hBnn)
  have h2 := r_ml (r_mr (Rat.natCast_le_natCast.mpr hsz) hBnn) (r_nle 0 2 rfl)
  have h3 : 2 * ((p : Rat) * B) = 40 * (n : Rat) * (p : Rat) * ratSq M_X + 46 * (p : Rat) := by
    dsimp only [B]
    rw [Rat.mul_add, Rat.mul_add, ← Rat.mul_assoc 2, Rat.mul_comm (2 : Rat) (p : Rat),
      Rat.mul_comm (p : Rat) (23 : Rat), ← Rat.mul_assoc 2, r_nmul 2 23 46 rfl]
    congr 1
    rw [Rat.mul_comm (p : Rat) 2, Rat.mul_assoc 2 (p : Rat),
      Rat.mul_comm (p : Rat) (20 * (n : Rat) * ratSq M_X), Rat.mul_assoc (20 * (n : Rat)),
      Rat.mul_comm (ratSq M_X) (p : Rat), ← Rat.mul_assoc (20 * (n : Rat)),
      ← Rat.mul_assoc 2, ← Rat.mul_assoc 2, ← Rat.mul_assoc 2 20, r_nmul 2 20 40 rfl]
  have h4 := r_mn (r_mn (r_nn (n := n)) (r_nn (n := p))) (ratSq_nonneg M_X)
  have h5 : 40 * (n : Rat) * (p : Rat) * ratSq M_X ≤ 64 * (n : Rat) * (p : Rat) * ratSq M_X := by
    have hm := r_mr (r_nle 40 64 rfl) h4
    rwa [← Rat.mul_assoc 40, ← Rat.mul_assoc 40, ← Rat.mul_assoc 64, ← Rat.mul_assoc 64] at hm
  exact r_tr h1 (r_tr h2 (h3 ▸ r_add_le h5 (r_mr (r_nle 46 66 rfl) r_nn)))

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
  let t : Rat := (n : Rat) * ratSq M_X
  have ht0 : 0 ≤ t := r_mn r_nn (ratSq_nonneg M_X)
  have hnnSq : 0 ≤ f64ValRat cn * f64ValRat cn := ratSq_nonneg _
  have hcnHi' : f64ValRat cn * f64ValRat cn ≤ 18 * t + 19 := by
    dsimp only [t]; rwa [← Rat.mul_assoc]
  have hsqBd800 : (f64ValRat cn * f64ValRat cn).abs ≤ pow2Z 800 := by
    rw [rat_abs_of_nonneg hnnSq]
    have h1 : 18 * t + 19 ≤ 20 * t + 23 := r_add_le (r_mr (r_nle 18 20 rfl) ht0) (r_nle 19 23 rfl)
    have hB : 20 * t + 23 ≤ pow2Z 230 := by
      dsimp only [t]; rw [← Rat.mul_assoc]; exact twenty_n_MX2_le_pow2Z230 hn hMX0 hMX100
    exact r_tr hcnHi' (r_tr h1 (r_tr hB (pow2Z_le_of_le (by decide))))
  obtain ⟨hsqF, hsqUpper⟩ := hSqC hcnF hcnF hsqBd800
  have hsqLower := (hSqS hsqF).2.2
  have hsqNN : 0 ≤ f64ValRat sqHi := r_tr hnnSq hsqLower
  have hsq20 : f64ValRat sqHi ≤ 20 * (n : Rat) * ratSq M_X + 22 := by
    rw [rat_abs_of_nonneg hnnSq] at hsqUpper
    have h1 := r_tr (r_hi_tenth hnnSq hsqUpper) (r_ar (r_ml hcnHi' (r_qnn 11 10 rfl)))
    have h198 : (11 / 10 : Rat) * (18 * t + 19) + 1 / 10 ≤ 20 * t + 22 := by
      rw [Rat.mul_add, ← Rat.mul_assoc, Rat.add_assoc]
      have ha : (11 / 10 : Rat) * 18 ≤ 20 := by
        rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((10 : Rat)⁻¹), ← Rat.mul_assoc,
          ← Rat.div_def, r_nmul 11 18 198 rfl]; exact r_qle_n 198 10 20 rfl
      have hb : (11 / 10 : Rat) * 19 + 1 / 10 ≤ 22 := by
        rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((10 : Rat)⁻¹), ← Rat.mul_assoc,
          ← Rat.div_def, r_nmul 11 19 209 rfl, r_add_div, r_nadd 209 1 210 rfl]
        exact r_qle_n 210 10 22 rfl
      exact r_add_le (r_mr ha ht0) hb
    have hfin := r_tr h1 h198
    dsimp only [t] at hfin; rwa [← Rat.mul_assoc] at hfin
  obtain ⟨hsum800, hstepHi⟩ := frob_step_bound hn hp hk hMX0 hMX100 hAccNN hsqNN hAccHi hsq20
  have hsumAbs : (f64ValRat frobHi + f64ValRat sqHi).abs ≤ pow2Z 800 := by
    rw [rat_abs_of_nonneg (r_an hAccNN hsqNN)]; exact hsum800
  obtain ⟨hf', hAddHiBd⟩ := hAddC hfAcc hsqF hsumAbs
  have hAddLoBd := (hAddS hf').2.2
  unfold ratSq at hcnLo
  exact ⟨hf', r_tr (r_an hAccNN hsqNN) hAddLoBd,
    r_tr (r_add_le hAccLo (r_tr hcnLo hsqLower)) hAddLoBd, r_tr hAddHiBd hstepHi⟩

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
        exact (Rat.zero_add _).symm
      · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
        by_cases hr : g0 ≤ j.val ∧ j.val < k
        · have hr' : g0 ≤ j.val ∧ j.val < k + 1 := ⟨hr.1, Nat.lt_succ_of_lt hr.2⟩
          simp only [hr, hr', hj, ↓reduceIte]; exact (Rat.add_zero _).symm
        · have hr' : ¬(g0 ≤ j.val ∧ j.val < k + 1) :=
            fun h => hr ⟨h.1, lt_of_lt_succ_ne h.2 hne⟩
          simp only [hr, hr', hj, ↓reduceIte]; exact (Rat.add_zero 0).symm
  rw [hc, finSum_add, finSum_ite_eq]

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
  let t : Rat := (P.n : Rat) * ratSq M_X
  have ht0 : 0 ≤ t := r_mn r_nn (ratSq_nonneg M_X)
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hcolLe : P.colSq jF ≤ t := by
    dsimp only [t]; unfold UnifiedProb.colSq normSq UnifiedProb.col
    rw [← finSum_const (n := P.n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_of_nonneg hMX0]; exact hXbd i jF
  have hn20 := dim_le_pow2Z20 hPnMax
  have h2nu : 2 * (P.n : Rat) * u64 ≤ 1 := by
    have hm := r_mr (r_ml hn20 (r_nle 0 2 rfl)) r_u_nn
    have h1 : 2 * pow2Z 20 * u64 = pow2Z (-32) := by
      unfold u64; rw [← pow2Z_add_one, ← pow2Z_add]; rfl
    exact r_tr hm (h1 ▸ by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide))
  have h2ne : 2 * (P.n : Rat) * eta64 ≤ 1 := by
    have hm := r_mr (r_ml hn20 (r_nle 0 2 rfl)) r_e_nn
    have h1 : 2 * pow2Z 20 * eta64 = pow2Z (-1054) := by
      unfold eta64; rw [← pow2Z_add_one, ← pow2Z_add]; rfl
    exact r_tr hm (h1 ▸ by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide))
  have hc2Le : f64ValRat c2 ≤ 2 * t + 1 := by
    have hup := r_le_add_comm_of_sub (rat_abs_le_iff.mp hc2Err).2
    have h1 : 2 * (P.n : Rat) * u64 * P.colSq jF ≤ P.colSq jF :=
      r_le_one_mul h2nu (normSq_nonneg (P.col jF))
    have h2 : P.colSq jF + (2 * (P.n : Rat) * u64 * P.colSq jF + 2 * (P.n : Rat) * eta64) ≤
        2 * P.colSq jF + 1 := by
      rw [← Rat.add_assoc, r_two_mul (a := P.colSq jF)]; exact r_add_le (r_al h1) h2ne
    exact r_tr hup (r_tr h2 (r_ar (r_ml hcolLe (r_nle 0 2 rfl))))
  have h20t800 : 20 * t + 23 ≤ pow2Z 800 := by
    have hB : 20 * t + 23 ≤ pow2Z 230 := by
      dsimp only [t]; rw [← Rat.mul_assoc]; exact twenty_n_MX2_le_pow2Z230 hPnMax hMX0 hMX100
    exact r_tr hB (pow2Z_le_of_le (by decide))
  have hc2EtaNN : 0 ≤ f64ValRat c2 + f64ValRat etaN := r_an hc2NN hetaNN
  have hc2EtaLe : f64ValRat c2 + f64ValRat etaN ≤ 2 * t + 2 := by
    have h := r_add_le hc2Le hetaLe1; rwa [Rat.add_assoc, r_nadd 1 1 2 rfl] at h
  have hsumAbs : (f64ValRat c2 + f64ValRat etaN).abs ≤ pow2Z 800 := by
    rw [rat_abs_of_nonneg hc2EtaNN]
    exact r_tr hc2EtaLe (r_tr (r_add_le (r_mr (r_nle 2 20 rfl) ht0) (r_nle 2 23 rfl)) h20t800)
  obtain ⟨hsumF, hsumUp⟩ := hSumC hc2F hetaF hsumAbs
  have hsumLo := (hSumS hsumF).2.2
  have hsumNN : 0 ≤ f64ValRat sumHi := r_tr hc2EtaNN hsumLo
  have hsumLe : f64ValRat sumHi ≤ (11 / 5) * t + 23 / 10 := by
    rw [rat_abs_of_nonneg hc2EtaNN] at hsumUp
    have h1 := r_tr (r_hi_tenth hc2EtaNN hsumUp) (r_ar (r_ml hc2EtaLe (r_qnn 11 10 rfl)))
    rw [Rat.mul_add, ← Rat.mul_assoc, Rat.add_assoc] at h1
    have ha : (11 / 10 : Rat) * 2 = 11 / 5 := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((10 : Rat)⁻¹), ← Rat.mul_assoc,
        ← Rat.div_def, r_nmul 11 2 22 rfl]; exact r_qeq_q 22 10 11 5 rfl
    have hb : (11 / 10 : Rat) * 2 + 1 / 10 = 23 / 10 := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((10 : Rat)⁻¹), ← Rat.mul_assoc,
        ← Rat.div_def, r_nmul 11 2 22 rfl, r_add_div, r_nadd 22 1 23 rfl]
    rwa [hb, ha] at h1
  have hmulNN : 0 ≤ f64ValRat inv1mcHi * f64ValRat sumHi := r_mn hinvNN hsumNN
  have hmulLe : f64ValRat inv1mcHi * f64ValRat sumHi ≤ (22 / 5) * t + 23 / 5 := by
    have h1 := r_tr (r_mr hinvLe2 hsumNN) (r_ml hsumLe (r_nle 0 2 rfl))
    rw [Rat.mul_add, ← Rat.mul_assoc] at h1
    have ha : (2 : Rat) * (11 / 5) = 22 / 5 := by
      rw [Rat.div_def, ← Rat.mul_assoc, r_nmul 2 11 22 rfl, ← Rat.div_def]
    have hb : (2 : Rat) * (23 / 10) = 23 / 5 := by
      rw [Rat.div_def, ← Rat.mul_assoc, r_nmul 2 23 46 rfl, ← Rat.div_def]
      exact r_qeq_q 46 10 23 5 rfl
    rwa [hb, ha] at h1
  have hmulAbs : (f64ValRat inv1mcHi * f64ValRat sumHi).abs ≤ pow2Z 800 := by
    rw [rat_abs_of_nonneg hmulNN]
    exact r_tr hmulLe
      (r_tr (r_add_le (r_mr (r_qle_n 22 5 20 rfl) ht0) (r_qle_n 23 5 23 rfl)) h20t800)
  obtain ⟨hc2HiF, hc2HiUp⟩ := hC2C hinvF hsumF hmulAbs
  have hc2HiLo := (hC2S hc2HiF).2.2
  have hc2HiNN : 0 ≤ f64ValRat c2Hi := r_tr hmulNN hc2HiLo
  have hc2HiLe : f64ValRat c2Hi ≤ 6 * t + 6 := by
    rw [rat_abs_of_nonneg hmulNN] at hc2HiUp
    have h1 := r_tr (r_hi_tenth hmulNN hc2HiUp) (r_ar (r_ml hmulLe (r_qnn 11 10 rfl)))
    rw [Rat.mul_add, ← Rat.mul_assoc, Rat.add_assoc] at h1
    have ha : (11 / 10 : Rat) * (22 / 5) ≤ 6 := by
      rw [r_qmul_q 11 10 22 5 242 50 rfl]; exact r_qle_n 242 50 6 rfl
    have hb : (11 / 10 : Rat) * (23 / 5) + 1 / 10 ≤ 6 := by
      rw [r_qmul_q 11 10 23 5 253 50 rfl, r_qeq_q 1 10 5 50 rfl, r_add_div, r_nadd 253 5 258 rfl]
      exact r_qle_n 258 50 6 rfl
    exact r_tr h1 (r_add_le (r_mr ha ht0) hb)
  have hc2Hi800 : f64ValRat c2Hi ≤ pow2Z 800 :=
    r_tr hc2HiLe (r_tr (r_add_le (r_mr (r_nle 6 20 rfl) ht0) (r_nle 6 23 rfl)) h20t800)
  obtain ⟨hsF, hsNN, hsqGe, hsqLe⟩ := hSqrtC hc2HiF hc2HiNN hc2Hi800
  have hLe := colNormSq_le_of_vsolv_dot (a := P.col jF) hPreCtx hc2DotSnd hsumLo hc2HiLo
  have hsq18 : ratSq (f64ValRat sHi) ≤ 18 * (P.n : Rat) * ratSq M_X + 19 := by
    have h1 := r_ar (c := (1 : Rat)) (r_ml hc2HiLe (r_nle 0 3 rfl))
    rw [Rat.mul_add, ← Rat.mul_assoc, r_nmul 3 6 18 rfl, Rat.add_assoc, r_nadd 18 1 19 rfl] at h1
    have h2 := r_tr hsqLe h1
    dsimp only [t] at h2; rwa [← Rat.mul_assoc] at h2
  exact ⟨hsF, hsNN, r_tr hLe hsqGe, hsq18⟩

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
  have hOneF : f64IsFinite (4607182418800017408 : BitVec 64) = true := by decide
  have hOneV : f64ValRat (4607182418800017408 : BitVec 64) = 1 := f64ValRat_one
  have hUF : f64IsFinite (4368491638549381120 : BitVec 64) = true := by decide
  have hUV : f64ValRat (4368491638549381120 : BitVec 64) = u64 := f64ValRat_u64
  have hnuExact : 0 ≤ (n : Rat) * u64 ∧ (n : Rat) * u64 ≤ pow2Z (-33) := by
    refine ⟨r_mn r_nn r_u_nn, ?_⟩
    have hm := r_mr (dim_le_pow2Z20 hn) r_u_nn
    unfold u64 at hm ⊢; rw [← pow2Z_add] at hm; exact hm
  have hnuBd800 : (f64ValRat nf * f64ValRat (4368491638549381120 : BitVec 64)).abs ≤ pow2Z 800 := by
    rw [hnfV, hUV, rat_abs_of_nonneg hnuExact.1]
    exact r_tr hnuExact.2 (pow2Z_le_of_le (by decide))
  obtain ⟨hnuF, hnuUp⟩ := hNuC hnfF hUF hnuBd800
  have hnuLo : (n : Rat) * u64 ≤ f64ValRat nuHi := by
    have h := (hNuS hnuF).2.2; rwa [hnfV, hUV] at h
  have hnuNN : 0 ≤ f64ValRat nuHi := r_tr hnuExact.1 hnuLo
  have hnuLe : f64ValRat nuHi ≤ pow2Z (-32) := by
    rw [hnfV, hUV, rat_abs_of_nonneg hnuExact.1] at hnuUp
    have h1 := r_hi_small hnuExact.1 hnuExact.2 hnuUp
    rw [← pow2Z_add] at h1
    have h2 : pow2Z (-33) + pow2Z (-50 + -33) + pow2Z (-1000) ≤
        pow2Z (-33) + (pow2Z (-34) + pow2Z (-34)) := by
      rw [Rat.add_assoc]
      exact r_al (r_add_le (pow2Z_le_of_le (by decide)) (pow2Z_le_of_le (by decide)))
    rw [← r_two_mul, ← pow2Z_add_one, show (-34 : Int) + 1 = -33 from rfl,
      ← r_two_mul, ← pow2Z_add_one] at h2
    exact r_tr h1 h2
  have hnu16 : f64ValRat nuHi ≤ 1 / 16 :=
    r_tr hnuLe (r_p2_le_q (-32) 4 1 16 (by decide) (by decide) rfl)
  have hdenNN : 0 ≤ 1 - f64ValRat nuHi := r_sub_nn (r_tr hnu16 (r_qle_n 1 16 1 rfl))
  have hdenLe1 : 1 - f64ValRat nuHi ≤ 1 := r_sub_le_self hnuNN
  have hdenAbs :
      (f64ValRat (4607182418800017408 : BitVec 64) - f64ValRat nuHi).abs ≤ pow2Z 800 := by
    rw [hOneV, rat_abs_of_nonneg hdenNN]
    exact r_tr hdenLe1 (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide))
  obtain ⟨hdenF, hdenLoBd⟩ := hDenC hOneF hnuF hdenAbs
  have hdenLe : f64ValRat denomLo ≤ 1 - f64ValRat nuHi := by
    have h := (hDenS hdenF).2.2; rwa [hOneV] at h
  have hdenGeHalf : 3 / 4 ≤ f64ValRat denomLo := by
    rw [hOneV, rat_abs_of_nonneg hdenNN] at hdenLoBd
    have h1 := r_lo_small hdenLe1 hdenLoBd
    have h2 : pow2Z (-50) + pow2Z (-1000) ≤ 2 / 16 := by
      have h := r_add_le (r_p2_le_q (-50) 4 1 16 (by decide) (by decide) rfl)
        (r_p2_le_q (-1000) 4 1 16 (by decide) (by decide) rfl)
      rwa [r_add_div, r_nadd 1 1 2 rfl] at h
    have h3 : (1 : Rat) - 1 / 16 - 2 / 16 ≤ 1 - f64ValRat nuHi - (pow2Z (-50) + pow2Z (-1000)) :=
      r_sub_le (r_sub_le Rat.le_refl hnu16) h2
    have h4 : (3 / 4 : Rat) ≤ 1 - 1 / 16 - 2 / 16 := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, ← Rat.neg_add, r_add_div,
        r_nadd 1 2 3 rfl, ← Rat.sub_eq_add_neg,
        show (1 : Rat) = 16 / 16 from (r_qeq_n 16 16 1 rfl).symm]
      have hsub : (16 / 16 : Rat) - 3 / 16 = 13 / 16 := r_qsub_q 16 3 16 13 rfl
      rw [hsub]; exact r_qle 3 4 13 16 rfl
    exact r_tr h4 (r_tr h3 h1)
  exact ⟨hnuF, hnuLo, hnuLe, hdenF, hdenLe, hdenGeHalf, rat_pos_of_ge_three_fourths hdenGeHalf⟩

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
  have hOneF : f64IsFinite (4607182418800017408 : BitVec 64) = true := by decide
  have hOneV : f64ValRat (4607182418800017408 : BitVec 64) = 1 := f64ValRat_one
  have hEtaF : f64IsFinite (1 : BitVec 64) = true := by decide
  have hEtaV : f64ValRat (1 : BitVec 64) = 2 * eta64 := f64ValRat_ivEta
  have hdenGeHalf' : 1 / 2 ≤ f64ValRat denomLo := r_tr (r_qle 1 2 3 4 rfl) hdenGeHalf
  have h50Le1 : pow2Z (-50) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
  have hnuNN : 0 ≤ f64ValRat nuHi := r_tr (r_mn r_nn r_u_nn) hnuLo
  have hcfExact : 0 ≤ f64ValRat nuHi / f64ValRat denomLo ∧
      f64ValRat nuHi / f64ValRat denomLo ≤ pow2Z (-31) := by
    refine ⟨rat_div_nonneg hnuNN hdenPos, ?_⟩
    rw [rat_div_le_iff hdenPos]
    have h1 := r_ml hdenGeHalf' (Rat.le_of_lt (pow2Z_pos (-31)))
    have h2 : pow2Z (-31) * (1 / 2) = pow2Z (-32) := by
      rw [show (-31 : Int) = -32 + 1 from rfl, pow2Z_add_one,
        Rat.mul_comm (2 : Rat), Rat.mul_assoc, r_nmul_q 2 1 2 1 rfl, Rat.mul_one]
    exact r_tr hnuLe (h2 ▸ h1)
  have hcfAbs : (f64ValRat nuHi / f64ValRat denomLo).abs ≤ pow2Z 800 := by
    rw [rat_abs_of_nonneg hcfExact.1]; exact r_tr hcfExact.2 (pow2Z_le_of_le (by decide))
  obtain ⟨hcfF, hcfUp⟩ := hCfC hnuF hdenF (Rat.ne_of_gt hdenPos) hcfAbs
  have hcfLo := (hCfS hcfF).2.2.2
  have hcfNN : 0 ≤ f64ValRat coeffHi := r_tr hcfExact.1 hcfLo
  have hcfLe : f64ValRat coeffHi ≤ 1 / 8 := by
    rw [rat_abs_of_nonneg hcfExact.1] at hcfUp
    have h1 := r_hi_small hcfExact.1 hcfExact.2 hcfUp
    have h31 : pow2Z (-31) ≤ 1 / 32 := r_p2_le_q (-31) 5 1 32 (by decide) (by decide) rfl
    have h2 : pow2Z (-50) * pow2Z (-31) ≤ 1 / 32 :=
      r_tr (r_le_one_mul h50Le1 (Rat.le_of_lt (pow2Z_pos (-31)))) h31
    have h3 : pow2Z (-1000) ≤ 1 / 32 := r_p2_le_q (-1000) 5 1 32 (by decide) (by decide) rfl
    have hsum := r_add_le (r_add_le h31 h2) h3
    rw [r_add_div, r_nadd 1 1 2 rfl, r_add_div, r_nadd 2 1 3 rfl] at hsum
    exact r_tr h1 (r_tr hsum (r_qle 3 32 1 8 rfl))
  have hnEtaExact : 0 ≤ (n : Rat) * (2 * eta64) ∧ (n : Rat) * (2 * eta64) ≤ pow2Z (-1050) := by
    refine ⟨r_mn r_nn zero_le_two_eta64, ?_⟩
    have hm := r_mr (dim_le_pow2Z20 hn) zero_le_two_eta64
    have h1 : pow2Z 20 * (2 * eta64) = pow2Z (-1054) := by
      rw [two_mul_eta64]; unfold minSubnormal64; rw [← pow2Z_add]; rfl
    rw [h1] at hm; exact r_tr hm (pow2Z_le_of_le (by decide))
  have hnEtaAbs : (f64ValRat nf * f64ValRat (1 : BitVec 64)).abs ≤ pow2Z 800 := by
    rw [hnfV, hEtaV, rat_abs_of_nonneg hnEtaExact.1]
    exact r_tr hnEtaExact.2 (pow2Z_le_of_le (by decide))
  obtain ⟨hnEtaF, hnEtaUp⟩ := hNEC hnfF hEtaF hnEtaAbs
  have hnEtaLo : (n : Rat) * (2 * eta64) ≤ f64ValRat nEtaHi := by
    have h := (hNES hnEtaF).2.2; rwa [hnfV, hEtaV] at h
  have hnEtaLe : f64ValRat nEtaHi ≤ 1 / 4 := by
    rw [hnfV, hEtaV, rat_abs_of_nonneg hnEtaExact.1] at hnEtaUp
    have h1 := r_hi_small hnEtaExact.1 hnEtaExact.2 hnEtaUp
    have h1050 : pow2Z (-1050) ≤ 1 / 16 := r_p2_le_q (-1050) 4 1 16 (by decide) (by decide) rfl
    have h2 : pow2Z (-50) * pow2Z (-1050) ≤ 1 / 16 :=
      r_tr (r_le_one_mul h50Le1 (Rat.le_of_lt (pow2Z_pos (-1050)))) h1050
    have h3 : pow2Z (-1000) ≤ 1 / 16 := r_p2_le_q (-1000) 4 1 16 (by decide) (by decide) rfl
    have hsum := r_add_le (r_add_le h1050 h2) h3
    rw [r_add_div, r_nadd 1 1 2 rfl, r_add_div, r_nadd 2 1 3 rfl] at hsum
    exact r_tr h1 (r_tr hsum (r_qle 3 16 1 4 rfl))
  have hetaNExact : 0 ≤ f64ValRat nEtaHi / f64ValRat denomLo ∧
      f64ValRat nEtaHi / f64ValRat denomLo ≤ 1 / 2 := by
    refine ⟨rat_div_nonneg (r_tr hnEtaExact.1 hnEtaLo) hdenPos, ?_⟩
    rw [rat_div_le_iff hdenPos]
    have h1 := r_ml hdenGeHalf' (r_qnn 1 2 rfl)
    rw [r_qmul_q 1 2 1 2 1 4 rfl] at h1
    exact r_tr hnEtaLe h1
  have hetaNAbs : (f64ValRat nEtaHi / f64ValRat denomLo).abs ≤ pow2Z 800 := by
    rw [rat_abs_of_nonneg hetaNExact.1]
    exact r_tr hetaNExact.2 (by rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide))
  obtain ⟨hetaNF, hetaNUp⟩ := hEtaC hnEtaF hdenF (Rat.ne_of_gt hdenPos) hetaNAbs
  have hetaNLo := (hEtaS hetaNF).2.2.2
  have hetaNLe1 : f64ValRat etaN ≤ 1 := by
    rw [rat_abs_of_nonneg hetaNExact.1] at hetaNUp
    have h1 := r_hi_small hetaNExact.1 hetaNExact.2 hetaNUp
    have h50h : pow2Z (-50) ≤ 1 / 2 := by rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide)
    have h2 : pow2Z (-50) * (1 / 2) ≤ 1 / 4 := by
      have h := r_mr h50h (r_qnn 1 2 rfl); rwa [r_qmul_q 1 2 1 2 1 4 rfl] at h
    have h3 : pow2Z (-1000) ≤ 1 / 4 := r_p2_le_q (-1000) 2 1 4 (by decide) (by decide) rfl
    have hsum := r_add_le (r_add_le (r_qle 1 2 2 4 rfl) h2) h3
    rw [r_add_div, r_nadd 2 1 3 rfl, r_add_div, r_nadd 3 1 4 rfl, r_qeq_n 4 4 1 rfl] at hsum
    exact r_tr h1 hsum
  have hetaNBd : ((n : Rat) * eta64) / f64ValRat denomLo ≤ f64ValRat etaN := by
    have h1 : (n : Rat) * eta64 ≤ (n : Rat) * (2 * eta64) := by
      have h := r_mr (r_nle 1 2 rfl) r_e_nn; rw [Rat.one_mul] at h; exact r_ml h r_nn
    exact r_tr (rat_div_le_div_of_nonneg_right (r_tr h1 hnEtaLo) hdenPos) hetaNLo
  have homc78 : 7 / 8 ≤ 1 - f64ValRat coeffHi := by
    have h := r_sub_le (a := (1 : Rat)) Rat.le_refl hcfLe
    have hsub : (1 : Rat) - 1 / 8 = 7 / 8 := by
      conv => lhs; lhs; rw [show (1 : Rat) = 8 / 8 from (r_qeq_n 8 8 1 rfl).symm]
      exact r_qsub_q 8 1 8 7 rfl
    exact hsub ▸ h
  have homcLe1 : 1 - f64ValRat coeffHi ≤ 1 := r_sub_le_self hcfNN
  have homcNN : 0 ≤ 1 - f64ValRat coeffHi := r_tr (r_qnn 7 8 rfl) homc78
  have homcAbs :
      (f64ValRat (4607182418800017408 : BitVec 64) - f64ValRat coeffHi).abs ≤ pow2Z 800 := by
    rw [hOneV, rat_abs_of_nonneg homcNN]
    exact r_tr homcLe1 (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide))
  obtain ⟨homcF, homcLoBd⟩ := hOmcC hOneF hcfF homcAbs
  have homcLe : f64ValRat oneMcLo ≤ 1 - f64ValRat coeffHi := by
    have h := (hOmcS homcF).2.2; rwa [hOneV] at h
  have homcGe : 3 / 4 ≤ f64ValRat oneMcLo := by
    rw [hOneV, rat_abs_of_nonneg homcNN] at homcLoBd
    have h1 := r_lo_small homcLe1 homcLoBd
    have h2 : pow2Z (-50) + pow2Z (-1000) ≤ 2 / 16 := by
      have h := r_add_le (r_p2_le_q (-50) 4 1 16 (by decide) (by decide) rfl)
        (r_p2_le_q (-1000) 4 1 16 (by decide) (by decide) rfl)
      rwa [r_add_div, r_nadd 1 1 2 rfl] at h
    have h3 : (7 / 8 : Rat) - 2 / 16 = 3 / 4 := by
      rw [r_qeq_q 7 8 14 16 rfl, r_qsub_q 14 2 16 12 rfl]; exact r_qeq_q 12 16 3 4 rfl
    exact r_tr (h3 ▸ r_sub_le homc78 h2) h1
  exact ⟨hcfLo, hetaNF, r_tr hetaNExact.1 hetaNLo, hetaNLe1, hetaNBd, homcF, homcLe,
    homcGe, rat_pos_of_ge_three_fourths homcGe⟩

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
  have hinvExact : 0 ≤ 1 / f64ValRat oneMcLo ∧ 1 / f64ValRat oneMcLo ≤ 4 / 3 := by
    refine ⟨rat_div_nonneg (r_nle 0 1 rfl) homcPos, ?_⟩
    rw [rat_div_le_iff homcPos]
    have h1 := r_ml homcGe (r_qnn 4 3 rfl)
    rwa [r_qmul_q 4 3 3 4 12 12 rfl, r_qeq_n 12 12 1 rfl] at h1
  have hinvAbs : (f64ValRat (4607182418800017408 : BitVec 64) /
      f64ValRat oneMcLo).abs ≤ pow2Z 800 := by
    rw [hOneV, rat_abs_of_nonneg hinvExact.1]
    have h2 : pow2Z 1 = (2 : Rat) := by
      rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, pow2Z_pos_nat' 1]; rfl
    exact r_tr hinvExact.2 (r_tr (h2 ▸ r_qle_n 4 3 2 rfl) (pow2Z_le_of_le (by decide)))
  obtain ⟨hinvF, hinvUp⟩ := hInvC hOneF homcF (Rat.ne_of_gt homcPos) hinvAbs
  have hinvLo : 1 / f64ValRat oneMcLo ≤ f64ValRat inv1mcHi := by
    have h := (hInvS hinvF).2.2.2; rwa [hOneV] at h
  have hinvLe2 : f64ValRat inv1mcHi ≤ 2 := by
    rw [hOneV, rat_abs_of_nonneg hinvExact.1] at hinvUp
    have h1 := r_hi_small hinvExact.1 hinvExact.2 hinvUp
    have h2 : pow2Z (-50) * (4 / 3) ≤ 1 / 3 := by
      have h := r_mr (r_p2_le_q (-50) 2 1 4 (by decide) (by decide) rfl) (r_qnn 4 3 rfl)
      rwa [r_qmul_q 1 4 4 3 1 3 rfl] at h
    have h3 : pow2Z (-1000) ≤ 1 / 3 := r_p2_le_q (-1000) 2 1 3 (by decide) (by decide) rfl
    have hsum := r_add_le (r_add_le (Rat.le_refl (a := (4 / 3 : Rat))) h2) h3
    rw [r_add_div, r_nadd 4 1 5 rfl, r_add_div, r_nadd 5 1 6 rfl, r_qeq_n 6 3 2 rfl] at hsum
    exact r_tr h1 hsum
  have hinvNN : 0 ≤ f64ValRat inv1mcHi := r_tr hinvExact.1 hinvLo
  exact ⟨hetaNF, hinvF, hetaNN, hetaLe1, hinvNN, hinvLe2,
    ⟨nuHi, denomLo, coeffHi, oneMcLo, hnuLo, hdenLe, hdenPos,
     hcfLo, hetaNBd, homcLe, homcPos, hinvLo, hinvNN⟩⟩

/-! ## 4. Compact `NormsMem` Framing & Direct Positional WP Helpers -/

private def setNormBufs (sb : VsolvBufs) (cn2 cnh gf : List (BitVec 64)) : VsolvBufs :=
  { sb with cn2Ws := cn2, cnhWs := cnh, gfrobWs := gf }

private def NormsMem (probPtr stPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (st : BwenVsolvStateStruct) (grpPtrMem Rconst : Mem 64 → Prop)
    (cn2Ws cnhWs gfrobWs : List (BitVec 64)) : Mem 64 → Prop :=
  array64 st.pColNorm2 cn2Ws ⋆
  (array64 st.pColNormHi cnhWs ⋆
  (array64 st.pGrpFrob gfrobWs ⋆
  (BwenProbMem probPtr ps ⋆
  (BwenVsolvStateMem stPtr st ⋆
  (array64 ps.pX pb.xWs ⋆
  (grpPtrMem ⋆ Rconst))))))

private theorem sep_sw {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h

private theorem sep_pull2 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ (B ⋆ D))) m := by
  rw [← sep_assoc A B, ← sep_assoc (A ⋆ B) C, sep_comm (A ⋆ B) C, sep_assoc, sep_assoc] at h
  exact h

private theorem sep_put2 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ (B ⋆ D))) m) : (A ⋆ (B ⋆ (C ⋆ D))) m := by
  rw [← sep_assoc A B, ← sep_assoc C, sep_comm C (A ⋆ B), sep_assoc, sep_assoc] at h
  exact h

private theorem sep_pull_prob {A B C P D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (P ⋆ D)))) m) : (P ⋆ (A ⋆ (B ⋆ (C ⋆ D)))) m := by
  rw [← sep_assoc A B, ← sep_assoc (A ⋆ B) C, ← sep_assoc ((A ⋆ B) ⋆ C) P,
    sep_comm ((A ⋆ B) ⋆ C) P, sep_assoc, sep_assoc, sep_assoc] at h
  exact h

private theorem sep_pull_tail {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m) : (E ⋆ (A ⋆ (B ⋆ (C ⋆ D)))) m := by
  rw [sep_comm D E] at h; exact sep_pull_prob h

private theorem normsMem_of_prob_state {probPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {cn2Ws cnhWs gfrobWs : List (BitVec 64)} {m : Mem 64} :
    let grpPtrMem : Mem 64 → Prop :=
      if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs
    let grpRestMem : Mem 64 → Prop :=
      if ps.nGroups = 0#64 then emp
      else array (t := i32) ps.pGroupKind pb.gKindWs ⋆ array64 ps.pGroupW pb.gWws
    let Rconst : Mem 64 → Prop :=
      (array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs) ⋆
      grpRestMem ⋆
      (array64 st.pBeta sb.betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs) ⋆
      (array64 st.pR sb.rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
        array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs) ⋆ R
    (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st (setNormBufs sb cn2Ws cnhWs gfrobWs) ⋆ R) m ↔
      NormsMem probPtr stPtr ps pb st grpPtrMem Rconst cn2Ws cnhWs gfrobWs m := by
  dsimp only [ProbMem, VsolvStateMem, setNormBufs, NormsMem]
  have hGrp :
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) =
      ((if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs) ⋆
       (if ps.nGroups = 0#64 then emp
        else array (t := i32) ps.pGroupKind pb.gKindWs ⋆ array64 ps.pGroupW pb.gWws)) := by
    by_cases h0 : ps.nGroups = 0#64
    · simp only [h0, ↓reduceIte, sep_emp]
    · simp only [h0, ↓reduceIte, sep_assoc]
  rw [hGrp]
  let A_p := BwenProbMem probPtr ps
  let A_x := array64 ps.pX pb.xWs
  let A_pr := array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs
  let A_gp := if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs
  let A_gr := if ps.nGroups = 0#64 then emp
    else array (t := i32) ps.pGroupKind pb.gKindWs ⋆ array64 ps.pGroupW pb.gWws
  let B_s := BwenVsolvStateMem stPtr st
  let B_sr1 := array64 st.pBeta sb.betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
    array (t := i8) st.pScreen sb.scrBs
  let B_c2 := array64 st.pColNorm2 cn2Ws
  let B_ch := array64 st.pColNormHi cnhWs
  let B_gf := array64 st.pGrpFrob gfrobWs
  let B_sr2 := array64 st.pR sb.rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
    array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
    array64 st.pRTmp sb.rTmpWs
  have h1 :
      (A_p ⋆ (A_x ⋆ (A_pr ⋆ (A_gp ⋆ (A_gr ⋆ (B_s ⋆ (B_sr1 ⋆ (B_c2 ⋆ (B_ch ⋆ (B_gf ⋆
        (B_sr2 ⋆ R))))))))))) =
      (B_c2 ⋆ (B_ch ⋆ (B_gf ⋆ (A_p ⋆ (B_s ⋆ (A_x ⋆ (A_gp ⋆ (A_pr ⋆ (A_gr ⋆
        (B_sr1 ⋆ (B_sr2 ⋆ R))))))))))) := by
    have hL :
        (A_p ⋆ (A_x ⋆ (A_pr ⋆ (A_gp ⋆ (A_gr ⋆ (B_s ⋆ (B_sr1 ⋆ (B_c2 ⋆ (B_ch ⋆ (B_gf ⋆
          (B_sr2 ⋆ R))))))))))) =
        ((A_p ⋆ (A_x ⋆ (A_pr ⋆ (A_gp ⋆ (A_gr ⋆ (B_s ⋆ B_sr1)))))) ⋆
          ((B_c2 ⋆ (B_ch ⋆ B_gf)) ⋆ (B_sr2 ⋆ R))) := by
      simp only [sep_assoc]
    rw [hL, ← sep_assoc _ (B_c2 ⋆ (B_ch ⋆ B_gf)),
      sep_comm (A_p ⋆ _) (B_c2 ⋆ (B_ch ⋆ B_gf))]
    simp only [sep_assoc]
    congr 3
    have hM :
        (A_x ⋆ (A_pr ⋆ (A_gp ⋆ (A_gr ⋆ (B_s ⋆ (B_sr1 ⋆ (B_sr2 ⋆ R))))))) =
        ((A_x ⋆ (A_pr ⋆ (A_gp ⋆ A_gr))) ⋆ (B_s ⋆ (B_sr1 ⋆ (B_sr2 ⋆ R)))) := by
      simp only [sep_assoc]
    rw [hM, ← sep_assoc _ B_s, sep_comm (A_x ⋆ _) B_s]
    simp only [sep_assoc]
    congr 2
    rw [← sep_assoc A_pr A_gp, sep_comm A_pr A_gp, sep_assoc]
  have hLhs :
      (((A_p ⋆ A_x ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
          array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
          array64 ps.pHi pb.hiWs ⋆ (A_gp ⋆ A_gr)) ⋆
        (B_s ⋆ array64 st.pBeta sb.betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
          array (t := i8) st.pScreen sb.scrBs ⋆ B_c2 ⋆ B_ch ⋆ B_gf ⋆ array64 st.pR sb.rWs ⋆
          array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
          array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs) ⋆ R)) =
      (A_p ⋆ (A_x ⋆ (A_pr ⋆ (A_gp ⋆ (A_gr ⋆ (B_s ⋆ (B_sr1 ⋆ (B_c2 ⋆ (B_ch ⋆ (B_gf ⋆
        (B_sr2 ⋆ R))))))))))) := by
    dsimp only [A_pr, B_sr1, B_sr2]; simp only [sep_assoc]
  have hRhs :
      (B_c2 ⋆ (B_ch ⋆ (B_gf ⋆ (A_p ⋆ (B_s ⋆ (A_x ⋆ (A_gp ⋆
        (A_pr ⋆ A_gr ⋆ B_sr1 ⋆ B_sr2 ⋆ R)))))))) =
      (B_c2 ⋆ (B_ch ⋆ (B_gf ⋆ (A_p ⋆ (B_s ⋆ (A_x ⋆ (A_gp ⋆ (A_pr ⋆ (A_gr ⋆
        (B_sr1 ⋆ (B_sr2 ⋆ R))))))))))) := by
    simp only [sep_assoc]
  change (((A_p ⋆ A_x ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
      array64 ps.pHi pb.hiWs ⋆ (A_gp ⋆ A_gr)) ⋆
    (B_s ⋆ array64 st.pBeta sb.betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
      array (t := i8) st.pScreen sb.scrBs ⋆ B_c2 ⋆ B_ch ⋆ B_gf ⋆ array64 st.pR sb.rWs ⋆
      array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
      array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs) ⋆ R)) m ↔
    (B_c2 ⋆ (B_ch ⋆ (B_gf ⋆ (A_p ⋆ (B_s ⋆ (A_x ⋆ (A_gp ⋆
      (A_pr ⋆ A_gr ⋆ B_sr1 ⋆ B_sr2 ⋆ R)))))))) m
  rw [hLhs, hRhs, h1]

private theorem wp_norms_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {grpPtrMem Rconst : Mem 64 → Prop}
    {cn2Ws cnhWs gfrobWs : List (BitVec 64)}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : NormsMem probPtr stPtr ps pb st grpPtrMem Rconst cn2Ws cnhWs gfrobWs m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ps.toWords[i]'(list_lt 13 (bwenProbStruct_toWords_length ps) hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 (bwenProbStruct_toWords_length ps) hi)
    (sep_pull_prob hm), hk⟩

private theorem wp_norms_ld_st {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {grpPtrMem Rconst : Mem 64 → Prop}
    {cn2Ws cnhWs gfrobWs : List (BitVec 64)}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : NormsMem probPtr stPtr ps pb st grpPtrMem Rconst cn2Ws cnhWs gfrobWs m)
    (ha : a.val = stPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 21)
    (hv : st.toWords[i]'(list_lt 21 (bwenVsolvStateStruct_toWords_length st) hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 21 (bwenVsolvStateStruct_toWords_length st) hi)
    (by
      have h1 := sep_pull_tail hm
      rw [sep_assoc] at h1; exact h1), hk⟩

private theorem wp_norms_ld_cnh {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {grpPtrMem Rconst : Mem 64 → Prop}
    {cn2Ws cnhWs gfrobWs : List (BitVec 64)} (j : BitVec 64) {a : Arg Val i64}
    {k : Val f64 → Expr Val Cont rs}
    (hm : NormsMem probPtr stPtr ps pb st grpPtrMem Rconst cn2Ws cnhWs gfrobWs m)
    (ha : a.val = st.pColNormHi + j * 8#64) (hj : j.toNat < cnhWs.length)
    (hk : wp Γ Q X (k (cnhWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨cnhWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx st.pColNormHi j)) ▸ loadVal_array64 hj (sep_sw hm), hk⟩

private theorem wp_norms_ld_gPtr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {Rconst : Mem 64 → Prop}
    {cn2Ws cnhWs gfrobWs : List (BitVec 64)} (idx : Nat) {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs}
    (hm : NormsMem probPtr stPtr ps pb st (array (t := i32) ps.pGroupPtr pb.gPtrWs)
      Rconst cn2Ws cnhWs gfrobWs m)
    (ha : a.val = ps.pGroupPtr + BitVec.ofNat 64 (4 * idx)) (hi : idx < pb.gPtrWs.length)
    (hk : wp Γ Q X (k (pb.gPtrWs[idx]'hi)) m) : wp Γ Q X (.load i32 a k) m :=
  ⟨pb.gPtrWs[idx]'hi,
    ha ▸ loadVal_array (t := i32) (by decide) hi (by
      have h1 := sep_pull_tail hm
      rw [sep_assoc, sep_assoc, sep_assoc] at h1
      exact sep_pull2 h1), hk⟩

private theorem wp_norms_st_cn2 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {grpPtrMem Rconst : Mem 64 → Prop}
    {cn2Ws cnhWs gfrobWs : List (BitVec 64)} (j : BitVec 64) {v : Arg Val f64}
    {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : NormsMem probPtr stPtr ps pb st grpPtrMem Rconst cn2Ws cnhWs gfrobWs m)
    (ha : a.val = st.pColNorm2 + j * 8#64) (hj : j.toNat < cn2Ws.length)
    (hk : ∀ m', NormsMem probPtr stPtr ps pb st grpPtrMem Rconst
      (cn2Ws.set j.toNat v.val) cnhWs gfrobWs m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let haddr := ha.trans (bv64_addr_idx st.pColNorm2 j)
  let hs := store_array64_f64 v.val hj hm
  ⟨haddr ▸ hs.1, hk _ (haddr ▸ hs.2)⟩

private theorem wp_norms_st_cnh {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {grpPtrMem Rconst : Mem 64 → Prop}
    {cn2Ws cnhWs gfrobWs : List (BitVec 64)} (j : BitVec 64) {v : Arg Val f64}
    {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : NormsMem probPtr stPtr ps pb st grpPtrMem Rconst cn2Ws cnhWs gfrobWs m)
    (ha : a.val = st.pColNormHi + j * 8#64) (hj : j.toNat < cnhWs.length)
    (hk : ∀ m', NormsMem probPtr stPtr ps pb st grpPtrMem Rconst
      cn2Ws (cnhWs.set j.toNat v.val) gfrobWs m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let haddr := ha.trans (bv64_addr_idx st.pColNormHi j)
  let hs := store_array64_f64 v.val hj (sep_sw hm)
  ⟨haddr ▸ hs.1, hk _ (sep_sw (haddr ▸ hs.2))⟩

private theorem wp_norms_st_gfrob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {grpPtrMem Rconst : Mem 64 → Prop}
    {cn2Ws cnhWs gfrobWs : List (BitVec 64)} (g : BitVec 64) {v : Arg Val f64}
    {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : NormsMem probPtr stPtr ps pb st grpPtrMem Rconst cn2Ws cnhWs gfrobWs m)
    (ha : a.val = st.pGrpFrob + g * 8#64) (hg : g.toNat < gfrobWs.length)
    (hk : ∀ m', NormsMem probPtr stPtr ps pb st grpPtrMem Rconst
      cn2Ws cnhWs (gfrobWs.set g.toNat v.val) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let haddr := ha.trans (bv64_addr_idx st.pGrpFrob g)
  let hs := store_array64_f64 v.val hg (sep_pull2 hm)
  ⟨haddr ▸ hs.1, hk _ (sep_put2 (haddr ▸ hs.2))⟩

private theorem normsMem_extract_x {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {grpPtrMem Rconst : Mem 64 → Prop}
    {cn2Ws cnhWs gfrobWs : List (BitVec 64)} {m : Mem 64}
    (hm : NormsMem probPtr stPtr ps pb st grpPtrMem Rconst cn2Ws cnhWs gfrobWs m) :
    ∃ F : Mem 64 → Prop, (array64 ps.pX pb.xWs ⋆ F) m := by
  have h1 := sep_pull_tail hm
  rw [sep_assoc, sep_assoc] at h1
  exact ⟨_, sep_sw h1⟩

/-! ## 5. Sliced C0 ASTs & Modular WP Proofs -/

private c0_subexpr_slice! normsPreSlice from bwen_vsolv_precompute_norms_body at [] cut
  [k at [to_group, body 0, to_group, body 0]]

private c0_subexpr_slice! normsLoop1Slice from bwen_vsolv_precompute_norms_body at
  [to_group, body 0, to_group, body 0] cut [k at [to_group, body 0, to_jnz, jnzF]]

private c0_subexpr! normsLoop2Sub from bwen_vsolv_precompute_norms_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_jnz, jnzF]

private theorem normsSplit_eq (probPtr stPtr : Val i64) :
    bwen_vsolv_precompute_norms_body Val Cont (probPtr, stPtr, ()) =
      normsPreSlice probPtr fun n p etaN inv1mcHi haveBound =>
        normsLoop1Slice probPtr stPtr n p etaN inv1mcHi haveBound fun j =>
          normsLoop2Sub probPtr stPtr j := rfl

private theorem norms_loop2_tier2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr j : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {Rconst : Mem 64 → Prop} {cn2Ws cnhWs : List (BitVec 64)} {m1 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiTier2Spec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiTier2Spec)
    (hVal : ValidatedProb ps pb P)
    (hcnhL : cnhWs.length = P.p) (hgfL0 : sb.gfrobWs.length = P.effNg)
    (hcnhSound : ∀ k : Fin P.p, ColNormHiSound P k (cnhWs.getD k.val 0#64))
    (hm1 : NormsMem probPtr stPtr ps pb st
      (if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs)
      Rconst cn2Ws cnhWs sb.gfrobWs m1)
    (hDone : ∀ (gfrobWs : List (BitVec 64)) (m2 : Mem 64),
      gfrobWs.length = P.effNg →
      NormsMem probPtr stPtr ps pb st
        (if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs)
        Rconst cn2Ws cnhWs gfrobWs m2 →
      (∀ M_X : Rat, 0 ≤ M_X → M_X ≤ pow2Z 100 →
        (∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ M_X) →
        GrpFrobOk P M_X gfrobWs) →
      Q (true, ()) m2) :
    wp Γ Q X (normsLoop2Sub probPtr stPtr j) m1 := by
  dsimp only [normsLoop2Sub]
  rcases hVal with ⟨_, hPp, hPng, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hgL, _, _, _, hGpos, hGzero⟩
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hEffNgLe : P.effNg ≤ bwenMaxDim := by
    unfold UnifiedProb.effNg
    by_cases h0 : P.ng == 0
    · simp only [h0, ↓reduceIte]; exact Nat.le_trans P.hp.1 hPpMax
    · simp only [h0]; exact Nat.le_trans P.hng hPpMax
  let grpPtrMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs
  fsteps_straight
  refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.effNg)
    (fun Jng hJng => ?_) (fun _ xs hngEq => ?_)
  · fsteps_straight
    refine wp_norms_ld_prob 2 ps.nGroups hm1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_jnz_split (fun hZ => ?_) (fun hNz => ?_)
    · fsteps_straight
      refine hJng (1#64, ()) ?_
      have hP0 : P.ng = 0 := by rw [← hPng, beq_iff_eq.mp hZ]; rfl
      unfold UnifiedProb.effNg; simp only [hP0, beq_self_eq_true, ↓reduceIte]; rfl
    · fsteps_straight
      refine wp_norms_ld_prob 2 ps.nGroups hm1 rfl (by decide) rfl ?_
      fsteps_straight
      refine hJng (ps.nGroups, ()) ?_
      have hne : ps.nGroups ≠ 0#64 := beq_eq_false_iff_ne.mp hNz
      have hPne : P.ng ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl))
      unfold UnifiedProb.effNg; simp only [beq_false_of_ne hPne, Bool.false_eq_true, ↓reduceIte]
      exact hPng
  · let ng := xs.1
    change ng.toNat = P.effNg at hngEq
    fsteps_straight
    refine wp_loop_inv_mu (ts := [i64, i64])
      (fun ys m2 => ys.2.1.toNat ≤ P.effNg ∧
        ∃ gfrobWs : List (BitVec 64),
          gfrobWs.length = P.effNg ∧
          NormsMem probPtr stPtr ps pb st grpPtrMem Rconst cn2Ws cnhWs gfrobWs m2 ∧
          ∀ g0F : Fin P.effNg, g0F.val < ys.2.1.toNat →
            GrpFrobEntryOk P g0F (gfrobWs.getD g0F.val 0#64))
      (fun ys => P.effNg - ys.2.1.toNat)
      (fun J2 hJ2 => ?_) (fun J2 ys m2 hinv2 ih2 => ?_)
    · fsteps_straight
      exact hJ2 (j, 0#64, ()) m1
        ⟨Nat.zero_le _, sb.gfrobWs, hgfL0, hm1, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · clear hm1
      let g := ys.2.1
      rcases hinv2 with ⟨hgLe, gfrobWs, hgfL, hm2, hGrpInv⟩
      fsteps_straight
      refine wp_jnz_split (fun hgLtB => ?_) (fun hgGeB => ?_)
      · have hgLt : g.toNat < P.effNg := hngEq ▸ (decide_eq_true_iff.mp hgLtB)
        let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
        have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
        have hg1Max : P.g1 gF ≤ bwenMaxDim := Nat.le_trans hg1p hPpMax
        have hngPosIff : ps.nGroups ≠ 0#64 → 0 < P.ng := fun hne =>
          Nat.pos_of_ne_zero (fun hz => hne (BitVec.eq_of_toNat_eq (hPng.trans hz)))
        have hng0Iff : ps.nGroups = 0#64 → P.ng = 0 := fun h0 => by rw [← hPng, h0]; rfl
        have hEffLt : ps.nGroups ≠ 0#64 → g.toNat < P.ng := fun hne => by
          have hpos := hngPosIff hne
          have hneB : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
          unfold UnifiedProb.effNg at hgLt
          simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hgLt
          exact hgLt
        fsteps_straight
        refine wp_join_same_eb (ts := [i64]) (fun z => z.1.toNat = P.g0 gF)
          (fun Jg0 hJg0 => ?_) (fun _ z0 hg0Eq => ?_)
        · fsteps_straight
          refine wp_norms_ld_prob 2 ps.nGroups hm2 rfl (by decide) rfl ?_
          fsteps_straight
          by_cases hng0 : ps.nGroups = 0#64
          · refine wp_jnz_t (beq_iff_eq.mpr hng0) ?_
            fsteps_straight
            refine hJg0 (0#64, ()) ?_
            have hP0 := hng0Iff hng0
            have hg0Val : gF.val = 0 := by
              have hlt1 : gF.val < 1 := by
                have h := gF.isLt; unfold UnifiedProb.effNg at h
                simp only [hP0, beq_self_eq_true, ↓reduceIte] at h; exact h
              exact Nat.lt_one_iff.mp hlt1
            have hEq0 : gF.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simp [hg0Val])
            unfold UnifiedProb.g0; rw [hEq0, (hGzero hP0).1]; rfl
          · have hPngPos := hngPosIff hng0
            obtain ⟨hgpL, _, _⟩ := hgL hPngPos
            have hgLtNg := hEffLt hng0
            have hm2g := hm2; clear hm2
            dsimp only [grpPtrMem] at hm2g; simp only [hng0, ↓reduceIte] at hm2g
            refine wp_jnz_f (beq_eq_false_iff_ne.mpr hng0) ?_
            fsteps_straight
            refine wp_norms_ld_prob 10 ps.pGroupPtr hm2g rfl (by decide) rfl ?_
            fsteps_straight
            have hidxG : g.toNat < pb.gPtrWs.length := hgpL.symm ▸ Nat.lt_succ_of_lt hgLtNg
            refine wp_norms_ld_gPtr g.toNat hm2g (bv64_addr_idx4 ps.pGroupPtr g) hidxG ?_
            fsteps_straight
            refine hJg0 _ ?_
            rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hidxG rfl]
            exact (hGpos hPngPos).1 gF.castSucc
        · let g0 := z0.1
          change g0.toNat = P.g0 gF at hg0Eq
          fsteps_straight
          refine wp_join_same_eb (ts := [i64]) (fun z => z.1.toNat = P.g1 gF)
            (fun Jg1 hJg1 => ?_) (fun _ z1 hg1Eq => ?_)
          · fsteps_straight
            refine wp_norms_ld_prob 2 ps.nGroups hm2 rfl (by decide) rfl ?_
            fsteps_straight
            by_cases hng0 : ps.nGroups = 0#64
            · refine wp_jnz_t (beq_iff_eq.mpr hng0) ?_
              fsteps_straight
              refine wp_norms_ld_prob 1 ps.p hm2 rfl (by decide) rfl ?_
              fsteps_straight
              refine hJg1 (ps.p, ()) ?_
              have hP0 := hng0Iff hng0
              have hg0Val : gF.val = 0 := by
                have hlt1 : gF.val < 1 := by
                  have h := gF.isLt; unfold UnifiedProb.effNg at h
                  simp only [hP0, beq_self_eq_true, ↓reduceIte] at h; exact h
                exact Nat.lt_one_iff.mp hlt1
              have hEqS : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
                apply Fin.ext; unfold UnifiedProb.effNg
                simp only [Fin.val_succ, hg0Val, hP0, beq_self_eq_true, ↓reduceIte]
              unfold UnifiedProb.g1; rw [hEqS, (hGzero hP0).2.1, hPp]
            · have hPngPos := hngPosIff hng0
              obtain ⟨hgpL, _, _⟩ := hgL hPngPos
              have hgLtNg := hEffLt hng0
              have hg1Add : (g + 1#64).toNat = g.toNat + 1 :=
                bv64_add1_toNat g (lt_pow64_sub1_of_lt_dim hgLt hEffNgLe)
              have hm2g := hm2; clear hm2
              dsimp only [grpPtrMem] at hm2g; simp only [hng0, ↓reduceIte] at hm2g
              refine wp_jnz_f (beq_eq_false_iff_ne.mpr hng0) ?_
              fsteps_straight
              refine wp_norms_ld_prob 10 ps.pGroupPtr hm2g rfl (by decide) rfl ?_
              fsteps_straight
              have hidxG1 : g.toNat + 1 < pb.gPtrWs.length :=
                hgpL.symm ▸ Nat.succ_lt_succ hgLtNg
              refine wp_norms_ld_gPtr (g.toNat + 1) hm2g
                ((bv64_addr_idx4 ps.pGroupPtr (g + 1#64)).trans (by rw [hg1Add])) hidxG1 ?_
              fsteps_straight
              refine hJg1 _ ?_
              rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hidxG1 rfl]
              exact (hGpos hPngPos).1 gF.succ
          · let g1 := z1.1
            change g1.toNat = P.g1 gF at hg1Eq
            have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
            fsteps_straight
            refine wp_loop_inv_same (ts := [i64, f64])
              (fun wi => P.g0 gF ≤ wi.1.toNat ∧ wi.1.toNat ≤ P.g1 gF ∧
                ∀ M_X : Rat, 0 ≤ M_X → M_X ≤ pow2Z 100 →
                  (∀ (i : Fin P.n) (c : Fin P.p), (P.X i c).abs ≤ M_X) →
                  f64IsFinite wi.2.1 = true ∧ 0 ≤ f64ValRat wi.2.1 ∧
                  rangeSum (P.g0 gF) wi.1.toNat (fun c => P.colSq c) ≤ f64ValRat wi.2.1 ∧
                  f64ValRat wi.2.1 ≤
                    ratPow (1 + 4 * u64) (wi.1.toNat - P.g0 gF) *
                      (((wi.1.toNat - P.g0 gF : Nat) : Rat) *
                        (20 * (P.n : Rat) * ratSq M_X + 23)))
              (fun wi => P.g1 gF - wi.1.toNat)
              (fun Jin hJin => ?_) (fun Jin wi hinvIn ihIn => ?_)
            · fsteps_straight
              refine hJin (g0, 0#64, ()) ⟨hg0Eq ▸ Nat.le_refl _, hg0Eq.symm ▸ hg01,
                fun M_X _ _ _ => ?_⟩
              have h0sum : rangeSum (P.g0 gF) g0.toNat (fun c => P.colSq c) = 0 := by
                rw [hg0Eq]; unfold rangeSum
                rw [finSum_congr (g := fun _ => (0 : Rat)) (fun c => by
                  have h : ¬(P.g0 gF ≤ c.val ∧ c.val < P.g0 gF) :=
                    fun hc => Nat.not_lt.mpr hc.1 hc.2
                  exact ite_eq_right h), finSum_zero]
              rw [h0sum, hg0Eq, Nat.sub_self, ratPow_zero, f64ValRat_zero]
              exact ⟨f64IsFinite_zero, by decide, by decide, by simp⟩
            · let jIn := wi.1; let frobHi := wi.2.1
              rcases hinvIn with ⟨hg0j, hjLe1, hFrobInv⟩
              fsteps_straight
              refine wp_jnz_split (fun hjInB => ?_) (fun hjGeB => ?_)
              · have hjInLt : jIn.toNat < P.g1 gF := hg1Eq ▸ (decide_eq_true_iff.mp hjInB)
                have hjInP : jIn.toNat < P.p := Nat.lt_of_lt_of_le hjInLt hg1p
                have hjInCnh : jIn.toNat < cnhWs.length := hcnhL.symm ▸ hjInP
                have hj1 : (jIn + 1#64).toNat = jIn.toNat + 1 :=
                  bv64_add1_toNat jIn (lt_pow64_sub1_of_lt_dim hjInLt hg1Max)
                fsteps_straight
                refine wp_norms_ld_st 13 st.pColNormHi hm2 rfl (by decide) rfl ?_
                fsteps_straight
                refine wp_norms_ld_cnh jIn hm2 rfl hjInCnh ?_
                fsteps_straight
                refine head_wp_call rfl (hMulHi _ _ _ X fun sqHi hSq => ?_)
                fsteps_straight
                refine head_wp_call rfl (hAddHi _ _ _ X fun frobHi' hAddF => ?_)
                fsteps_straight
                refine ihIn (jIn + 1#64, frobHi', ())
                  (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjInLt)
                  ⟨by rw [hj1]; exact Nat.le_trans hg0j (Nat.le_succ _),
                   by rw [hj1]; exact hjInLt, fun M_X hMX0 hMX100 hXbd => ?_⟩
                obtain ⟨hfAcc, hAccNN, hAccLo, hAccHi⟩ := hFrobInv M_X hMX0 hMX100 hXbd
                have hcnEq : cnhWs[jIn.toNat]'hjInCnh = cnhWs.getD jIn.toNat 0#64 :=
                  getElem_eq_getD cnhWs 0#64 hjInCnh rfl
                obtain ⟨hcnF, _, hcnLo, hcnHi⟩ := hcnhSound ⟨jIn.toNat, hjInP⟩ M_X hMX0 hMX100 hXbd
                rw [← hcnEq] at hcnF hcnLo hcnHi
                rw [hj1, Nat.sub_add_comm (m := 1) hg0j, rangeSum_prefix_succ hjInP hg0j]
                exact frob_inner_step_pure hPnMax hPpMax
                  (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjInP) hMX0 hMX100 hfAcc hAccNN
                  hAccLo hAccHi hcnF hcnLo hcnHi hSq.1 hSq.2 hAddF.1 hAddF.2
              · have hjEq : jIn.toNat = P.g1 gF := eq_of_le_of_not_ult hg1Eq hjLe1 hjGeB
                fsteps_straight
                refine wp_norms_ld_st 14 st.pGrpFrob hm2 rfl (by decide) rfl ?_
                fsteps_straight
                refine wp_join_same_eb (ts := [f64]) (fun z => GrpFrobEntryOk P gF z.1)
                  (fun Jf hJf => ?_) (fun _ zf hValF => ?_)
                · fsteps_straight
                  refine wp_jnz_split (fun _ => ?_) (fun hNfinB => ?_)
                  · fsteps_straight
                    refine hJf (frobHi, ()) fun M_X hMX0 hMX100 hXbd => ?_
                    obtain ⟨hf, _, hlo, hhi⟩ := hFrobInv M_X hMX0 hMX100 hXbd
                    rw [hjEq] at hlo hhi
                    exact ⟨hf, hlo, r_tr hhi (frob_final_le hPpMax (P.blockSize_le_p gF))⟩
                  · fsteps_straight
                    refine hJf (ivPInfBits, ()) fun M_X hMX0 hMX100 hXbd => ?_
                    have hf := (hFrobInv M_X hMX0 hMX100 hXbd).1
                    exact absurd (bne_eq_false_iff_eq.mp hNfinB)
                      ((f64IsFinite_iff_expMask frobHi).mp hf)
                · fsteps_straight
                  have hgGf : g.toNat < gfrobWs.length := hgfL.symm ▸ hgLt
                  refine wp_norms_st_gfrob g hm2 rfl hgGf fun m2' hm2' => ?_
                  fsteps_straight
                  have hg1 : (g + 1#64).toNat = g.toNat + 1 :=
                    bv64_add1_toNat g (lt_pow64_sub1_of_lt_dim hgLt hEffNgLe)
                  refine ih2 (jIn, g + 1#64, ()) m2'
                    (by dsimp only; rw [hg1]; exact nat_sub_succ_lt hgLt)
                    ⟨by rw [hg1]; exact hgLt, gfrobWs.set g.toNat zf.1,
                     (List.length_set).trans hgfL, hm2', fun g0F hg0Lt => ?_⟩
                  rw [hg1] at hg0Lt
                  by_cases heq : g0F.val = g.toNat
                  · have hge : g0F = gF := Fin.ext heq; subst hge
                    rw [getD_set_self gfrobWs g.toNat zf.1 0#64 hgGf]
                    exact hValF
                  · rw [getD_set_ne gfrobWs g.toNat g0F.val zf.1 0#64 heq]
                    exact hGrpInv g0F (lt_of_lt_succ_ne hg0Lt heq)
      · have hgEq : g.toNat = P.effNg := eq_of_le_of_not_ult hngEq hgLe hgGeB
        fsteps_straight
        exact hDone gfrobWs m2 hgfL hm2 fun M_X hMX0 hMX100 hXbd =>
          ⟨hgfL, fun g0F => hGrpInv g0F (hgEq.symm ▸ g0F.isLt) M_X hMX0 hMX100 hXbd⟩

private theorem norms_loop1_tier2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr etaN inv1mcHi : BitVec 64} {haveBound : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {Rconst : Mem 64 → Prop} {mem : Mem 64} {kNext : Val i64 → Expr Val Cont [.bool]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiTier2Spec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiTier2Spec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiTier2Spec)
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hVal : ValidatedProb ps pb P)
    (hcn2L0 : sb.cn2Ws.length = P.p) (hcnhL0 : sb.cnhWs.length = P.p)
    (hHaveTrue : haveBound = true ∧ PreNormGood P.n etaN inv1mcHi)
    (hm0 : NormsMem probPtr stPtr ps pb st
      (if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs)
      Rconst sb.cn2Ws sb.cnhWs sb.gfrobWs mem)
    (hRetFalse : ∀ cn2Ws cnhWs m0,
      cn2Ws.length = P.p → cnhWs.length = P.p →
      NormsMem probPtr stPtr ps pb st
        (if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs)
        Rconst cn2Ws cnhWs sb.gfrobWs m0 →
      ¬(∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) →
      Q (false, ()) m0)
    (hNext : ∀ (j : BitVec 64) (cn2Ws cnhWs : List (BitVec 64)) (m1 : Mem 64),
      cn2Ws.length = P.p → cnhWs.length = P.p →
      NormsMem probPtr stPtr ps pb st
        (if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs)
        Rconst cn2Ws cnhWs sb.gfrobWs m1 →
      (∀ k : Fin P.p, ColEntryOk P k (cn2Ws.getD k.val 0#64) (cnhWs.getD k.val 0#64)) →
      (∀ k : Fin P.p, ColNormHiSound P k (cnhWs.getD k.val 0#64)) →
      wp Γ Q X (kNext j) m1) :
    wp Γ Q X (normsLoop1Slice probPtr stPtr ps.n ps.p etaN inv1mcHi haveBound kNext) mem := by
  dsimp only [normsLoop1Slice]
  rcases hVal with ⟨hPn, hPp, _, _, _, _, _, _, _, _, _, hxL, _, _, _, _, _, _, _, hX, _, _, _, _⟩
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  rcases hHaveTrue with ⟨hHbEq, hetaF, hinvF, hetaNN, hetaLe1, hinvNN, hinvLe2, hPreCtx⟩
  let grpPtrMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs
  let MemState := NormsMem probPtr stPtr ps pb st grpPtrMem Rconst
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun xs ml => xs.1.toNat ≤ P.p ∧
      ∃ (cn2Ws cnhWs : List (BitVec 64)),
        cn2Ws.length = P.p ∧ cnhWs.length = P.p ∧
        MemState cn2Ws cnhWs sb.gfrobWs ml ∧
        ∀ k : Fin P.p, k.val < xs.1.toNat →
          ColEntryOk P k (cn2Ws.getD k.val 0#64) (cnhWs.getD k.val 0#64) ∧
          ColNormHiSound P k (cnhWs.getD k.val 0#64))
    (fun xs => P.p - xs.1.toNat)
    (fun J1 hJ1 => ?_) (fun J1 xs m1 hinv1 ih1 => ?_)
  · fsteps_straight
    exact hJ1 (0#64, ()) mem
      ⟨Nat.zero_le _, sb.cn2Ws, sb.cnhWs, hcn2L0, hcnhL0, hm0,
       fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · clear hm0
    let j := xs.1
    rcases hinv1 with ⟨hjLe, cn2Ws, cnhWs, hcn2L, hcnhL, hm1, hColInv⟩
    fsteps_straight
    refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
    · have hjLt : j.toNat < P.p := hPp ▸ (decide_eq_true_iff.mp hjLtB)
      let jF : Fin P.p := ⟨j.toNat, hjLt⟩
      let xjOff : Nat := j.toNat * P.n
      have hxjMul : (j * ps.n).toNat = xjOff := mul_toNat_col hPn hjLt hPnMax hPpMax
      have hxjAddr : ps.pX + BitVec.ofNat 64 (8 * xjOff) = ps.pX + (j * ps.n) * 8#64 :=
        (addr_mul8 ps.pX (j * ps.n) xjOff hxjMul).symm
      have hxjBound : xjOff + P.n ≤ pb.xWs.length := col_off_bound hjLt hxL
      let xjWs : List (BitVec 64) := (pb.xWs.drop xjOff).take P.n
      obtain ⟨hxjWsL, hxjGetD⟩ := colSlice_len_getD hxjBound
      have hxjVal : ∀ i : Fin P.n,
          f64IsFinite (xjWs.getD i.val 0#64) = true ∧
          f64ValRat (xjWs.getD i.val 0#64) = P.X i jF := fun i => by
        rw [hxjGetD i]; exact hX i jF
      obtain ⟨hxjFin, hxjDot, hxjAbsDot, hxjNormSq, hxjProdNN⟩ := colSlice_props hPn hxjVal
      have hDotMem : ∀ mR, MemState cn2Ws cnhWs sb.gfrobWs mR →
          (∃ Ra, (array64 (ps.pX + (j * ps.n) * 8#64) xjWs ⋆ Ra) mR) ∧
          (∃ Rb, (array64 (ps.pX + (j * ps.n) * 8#64) xjWs ⋆ Rb) mR) := by
        intro mR hmR
        obtain ⟨Fx, hFx⟩ := normsMem_extract_x hmR
        rw [array64_slice_out ps.pX pb.xWs xjOff P.n hxjBound, hxjAddr, sep_assoc] at hFx
        exact ⟨⟨_, hFx⟩, ⟨_, hFx⟩⟩
      fsteps_straight
      refine wp_norms_ld_prob 3 ps.pX hm1 rfl (by decide) rfl ?_
      fsteps_straight
      refine head_wp_call
        (vs := (ps.pX + (j * ps.n) * 8#64, ps.pX + (j * ps.n) * 8#64, ps.n, ())) rfl
        (hDot (ps.pX + (j * ps.n) * 8#64, ps.pX + (j * ps.n) * 8#64, ps.n, ()) m1 _ X
          ⟨xjWs, xjWs, MemState cn2Ws cnhWs sb.gfrobWs, hm1, hDotMem,
            hxjWsL.trans hPn.symm, hxjWsL.trans hPn.symm,
            hPn.symm ▸ Nat.lt_of_le_of_lt hPnMax (by decide),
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
      fsteps_straight
      refine wp_jnz_split (fun hc2FinB => ?_) (fun hc2NfinB => ?_)
      · fsteps_straight
        refine wp_jnz_split (fun hc2LtB => ?_) (fun hc2LtFalse => ?_)
        · fsteps_straight
          refine hRetFalse cn2Ws cnhWs m1 hcn2L hcnhL hm1 fun hB => ?_
          obtain ⟨hF, _, hNN⟩ := hc2OfBound hB
          exact Rat.not_lt.mpr hNN ((fcmpLeaf_lt_zero_iff hF).mp hc2LtB)
        · have hc2F : f64IsFinite c2 = true :=
            (f64IsFinite_iff_expMask c2).mpr (bne_iff_ne.mp hc2FinB)
          have hc2NN : 0 ≤ f64ValRat c2 := Rat.not_lt.mp fun hlt =>
            Bool.false_ne_true (hc2LtFalse.symm.trans ((fcmpLeaf_lt_zero_iff hc2F).mpr hlt))
          have hjCn2 : j.toNat < cn2Ws.length := hcn2L.symm ▸ hjLt
          let cn2Ws' : List (BitVec 64) := cn2Ws.set j.toNat c2
          have hcn2L' : cn2Ws'.length = P.p := (List.length_set).trans hcn2L
          fsteps_straight
          refine wp_norms_ld_st 12 st.pColNorm2 hm1 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_norms_st_cn2 j hm1 rfl hjCn2 fun m1' hm1' => ?_
          clear hm1
          let CnHiPost (cnHi : BitVec 64) : Prop :=
            (f64IsFinite cnHi = true → 0 ≤ f64ValRat cnHi ∧ P.colSq jF ≤ ratSq (f64ValRat cnHi)) ∧
            ColNormHiSound P jF cnHi
          fsteps_straight
          refine wp_join_same_eb (ts := [f64]) (fun z => CnHiPost z.1)
            (fun Jc hJc => ?_) (fun _ zc hcnHi => ?_)
          · fsteps_straight
            refine wp_jnz_t hHbEq ?_
            fsteps_straight
            refine head_wp_call rfl (hAddHi _ _ _ X fun sumHi hSum => ?_)
            fsteps_straight
            refine head_wp_call rfl (hMulHi _ _ _ X fun c2Hi hC2 => ?_)
            fsteps_straight
            refine head_wp_call rfl (hSqrtHi _ _ _ X fun sHi hSqrt => ?_)
            have hsHiGood : ColNormHiSound P jF sHi := fun M_X hMX0 hMX100 hXbd => by
              have hX200 : ∀ (i : Fin P.n) (c : Fin P.p),
                  (P.X i c).abs ≤ pow2Z 200 := fun i c =>
                r_tr (hXbd i c) (r_tr hMX100 (pow2Z_le_of_le (by decide)))
              obtain ⟨_, hc2Err, _⟩ := hc2OfBound hX200
              have hSnd := (hc2Snd hc2F).2; dsimp only at hSnd
              rw [hxjDot, hxjAbsDot, hPn] at hSnd
              exact col_norm_hi_pure P jF hMX0 hMX100 hXbd hc2F hc2NN hc2Err
                hSnd hetaF hetaNN hetaLe1 hinvF hinvNN hinvLe2 hPreCtx
                hSum.1 hSum.2 hC2.1 hC2.2 hSqrt.2
            fsteps_straight
            refine wp_join_same_eb (ts := [f64]) (fun z => CnHiPost z.1)
              (fun Js hJs => ?_) (fun _ zs hOk => ?_)
            · fsteps_straight
              refine wp_jnz_split (fun hsFinB => ?_) (fun hsNfinB => ?_)
              · fsteps_straight
                refine hJs (sHi, ()) ?_
                have hsF : f64IsFinite sHi = true :=
                  (f64IsFinite_iff_expMask sHi).mpr (bne_iff_ne.mp hsFinB)
                obtain ⟨hc2HiF, _, hsNN, hsqGe⟩ := hSqrt.1 hsF
                obtain ⟨_, hsumF, hmulLe⟩ := hC2.1 hc2HiF
                obtain ⟨_, _, hsumLe⟩ := hSum.1 hsumF
                have hSnd := (hc2Snd hc2F).2; dsimp only at hSnd
                rw [hxjDot, hxjAbsDot, hPn] at hSnd
                have hLe := colNormSq_le_of_vsolv_dot
                  (a := fun i : Fin P.n => P.X i jF) hPreCtx hSnd hsumLe hmulLe
                exact ⟨fun _ => ⟨hsNN, r_tr hLe hsqGe⟩, hsHiGood⟩
              · fsteps_straight
                refine hJs (ivPInfBits, ()) ⟨fun h => ?_, fun M_X hMX0 hMX100 hXbd => ?_⟩
                · change f64IsFinite ivPInfBits = true at h
                  rw [f64IsFinite_pinf] at h; nomatch h
                · have hsF := (hsHiGood M_X hMX0 hMX100 hXbd).1
                  exact absurd (bne_eq_false_iff_eq.mp hsNfinB)
                    ((f64IsFinite_iff_expMask sHi).mp hsF)
            · fsteps_straight
              exact hJc (zs.1, ()) hOk
          · rcases hcnHi with ⟨hcnHiOk, hcnHiGood⟩
            have hjCnh : j.toNat < cnhWs.length := hcnhL.symm ▸ hjLt
            fsteps_straight
            refine wp_norms_ld_st 13 st.pColNormHi hm1' rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_norms_st_cnh j hm1' rfl hjCnh fun m1'' hm1'' => ?_
            fsteps_straight
            have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
              bv64_add1_toNat j (lt_pow64_sub1_of_lt_dim hjLt hPpMax)
            let cnhWs' : List (BitVec 64) := cnhWs.set j.toNat zc.1
            have hcnhL' : cnhWs'.length = P.p := (List.length_set).trans hcnhL
            refine ih1 (j + 1#64, ()) m1''
              (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
              ⟨by rw [hj1]; exact hjLt, cn2Ws', cnhWs', hcn2L', hcnhL', hm1'', fun k hk => ?_⟩
            rw [hj1] at hk
            by_cases hkj : k.val = j.toNat
            · have hkEq : k = jF := Fin.ext hkj; subst hkEq
              rw [getD_set_self cn2Ws j.toNat c2 0#64 hjCn2,
                getD_set_self cnhWs j.toNat zc.1 0#64 hjCnh]
              exact ⟨⟨hc2F, hc2NN, fun hB => (hc2OfBound hB).2.1, hcnHiOk⟩, hcnHiGood⟩
            · rw [getD_set_ne cn2Ws j.toNat k.val c2 0#64 hkj,
                getD_set_ne cnhWs j.toNat k.val zc.1 0#64 hkj]
              exact hColInv k (lt_of_lt_succ_ne hk hkj)
      · fsteps_straight
        refine hRetFalse cn2Ws cnhWs m1 hcn2L hcnhL hm1 fun hB => ?_
        have hF := (hc2OfBound hB).1
        exact (f64IsFinite_iff_expMask c2).mp hF (bne_eq_false_iff_eq.mp hc2NfinB)
    · have hjEq : j.toNat = P.p := eq_of_le_of_not_ult hPp hjLe hjGeB
      exact hNext j cn2Ws cnhWs m1 hcn2L hcnhL hm1
        (fun k => (hColInv k (hjEq.symm ▸ k.isLt)).1)
        (fun k => (hColInv k (hjEq.symm ▸ k.isLt)).2)

private theorem norms_pre_tier2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {grpPtrMem Rconst : Mem 64 → Prop} {mem : Mem 64}
    {kNext : Val i64 → Val i64 → Val f64 → Val f64 → Val .bool → Expr Val Cont [.bool]}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoTier2Spec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiTier2Spec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiTier2Spec)
    (hPn : ps.n.toNat = P.n) (hPnMax : P.n ≤ bwenMaxDim)
    (hm0 : NormsMem probPtr stPtr ps pb st grpPtrMem Rconst sb.cn2Ws sb.cnhWs sb.gfrobWs mem)
    (hNext : ∀ etaN inv1mcHi haveBound,
      haveBound = true ∧ PreNormGood P.n etaN inv1mcHi →
      wp Γ Q X (kNext ps.n ps.p etaN inv1mcHi haveBound) mem) :
    wp Γ Q X (normsPreSlice probPtr kNext) mem := by
  dsimp only [normsPreSlice]
  have hnf := uitofp64_exact_lt_2_53 ps.n.toNat
    (hPn.symm ▸ Nat.lt_of_le_of_lt hPnMax (by decide))
  have hnfV : f64ValRat (f64OfInt (ps.n.toNat : Int)) = (P.n : Rat) := by rw [hnf.2, hPn]
  fsteps_straight
  refine wp_norms_ld_prob 0 ps.n hm0 (BitVec.add_zero probPtr).symm (by decide) rfl ?_
  fsteps_straight
  refine wp_norms_ld_prob 1 ps.p hm0 rfl (by decide) rfl ?_
  fsteps_straight
  refine head_wp_call rfl (hMulHi _ _ _ X fun nuHi hNu => ?_)
  fsteps_straight
  refine head_wp_call rfl (hSubLo _ _ _ X fun denomLo hDen => ?_)
  fsteps_straight
  obtain ⟨hnuF, hnuLo, hnuLe, hdenF, hdenLe, hdenGeHalf, hdenPos⟩ :=
    precompute_nu_denom_pure hPnMax hnf.1 hnfV hNu.1 hNu.2 hDen.1 hDen.2
  refine wp_join_same_eb (ts := [f64, f64]) (fun xs => PreNormGood P.n xs.1 xs.2.1)
    (fun Jctx hJctx => ?_) (fun _ xs hPreGood => ?_)
  · fsteps_straight
    refine wp_jnz_t (bne_iff_ne.mpr ((f64IsFinite_iff_expMask denomLo).mp hdenF)) ?_
    fsteps_straight
    refine wp_jnz_t ((fcmpLeaf_gt_zero_iff hdenF).mpr hdenPos) ?_
    fsteps_straight
    refine head_wp_call rfl (hDivHi _ _ _ X fun coeffHi hCf => ?_)
    fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ X fun nEtaHi hNE => ?_)
    fsteps_straight
    refine head_wp_call rfl (hDivHi _ _ _ X fun etaN hEta => ?_)
    fsteps_straight
    refine head_wp_call rfl (hSubLo _ _ _ X fun oneMcLo hOmc => ?_)
    fsteps_straight
    obtain ⟨hcfLo, hetaNF, hetaNN, hetaLe1, hetaNBd, homcF, homcLe, homcGe, homcPos⟩ :=
      precompute_mid_pure hPnMax hnf.1 hnfV hnuF hnuLo hnuLe hdenF hdenGeHalf hdenPos
        hCf.1 hCf.2 hNE.1 hNE.2 hEta.1 hEta.2 hOmc.1 hOmc.2
    refine wp_join_same_eb (ts := [f64]) (fun z => PreNormGood P.n etaN z.1)
      (fun Jomc hJomc => ?_) (fun _ z hOk => ?_)
    · fsteps_straight
      refine wp_jnz_t (bne_iff_ne.mpr ((f64IsFinite_iff_expMask oneMcLo).mp homcF)) ?_
      fsteps_straight
      refine wp_jnz_t ((fcmpLeaf_gt_zero_iff homcF).mpr homcPos) ?_
      fsteps_straight
      refine head_wp_call rfl (hDivHi _ _ _ X fun inv1mcHi hInv => ?_)
      fsteps_straight
      exact hJomc (inv1mcHi, ())
        (precompute_inv_pure hnuLo hdenLe hdenPos hcfLo hetaNF hetaNN hetaLe1
          hetaNBd homcF homcLe homcGe homcPos hInv.1 hInv.2)
    · fsteps_straight
      exact hJctx (etaN, z.1, ()) hOk
  · fsteps_straight
    refine wp_join_same_eb (ts := [.bool])
      (fun z => z.1 = true ∧ PreNormGood P.n xs.1 xs.2.1)
      (fun Jhb hJhb => ?_) (fun _ z hHaveTrue => ?_)
    · fsteps_straight
      refine wp_jnz_t (bne_iff_ne.mpr ((f64IsFinite_iff_expMask xs.2.1).mp hPreGood.2.1)) ?_
      fsteps_straight
      refine wp_jnz_t (bne_iff_ne.mpr ((f64IsFinite_iff_expMask xs.1).mp hPreGood.1)) ?_
      fsteps_straight
      exact hJhb (true, ()) ⟨rfl, hPreGood⟩
    · exact hNext xs.1 xs.2.1 z.1 hHaveTrue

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
  refine FC.Ext.func_wp_eq (normsSplit_eq probPtr stPtr) ?_
  have hwf0 := hwf
  rcases hwf with ⟨hbL, hthL, hscL, hcn2L0, hcnhL0, hgfL0, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  have hm0 := (normsMem_of_prob_state (cn2Ws := sb.cn2Ws) (cnhWs := sb.cnhWs)
    (gfrobWs := sb.gfrobWs)).mp hm
  have hWfOf : ∀ cn2Ws cnhWs gfrobWs,
      cn2Ws.length = P.p → cnhWs.length = P.p → gfrobWs.length = P.effNg →
      VsolvBufsWf P.n P.p P.ng st (setNormBufs sb cn2Ws cnhWs gfrobWs) :=
    fun _ _ _ h2 hh hgf => ⟨hbL, hthL, hscL, h2, hh, hgf, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  have hRetFalse : ∀ cn2Ws cnhWs m0, cn2Ws.length = P.p → cnhWs.length = P.p →
      NormsMem probPtr stPtr ps pb st
        (if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs)
        _ cn2Ws cnhWs sb.gfrobWs m0 →
      ¬(∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) → Q (false, ()) m0 :=
    fun cn2Ws cnhWs m0 h2 hh hm0' hnotB =>
      hQ false st (setNormBufs sb cn2Ws cnhWs sb.gfrobWs) m0
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl
        (hWfOf cn2Ws cnhWs sb.gfrobWs h2 hh hgfL0)
        (normsMem_of_prob_state.mpr hm0')
        (fun hB => absurd hB hnotB) (fun h => nomatch h)
  refine norms_pre_tier2_wp hSubLo hMulHi hDivHi hVal.1 P.hn.2 hm0 fun etaN inv1mcHi hb hPre => ?_
  refine norms_loop1_tier2_wp hAddHi hMulHi hSqrtHi hDot hVal hcn2L0 hcnhL0 hPre hm0 hRetFalse
    fun j cn2Ws cnhWs m1 hcn2L hcnhL hm1 hColAll hcnhSound => ?_
  exact norms_loop2_tier2_wp hAddHi hMulHi hVal hcnhL hgfL0 hcnhSound hm1
    fun gfrobWs m2 hgfL hm2 hGrpOk =>
      hQ true st (setNormBufs sb cn2Ws cnhWs gfrobWs) m2
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hWfOf cn2Ws cnhWs gfrobWs hcn2L hcnhL hgfL)
        (normsMem_of_prob_state.mpr hm2)
        (fun _ => rfl) fun _ =>
        ⟨⟨hcnhL, fun k => (hColAll k).2.2.2⟩,
         fun _ _ _ _ _ hXbd => ⟨hcn2L, fun k =>
           let hk := hColAll k; ⟨hk.1, hk.2.1, hk.2.2.1 hXbd⟩⟩,
         fun hXbd => ⟨hcn2L, fun k =>
           let hk := hColAll k; ⟨hk.1, hk.2.1, hk.2.2.1 hXbd⟩⟩,
         hGrpOk⟩

public theorem bwenVsolvPrecomputeNormsTier2Spec_implies {xs m Q X}
    (h : bwenVsolvPrecomputeNormsSpec xs m Q X) :
    bwenVsolvPrecomputeNormsTier2Spec xs m Q X :=
  match xs, h with
  | (_, _, ()), ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hQ⟩ =>
    ⟨ps, pb, P, st, sb, R, hm, hVal, hWf,
      fun ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
        h17 h18 h19 h20 h21 h22 h23 h24 hWf' hm' hComp hOk =>
        hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
          h17 h18 h19 h20 h21 h22 h23 h24 hWf' hm' hComp
          (fun hT => let hk := hOk hT; ⟨hk.1, hk.2.1⟩)⟩

#assert_std3 bwen_vsolv_precompute_norms_tier2_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
