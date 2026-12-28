/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupSglActiveWp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupSglInactMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2GroupSglInact`: Inactive `GROUP_SGL` Completeness

Proves completeness (`<= std3`, zero `maxHeartbeats` overrides) for inactive `GROUP_SGL`
(`T2.sStar gF = 0`, `β_g = 0`, `t2Case5bSglSub` & `t2Case5bFusedSub`):
- When `sm_norm == 0`: falls through to Loop 12 with `useBetaDir = false`, `u = 0`.
- When `sm_norm > 0`: strict complementarity (`‖soft(v*_g)‖₂ ≤ gw - δ_sc`) + `E_ident_fp ≤ δ_sc / 4`
  implies `sm_norm ≤ gw` (`scale = 1.0`, `uj = sm_j`) and `unorm_chk ≤ gw`, returning `h2_try`
  directly from `t2Case5bFusedSub`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglInact

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActive
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActiveWp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglInactMath
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Native.Std3Guard
open Float.Model
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp.Kit (bv64_add1_max bv64_addr_idx8
  expMask_bne_true list_lt r_abs_sub_le r_al r_an r_ar r_div_nn r_eta_nn r_le_add_l r_le_add_r
  r_ml r_mn r_mp r_mr r_ne_of_pos r_u64_nn rat_div_mul_assoc rat_eq_zero_of_sq_eq_zero
  rat_half_le_one rat_le_of_not_lt rat_mul_div_assoc rat_mul_div_cancel_right rat_nadd
  rat_neg_le_neg rat_zero_sub wp_jnz_split wp_jnz_t)

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

/-! ## 1. Sub-ASTs & O(1) `GrpFlat` / Arithmetic Helpers (`<= std3`) -/

c0_subexpr! t2Case5bSglSub from case5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

private c0_subexpr! t2Case5bFusedSub from t2Case5bSglSub at
  [to_group, body 0, to_jnz, jnzF, to_call "f64_sqrt_hi", callSkip,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0]

private theorem sep_lc (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem grpFlat_to_prob {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi, outL.tmp_lo,
          outL.tmp_hi, outL.certified, outL.screenedCount, outL.errCode] ⋆
        GrpRest ps pb thetaPtr thetaWs R)) m := by
  unfold GrpFlat at hf; simpa only [sep_assoc] using hf

private theorem grpFlat_to_lp {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m) :
    ∃ R', (array64 ps.pLamPos pb.lpWs ⋆ R') m := by
  unfold GrpFlat at hf; simp only [sep_assoc] at hf
  rw [sep_lc (array64 probPtr _)] at hf; exact ⟨_, hf⟩

private theorem grpFlat_to_ln {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m) :
    ∃ R', (array64 ps.pLamNeg pb.lnWs ⋆ R') m := by
  unfold GrpFlat at hf; simp only [sep_assoc] at hf
  rw [sep_lc (array64 ps.pLamPos _), sep_lc (array64 probPtr _)] at hf; exact ⟨_, hf⟩

private theorem grpFlat_to_out {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m) :
    ∃ R', (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi, outL.tmp_lo,
      outL.tmp_hi, outL.certified, outL.screenedCount, outL.errCode] ⋆ R') m := by
  unfold GrpFlat at hf; simp only [sep_assoc] at hf
  rw [sep_lc (if betaPtr = 0#64 then emp else _), sep_lc (array64 ps.pLamNeg _),
    sep_lc (array64 ps.pLamPos _), sep_lc (array64 probPtr _)] at hf
  exact ⟨_, hf⟩

private theorem wp_grp_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) (grpFlat_to_prob hf), hk⟩

private theorem wp_grp_ld_out_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (ha : a.val = outPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 9)
    (hv : ([outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi, outL.tmp_lo, outL.tmp_hi,
      outL.certified, outL.screenedCount, outL.errCode] :
        List (BitVec 64))[i]'(list_lt 9 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load f64 a k) m :=
  let ⟨_, hOut⟩ := grpFlat_to_out hf
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 9 rfl hi) hOut, hk⟩

private theorem wp_grp_ld_lp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (ha : a.val = ps.pLamPos + j * 8#64) (hj : j.toNat < pb.lpWs.length)
    (hk : wp Γ Q X (k (pb.lpWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  let ⟨_, hLp⟩ := grpFlat_to_lp hf
  ⟨pb.lpWs[j.toNat]'hj, (ha.trans (bv64_addr_idx8 ps.pLamPos j)) ▸ loadVal_array64 hj hLp, hk⟩

private theorem wp_grp_ld_ln {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (ha : a.val = ps.pLamNeg + j * 8#64) (hj : j.toNat < pb.lnWs.length)
    (hk : wp Γ Q X (k (pb.lnWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  let ⟨_, hLn⟩ := grpFlat_to_ln hf
  ⟨pb.lnWs[j.toNat]'hj, (ha.trans (bv64_addr_idx8 ps.pLamNeg j)) ▸ loadVal_array64 hj hLn, hk⟩

private theorem wp_jnz_ult {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : a.toNat < b.toNat → wp Γ Q X t m) (he : b.toNat ≤ a.toNat → wp Γ Q X e m) :
    wp Γ Q X (.jnz (Arg.var (a.ult b)) t e) m :=
  ⟨fun h => ht (by rw [BitVec.ult_eq_decide] at h; exact of_decide_eq_true h),
   fun h => he (by rw [BitVec.ult_eq_decide] at h; exact Nat.le_of_not_lt (of_decide_eq_false h))⟩

private theorem rat_div_two_mul (a b : Rat) (hb : b ≠ 0) : a / (2 * b) = (1 / 2) * (a / b) := by
  have h2Ne : (2 : Rat) ≠ 0 := by decide
  have h2bNe : 2 * b ≠ 0 := fun h0 => by
    have h1 := congrArg ((2 : Rat)⁻¹ * ·) h0
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel 2 h2Ne, Rat.one_mul, Rat.mul_zero] at h1
    exact hb h1
  have hinv : (2 * b)⁻¹ = (2 : Rat)⁻¹ * b⁻¹ := by
    have h1 : (2 * b) * ((2 : Rat)⁻¹ * b⁻¹) = 1 := by
      rw [show (2 * b) * ((2 : Rat)⁻¹ * b⁻¹) = (2 * (2 : Rat)⁻¹) * (b * b⁻¹) by ac_rfl,
        Rat.mul_inv_cancel 2 h2Ne, Rat.mul_inv_cancel b hb, Rat.mul_one]
    have h2 := congrArg ((2 * b)⁻¹ * ·) h1
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ h2bNe, Rat.one_mul, Rat.mul_one] at h2
    exact h2.symm
  rw [Rat.div_def a (2 * b), hinv, Rat.div_def 1 2, Rat.one_mul, Rat.div_def a b]; ac_rfl

private theorem t2_err_conj_nonneg {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (hMwv0 : 0 ≤ T2.M_w_v) (hδwv0 : 0 ≤ T2.δ_w_v) (hMconj0 : 0 ≤ T2.M_conj_t2) :
    0 ≤ T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 := by
  have hδ : 0 ≤ T2.δ_conj_t2 := by
    unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
    have h1 := r_mn (r_mn (by decide : (0 : Rat) ≤ 4) T2.R.hMβ) hδwv0
    have h2 := r_mn (r_mn (by decide : (0 : Rat) ≤ 128) r_u64_nn)
      (r_an (r_mn T2.R.hMβ (r_an hMwv0 T2.R.hMlam)) (r_mn T2.R.hMρ (ratSq_nonneg T2.R.M_β)))
    have h3 := r_mn (r_mn (by decide : (0 : Rat) ≤ 128)
      (r_an (r_an T2.R.hMβ T2.R.hMρ) (by decide : (0 : Rat) ≤ 1))) r_eta_nn
    have h4 := r_mn (by decide : (0 : Rat) ≤ 128) (Rat.le_of_lt (pow2Z_pos (-870)))
    exact r_an (r_an (r_an h1 h2) h3) h4
  exact r_an (r_an hδ (r_mn (r_mn (by decide : (0 : Rat) ≤ 16) r_u64_nn) hMconj0))
    (r_mn (by decide : (0 : Rat) ≤ 4) r_eta_nn)

private theorem rat_sub_self (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem rat_abs_zero : (0 : Rat).abs = 0 := by decide

private theorem rat_abs_le_of_range {x s e M : Rat} (hs : s.abs ≤ M) (_he : 0 ≤ e)
    (hlo : s ≤ x) (hhi : x ≤ s + e) (hM : M + e ≤ 3 * M) : x.abs ≤ 3 * M := by
  have hMnn : 0 ≤ M := Rat.le_trans (rat_abs_nonneg s) hs
  rw [rat_abs_le_iff] at hs ⊢
  have hM3 : M ≤ 3 * M := by
    have := r_mr (by decide : (1 : Rat) ≤ 3) hMnn; rwa [Rat.one_mul] at this
  exact ⟨Rat.le_trans (rat_neg_le_neg hM3) (Rat.le_trans hs.1 hlo),
    Rat.le_trans hhi (Rat.le_trans (r_ar hs.2) hM)⟩

private theorem t2_inact_usq_ub_of_pow {P : UnifiedProb} (gF : Fin P.effNg) {u : RVec P.p}
    {usq : Rat} (hg1LeP : P.g1 gF ≤ P.p)
    (hpowLe : ratPow (1 + 4 * u64) (P.g1 gF - P.g0 gF + 1) ≤ 1 + 16 * ((P.p : Rat) + 1) * u64)
    (husqUb : usq ≤ ratPow (1 + 4 * u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (u k)) +
      16 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64) :
    usq ≤ (1 + 16 * ((P.p : Rat) + 1) * u64) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (u k)) +
      16 * ((P.p : Rat) + 1) * eta64 := by
  have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.sub_le _ _) hg1LeP)
  have hszLeP1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) + 1 :=
    Rat.le_trans hszLeP (r_le_add_r (by decide : (0 : Rat) ≤ 1))
  have h1 := r_mr hpowLe (rangeSum_nonneg (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF)
    (f := fun k => ratSq (u k)) fun _ _ _ => ratSq_nonneg _)
  have h2 := r_mr (r_ml hszLeP1 (by decide : (0 : Rat) ≤ 16)) r_eta_nn
  exact Rat.le_trans husqUb (Rat.le_trans (r_ar h1) (r_al h2))

private theorem t2_inact_sq900_aux (B : Rat) (hB : 0 ≤ B) :
    (0 : Rat) ≤ (1 + 8 * u64) * B + 8 * eta64 :=
  r_an (r_mn (r_an (by decide : (0 : Rat) ≤ 1) (r_mn (by decide : (0 : Rat) ≤ 8) r_u64_nn)) hB)
    (r_mn (by decide : (0 : Rat) ≤ 8) r_eta_nn)

public section

public theorem floatResultRel_add_eq_f64Add {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hRel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b))
      r) :
    r = f64Add a b :=
  floatResultRel_eq_pack_of_res_not_nan hRel (fadd_nearestOrOverflow ha hb).1

public theorem floatResultRel_sub_eq_f64Sub {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hRel : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b))
      r) :
    r = f64Sub a b :=
  floatResultRel_eq_pack_of_res_not_nan hRel (fsub_nearestOrOverflow ha hb).1

public theorem floatResultRel_mul_eq_f64Mul {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hRel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b))
      r) :
    r = f64Mul a b :=
  floatResultRel_eq_pack_of_res_not_nan hRel (fmul_nearestOrOverflow ha hb).1

private structure BoxP (P : Prop) : Prop where
  unbox : P

/-! ## 2. Pure Inactive-SGL Bounds & Fused Pass WP (`t2_case5b_fused_wp`, `<= std3`) -/

private theorem t2_sgl_inact_fused_abs_exit {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) {θ : RVec P.n} {u : RVec P.p} {h2Val : Rat}
    (hOneCoordUb : ∀ (k : Fin P.p) (uk : Rat), uk.abs ≤ P.gWeight gF →
      (T2.toBwen.conjCoord k (P.xtVec θ k - uk)).abs ≤ T2.M_conj_t2 / (P.p : Rat))
    (huAbs : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → (u k).abs ≤ P.gWeight gF)
    (hh2Lo : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      T2.toBwen.conjCoord k (P.xtVec θ k - u k)) ≤ h2Val)
    (hh2Ub : h2Val ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      T2.toBwen.conjCoord k (P.xtVec θ k - u k)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) :
    h2Val.abs ≤ 3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
  have hpNe : (P.p : Rat) ≠ 0 := r_ne_of_pos hpPos
  obtain ⟨_, _, _, _, _, _, hMwv0, _, hδwv0, _, _, _, _, _, _, _, hMconj0, _⟩ := t2_pow2_bounds T2
  have hErrSmall := (t2_δconj_small T2).2
  let d : Rat := ((P.g1 gF - P.g0 gF : Nat) : Rat)
  let err : Rat := T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64
  have hdNN : 0 ≤ d := Rat.natCast_nonneg
  have hrgAbs : (rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      T2.toBwen.conjCoord k (P.xtVec θ k - u k))).abs ≤ d * (T2.M_conj_t2 / (P.p : Rat)) := by
    unfold rangeSum
    have ha := finSum_abs_le_l1 (fun k : Fin P.p =>
      if P.g0 gF ≤ k.val ∧ k.val < P.g1 gF then T2.toBwen.conjCoord k (P.xtVec θ k - u k) else 0)
    unfold l1Norm at ha
    have hb : finSum (fun k : Fin P.p =>
        (if P.g0 gF ≤ k.val ∧
          k.val < P.g1 gF then T2.toBwen.conjCoord k (P.xtVec θ k - u k) else 0).abs) ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun _ : Fin P.p => T2.M_conj_t2 / (P.p : Rat)) := by
      unfold rangeSum; refine finSum_le fun k => ?_; split
      · rename_i hrg; exact hOneCoordUb k (u k) (huAbs k hrg.1 hrg.2)
      · rw [rat_abs_zero]; exact Rat.le_refl
    rw [rangeSum_const (Nat.le_of_lt hg0Lt1) hg1LeP] at hb; exact Rat.le_trans ha hb
  have herrDiv : err ≤ T2.M_conj_t2 / (2 * (P.p : Rat)) := by
    rw [rat_le_div_iff (r_mp (by decide : (0 : Rat) < 2) hpPos)]
    have h2 := r_ml hErrSmall (by decide : (0 : Rat) ≤ 2)
    rw [show 2 * (T2.M_conj_t2 / 2) = T2.M_conj_t2 from by
      rw [Rat.mul_comm, rat_div_mul_assoc]
      exact rat_mul_div_cancel_right (by decide : (2 : Rat) ≠ 0) _] at h2
    rwa [show err * (2 * (P.p : Rat)) = 2 * ((P.p : Rat) * err) by ac_rfl]
  have hBaseEq : d * (T2.M_conj_t2 / (P.p : Rat)) = (d / (P.p : Rat)) * T2.M_conj_t2 := by
    rw [rat_mul_div_assoc, rat_div_mul_assoc]
  have h1 : d * err ≤ d * (T2.M_conj_t2 / (2 * (P.p : Rat))) := r_ml herrDiv hdNN
  have h2 : d * (T2.M_conj_t2 / (P.p : Rat)) + d * err ≤
      3 * (d * (T2.M_conj_t2 / (P.p : Rat))) := by
    have hHalf : d * (T2.M_conj_t2 / (2 * (P.p : Rat))) =
        (1 / 2) * (d * (T2.M_conj_t2 / (P.p : Rat))) := by
      rw [rat_div_two_mul T2.M_conj_t2 (P.p : Rat) hpNe]; ac_rfl
    have hNN : 0 ≤ d * (T2.M_conj_t2 / (P.p : Rat)) := r_mn hdNN (r_div_nn hMconj0 hpPos)
    have hSum : d * (T2.M_conj_t2 / (P.p : Rat)) +
        (1 / 2) * (d * (T2.M_conj_t2 / (P.p : Rat))) ≤
        3 * (d * (T2.M_conj_t2 / (P.p : Rat))) := by
      have h12 : (1 : Rat) + 1 / 2 ≤ 3 :=
        Rat.le_trans (r_al rat_half_le_one) (by rw [rat_nadd 1 1 2 rfl]; decide)
      have hm := r_mr h12 hNN
      rwa [Rat.add_mul, Rat.one_mul] at hm
    exact Rat.le_trans (r_al (hHalf ▸ h1)) hSum
  have herrNN : 0 ≤ err := t2_err_conj_nonneg T2 hMwv0 hδwv0 hMconj0
  have hRes := rat_abs_le_of_range hrgAbs (r_mn hdNN herrNN) hh2Lo hh2Ub h2
  rwa [hBaseEq, ← Rat.mul_assoc] at hRes

private theorem t2_sgl_inact_fused_pre_abs {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) {θ : RVec P.n} {u : RVec P.p} {g0 jT h2T : BitVec 64}
    (hg0Eq : g0.toNat = P.g0 gF) (_hjGe : g0.toNat ≤ jT.toNat) (hjLe : jT.toNat ≤ P.g1 gF)
    (hgwLeMu : P.gWeight gF ≤ T2.M_u)
    (hThetaBd : ∀ i : Fin P.n, (θ i).abs ≤ T2.boxReg.M_rHat)
    (huBd : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < jT.toNat → (u k).abs ≤ P.gWeight gF)
    (hh2Lo : rangeSum g0.toNat jT.toNat (fun k =>
      T2.toBwen.conjCoord k (P.xtVec θ k - u k)) ≤ f64ValRat h2T)
    (hh2Ub : f64ValRat h2T ≤ rangeSum g0.toNat jT.toNat (fun k =>
      T2.toBwen.conjCoord k (P.xtVec θ k - u k)) +
      ((jT.toNat - g0.toNat : Nat) : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) :
    (∀ (k : Fin P.p) (uk : Rat), uk.abs ≤ P.gWeight gF →
      (T2.toBwen.conjCoord k (P.xtVec θ k - uk)).abs ≤ T2.M_conj_t2 / (P.p : Rat)) ∧
    (f64ValRat h2T).abs ≤ 2 * T2.M_conj_t2 := by
  have hg1LeP := P.g1_le_p gF
  have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
  have hpNe : (P.p : Rat) ≠ 0 := r_ne_of_pos hpPos
  obtain ⟨_, _, _, _, _, _, hMwv0, _, hδwv0, _, _, _, _, _, hMh10, _, hMconj0, _⟩ :=
    t2_pow2_bounds T2
  have hErrSmall := (t2_δconj_small T2).2
  have hOneCoordUb : ∀ (k : Fin P.p) (uk : Rat), uk.abs ≤ P.gWeight gF →
      (T2.toBwen.conjCoord k (P.xtVec θ k - uk)).abs ≤ T2.M_conj_t2 / (P.p : Rat) :=
      fun k uk huk => by
    have hvAbs := t2_xtVec_abs_le T2 hThetaBd k
    have hwAbs : (P.xtVec θ k - uk).abs ≤ T2.M_w_v := by
      unfold Tier2DualGapRegime.M_w_v
      exact Rat.le_trans r_abs_sub_le
        (Rat.le_trans (Rat.le_trans (r_ar hvAbs) (r_al (Rat.le_trans huk hgwLeMu)))
          (r_le_add_r (by decide : (0 : Rat) ≤ 1)))
    have hc := t2_conj_coord_abs_le T2 k hwAbs
    rw [rat_le_div_iff hpPos]; unfold Tier2DualGapRegime.M_conj_t2
    have h1 := r_mr (r_le_add_r (a := T2.R.M_β * (T2.M_w_v + T2.R.M_lam) +
      T2.R.M_ρ * ratSq T2.R.M_β) hMh10) (Rat.le_of_lt hpPos)
    have hcMul := r_mr hc (Rat.le_of_lt hpPos)
    rw [Rat.mul_comm (P.p : Rat)]
    exact Rat.le_trans (Rat.le_trans hcMul h1) (r_le_add_r (by decide : (0 : Rat) ≤ 1))
  refine ⟨hOneCoordUb, ?_⟩
  have hrgAbs : (rangeSum g0.toNat jT.toNat (fun k =>
      T2.toBwen.conjCoord k (P.xtVec θ k - u k))).abs ≤ T2.M_conj_t2 := by
    unfold rangeSum
    have ha := finSum_abs_le_l1 (fun k : Fin P.p =>
      if g0.toNat ≤ k.val ∧
        k.val < jT.toNat then T2.toBwen.conjCoord k (P.xtVec θ k - u k) else 0)
    unfold l1Norm at ha
    have hb : finSum (fun k : Fin P.p =>
        (if g0.toNat ≤ k.val ∧
          k.val < jT.toNat then T2.toBwen.conjCoord k (P.xtVec θ k - u k) else 0).abs) ≤
        finSum (fun _ : Fin P.p => T2.M_conj_t2 / (P.p : Rat)) := by
      refine finSum_le fun k => ?_; split
      · rename_i hrg; exact hOneCoordUb k (u k) (huBd k (hg0Eq ▸ hrg.1) hrg.2)
      · rw [rat_abs_zero]; exact r_div_nn hMconj0 hpPos
    rw [finSum_const, Rat.mul_comm, rat_div_mul_assoc, rat_mul_div_cancel_right hpNe] at hb
    exact Rat.le_trans ha hb
  have hszLeP : ((jT.toNat - g0.toNat : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hjLe hg1LeP))
  have herrNN : 0 ≤ T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 :=
    t2_err_conj_nonneg T2 hMwv0 hδwv0 hMconj0
  have h1 := r_mr hszLeP herrNN
  have hHalfLe : T2.M_conj_t2 / 2 ≤ T2.M_conj_t2 := by
    rw [rat_div_le_iff (by decide : (0 : Rat) < 2)]
    have hm := r_ml (by decide : (1 : Rat) ≤ 2) hMconj0; rwa [Rat.mul_one] at hm
  have hErrLeM := Rat.le_trans (Rat.le_trans h1 hErrSmall) hHalfLe
  rw [rat_abs_le_iff] at hrgAbs ⊢
  have hM2 : T2.M_conj_t2 ≤ 2 * T2.M_conj_t2 := by
    have hm := r_mr (by decide : (1 : Rat) ≤ 2) hMconj0; rwa [Rat.one_mul] at hm
  have hAdd2 : T2.M_conj_t2 + T2.M_conj_t2 = 2 * T2.M_conj_t2 := by
    rw [(rat_nadd 1 1 2 rfl).symm, Rat.add_mul, Rat.one_mul]
  exact ⟨Rat.le_trans (rat_neg_le_neg hM2) (Rat.le_trans hrgAbs.1 hh2Lo),
    Rat.le_trans hh2Ub (hAdd2 ▸ Rat.le_trans (r_ar hrgAbs.2) (r_al hErrLeM))⟩

private theorem t2_sgl_inact_fcmp_ge_neg {vm ln : BitVec 64}
    (hvmF : f64IsFinite vm = true) (hlnF : f64IsFinite ln = true)
    (hfc : fcmpLeaf .lt .d vm (ln ^^^ 0x8000000000000000#64) = false) :
    -f64ValRat ln ≤ f64ValRat vm := by
  have hnegF : f64IsFinite (ln ^^^ 0x8000000000000000#64) = true := by
    rw [f64IsFinite_fneg]; exact hlnF
  by_cases hlt : f64ValRat vm < -f64ValRat ln
  · exfalso
    have h1 := (fcmpLeaf_eq_rat_lt hvmF hnegF).mpr (by rw [f64ValRat_neg]; exact hlt)
    exact Bool.noConfusion (h1.symm.trans hfc)
  · exact rat_le_of_not_lt hlt

private theorem t2_sgl_inact_fcmp_le_pos {vm lp : BitVec 64}
    (hvmF : f64IsFinite vm = true) (hlpF : f64IsFinite lp = true)
    (hfc : fcmpLeaf .gt .d vm lp = false) :
    f64ValRat vm ≤ f64ValRat lp := by
  by_cases hgt : f64ValRat lp < f64ValRat vm
  · exfalso; exact Bool.noConfusion (((fcmpLeaf_eq_rat_gt hvmF hlpF).mpr hgt).symm.trans hfc)
  · exact rat_le_of_not_lt hgt

private theorem t2_sgl_inact_fcmp_lt_neg {vm ln : BitVec 64}
    (hvmF : f64IsFinite vm = true) (hlnF : f64IsFinite ln = true)
    (hfc : fcmpLeaf .lt .d vm (ln ^^^ 0x8000000000000000#64) = true) :
    f64ValRat vm < -f64ValRat ln := by
  have hnegF : f64IsFinite (ln ^^^ 0x8000000000000000#64) = true := by
    rw [f64IsFinite_fneg]; exact hlnF
  have h1 := (fcmpLeaf_eq_rat_lt hvmF hnegF).mp hfc
  rwa [f64ValRat_neg] at h1

private theorem t2_inact_sm_err_nn {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    0 ≤ T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64 := by
  obtain ⟨_, _, _, _, _, _, hMwv0, _, hδwv0, _, _, _, _, _, _, _, _, _⟩ := t2_pow2_bounds T2
  exact r_an (r_an hδwv0 (r_mn r_u64_nn (r_an hMwv0 T2.R.hMlam))) r_eta_nn

private theorem t2_case5b_fused_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi tauHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct}
    {R : Mem 64 → Prop} {J5b : Cont [i64, f64]} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairT2CompSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPGenCompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64) (hthetaL : thetaWs.length = P.n)
    (hβNear : normSq (vecSub (fun c => f64ValRat (betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4)
    (hThetaBd : ∀ i : Fin P.n,
      f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
      (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ T2.boxReg.M_rHat ∧
      (f64ValRat (thetaWs.getD i.val 0#64) - P.res (fun c =>
        f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤ T2.R.δ_r0)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF) (hs0 : T2.sStar gF = 0)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hCtx : T2NormCtx T2 (fun i => f64ValRat (thetaWs.getD i.val 0#64)) tauHi etaN inv1mcHi ctHi)
    (hPresL : OutPres out0 outL)
    (hfL : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml)
    (hQ : BoxP (∀ (r : BitVec 64) (outF : BwenCertOutStruct) (mF : Mem 64),
      OutPres out0 outF →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outF R mF →
      f64IsFinite r = true →
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      P.BlockConjBound gF (P.xtVec θ) (f64ValRat r) →
      (f64ValRat r).abs ≤ 3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 →
      P.blockPen gF T2.βstar (T2.sStar gF) + f64ValRat r -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
        T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) *
          (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
            T2.E_coord_dual_fp) +
        T2.E_blk_dual_fp →
      Q (r, ()) mF)) :
    wp Γ Q X
      (t2Case5bFusedSub probPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi
        (J5b, ()) 0x3FF0000000000000#64) ml := by
  let _ := hbetaNe
  unfold t2Case5bFusedSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgwLeMu : P.gWeight gF ≤ T2.M_u := by
    unfold Tier2DualGapRegime.M_u
    have hnn1 : 0 ≤ (P.p : Rat) * T2.R.M_w * T2.R.M_β := by
      rw [Rat.mul_assoc]; exact r_mn Rat.natCast_nonneg (r_mn T2.R.hMw T2.R.hMβ)
    have hA := Rat.le_trans (T2.R.hgwHi gF)
      (Rat.le_trans (r_le_add_l hnn1)
        (Rat.le_trans (r_le_add_r T2.boxReg.M_dual_v_nonneg)
          (r_le_add_r (by decide : (0 : Rat) ≤ 1))))
    have h2 := r_mr (by decide : (1 : Rat) ≤ 2) (Rat.le_of_lt hgwPos)
    rw [Rat.one_mul] at h2
    exact Rat.le_trans h2 (r_ml hA (by decide : (0 : Rat) ≤ 2))
  have hgw950 : P.gWeight gF ≤ pow2Z 950 :=
    Rat.le_trans (Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1)
      (pow2Z_le_of_le (by decide))
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64, f64, f64])
    (fun (jT, usqT, h2T, ()) ml2 =>
      g0.toNat ≤ jT.toNat ∧ jT.toNat ≤ g1.toNat ∧
      f64IsFinite usqT = true ∧ 0 ≤ f64ValRat usqT ∧ f64IsFinite h2T = true ∧
      ∃ out2, OutPres out0 out2 ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out2 R ml2 ∧
        ∃ u c : RVec P.p,
          (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < jT.toNat →
            (u k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)).abs ≤
              T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64 ∧
            (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k - u k)).abs ≤
              2 * T2.δ_w_v + 4 * u64 * (T2.M_w_v + T2.R.M_lam) + 4 * eta64 ∧
            (u k).abs ≤ P.gWeight gF) ∧
          rangeSum (P.g0 gF) jT.toNat (fun k => ratSq (u k)) ≤ f64ValRat usqT ∧
          f64ValRat usqT ≤ ratPow (1 + 4 * u64) (jT.toNat - P.g0 gF + 1) *
              rangeSum (P.g0 gF) jT.toNat (fun k => ratSq (u k)) +
            16 * ((jT.toNat - P.g0 gF : Nat) : Rat) * eta64 ∧
          (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < jT.toNat →
            ∀ z, loSat (P.lo k) z → hiSat (P.hi k) z →
              (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
          rangeSum g0.toNat jT.toNat c ≤ f64ValRat h2T ∧
          rangeSum g0.toNat jT.toNat (fun k =>
            T2.toBwen.conjCoord k (P.xtVec θ k - u k)) ≤ f64ValRat h2T ∧
          f64ValRat h2T ≤ rangeSum g0.toNat jT.toNat (fun k =>
            T2.toBwen.conjCoord k (P.xtVec θ k - u k)) +
            ((jT.toNat - g0.toNat : Nat) : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 +
              4 * eta64))
    (fun (jT, _, _, ()) => g1.toNat - jT.toNat)
    (fun Jt hJt => by
      fsteps_straight
      refine hJt (g0, 0#64, 0#64, ()) ml ⟨Nat.le_refl _, hg01, f64IsFinite_zero,
        by rw [f64ValRat_zero]; exact Rat.le_refl, f64IsFinite_zero,
        outL, hPresL, hfL, fun _ => 0, fun _ => 0,
        fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 (hg0Eq ▸ h2)),
        by rw [hg0Eq, rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl,
        by rw [hg0Eq, rangeSum_empty, Nat.sub_self, f64ValRat_zero,
             show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.mul_zero, Rat.zero_mul,
             Rat.add_zero]; exact Rat.le_refl,
        fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2),
        by rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl,
        by rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl,
        by rw [rangeSum_empty, Nat.sub_self, f64ValRat_zero,
             show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl⟩)
    (fun Jt (jT, usqT, h2T, ()) ml2 hinvT ihT => ?_)
  clear hfL
  rcases hinvT with ⟨hjGe, hjLe, husqF, husqNN, hh2F, out2, hPres2, hf2, u, c, huProps, husqLo,
    husqUb, hcBd, hcSum, hh2Lo, hh2Ub⟩
  obtain ⟨hOneCoordUb, hH2Abs⟩ := t2_sgl_inact_fused_pre_abs T2 gF hg0Eq hjGe (hg1Eq ▸ hjLe)
    hgwLeMu (fun i => (hThetaBd i).2.1) (fun k h0 h1 => (huProps k h0 h1).2.2) hh2Lo hh2Ub
  fsteps_straight
  refine wp_jnz_ult (fun hjLt => ?_) (fun hjGe1 => ?_)
  · have hjp : jT.toNat < P.p := Nat.lt_of_lt_of_le (hg1Eq ▸ hjLt) hg1LeP
    have hjGe' : P.g0 gF ≤ jT.toNat := hg0Eq ▸ hjGe
    have hjLt' : jT.toNat < P.g1 gF := hg1Eq ▸ hjLt
    let kF : Fin P.p := ⟨jT.toNat, hjp⟩
    have hjLp : jT.toNat < pb.lpWs.length := hlpL.symm ▸ hjp
    have hjLn : jT.toNat < pb.lnWs.length := hlnL.symm ▸ hjp
    fsteps_straight
    refine wp_join0 (fun _ => False) (fun _ _ hF => False.elim hF) fun _ _ => ?_
    fsteps_straight
    refine wp_grp_ld_prob 3 ps.pX hf2 rfl (by decide) rfl ?_
    fsteps_straight
    refine t2_iv_dot_and_norm_grp_wp T2 hDotNorm rfl hPres2 hf2 hVal hjp hthetaL
      (fun i => ⟨(hThetaBd i).1, (hThetaBd i).2.1⟩)
      fun out0' m0' hPres0' hf0' hsF ha2F ha2NN hS hX => ?_
    fsteps_straight; refine wp_jnz_t rfl ?_; fsteps_straight
    refine t2_iv_norm_enclose_grp_wp T2 hEncPair hjp rfl hPres0' hf0'
      (fun i => (hThetaBd i).2.1) hCtx hsF ha2F ha2NN hS hX
      fun out3 m3 hPres3 hf3 hloF hhiF hloLe hhiGe hWidth => ?_
    clear hf2
    fsteps_straight; refine wp_jnz_t rfl ?_; fsteps_straight
    refine wp_grp_ld_out_f64 4 out3.tmp_lo hf3 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_grp_ld_out_f64 5 out3.tmp_hi hf3 rfl (by decide) rfl ?_
    fsteps_straight
    rename_i vSum hRelA hRelM; revert r hRelM; intro vm hRelM
    have hVm := t2_vmid_err T2 hloF hhiF (t2_xtVec_abs_le T2 (fun i =>
      (hThetaBd i).2.1) kF) hloLe hhiGe hWidth
    have hCk := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 kF
    have hlpW : f64IsFinite (pb.lpWs.getD kF.val 0#64) = true ∧
      f64ValRat (pb.lpWs.getD kF.val 0#64) = P.lamPos kF := ⟨hCk.1, hCk.2.1⟩
    have hlnW : f64IsFinite (pb.lnWs.getD kF.val 0#64) = true ∧
      f64ValRat (pb.lnWs.getD kF.val 0#64) = P.lamNeg kF := ⟨hCk.2.2.1, hCk.2.2.2.1⟩
    have hAddEq := floatResultRel_add_eq_f64Add hloF hhiF hRelA
    rw [hAddEq] at hRelM
    have hVmEq := floatResultRel_mul_eq_f64Mul f64IsFinite_half hVm.1 hRelM
    have hglp : pb.lpWs[jT.toNat]'hjLp = pb.lpWs.getD jT.toNat 0#64 :=
      getElem_eq_getD pb.lpWs 0#64 hjLp rfl
    have hgln : pb.lnWs[jT.toNat]'hjLn = pb.lnWs.getD jT.toNat 0#64 :=
      getElem_eq_getD pb.lnWs 0#64 hjLn rfl
    refine wp_join_same (ts := [f64])
      (fun (sm, ()) =>
        f64IsFinite sm = true ∧
        (f64ValRat sm - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (P.xtVec θ kF)).abs ≤
          T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64 ∧
        (ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (P.xtVec θ kF - f64ValRat sm)).abs ≤
          2 * T2.δ_w_v + 4 * u64 * (T2.M_w_v + T2.R.M_lam) + 4 * eta64)
      (fun _ (sm, ()) ⟨hsmF, hsmErr, hsmRes⟩ => ?_)
      (fun Jsm hJsm => ?_)
    · dsimp only [Blocks.get]
      let u' : RVec P.p := fun k =>
        if k.val < jT.toNat then u k
        else if k.val = jT.toNat then f64ValRat sm
        else ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)
      have hu'Err : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
          (u' k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)).abs ≤
            T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64 := fun k hk0 _ => by
        dsimp only [u']; split
        · rename_i hlt; exact (huProps k hk0 hlt).1
        · split
          · rename_i heq; have hkEq : k = kF := Fin.ext heq; rw [hkEq]; exact hsmErr
          · rw [rat_sub_self, rat_abs_zero]; exact t2_inact_sm_err_nn T2
      have hNormU' := t2_sgl_inact_sm_norm_le_gw T2 gF hKindSgl hgwPos hs0 hβNear
        (fun i => (hThetaBd i).2.2) hIdentFp hu'Err
      have hsmAbsGw : (f64ValRat sm).abs ≤ P.gWeight gF := by
        have h := hNormU'.2.1 kF hjGe' hjLt'
        dsimp only [u', kF] at h; simp only [Nat.lt_irrefl, ↓reduceIte] at h; exact h
      have hMul1 := f64Mul_one_valRat hsmF (Rat.le_trans hsmAbsGw hgw950)
      have huCongr : rangeSum (P.g0 gF) jT.toNat (fun k => ratSq (u' k)) =
          rangeSum (P.g0 gF) jT.toNat (fun k => ratSq (u k)) :=
        rangeSum_congr fun k _ hk => by dsimp only [u']; simp only [hk, ↓reduceIte]
      have hSqStep := t2_sgl_inact_sq_step T2 gF hgwPos (j := jT.toNat) hjGe' hjLt' hNormU'.2.1
        (smBit := f64Mul 0x3FF0000000000000#64 sm)
        (by rw [hMul1.2]; dsimp only [u']; simp only [Nat.lt_irrefl, ↓reduceIte])
        husqNN (huCongr ▸ husqLo) (huCongr ▸ husqUb)
      have hWSub := t2_w_sub_step T2 (t2_xtVec_abs_le T2 (fun i => (hThetaBd i).2.1) kF)
        hloLe hhiGe hWidth hMul1.2 (Rat.le_trans hsmAbsGw hgwLeMu)
      fsteps_straight
      rename_i hRelMul; revert r hRelMul; intro uj hRelMul
      have hujEq : uj = f64Mul 0x3FF0000000000000#64 sm :=
        floatResultRel_mul_eq_f64Mul f64IsFinite_one hsmF hRelMul
      rw [hujEq]
      refine head_wp_call (vs :=
          (f64Mul 0x3FF0000000000000#64 sm, f64Mul 0x3FF0000000000000#64 sm, ())) rfl
        (hMulHi (f64Mul 0x3FF0000000000000#64 sm, f64Mul 0x3FF0000000000000#64 sm, ()) m3 _ X
          ⟨hMul1.1, hMul1.1, hSqStep.1, fun sqj hsqjF hsqjGe hsqjLe => ?_⟩)
      obtain ⟨hsum950, hSqStep2⟩ := hSqStep.2 sqj hsqjGe hsqjLe
      fsteps_straight
      refine head_wp_call (vs := (usqT, sqj, ())) rfl
        (hAddHi (usqT, sqj, ()) m3 _ X ⟨husqF, hsqjF, hsum950,
          fun usqT' husqF' husqGe' husqLe' => ?_⟩)
      obtain ⟨husqNN', husqLo', husqUb'⟩ := hSqStep2 usqT' husqGe' husqLe'
      fsteps_straight
      refine wp_grp_ld_out_f64 4 out3.tmp_lo hf3 rfl (by decide) rfl ?_
      fsteps_straight
      refine head_wp_call (vs := (out3.tmp_lo, f64Mul 0x3FF0000000000000#64 sm, ())) rfl
        (hSubLo (out3.tmp_lo, f64Mul 0x3FF0000000000000#64 sm, ()) m3 _ X
          ⟨hloF, hMul1.1, hWSub.2.1, fun wLo hwLoF hwLoLo hwLoLe => ?_⟩)
      fsteps_straight
      refine wp_grp_ld_out_f64 5 out3.tmp_hi hf3 rfl (by decide) rfl ?_
      fsteps_straight
      refine head_wp_call (vs := (out3.tmp_hi, f64Mul 0x3FF0000000000000#64 sm, ())) rfl
        (hSubHi (out3.tmp_hi, f64Mul 0x3FF0000000000000#64 sm, ()) m3 _ X
          ⟨hhiF, hMul1.1, hWSub.2.2.1, fun wHi hwHiF hwHiGe hwHiUb => ?_⟩)
      obtain ⟨hwLoBr, hwHiBr, hwWidth⟩ := hWSub.2.2.2 wLo wHi hwLoLo hwLoLe hwHiGe hwHiUb
      fsteps_straight
      refine t2_coord_conj_gen_grp_wp T2 hCoord rfl hf3 hVal hjp hwLoF hwHiF
        (P.xtVec θ kF - f64ValRat sm) hWSub.1 hwLoBr hwHiBr hwWidth
        fun cj hcjF hcjSnd hcjLo hcjUb => ?_
      have hAcc := t2_conj_acc_step T2 (j := kF) (w := P.xtVec θ kF - f64ValRat sm)
        hWSub.1 hH2Abs hcjLo hcjUb
      fsteps_straight
      refine head_wp_call (vs := (h2T, cj, ())) rfl
        (hAddHi (h2T, cj, ()) m3 _ X ⟨hh2F, hcjF, hAcc.1,
          fun h2T' hh2F' hAddGe hAddLe => ?_⟩)
      obtain ⟨hh2Lo', hh2Ub'⟩ := hAcc.2 h2T' hAddGe hAddLe
      fsteps_straight
      have hj1 : (jT + 1#64).toNat = jT.toNat + 1 := bv64_add1_max hjp P.hp.2
      have hdec : g1.toNat - (jT + 1#64).toNat < g1.toNat - jT.toNat := by
        rw [hj1]; exact Nat.sub_succ_lt_self g1.toNat jT.toNat hjLt
      let c' : RVec P.p := fun k => if k.val = jT.toNat then f64ValRat cj else c k
      have hstepConj := rangeSum_step hjGe hjp (fun k =>
        T2.toBwen.conjCoord k (P.xtVec θ k - u' k))
      have hcongrPrev : rangeSum g0.toNat jT.toNat (fun k =>
          T2.toBwen.conjCoord k (P.xtVec θ k - u' k)) =
          rangeSum g0.toNat jT.toNat (fun k => T2.toBwen.conjCoord k (P.xtVec θ k - u k)) :=
        rangeSum_congr fun k _ hk => by dsimp only [u']; simp only [hk, ↓reduceIte]
      have hsub : ((jT.toNat + 1 - g0.toNat : Nat) : Rat) =
          ((jT.toNat - g0.toNat : Nat) : Rat) + 1 := by
        rw [Nat.sub_add_comm hjGe, Rat.natCast_add]; rfl
      refine ihT (jT + 1#64, usqT', h2T', ()) m3 hdec
        ⟨hj1.symm ▸ Nat.le_trans hjGe (Nat.le_succ _), hj1.symm ▸ hjLt, husqF', husqNN', hh2F',
          out3, hPres3, hf3, u', c', ?_, hj1.symm ▸ husqLo', hj1.symm ▸ husqUb',
          ?_, ?_, ?_, ?_⟩
      · intro k hk0 hk1; rw [hj1] at hk1
        by_cases hlt : k.val < jT.toNat
        · dsimp only [u']; simp only [hlt, ↓reduceIte]; exact huProps k hk0 hlt
        · have heq : k.val = jT.toNat :=
            Nat.le_antisymm (Nat.lt_succ_iff.mp hk1) (Nat.le_of_not_lt hlt)
          have hkEq : k = kF := Fin.ext heq; rw [hkEq]
          dsimp only [u', kF]; simp only [Nat.lt_irrefl, ↓reduceIte]
          exact ⟨hsmErr, hsmRes, hsmAbsGw⟩
      · intro k hk0 hk1 z hloZ hhiZ; rw [hj1] at hk1
        by_cases hlt : k.val < jT.toNat
        · have hne : k.val ≠ jT.toNat := Nat.ne_of_lt hlt
          dsimp only [u', c']; simp only [hlt, hne, ↓reduceIte]
          exact hcBd k hk0 hlt z hloZ hhiZ
        · have heq : k.val = jT.toNat :=
            Nat.le_antisymm (Nat.lt_succ_iff.mp hk1) (Nat.le_of_not_lt hlt)
          have hkEq : k = kF := Fin.ext heq; rw [hkEq] at hloZ hhiZ ⊢
          dsimp only [u', c', kF]; simp only [Nat.lt_irrefl, ↓reduceIte]
          exact hcjSnd (P.xtVec θ kF - f64ValRat sm) z hwLoBr hwHiBr hloZ hhiZ
      · rw [hj1, rangeSum_step hjGe hjp]
        have hcPrev : rangeSum g0.toNat jT.toNat c' = rangeSum g0.toNat jT.toNat c :=
          rangeSum_congr fun k _ hk => by
            have hne : k.val ≠ jT.toNat := Nat.ne_of_lt hk
            dsimp only [c']; simp only [hne, ↓reduceIte]
        rw [hcPrev]; dsimp only [c']; simp only [↓reduceIte]
        exact Rat.le_trans (r_ar hcSum) hAddGe
      · rw [hj1, hstepConj, hcongrPrev]; dsimp only [u']; simp only [Nat.lt_irrefl, ↓reduceIte]
        exact Rat.le_trans (Rat.le_trans (r_ar hh2Lo) (r_al hcjLo)) hh2Lo'
      · rw [hj1, hstepConj, hcongrPrev]; dsimp only [u']; simp only [Nat.lt_irrefl, ↓reduceIte]
        let err := T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64
        rw [hsub, Rat.add_mul, Rat.one_mul]
        have hUb' : f64ValRat h2T' ≤ f64ValRat h2T +
            (T2.toBwen.conjCoord kF (P.xtVec θ kF - f64ValRat sm) + err) := by
          dsimp only [err]
          rwa [show f64ValRat h2T + T2.toBwen.conjCoord kF (P.xtVec θ kF - f64ValRat sm) +
              T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 =
              f64ValRat h2T + (T2.toBwen.conjCoord kF (P.xtVec θ kF - f64ValRat sm) +
                (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) by ac_rfl] at hh2Ub'
        have hAdd := r_ar (c := T2.toBwen.conjCoord kF (P.xtVec θ kF - f64ValRat sm) + err) hh2Ub
        refine Rat.le_trans hUb' ?_
        rwa [show (rangeSum g0.toNat jT.toNat (fun k =>
              T2.toBwen.conjCoord k (P.xtVec θ k - u k)) +
              ((jT.toNat - g0.toNat : Nat) : Rat) * err) +
              (T2.toBwen.conjCoord kF (P.xtVec θ kF - f64ValRat sm) + err) =
            rangeSum g0.toNat jT.toNat (fun k =>
              T2.toBwen.conjCoord k (P.xtVec θ k - u k)) +
              T2.toBwen.conjCoord kF (P.xtVec θ kF - f64ValRat sm) +
              (((jT.toNat - g0.toNat : Nat) : Rat) * err + err) by ac_rfl] at hAdd
    · -- `sm = (vm > lp) ? (vm - lp) : ((vm < -ln) ? (vm + ln) : 0.0)`
      fsteps_straight
      refine wp_grp_ld_prob 5 ps.pLamPos hf3 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_grp_ld_lp jT hf3 rfl hjLp ?_
      fsteps_straight
      refine wp_jnz_split (fun hcGt => ?_) (fun hcLe => ?_)
      · fsteps_straight
        refine wp_grp_ld_prob 5 ps.pLamPos hf3 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_grp_ld_lp jT hf3 rfl hjLp ?_
        fsteps_straight
        rename_i hRelS; revert r hRelS; intro smSub hRelS
        rw [hVmEq, hglp] at hRelS hcGt
        have hSubEq := floatResultRel_sub_eq_f64Sub hVm.2.1 hlpW.1 hRelS
        have hgt := (fcmpLeaf_eq_rat_gt hVm.2.1 hlpW.1).mp hcGt
        exact hJsm (smSub, ()) (hSubEq ▸ t2_sgl_inact_sm_step T2 kF hVm.2.1 hVm.2.2.2 hVm.2.2.1
          hlpW.1 hlpW.2 hlnW.1 hlnW.2 (Or.inl ⟨hgt, rfl⟩))
      · refine wp_join_same (ts := [f64])
          (fun (sm, ()) =>
            f64IsFinite sm = true ∧
            (f64ValRat sm - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (P.xtVec θ kF)).abs ≤
              T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64 ∧
            (ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (P.xtVec θ kF - f64ValRat sm)).abs ≤
              2 * T2.δ_w_v + 4 * u64 * (T2.M_w_v + T2.R.M_lam) + 4 * eta64)
          (fun _ (sm, ()) h => by fsteps_straight; exact hJsm (sm, ()) h)
          (fun _ hJsm2 => ?_)
        fsteps_straight
        refine wp_grp_ld_prob 6 ps.pLamNeg hf3 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_grp_ld_ln jT hf3 rfl hjLn ?_
        fsteps_straight
        refine wp_jnz_split (fun hcLt => ?_) (fun hcGe => ?_)
        · fsteps_straight
          refine wp_grp_ld_prob 6 ps.pLamNeg hf3 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_grp_ld_ln jT hf3 rfl hjLn ?_
          fsteps_straight
          rename_i hRelAd; revert r hRelAd; intro smAdd hRelAd
          rw [hVmEq, hglp] at hcLe; rw [hVmEq, hgln] at hRelAd hcLt
          have hAdEq := floatResultRel_add_eq_f64Add hVm.2.1 hlnW.1 hRelAd
          have hle := t2_sgl_inact_fcmp_le_pos hVm.2.1 hlpW.1 hcLe
          have hlt := t2_sgl_inact_fcmp_lt_neg hVm.2.1 hlnW.1 hcLt
          exact hJsm2 (smAdd, ()) (hAdEq ▸ t2_sgl_inact_sm_step T2 kF hVm.2.1 hVm.2.2.2 hVm.2.2.1
            hlpW.1 hlpW.2 hlnW.1 hlnW.2 (Or.inr (Or.inl ⟨hle, hlt, rfl⟩)))
        · fsteps_straight
          rw [hVmEq, hglp] at hcLe; rw [hVmEq, hgln] at hcGe
          have hle := t2_sgl_inact_fcmp_le_pos hVm.2.1 hlpW.1 hcLe
          have hge := t2_sgl_inact_fcmp_ge_neg hVm.2.1 hlnW.1 hcGe
          exact hJsm2 (0#64, ()) (t2_sgl_inact_sm_step T2 kF hVm.2.1 hVm.2.2.2 hVm.2.2.1
            hlpW.1 hlpW.2 hlnW.1 hlnW.2 (Or.inr (Or.inr ⟨hge, hle, rfl⟩)))
  · -- Exit fused loop (`jT = g1`): `unorm_chk = f64_sqrt_hi(usq_chk) ≤ gw` → return `h2_try`!
    have hjEq : jT.toNat = P.g1 gF := (Nat.le_antisymm hjLe hjGe1).trans hg1Eq
    rw [hjEq] at huProps husqLo husqUb hcBd hcSum hh2Lo hh2Ub
    rw [hg0Eq] at hcBd hcSum hh2Lo hh2Ub
    have hNorm := t2_sgl_inact_sm_norm_le_gw T2 gF hKindSgl hgwPos hs0 hβNear
      (fun i => (hThetaBd i).2.2) hIdentFp (fun k h0 h1 => (huProps k h0 h1).1)
    have hpowLe := t2_sgl_inact_pow_le (P := P) (P.g1 gF - P.g0 gF + 1)
      (Nat.add_le_add_right (Nat.le_trans (Nat.sub_le _ _) hg1LeP) 1)
    have husqUb' := t2_inact_usq_ub_of_pow gF hg1LeP hpowLe husqUb
    have hsq900 := (hNorm.2.2 (f64ValRat usqT) 0 husqNN husqUb'
      (fun B hB _ => t2_inact_sq900_aux B hB)).1
    fsteps_straight
    refine head_wp_call (vs := (usqT, ())) rfl
      (hSqrtHi (usqT, ()) ml2 _ X ⟨husqF, husqNN, hsq900, fun unormChk hunF hunNN hunSq hunUb =>
        ?_⟩)
    have hunLeGw : f64ValRat unormChk ≤ P.gWeight gF :=
      (hNorm.2.2 (f64ValRat usqT) (f64ValRat unormChk) husqNN husqUb' hunUb).2
    have hunCmp : fcmpLeaf .le .d unormChk gw = true :=
      (fcmpLeaf_eq_rat_le hunF hgwF).mpr (hgwV.symm ▸ hunLeGw)
    fsteps_straight
    refine wp_jnz_t (expMask_bne_true hunF) ?_; fsteps_straight
    refine wp_jnz_t hunCmp ?_; fsteps_straight
    refine wp_join_same (ts := [f64]) (fun (r, ()) => r = h2T)
      (fun _ (r, ()) hr => by
        rw [hr]; fsteps_straight
        have hBlkSnd : P.BlockConjBound gF (P.xtVec θ) (f64ValRat h2T) := by
          have huNorm : rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (u k)) ≤
              ratSq (P.gWeight gF) :=
            Rat.le_trans husqLo (Rat.le_trans hunSq (ratSq_le_of_le_nonneg hunNN hunLeGw))
          exact groupSgl_infconv_blockConj P gF (P.xtVec θ) u c hKindSgl huNorm hcBd hcSum
        have hH2AbsExit : (f64ValRat h2T).abs ≤
            3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 :=
          t2_sgl_inact_fused_abs_exit T2 gF hOneCoordUb
            (fun k h0 h1 => (huProps k h0 h1).2.2) hh2Lo hh2Ub
        exact hQ.unbox h2T out2 ml2 hPres2 hf2 hh2F hBlkSnd hH2AbsExit
          (t2_sgl_inact_fused_gap T2 gF hKindSgl hgwPos hs0
            (fun k h0 h1 => (huProps k h0 h1).2.1) hh2Ub))
      (fun Jr hJr => by
        fsteps_straight; refine wp_jnz_t (expMask_bne_true hh2F) ?_
        fsteps_straight; exact hJr (h2T, ()) rfl)

/-! ## 3. Case 5b Entry WP (`t2_case5b_sgl_wp`, `<= std3`) -/

/-- Inactive `GROUP_SGL` (`T2.sStar gF = 0`, `bnorm2 == 0`) completeness (`<= std3`,
zero `maxHeartbeats` overrides). -/
public theorem t2_case5b_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi bnorm2 tauHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {J5 : Cont [i64, f64]} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairT2CompSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPGenCompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64) (hthetaL : thetaWs.length = P.n)
    (hβNear : normSq (vecSub (fun c => f64ValRat (betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4)
    (hThetaBd : ∀ i : Fin P.n,
      f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
      (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ T2.boxReg.M_rHat ∧
      (f64ValRat (thetaWs.getD i.val 0#64) - P.res (fun c =>
        f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤ T2.R.δ_r0)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF) (hs0 : T2.sStar gF = 0)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hF : fcmpLeaf .gt .d bnorm2 0#64 = false)
    (hCtx : T2NormCtx T2 (fun i => f64ValRat (thetaWs.getD i.val 0#64)) tauHi etaN inv1mcHi ctHi)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQ : ∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      f64IsFinite r = true →
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      P.BlockConjBound gF (P.xtVec θ) (f64ValRat r) →
      (f64ValRat r).abs ≤ 3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 →
      P.blockPen gF T2.βstar (T2.sStar gF) + f64ValRat r -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
        T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) *
          (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
            T2.E_coord_dual_fp) +
        T2.E_blk_dual_fp →
      Q (r, ()) ml)
    (hJ5 : ∀ (xs : Tup Val [i64, f64]) (mJ : Mem 64),
      T2Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P T2 gF
        betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) xs.2.1 mJ →
      J5 xs mJ) :
    wp Γ Q X
      (t2Case5bSglSub probPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi (J5, ())) mem := by
  unfold t2Case5bSglSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQBox : BoxP _ := ⟨hQ⟩; clear hQ
  have hJ5Box : BoxP _ := ⟨hJ5⟩; clear hJ5
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64, f64])
    (fun (jS, smSq, ()) ml =>
      g0.toNat ≤ jS.toNat ∧ jS.toNat ≤ g1.toNat ∧
      f64IsFinite smSq = true ∧ 0 ≤ f64ValRat smSq ∧
      ∃ outL, OutPres out0 outL ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        ∃ sm : RVec P.p,
          (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < jS.toNat →
            (sm k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)).abs ≤
              T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64) ∧
          rangeSum (P.g0 gF) jS.toNat (fun k => ratSq (sm k)) ≤ f64ValRat smSq ∧
          f64ValRat smSq ≤ ratPow (1 + 4 * u64) (jS.toNat - P.g0 gF + 1) *
              rangeSum (P.g0 gF) jS.toNat (fun k => ratSq (sm k)) +
            16 * ((jS.toNat - P.g0 gF : Nat) : Rat) * eta64)
    (fun (jS, _, ()) => g1.toNat - jS.toNat)
    (fun Js hJs => by
      fsteps_straight
      refine hJs (g0, 0#64, ()) mem ⟨Nat.le_refl _, hg01, f64IsFinite_zero,
        by rw [f64ValRat_zero]; exact Rat.le_refl,
        out0, hPres0, hf0, fun _ => 0,
        fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 (hg0Eq ▸ h2)),
        by rw [hg0Eq, rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl,
        by rw [hg0Eq, rangeSum_empty, Nat.sub_self, f64ValRat_zero,
             show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.mul_zero, Rat.zero_mul,
             Rat.add_zero]; exact Rat.le_refl⟩)
    (fun Js (jS, smSq, ()) ml hinvS ihS => ?_)
  clear hf0
  rcases hinvS with ⟨hjGe, hjSLe, hsmSqF, hsmSqNN, outL, hPresL, hfL, smV, hsmProps, hsmLo, hsmUb⟩
  fsteps_straight
  refine wp_jnz_ult (fun hjLt => ?_) (fun hjGe1 => ?_)
  · have hjp : jS.toNat < P.p := Nat.lt_of_lt_of_le (hg1Eq ▸ hjLt) hg1LeP
    have hjGe' : P.g0 gF ≤ jS.toNat := hg0Eq ▸ hjGe
    have hjLt' : jS.toNat < P.g1 gF := hg1Eq ▸ hjLt
    let kF : Fin P.p := ⟨jS.toNat, hjp⟩
    have hjLp : jS.toNat < pb.lpWs.length := hlpL.symm ▸ hjp
    have hjLn : jS.toNat < pb.lnWs.length := hlnL.symm ▸ hjp
    fsteps_straight
    refine wp_join0 (fun _ => False) (fun _ _ hF => False.elim hF) fun _ _ => ?_
    fsteps_straight
    refine wp_grp_ld_prob 3 ps.pX hfL rfl (by decide) rfl ?_
    fsteps_straight
    refine t2_iv_dot_and_norm_grp_wp T2 hDotNorm rfl hPresL hfL hVal hjp hthetaL
      (fun i => ⟨(hThetaBd i).1, (hThetaBd i).2.1⟩)
      fun out0' m0' hPres0' hf0' hsF ha2F ha2NN hS hX => ?_
    fsteps_straight; refine wp_jnz_t rfl ?_; fsteps_straight
    refine t2_iv_norm_enclose_grp_wp T2 hEncPair hjp rfl hPres0' hf0'
      (fun i => (hThetaBd i).2.1) hCtx hsF ha2F ha2NN hS hX
      fun out1 m1 hPres1 hf1 hloF hhiF hloLe hhiGe hWidth => ?_
    clear hfL
    fsteps_straight; refine wp_jnz_t rfl ?_; fsteps_straight
    refine wp_grp_ld_out_f64 4 out1.tmp_lo hf1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_grp_ld_out_f64 5 out1.tmp_hi hf1 rfl (by decide) rfl ?_
    fsteps_straight
    rename_i vSum hRelA hRelM; revert r hRelM; intro vm hRelM
    have hVm := t2_vmid_err T2 hloF hhiF (t2_xtVec_abs_le T2 (fun i =>
      (hThetaBd i).2.1) kF) hloLe hhiGe hWidth
    have hCk := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 kF
    have hlpW : f64IsFinite (pb.lpWs.getD kF.val 0#64) = true ∧
      f64ValRat (pb.lpWs.getD kF.val 0#64) = P.lamPos kF := ⟨hCk.1, hCk.2.1⟩
    have hlnW : f64IsFinite (pb.lnWs.getD kF.val 0#64) = true ∧
      f64ValRat (pb.lnWs.getD kF.val 0#64) = P.lamNeg kF := ⟨hCk.2.2.1, hCk.2.2.2.1⟩
    have hAddEq := floatResultRel_add_eq_f64Add hloF hhiF hRelA
    rw [hAddEq] at hRelM
    have hVmEq := floatResultRel_mul_eq_f64Mul f64IsFinite_half hVm.1 hRelM
    have hglp : pb.lpWs[jS.toNat]'hjLp = pb.lpWs.getD jS.toNat 0#64 :=
      getElem_eq_getD pb.lpWs 0#64 hjLp rfl
    have hgln : pb.lnWs[jS.toNat]'hjLn = pb.lnWs.getD jS.toNat 0#64 :=
      getElem_eq_getD pb.lnWs 0#64 hjLn rfl
    refine wp_join_same (ts := [f64])
      (fun (sm, ()) =>
        f64IsFinite sm = true ∧
        (f64ValRat sm - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (P.xtVec θ kF)).abs ≤
          T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64)
      (fun _ (sm, ()) ⟨hsmF, hsmErr⟩ => ?_)
      (fun Jsm hJsm => ?_)
    · dsimp only [Blocks.get]
      let sm' : RVec P.p := fun k =>
        if k.val < jS.toNat then smV k
        else if k.val = jS.toNat then f64ValRat sm
        else ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)
      have hsm'Err : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
          (sm' k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)).abs ≤
            T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64 := fun k hk0 _ => by
        dsimp only [sm']; split
        · rename_i hlt; exact hsmProps k hk0 hlt
        · split
          · rename_i heq; have hkEq : k = kF := Fin.ext heq; rw [hkEq]; exact hsmErr
          · rw [rat_sub_self, rat_abs_zero]; exact t2_inact_sm_err_nn T2
      have hNorm' := t2_sgl_inact_sm_norm_le_gw T2 gF hKindSgl hgwPos hs0 hβNear
        (fun i => (hThetaBd i).2.2) hIdentFp hsm'Err
      have hsmCongr : rangeSum (P.g0 gF) jS.toNat (fun k => ratSq (sm' k)) =
          rangeSum (P.g0 gF) jS.toNat (fun k => ratSq (smV k)) :=
        rangeSum_congr fun k _ hk => by dsimp only [sm']; simp only [hk, ↓reduceIte]
      have hSqStep := t2_sgl_inact_sq_step T2 gF hgwPos (j := jS.toNat) hjGe' hjLt' hNorm'.2.1
        (smBit := sm) (by dsimp only [sm']; simp only [Nat.lt_irrefl, ↓reduceIte])
        hsmSqNN (hsmCongr ▸ hsmLo) (hsmCongr ▸ hsmUb)
      fsteps_straight
      refine head_wp_call (vs := (sm, sm, ())) rfl
        (hMulHi (sm, sm, ()) m1 _ X ⟨hsmF, hsmF, hSqStep.1,
          fun sqj hsqjF hsqjGe hsqjLe => ?_⟩)
      obtain ⟨hsum950, hSqStep2⟩ := hSqStep.2 sqj hsqjGe hsqjLe
      fsteps_straight
      refine head_wp_call (vs := (smSq, sqj, ())) rfl
        (hAddHi (smSq, sqj, ()) m1 _ X ⟨hsmSqF, hsqjF, hsum950,
          fun smSq' hsmSqF' hGe' hLe' => ?_⟩)
      obtain ⟨hsmSqNN', hsmLo', hsmUb'⟩ := hSqStep2 smSq' hGe' hLe'
      fsteps_straight
      have hj1 : (jS + 1#64).toNat = jS.toNat + 1 := bv64_add1_max hjp P.hp.2
      have hdec : g1.toNat - (jS + 1#64).toNat < g1.toNat - jS.toNat := by
        rw [hj1]; exact Nat.sub_succ_lt_self g1.toNat jS.toNat hjLt
      refine ihS (jS + 1#64, smSq', ()) m1 hdec
        ⟨hj1.symm ▸ Nat.le_trans hjGe (Nat.le_succ _), hj1.symm ▸ hjLt, hsmSqF', hsmSqNN',
          out1, hPres1, hf1, sm', fun k hk0 hk1 =>
            hsm'Err k hk0 (Nat.lt_of_lt_of_le (by rw [hj1] at hk1; exact hk1) hjLt'),
          hj1.symm ▸ hsmLo', hj1.symm ▸ hsmUb'⟩
    · fsteps_straight
      refine wp_grp_ld_prob 5 ps.pLamPos hf1 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_grp_ld_lp jS hf1 rfl hjLp ?_
      fsteps_straight
      refine wp_jnz_split (fun hcGt => ?_) (fun hcLe => ?_)
      · fsteps_straight
        refine wp_grp_ld_prob 5 ps.pLamPos hf1 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_grp_ld_lp jS hf1 rfl hjLp ?_
        fsteps_straight
        rename_i hRelS; revert r hRelS; intro smSub hRelS
        rw [hVmEq, hglp] at hRelS hcGt
        have hSubEq := floatResultRel_sub_eq_f64Sub hVm.2.1 hlpW.1 hRelS
        have hgt := (fcmpLeaf_eq_rat_gt hVm.2.1 hlpW.1).mp hcGt
        have h := t2_sgl_inact_sm_step T2 kF hVm.2.1 hVm.2.2.2 hVm.2.2.1 hlpW.1 hlpW.2
          hlnW.1 hlnW.2 (Or.inl ⟨hgt, rfl⟩)
        exact hJsm (smSub, ()) (hSubEq ▸ ⟨h.1, h.2.1⟩)
      · refine wp_join_same (ts := [f64])
          (fun (sm, ()) =>
            f64IsFinite sm = true ∧
            (f64ValRat sm - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (P.xtVec θ kF)).abs ≤
              T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64)
          (fun _ (sm, ()) h => by fsteps_straight; exact hJsm (sm, ()) h)
          (fun _ hJsm2 => ?_)
        fsteps_straight
        refine wp_grp_ld_prob 6 ps.pLamNeg hf1 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_grp_ld_ln jS hf1 rfl hjLn ?_
        fsteps_straight
        refine wp_jnz_split (fun hcLt => ?_) (fun hcGe => ?_)
        · fsteps_straight
          refine wp_grp_ld_prob 6 ps.pLamNeg hf1 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_grp_ld_ln jS hf1 rfl hjLn ?_
          fsteps_straight
          rename_i hRelAd; revert r hRelAd; intro smAdd hRelAd
          rw [hVmEq, hglp] at hcLe; rw [hVmEq, hgln] at hRelAd hcLt
          have hAdEq := floatResultRel_add_eq_f64Add hVm.2.1 hlnW.1 hRelAd
          have hle := t2_sgl_inact_fcmp_le_pos hVm.2.1 hlpW.1 hcLe
          have hlt := t2_sgl_inact_fcmp_lt_neg hVm.2.1 hlnW.1 hcLt
          have h := t2_sgl_inact_sm_step T2 kF hVm.2.1 hVm.2.2.2 hVm.2.2.1 hlpW.1 hlpW.2
            hlnW.1 hlnW.2 (Or.inr (Or.inl ⟨hle, hlt, rfl⟩))
          exact hJsm2 (smAdd, ()) (hAdEq ▸ ⟨h.1, h.2.1⟩)
        · fsteps_straight
          rw [hVmEq, hglp] at hcLe; rw [hVmEq, hgln] at hcGe
          have hle := t2_sgl_inact_fcmp_le_pos hVm.2.1 hlpW.1 hcLe
          have hge := t2_sgl_inact_fcmp_ge_neg hVm.2.1 hlnW.1 hcGe
          have h := t2_sgl_inact_sm_step T2 kF hVm.2.1 hVm.2.2.2 hVm.2.2.1 hlpW.1 hlpW.2
            hlnW.1 hlnW.2 (Or.inr (Or.inr ⟨hge, hle, rfl⟩))
          exact hJsm2 (0#64, ()) ⟨h.1, h.2.1⟩
  · -- Exit Pass 1 (`jS = g1`): `sm_norm = f64_sqrt_hi(sm_sq)`
    have hjEq : jS.toNat = P.g1 gF := (Nat.le_antisymm hjSLe hjGe1).trans hg1Eq
    rw [hjEq] at hsmProps hsmLo hsmUb
    have hNorm := t2_sgl_inact_sm_norm_le_gw T2 gF hKindSgl hgwPos hs0 hβNear
      (fun i => (hThetaBd i).2.2) hIdentFp hsmProps
    have hpowLe := t2_sgl_inact_pow_le (P := P) (P.g1 gF - P.g0 gF + 1)
      (Nat.add_le_add_right (Nat.le_trans (Nat.sub_le _ _) hg1LeP) 1)
    have hsmUb' := t2_inact_usq_ub_of_pow gF hg1LeP hpowLe hsmUb
    have hsq900 := (hNorm.2.2 (f64ValRat smSq) 0 hsmSqNN hsmUb'
      (fun B hB _ => t2_inact_sq900_aux B hB)).1
    fsteps_straight
    refine head_wp_call (vs := (smSq, ())) rfl
      (hSqrtHi (smSq, ()) ml _ X ⟨hsmSqF, hsmSqNN, hsq900, fun smNorm hsnF hsnNN hsnSq hsnUb =>
        ?_⟩)
    have hsnLeGw : f64ValRat smNorm ≤ P.gWeight gF :=
      (hNorm.2.2 (f64ValRat smSq) (f64ValRat smNorm) hsmSqNN hsmUb' hsnUb).2
    have hsnCmp : fcmpLeaf .le .d smNorm gw = true :=
      (fcmpLeaf_eq_rat_le hsnF hgwF).mpr (hgwV.symm ▸ hsnLeGw)
    fsteps_straight
    refine wp_join_group (ts := [i64, f64])
      (fun (_, scaleOut, ()) mOut =>
        T2Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P T2 gF
          betaWs thetaWs out0 R false scaleOut mOut)
      (fun _ xs mOut hInv => by
        dsimp only [Blocks.get]; fsteps_straight; apply hJ5Box.unbox; rw [hF]; exact hInv)
      (fun J5b hJ5b => ?_)
    fsteps_straight
    refine wp_jnz_t (expMask_bne_true hsnF) ?_; fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun hsnNotGt => ?_)
    · -- `iv_is_finite(sm_norm) && sm_norm > 0.0`: `scale = 1.0`, fused pass!
      fsteps_straight
      refine wp_join_same (ts := [f64]) (fun (scS, ()) => scS = 0x3FF0000000000000#64)
        (fun _ (scS, ()) hscS => by
          dsimp only [Blocks.get]; rw [hscS]
          exact t2_case5b_fused_wp (tauHi := tauHi) T2 hAddHi hSubLo hSubHi hMulHi hSqrtHi
            hDotNorm hEncPair hCoord hVal hbetaNe hthetaL hβNear hIdentFp hThetaBd
            hg0Eq hg1Eq hKindSgl hgwPos hs0 hgwF hgwV hCtx hPresL hfL hQBox)
        (fun Jsc hJsc => by
          fsteps_straight; refine wp_jnz_t hsnCmp ?_
          fsteps_straight; exact hJsc (0x3FF0000000000000#64, ()) rfl)
    · -- `sm_norm ≤ 0` (`sm_norm = 0` → `smV k = 0` for all `k ∈ g`!) → Loop 12 with `u = 0`!
      fsteps_straight
      have hsnZero : f64ValRat smNorm = 0 := by
        by_cases hpos : 0 < f64ValRat smNorm
        · exfalso
          have h1 := (fcmpLeaf_eq_rat_gt hsnF f64IsFinite_zero).mpr (by
            rw [f64ValRat_zero]; exact hpos)
          exact Bool.noConfusion (h1.symm.trans hsnNotGt)
        · exact Rat.le_antisymm (rat_le_of_not_lt hpos) hsnNN
      have hsmSq0 : rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (smV k)) = 0 := by
        have h1 : rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (smV k)) ≤ 0 := by
          rw [hsnZero] at hsnSq; unfold ratSq at hsnSq; rw [Rat.mul_zero] at hsnSq
          exact Rat.le_trans hsmLo hsnSq
        have h2 := rangeSum_nonneg (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF)
          (f := fun k => ratSq (smV k)) (fun _ _ _ => ratSq_nonneg _)
        exact Rat.le_antisymm h1 h2
      refine hJ5b (jS, 0#64, ()) ml
        (T2Case5JoinInv.mk_inactive hPresL hfL hs0 fun k hk0 hk1 => ?_)
      have hsmk0 : smV k = 0 := by
        have hle : ratSq (smV k) ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (smV c)) := by
          unfold rangeSum; rw [← finSum_ite_eq k (ratSq (smV k))]
          exact finSum_le fun c => by
            split
            · rename_i hc; subst hc; simp only [hk0, hk1, and_self, ↓reduceIte]; exact Rat.le_refl
            · split; exact ratSq_nonneg _; exact Rat.le_refl
        exact rat_eq_zero_of_sq_eq_zero (Rat.le_antisymm (hsmSq0 ▸ hle) (ratSq_nonneg _))
      have h1 := hsmProps k hk0 hk1
      rw [hsmk0, rat_zero_sub, rat_abs_neg] at h1
      obtain ⟨_, _, _, _, _, _, hMwv0, _, hδwv0, _, _, _, _, _, _, _, _, _⟩ := t2_pow2_bounds T2
      have h1a := r_mr (by decide : (1 : Rat) ≤ 2) hδwv0; rw [Rat.one_mul] at h1a
      have h1b := r_mr (by decide : (1 : Rat) ≤ 4) (r_mn r_u64_nn (r_an hMwv0 T2.R.hMlam))
      rw [Rat.one_mul, ← Rat.mul_assoc] at h1b
      have h1c := r_mr (by decide : (1 : Rat) ≤ 4) r_eta_nn; rw [Rat.one_mul] at h1c
      exact Rat.le_trans h1
        (Rat.le_trans (r_ar (Rat.le_trans (r_ar h1a) (r_al h1b))) (r_al h1c))

#assert_std3 t2_case5b_sgl_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglInact
