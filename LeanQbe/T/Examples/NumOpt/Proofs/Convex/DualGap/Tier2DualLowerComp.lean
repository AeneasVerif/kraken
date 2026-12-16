/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupCommon
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2DualLowerComp`: Tier-2 `bwen_dual_lower` Completeness

Proves `bwen_dual_lower_t2_comp_wp` matching `bwenDualLowerT2CompSpec` (`<= std3`, zero
`maxHeartbeats` overrides), looping over all `g < P.effNg` (`BWEN`, `ELITIST`, active &
inactive `GROUP_SGL`) and combining `dualLowerComp_fit_ub` + `tier2_fit_cancellation` +
`bwenGroupConjHiT2CompSpec`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2DualLowerComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Native.Std3Guard
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open Float.Model

public section

private structure BoxP (P : Prop) : Prop where
  unbox : P

/-! ## 0. Pure Kernel Micro-Helpers (`Rat`, `pow2Z`, `Nat`, `BitVec`) & Direct `DlMem` Wrappers -/

private theorem r_al {a b : Rat} (c : Rat) (h : a ≤ b) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h

private theorem r_ar {a b : Rat} (c : Rat) (h : a ≤ b) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

private theorem r_aa {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (r_ar c h1) (r_al b h2)

private theorem r_ml {a b c : Rat} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc

private theorem r_mr {a b c : Rat} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc

private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b :=
  Rat.add_nonneg ha hb

private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Rat.mul_nonneg ha hb

private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar b ha; rwa [Rat.zero_add] at h

private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al a hb; rwa [Rat.add_zero] at h

private theorem r_sub_le_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_aa h1 (Rat.neg_le_neg h2)

private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem r_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

private theorem r_zero_div (c : Rat) : (0 : Rat) / c = 0 := by
  rw [Rat.div_def, Rat.zero_mul]

private theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    (OfNat.ofNat a : Rat) + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat)
  rw [← Rat.natCast_add, eq_of_beq h]

private theorem r_nmul (a b c : Nat) (h : (a * b == c) = true) :
    (OfNat.ofNat a : Rat) * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat)
  rw [← Rat.natCast_mul, eq_of_beq h]

private theorem r_nle (a b : Nat) (h : a.ble b = true) :
    (OfNat.ofNat a : Rat) ≤ OfNat.ofNat b :=
  Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)

private theorem r_inv_2p_sum {p : Rat} (hp : p ≠ 0) :
    1 / (2 * p) + 1 / (2 * p) = 1 / p := by
  have h2p : 2 * p ≠ 0 := fun h => hp (by
    have h' := congrArg ((2 : Rat)⁻¹ * ·) h
    rwa [← Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.one_mul, Rat.mul_zero] at h')
  have h1 : (2 * p)⁻¹ + (2 * p)⁻¹ = 2 * (2 * p)⁻¹ :=
    (by rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul] : 2 * (2 * p)⁻¹ = _).symm
  have h2 : (2 * (2 * p)⁻¹) * p = 1 := by
    rw [Rat.mul_comm (2 : Rat), Rat.mul_assoc, Rat.mul_comm (2 : Rat) p, Rat.mul_comm p 2,
      Rat.inv_mul_cancel (2 * p) h2p]
  have h3 : 2 * (2 * p)⁻¹ = p⁻¹ := by
    rw [← Rat.mul_one (2 * (2 * p)⁻¹), ← Rat.mul_inv_cancel p hp, ← Rat.mul_assoc, h2, Rat.one_mul]
  rw [Rat.div_def 1 (2 * p), Rat.div_def 1 p, Rat.one_mul, Rat.one_mul, h1, h3]

private theorem pow2Z_mul_c (c k : Nat) (e target : Int)
    (hc : (c == 2 ^ k) = true) (h : ((k : Int) + e == target) = true) :
    (OfNat.ofNat c : Rat) * pow2Z e = pow2Z target := by
  have heq : (OfNat.ofNat c : Rat) = pow2Z (k : Int) := by
    rw [pow2Z_nat_eq]; exact congrArg Nat.cast (eq_of_beq hc)
  rw [heq, ← pow2Z_add, eq_of_beq h]

private theorem pow2Z_mul_c_le {x : Rat} (c k : Nat) (e target : Int)
    (hc : (c == 2 ^ k) = true) (h : ((k : Int) + e == target) = true) (hx : x ≤ pow2Z e) :
    (OfNat.ofNat c : Rat) * x ≤ pow2Z target := by
  rw [← pow2Z_mul_c c k e target hc h]
  exact r_ml (Rat.natCast_nonneg (a := c)) hx

private theorem r_sq_sum_le (a b : Rat) : ratSq (a + b) ≤ 2 * ratSq a + 2 * ratSq b := by
  have hsq : 0 ≤ ratSq (a - b) := ratSq_nonneg _
  have hid : 2 * ratSq a + 2 * ratSq b = ratSq (a + b) + ratSq (a - b) := by
    unfold ratSq
    rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, r_sub_mul, r_mul_sub, r_mul_sub,
      Rat.mul_comm b a, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.neg_add, Rat.neg_neg]
    have hre : a * a + a * b + (a * b + b * b) +
        (a * a + -(a * b) + (-(a * b) + b * b)) =
        (a * a + a * a) + (b * b + b * b) + (a * b + -(a * b)) + (a * b + -(a * b)) := by ac_rfl
    rw [hre, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero,
      show a * a + a * a = 2 * (a * a) by rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul],
      show b * b + b * b = 2 * (b * b) by rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]]
  rw [hid]; exact r_le_add_r hsq

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem bv64_addr_idx (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

private theorem store_array64_f64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) :=
  store_array64 v hi h

private theorem eq_of_le_of_not_ult {j n : BitVec 64}
    (hjLe : j.toNat ≤ n.toNat) (hF : decide (j.toNat < n.toNat) = false) :
    j.toNat = n.toNat :=
  Nat.le_antisymm hjLe (Nat.not_lt.mp (decide_eq_false_iff_not.mp hF))

private theorem bv64_step_le_dl {j n : BitVec 64} {m : Nat}
    (hjLt : j.toNat < n.toNat) (hnm : n.toNat ≤ m) (hmM : m ≤ bwenMaxDim) :
    (j + 1).toNat = j.toNat + 1 ∧ n.toNat - (j + 1).toNat < n.toNat - j.toNat ∧
      (j + 1).toNat ≤ n.toNat := by
  have hj1Lt : j.toNat + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hjLt) (Nat.le_trans hnm hmM)) (by decide)
  have h1 : (j + 1).toNat = j.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hj1Lt]
  refine ⟨h1, ?_, h1 ▸ Nat.succ_le_of_lt hjLt⟩
  rw [h1]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self j.toNat)

private theorem expMask_bne_true {x : BitVec 64} (hf : f64IsFinite x = true) :
    ((x &&& 9218868437227405312#64) != 9218868437227405312#64) = true := by
  rw [bne_iff_ne]; exact fun h => not_iv_is_finite_false hf h

private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m := ⟨ht, he⟩

private def DlMem (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs thetaWs : List (BitVec 64))
    (outS : BwenCertOutStruct) (Rm : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
    BwenCertOutMem outPtr outS ⋆ Rm

private theorem dlMem_view {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outS : BwenCertOutStruct} {Rm : Mem 64 → Prop} {m : Mem 64} :
    DlMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outS Rm m ↔
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi,
          outS.tmp_lo, outS.tmp_hi, outS.certified, outS.screenedCount, outS.errCode] ⋆
        Rm) m := by
  unfold DlMem ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
  exact ⟨fun h => fperm% h, fun h => fperm% h⟩

private theorem wp_dl_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outS : BwenCertOutStruct} {Rm : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : DlMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outS Rm m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) (fperm% (dlMem_view.mp hm)), hk⟩

private theorem wp_dl_ld_theta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outS : BwenCertOutStruct} {Rm : Mem 64 → Prop}
    (i : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : DlMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outS Rm m)
    (ha : a.val = thetaPtr + i * 8#64) (hi : i.toNat < thetaWs.length)
    (hk : wp Γ Q X (k (thetaWs[i.toNat]'hi)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨thetaWs[i.toNat]'hi,
    (ha.trans (bv64_addr_idx thetaPtr i)) ▸ loadVal_array64 hi (fperm% (dlMem_view.mp hm)), hk⟩

private theorem wp_dl_ld_out {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outS : BwenCertOutStruct} {Rm : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : DlMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outS Rm m)
    (ha : a.val = outPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 9)
    (hv : ([outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi, outS.tmp_lo, outS.tmp_hi,
      outS.certified, outS.screenedCount, outS.errCode] :
        List (BitVec 64))[i]'(list_lt 9 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 9 rfl hi) (fperm% (dlMem_view.mp hm)), hk⟩

private theorem wp_dl_st_out0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outS : BwenCertOutStruct} {Rm : Mem 64 → Prop}
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : DlMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outS Rm m)
    (ha : a.val = outPtr)
    (hk : ∀ m', DlMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs
      { outS with D_lo := v.val } Rm m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let haddr : a.val = outPtr + BitVec.ofNat 64 (8 * 0) := ha.trans (BitVec.add_zero outPtr).symm
  let ⟨hok, hst⟩ := store_array64_f64 (a := outPtr) (i := 0) v.val
    (list_lt 9 rfl (by decide : 0 < 9)) (fperm% (dlMem_view.mp hm))
  ⟨haddr ▸ hok, hk _ (dlMem_view.mpr (fperm% (haddr ▸ hst)))⟩

/-! ## 1. Pure Math Helpers for `bwen_dual_lower_t2_comp_wp` -/

private theorem dot_eq_prob_y_t2 {n : Nat} {yWs thetaWs : List (BitVec 64)} {y : RVec n}
    (hn : ∀ i : Fin n, f64ValRat (yWs.getD i.val 0#64) = y i) {n' : Nat} (heq : n' = n) :
    dot (fun i : Fin n' => f64ValRat (yWs.getD i.val 0#64))
        (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      dot y (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; unfold dot; exact finSum_congr fun i => by dsimp only; rw [hn i]

private theorem normSq_congr_dim_t2 {n n' : Nat} (heq : n' = n) (thetaWs : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; rfl

private theorem finSum_prefix_step_dl {m : Nat} (g : Nat) (hg : g < m) (f : Fin m → Rat) :
    finSum (fun k : Fin m => if k.val < g + 1 then f k else 0) =
      finSum (fun k : Fin m => if k.val < g then f k else 0) + f ⟨g, hg⟩ := by
  have h1 : finSum (fun k : Fin m => if k.val < g + 1 then f k else 0) =
      finSum (fun k : Fin m =>
        (if k.val < g then f k else 0) + (if k = ⟨g, hg⟩ then f ⟨g, hg⟩ else 0)) := by
    refine finSum_congr fun k => ?_
    by_cases hlt : k.val < g
    · have hne : k ≠ ⟨g, hg⟩ := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
      simp only [hlt, Nat.lt_succ_of_lt hlt, hne, ↓reduceIte, Rat.add_zero]
    · by_cases heq : k.val = g
      · have hke : k = ⟨g, hg⟩ := Fin.ext heq; subst hke
        simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, Rat.zero_add]
      · have hne : k ≠ ⟨g, hg⟩ := fun h => heq (congrArg Fin.val h)
        have hn1 : ¬(k.val < g + 1) := fun h =>
          heq (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.not_lt.mp hlt))
        simp only [hlt, hn1, hne, ↓reduceIte, Rat.add_zero]
  rw [h1, finSum_add, finSum_ite_eq]

private theorem t2_dl_prefix_eq_full {m : Nat} (f : Fin m → Rat) :
    finSum (fun k : Fin m => if k.val < m then f k else 0) = finSum f :=
  finSum_congr fun k => by simp [k.isLt]

private theorem t2_dl_next_g0 (P : UnifiedProb) (gF : Fin P.effNg) :
    (if hlt : gF.val + 1 < P.effNg then P.g0 ⟨gF.val + 1, hlt⟩ else P.p) = P.g1 gF := by
  by_cases hn : gF.val + 1 < P.effNg
  · simp only [hn, ↓reduceDIte]; rfl
  · simp only [hn, ↓reduceDIte]
    have hlast : gF.val + 1 = P.effNg := Nat.le_antisymm gF.isLt (Nat.not_lt.mp hn)
    unfold UnifiedProb.g1
    have he : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := Fin.ext (by simp [hlast])
    rw [he]; exact P.hgPtrLast.symm

/-- Pure helper for one `omega_star_hi = f64_add_hi(omega_star_hi, og_hi)` step (`<= std3`). -/
private theorem t2_dl_om_add_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) {omHi ogHi : BitVec 64}
    (homAbs : (f64ValRat omHi).abs ≤ 4 * ((P.g0 gF : Rat) / (P.p : Rat)) * T2.M_conj_t2)
    (hogAbs : (f64ValRat ogHi).abs ≤
      3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2) :
    (f64ValRat omHi + f64ValRat ogHi).abs ≤ pow2Z 950 ∧
    ∀ om' : BitVec 64,
      f64ValRat omHi + f64ValRat ogHi ≤ f64ValRat om' →
      f64ValRat om' ≤ f64ValRat omHi + f64ValRat ogHi +
        4 * u64 * (f64ValRat omHi + f64ValRat ogHi).abs + 4 * eta64 →
      (f64ValRat om').abs ≤ 4 * ((P.g1 gF : Rat) / (P.p : Rat)) * T2.M_conj_t2 ∧
      f64ValRat om' ≤ f64ValRat omHi + f64ValRat ogHi + 28 * u64 * T2.M_conj_t2 + 4 * eta64 := by
  have ⟨_, _, _, _, _, _, hMwv0, _, _, _, _, _, _, _, hMh10, _, hMconj0, hMconj762⟩ :=
    t2_pow2_bounds T2
  have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
  have hpNN : (0 : Rat) ≤ (P.p : Rat) := Rat.natCast_nonneg
  have huNN : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hMconjGe1 : (1 : Rat) ≤ T2.M_conj_t2 := by
    unfold Tier2DualGapRegime.M_conj_t2
    have hnn := r_mn hpNN
      (r_an (r_an (r_mn T2.R.hMβ (r_an hMwv0 T2.R.hMlam))
        (r_mn T2.R.hMρ (ratSq_nonneg T2.R.M_β))) hMh10)
    exact r_le_add_l hnn
  have homLe4 : (f64ValRat omHi).abs ≤ 4 * T2.M_conj_t2 := by
    have h1 : (P.g0 gF : Rat) / (P.p : Rat) ≤ 1 := by
      rw [rat_div_le_iff hpPos, Rat.one_mul]
      exact Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_of_lt hg01) hg1p)
    have h2 := r_mr hMconj0 (r_ml (r_nle 0 4 rfl) h1)
    rw [Rat.mul_one] at h2; exact Rat.le_trans homAbs h2
  have hogLe3 : (f64ValRat ogHi).abs ≤ 3 * T2.M_conj_t2 := by
    have h1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat) ≤ 1 := by
      rw [rat_div_le_iff hpPos, Rat.one_mul]
      exact Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.sub_le _ _) hg1p)
    have h2 := r_mr hMconj0 (r_ml (r_nle 0 3 rfl) h1)
    rw [Rat.mul_one] at h2; exact Rat.le_trans hogAbs h2
  have hsum7 : (f64ValRat omHi + f64ValRat ogHi).abs ≤ 7 * T2.M_conj_t2 := by
    have h1 := Rat.le_trans (rat_abs_add_le _ _) (r_aa homLe4 hogLe3)
    rwa [← Rat.add_mul, r_nadd 4 3 7 rfl] at h1
  have hsum950 : (f64ValRat omHi + f64ValRat ogHi).abs ≤ pow2Z 950 := by
    have h78 : 7 * T2.M_conj_t2 ≤ 8 * T2.M_conj_t2 := r_mr hMconj0 (r_nle 7 8 rfl)
    have h8 := pow2Z_mul_c_le 8 3 762 765 rfl rfl hMconj762
    exact Rat.le_trans hsum7 (Rat.le_trans h78 (Rat.le_trans h8 (pow2Z_le_of_le (by decide))))
  refine ⟨hsum950, fun om' hGe hLe => ?_⟩
  have h28 : 4 * u64 * (f64ValRat omHi + f64ValRat ogHi).abs ≤ 28 * u64 * T2.M_conj_t2 := by
    have hm := r_ml (r_mn (r_nle 0 4 rfl) huNN) hsum7
    rw [← Rat.mul_assoc, Rat.mul_assoc 4 u64 7, Rat.mul_comm u64 7, ← Rat.mul_assoc 4 7 u64,
      r_nmul 4 7 28 rfl] at hm
    exact hm
  have h2pPos : (0 : Rat) < 2 * (P.p : Rat) := Rat.mul_pos (by decide) hpPos
  have h28div : 28 * u64 * T2.M_conj_t2 + 4 * eta64 ≤ (1 / (P.p : Rat)) * T2.M_conj_t2 := by
    have h1 : 28 * u64 * (2 * (P.p : Rat)) ≤ 1 := by
      have h64 : 64 * (P.p : Rat) ≤ pow2Z 26 := pow2Z_mul_c_le 64 6 20 26 rfl rfl hp20
      have hm := pow2Z_mul_le_z (r_mn (r_nle 0 64 rfl) hpNN) huNN h64 u64_le_pow2Z_z
        (by decide : (26 : Int) + (-53) ≤ 0)
      rw [pow2Z_zero] at hm
      rw [Rat.mul_assoc 28 u64, Rat.mul_comm u64 (2 * (P.p : Rat)),
        ← Rat.mul_assoc 28 (2 * (P.p : Rat)), ← Rat.mul_assoc 28 2 (P.p : Rat),
        r_nmul 28 2 56 rfl]
      exact Rat.le_trans (r_mr huNN (r_mr hpNN (r_nle 56 64 rfl))) hm
    have h2 : 4 * eta64 * (2 * (P.p : Rat)) ≤ 1 := by
      have h8 : 8 * (P.p : Rat) ≤ pow2Z 23 := pow2Z_mul_c_le 8 3 20 23 rfl rfl hp20
      have hm := pow2Z_mul_le_z (r_mn (r_nle 0 8 rfl) hpNN) heNN h8 eta64_le_pow2Z_z
        (by decide : (23 : Int) + (-1075) ≤ 0)
      rw [pow2Z_zero] at hm
      rw [Rat.mul_assoc 4 eta64, Rat.mul_comm eta64 (2 * (P.p : Rat)),
        ← Rat.mul_assoc 4 (2 * (P.p : Rat)), ← Rat.mul_assoc 4 2 (P.p : Rat), r_nmul 4 2 8 rfl]
      exact hm
    have hA : 28 * u64 ≤ 1 / (2 * (P.p : Rat)) := (rat_le_div_iff h2pPos).mpr h1
    have hB : 4 * eta64 ≤ 1 / (2 * (P.p : Rat)) := (rat_le_div_iff h2pPos).mpr h2
    have hm1 := r_mr hMconj0 hA
    have hm2 := r_ml (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) h2pPos) hMconjGe1
    rw [Rat.mul_one] at hm2
    have hsum := r_aa hm1 (Rat.le_trans hB hm2)
    rwa [← Rat.add_mul, r_inv_2p_sum (Rat.ne_of_gt hpPos)] at hsum
  have homUb' : f64ValRat om' ≤
      f64ValRat omHi + f64ValRat ogHi + 28 * u64 * T2.M_conj_t2 + 4 * eta64 :=
    Rat.le_trans hLe (r_ar (4 * eta64) (r_al _ h28))
  have hAbs' : (f64ValRat om').abs ≤ 4 * ((P.g1 gF : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
    have hszGe1 : (1 : Rat) ≤ ((P.g1 gF - P.g0 gF : Nat) : Rat) :=
      (show ((1 : Nat) : Rat) = 1 from rfl) ▸ Rat.natCast_le_natCast.mpr (Nat.sub_pos_of_lt hg01)
    have hsumG : (f64ValRat omHi + f64ValRat ogHi).abs ≤
        4 * ((P.g0 gF : Rat) / (P.p : Rat)) * T2.M_conj_t2 +
        3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 :=
      Rat.le_trans (rat_abs_add_le _ _) (r_aa homAbs hogAbs)
    have h1Sz : (1 / (P.p : Rat)) * T2.M_conj_t2 ≤
        (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 :=
      r_mr hMconj0 (rat_div_le_div_of_nonneg_right hszGe1 hpPos)
    have heq : 4 * ((P.g0 gF : Rat) / (P.p : Rat)) * T2.M_conj_t2 +
        4 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 =
        4 * ((P.g1 gF : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
      rw [Rat.mul_assoc 4, Rat.mul_assoc 4, ← Rat.mul_add 4, ← Rat.add_mul _ _ T2.M_conj_t2,
        ← r_add_div, ← Rat.natCast_add, Nat.add_sub_of_le (Nat.le_of_lt hg01), ← Rat.mul_assoc]
    have h31 : 3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 +
        (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 =
        4 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
      let t := (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2
      rw [Rat.mul_assoc 3, Rat.mul_assoc 4]
      change 3 * t + t = 4 * t
      rw [← r_nadd 3 1 4 rfl, Rat.add_mul, Rat.one_mul]
    have hBndNN : 0 ≤ (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 :=
      r_mn (rat_div_nonneg Rat.natCast_nonneg hpPos) hMconj0
    have hsumLe4 : 4 * ((P.g0 gF : Rat) / (P.p : Rat)) * T2.M_conj_t2 +
        3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 ≤
        4 * ((P.g1 gF : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
      rw [← heq, ← h31, ← Rat.add_assoc]; exact r_le_add_r hBndNN
    rw [rat_abs_le_iff] at hsumG ⊢
    refine ⟨Rat.le_trans (Rat.neg_le_neg hsumLe4) (Rat.le_trans hsumG.1 hGe), ?_⟩
    rw [Rat.add_assoc (f64ValRat omHi + f64ValRat ogHi)] at homUb'
    have hup := Rat.le_trans homUb' (r_aa hsumG.2 (Rat.le_trans h28div h1Sz))
    rwa [Rat.add_assoc, h31, heq] at hup
  exact ⟨hAbs', homUb'⟩

private theorem t2_dl_E_blk_nonneg {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    0 ≤ T2.E_blk_dual_fp := by
  unfold Tier2DualGapRegime.E_blk_dual_fp
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hMh10, _, hMconj0, _⟩ := t2_pow2_bounds T2
  have hδPos := T2.hsc.1; have hρMin := T2.R.hρMinPos; have hwMin := T2.R.hwMinPos
  have hδ2 : 0 < ratSq T2.δ_sc := rat_mul_pos hδPos hδPos
  have hpNN : (0 : Rat) ≤ (P.p : Rat) := Rat.natCast_nonneg
  have hp1NN : (0 : Rat) ≤ (P.p : Rat) + 1 := r_an hpNN (by decide)
  have huNN : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
  have h1 := r_mn (r_mn (r_mn (r_nle 0 64 rfl) hp1NN) huNN)
    (r_an (r_an hMh10 hMconj0) (by decide : (0 : Rat) ≤ 1))
  have h2 := rat_div_nonneg
    (r_mn (r_mn (r_mn (r_mn (r_mn (r_nle 0 4096 rfl) hpNN) hpNN) huNN) T2.R.hMw)
      (ratSq_nonneg ((P.p : Rat) * T2.R.M_β + 1))) hδPos
  have h3 := rat_div_nonneg
    (r_mn (r_mn (r_mn (r_mn (r_nle 0 64 rfl) hpNN) huNN) (ratSq_nonneg T2.R.M_w))
      (ratSq_nonneg ((P.p : Rat) * T2.R.M_β + 1))) hρMin
  have h4 := rat_div_nonneg
    (r_mn (r_mn (r_mn (r_nle 0 2097152 rfl) huNN) (ratSq_nonneg T2.R.M_w))
      (ratSq_nonneg ((P.p : Rat) * T2.R.M_β + 1))) (rat_mul_pos hρMin hδ2)
  have h5 := rat_div_nonneg
    (r_mn (r_mn (r_mn (r_nle 0 65536 rfl) hp1NN)
      (r_an (r_an (r_an (ratSq_nonneg T2.R.M_w) T2.R.hMw) T2.R.hMβ)
        (by decide : (0 : Rat) ≤ 1))) heNN)
    (rat_mul_pos (rat_mul_pos hwMin hρMin) hδ2)
  have h6 := rat_div_nonneg
    (r_mn (r_mn (r_mn (r_nle 0 65536 rfl) hp1NN)
      (r_an (r_an T2.R.hMw T2.R.hMβ) (by decide : (0 : Rat) ≤ 1))) heNN)
    (rat_mul_pos hwMin hρMin)
  exact r_an (r_an (r_an (r_an (r_an h1 h2) h3) h4) h5) h6

private theorem t2_dl_fp_sum_le {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {dualFitLo omHi : BitVec 64}
    (hsubAbs : (f64ValRat dualFitLo - f64ValRat omHi).abs ≤
      4 * (T2.M_conj_t2 + T2.boxReg.M_dfit + 1)) :
    80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit + 80 * ((P.n : Rat) + 1) * eta64 +
      (P.p : Rat) * T2.E_coord_dual_fp +
      (P.effNg : Rat) * (T2.E_blk_dual_fp + 28 * u64 * T2.M_conj_t2 + 4 * eta64) +
      4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs + 4 * eta64 ≤ T2.E_dual_t2 := by
  have hMconj0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMdfit0 := T2.boxReg.M_dfit_nonneg
  have hEblkNN := t2_dl_E_blk_nonneg T2
  have hnNN : (0 : Rat) ≤ (P.n : Rat) := Rat.natCast_nonneg
  have hpNN : (0 : Rat) ≤ (P.p : Rat) := Rat.natCast_nonneg
  have huNN : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
  have hEffLeP : (P.effNg : Rat) ≤ (P.p : Rat) := by
    unfold UnifiedProb.effNg
    split
    · exact Rat.natCast_le_natCast.mpr P.hp.1
    · exact Rat.natCast_le_natCast.mpr P.hng
  have h1 := r_mr (r_an (r_an hEblkNN (r_mn (r_mn (r_nle 0 28 rfl) huNN) hMconj0))
    (r_mn (r_nle 0 4 rfl) heNN)) hEffLeP
  have h2 : 4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs ≤
      16 * u64 * (T2.M_conj_t2 + T2.boxReg.M_dfit + 1) := by
    have hm := r_ml (r_mn (r_nle 0 4 rfl) huNN) hsubAbs
    rwa [← Rat.mul_assoc, Rat.mul_comm (4 * u64) 4, ← Rat.mul_assoc 4 4 u64,
      r_nmul 4 4 16 rfl] at hm
  have hSNN : 0 ≤ T2.M_conj_t2 + T2.boxReg.M_dfit + 1 :=
    r_an (r_an hMconj0 hMdfit0) (by decide)
  have h3 : (P.p : Rat) * (28 * u64 * T2.M_conj_t2) +
      16 * u64 * (T2.M_conj_t2 + T2.boxReg.M_dfit + 1) ≤
      64 * ((P.p : Rat) + 1) * u64 * (T2.M_conj_t2 + T2.boxReg.M_dfit + 1) := by
    have hMle : T2.M_conj_t2 ≤ T2.M_conj_t2 + T2.boxReg.M_dfit + 1 := by
      rw [Rat.add_assoc]; exact r_le_add_r (r_an hMdfit0 (by decide))
    have h3a : (P.p : Rat) * (28 * u64 * T2.M_conj_t2) ≤
        64 * (P.p : Rat) * u64 * (T2.M_conj_t2 + T2.boxReg.M_dfit + 1) := by
      have ha := r_ml (r_mn hpNN (r_mn (r_nle 0 28 rfl) huNN)) hMle
      rw [← Rat.mul_assoc (P.p : Rat) (28 * u64)]
      refine Rat.le_trans ha ?_
      have heq : (P.p : Rat) * (28 * u64) = 28 * (P.p : Rat) * u64 := by
        rw [← Rat.mul_assoc, Rat.mul_comm (P.p : Rat) 28]
      rw [heq]; exact r_mr hSNN (r_mr huNN (r_mr hpNN (r_nle 28 64 rfl)))
    have h3b : 16 * u64 * (T2.M_conj_t2 + T2.boxReg.M_dfit + 1) ≤
        64 * 1 * u64 * (T2.M_conj_t2 + T2.boxReg.M_dfit + 1) := by
      rw [Rat.mul_one]; exact r_mr hSNN (r_mr huNN (r_nle 16 64 rfl))
    have hsum := r_aa h3a h3b
    rwa [← Rat.add_mul _ _ (T2.M_conj_t2 + T2.boxReg.M_dfit + 1), ← Rat.add_mul _ _ u64,
      ← Rat.mul_add 64] at hsum
  have h4 : 80 * ((P.n : Rat) + 1) * eta64 + (P.p : Rat) * (4 * eta64) + 4 * eta64 ≤
      256 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
    have hL : 80 * ((P.n : Rat) + 1) * eta64 + (P.p : Rat) * (4 * eta64) + 4 * eta64 =
        (80 * (P.n : Rat) + 4 * (P.p : Rat) + 84) * eta64 := by
      rw [Rat.mul_add 80, Rat.mul_one, ← Rat.mul_assoc (P.p : Rat), Rat.mul_comm (P.p : Rat) 4,
        ← Rat.add_mul _ _ eta64, ← Rat.add_mul _ _ eta64,
        Rat.add_assoc (80 * (P.n : Rat)) 80 (4 * (P.p : Rat)), Rat.add_comm 80 (4 * (P.p : Rat)),
        ← Rat.add_assoc (80 * (P.n : Rat)), Rat.add_assoc _ 80 4, r_nadd 80 4 84 rfl]
    have hR : 256 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 =
        (256 * (P.n : Rat) + 256 * (P.p : Rat) + 256) * eta64 := by
      rw [Rat.mul_add 256, Rat.mul_add 256, Rat.mul_one]
    rw [hL, hR]
    exact r_mr heNN (r_aa (r_aa (r_mr hnNN (r_nle 80 256 rfl)) (r_mr hpNN (r_nle 4 256 rfl)))
      (r_nle 84 256 rfl))
  have h5 : 80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit ≤
      128 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit :=
    r_mr hMdfit0 (r_mr huNN (r_mr (r_an hnNN (by decide)) (r_nle 80 128 rfl)))
  have hstep1 := r_ar (4 * eta64) (r_aa
    (r_al (80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit + 80 * ((P.n : Rat) + 1) * eta64 +
      (P.p : Rat) * T2.E_coord_dual_fp) h1) h2)
  have hre : 80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit + 80 * ((P.n : Rat) + 1) * eta64 +
      (P.p : Rat) * T2.E_coord_dual_fp +
      (P.p : Rat) * (T2.E_blk_dual_fp + 28 * u64 * T2.M_conj_t2 + 4 * eta64) +
      16 * u64 * (T2.M_conj_t2 + T2.boxReg.M_dfit + 1) + 4 * eta64 =
      80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit +
      (P.p : Rat) * (T2.E_coord_dual_fp + T2.E_blk_dual_fp) +
      ((P.p : Rat) * (28 * u64 * T2.M_conj_t2) +
        16 * u64 * (T2.M_conj_t2 + T2.boxReg.M_dfit + 1)) +
      (80 * ((P.n : Rat) + 1) * eta64 + (P.p : Rat) * (4 * eta64) + 4 * eta64) := by
    let a := 80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit
    let b := 80 * ((P.n : Rat) + 1) * eta64
    let c := (P.p : Rat) * T2.E_coord_dual_fp
    let d := (P.p : Rat) * T2.E_blk_dual_fp
    let e := (P.p : Rat) * (28 * u64 * T2.M_conj_t2)
    let f := (P.p : Rat) * (4 * eta64)
    let g := 16 * u64 * (T2.M_conj_t2 + T2.boxReg.M_dfit + 1)
    let h := 4 * eta64
    rw [Rat.mul_add (P.p : Rat) (T2.E_blk_dual_fp + _), Rat.mul_add (P.p : Rat) T2.E_blk_dual_fp,
      Rat.mul_add (P.p : Rat) T2.E_coord_dual_fp T2.E_blk_dual_fp]
    change a + b + c + (d + e + f) + g + h = a + (c + d) + (e + g) + (b + f + h)
    ac_rfl
  rw [hre] at hstep1
  unfold Tier2DualGapRegime.E_dual_t2
  exact Rat.le_trans hstep1 (r_aa (r_aa (r_aa h5 Rat.le_refl) h3) h4)

/-- Pure final exit step for `dLo = f64_sub_lo(dualFitLo, omHi)` combining `tier2_fit_cancellation`
with `E_dual_t2` (`<= std3`). -/
private theorem t2_dl_final_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} {θ : RVec P.n} {dualFitLo omHi : BitVec 64}
    (hθNear : ∀ i : Fin P.n, (θ i - P.res β i).abs ≤ T2.R.δ_r0)
    (_hdfUb : f64ValRat dualFitLo ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hdfLo : dot P.y θ - (1 / 2) * normSq θ - 80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit -
      80 * ((P.n : Rat) + 1) * eta64 ≤ f64ValRat dualFitLo)
    (hdfAbs : (f64ValRat dualFitLo).abs ≤ 4 * T2.boxReg.M_dfit + 80 * ((P.n : Rat) + 1) * eta64)
    (homAbs : (f64ValRat omHi).abs ≤ 4 * T2.M_conj_t2)
    (homGap : finSum (fun k : Fin P.effNg => P.blockPen k T2.βstar (T2.sStar k) -
        rangeSum (P.g0 k) (P.g1 k) (fun j => T2.βstar j * P.xtVec θ j)) + f64ValRat omHi ≤
      T2.C_blk_dual * finSum (fun k : Fin P.effNg => rangeSum (P.g0 k) (P.g1 k) (fun j =>
        ratSq (β j - T2.βstar j))) +
      (P.p : Rat) * (T2.C_coord_global * (normSq (vecSub β T2.βstar) +
        normSq (vecSub θ (P.res β))) + T2.E_coord_dual_fp) +
      (P.effNg : Rat) * (T2.E_blk_dual_fp + 28 * u64 * T2.M_conj_t2 + 4 * eta64)) :
    (f64ValRat dualFitLo - f64ValRat omHi).abs ≤ pow2Z 950 ∧
    ∀ dLo : BitVec 64,
      f64ValRat dualFitLo - f64ValRat omHi -
        4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs - 4 * eta64 ≤ f64ValRat dLo →
      f64ValRat dLo ≤ f64ValRat dualFitLo - f64ValRat omHi →
      (f64ValRat dLo).abs ≤ pow2Z 800 ∧
      P.unifiedObj T2.βstar T2.sStar - f64ValRat dLo ≤
        (T2.C_blk_dual + (P.p : Rat) * T2.C_coord_global +
          (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) * normSq (vecSub β T2.βstar) +
        (1 + (P.p : Rat) * T2.C_coord_global) * T2.boxReg.δ_res2 + T2.E_dual_t2 := by
  have ⟨_, hMrH222, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMconj0, hMconj762⟩ :=
    t2_pow2_bounds T2
  have hnNN : (0 : Rat) ≤ (P.n : Rat) := Rat.natCast_nonneg
  have hpNN : (0 : Rat) ≤ (P.p : Rat) := Rat.natCast_nonneg
  have huNN : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hn.2
  have hMdfit500 : T2.boxReg.M_dfit ≤ pow2Z 500 := by
    unfold BwenBoxRegime.M_dfit
    have h1 := pow2Z_mul_le_z T2.R.hMy T2.boxReg.M_rHat_nonneg T2.R.hNoOverflow.2.1 hMrH222
      (by decide : (100 : Int) + 222 ≤ 322)
    have h2' := pow2Z_mul_le_z T2.boxReg.M_rHat_nonneg T2.boxReg.M_rHat_nonneg hMrH222 hMrH222
      (by decide : (222 : Int) + 222 ≤ 444)
    have h3 : T2.R.M_y * T2.boxReg.M_rHat + ratSq T2.boxReg.M_rHat ≤ pow2Z 445 := by
      unfold ratSq
      exact pow2Z_sum_le_z (k := 444) (c := 445) h1 h2' (by decide) (by decide) (by decide)
    have h4 := pow2Z_mul_le_z hnNN
      (r_an (r_mn T2.R.hMy T2.boxReg.M_rHat_nonneg) (ratSq_nonneg _)) hn20 h3
      (by decide : (20 : Int) + 445 ≤ 465)
    exact Rat.le_trans h4 (pow2Z_le_of_le (by decide))
  have hsubAbs : (f64ValRat dualFitLo - f64ValRat omHi).abs ≤
      4 * (T2.M_conj_t2 + T2.boxReg.M_dfit + 1) := by
    have h80e : 80 * ((P.n : Rat) + 1) * eta64 ≤ 4 := by
      have hn121 : (P.n : Rat) + 1 ≤ pow2Z 21 := by
        have h1 : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
        have hs := r_aa hn20 h1
        have h21 : pow2Z 20 + pow2Z 20 = pow2Z 21 := by
          rw [← pow2Z_mul_c 2 1 20 21 rfl rfl, ← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
        rwa [h21] at hs
      have h128 : 80 * ((P.n : Rat) + 1) ≤ pow2Z 28 :=
        Rat.le_trans (r_mr (r_an hnNN (by decide)) (r_nle 80 128 rfl))
          (pow2Z_mul_c_le 128 7 21 28 rfl rfl hn121)
      have hm := pow2Z_mul_le_z (r_mn (r_nle 0 80 rfl) (r_an hnNN (by decide))) heNN h128
        eta64_le_pow2Z_z (by decide : (28 : Int) + (-1075) ≤ 0)
      rw [pow2Z_zero] at hm; exact Rat.le_trans hm (r_nle 1 4 rfl)
    have ht := rat_abs_add_le (f64ValRat dualFitLo) (-f64ValRat omHi)
    rw [rat_abs_neg, ← Rat.sub_eq_add_neg] at ht
    have hsum := Rat.le_trans ht (r_aa (Rat.le_trans hdfAbs (r_al _ h80e)) homAbs)
    have hre : 4 * T2.boxReg.M_dfit + 4 + 4 * T2.M_conj_t2 =
        4 * (T2.M_conj_t2 + T2.boxReg.M_dfit + 1) := by
      rw [Rat.mul_add 4, Rat.mul_add 4, Rat.mul_one]; ac_rfl
    rwa [hre] at hsum
  have hsub766 : (f64ValRat dualFitLo - f64ValRat omHi).abs ≤ pow2Z 766 := by
    have h1 : (1 : Rat) ≤ pow2Z 762 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
    have h2 : T2.boxReg.M_dfit ≤ pow2Z 762 := Rat.le_trans hMdfit500 (pow2Z_le_of_le (by decide))
    have h3 : T2.M_conj_t2 + T2.boxReg.M_dfit + 1 ≤ 4 * pow2Z 762 := by
      have hs := r_aa (r_aa hMconj762 h2) h1
      have h34 : pow2Z 762 + pow2Z 762 + pow2Z 762 ≤ 4 * pow2Z 762 := by
        have hl : pow2Z 762 + pow2Z 762 + pow2Z 762 = 3 * pow2Z 762 := by
          rw [← r_nadd 2 1 3 rfl, ← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]
        rw [hl]; exact r_mr (Rat.le_of_lt (pow2Z_pos 762)) (r_nle 3 4 rfl)
      exact Rat.le_trans hs h34
    have h4 := r_ml (r_nle 0 4 rfl) h3
    rw [← Rat.mul_assoc, r_nmul 4 4 16 rfl, pow2Z_mul_c 16 4 762 766 rfl rfl] at h4
    exact Rat.le_trans hsubAbs h4
  have hsub950 : (f64ValRat dualFitLo - f64ValRat omHi).abs ≤ pow2Z 950 :=
    Rat.le_trans hsub766 (pow2Z_le_of_le (by decide))
  refine ⟨hsub950, fun dLo hdLo hdHi => ?_⟩
  have hRes2 : normSq (vecSub θ (P.res β)) ≤ T2.boxReg.δ_res2 := by
    unfold normSq vecSub BwenBoxRegime.δ_res2; rw [← finSum_const (n := P.n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le (by
      have hδ0 : 0 ≤ T2.R.δ_r0 := by
        unfold Tier2BlockRegime.δ_r0
        exact r_an (r_mn (r_mn (r_mn (r_nle 0 2 rfl) hpNN) huNN) T2.R.M_r_nonneg)
          (r_mn (r_mn (r_nle 0 2 rfl) hpNN) heNN)
      change (θ i - P.res β i).abs ≤ T2.R.δ_r0.abs; rw [rat_abs_of_nn hδ0]; exact hθNear i)
  have hResLip : normSq (vecSub (P.res β) (P.res T2.βstar)) ≤
      (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) := by
    unfold normSq vecSub UnifiedProb.res UnifiedProb.matVec
    have h1 : finSum (fun i : Fin P.n => ratSq ((P.y i - finSum (fun k => P.X i k * β k)) -
        (P.y i - finSum (fun k => P.X i k * T2.βstar k)))) ≤
        finSum (fun _ : Fin P.n => (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) := by
      refine finSum_le fun i => ?_
      have heq : (P.y i - finSum (fun k => P.X i k * β k)) -
          (P.y i - finSum (fun k => P.X i k * T2.βstar k)) =
          -dot (fun k => P.X i k) (vecSub β T2.βstar) := by
        unfold dot vecSub
        have hsub : ∀ a b c : Rat, (a - b) - (a - c) = -(b - c) := fun a b c => by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
            Rat.neg_add, Rat.neg_add, Rat.neg_neg]
          have hre : a + -b + (-a + c) = (a + -a) + (-b + c) := by ac_rfl
          rw [hre, Rat.add_neg_cancel, Rat.zero_add]
        rw [hsub, ← finSum_sub]
        congr 1; exact finSum_congr fun k => (r_mul_sub (P.X i k) (β k) (T2.βstar k)).symm
      rw [heq, show ratSq (-dot (fun k => P.X i k) (vecSub β T2.βstar)) =
          ratSq (dot (fun k => P.X i k) (vecSub β T2.βstar)) by
        unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]]
      have hcsi := cauchy_schwarz_sq (fun k => P.X i k) (vecSub β T2.βstar)
      have hrow : normSq (fun k : Fin P.p => P.X i k) ≤ (P.p : Rat) * ratSq T2.R.M_X := by
        unfold normSq; rw [← finSum_const (n := P.p)]
        exact finSum_le fun k => rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn T2.R.hMX]; exact T2.R.hX i k)
      exact Rat.le_trans hcsi (r_mr (normSq_nonneg _) hrow)
    rw [finSum_const] at h1
    rw [← Rat.mul_assoc, ← Rat.mul_assoc] at h1
    exact h1
  have hFitCan := tier2_fit_cancellation P T2.βstar θ
  have hTriFit : (1 / 2) * normSq (vecSub θ (P.res T2.βstar)) ≤
      normSq (vecSub θ (P.res β)) + normSq (vecSub (P.res β) (P.res T2.βstar)) := by
    have h2 : normSq (vecSub θ (P.res T2.βstar)) ≤ 2 * normSq (vecSub θ (P.res β)) +
        2 * normSq (vecSub (P.res β) (P.res T2.βstar)) := by
      unfold normSq vecSub; rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      refine finSum_le fun i => ?_
      have heq : θ i - P.res T2.βstar i = (θ i - P.res β i) + (P.res β i - P.res T2.βstar i) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
        have hre : θ i + -P.res β i + (P.res β i + -P.res T2.βstar i) =
            θ i + -P.res T2.βstar i + (-P.res β i + P.res β i) := by ac_rfl
        rw [hre, Rat.neg_add_cancel, Rat.add_zero]
      rw [heq]; exact r_sq_sum_le _ _
    have hm := r_ml (c := (1 / 2 : Rat))
      (by rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr (by decide))) h2
    rw [Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc,
      show (1 / 2 : Rat) * 2 = 1 by rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 (by decide)],
      Rat.one_mul, Rat.one_mul] at hm
    exact hm
  have hPartLin : finSum (fun k : Fin P.effNg => rangeSum (P.g0 k) (P.g1 k) (fun j =>
      T2.βstar j * P.xtVec θ j)) = dot T2.βstar (P.xtVec θ) :=
    finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono _
  have hPartDiff : finSum (fun k : Fin P.effNg => rangeSum (P.g0 k) (P.g1 k) (fun j =>
      ratSq (β j - T2.βstar j))) = normSq (vecSub β T2.βstar) :=
    finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono _
  have hSubSplit : finSum (fun k : Fin P.effNg => P.blockPen k T2.βstar (T2.sStar k) -
      rangeSum (P.g0 k) (P.g1 k) (fun j => T2.βstar j * P.xtVec θ j)) =
      finSum (fun k : Fin P.effNg =>
        P.blockPen k T2.βstar (T2.sStar k)) - dot T2.βstar (P.xtVec θ) := by
    rw [finSum_sub, hPartLin]
  rw [hSubSplit, hPartDiff] at homGap
  have hCglobNN : 0 ≤ T2.C_coord_global := by
    unfold Tier2DualGapRegime.C_coord_global
    exact rat_div_nonneg (r_mn (r_mn (r_mn (r_nle 0 4 rfl) hnNN) (ratSq_nonneg _))
      (r_an (by decide) (r_mn (r_mn hnNN hpNN) (ratSq_nonneg T2.R.M_X)))) T2.R.hρMinPos
  have hFpSum := t2_dl_fp_sum_le T2 hsubAbs
  have hResMul := r_ml (r_mn hpNN hCglobNN) hRes2
  have hdLoAbs : (f64ValRat dLo).abs ≤ pow2Z 800 := by
    have h4u : 4 * u64 ≤ 1 := by
      unfold u64; rw [pow2Z_mul_c 4 2 (-53) (-51) rfl rfl, ← pow2Z_zero]
      exact pow2Z_le_of_le (by decide)
    have h4e : 4 * eta64 ≤ pow2Z 766 := by
      unfold eta64; rw [pow2Z_mul_c 4 2 (-1075) (-1073) rfl rfl]
      exact pow2Z_le_of_le (by decide)
    have hm := r_mr (rat_abs_nonneg (f64ValRat dualFitLo - f64ValRat omHi)) h4u
    rw [Rat.one_mul] at hm
    have h768 : 4 * pow2Z 766 ≤ pow2Z 800 := by
      rw [pow2Z_mul_c 4 2 766 768 rfl rfl]; exact pow2Z_le_of_le (by decide)
    have h3 : pow2Z 766 + pow2Z 766 + pow2Z 766 ≤ 4 * pow2Z 766 := by
      rw [show pow2Z 766 + pow2Z 766 + pow2Z 766 = 3 * pow2Z 766 by
        rw [← r_nadd 2 1 3 rfl, ← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]]
      exact r_mr (Rat.le_of_lt (pow2Z_pos 766)) (r_nle 3 4 rfl)
    have h14 : pow2Z 766 ≤ pow2Z 800 := pow2Z_le_of_le (by decide)
    rw [rat_abs_le_iff] at hsub766 ⊢
    refine ⟨?_, Rat.le_trans hdHi (Rat.le_trans hsub766.2 h14)⟩
    have hlo1 : -(pow2Z 766 + pow2Z 766 + pow2Z 766) ≤
        f64ValRat dualFitLo - f64ValRat omHi -
          4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs - 4 * eta64 := by
      rw [Rat.neg_add, Rat.neg_add, ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]
      exact r_sub_le_sub (r_sub_le_sub hsub766.1 (Rat.le_trans hm (rat_abs_le_iff.mpr hsub766))) h4e
    exact Rat.le_trans (Rat.neg_le_neg (Rat.le_trans h3 h768)) (Rat.le_trans hlo1 hdLo)
  refine ⟨hdLoAbs, ?_⟩
  unfold UnifiedProb.unifiedObj; unfold dot at homGap; dsimp only at hFitCan
  -- Assemble `unifiedObj β* s* - dLo` via `hFitCan + homGap + hdfLo + hdLo`:
  have hDloNeg : -f64ValRat dLo ≤
      -(dot P.y θ - (1 / 2) * normSq θ) + f64ValRat omHi +
      80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit + 80 * ((P.n : Rat) + 1) * eta64 +
      4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs + 4 * eta64 := by
    have h1 := Rat.neg_le_neg hdLo
    have h2 := Rat.neg_le_neg hdfLo
    have h3 : -(f64ValRat dualFitLo - f64ValRat omHi -
        4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs - 4 * eta64) =
        -f64ValRat dualFitLo + f64ValRat omHi +
        4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs + 4 * eta64 := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_neg, Rat.neg_neg, Rat.neg_neg]
    have h4 : -(dot P.y θ - (1 / 2) * normSq θ -
        80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit - 80 * ((P.n : Rat) + 1) * eta64) =
        -(dot P.y θ - (1 / 2) * normSq θ) + 80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit +
        80 * ((P.n : Rat) + 1) * eta64 := by
      rw [Rat.sub_eq_add_neg (_ - _ - _), Rat.sub_eq_add_neg (_ - _),
        Rat.neg_add, Rat.neg_add, Rat.neg_neg, Rat.neg_neg]
    rw [h3] at h1; rw [h4] at h2
    have h5 := Rat.le_trans h1 (r_ar _ (r_ar _ (r_ar _ h2)))
    have hre : -(dot P.y θ - (1 / 2) * normSq θ) +
        80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit + 80 * ((P.n : Rat) + 1) * eta64 +
        f64ValRat omHi + 4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs + 4 * eta64 =
        -(dot P.y θ - (1 / 2) * normSq θ) + f64ValRat omHi +
        80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit + 80 * ((P.n : Rat) + 1) * eta64 +
        4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs + 4 * eta64 := by ac_rfl
    rwa [hre] at h5
  have hMain := r_al ((1 / 2) * normSq (P.res T2.βstar) +
    finSum (fun k : Fin P.effNg => P.blockPen k T2.βstar (T2.sStar k))) hDloNeg
  rw [← Rat.sub_eq_add_neg] at hMain
  have hLre : (1 / 2) * normSq (P.res T2.βstar) +
      finSum (fun k : Fin P.effNg => P.blockPen k T2.βstar (T2.sStar k)) +
      (-(dot P.y θ - (1 / 2) * normSq θ) + f64ValRat omHi +
        80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit + 80 * ((P.n : Rat) + 1) * eta64 +
        4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs + 4 * eta64) =
      ((1 / 2) * normSq (P.res T2.βstar) - (dot P.y θ - (1 / 2) * normSq θ) +
        finSum (fun j : Fin P.p => T2.βstar j * P.xtVec θ j)) +
      (finSum (fun k : Fin P.effNg => P.blockPen k T2.βstar (T2.sStar k)) -
        finSum (fun j : Fin P.p => T2.βstar j * P.xtVec θ j) + f64ValRat omHi) +
      (80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit + 80 * ((P.n : Rat) + 1) * eta64 +
        4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs + 4 * eta64) := by
    let a := (1 / 2) * normSq (P.res T2.βstar)
    let b := finSum (fun k : Fin P.effNg => P.blockPen k T2.βstar (T2.sStar k))
    let c := -(dot P.y θ - (1 / 2) * normSq θ)
    let d := f64ValRat omHi
    let e := finSum (fun j : Fin P.p => T2.βstar j * P.xtVec θ j)
    let f1 := 80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit
    let f2 := 80 * ((P.n : Rat) + 1) * eta64
    let f3 := 4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs
    let f4 := 4 * eta64
    rw [Rat.sub_eq_add_neg a, Rat.sub_eq_add_neg b]
    change a + b + (c + d + f1 + f2 + f3 + f4) =
      (a + c + e) + (b + -e + d) + (f1 + f2 + f3 + f4)
    have he0 : e + -e = 0 := Rat.add_neg_cancel e
    have hsplit : (a + c + e) + (b + -e + d) = a + b + (c + d) + (e + -e) := by ac_rfl
    rw [hsplit, he0, Rat.add_zero]; ac_rfl
  rw [hLre, hFitCan] at hMain
  have hFitUb : (1 / 2) * normSq (vecSub θ (P.res T2.βstar)) ≤
      T2.boxReg.δ_res2 + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) :=
    Rat.le_trans hTriFit (r_aa hRes2 hResLip)
  have hComb := Rat.le_trans hMain (r_ar _ (r_aa hFitUb homGap))
  have hRe2 : T2.boxReg.δ_res2 +
      (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) +
      (T2.C_blk_dual * normSq (vecSub β T2.βstar) +
        (P.p : Rat) * (T2.C_coord_global * (normSq (vecSub β T2.βstar) +
          normSq (vecSub θ (P.res β))) + T2.E_coord_dual_fp) +
        (P.effNg : Rat) * (T2.E_blk_dual_fp + 28 * u64 * T2.M_conj_t2 + 4 * eta64)) +
      (80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit + 80 * ((P.n : Rat) + 1) * eta64 +
        4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs + 4 * eta64) =
      (T2.C_blk_dual + (P.p : Rat) * T2.C_coord_global +
        (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) * normSq (vecSub β T2.βstar) +
      (T2.boxReg.δ_res2 + (P.p : Rat) * T2.C_coord_global * normSq (vecSub θ (P.res β))) +
      (80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit + 80 * ((P.n : Rat) + 1) * eta64 +
        (P.p : Rat) * T2.E_coord_dual_fp +
        (P.effNg : Rat) * (T2.E_blk_dual_fp + 28 * u64 * T2.M_conj_t2 + 4 * eta64) +
        4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs + 4 * eta64) := by
    rw [Rat.mul_add (P.p : Rat), Rat.mul_add T2.C_coord_global, Rat.mul_add (P.p : Rat),
      ← Rat.mul_assoc (P.p : Rat) T2.C_coord_global,
      ← Rat.mul_assoc (P.p : Rat) T2.C_coord_global,
      Rat.add_mul (T2.C_blk_dual + _), Rat.add_mul T2.C_blk_dual]
    ac_rfl
  rw [hRe2] at hComb
  have hResComb : T2.boxReg.δ_res2 + (P.p : Rat) * T2.C_coord_global * normSq (vecSub θ (P.res β)) ≤
      (1 + (P.p : Rat) * T2.C_coord_global) * T2.boxReg.δ_res2 := by
    rw [Rat.add_mul, Rat.one_mul]; exact r_al _ hResMul
  exact Rat.le_trans hComb (r_aa (r_al _ hResComb) hFpSum)

private theorem t2_dl_loop2_step_math {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} {θ : RVec P.n} {g : Nat} (hgLt : g < P.effNg)
    {C : Fin P.effNg → Rat} {omHi ogHi omHi' : BitVec 64}
    (homAbs' : (f64ValRat omHi').abs ≤ 4 * ((P.g1 ⟨g, hgLt⟩ : Rat) / (P.p : Rat)) * T2.M_conj_t2)
    (homUb' : f64ValRat omHi' ≤ f64ValRat omHi + f64ValRat ogHi + 28 * u64 * T2.M_conj_t2 +
      4 * eta64)
    (hAddGe : f64ValRat omHi + f64ValRat ogHi ≤ f64ValRat omHi')
    (hCSum : finSum (fun k : Fin P.effNg => if k.val < g then C k else 0) ≤ f64ValRat omHi)
    (hCBd : ∀ k : Fin P.effNg, k.val < g → P.BlockConjBound k (P.xtVec θ) (C k))
    (hogSnd : P.BlockConjBound ⟨g, hgLt⟩ (P.xtVec θ) (f64ValRat ogHi))
    (homGap : finSum (fun k : Fin P.effNg => if k.val < g then
          P.blockPen k T2.βstar (T2.sStar k) - rangeSum (P.g0 k) (P.g1 k) (fun j =>
            T2.βstar j * P.xtVec θ j)
        else 0) + f64ValRat omHi ≤
      T2.C_blk_dual * finSum (fun k : Fin P.effNg => if k.val < g then
          rangeSum (P.g0 k) (P.g1 k) (fun j => ratSq (β j - T2.βstar j)) else 0) +
      (P.g0 ⟨g, hgLt⟩ : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          T2.E_coord_dual_fp) +
      (g : Rat) * (T2.E_blk_dual_fp + 28 * u64 * T2.M_conj_t2 + 4 * eta64))
    (hogGap : P.blockPen ⟨g, hgLt⟩ T2.βstar (T2.sStar ⟨g, hgLt⟩) + f64ValRat ogHi -
        rangeSum (P.g0 ⟨g, hgLt⟩) (P.g1 ⟨g, hgLt⟩) (fun j => T2.βstar j * P.xtVec θ j) ≤
      T2.C_blk_dual * rangeSum (P.g0 ⟨g, hgLt⟩) (P.g1 ⟨g, hgLt⟩) (fun j =>
        ratSq (β j - T2.βstar j)) +
      ((P.g1 ⟨g, hgLt⟩ - P.g0 ⟨g, hgLt⟩ : Nat) : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          T2.E_coord_dual_fp) +
      T2.E_blk_dual_fp) :
    (f64ValRat omHi').abs ≤
      4 * (((if hlt : g + 1 < P.effNg then P.g0 ⟨g + 1,
        hlt⟩ else P.p : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 ∧
    (∃ C' : Fin P.effNg → Rat,
      finSum (fun k : Fin P.effNg => if k.val < g + 1 then C' k else 0) ≤ f64ValRat omHi' ∧
      ∀ k : Fin P.effNg, k.val < g + 1 → P.BlockConjBound k (P.xtVec θ) (C' k)) ∧
    finSum (fun k : Fin P.effNg => if k.val < g + 1 then
          P.blockPen k T2.βstar (T2.sStar k) - rangeSum (P.g0 k) (P.g1 k) (fun j =>
            T2.βstar j * P.xtVec θ j)
        else 0) + f64ValRat omHi' ≤
      T2.C_blk_dual * finSum (fun k : Fin P.effNg => if k.val < g + 1 then
          rangeSum (P.g0 k) (P.g1 k) (fun j => ratSq (β j - T2.βstar j)) else 0) +
      ((if hlt : g + 1 < P.effNg then P.g0 ⟨g + 1, hlt⟩ else P.p : Nat) : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          T2.E_coord_dual_fp) +
      ((g + 1 : Nat) : Rat) * (T2.E_blk_dual_fp + 28 * u64 * T2.M_conj_t2 + 4 * eta64) := by
  let gF : Fin P.effNg := ⟨g, hgLt⟩
  have hgNext : (if hlt : g + 1 < P.effNg then P.g0 ⟨g + 1, hlt⟩ else P.p) = P.g1 gF :=
    t2_dl_next_g0 P gF
  let C' : Fin P.effNg → Rat := fun k => if k.val = g then f64ValRat ogHi else C k
  have hCprev : finSum (fun k : Fin P.effNg => if k.val < g then C' k else 0) =
      finSum (fun k : Fin P.effNg => if k.val < g then C k else 0) :=
    finSum_congr fun k => by
      by_cases hlt : k.val < g
      · dsimp only [C']; simp only [hlt, Nat.ne_of_lt hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
  have hCstep := finSum_prefix_step_dl g hgLt C'
  rw [hCprev] at hCstep
  have hSelf : C' gF = f64ValRat ogHi := by dsimp only [C', gF]; simp only [↓reduceIte]
  have hStepL := finSum_prefix_step_dl g hgLt (fun k => P.blockPen k T2.βstar (T2.sStar k) -
    rangeSum (P.g0 k) (P.g1 k) (fun j => T2.βstar j * P.xtVec θ j))
  have hStepD := finSum_prefix_step_dl g hgLt (fun k => rangeSum (P.g0 k) (P.g1 k) (fun j =>
    ratSq (β j - T2.βstar j)))
  have hcastSz : (P.g1 gF : Rat) = (P.g0 gF : Rat) + ((P.g1 gF - P.g0 gF : Nat) : Rat) := by
    have hlt01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
    have h := Rat.natCast_add (P.g0 gF) (P.g1 gF - P.g0 gF)
    rw [Nat.add_sub_of_le (Nat.le_of_lt hlt01)] at h; exact h
  have hcastG : ((g + 1 : Nat) : Rat) = (g : Rat) + 1 := by
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
  refine ⟨by rw [hgNext]; exact homAbs',
    ⟨C', by rw [hCstep, hSelf]; exact Rat.le_trans (r_ar (f64ValRat ogHi) hCSum) hAddGe,
      fun k hk => ?_⟩, ?_⟩
  · by_cases hlt : k.val < g
    · dsimp only [C']; simp only [Nat.ne_of_lt hlt, ↓reduceIte]; exact hCBd k hlt
    · have hkEq : k = gF := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.not_lt.mp hlt))
      rw [hkEq]; dsimp only [C', gF]; simp only [↓reduceIte]; exact hogSnd
  · rw [hgNext, hStepL, hStepD, hcastSz, hcastG]
    dsimp only [gF] at hogGap ⊢
    have h1 := r_al (finSum (fun k : Fin P.effNg => if k.val < g then
        P.blockPen k T2.βstar (T2.sStar k) -
          rangeSum (P.g0 k) (P.g1 k) (fun j => T2.βstar j * P.xtVec θ j) else 0) +
      (P.blockPen ⟨g, hgLt⟩ T2.βstar (T2.sStar ⟨g, hgLt⟩) -
        rangeSum (P.g0 ⟨g, hgLt⟩) (P.g1 ⟨g, hgLt⟩) (fun j => T2.βstar j * P.xtVec θ j))) homUb'
    have h2 := r_aa homGap hogGap
    have hLre : finSum (fun k : Fin P.effNg => if k.val < g then
          P.blockPen k T2.βstar (T2.sStar k) -
            rangeSum (P.g0 k) (P.g1 k) (fun j => T2.βstar j * P.xtVec θ j) else 0) +
        (P.blockPen ⟨g, hgLt⟩ T2.βstar (T2.sStar ⟨g, hgLt⟩) -
          rangeSum (P.g0 ⟨g, hgLt⟩) (P.g1 ⟨g, hgLt⟩) (fun j => T2.βstar j * P.xtVec θ j)) +
        (f64ValRat omHi + f64ValRat ogHi + 28 * u64 * T2.M_conj_t2 + 4 * eta64) =
        (finSum (fun k : Fin P.effNg => if k.val < g then
          P.blockPen k T2.βstar (T2.sStar k) -
            rangeSum (P.g0 k) (P.g1 k) (fun j => T2.βstar j * P.xtVec θ j) else 0) +
          f64ValRat omHi) +
        (P.blockPen ⟨g, hgLt⟩ T2.βstar (T2.sStar ⟨g, hgLt⟩) + f64ValRat ogHi -
          rangeSum (P.g0 ⟨g, hgLt⟩) (P.g1 ⟨g, hgLt⟩) (fun j => T2.βstar j * P.xtVec θ j)) +
        (28 * u64 * T2.M_conj_t2 + 4 * eta64) := by
      let s := finSum (fun k : Fin P.effNg => if k.val < g then
        P.blockPen k T2.βstar (T2.sStar k) -
          rangeSum (P.g0 k) (P.g1 k) (fun j => T2.βstar j * P.xtVec θ j) else 0)
      let bp := P.blockPen ⟨g, hgLt⟩ T2.βstar (T2.sStar ⟨g, hgLt⟩)
      let rs := rangeSum (P.g0 ⟨g, hgLt⟩) (P.g1 ⟨g, hgLt⟩) (fun j => T2.βstar j * P.xtVec θ j)
      let e1 := 28 * u64 * T2.M_conj_t2
      let e2 := 4 * eta64
      rw [Rat.sub_eq_add_neg bp rs, Rat.sub_eq_add_neg (bp + f64ValRat ogHi) rs]
      change s + (bp + -rs) + (f64ValRat omHi + f64ValRat ogHi + e1 + e2) =
        (s + f64ValRat omHi) + (bp + f64ValRat ogHi + -rs) + (e1 + e2)
      ac_rfl
    have hRre : T2.C_blk_dual * finSum (fun k : Fin P.effNg => if k.val < g then
          rangeSum (P.g0 k) (P.g1 k) (fun j => ratSq (β j - T2.βstar j)) else 0) +
        (P.g0 ⟨g, hgLt⟩ : Rat) *
          (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
            T2.E_coord_dual_fp) +
        (g : Rat) * (T2.E_blk_dual_fp + 28 * u64 * T2.M_conj_t2 + 4 * eta64) +
        (T2.C_blk_dual * rangeSum (P.g0 ⟨g, hgLt⟩) (P.g1 ⟨g, hgLt⟩)
            (fun j => ratSq (β j - T2.βstar j)) +
          ((P.g1 ⟨g, hgLt⟩ - P.g0 ⟨g, hgLt⟩ : Nat) : Rat) *
            (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
              T2.E_coord_dual_fp) +
          T2.E_blk_dual_fp) +
        (28 * u64 * T2.M_conj_t2 + 4 * eta64) =
        T2.C_blk_dual * (finSum (fun k : Fin P.effNg => if k.val < g then
          rangeSum (P.g0 k) (P.g1 k) (fun j => ratSq (β j - T2.βstar j)) else 0) +
          rangeSum (P.g0 ⟨g, hgLt⟩) (P.g1 ⟨g, hgLt⟩) (fun j => ratSq (β j - T2.βstar j))) +
        ((P.g0 ⟨g, hgLt⟩ : Rat) + ((P.g1 ⟨g, hgLt⟩ - P.g0 ⟨g, hgLt⟩ : Nat) : Rat)) *
          (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
            T2.E_coord_dual_fp) +
        ((g : Rat) + 1) * (T2.E_blk_dual_fp + 28 * u64 * T2.M_conj_t2 + 4 * eta64) := by
      rw [Rat.mul_add T2.C_blk_dual, Rat.add_mul (P.g0 ⟨g, hgLt⟩ : Rat), Rat.add_mul (g : Rat) 1,
        Rat.one_mul]
      ac_rfl
    rw [hLre] at h1; rw [← hRre]
    exact Rat.le_trans h1 (r_ar _ h2)

private def DlLoop2Inv {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (probPtr betaPtr thetaPtr outPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (Rm : Mem 64 → Prop)
    (omHi g : BitVec 64) (ml : Mem 64) : Prop :=
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  g.toNat ≤ P.effNg ∧ f64IsFinite omHi = true ∧
  (f64ValRat omHi).abs ≤
    4 * (((if hlt : g.toNat < P.effNg then P.g0 ⟨g.toNat,
      hlt⟩ else P.p : Nat) : Rat) / (P.p : Rat)) *
      T2.M_conj_t2 ∧
  ∃ outL : BwenCertOutStruct,
    outL.P_hi = out0.P_hi ∧
    (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ Rm) ml ∧
    (∃ C : Fin P.effNg → Rat,
      finSum (fun k => if k.val < g.toNat then C k else 0) ≤ f64ValRat omHi ∧
      ∀ k : Fin P.effNg, k.val < g.toNat → P.BlockConjBound k (P.xtVec θ) (C k)) ∧
    finSum (fun k : Fin P.effNg => if k.val < g.toNat then
        P.blockPen k T2.βstar (T2.sStar k) - rangeSum (P.g0 k) (P.g1 k) (fun j =>
          T2.βstar j * P.xtVec θ j)
      else 0) + f64ValRat omHi ≤
    T2.C_blk_dual * finSum (fun k : Fin P.effNg => if k.val < g.toNat then
        rangeSum (P.g0 k) (P.g1 k) (fun j => ratSq (β j - T2.βstar j)) else 0) +
    ((if hlt : g.toNat < P.effNg then P.g0 ⟨g.toNat, hlt⟩ else P.p : Nat) : Rat) *
      (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
        T2.E_coord_dual_fp) +
    (g.toNat : Rat) * (T2.E_blk_dual_fp + 28 * u64 * T2.M_conj_t2 + 4 * eta64)

private theorem t2_dl_hi2_le_900 {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {θ : RVec P.n} {hi2 : BitVec 64}
    (hθBd : ∀ i : Fin P.n, (θ i).abs ≤ T2.boxReg.M_rHat)
    (hRR870 : (P.n : Rat) * ratSq T2.boxReg.M_rHat ≤ pow2Z 870)
    (hhi2Hi : f64ValRat hi2 ≤
      normSq θ + (32 * (P.n : Rat) * u64 * ((P.n : Rat) * ratSq T2.boxReg.M_rHat) +
        32 * (P.n : Rat) * eta64)) :
    f64ValRat hi2 ≤ pow2Z 900 := by
  have hnNN : (0 : Rat) ≤ (P.n : Rat) := Rat.natCast_nonneg
  have huNN : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hn.2
  have hNormUb : normSq θ ≤ pow2Z 870 := by
    refine Rat.le_trans ?_ hRR870
    unfold normSq; rw [← finSum_const (n := P.n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le
      (by rw [rat_abs_of_nn T2.boxReg.M_rHat_nonneg]; exact hθBd i)
  have h32 : 32 * (P.n : Rat) ≤ pow2Z 25 := pow2Z_mul_c_le 32 5 20 25 rfl rfl hn20
  have h32nu : 32 * (P.n : Rat) * u64 ≤ 1 := by
    have hm := pow2Z_mul_le_z (r_mn (r_nle 0 32 rfl) hnNN) huNN h32 u64_le_pow2Z_z
      (by decide : (25 : Int) + (-53) ≤ 0)
    rwa [pow2Z_zero] at hm
  have h32ne : 32 * (P.n : Rat) * eta64 ≤ pow2Z 870 :=
    pow2Z_mul_le_z (r_mn (r_nle 0 32 rfl) hnNN) heNN h32 eta64_le_pow2Z_z (by decide)
  have hm1 : 32 * (P.n : Rat) * u64 * ((P.n : Rat) * ratSq T2.boxReg.M_rHat) ≤ pow2Z 870 := by
    have h := r_mr (r_mn hnNN (ratSq_nonneg T2.boxReg.M_rHat)) h32nu
    rw [Rat.one_mul] at h; exact Rat.le_trans h hRR870
  have hsum := Rat.le_trans hhi2Hi (r_aa hNormUb (r_aa hm1 h32ne))
  have h3le4 : pow2Z 870 + (pow2Z 870 + pow2Z 870) ≤ pow2Z 872 := by
    rw [← Rat.add_assoc, show pow2Z 870 + pow2Z 870 + pow2Z 870 = 3 * pow2Z 870 by
      rw [← r_nadd 2 1 3 rfl, ← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul],
      ← pow2Z_mul_c 4 2 870 872 rfl rfl]
    exact r_mr (Rat.le_of_lt (pow2Z_pos 870)) (r_nle 3 4 rfl)
  exact Rat.le_trans hsum (Rat.le_trans h3le4 (pow2Z_le_of_le (by decide)))

/-- **Tier-2 Completeness for `bwen_dual_lower` (`<= std3`, zero `maxHeartbeats` overrides).** -/
public theorem bwen_dual_lower_t2_comp_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64CompSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64CompSpec)
    (hGrpConj : Γ.Has "bwen_group_conj_hi" bwenGroupConjHiT2CompSpec) :
    ∀ xs m Q X, bwenDualLowerT2CompSpec xs m Q X → Func.wp Γ bwen_dual_lower_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, T2, betaWs, thetaWs, out0, Rm, hm, hVal, hbetaNe, hbetaL, hthetaL,
      hBetaFin, hBoxFeas, hIdent, hβNear, hIdentFp, hThetaBd, hQ⟩
  unfold Func.wp bwen_dual_lower_body; dsimp only
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hQp : BoxP _ := ⟨hQ⟩; clear hQ
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hPngPos : 0 < P.ng := T2.hngPos
  have hngNe0 : ps.nGroups ≠ 0#64 := fun h => by
    have h0 : ps.nGroups.toNat = 0 := by rw [h]; rfl
    exact Nat.ne_of_gt hPngPos (hPng.symm.trans h0)
  have hngEqF : (ps.nGroups == 0#64) = false := beq_eq_false_iff_ne.mpr hngNe0
  have hEffEq : P.effNg = P.ng := by
    unfold UnifiedProb.effNg
    have hne : (P.ng == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hPngPos)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hn1 := P.hn.1; have hnM := P.hn.2; have hpM := P.hp.2
  have hnLt64 : ps.n.toNat < 2 ^ 64 := hPn.symm ▸ Nat.lt_of_le_of_lt hnM (by decide)
  have hnMax : ps.n.toNat ≤ 1048576 := hPn.symm ▸ hnM
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hYVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMrH222 := (t2_pow2_bounds T2).2.1
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z hnM
  have hnNN : (0 : Rat) ≤ (P.n : Rat) := Rat.natCast_nonneg
  have hYR870 : (ps.n.toNat : Rat) * T2.R.M_y * T2.boxReg.M_rHat ≤ pow2Z 870 := by
    rw [hPn]
    have h1 := pow2Z_mul_le_z hnNN T2.R.hMy hn20 T2.R.hNoOverflow.2.1
      (by decide : (20 : Int) + 100 ≤ 120)
    have h2 := pow2Z_mul_le_z (r_mn hnNN T2.R.hMy) T2.boxReg.M_rHat_nonneg h1 hMrH222
      (by decide : (120 : Int) + 222 ≤ 342)
    exact Rat.le_trans h2 (pow2Z_le_of_le (by decide))
  have hRR870 : (ps.n.toNat : Rat) * ratSq T2.boxReg.M_rHat ≤ pow2Z 870 := by
    rw [hPn]
    have h1 := pow2Z_mul_le_z T2.boxReg.M_rHat_nonneg T2.boxReg.M_rHat_nonneg hMrH222 hMrH222
      (by decide : (222 : Int) + 222 ≤ 444)
    have h2 := pow2Z_mul_le_z hnNN (ratSq_nonneg _) hn20 h1
      (by decide : (20 : Int) + 444 ≤ 464)
    exact Rat.le_trans h2 (pow2Z_le_of_le (by decide))
  have hm0 : DlMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 Rm mem := hm
  clear hm
  fsteps_straight
  refine wp_dl_ld_prob 0 ps.n hm0 (BitVec.add_zero probPtr).symm (by decide) rfl ?_
  fsteps_straight
  -- Loop 1: verify finiteness of `theta[0..n)`
  refine wp_loop_inv_same (ts := [i64]) (fun (i, ()) => i.toNat ≤ P.n)
    (fun (i, ()) => P.n - i.toNat)
    (fun Jt hJt => by fsteps_straight; exact hJt (0#64, ()) (Nat.zero_le _))
    (fun Jt (i, ()) hiLe ihT => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hiLtB => ?_) (fun _ => ?_)
  · have hiLtN : i.toNat < ps.n.toNat := decide_eq_true_iff.mp hiLtB
    have hiLt : i.toNat < P.n := hPn ▸ hiLtN
    have hiT : i.toNat < thetaWs.length := hthetaL.symm ▸ hiLt
    fsteps_straight
    refine wp_dl_ld_theta i hm0 rfl hiT ?_; fsteps_straight
    have hgt := getElem_eq_getD thetaWs 0#64 hiT rfl
    refine wp_jnz_t (expMask_bne_true (hgt.symm ▸ (hThetaBd ⟨i.toNat, hiLt⟩).1)) ?_
    fsteps_straight
    have hst := bv64_step_le_dl hiLtN (hPn.symm ▸ Nat.le_refl _) hnM
    exact ihT (i + 1, ()) (hPn ▸ hst.2.1) (hPn ▸ hst.2.2)
  · fsteps_straight
    refine wp_dl_ld_prob 4 ps.pY hm0 rfl (by decide) rfl ?_; fsteps_straight
    have hmDot : (cell64 (outPtr + 32#64) out0.tmp_lo ⋆ cell64 (outPtr + 40#64) out0.tmp_hi ⋆
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          BwenCertOutRest outPtr out0 ⋆ Rm)) mem := by
      have hm' := hm0; unfold DlMem at hm'
      rw [bwenCertOutMem_split_tmp_t2] at hm'; exact fperm% hm'
    have hYT : ∀ mR,
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          BwenCertOutRest outPtr out0 ⋆ Rm) mR →
        (∃ Ra, (array64 ps.pY pb.yWs ⋆ Ra) mR) ∧ (∃ Rb, (array64 thetaPtr thetaWs ⋆ Rb) mR) :=
      fun mR hmR =>
        ⟨by unfold ProbMem at hmR; exact ⟨_, fperm% hmR⟩, ⟨_, fperm% hmR⟩⟩
    refine head_wp_call (vs := (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
      (hDot (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) mem _ X
        ⟨pb.yWs, thetaWs, out0.tmp_lo, out0.tmp_hi, _, T2.R.M_y, T2.boxReg.M_rHat, hmDot, hYT,
          hYLen.trans hPn.symm, hthetaL.trans hPn.symm, hPn.symm ▸ hn1, hnMax,
          T2.R.hMy, T2.boxReg.M_rHat_nonneg, hYR870,
          fun i => by
            have hiP : i.val < P.n := hPn ▸ i.isLt
            have hYi := hYVal ⟨i.val, hiP⟩; have hTi := hThetaBd ⟨i.val, hiP⟩
            exact ⟨hYi.1, by rw [hYi.2]; exact T2.R.hy ⟨i.val, hiP⟩, hTi.1, hTi.2.1⟩,
          fun lo1 hi1 m1 hm1 hlo1F _ hlo1Lo hlo1Hi _ _ => ?_⟩)
    let out1 : BwenCertOutStruct := { out0 with tmp_lo := lo1, tmp_hi := hi1 }
    have hm1 : DlMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out1 Rm m1 := by
      unfold DlMem; rw [← bwenCertOutMem_join_tmp_t2 outPtr out0 lo1 hi1]; exact fperm% hm1
    rw [dot_eq_prob_y_t2 (fun i => (hYVal i).2) hPn] at hlo1Lo hlo1Hi; rw [hPn] at hlo1Lo
    fsteps_straight; refine wp_jnz_t rfl ?_; fsteps_straight
    refine wp_dl_ld_out 4 lo1 hm1 rfl (by decide) rfl ?_; fsteps_straight
    have hmNorm : (cell64 (outPtr + 32#64) out1.tmp_lo ⋆ cell64 (outPtr + 40#64) out1.tmp_hi ⋆
        array64 thetaPtr thetaWs ⋆
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
          BwenCertOutRest outPtr out1 ⋆ Rm)) m1 := by
      have hm' := hm1; unfold DlMem at hm'
      rw [bwenCertOutMem_split_tmp_t2] at hm'; exact fperm% hm'
    refine head_wp_call (vs := (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
      (hNorm (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) m1 _ X
        ⟨thetaWs, out1.tmp_lo, out1.tmp_hi, _, T2.boxReg.M_rHat, hmNorm,
          hthetaL.trans hPn.symm, hPn.symm ▸ hn1, hnMax, T2.boxReg.M_rHat_nonneg, hRR870,
          fun i => ⟨(hThetaBd ⟨i.val, hPn ▸ i.isLt⟩).1, (hThetaBd ⟨i.val, hPn ▸ i.isLt⟩).2.1⟩,
          fun lo2 hi2 m2 hm2 _ hhi2F _ _ hhi2Lo hhi2Hi => ?_⟩)
    let out2 : BwenCertOutStruct := { out1 with tmp_lo := lo2, tmp_hi := hi2 }
    have hm2 : DlMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out2 Rm m2 := by
      unfold DlMem; rw [← bwenCertOutMem_join_tmp_t2 outPtr out1 lo2 hi2]; exact fperm% hm2
    rw [normSq_congr_dim_t2 hPn thetaWs] at hhi2Lo hhi2Hi; rw [hPn] at hhi2Hi
    have hhi2NN : 0 ≤ f64ValRat hi2 := Rat.le_trans (normSq_nonneg θ) hhi2Lo
    have hRR870' : (P.n : Rat) * ratSq T2.boxReg.M_rHat ≤ pow2Z 870 := by rwa [hPn] at hRR870
    have hhi2_900 : f64ValRat hi2 ≤ pow2Z 900 :=
      t2_dl_hi2_le_900 T2 (fun i => (hThetaBd i).2.1) hRR870' hhi2Hi
    fsteps_straight; refine wp_jnz_t rfl ?_; fsteps_straight
    refine wp_dl_ld_out 5 hi2 hm2 rfl (by decide) rfl ?_; fsteps_straight
    refine head_wp_call (vs := (hi2, ())) rfl
      (hSqrtHi (hi2, ()) m2 _ X ⟨hhi2F, hhi2NN, hhi2_900,
        fun tauHi htauF htauNN htauSq0 htauSqrtUb => ?_⟩)
    have hFit := DualLowerCompMath.dualLowerComp_fit_ub T2.boxReg (fun i => (hThetaBd i).2.1)
      hlo1Lo hlo1Hi hhi2Lo hhi2Hi htauNN htauSqrtUb
    fsteps_straight
    refine head_wp_call (vs := (0x3FE0000000000000#64, hi2, ())) rfl
      (hMulHi (0x3FE0000000000000#64, hi2, ()) m2 _ X
        ⟨f64IsFinite_half, hhi2F, by rw [f64ValRat_half]; exact hFit.2.1,
          fun halfTt hhalfF hhalfGe hhalfLe => ?_⟩)
    rw [f64ValRat_half] at hhalfGe hhalfLe
    obtain ⟨hdiff950, hStepDf⟩ := hFit.2.2 halfTt hhalfGe hhalfLe
    fsteps_straight
    refine head_wp_call (vs := (lo1, halfTt, ())) rfl
      (hSubLo (lo1, halfTt, ()) m2 _ X ⟨hlo1F, hhalfF, hdiff950,
        fun dualFitLo hdfF hdfGe hdfLe => ?_⟩)
    obtain ⟨hdfUb, hdfLo, hdfAbs⟩ := hStepDf dualFitLo hdfGe hdfLe
    fsteps_straight
    refine wp_join0_same_eb False (fun _ _ => ?_) (fun _ hF => False.elim hF)
    fsteps_straight; refine wp_jnz_t (expMask_bne_true hdfF) ?_; fsteps_straight
    refine wp_jnz_t (expMask_bne_true htauF) ?_; fsteps_straight
    refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.effNg)
      (fun Jng hJng => by
        fsteps_straight
        refine wp_dl_ld_prob 2 ps.nGroups hm2 rfl (by decide) rfl ?_; fsteps_straight
        refine wp_jnz_f hngEqF ?_; fsteps_straight
        refine wp_dl_ld_prob 2 ps.nGroups hm2 rfl (by decide) rfl ?_; fsteps_straight
        exact hJng (ps.nGroups, ()) (hPng.trans hEffEq.symm))
      (fun _ (ng, ()) hngEq => ?_)
    dsimp only [Blocks.get] at *; fsteps_straight
    -- Loop 2 (`g < ng = P.effNg`): call `bwen_group_conj_hi` for each block!
    refine wp_loop_inv (ts := [f64, i64])
      (fun (omHi, g, ()) ml =>
        DlLoop2Inv T2 probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 Rm omHi g ml)
      (fun (_, g, ()) _ => P.effNg - g.toNat)
      (fun Jg hJg => by
        fsteps_straight
        have hEffPos : 0 < P.effNg := hEffEq.symm ▸ hPngPos
        have h0sum : finSum (fun _ : Fin P.effNg => (0 : Rat)) = 0 := by
          rw [finSum_const, Rat.mul_zero]
        have hg00 : P.g0 ⟨0, hEffPos⟩ = 0 := P.hgPtr0
        refine hJg (0#64, 0#64, ()) m2
          ⟨Nat.zero_le _, f64IsFinite_zero, ?_, out2, rfl, hm2,
            ⟨fun _ => 0, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩, ?_⟩
        · have h0bv : (0#64 : BitVec 64).toNat = 0 := rfl
          simp only [h0bv, hEffPos, ↓reduceDIte, hg00, f64ValRat_zero,
            show (0 : Rat).abs = 0 by decide, show ((0 : Nat) : Rat) = 0 from rfl,
            r_zero_div, Rat.mul_zero, Rat.zero_mul]; exact Rat.le_refl
        · change finSum (fun k : Fin P.effNg =>
            if k.val < 0 then (0 : Rat) else 0) ≤ f64ValRat 0#64
          simp only [Nat.not_lt_zero, ↓reduceIte, h0sum, f64ValRat_zero]; exact Rat.le_refl
        · have h0bv : (0#64 : BitVec 64).toNat = 0 := rfl
          simp only [h0bv, Nat.not_lt_zero, ↓reduceIte, h0sum, hEffPos, ↓reduceDIte, hg00,
            f64ValRat_zero, show ((0 : Nat) : Rat) = 0 from rfl,
            Rat.add_zero, Rat.mul_zero, Rat.zero_mul]; exact Rat.le_refl)
      (fun Jg (omHi, g, ()) ml hinvG ihG => ?_)
    rcases hinvG with ⟨hgLe, homF, homAbs, outL, hpL, hml, ⟨C, hCSum, hCBd⟩, homGap⟩
    fsteps_straight
    refine wp_jnz_split (fun hgLtB => ?_) (fun hgGeB => ?_)
    · have hgLtNg : g.toNat < ng.toNat := decide_eq_true_iff.mp hgLtB
      have hgLt : g.toNat < P.effNg := hngEq ▸ hgLtNg
      let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
      simp only [hgLt, ↓reduceDIte] at homAbs homGap
      fsteps_straight
      refine head_wp_call (vs := (probPtr, g, betaPtr, thetaPtr, outPtr, tauHi, ())) rfl
        (hGrpConj (probPtr, g, betaPtr, thetaPtr, outPtr, tauHi, ()) ml _ X
          ⟨ps, pb, P, T2, hgLt, betaWs, thetaWs, outL, Rm, hml,
            hVal, hbetaNe, hbetaL, hthetaL,
            hBetaFin, hBoxFeas, hIdent, hβNear, hIdentFp, hThetaBd, htauF, htauNN,
            Rat.le_trans hhi2Lo htauSq0, hFit.1,
            fun ogHi outL' ml' _ hp' _ _ _ _ _ hml' hogF hogSnd hogAbs hogGap => ?_⟩)
      have hAddStep := t2_dl_om_add_step T2 gF homAbs hogAbs
      fsteps_straight; refine wp_jnz_t (expMask_bne_true hogF) ?_; fsteps_straight
      refine head_wp_call (vs := (omHi, ogHi, ())) rfl
        (hAddHi (omHi, ogHi, ()) ml' _ X ⟨homF, hogF, hAddStep.1,
          fun omHi' homF' homGe' homLe' => ?_⟩)
      obtain ⟨homAbs', homUb'⟩ := hAddStep.2 omHi' homGe' homLe'
      fsteps_straight; refine wp_jnz_t (expMask_bne_true homF') ?_; fsteps_straight
      have hst := bv64_step_le_dl hgLtNg (hngEq.symm ▸ hEffEq ▸ P.hng) hpM
      have hStep := t2_dl_loop2_step_math T2 hgLt homAbs' homUb' homGe' hCSum hCBd hogSnd
        homGap hogGap
      refine ihG (omHi', g + 1, ()) ml' (hngEq ▸ hst.2.1) ?_
      dsimp only
      refine ⟨hst.1.symm ▸ Nat.succ_le_of_lt hgLt, homF', hst.1.symm ▸ hStep.1,
        outL', hp'.trans hpL, hml', hst.1.symm ▸ hStep.2.1, hst.1.symm ▸ hStep.2.2⟩
    · -- Exit Loop 2 (`g = P.effNg`): `dLo = f64_sub_lo(dualFitLo, omHi)`!
      have hgEq : g.toNat = P.effNg := hngEq ▸ eq_of_le_of_not_ult (hngEq.symm ▸ hgLe) hgGeB
      rw [hgEq] at homAbs hCSum hCBd homGap
      simp only [Nat.lt_irrefl, ↓reduceDIte] at homAbs homGap
      have homAbs4 : (f64ValRat omHi).abs ≤ 4 * T2.M_conj_t2 := by
        have hpNe : (P.p : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_lt_natCast.mpr P.hp.1)
        have h1 : (P.p : Rat) / (P.p : Rat) = 1 := by
          rw [Rat.div_def, Rat.mul_inv_cancel _ hpNe]
        rwa [h1, Rat.mul_one] at homAbs
      rw [t2_dl_prefix_eq_full] at hCSum
      rw [t2_dl_prefix_eq_full, t2_dl_prefix_eq_full] at homGap
      have hFin := t2_dl_final_step T2 (fun i => (hThetaBd i).2.2) hdfUb hdfLo hdfAbs homAbs4 homGap
      fsteps_straight
      refine head_wp_call (vs := (dualFitLo, omHi, ())) rfl
        (hSubLo (dualFitLo, omHi, ()) ml _ X ⟨hdfF, homF, hFin.1,
          fun dLo hdF hdGe hdLe => ?_⟩)
      obtain ⟨hdAbs, hGapFinal⟩ := hFin.2 dLo hdGe hdLe
      fsteps_straight; refine wp_jnz_t (expMask_bne_true hdF) ?_; fsteps_straight
      refine wp_dl_st_out0 hml rfl fun mF hmF => ?_; fsteps_straight
      let outF : BwenCertOutStruct := { outL with D_lo := dLo }
      refine hQp.unbox outF mF hpL hmF hdF hdAbs ?_ hGapFinal
      exact ⟨C, Rat.le_trans hdLe (r_sub_le_sub hdfUb hCSum), fun k => hCBd k k.isLt⟩

#assert_std3 bwen_dual_lower_t2_comp_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2DualLowerComp
