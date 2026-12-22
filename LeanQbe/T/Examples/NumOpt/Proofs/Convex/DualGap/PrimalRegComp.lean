/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.PrimalRegComp`: Regularizer & Final `P_hi` Completeness (`<= std3`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalRegComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalCompMath
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp.Kit (loadVal_f64_arr64_mul8
  regime_res_abs_le store_array64_f64 wp_ld)

/-! ## 0. Zero-Bloat Local Rat, Nat, Separation, & Direct WP Helpers -/

private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans ((Rat.add_le_add_right (c := c)).mpr h1) ((Rat.add_le_add_left (c := b)).mpr h2)

private theorem r_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := r_add_le ha hb; rwa [Rat.add_zero] at h

private theorem r_le_add_of_nonneg_right {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := (Rat.add_le_add_left (c := a)).mpr hb; rwa [Rat.add_zero] at h

private theorem r_le_add_of_nonneg_left {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  rw [Rat.add_comm]; exact r_le_add_of_nonneg_right ha

private theorem r_neg_le_neg {a b : Rat} (h : a ≤ b) : -b ≤ -a := by
  have h1 := (Rat.add_le_add_right (c := -a)).mpr h
  rw [Rat.add_neg_cancel] at h1
  have h2 := (Rat.add_le_add_left (c := -b)).mpr h1
  rwa [Rat.add_zero, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add] at h2

private theorem r_neg_nonneg_of_nonpos {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := r_neg_le_neg h; rwa [Rat.neg_zero] at h1

private theorem r_le_of_neg_le {a b : Rat} (h : -b ≤ a) : -a ≤ b := by
  have h1 := r_neg_le_neg h; rwa [Rat.neg_neg] at h1

private theorem r_lt_of_le_ne {a b : Rat} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  Rat.not_le.mp fun hba => hne (Rat.le_antisymm hle hba)

private theorem r_not_le_of_lt {a b : Rat} (h : a < b) : ¬(b ≤ a) :=
  Rat.not_le.mpr h

private theorem r_le_of_not_lt {a b : Rat} (h : ¬(a < b)) : b ≤ a :=
  Rat.not_lt.mp h

private theorem bv64_add1_lt_dim {j : BitVec 64} {n : Nat}
    (hj : j.toNat < n) (hn : n ≤ bwenMaxDim) : (j + 1#64).toNat = j.toNat + 1 :=
  bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.le_trans hj hn) (by decide))

private theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨ht, he⟩

private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

private theorem wp_join_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ xs, P xs → wp Γ Q X (cont xs) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) entry) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => hentry J (fun xs hP => hJ xs m (hbody xs hP))

private theorem wp_join0_eb {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [] → Expr Val Cont rs} {entry : Tup Cont [[]] → Expr Val Cont rs}
    (P : Prop)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m)
    (hbody : P → wp Γ Q X (cont ()) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) entry) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => hentry J (fun hP => hJ () m (hbody hP))

private theorem r_half_le_self {a : Rat} (ha : 0 ≤ a) : a / 2 ≤ a := by
  have hnn : 0 ≤ a / 2 := rat_div_nonneg ha (by decide : (0 : Rat) < 2)
  have h2 : a / 2 + a / 2 = a := by
    rw [Rat.div_def, ← Rat.add_mul,
      show a + a = a * 2 by
        change a + a = a * ((1 + 1 : Nat) : Rat)
        rw [Rat.natCast_add]; change a + a = a * (1 + 1); rw [Rat.mul_add, Rat.mul_one],
      Rat.mul_assoc, Rat.mul_inv_cancel (2 : Rat) (by decide), Rat.mul_one]
  have h3 := r_le_add_of_nonneg_right (a := a / 2) hnn
  rwa [h2] at h3

private theorem wp_group_t {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs m', wp Γ Q X (cont xs) m' → J xs m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) entry) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J hJ

private theorem sep_lc (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem sep_pull_3 {A0 A1 A2 A3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R)))) m) : (A3 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ R)))) m := by
  rw [sep_lc A2 A3, sep_lc A1 A3, sep_lc A0 A3] at h; exact h

private theorem sep_pull_4 {A0 A1 A2 A3 A4 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R))))) m) : (A4 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R))))) m := by
  rw [sep_lc A3 A4, sep_lc A2 A4, sep_lc A1 A4, sep_lc A0 A4] at h; exact h

private theorem sep_pull_5 {A0 A1 A2 A3 A4 A5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ R)))))) m) :
    (A5 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R)))))) m := by
  rw [sep_lc A4 A5, sep_lc A3 A5, sep_lc A2 A5, sep_lc A1 A5, sep_lc A0 A5] at h; exact h

private theorem sep_pull_9 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ R)))))))))) m) :
    (A9 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R)))))))))) m := by
  rw [sep_lc A8 A9, sep_lc A7 A9, sep_lc A6 A9, sep_lc A5 A9, sep_lc A4 A9,
    sep_lc A3 A9, sep_lc A2 A9, sep_lc A1 A9, sep_lc A0 A9] at h; exact h

private theorem sep_pull_12 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop} :
    (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ R) =
      (A12 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆
        (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ (A11 ⋆ R))))))))))))) := by
  simp only [sep_assoc]
  rw [sep_lc A11 A12, sep_lc A10 A12, sep_lc A9 A12, sep_lc A8 A12, sep_lc A7 A12,
    sep_lc A6 A12, sep_lc A5 A12, sep_lc A4 A12, sep_lc A3 A12, sep_lc A2 A12,
    sep_lc A1 A12, sep_lc A0 A12]

private theorem fcmp_gt_zero_false_eq_zero {w : BitVec 64} {r : Rat}
    (hf : f64IsFinite w = true) (hv : f64ValRat w = r) (hnn : 0 ≤ r)
    (hcf : fcmpLeaf .gt .d w 0#64 = false) : r = 0 := by
  by_cases h0 : r = 0
  · exact h0
  · exfalso
    have hgt : 0 < f64ValRat w := hv.symm ▸ r_lt_of_le_ne hnn (Ne.symm h0)
    have h1 := (fcmpLeaf_gt_zero_iff hf).mpr hgt
    rw [h1] at hcf; cases hcf

private theorem fcmp_ne_zero_false_eq_zero {w : BitVec 64} {r : Rat}
    (hf : f64IsFinite w = true) (hv : f64ValRat w = r)
    (hcf : fcmpLeaf .ne .d w 0#64 = false) : r = 0 := by
  by_cases h0 : r = 0
  · exact h0
  · exfalso; have h1 := (fcmpLeaf_ne_zero_iff hf).mpr (hv.symm ▸ h0)
    rw [h1] at hcf; cases hcf

private theorem pu_reg_l1_zero_step {lp ln b base reg Mreg Mρ : Rat} {j : Nat}
    (hLp0 : 0 < b → lp = 0) (hLn0 : b < 0 → ln = 0) (hMreg : 0 ≤ Mreg) (hMρ : 0 ≤ Mρ)
    (hLo : base ≤ reg)
    (hUb : reg ≤ base + (j : Rat) * (48 * u64 * Mreg + 32 * (Mρ + 1) * eta64)) :
    base + (lp * ratPosPart b + ln * ratNegPart b) ≤ reg ∧
    reg ≤ base + (lp * ratPosPart b + ln * ratNegPart b) +
      (j : Rat) * (48 * u64 * Mreg + 32 * (Mρ + 1) * eta64) +
      20 * u64 * Mreg + 12 * (Mρ + 1) * eta64 := by
  have hz : lp * ratPosPart b + ln * ratNegPart b = 0 := by
    unfold ratPosPart ratNegPart
    by_cases hgt : 0 < b
    · simp only [Rat.le_of_lt hgt, r_not_le_of_lt hgt, ↓reduceIte, hLp0 hgt,
        Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
    · by_cases hlt : b < 0
      · simp only [r_not_le_of_lt hlt, Rat.le_of_lt hlt, ↓reduceIte, hLn0 hlt,
          Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
      · have h0 : b = 0 := Rat.le_antisymm (r_le_of_not_lt hgt) (r_le_of_not_lt hlt)
        simp only [h0, Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero]
  have h1 : 0 ≤ 20 * u64 * Mreg :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos)) hMreg
  have h2 : 0 ≤ 12 * (Mρ + 1) * eta64 :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) (r_add_nonneg hMρ (by decide)))
      (Rat.le_of_lt eta64_pos)
  rw [hz, Rat.add_zero]
  exact ⟨hLo, Rat.le_trans hUb (Rat.le_trans (r_le_add_of_nonneg_right h1)
    (r_le_add_of_nonneg_right h2))⟩

private theorem pu_reg_rho_zero_step {base l1 rho b reg1 Mreg Mρ : Rat} {j : Nat}
    (hZero : (rho / 2) * ratSq b = 0) (hMreg : 0 ≤ Mreg) (hMρ : 0 ≤ Mρ)
    (hLo : base + l1 ≤ reg1)
    (hUb : reg1 ≤ base + l1 + (j : Rat) * (48 * u64 * Mreg + 32 * (Mρ + 1) * eta64) +
      20 * u64 * Mreg + 12 * (Mρ + 1) * eta64) :
    base + (l1 + (rho / 2) * ratSq b) ≤ reg1 ∧
    reg1 ≤ base + (l1 + (rho / 2) * ratSq b) +
      ((j + 1 : Nat) : Rat) * (48 * u64 * Mreg + 32 * (Mρ + 1) * eta64) := by
  have h1 : 0 ≤ u64 * Mreg := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMreg
  have h2 : 0 ≤ (Mρ + 1) * eta64 :=
    Rat.mul_nonneg (r_add_nonneg hMρ (by decide)) (Rat.le_of_lt eta64_pos)
  have hCast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by
    rw [Rat.natCast_add]; rfl
  rw [hZero, Rat.add_zero, hCast, Rat.add_mul, Rat.one_mul]
  refine ⟨hLo, Rat.le_trans hUb ?_⟩
  have h20 : 20 * u64 * Mreg ≤ 48 * u64 * Mreg := by
    rw [Rat.mul_assoc 20, Rat.mul_assoc 48]
    exact Rat.mul_le_mul_of_nonneg_right (by decide) h1
  have h12 : 12 * (Mρ + 1) * eta64 ≤ 32 * (Mρ + 1) * eta64 := by
    rw [Rat.mul_assoc 12, Rat.mul_assoc 32]
    exact Rat.mul_le_mul_of_nonneg_right (by decide) h2
  have hsum : 20 * u64 * Mreg + 12 * (Mρ + 1) * eta64 ≤
      48 * u64 * Mreg + 32 * (Mρ + 1) * eta64 := r_add_le h20 h12
  rw [Rat.add_assoc (base + l1 + _), ← Rat.add_assoc (base + l1)]
  exact (Rat.add_le_add_left (c := base + l1 +
    (j : Rat) * (48 * u64 * Mreg + 32 * (Mρ + 1) * eta64))).mpr hsum

private theorem pu_reg_l1_pos_post {lp ln b base reg1 e1 e2 e3 : Rat} (hbPos : 0 < b)
    (hLo1 : base + lp * b ≤ reg1) (hUb1 : reg1 ≤ base + lp * b + e1 + e2 + e3) :
    base + (lp * ratPosPart b + ln * ratNegPart b) ≤ reg1 ∧
    reg1 ≤ base + (lp * ratPosPart b + ln * ratNegPart b) + e1 + e2 + e3 := by
  have heq : lp * ratPosPart b + ln * ratNegPart b = lp * b := by
    unfold ratPosPart ratNegPart
    simp only [Rat.le_of_lt hbPos, r_not_le_of_lt hbPos, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
  rw [heq]; exact ⟨hLo1, hUb1⟩

private theorem pu_reg_l1_neg_post {lp ln b base reg1 e1 e2 e3 : Rat} (hbNeg : b < 0)
    (hLo1 : base + ln * -b ≤ reg1) (hUb1 : reg1 ≤ base + ln * -b + e1 + e2 + e3) :
    base + (lp * ratPosPart b + ln * ratNegPart b) ≤ reg1 ∧
    reg1 ≤ base + (lp * ratPosPart b + ln * ratNegPart b) + e1 + e2 + e3 := by
  have heq : lp * ratPosPart b + ln * ratNegPart b = ln * -b := by
    unfold ratPosPart ratNegPart
    simp only [r_not_le_of_lt hbNeg, Rat.le_of_lt hbNeg, ↓reduceIte, Rat.mul_zero, Rat.zero_add]
  rw [heq]; exact ⟨hLo1, hUb1⟩

public section
c0_subexpr! puResSub from bwen_primal_upper_body at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF]

c0_subexpr! puFitSub from puResSub at
  [to_group, body 0, to_jnz, jnzF]

c0_subexpr! puRegSub from puFitSub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_jnz, jnzT, to_group, body 0]
end

private c0_subexpr_slice! puRegHeadSlice from puRegSub at []
  cut [kInner at [to_group, body 0, to_group, body 0, to_jnz, jnzT,
    to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]]

private c0_subexpr! puGrpInnerSub from puRegSub at
  [to_group, body 0, to_group, body 0, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

@[expose] public def PuMem (probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs rWs aWs : List (BitVec 64))
    (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆
    array64 betaPtr betaWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
    array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
      out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R) m

private theorem regime_pen_coord_bd {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hBox : B.BoxFeas β) (c : Fin p) :
    0 ≤ B.penCoord c (β c) ∧ B.penCoord c (β c) ≤ R.M_lam * R.M_β + R.M_ρ * ratSq R.M_β := by
  have h1 := R.hlam c; have h2 := R.hlamNN c; have h3 := R.hrhoHi c; have h4 := B.hrho c
  have h5 : (β c).abs ≤ R.M_β := by
    have ⟨hl, hh⟩ := hBox c; have ⟨hlB, hhB⟩ := R.hbox c
    rw [rat_abs_le_iff] at hlB hhB ⊢
    exact ⟨Rat.le_trans hlB.1 hl, Rat.le_trans hh hhB.2⟩
  have h5i := rat_abs_le_iff.mp h5
  have hpos : 0 ≤ ratPosPart (β c) ∧ ratPosPart (β c) ≤ R.M_β := by
    unfold ratPosPart; split
    · exact ⟨by assumption, h5i.2⟩
    · exact ⟨Rat.le_refl, R.hMβ⟩
  have hneg : 0 ≤ ratNegPart (β c) ∧ ratNegPart (β c) ≤ R.M_β := by
    unfold ratNegPart; split
    · exact ⟨r_neg_nonneg_of_nonpos (by assumption), r_le_of_neg_le h5i.1⟩
    · exact ⟨Rat.le_refl, R.hMβ⟩
  have hlpB : B.lamPos c * ratPosPart (β c) ≤ R.M_lam * R.M_β :=
    rat_mul_le_mul h2.1 hpos.1 h1.1 hpos.2
  have hlnB : B.lamNeg c * ratNegPart (β c) ≤ R.M_lam * R.M_β :=
    rat_mul_le_mul h2.2 hneg.1 h1.2 hneg.2
  have hl1 : B.lamPos c * ratPosPart (β c) + B.lamNeg c * ratNegPart (β c) ≤ R.M_lam * R.M_β := by
    unfold ratPosPart at hlpB ⊢; unfold ratNegPart at hlnB ⊢
    by_cases h0 : 0 ≤ β c
    · by_cases h0' : β c ≤ 0
      · have hz : β c = 0 := Rat.le_antisymm h0' h0
        rw [hz]; simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero]
        exact Rat.mul_nonneg R.hMlam R.hMβ
      · simp only [h0, h0', ↓reduceIte] at hlpB ⊢
        rwa [Rat.mul_zero, Rat.add_zero]
    · have h0' : β c ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h0)
      simp only [h0, h0', ↓reduceIte] at hlnB ⊢
      rwa [Rat.mul_zero, Rat.zero_add]
  have hb2 : ratSq (β c) ≤ ratSq R.M_β :=
    rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq R.M_β, ite_eq_left R.hMβ]; exact h5)
  have hrB : (B.rho c / 2) * ratSq (β c) ≤ R.M_ρ * ratSq R.M_β := by
    have hm := rat_mul_le_mul h4 (ratSq_nonneg _) h3 hb2
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (r_half_le_self h4) (ratSq_nonneg _)) hm
  have hnn1 := Rat.mul_nonneg h2.1 hpos.1
  have hnn2 := Rat.mul_nonneg h2.2 hneg.1
  have hnn3 := Rat.mul_nonneg (rat_div_nonneg h4 (by decide : (0 : Rat) < 2)) (ratSq_nonneg (β c))
  unfold BwenProblem.penCoord
  exact ⟨r_add_nonneg (r_add_nonneg hnn1 hnn2) hnn3, r_add_le hl1 hrB⟩

private theorem pu_grp_inner_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr reg_hi g g0 g1 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64} {J5 : Cont [i64, f64, i64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hg0Eq : g0 = 0#64) (hg1Eq : g1.toNat = P.p) (hg0 : g = 0#64)
    (hreg0 : reg_hi = 0#64)
    (hJ5 : ∀ (j5 : BitVec 64) (regF : BitVec 64),
      f64IsFinite regF = true →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      finSum (fun c => B.penCoord c (β c)) ≤ f64ValRat regF →
      f64ValRat regF ≤ finSum (fun c => B.penCoord c (β c)) +
        (P.p : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64) →
      J5 (j5, regF, 1#64, ()) m3) :
    wp Γ Q X (puGrpInnerSub probPtr betaPtr (J5, ()) reg_hi g g0 g1 0#32 0#64) m3 := by
  unfold puGrpInnerSub
  subst hg0Eq hg0 hreg0
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  rcases hVal with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hlpL, hlnL, hrhoL, _, _, _, _, _, hC, _,
    _⟩
  have hp1 := P.hp.1; have hpM := P.hp.2
  have hMreg625 := regime_M_reg_le_625 Reg
  have hβBd : ∀ c : Fin P.p, (β c).abs ≤ Reg.M_β := fun c => by
    have ⟨hloC, hhiC⟩ := hBoxFeas c; have ⟨hlB, hhB⟩ := Reg.hbox c
    rw [rat_abs_le_iff] at hlB hhB ⊢
    exact ⟨Rat.le_trans hlB.1 hloC, Rat.le_trans hhiC hhB.2⟩
  have hPenBd : ∀ c : Fin P.p, 0 ≤ B.penCoord c (β c) ∧
      B.penCoord c (β c) ≤ Reg.M_lam * Reg.M_β + Reg.M_ρ * ratSq Reg.M_β :=
    fun c => regime_pen_coord_bd Reg hBoxFeas c
  have h1leP : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr hp1
  have hLRnn : 0 ≤ Reg.M_lam * Reg.M_β := Rat.mul_nonneg Reg.hMlam Reg.hMβ
  have hRRnn : 0 ≤ Reg.M_ρ * ratSq Reg.M_β := Rat.mul_nonneg Reg.hMρ (ratSq_nonneg Reg.M_β)
  have hSumLeReg : Reg.M_lam * Reg.M_β + Reg.M_ρ * ratSq Reg.M_β ≤ Reg.M_reg := by
    have hm := Rat.mul_le_mul_of_nonneg_right h1leP (r_add_nonneg hLRnn hRRnn)
    rw [Rat.one_mul] at hm; exact hm
  have hLBleReg : Reg.M_lam * Reg.M_β ≤ Reg.M_reg :=
    Rat.le_trans (r_le_add_of_nonneg_right hRRnn) hSumLeReg
  have hRBleReg : Reg.M_ρ * ratSq Reg.M_β ≤ Reg.M_reg :=
    Rat.le_trans (r_le_add_of_nonneg_left hLRnn) hSumLeReg
  dsimp only [PuMem] at hm4
  simp only [sep_assoc] at hm4
  have hmLp := sep_pull_3 hm4
  have hmLn := sep_pull_4 hm4
  have hmRho := sep_pull_5 hm4
  have hmBeta := sep_pull_9 hm4
  have hLdLpPtr : loadVal m3 i64 (probPtr + 40#64) = some ps.pLamPos :=
    loadVal_array64 (i := 5) (by dsimp only [List.length]; decide) hm4
  have hLdLnPtr : loadVal m3 i64 (probPtr + 48#64) = some ps.pLamNeg :=
    loadVal_array64 (i := 6) (by dsimp only [List.length]; decide) hm4
  have hLdRhoPtr : loadVal m3 i64 (probPtr + 56#64) = some ps.pRho :=
    loadVal_array64 (i := 7) (by dsimp only [List.length]; decide) hm4
  refine wp_loop_inv_same (ts := [i64, f64, f64, f64])
    (fun (j5a, regC, _, _, ()) => j5a.toNat ≤ P.p ∧ f64IsFinite regC = true ∧
      rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) ≤ f64ValRat regC ∧
      f64ValRat regC ≤ rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) +
        (j5a.toNat : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64))
    (fun (j5a, _, _, _, ()) => P.p - j5a.toNat)
    (fun J5a hJ5a => by
      fsteps_straight; apply hJ5a
      refine ⟨Nat.zero_le _, f64IsFinite_zero, ?_, ?_⟩
      · change rangeSum 0 0 (fun c => B.penCoord c (β c)) ≤ f64ValRat 0#64
        rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
      · change f64ValRat 0#64 ≤ rangeSum 0 0 (fun c => B.penCoord c (β c)) +
          ((0 : Nat) : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64)
        rw [rangeSum_empty, f64ValRat_zero, show ((0 : Nat) : Rat) = 0 from rfl,
          Rat.zero_mul, Rat.add_zero]
        exact Rat.le_refl)
    (fun J5a (j5a, regC, l1Hi, l2sqHi, ()) hinv5a ih5a => ?_)
  rcases hinv5a with ⟨hjLe, hregF, hregLo, hregUb⟩
  fsteps_straight
  refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
  · have hjLt : j5a.toNat < P.p := hg1Eq ▸ of_decide_eq_true (BitVec.ult_eq_decide ▸ hjLtB)
    have hj1LeDim : j5a.toNat + 1 ≤ bwenMaxDim := Nat.le_trans hjLt hpM
    have hjB : j5a.toNat < betaWs.length := hbetaL.symm ▸ hjLt
    have hjLp : j5a.toNat < pb.lpWs.length := hlpL.symm ▸ hjLt
    have hjLn : j5a.toNat < pb.lnWs.length := hlnL.symm ▸ hjLt
    have hjRho : j5a.toNat < pb.rhoWs.length := hrhoL.symm ▸ hjLt
    let cF : Fin P.p := ⟨j5a.toNat, hjLt⟩
    have hgb : betaWs[j5a.toNat]'hjB = betaWs.getD j5a.toNat 0#64 :=
      getElem_eq_getD betaWs 0#64 hjB rfl
    have hbjF : f64IsFinite (betaWs[j5a.toNat]'hjB) = true := hgb.symm ▸ hBetaFin cF
    have hbjV : f64ValRat (betaWs[j5a.toNat]'hjB) = β cF := by rw [hgb]
    have hCj := hC cF
    have hPrevNN : 0 ≤ rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) :=
      rangeSum_nonneg fun c _ _ => (hPenBd c).1
    have hPrevBd : rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) ≤ Reg.M_reg := by
      have h1 : rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) ≤
          finSum (fun _ : Fin P.p => Reg.M_lam * Reg.M_β + Reg.M_ρ * ratSq Reg.M_β) := by
        unfold rangeSum; refine finSum_le fun c => ?_; split
        · exact (hPenBd c).2
        · exact r_add_nonneg hLRnn hRRnn
      rwa [finSum_const] at h1
    fsteps_straight
    refine wp_ld (loadVal_f64_arr64_mul8 hjB hmBeta) ?_
    let P_reg1 (reg1 : BitVec 64) : Prop :=
      f64IsFinite reg1 = true ∧
      rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) +
        (B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF)) ≤ f64ValRat reg1 ∧
      f64ValRat reg1 ≤ rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) +
        (B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF)) +
        (j5a.toNat : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64) +
        20 * u64 * Reg.M_reg + 12 * (Reg.M_ρ + 1) * eta64
    refine wp_join_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
      (fun Jr1 hJr1 => ?_) (fun (reg1, ()) hreg1 => ?_)
    · refine wp_join0_eb (0 < β cF → B.lamPos cF = 0)
        (fun Je1 hJe1 => ?_) (fun hLp0 => ?_)
      · fsteps_straight
        refine wp_jnz_split (fun hbjGt => ?_) (fun hbjLe => ?_)
        · fsteps_straight
          refine wp_ld hLdLpPtr ?_; fsteps_straight
          refine wp_ld (loadVal_f64_arr64_mul8 hjLp hmLp) ?_
          have hglp := getElem_eq_getD pb.lpWs 0#64 (i := j5a.toNat) (j := j5a.toNat) hjLp rfl
          have hlpF : f64IsFinite (pb.lpWs[j5a.toNat]'hjLp) = true := hglp.symm ▸ hCj.1
          have hlpV : f64ValRat (pb.lpWs[j5a.toNat]'hjLp) = B.lamPos cF := hglp.symm ▸ hCj.2.1
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_) (fun hlpLe => ?_)
          · have hbPos : 0 < β cF := hbjV ▸ (fcmpLeaf_gt_zero_iff hbjF).mp hbjGt
            have hbjLeMb : f64ValRat (betaWs[j5a.toNat]'hjB) ≤ Reg.M_β :=
              hbjV.symm ▸ (rat_abs_le_iff.mp (hβBd cF)).2
            have hL1 := primalComp_reg_l1_ub hj1LeDim Reg.hMlam Reg.hMβ Reg.M_reg_nonneg Reg.hMρ
              Reg.hNoOverflow.2.2.2.1 Reg.hNoOverflow.2.2.1 Reg.hNoOverflow.2.2.2.2.1
              hLBleReg hMreg625 (hlpV.symm ▸ (Reg.hlamNN cF).1) (hlpV.symm ▸ (Reg.hlam cF).1)
              (hbjV.symm ▸ Rat.le_of_lt hbPos) hbjLeMb hPrevNN hPrevBd hregLo hregUb
            fsteps_straight
            refine wp_ld hLdLpPtr ?_; fsteps_straight
            refine wp_ld (loadVal_f64_arr64_mul8 hjLp hmLp) ?_; fsteps_straight
            refine head_wp_call (vs := (pb.lpWs[j5a.toNat]'hjLp,
              betaWs[j5a.toNat]'hjB, ())) rfl
              (hMulHi (pb.lpWs[j5a.toNat]'hjLp, betaWs[j5a.toNat]'hjB, ()) m3 _ X
                ⟨hlpF, hbjF, hL1.1, fun prod hpF hpGe hpLe => ?_⟩)
            obtain ⟨hsum950, hAddStep⟩ := hL1.2 prod hpGe hpLe
            fsteps_straight
            refine head_wp_call (vs := (regC, prod, ())) rfl
              (hAddHi (regC, prod, ()) m3 _ X ⟨hregF, hpF, hsum950,
                fun reg1 hr1F hr1Ge hr1Le => ?_⟩)
            obtain ⟨hLo1, hUb1⟩ := hAddStep reg1 hr1Ge hr1Le
            rw [hlpV, hbjV] at hLo1 hUb1
            fsteps_straight; apply hJr1
            exact ⟨hr1F, pu_reg_l1_pos_post hbPos hLo1 hUb1⟩
          · fsteps_straight; apply hJe1
            exact fun _ => fcmp_gt_zero_false_eq_zero hlpF hlpV (Reg.hlamNN cF).1 hlpLe
        · fsteps_straight; apply hJe1
          intro hgt; exfalso
          have h1 := (fcmpLeaf_gt_zero_iff hbjF).mpr (hbjV.symm ▸ hgt)
          exact Bool.noConfusion (h1.symm.trans hbjLe)
      refine wp_join_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
        (fun Jr1' hJr1' => ?_)
        (fun (reg1, ()) hreg1' => by fsteps_straight; exact hJr1 _ hreg1')
      fsteps_straight
      refine wp_jnz_split (fun hbjLt => ?_) (fun hbjGe => ?_)
      · fsteps_straight
        refine wp_ld hLdLnPtr ?_; fsteps_straight
        refine wp_ld (loadVal_f64_arr64_mul8 hjLn hmLn) ?_
        have hgln := getElem_eq_getD pb.lnWs 0#64 (i := j5a.toNat) (j := j5a.toNat) hjLn rfl
        have hlnF : f64IsFinite (pb.lnWs[j5a.toNat]'hjLn) = true := hgln.symm ▸ hCj.2.2.1
        have hlnV : f64ValRat (pb.lnWs[j5a.toNat]'hjLn) = B.lamNeg cF :=
          hgln.symm ▸ hCj.2.2.2.1
        fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun hlnLe => ?_)
        · have hbNeg : β cF < 0 := hbjV ▸ (fcmpLeaf_lt_zero_iff hbjF).mp hbjLt
          have hnbF : f64IsFinite ((betaWs[j5a.toNat]'hjB) ^^^ 0x8000000000000000#64) =
              true := by rwa [f64IsFinite_fneg]
          have hnbV : f64ValRat ((betaWs[j5a.toNat]'hjB) ^^^ 0x8000000000000000#64) =
              -β cF := by rw [f64ValRat_neg, hbjV]
          have hnbNN : 0 ≤ f64ValRat ((betaWs[j5a.toNat]'hjB) ^^^ 0x8000000000000000#64) :=
            hnbV.symm ▸ r_neg_nonneg_of_nonpos (Rat.le_of_lt hbNeg)
          have hnbLeMb : f64ValRat ((betaWs[j5a.toNat]'hjB) ^^^ 0x8000000000000000#64) ≤ Reg.M_β :=
            hnbV.symm ▸ r_le_of_neg_le (rat_abs_le_iff.mp (hβBd cF)).1
          have hL1 := primalComp_reg_l1_ub hj1LeDim Reg.hMlam Reg.hMβ Reg.M_reg_nonneg Reg.hMρ
            Reg.hNoOverflow.2.2.2.1 Reg.hNoOverflow.2.2.1 Reg.hNoOverflow.2.2.2.2.1
            hLBleReg hMreg625 (hlnV.symm ▸ (Reg.hlamNN cF).2) (hlnV.symm ▸ (Reg.hlam cF).2)
            hnbNN hnbLeMb hPrevNN hPrevBd hregLo hregUb
          fsteps_straight
          refine wp_ld hLdLnPtr ?_; fsteps_straight
          refine wp_ld (loadVal_f64_arr64_mul8 hjLn hmLn) ?_; fsteps_straight
          refine head_wp_call (vs := (pb.lnWs[j5a.toNat]'hjLn,
            (betaWs[j5a.toNat]'hjB) ^^^ 0x8000000000000000#64, ())) rfl
            (hMulHi (pb.lnWs[j5a.toNat]'hjLn,
              (betaWs[j5a.toNat]'hjB) ^^^ 0x8000000000000000#64, ()) m3 _ X
              ⟨hlnF, hnbF, hL1.1, fun prod hpF hpGe hpLe => ?_⟩)
          obtain ⟨hsum950, hAddStep⟩ := hL1.2 prod hpGe hpLe
          fsteps_straight
          refine head_wp_call (vs := (regC, prod, ())) rfl
            (hAddHi (regC, prod, ()) m3 _ X ⟨hregF, hpF, hsum950,
              fun reg1 hr1F hr1Ge hr1Le => ?_⟩)
          obtain ⟨hLo1, hUb1⟩ := hAddStep reg1 hr1Ge hr1Le
          rw [hlnV, hnbV] at hLo1 hUb1
          fsteps_straight; apply hJr1'
          exact ⟨hr1F, pu_reg_l1_neg_post hbNeg hLo1 hUb1⟩
        · fsteps_straight; apply hJr1'
          have hLn0 : β cF < 0 → B.lamNeg cF = 0 :=
            fun _ => fcmp_gt_zero_false_eq_zero hlnF hlnV (Reg.hlamNN cF).2 hlnLe
          exact ⟨hregF, pu_reg_l1_zero_step hLp0 hLn0 Reg.M_reg_nonneg Reg.hMρ hregLo hregUb⟩
      · fsteps_straight; apply hJr1'
        have hLn0 : β cF < 0 → B.lamNeg cF = 0 := fun hlt => by
          exfalso; have h1 := (fcmpLeaf_lt_zero_iff hbjF).mpr (hbjV.symm ▸ hlt)
          exact Bool.noConfusion (h1.symm.trans hbjGe)
        exact ⟨hregF, pu_reg_l1_zero_step hLp0 hLn0 Reg.M_reg_nonneg Reg.hMρ hregLo hregUb⟩
    -- Join B: quadratic ridge `(rho / 2) * b^2`
    rcases hreg1 with ⟨hreg1F, hreg1Lo, hreg1Ub⟩
    let P_reg2 (reg2 : BitVec 64) : Prop :=
      f64IsFinite reg2 = true ∧
      rangeSum 0 (j5a.toNat + 1) (fun c => B.penCoord c (β c)) ≤ f64ValRat reg2 ∧
      f64ValRat reg2 ≤ rangeSum 0 (j5a.toNat + 1) (fun c => B.penCoord c (β c)) +
        ((j5a.toNat + 1 : Nat) : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64)
    have hpenDef : B.penCoord ⟨j5a.toNat, hjLt⟩ (β ⟨j5a.toNat, hjLt⟩) =
        B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF) +
          (B.rho cF / 2) * ratSq (β cF) := rfl
    refine wp_join_eb (ts := [f64]) (fun xs => P_reg2 xs.1)
      (fun Jr2 hJr2 => ?_) (fun (reg2, ()) hreg2 => ?_)
    · fsteps_straight
      refine wp_ld hLdRhoPtr ?_; fsteps_straight
      refine wp_ld (loadVal_f64_arr64_mul8 hjRho hmRho) ?_
      have hgrho := getElem_eq_getD pb.rhoWs 0#64 (i := j5a.toNat) (j := j5a.toNat) hjRho rfl
      have hrhoF : f64IsFinite (pb.rhoWs[j5a.toNat]'hjRho) = true :=
        hgrho.symm ▸ hCj.2.2.2.2.1
      have hrhoV : f64ValRat (pb.rhoWs[j5a.toNat]'hjRho) = B.rho cF :=
        hgrho.symm ▸ hCj.2.2.2.2.2.1
      fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun hrhoLe => ?_)
      · fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun hbjEq0 => ?_)
        · have hPrev1NN : 0 ≤ rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) +
              (B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF)) := by
            have h2 := Reg.hlamNN cF
            have hp : 0 ≤ ratPosPart (β cF) := by
              unfold ratPosPart; split
              · assumption
              · exact Rat.le_refl
            have hn : 0 ≤ ratNegPart (β cF) := by
              unfold ratNegPart; split
              · exact r_neg_nonneg_of_nonpos (by assumption)
              · exact Rat.le_refl
            exact r_add_nonneg hPrevNN
              (r_add_nonneg (Rat.mul_nonneg h2.1 hp) (Rat.mul_nonneg h2.2 hn))
          have hPrev1Bd : rangeSum 0 j5a.toNat (fun c => B.penCoord c (β c)) +
              (B.lamPos cF * ratPosPart (β cF) + B.lamNeg cF * ratNegPart (β cF)) ≤ Reg.M_reg := by
            have hstep : rangeSum 0 (j5a.toNat + 1) (fun c => B.penCoord c (β c)) ≤ Reg.M_reg := by
              have h1 : rangeSum 0 (j5a.toNat + 1) (fun c => B.penCoord c (β c)) ≤
                  finSum (fun _ : Fin P.p => Reg.M_lam * Reg.M_β + Reg.M_ρ * ratSq Reg.M_β) := by
                unfold rangeSum; refine finSum_le fun c => ?_; split
                · exact (hPenBd c).2
                · exact r_add_nonneg hLRnn hRRnn
              rwa [finSum_const] at h1
            rw [rangeSum_step (Nat.zero_le _) hjLt, hpenDef] at hstep
            have hrNN := Rat.mul_nonneg
              (rat_div_nonneg (B.hrho cF) (by decide : (0 : Rat) < 2)) (ratSq_nonneg (β cF))
            rw [← Rat.add_assoc] at hstep
            exact Rat.le_trans (r_le_add_of_nonneg_right hrNN) hstep
          have hRho := primalComp_reg_rho_ub hj1LeDim Reg.hMβ Reg.hMρ Reg.M_reg_nonneg
            Reg.hNoOverflow.2.2.1 Reg.hNoOverflow.2.2.2.2.1 hRBleReg hMreg625
            (hrhoV.symm ▸ B.hrho cF) (hrhoV.symm ▸ Reg.hrhoHi cF) (hbjV.symm ▸ hβBd cF)
            hPrev1NN hPrev1Bd hreg1Lo hreg1Ub
          fsteps_straight
          refine head_wp_call (vs := (betaWs[j5a.toNat]'hjB,
            betaWs[j5a.toNat]'hjB, ())) rfl
            (hMulHi (betaWs[j5a.toNat]'hjB, betaWs[j5a.toNat]'hjB, ()) m3 _ X
              ⟨hbjF, hbjF, hRho.1, fun b2 hb2F hb2Ge hb2Le => ?_⟩)
          obtain ⟨hrb950, hStepRb⟩ := hRho.2 b2 hb2Ge hb2Le
          fsteps_straight
          refine wp_ld hLdRhoPtr ?_; fsteps_straight
          refine wp_ld (loadVal_f64_arr64_mul8 hjRho hmRho) ?_; fsteps_straight
          refine head_wp_call (vs := (pb.rhoWs[j5a.toNat]'hjRho, b2, ())) rfl
            (hMulHi (pb.rhoWs[j5a.toNat]'hjRho, b2, ()) m3 _ X ⟨hrhoF, hb2F, hrb950,
              fun rb2 hrbF hrbGe hrbLe => ?_⟩)
          obtain ⟨hh950, hStepH⟩ := hStepRb rb2 hrbGe hrbLe
          fsteps_straight
          refine head_wp_call (vs := (0x3FE0000000000000#64, rb2, ())) rfl
            (hMulHi (0x3FE0000000000000#64, rb2, ()) m3 _ X ⟨f64IsFinite_half, hrbF,
              by rw [f64ValRat_half]; exact hh950, fun halfRb2 hhF hhGe hhLe => ?_⟩)
          rw [f64ValRat_half] at hhGe hhLe
          obtain ⟨hsum950, hStepAdd⟩ := hStepH halfRb2 hhGe hhLe
          fsteps_straight
          refine head_wp_call (vs := (reg1, halfRb2, ())) rfl
            (hAddHi (reg1, halfRb2, ()) m3 _ X ⟨hreg1F, hhF, hsum950,
              fun reg2 hr2F hr2Ge hr2Le => ?_⟩)
          obtain ⟨hLo2, hUb2⟩ := hStepAdd reg2 hr2Ge hr2Le
          rw [hrhoV, hbjV] at hLo2 hUb2
          fsteps_straight; apply hJr2; dsimp only [P_reg2]
          rw [rangeSum_step (Nat.zero_le _) hjLt, hpenDef]
          rw [Rat.add_assoc (rangeSum _ _ _)] at hLo2 hUb2
          exact ⟨hr2F, hLo2, hUb2⟩
        · fsteps_straight; apply hJr2; dsimp only [P_reg2]
          have hb0 := fcmp_ne_zero_false_eq_zero hbjF hbjV hbjEq0
          rw [rangeSum_step (Nat.zero_le _) hjLt, hpenDef]
          have hz : (B.rho cF / 2) * ratSq (β cF) = 0 := by
            rw [hb0]; unfold ratSq; rw [Rat.mul_zero, Rat.mul_zero]
          exact ⟨hreg1F, pu_reg_rho_zero_step hz Reg.M_reg_nonneg Reg.hMρ hreg1Lo hreg1Ub⟩
      · fsteps_straight; apply hJr2; dsimp only [P_reg2]
        have hrho0 := fcmp_gt_zero_false_eq_zero hrhoF hrhoV (B.hrho cF) hrhoLe
        rw [rangeSum_step (Nat.zero_le _) hjLt, hpenDef]
        have hz : (B.rho cF / 2) * ratSq (β cF) = 0 := by
          rw [hrho0, Rat.div_def, Rat.zero_mul, Rat.zero_mul]
        exact ⟨hreg1F, pu_reg_rho_zero_step hz Reg.M_reg_nonneg Reg.hMρ hreg1Lo hreg1Ub⟩
    -- Join C: `kd = 0#32`, `gw = 0#64` => both Elitist and SGL branches are dead!
    fsteps_straight
    refine wp_group_t fun _ _ => ?_; fsteps_straight
    refine wp_group_t fun _ _ => ?_; fsteps_straight
    refine wp_jnz_f rfl ?_; fsteps_straight
    refine wp_group_t fun _ _ => ?_; fsteps_straight
    refine wp_jnz_f rfl ?_; fsteps_straight
    have hj1 : (j5a + 1#64).toNat = j5a.toNat + 1 := bv64_add1_lt_dim hjLt hpM
    exact ih5a (j5a + 1#64, reg2, l1Hi, l2sqHi, ())
      (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
      ⟨hj1.symm ▸ hjLt, hreg2.1, hj1.symm ▸ hreg2.2.1, hj1.symm ▸ hreg2.2.2⟩
  · -- Exit Loop 5a (`j5a = P.p`): `kd = 0#32, gw = 0#64` => skip block penalties, return `J5`!
    fsteps_straight
    refine wp_group_t fun _ _ => ?_; fsteps_straight
    refine wp_group_t fun _ _ => ?_; fsteps_straight
    refine wp_jnz_f rfl ?_; fsteps_straight
    refine wp_group_t fun _ _ => ?_; fsteps_straight
    refine wp_jnz_f rfl ?_; fsteps_straight
    have hjEq : j5a.toNat = P.p :=
      Nat.le_antisymm hjLe
        (Nat.not_lt.mp (hg1Eq ▸ of_decide_eq_false (BitVec.ult_eq_decide ▸ hjGeB)))
    rw [hjEq, rangeSum_full] at hregLo hregUb
    exact hJ5 j5a regC hregF hregLo hregUb

public theorem pu_reg_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr j3 r2_hi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hVal : ValidatedProb ps pb P) (hNg0 : P.ng = 0) (hbetaL : betaWs.length = P.p)
    (hrL3 : rWs3.length = P.n) (haL3 : aWs3.length = P.n)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hr2F : f64IsFinite r2_hi = true)
    (hr2Lo : normSq ((P.toBwenProblem loVal hiVal hlo hhi hcurv).res
      (fun c => f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat r2_hi)
    (hr2Ub : f64ValRat r2_hi ≤ normSq ((P.toBwenProblem loVal hiVal hlo hhi hcurv).res
      (fun c => f64ValRat (betaWs.getD c.val 0#64))) +
      (P.n : Rat) * (16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1)) * u64 * ratSq Reg.M_r +
      (P.n : Rat) * 96 * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64)
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { out0 with P_hi := pHi } R m' →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      (f64IsFinite pHi = true ∧ B.obj β ≤ f64ValRat pHi ∧
        f64ValRat pHi ≤ B.obj β + Reg.E_primal_hi) →
      Q (true, ()) m') :
    wp Γ Q X (puRegSub probPtr betaPtr outPtr j3 r2_hi) m3 := by
  change wp Γ Q X (puRegHeadSlice probPtr outPtr j3 r2_hi
    (fun Js reg_hi g g0 g1 kd gw =>
      puGrpInnerSub probPtr betaPtr Js reg_hi g g0 g1 kd gw)) m3
  unfold puRegHeadSlice
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng0 : ps.nGroups = 0#64 := BitVec.eq_of_toNat_eq (hVal.2.2.1.trans hNg0)
  have hResBd : normSq (B.res β) ≤ Reg.M_fit := by
    unfold normSq BwenBoxRegime.M_fit; rw [← finSum_const (n := P.n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq Reg.M_r, ite_eq_left Reg.M_r_nonneg]
    exact regime_res_abs_le Reg hBoxFeas i
  have hFitPre := primalComp_fit_final Reg (normSq_nonneg _) hResBd hr2Lo hr2Ub
  have hm4u := hm4; dsimp only [PuMem] at hm4u
  obtain ⟨_, hmProb⟩ : ∃ Rp, (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
      ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆ Rp) m3 :=
    ⟨_, by simpa only [sep_assoc] using hm4u⟩
  have hLdP : loadVal m3 i64 (probPtr + 8#64) = some ps.p :=
    loadVal_array64 (i := 1) (by dsimp only [List.length]; decide) hmProb
  have hLdNg : loadVal m3 i64 (probPtr + 16#64) = some 0#64 :=
    hPng0 ▸ loadVal_array64 (i := 2) (by dsimp only [List.length]; decide) hmProb
  refine head_wp_call (vs := (0x3FE0000000000000#64, r2_hi, ())) rfl
    (hMulHi (0x3FE0000000000000#64, r2_hi, ()) m3 _ X ⟨f64IsFinite_half, hr2F,
      by rw [f64ValRat_half]; exact hFitPre.1, fun fit_hi hfitF hfitGe hfitLe => ?_⟩)
  rw [f64ValRat_half] at hfitGe hfitLe
  obtain ⟨hFitLo, hFitUb⟩ := hFitPre.2 fit_hi hfitGe hfitLe
  refine wp_join_eb (ts := [i64]) (fun xs => xs.1 = 1#64)
    (fun Jng hJng => by
      fsteps_straight; refine wp_ld hLdNg ?_; fsteps_straight
      refine wp_jnz_t rfl ?_; fsteps_straight; exact hJng _ rfl)
    (fun (ng, ()) hngEq => ?_)
  dsimp only at hngEq; subst hngEq
  refine wp_loop_inv_same (ts := [i64, f64, i64])
    (fun (_, reg_hi, g, ()) => (g = 0#64 ∧ reg_hi = 0#64) ∨
      (g = 1#64 ∧ f64IsFinite reg_hi = true ∧
        finSum (fun c => B.penCoord c (β c)) ≤ f64ValRat reg_hi ∧
        f64ValRat reg_hi ≤ finSum (fun c => B.penCoord c (β c)) +
          (P.p : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64)))
    (fun (_, _, g, ()) => 1 - g.toNat)
    (fun J5 hJ5 => by fsteps_straight; exact hJ5 _ (Or.inl ⟨rfl, rfl⟩))
    (fun J5 (j5, reg_hi, g, ()) hinv5 ih5 => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hltG => ?_) (fun hgeG => ?_)
  · have h0 : g = 0#64 ∧ reg_hi = 0#64 := by
      rcases hinv5 with h | ⟨rfl, _⟩
      · exact h
      · exact absurd hltG (by decide)
    rcases h0 with ⟨rfl, rfl⟩
    refine wp_join_eb (ts := [i64]) (fun xs => xs.1 = 0#64)
      (fun _ h => by
        fsteps_straight; refine wp_ld hLdNg ?_; fsteps_straight
        refine wp_jnz_t rfl ?_; fsteps_straight; exact h _ rfl)
      (fun (g0, ()) hg0 => ?_)
    dsimp only at hg0
    refine wp_join_eb (ts := [i64]) (fun xs => xs.1.toNat = P.p)
      (fun _ h => by
        fsteps_straight; refine wp_ld hLdNg ?_; fsteps_straight
        refine wp_jnz_t rfl ?_; fsteps_straight
        refine wp_ld hLdP ?_; fsteps_straight; exact h _ hPp)
      (fun (g1, ()) hg1 => ?_)
    dsimp only at hg1
    refine wp_join_eb (ts := [i32]) (fun xs => xs.1 = 0#32)
      (fun _ h => by
        fsteps_straight; refine wp_ld hLdNg ?_; fsteps_straight
        refine wp_jnz_t rfl ?_; fsteps_straight; exact h _ rfl)
      (fun (kd, ()) hkd => ?_)
    dsimp only at hkd
    refine wp_join_eb (ts := [f64]) (fun xs => xs.1 = 0#64)
      (fun _ h => by
        fsteps_straight; refine wp_ld hLdNg ?_; fsteps_straight
        refine wp_jnz_t rfl ?_; fsteps_straight; exact h _ rfl)
      (fun (gw, ()) hgw => ?_)
    dsimp only at hgw; subst hkd hgw
    exact pu_grp_inner_comp_wp (Reg := Reg) hAddHi hMulHi hVal hbetaL hBetaFin
      hBoxFeas hm4 hg0 hg1 rfl rfl fun j5' regF hrf hlo' hub' =>
        ih5 (j5', regF, 1#64, ()) Nat.zero_lt_one (Or.inr ⟨rfl, hrf, hlo', hub'⟩)
  · have h1 : g = 1#64 ∧ f64IsFinite reg_hi = true ∧
        finSum (fun c => B.penCoord c (β c)) ≤ f64ValRat reg_hi ∧
        f64ValRat reg_hi ≤ finSum (fun c => B.penCoord c (β c)) +
          (P.p : Rat) * (48 * u64 * Reg.M_reg + 32 * (Reg.M_ρ + 1) * eta64) := by
      rcases hinv5 with ⟨rfl, _⟩ | h
      · exact absurd hgeG (by decide)
      · exact h
    rcases h1 with ⟨rfl, hregF, hregLo, hregUb⟩
    have hPenBd : ∀ c : Fin P.p, 0 ≤ B.penCoord c (β c) ∧
        B.penCoord c (β c) ≤ Reg.M_lam * Reg.M_β + Reg.M_ρ * ratSq Reg.M_β :=
      fun c => regime_pen_coord_bd Reg hBoxFeas c
    have hRegNN : 0 ≤ finSum (fun c => B.penCoord c (β c)) :=
      finSum_nonneg fun c => (hPenBd c).1
    have hRegBd : finSum (fun c => B.penCoord c (β c)) ≤ Reg.M_reg := by
      unfold BwenBoxRegime.M_reg; rw [← finSum_const (n := P.p)]
      exact finSum_le fun c => (hPenBd c).2
    have hFitBd : (1 / 2) * normSq (B.res β) ≤ Reg.M_fit := by
      have h12 : (1 : Rat) / 2 * normSq (B.res β) = normSq (B.res β) / 2 := by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
      rw [h12]
      exact Rat.le_trans (r_half_le_self (normSq_nonneg (B.res β))) hResBd
    have hFin := primalComp_final_P_hi Reg hFitLo hFitBd hFitUb hregLo hRegNN hRegBd hregUb
    fsteps_straight
    refine head_wp_call (vs := (fit_hi, reg_hi, ())) rfl
      (hAddHi (fit_hi, reg_hi, ()) m3 _ X ⟨hfitF, hregF, hFin.1, fun pHi hpF hpGe hpLe => ?_⟩)
    obtain ⟨hObjLo, hObjUb⟩ := hFin.2 pHi hpGe hpLe
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun hFinFalse => ?_)
    · fsteps_straight
      have hmOut := sep_pull_12 ▸ hm4u
      obtain ⟨hStOk, hStMem⟩ := store_array64_f64 (i := 1) pHi
        (by dsimp only [List.length]; decide) hmOut
      refine ⟨hStOk, ?_⟩; fsteps_straight
      exact hRetTrue rWs3 aWs3 pHi _ hrL3 haL3
        (by dsimp only [PuMem]; exact sep_pull_12.symm ▸ hStMem)
        ⟨hpF, hObjLo, hObjUb⟩
    · exact False.elim (not_iv_is_finite_false hpF (bne_eq_false_iff_eq.mp hFinFalse))

#assert_std3 pu_reg_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalRegComp
