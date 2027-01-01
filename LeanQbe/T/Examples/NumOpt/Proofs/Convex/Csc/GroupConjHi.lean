/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Csc.GroupConjHi`: WP Proof for `bwen_csc_group_conj_hi` (`<= std3`)

Verifies `bwen_csc_group_conj_hi` (`bwen_csc_checker.h:549-773`) against `bwenCscGroupConjHiSpec`
across all 5 Tier-1/Tier-2 cases, delegating every sparse column dot to `bwen_csc_dot_col`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Csc.GroupConjHi

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.CscChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.CscSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CscHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model

/-! ## 1. Pure Arithmetic, Separation-Logic & Memory Combinators -/

private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (r_ar h1) (r_al h2)
private theorem r_sub_le {a b c : Rat} (h : a ≤ b) : a - c ≤ b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_ar h
private theorem r_neg_le_neg {a b : Rat} (h : a ≤ b) : -b ≤ -a := Rat.neg_le_neg_iff.mpr h
private theorem r_le_of_not_lt {a b : Rat} (h : ¬b < a) : a ≤ b := Rat.not_lt.mp h
private theorem r_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def 1 b, Rat.one_mul, Rat.div_def a b]
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Rat.add_le_add_left (c := a).mpr hb; rwa [Rat.add_zero] at h
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_sub_sub_eq (a b : Rat) : a - (a - b) = b := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
    ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
private theorem r_sub_add_eq (a b : Rat) : a - (a + b) = -b := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

private theorem nat_maxDim_lt64 {n : Nat} (h : n ≤ bwenMaxDim) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem bv64_add1_lt {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt hx hn)

private theorem bv32_add1_lt6 {x : BitVec 32} (hx : x.toNat < 6) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hx 1) (by decide))]

private theorem bv64_addr_idx8 (a j : BitVec 64) :
    a + j * 8#64 = a + BitVec.ofNat 64 (8 * j.toNat) := by
  have h : j * 8#64 = BitVec.ofNat 64 (8 * j.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mul_comm]
  rw [h]

private theorem bv64_addr_idx4 (a j : BitVec 64) :
    a + j * 4#64 = a + BitVec.ofNat 64 (4 * j.toNat) := by
  have h : j * 4#64 = BitVec.ofNat 64 (4 * j.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]
  rw [h]

private theorem list_lt {α : Type} {xs : List α} {i : Nat} (n : Nat) (h : xs.length = n)
    (hi : i < n) : i < xs.length := h.symm ▸ hi

private theorem sep_lc (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m := ⟨ht, he⟩

private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false) (he : wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m := ⟨fun h => Bool.noConfusion (h.symm.trans hc), fun _ => he⟩

private theorem wp_jnz_ult {n : Nat} {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a b : BitVec n} {t e : Expr Val Cont rs}
    (ht : a.toNat < b.toNat → wp Γ Q X t m) (he : b.toNat ≤ a.toNat → wp Γ Q X e m) :
    wp Γ Q X (.jnz (Arg.var (a.ult b)) t e) m :=
  ⟨fun h => ht (by rw [BitVec.ult_eq_decide] at h; exact of_decide_eq_true h),
   fun h => he (by rw [BitVec.ult_eq_decide] at h; exact Nat.le_of_not_lt (of_decide_eq_false h))⟩

private theorem wp_jnz_beq {n : Nat} {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a b : BitVec n} {t e : Expr Val Cont rs}
    (ht : a = b → wp Γ Q X t m) (he : a ≠ b → wp Γ Q X e m) :
    wp Γ Q X (.jnz (Arg.var (a == b)) t e) m :=
  ⟨fun h => ht (beq_iff_eq.mp h), fun h => he fun heq => by
    dsimp only [Arg.val] at h; rw [heq, beq_self_eq_true] at h; cases h⟩

private theorem wp_jnz_bne {n : Nat} {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a b : BitVec n} {t e : Expr Val Cont rs}
    (ht : a ≠ b → wp Γ Q X t m) (he : a = b → wp Γ Q X e m) :
    wp Γ Q X (.jnz (Arg.var (a != b)) t e) m :=
  ⟨fun h => ht (bne_iff_ne.mp h), fun h => he (by
    dsimp only [Arg.val] at h; rw [bne_eq_false_iff_eq] at h; exact h)⟩

private theorem ult_expMask_false_of_finite {a : BitVec 64} (ha : f64IsFinite a = true) :
    (0x7FF0000000000000#64).ult (a &&& 0x7FFFFFFFFFFFFFFF#64) = false := by
  rw [BitVec.ult_eq_decide]
  exact decide_eq_false (not_abs_gt_expMask_of_finite ha)

/-! ## 2. Pure Mathematical Helpers -/

private theorem elitist_pure_blockConj (P : UnifiedProb) (g : Fin P.effNg)
    (v : RVec P.p) {mHi twoGwLo res : Rat}
    (hkind : P.gKind g = .elitist) (hgw : 0 < P.gWeight g) (hmNN : 0 ≤ mHi)
    (hmBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      v j - P.lamPos j ≤ mHi ∧ -v j - P.lamNeg j ≤ mHi)
    (htwo : 0 < twoGwLo) (htwoLe : twoGwLo ≤ 2 * P.gWeight g)
    (hres : ratSq mHi / twoGwLo ≤ res) : P.BlockConjBound g v res := by
  let u : RVec P.p := fun j => ratSoftAsym (P.lamPos j) (P.lamNeg j) (v j)
  have h0sum : rangeSum (p := P.p) (P.g0 g) (P.g1 g) (fun _ => (0 : Rat)) = 0 := by
    unfold rangeSum
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
  have hbase := P.blockConj_elitist g v u (fun _ => 0) hkind hgw hmNN
    (fun j h1 h2 => by
      have ⟨hp, hn⟩ := hmBd j h1 h2
      dsimp only [u]; unfold ratSoftAsym
      by_cases hgt : P.lamPos j < v j
      · simp only [hgt, ↓reduceIte, rat_abs_eq]
        have hpos : 0 ≤ v j - P.lamPos j := Rat.le_of_lt ((Rat.lt_iff_sub_pos _ _).mp hgt)
        simp only [hpos, ↓reduceIte]; exact hp
      · by_cases hlt : v j < -P.lamNeg j
        · simp only [hgt, hlt, ↓reduceIte, rat_abs_eq]
          have hneg : ¬(0 ≤ v j + P.lamNeg j) := by
            have h1' : 0 < -P.lamNeg j - v j := (Rat.lt_iff_sub_pos _ _).mp hlt
            refine Rat.not_le.mpr ?_
            have h2' := r_neg_le_neg (Rat.le_of_lt h1')
            rw [Rat.neg_zero, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.neg_neg,
              Rat.add_comm] at h2'
            exact Rat.lt_iff_le_and_ne.mpr ⟨h2', fun h => by
              have h3 := congrArg (- ·) h
              rw [Rat.neg_zero, Rat.neg_add] at h3
              have h4 : -P.lamNeg j - v j = 0 := by
                rw [Rat.sub_eq_add_neg, Rat.add_comm]; exact h3
              exact Rat.ne_of_gt h1' h4⟩
          simp only [hneg, ↓reduceIte]
          rw [Rat.neg_add]; rw [Rat.sub_eq_add_neg] at hn; exact hn
        · simp only [hgt, hlt, ↓reduceIte, rat_abs_eq, Rat.le_refl, ↓reduceIte]; exact hmNN)
    (fun j _ _ z _ _ => by
      have hlp := P.hlamPos j; have hln := P.hlamNeg j
      have hrho_nn : 0 ≤ (P.rho j / 2) * ratSq z :=
        Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide)) (ratSq_nonneg z)
      have hvu : -P.lamNeg j ≤ v j - u j ∧ v j - u j ≤ P.lamPos j := by
        dsimp only [u]; unfold ratSoftAsym
        by_cases hgt : P.lamPos j < v j
        · simp only [hgt, ↓reduceIte, r_sub_sub_eq]
          exact ⟨Rat.le_trans (by have := r_neg_le_neg hln; rwa [Rat.neg_zero] at this) hlp,
            Rat.le_refl⟩
        · by_cases hlt : v j < -P.lamNeg j
          · simp only [hgt, hlt, ↓reduceIte, r_sub_add_eq]
            exact ⟨Rat.le_refl,
              Rat.le_trans (by have := r_neg_le_neg hln; rwa [Rat.neg_zero] at this) hlp⟩
          · simp only [hgt, hlt, ↓reduceIte, r_sub_zero]
            exact ⟨r_le_of_not_lt hlt, r_le_of_not_lt hgt⟩
      unfold UnifiedProb.penCoord ratPosPart ratNegPart
      rw [Rat.add_zero]
      by_cases hz : 0 ≤ z
      · by_cases hz0 : z ≤ 0
        · have hzEq : z = 0 := Rat.le_antisymm hz0 hz
          subst hzEq; simp only [Rat.le_refl, ↓reduceIte, Rat.mul_zero, Rat.neg_zero,
            Rat.add_zero, Rat.zero_add]; exact hrho_nn
        · simp only [hz, hz0, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
          exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hvu.2 hz) (r_le_add_r hrho_nn)
      · have hz' : z ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hz)
        simp only [hz, hz', ↓reduceIte, Rat.mul_zero, Rat.zero_add]
        have hnz : 0 ≤ -z := by have := r_neg_le_neg hz'; rwa [Rat.neg_zero] at this
        have hnegVu : -(v j - u j) ≤ P.lamNeg j := by
          have := r_neg_le_neg hvu.1; rwa [Rat.neg_neg] at this
        have hm := Rat.mul_le_mul_of_nonneg_right hnegVu hnz
        rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hm
        exact Rat.le_trans hm (r_le_add_r hrho_nn))
  rw [h0sum, Rat.add_zero] at hbase
  have hdivLe : ratSq mHi / (2 * P.gWeight g) ≤ ratSq mHi / twoGwLo := by
    have h1 := rat_one_div_le_one_div htwo htwoLe
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (ratSq_nonneg mHi)
    rwa [r_mul_one_div, r_mul_one_div] at h2
  exact blockConjBound_mono hbase (Rat.le_trans hdivLe hres)

private theorem elitist_general_blockConj (P : UnifiedProb) (g : Fin P.effNg)
    (v u c : RVec P.p) {uMax twoGwLo h1 h2 res : Rat}
    (hkind : P.gKind g = .elitist) (hgw : 0 < P.gWeight g) (huMaxNN : 0 ≤ uMax)
    (huBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → (u j).abs ≤ uMax)
    (hcBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
        (v j - u j) * z ≤ P.penCoord j z + c j)
    (htwo : 0 < twoGwLo) (htwoLe : twoGwLo ≤ 2 * P.gWeight g)
    (hh1 : ratSq uMax / twoGwLo ≤ h1) (hh2 : rangeSum (P.g0 g) (P.g1 g) c ≤ h2)
    (hres : h1 + h2 ≤ res) : P.BlockConjBound g v res := by
  have hbase := P.blockConj_elitist g v u c hkind hgw huMaxNN huBd hcBd
  have hdivLe : ratSq uMax / (2 * P.gWeight g) ≤ ratSq uMax / twoGwLo := by
    have h1' := rat_one_div_le_one_div htwo htwoLe
    have h2' := Rat.mul_le_mul_of_nonneg_left h1' (ratSq_nonneg uMax)
    rwa [r_mul_one_div, r_mul_one_div] at h2'
  exact blockConjBound_mono hbase
    (Rat.le_trans (r_add_le (Rat.le_trans hdivLe hh1) hh2) hres)

private theorem elitist_gen_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {uMax uMax' uj h2Hi cj h2Hi' : BitVec 64}
    (huLe : f64ValRat uMax ≤ f64ValRat uMax') (hujBd : (f64ValRat uj).abs ≤ f64ValRat uMax')
    (hPrev : f64IsFinite h2Hi = true →
      ∃ u c : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j → (u k).abs ≤ f64ValRat uMax) ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (v k - u k) * z ≤ P.penCoord k z + c k) ∧
        rangeSum g0 j c ≤ f64ValRat h2Hi)
    (hCj : ∀ z : Rat, loSat (P.lo ⟨j, hj⟩) z → hiSat (P.hi ⟨j, hj⟩) z →
      (v ⟨j, hj⟩ - f64ValRat uj) * z ≤ P.penCoord ⟨j, hj⟩ z + f64ValRat cj)
    (hAdd : f64IsFinite h2Hi' = true → f64IsFinite h2Hi = true ∧ f64IsFinite cj = true ∧
      f64ValRat h2Hi + f64ValRat cj ≤ f64ValRat h2Hi') :
    f64IsFinite h2Hi' = true →
      ∃ u' c' : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 → (u' k).abs ≤ f64ValRat uMax') ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (v k - u' k) * z ≤ P.penCoord k z + c' k) ∧
        rangeSum g0 (j + 1) c' ≤ f64ValRat h2Hi' := by
  intro hf'
  obtain ⟨hfH, _, hle⟩ := hAdd hf'
  obtain ⟨u, c, hu, hc, hsum⟩ := hPrev hfH
  refine ⟨fun k => if k.val = j then f64ValRat uj else u k,
    fun k => if k.val = j then f64ValRat cj else c k, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; exact hujBd
    · simp only [hkj, ↓reduceIte]
      exact Rat.le_trans (hu k hk1 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk2) hkj)) huLe
  · intro k hk1 hk2 z hlo hhi
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; have hkeq : k = ⟨j, hj⟩ := Fin.ext hkj
      rw [hkeq]; exact hCj z (hkeq ▸ hlo) (hkeq ▸ hhi)
    · simp only [hkj, ↓reduceIte]
      exact hc k hk1 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk2) hkj) z hlo hhi
  · rw [rangeSum_update hg0 hj c (f64ValRat cj)]
    exact Rat.le_trans (r_ar hsum) hle

private theorem groupSgl_pure_blockConj (P : UnifiedProb) (g : Fin P.effNg)
    (v s : RVec P.p) {sqHi normHi : Rat} (hkind : P.gKind g = .groupSgl)
    (hsBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      0 ≤ s j ∧ v j - P.lamPos j ≤ s j ∧ -v j - P.lamNeg j ≤ s j)
    (hsq : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (s j)) ≤ sqHi)
    (hnormNN : 0 ≤ normHi) (hsqLe : sqHi ≤ ratSq normHi) (hnormLe : normHi ≤ P.gWeight g) :
    P.BlockConjBound g v (f64ValRat 0#64) := by
  rw [f64ValRat_zero]
  have hsqGw := ratSq_le_of_le_nonneg hnormNN hnormLe
  exact P.blockConj_groupSgl_pure g v s hkind hsBd (Rat.le_trans hsq (Rat.le_trans hsqLe hsqGw))

private theorem sq_sum_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {sqHi sj sqj sqHi' : BitVec 64}
    (hPrev : f64IsFinite sqHi = true →
      ∃ s : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
          0 ≤ s k ∧ v k - P.lamPos k ≤ s k ∧ -v k - P.lamNeg k ≤ s k) ∧
        rangeSum g0 j (fun k => ratSq (s k)) ≤ f64ValRat sqHi)
    (hsj : 0 ≤ f64ValRat sj ∧ v ⟨j, hj⟩ - P.lamPos ⟨j, hj⟩ ≤ f64ValRat sj ∧
      -v ⟨j, hj⟩ - P.lamNeg ⟨j, hj⟩ ≤ f64ValRat sj)
    (hMul : f64IsFinite sqj = true → f64IsFinite sj = true ∧ f64IsFinite sj = true ∧
      f64ValRat sj * f64ValRat sj ≤ f64ValRat sqj)
    (hAdd : f64IsFinite sqHi' = true → f64IsFinite sqHi = true ∧ f64IsFinite sqj = true ∧
      f64ValRat sqHi + f64ValRat sqj ≤ f64ValRat sqHi') :
    f64IsFinite sqHi' = true →
      ∃ s' : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 →
          0 ≤ s' k ∧ v k - P.lamPos k ≤ s' k ∧ -v k - P.lamNeg k ≤ s' k) ∧
        rangeSum g0 (j + 1) (fun k => ratSq (s' k)) ≤ f64ValRat sqHi' := by
  intro hf'
  obtain ⟨hfS, hfq, haddLe⟩ := hAdd hf'
  obtain ⟨_, _, hmulLe⟩ := hMul hfq
  obtain ⟨s, hs, hsum⟩ := hPrev hfS
  let s' : RVec P.p := fun k => if k.val = j then f64ValRat sj else s k
  refine ⟨s', ?_, ?_⟩
  · intro k hk1 hk2; dsimp only [s']
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; rw [show k = ⟨j, hj⟩ from Fin.ext hkj]; exact hsj
    · simp only [hkj, ↓reduceIte]
      exact hs k hk1 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk2) hkj)
  · have hEq : (fun k : Fin P.p => ratSq (s' k)) =
        fun k : Fin P.p => if k.val = j then ratSq (f64ValRat sj) else ratSq (s k) := by
      funext k; dsimp only [s']; split <;> rfl
    rw [hEq, rangeSum_update hg0 hj (fun k => ratSq (s k)) (ratSq (f64ValRat sj))]
    change ratSq (f64ValRat sj) ≤ f64ValRat sqj at hmulLe
    exact Rat.le_trans (r_add_le hsum hmulLe) haddLe

private theorem fused_sgl_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {usq uj usqj usq' h2 cj h2' : BitVec 64}
    (hPrev : f64IsFinite usq = true → f64IsFinite h2 = true →
      ∃ u c : RVec P.p,
        rangeSum g0 j (fun k => ratSq (u k)) ≤ f64ValRat usq ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (v k - u k) * z ≤ P.penCoord k z + c k) ∧
        rangeSum g0 j c ≤ f64ValRat h2)
    (hMul : f64IsFinite usqj = true → f64IsFinite uj = true ∧ f64IsFinite uj = true ∧
      f64ValRat uj * f64ValRat uj ≤ f64ValRat usqj)
    (hAddU : f64IsFinite usq' = true → f64IsFinite usq = true ∧ f64IsFinite usqj = true ∧
      f64ValRat usq + f64ValRat usqj ≤ f64ValRat usq')
    (hCj : f64IsFinite cj = true →
      ∀ z : Rat, loSat (P.lo ⟨j, hj⟩) z → hiSat (P.hi ⟨j, hj⟩) z →
        (v ⟨j, hj⟩ - f64ValRat uj) * z ≤ P.penCoord ⟨j, hj⟩ z + f64ValRat cj)
    (hAddH : f64IsFinite h2' = true → f64IsFinite h2 = true ∧ f64IsFinite cj = true ∧
      f64ValRat h2 + f64ValRat cj ≤ f64ValRat h2') :
    f64IsFinite usq' = true → f64IsFinite h2' = true →
      ∃ u' c' : RVec P.p,
        rangeSum g0 (j + 1) (fun k => ratSq (u' k)) ≤ f64ValRat usq' ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (v k - u' k) * z ≤ P.penCoord k z + c' k) ∧
        rangeSum g0 (j + 1) c' ≤ f64ValRat h2' := by
  intro hfu' hfh'
  obtain ⟨hfu, hfq, haddU⟩ := hAddU hfu'
  obtain ⟨_, _, hmulU⟩ := hMul hfq
  obtain ⟨hfh, hfcj, haddH⟩ := hAddH hfh'
  obtain ⟨u, c, husq, hc, hsum⟩ := hPrev hfu hfh
  let u' : RVec P.p := fun k => if k.val = j then f64ValRat uj else u k
  let c' : RVec P.p := fun k => if k.val = j then f64ValRat cj else c k
  refine ⟨u', c', ?_, ?_, ?_⟩
  · have hEq : (fun k : Fin P.p => ratSq (u' k)) =
        fun k : Fin P.p => if k.val = j then ratSq (f64ValRat uj) else ratSq (u k) := by
      funext k; dsimp only [u']; split <;> rfl
    rw [hEq, rangeSum_update hg0 hj (fun k => ratSq (u k)) (ratSq (f64ValRat uj))]
    change ratSq (f64ValRat uj) ≤ f64ValRat usqj at hmulU
    exact Rat.le_trans (r_add_le husq hmulU) haddU
  · intro k hk1 hk2 z hlo hhi; dsimp only [u', c']
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; have hkeq : k = ⟨j, hj⟩ := Fin.ext hkj
      rw [hkeq]; exact hCj hfcj z (hkeq ▸ hlo) (hkeq ▸ hhi)
    · simp only [hkj, ↓reduceIte]
      exact hc k hk1 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk2) hkj) z hlo hhi
  · dsimp only [c']; rw [rangeSum_update hg0 hj c (f64ValRat cj)]
    exact Rat.le_trans (r_ar hsum) haddH

private theorem f64ValRat_fmul_zero_left {b : BitVec 64} (hb : f64IsFinite b = true)
    (hfin : f64IsFinite (f64Mul 0#64 b) = true) : f64ValRat (f64Mul 0#64 b) = 0 := by
  have hnear := fmul_isNearestF64 f64IsFinite_zero hb hfin
  have h := hnear.2 0#64 f64IsFinite_zero
  rw [f64ValRat_zero, Rat.zero_mul, r_sub_zero, r_sub_zero] at h
  have h00 : (0 : Rat).abs = 0 := by decide
  rw [h00, rat_abs_le_iff, Rat.neg_zero] at h
  exact Rat.le_antisymm h.2 h.1

/-! ## 3. O(1) `CscGrpMem` Combinators & Call Wrappers -/

private def CscGrpMem (probPtr betaPtr thetaPtr outPtr : BitVec 64) (ps : BwenCscProbStruct)
    (pb : CscProbBufs) (betaWs thetaWs : List (BitVec 64)) (outL : BwenCertOutStruct)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (CscProbMem probPtr ps pb ⋆
    (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
    array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R) m

private abbrev CscGrpQFlat (Q : Post [f64]) (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenCscProbStruct) (pb : CscProbBufs) (P : UnifiedProb) (gF : Fin P.effNg)
    (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) : Prop :=
  ∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
    OutPres out0 outL →
    CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
    (f64IsFinite r = true →
      P.BlockConjBound gF (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)))
        (f64ValRat r)) →
    Q (r, ()) ml

private abbrev CscGrpPInf (Q : Post [f64]) (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenCscProbStruct) (pb : CscProbBufs)
    (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) : Prop :=
  ∀ (outL : BwenCertOutStruct) (ml : Mem 64),
    OutPres out0 outL →
    CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
    Q (ivPInfBits, ()) ml

private theorem cscGrpMem_prob {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m) :
    ∃ R', (array64 probPtr ps.toWords ⋆ R') m := by
  unfold CscGrpMem CscProbMem BwenCscProbMem at hm; simp only [sep_assoc] at hm; exact ⟨_, hm⟩

private theorem cscGrpMem_lp {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m) :
    ∃ R', (array64 ps.pLamPos pb.lpWs ⋆ R') m := by
  unfold CscGrpMem CscProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 ps.pY _), sep_lc (array64 ps.pVals _), sep_lc (array (t := i32) ps.pRowIdx _),
    sep_lc (array64 ps.pColPtr _), sep_lc (BwenCscProbMem _ _)] at hm
  exact ⟨_, hm⟩

private theorem cscGrpMem_ln {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m) :
    ∃ R', (array64 ps.pLamNeg pb.lnWs ⋆ R') m := by
  unfold CscGrpMem CscProbMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 ps.pLamPos _), sep_lc (array64 ps.pY _), sep_lc (array64 ps.pVals _),
    sep_lc (array (t := i32) ps.pRowIdx _), sep_lc (array64 ps.pColPtr _),
    sep_lc (BwenCscProbMem _ _)] at hm
  exact ⟨_, hm⟩

private theorem cscGrpMem_grp {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : ps.nGroups ≠ 0#64)
    (hm : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m) :
    (∃ R1, (array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ R1) m) ∧
    (∃ R2, (array (t := i32) ps.pGroupKind pb.gKindWs ⋆ R2) m) ∧
    (∃ R3, (array64 ps.pGroupW pb.gWws ⋆ R3) m) := by
  unfold CscGrpMem CscProbMem at hm; simp only [hne, ↓reduceIte, sep_assoc] at hm
  have h1 : ∃ R1, (array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ R1) m := by
    rw [sep_lc (array64 ps.pHi _), sep_lc (array64 ps.pLo _), sep_lc (array64 ps.pRho _),
      sep_lc (array64 ps.pLamNeg _), sep_lc (array64 ps.pLamPos _), sep_lc (array64 ps.pY _),
      sep_lc (array64 ps.pVals _), sep_lc (array (t := i32) ps.pRowIdx _),
      sep_lc (array64 ps.pColPtr _), sep_lc (BwenCscProbMem _ _)] at hm
    exact ⟨_, hm⟩
  have h2 : ∃ R2, (array (t := i32) ps.pGroupKind pb.gKindWs ⋆ R2) m := by
    rw [sep_lc (array (t := i32) ps.pGroupPtr _), sep_lc (array64 ps.pHi _),
      sep_lc (array64 ps.pLo _), sep_lc (array64 ps.pRho _), sep_lc (array64 ps.pLamNeg _),
      sep_lc (array64 ps.pLamPos _), sep_lc (array64 ps.pY _), sep_lc (array64 ps.pVals _),
      sep_lc (array (t := i32) ps.pRowIdx _), sep_lc (array64 ps.pColPtr _),
      sep_lc (BwenCscProbMem _ _)] at hm
    exact ⟨_, hm⟩
  have h3 : ∃ R3, (array64 ps.pGroupW pb.gWws ⋆ R3) m := by
    rw [sep_lc (array (t := i32) ps.pGroupKind _), sep_lc (array (t := i32) ps.pGroupPtr _),
      sep_lc (array64 ps.pHi _), sep_lc (array64 ps.pLo _), sep_lc (array64 ps.pRho _),
      sep_lc (array64 ps.pLamNeg _), sep_lc (array64 ps.pLamPos _), sep_lc (array64 ps.pY _),
      sep_lc (array64 ps.pVals _), sep_lc (array (t := i32) ps.pRowIdx _),
      sep_lc (array64 ps.pColPtr _), sep_lc (BwenCscProbMem _ _)] at hm
    exact ⟨_, hm⟩
  exact ⟨h1, h2, h3⟩

private theorem cscGrpMem_beta {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : betaPtr ≠ 0#64)
    (hm : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m) :
    ∃ R', (array64 betaPtr betaWs ⋆ R') m := by
  unfold CscGrpMem at hm; simp only [hne, ↓reduceIte, sep_assoc] at hm
  rw [sep_lc (CscProbMem probPtr ps pb)] at hm; exact ⟨_, hm⟩

private theorem cscGrpMem_out {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m) :
    ∃ R', (array64 outPtr outL.toWords ⋆ R') m := by
  unfold CscGrpMem BwenCertOutMem at hm; simp only [sep_assoc] at hm
  rw [sep_lc (array64 thetaPtr thetaWs),
    sep_lc (if betaPtr = 0#64 then emp else array64 betaPtr betaWs),
    sep_lc (CscProbMem probPtr ps pb)] at hm
  exact ⟨_, hm⟩

private theorem wp_grp_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 16)
    (hv : ps.toWords[i]'(list_lt 16 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  let ⟨_, hP⟩ := cscGrpMem_prob hm
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 16 rfl hi) hP, hk⟩

private theorem wp_grp_ld_out_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (ha : a.val = outPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 9)
    (hv : outL.toWords[i]'(list_lt 9 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load f64 a k) m :=
  let ⟨_, hO⟩ := cscGrpMem_out hm
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 9 rfl hi) hO, hk⟩

private theorem wp_grp_ld_f64_idx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ptr : BitVec 64} {xs : List (BitVec 64)} (j : BitVec 64) {a : Arg Val i64}
    {k : Val f64 → Expr Val Cont rs}
    (hArr : ∃ R', (array64 ptr xs ⋆ R') m)
    (ha : a.val = ptr + j * 8#64) (hj : j.toNat < xs.length)
    (hk : wp Γ Q X (k (xs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  let ⟨_, hA⟩ := hArr
  ⟨xs[j.toNat]'hj, (ha.trans (bv64_addr_idx8 ptr j)) ▸ loadVal_array64 hj hA, hk⟩

private theorem wp_grp_ld32_idx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ptr : BitVec 64} {xs : List (BitVec 32)} (j : BitVec 64) {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs}
    (hArr : ∃ R', (array (t := i32) ptr xs ⋆ R') m)
    (ha : a.val = ptr + j * 4#64) (hj : j.toNat < xs.length)
    (hk : wp Γ Q X (k (xs[j.toNat]'hj)) m) : wp Γ Q X (.load i32 a k) m :=
  let ⟨_, hA⟩ := hArr
  ⟨xs[j.toNat]'hj, (ha.trans (bv64_addr_idx4 ptr j)) ▸ loadVal_array (by decide) hj hA, hk⟩

private theorem csc_dot_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr j uOverDenHi : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, f64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hPres : OutPres out0 outL)
    (hf : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hargs : vals args = (probPtr, j, thetaPtr, uOverDenHi, outPtr, ()))
    (hVal : ValidatedCscProb ps pb M P) (hthetaL : thetaWs.length = P.n)
    (hjp : j.toNat < P.p) (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hk : ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
      OutPres out0 out' →
      CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out' R m' →
      (ok = true → f64IsFinite out'.tmp_lo = true ∧ f64IsFinite out'.tmp_hi = true ∧
        f64ValRat out'.tmp_lo ≤
          P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjp⟩ ∧
        P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjp⟩ ≤
          f64ValRat out'.tmp_hi) →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call "bwen_csc_dot_col" args k) m := by
  have hmDot : (CscProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆
      ((if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆ R)) m := by
    unfold CscGrpMem at hf; simp only [sep_assoc] at hf ⊢
    rw [sep_lc (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) (array64 thetaPtr thetaWs),
      sep_lc (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) (BwenCertOutMem outPtr outL)]
      at hf
    exact hf
  refine head_wp_call hargs (hDot (probPtr, j, thetaPtr, uOverDenHi, outPtr, ()) m _ X
    ⟨ps, pb, M, P, thetaWs, outL, (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆ R,
      hmDot, hVal, hthetaL, hjp, fun ok out' m' hEq hok => ?_⟩)
  rcases hEq with ⟨h1, h2, h3, h4, h5, h6, h7, hm'⟩
  have hPres' : OutPres out0 out' :=
    ⟨h1.trans hPres.1, h2.trans hPres.2.1, h3.trans hPres.2.2.1, h4.trans hPres.2.2.2.1,
     h5.trans hPres.2.2.2.2.1, h6.trans hPres.2.2.2.2.2.1, h7.trans hPres.2.2.2.2.2.2⟩
  have hf' : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out' R m' := by
    unfold CscGrpMem; simp only [sep_assoc] at hm' ⊢
    rw [sep_lc (BwenCertOutMem outPtr out')
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs),
      sep_lc (array64 thetaPtr thetaWs)
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs)] at hm'
    exact hm'
  refine hk ok out' m' hPres' hf' fun hT => ?_
  obtain ⟨hfLo, hfHi, hBd⟩ := hok hT
  exact ⟨hfLo, hfHi, hBd hCtx⟩

private theorem csc_coord_conj_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr j vLo vHi : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, f64, f64]}
    {k : Tup Val [f64] → Expr Val Cont rs}
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hf : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hargs : vals args = (probPtr, j, vLo, vHi, ()))
    (hVal : ValidatedCscProb ps pb M P) (hjp : j.toNat < P.p)
    (hk : ∀ r : BitVec 64,
      (f64IsFinite r = true → f64IsFinite vLo = true ∧ f64IsFinite vHi = true ∧
        ∀ v z : Rat, f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
          loSat (P.lo ⟨j.toNat, hjp⟩) z → hiSat (P.hi ⟨j.toNat, hjp⟩) z →
          v * z ≤ P.penCoord ⟨j.toNat, hjp⟩ z + f64ValRat r) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (Expr.call "bwen_csc_coord_conj_hi" args k) m :=
  head_wp_call hargs (hCoord (probPtr, j, vLo, vHi, ()) m _ X
    ⟨ps, pb, M, P,
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R,
      by unfold CscGrpMem at hf; simpa only [sep_assoc] using hf, hVal, hjp, hk⟩)

private def CscCase5JoinInv (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenCscProbStruct) (pb : CscProbBufs) (P : UnifiedProb) (gF : Fin P.effNg)
    (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop)
    (useBetaDir : Bool) (scale : BitVec 64) (mJ : Mem 64) : Prop :=
  ∃ (outJ : BwenCertOutStruct) (u : RVec P.p),
    OutPres out0 outJ ∧
    CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outJ R mJ ∧
    rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (u k)) ≤ ratSq (P.gWeight gF) ∧
    (useBetaDir = false → ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → u k = 0) ∧
    (useBetaDir = true → ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      ∀ uj : BitVec 64,
        floatResultRel .d (UnpackedFloat.mul .binary64
          (unpackFloat .d scale) (unpackFloat .d (betaWs.getD k.val 0#64))) uj →
        f64IsFinite uj = true → f64ValRat uj = u k)

private theorem csc_case5_join_zero {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} (useBetaDir : Bool) (hPres : OutPres out0 outL)
    (hf : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m) :
    CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R
      useBetaDir 0#64 m := by
  refine ⟨outL, fun _ => 0, hPres, hf, ?_, fun _ _ _ _ => rfl, fun _ k _ _ uj hRel hujF => ?_⟩
  · have h0 : rangeSum (p := P.p) (P.g0 gF) (P.g1 gF) (fun _ => ratSq 0) = 0 := by
      unfold rangeSum ratSq
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split; exact Rat.mul_zero 0; rfl),
        finSum_zero]
    rw [h0]; exact ratSq_nonneg _
  · have hujEq : uj = f64Mul 0#64 (betaWs.getD k.val 0#64) :=
      (floatResultRel_eq_pack_of_finite hRel hujF).2
    have hbF : f64IsFinite (betaWs.getD k.val 0#64) = true :=
      (f64IsFinite_operands_of_fmul (hujEq ▸ hujF)).2
    rw [hujEq]; exact f64ValRat_fmul_zero_left hbF (hujEq ▸ hujF)

private theorem csc_case5_join_beta_ok {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {scale usqChk unormChk : BitVec 64}
    (hPres : OutPres out0 outL)
    (hf : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hUsq : f64IsFinite usqChk = true →
      rangeSum (P.g0 gF) (P.g1 gF) (fun k : Fin P.p =>
        ratSq (f64ValRat (f64Mul scale (betaWs.getD k.val 0#64)))) ≤ f64ValRat usqChk)
    (hSqrt : f64IsFinite unormChk = true → f64IsFinite usqChk = true ∧
      0 ≤ f64ValRat usqChk ∧ 0 ≤ f64ValRat unormChk ∧
      f64ValRat usqChk ≤ ratSq (f64ValRat unormChk))
    (hunF : f64IsFinite unormChk = true) (hunLe : f64ValRat unormChk ≤ P.gWeight gF) :
    CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R
      true scale m := by
  obtain ⟨husqF, _, hunNN, husqLe⟩ := hSqrt hunF
  have hsqGw := ratSq_le_of_le_nonneg hunNN hunLe
  refine ⟨outL, fun k => f64ValRat (f64Mul scale (betaWs.getD k.val 0#64)), hPres, hf,
    Rat.le_trans (hUsq husqF) (Rat.le_trans husqLe hsqGw), (fun h => nomatch h),
    fun _ k _ _ uj hRel hujF => ?_⟩
  rw [(floatResultRel_eq_pack_of_finite hRel hujF).2]

/-! ## 4. Sliced Sub-ASTs (`c0_subexpr_slice!`) for the 5 Dispatch Cases -/

private c0_subexpr_slice! cscGrpEntrySlice from bwen_csc_group_conj_hi_body at []
  cut [kDisp at [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]]

private c0_subexpr! cscGrpDispatchSub from bwen_csc_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

private c0_subexpr_slice! cscGrpDispatchSlice from cscGrpDispatchSub at []
  cut [kC1 at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0],
       kC2 at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
               to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
               to_call "bwen_csc_group_is_pure", callSkip, to_jnz, jnzT, to_group, body 0],
       kC3 at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
               to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
               to_call "bwen_csc_group_is_pure", callSkip, to_jnz, jnzT,
               to_group, entry, to_jnz, jnzF, to_jnz, jnzF],
       kC4 at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
               to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
               to_call "bwen_csc_group_is_pure", callSkip, to_jnz, jnzF, to_group, body 0],
       kC5 at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
               to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
               to_call "bwen_csc_group_is_pure", callSkip, to_jnz, jnzF,
               to_group, entry, to_jnz, jnzF, to_jnz, jnzF]]

private c0_subexpr! cscCase1BwenSub from bwen_csc_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
   to_group, body 0]

private c0_subexpr! cscCase23ElitistSub from bwen_csc_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
   to_call "bwen_csc_group_is_pure", callSkip, to_jnz, jnzT]

private c0_subexpr! cscCase2PureElitistSub from cscCase23ElitistSub at
  [to_group, body 0]

private c0_subexpr! cscCase3GenElitistSub from cscCase23ElitistSub at
  [to_group, entry, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr! cscCase4PureSglSub from bwen_csc_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
   to_call "bwen_csc_group_is_pure", callSkip, to_jnz, jnzF, to_group, body 0]

private c0_subexpr! cscCase5GenSglSub from bwen_csc_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
   to_call "bwen_csc_group_is_pure", callSkip, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr_slice! cscCase5GenSglSlice from cscCase5GenSglSub at []
  cut [kL12 at [to_group, body 0, to_jnz, jnzF, to_group, body 0],
       k5a at [to_group, body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzT],
       k5b at [to_group, body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]]

private c0_subexpr! cscCase5Loop12Sub from cscCase5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0]

private c0_subexpr! cscCase5aSglSub from cscCase5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! cscCase5bSglSub from cscCase5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

private c0_subexpr_slice! cscCase5bSglSlice from cscCase5bSglSub at []
  cut [kFused at [to_group, body 0, to_jnz, jnzF, to_group, entry,
                  to_jnz, jnzT, to_jnz, jnzT, to_group, body 0]]

private c0_subexpr! cscCase5bFusedSub from cscCase5bSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0]

/-! ## 5. Case 1 (BWEN / `gw == 0`), Case 2 (Pure Elitist), Case 3 (General Elitist) -/

private theorem csc_case1_bwen_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 uOverDenHi : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hVal : ValidatedCscProb ps pb M P) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hBwenOrZero : P.gKind gF = .bwen ∨ P.gWeight gF = 0)
    (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hPres0 : OutPres out0 out0)
    (hf0 : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X (cscCase1BwenSub probPtr thetaPtr outPtr g0 g1 uOverDenHi) mem := by
  unfold cscCase1BwenSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hPpLt64 : P.p < 2 ^ 64 := nat_maxDim_lt64 P.hp.2
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ hg1LeP
  fsteps_straight
  refine wp_loop_inv_mu (ts := [f64, i64])
    (fun (sumHi, j, ()) ml => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      ∃ outL, OutPres out0 outL ∧
        CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        (f64IsFinite sumHi = true →
          ∃ c : RVec P.p,
            (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
              ∀ z, loSat (P.lo k) z → hiSat (P.hi k) z →
                P.xtVec θ k * z ≤ P.penCoord k z + c k) ∧
            rangeSum g0.toNat j.toNat c ≤ f64ValRat sumHi))
    (fun (_, j, ()) => g1.toNat - j.toNat)
    (fun J1 hJ1 => by
      fsteps_straight
      refine hJ1 (0#64, g0, ()) mem ⟨Nat.le_refl _, hg01, out0, hPres0, hf0, fun _ =>
        ⟨fun _ => 0, fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2), ?_⟩⟩
      rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl)
    (fun J1 (sumHi, j, ()) ml ⟨hjGe, hjLe, outL, hPresL, hfL, hSumInv⟩ ih1 => ?_)
  clear hf0
  fsteps_straight
  refine wp_jnz_ult (fun hjLt => ?_) (fun hjGe1 => ?_)
  · have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
    fsteps_straight
    refine csc_dot_grp_wp hDot hPresL hfL rfl hVal hthetaL hjp hCtx
      fun ok out1 m1 hPres1 hf1 hok => ?_
    fsteps_straight
    cases ok
    · refine wp_jnz_split (fun h => nomatch h) (fun _ => by
        fsteps_straight; exact hPinf out1 m1 hPres1 hf1)
    obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
    refine wp_jnz_split (fun _ => ?_) (fun h => nomatch h)
    fsteps_straight
    refine wp_grp_ld_out_f64 4 out1.tmp_lo hf1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_grp_ld_out_f64 5 out1.tmp_hi hf1 rfl (by decide) rfl ?_
    fsteps_straight
    refine csc_coord_conj_grp_wp hCoord hf1 rfl hVal hjp fun cj hcj => ?_
    fsteps_straight
    refine wp_jnz_bne (fun hcjExp => ?_) (fun _ => by
      fsteps_straight; exact hPinf out1 m1 hPres1 hf1)
    fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ _ fun sumHi' hAdd => ?_)
    fsteps_straight
    have hj1 := bv64_add1_lt hjp hPpLt64
    have hdec : g1.toNat - (j + 1#64).toNat < g1.toNat - j.toNat := by
      rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt
    have hcjF := (f64IsFinite_iff_expMask cj).mpr hcjExp
    obtain ⟨_, _, hcjBd⟩ := hcj hcjF
    refine ih1 (sumHi', j + 1#64, ()) m1 hdec
      ⟨hj1.symm ▸ Nat.le_succ_of_le hjGe, hj1.symm ▸ hjLt, out1, hPres1, hf1, ?_⟩
    rw [hj1]
    exact coord_sum_step hjGe hjp hSumInv
      (fun z hlo hhi => hcjBd (P.xtVec θ ⟨j.toNat, hjp⟩) z hloLe hhiGe hlo hhi) hAdd
  · fsteps_straight
    have hjEq : j.toNat = g1.toNat := Nat.le_antisymm hjLe hjGe1
    refine hQflat sumHi outL ml hPresL hfL fun hfS => ?_
    obtain ⟨c, hc, hsum⟩ := hSumInv hfS
    rw [hg0Eq, hjEq, hg1Eq] at hsum
    exact blockConjBound_mono
      (P.blockConj_bwen gF (P.xtVec θ) c hBwenOrZero
        (fun k hk1 hk2 => hc k (hg0Eq ▸ hk1) (hjEq.symm ▸ hg1Eq ▸ hk2))) hsum

private theorem csc_case2_pure_elitist_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hVal : ValidatedCscProb ps pb M P) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindEl : P.gKind gF = .elitist) (hgwV : f64ValRat gw = P.gWeight gF)
    (hgwPos : 0 < P.gWeight gF) (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hPres0 : OutPres out0 out0)
    (hf0 : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X (cscCase2PureElitistSub probPtr thetaPtr outPtr g0 g1 gw uOverDenHi) mem := by
  unfold cscCase2PureElitistSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hPpLt64 : P.p < 2 ^ 64 := nat_maxDim_lt64 P.hp.2
  have hlpL := hVal.hlpL; have hlnL := hVal.hlnL; have hC := hVal.hC
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ hg1LeP
  fsteps_straight
  refine wp_loop_inv_mu (ts := [f64, i64])
    (fun (mHi, j, ()) ml => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      f64IsFinite mHi = true ∧ 0 ≤ f64ValRat mHi ∧
      ∃ outL, OutPres out0 outL ∧
        CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        ∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
          P.xtVec θ k - P.lamPos k ≤ f64ValRat mHi ∧ -P.xtVec θ k - P.lamNeg k ≤ f64ValRat mHi)
    (fun (_, j, ()) => g1.toNat - j.toNat)
    (fun J2 hJ2 => by
      fsteps_straight
      exact hJ2 (0#64, g0, ()) mem ⟨Nat.le_refl _, hg01, f64IsFinite_zero,
        by rw [f64ValRat_zero]; exact Rat.le_refl, out0, hPres0, hf0,
        fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2)⟩)
    (fun J2 (mHi, j, ()) ml ⟨hjGe, hjLe, hmF, hmNN, outL, hPresL, hfL, hmBd⟩ ih2 => ?_)
  clear hf0
  fsteps_straight
  refine wp_jnz_ult (fun hjLt => ?_) (fun hjGe1 => ?_)
  · have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
    have hjLp : j.toNat < pb.lpWs.length := hlpL.symm ▸ hjp
    have hjLn : j.toNat < pb.lnWs.length := hlnL.symm ▸ hjp
    fsteps_straight
    refine csc_dot_grp_wp hDot hPresL hfL rfl hVal hthetaL hjp hCtx
      fun ok out1 m1 hPres1 hf1 hok => ?_
    fsteps_straight
    cases ok
    · refine wp_jnz_split (fun h => nomatch h) (fun _ => by
        fsteps_straight; exact hPinf out1 m1 hPres1 hf1)
    obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
    refine wp_jnz_split (fun _ => ?_) (fun h => nomatch h)
    fsteps_straight
    refine wp_grp_ld_out_f64 5 out1.tmp_hi hf1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_grp_ld_prob 8 ps.pLamPos hf1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_grp_ld_f64_idx j (cscGrpMem_lp hf1) rfl hjLp ?_
    fsteps_straight
    refine head_wp_call rfl (hSubHi _ _ _ _ fun sp hsp => ?_)
    fsteps_straight
    refine wp_grp_ld_out_f64 4 out1.tmp_lo hf1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_grp_ld_prob 9 ps.pLamNeg hf1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_grp_ld_f64_idx j (cscGrpMem_ln hf1) rfl hjLn ?_
    fsteps_straight
    refine head_wp_call rfl (hSubHi _ _ _ _ fun sn hsn => ?_)
    fsteps_straight
    refine wp_join0_same_eb True (fun Je hJe => ?_) (fun _ _ => by
      fsteps_straight; exact hPinf out1 m1 hPres1 hf1)
    fsteps_straight
    refine wp_jnz_bne (fun hspExp => ?_) (fun _ => by fsteps_straight; exact hJe trivial)
    fsteps_straight
    refine wp_jnz_bne (fun hsnExp => ?_) (fun _ => by fsteps_straight; exact hJe trivial)
    have hspF := (f64IsFinite_iff_expMask sp).mpr hspExp
    have hsnF := (f64IsFinite_iff_expMask sn).mpr hsnExp
    fsteps_straight
    refine wp_join_same_eb (ts := [f64]) (fun xs => IvMaxSpec sp sn xs.1)
      (fun Jm1 hJm1 => by
        fsteps_straight
        refine wp_jnz_f (ult_expMask_false_of_finite hspF) ?_
        fsteps_straight
        refine wp_jnz_f (ult_expMask_false_of_finite hsnF) ?_
        fsteps_straight
        refine wp_join_same_eb (ts := [f64]) (fun xs => IvMaxSpec sp sn xs.1)
          (fun Js hJs => by
            fsteps_straight
            refine wp_jnz_split
              (fun hgt => by
                fsteps_straight
                exact hJs (sp, ()) ⟨hspF, Rat.le_refl,
                  Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hspF hsnF).mp hgt)⟩)
              (fun hng => by
                fsteps_straight
                exact hJs (sn, ()) ⟨hsnF, f64_le_of_not_gt hspF hsnF hng, Rat.le_refl⟩))
          (fun _ xs hxs => by fsteps_straight; exact hJm1 xs hxs))
      (fun _ (mx1, ()) hmx1 => ?_)
    fsteps_straight
    refine wp_join_same_eb (ts := [f64]) (fun xs => IvMaxSpec 0#64 mx1 xs.1)
      (fun Jm2 hJm2 => by
        fsteps_straight
        refine wp_jnz_f (ult_expMask_false_of_finite f64IsFinite_zero) ?_
        fsteps_straight
        refine wp_jnz_f (ult_expMask_false_of_finite hmx1.1) ?_
        fsteps_straight
        refine wp_join_same_eb (ts := [f64]) (fun xs => IvMaxSpec 0#64 mx1 xs.1)
          (fun Js hJs => by
            fsteps_straight
            refine wp_jnz_split
              (fun hgt => by
                fsteps_straight
                exact hJs (0#64, ()) ⟨f64IsFinite_zero, Rat.le_refl,
                  Rat.le_of_lt ((fcmpLeaf_eq_rat_gt f64IsFinite_zero hmx1.1).mp hgt)⟩)
              (fun hng => by
                fsteps_straight
                exact hJs (mx1, ()) ⟨hmx1.1, f64_le_of_not_gt f64IsFinite_zero hmx1.1 hng,
                  Rat.le_refl⟩))
          (fun _ xs hxs => by fsteps_straight; exact hJm2 xs hxs))
      (fun _ (sj, ()) hsj => ?_)
    fsteps_straight
    refine wp_join_same_eb (ts := [f64]) (fun xs => IvMaxSpec mHi sj xs.1)
      (fun Jm3 hJm3 => by
        fsteps_straight
        refine wp_jnz_f (ult_expMask_false_of_finite hmF) ?_
        fsteps_straight
        refine wp_jnz_f (ult_expMask_false_of_finite hsj.1) ?_
        fsteps_straight
        refine wp_join_same_eb (ts := [f64]) (fun xs => IvMaxSpec mHi sj xs.1)
          (fun Js hJs => by
            fsteps_straight
            refine wp_jnz_split
              (fun hgt => by
                fsteps_straight
                exact hJs (mHi, ()) ⟨hmF, Rat.le_refl,
                  Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hmF hsj.1).mp hgt)⟩)
              (fun hng => by
                fsteps_straight
                exact hJs (sj, ()) ⟨hsj.1, f64_le_of_not_gt hmF hsj.1 hng, Rat.le_refl⟩))
          (fun _ xs hxs => by fsteps_straight; exact hJm3 xs hxs))
      (fun _ (mHi', ()) hmHi' => ?_)
    fsteps_straight
    have hj1 := bv64_add1_lt hjp hPpLt64
    have hdec : g1.toNat - (j + 1#64).toNat < g1.toNat - j.toNat := by
      rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt
    have hCj := hC ⟨j.toNat, hjp⟩
    have hspLe := (hsp hspF).2.2
    have hsnLe := (hsn hsnF).2.2
    dsimp only [Arg.val] at hspLe hsnLe
    have h0Le : (0 : Rat) ≤ f64ValRat sj := by have h := hsj.2.1; rwa [f64ValRat_zero] at h
    rw [getElem_eq_getD pb.lpWs 0#64 hjLp rfl, hCj.2.1] at hspLe
    rw [getElem_eq_getD pb.lnWs 0#64 hjLn rfl, hCj.2.2.2.1, f64ValRat_neg] at hsnLe
    refine ih2 (mHi', j + 1#64, ()) m1 hdec
      ⟨hj1.symm ▸ Nat.le_succ_of_le hjGe, hj1.symm ▸ hjLt, hmHi'.1,
        Rat.le_trans h0Le hmHi'.2.2, out1, hPres1, hf1, fun k hk1 hk2 => ?_⟩
    rw [hj1] at hk2
    by_cases hkj : k.val = j.toNat
    · rw [show k = ⟨j.toNat, hjp⟩ from Fin.ext hkj]
      exact ⟨Rat.le_trans (r_sub_le hhiGe)
          (Rat.le_trans hspLe (Rat.le_trans hmx1.2.1 (Rat.le_trans hsj.2.2 hmHi'.2.2))),
        Rat.le_trans (r_sub_le (r_neg_le_neg hloLe))
          (Rat.le_trans hsnLe (Rat.le_trans hmx1.2.2 (Rat.le_trans hsj.2.2 hmHi'.2.2)))⟩
    · have hprev := hmBd k hk1 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk2) hkj)
      exact ⟨Rat.le_trans hprev.1 hmHi'.2.1, Rat.le_trans hprev.2 hmHi'.2.1⟩
  · fsteps_straight
    refine head_wp_call rfl (hMulLo _ _ _ _ fun twoGwLo hTwoGw => ?_)
    fsteps_straight
    refine wp_join0_same_eb True (fun Je hJe => ?_) (fun _ _ => by
      fsteps_straight; exact hPinf outL ml hPresL hfL)
    fsteps_straight
    refine wp_jnz_bne (fun h2Exp => ?_) (fun _ => by fsteps_straight; exact hJe trivial)
    fsteps_straight
    refine wp_jnz_split (fun h2Gt => ?_) (fun _ => by fsteps_straight; exact hJe trivial)
    fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ _ fun sqHi hSq => ?_)
    fsteps_straight
    refine head_wp_call rfl (hDivHi _ _ _ _ fun res hRes => ?_)
    fsteps_straight
    have hjEq : j.toNat = g1.toNat := Nat.le_antisymm hjLe hjGe1
    refine hQflat res outL ml hPresL hfL fun hresF => ?_
    have h2F := (f64IsFinite_iff_expMask twoGwLo).mpr h2Exp
    have h2Pos : 0 < f64ValRat twoGwLo := (fcmpLeaf_gt_zero_iff h2F).mp h2Gt
    have h2Le := (hTwoGw h2F).2.2; dsimp only [Arg.val] at h2Le; rw [f64ValRat_two', hgwV] at h2Le
    obtain ⟨hsqF, _, _, hdivLe⟩ := hRes hresF
    have hsqLe := (hSq hsqF).2.2
    have hdiv1 : ratSq (f64ValRat mHi) / f64ValRat twoGwLo ≤ f64ValRat sqHi / f64ValRat twoGwLo :=
      rat_div_le_div_of_nonneg_right hsqLe h2Pos
    exact elitist_pure_blockConj P gF (P.xtVec θ) hKindEl hgwPos hmNN
      (fun k hk1 hk2 => hmBd k (hg0Eq ▸ hk1) (hjEq.symm ▸ hg1Eq ▸ hk2))
      h2Pos h2Le (Rat.le_trans hdiv1 hdivLe)

private theorem csc_case3_gen_elitist_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hVal : ValidatedCscProb ps pb M P) (hbetaNe : betaPtr ≠ 0#64)
    (hbetaLen : betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindEl : P.gKind gF = .elitist) (hgwV : f64ValRat gw = P.gWeight gF)
    (hgwPos : 0 < P.gWeight gF) (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hPres0 : OutPres out0 out0)
    (hf0 : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X (cscCase3GenElitistSub probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi) mem := by
  unfold cscCase3GenElitistSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hPpLt64 : P.p < 2 ^ 64 := nat_maxDim_lt64 P.hp.2
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ hg1LeP
  fsteps_straight
  refine wp_loop_inv_same (ts := [f64, i64])
    (fun (_, j, ()) => j.toNat ≤ g1.toNat) (fun (_, j, ()) => g1.toNat - j.toNat)
    (fun J3a hJ3a => by fsteps_straight; exact hJ3a (0#64, g0, ()) hg01)
    (fun J3a (sg, j, ()) hj3aLe ih3a => ?_)
  fsteps_straight
  refine wp_jnz_ult (fun hjLt => ?_) (fun _ => ?_)
  · have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
    fsteps_straight
    refine wp_grp_ld_f64_idx j (cscGrpMem_beta hbetaNe hf0) rfl (hbetaLen.symm ▸ hjp) ?_
    fsteps_straight
    have hj1 := bv64_add1_lt hjp hPpLt64
    exact ih3a (_, j + 1#64, ()) (by dsimp only; rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt)
      (by dsimp only; rw [hj1]; exact hjLt)
  · fsteps_straight
    refine wp_jnz_bne (fun _ => ?_) (fun _ => by fsteps_straight; exact hPinf out0 mem hPres0 hf0)
    fsteps_straight
    refine wp_loop_inv_mu (ts := [i64, f64, f64])
      (fun (j, uMax, h2Hi, ()) ml => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
        f64IsFinite uMax = true ∧ 0 ≤ f64ValRat uMax ∧
        ∃ outL, OutPres out0 outL ∧
          CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
          (f64IsFinite h2Hi = true →
            ∃ u c : RVec P.p,
              (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat → (u k).abs ≤ f64ValRat uMax) ∧
              (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
                ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                  (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
              rangeSum g0.toNat j.toNat c ≤ f64ValRat h2Hi))
      (fun (j, _, _, ()) => g1.toNat - j.toNat)
      (fun J3b hJ3b => by
        fsteps_straight
        refine hJ3b (g0, 0#64, 0#64, ()) mem ⟨Nat.le_refl _, hg01, f64IsFinite_zero,
          by rw [f64ValRat_zero]; exact Rat.le_refl, out0, hPres0, hf0, fun _ =>
          ⟨fun _ => 0, fun _ => 0, fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2),
            fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2), ?_⟩⟩
        rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl)
      (fun J3b (j, uMax, h2Hi, ()) ml ⟨hjGe, hjLe, huF, huNN, outL, hPresL, hfL, hH2Inv⟩ ih3b => ?_)
    clear hf0
    fsteps_straight
    refine wp_jnz_ult (fun hjLt => ?_) (fun hjGe1 => ?_)
    · have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
      have hjB : j.toNat < betaWs.length := hbetaLen.symm ▸ hjp
      fsteps_straight
      refine csc_dot_grp_wp hDot hPresL hfL rfl hVal hthetaL hjp hCtx
        fun ok out1 m1 hPres1 hf1 hok => ?_
      fsteps_straight
      cases ok
      · refine wp_jnz_split (fun h => nomatch h) (fun _ => by
          fsteps_straight; exact hPinf out1 m1 hPres1 hf1)
      obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
      refine wp_jnz_split (fun _ => ?_) (fun h => nomatch h)
      fsteps_straight
      refine wp_grp_ld_out_f64 4 out1.tmp_lo hf1 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_grp_ld_out_f64 5 out1.tmp_hi hf1 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_join_same_eb (ts := [f64]) (fun _ => True)
        (fun Juj hJuj => by
          fsteps_straight
          refine wp_grp_ld_f64_idx j (cscGrpMem_beta hbetaNe hf1) rfl hjB ?_
          fsteps_straight
          refine wp_jnz_split
            (fun _ => by fsteps_straight; exact hJuj (_, ()) trivial)
            (fun _ => by
              fsteps_straight
              refine wp_join_same_eb (ts := [f64]) (fun _ => True)
                (fun Juj2 hJuj2 => by
                  fsteps_straight
                  refine wp_grp_ld_f64_idx j (cscGrpMem_beta hbetaNe hf1) rfl hjB ?_
                  fsteps_straight
                  refine wp_jnz_split
                    (fun _ => by fsteps_straight; exact hJuj2 (_, ()) trivial)
                    (fun _ => by
                      fsteps_straight
                      refine wp_join_same_eb (ts := [f64]) (fun _ => True)
                        (fun Jcl hJcl => by
                          fsteps_straight
                          refine wp_join0_same_eb True
                            (fun Jn hJn => by
                              fsteps_straight
                              refine wp_jnz_split (fun _ => by fsteps_straight; exact hJn trivial)
                                (fun _ => by
                                  fsteps_straight
                                  refine wp_jnz_split
                                    (fun _ => by fsteps_straight; exact hJn trivial)
                                    (fun _ => by
                                      fsteps_straight
                                      refine wp_jnz_split
                                        (fun _ => by fsteps_straight; exact hJn trivial)
                                        (fun _ => by
                                          fsteps_straight
                                          refine wp_jnz_split
                                            (fun _ => by
                                              fsteps_straight; exact hJcl (_, ()) trivial)
                                            (fun _ => by
                                              fsteps_straight
                                              refine wp_jnz_split
                                                (fun _ => by
                                                  fsteps_straight; exact hJcl (_, ()) trivial)
                                                (fun _ => by
                                                  fsteps_straight; exact hJcl (_, ()) trivial))))))
                            (fun _ _ => by fsteps_straight; exact hJcl (_, ()) trivial))
                        (fun _ (uCl, ()) _ => by fsteps_straight; exact hJuj2 (uCl, ()) trivial)))
                (fun _ (u2, ()) _ => by fsteps_straight; exact hJuj (u2, ()) trivial)))
        (fun _ (uj, ()) _ => ?_)
      fsteps_straight
      refine wp_join_same_eb (ts := [f64])
        (fun xs => f64IsFinite uj = true → IvMaxSpec uMax (uj &&& ivAbsMask) xs.1)
        (fun Jmx hJmx => by
          fsteps_straight
          refine wp_jnz_f (ult_expMask_false_of_finite huF) ?_
          fsteps_straight
          refine wp_jnz_split
            (fun hnan => by
              fsteps_straight
              refine hJmx (_, ()) fun hujF => ?_
              have habsF : f64IsFinite (uj &&& ivAbsMask) = true := by
                rw [ivAbsMask]; rwa [f64IsFinite_fabs]
              exact False.elim (Bool.noConfusion (hnan.symm.trans
                (ult_expMask_false_of_finite habsF))))
            (fun _ => by
              fsteps_straight
              refine wp_join_same_eb (ts := [f64])
                (fun xs => f64IsFinite uj = true → IvMaxSpec uMax (uj &&& ivAbsMask) xs.1)
                (fun Js hJs => by
                  fsteps_straight
                  refine wp_jnz_split
                    (fun hgt => by
                      fsteps_straight
                      refine hJs (uMax, ()) fun hujF => ?_
                      have habsF : f64IsFinite (uj &&& ivAbsMask) = true := by
                        rw [ivAbsMask]; rwa [f64IsFinite_fabs]
                      exact ⟨huF, Rat.le_refl,
                        Rat.le_of_lt ((fcmpLeaf_eq_rat_gt huF habsF).mp hgt)⟩)
                    (fun hng => by
                      fsteps_straight
                      refine hJs (uj &&& ivAbsMask, ()) fun hujF => ?_
                      have habsF : f64IsFinite (uj &&& ivAbsMask) = true := by
                        rw [ivAbsMask]; rwa [f64IsFinite_fabs]
                      exact ⟨habsF, f64_le_of_not_gt huF habsF hng, Rat.le_refl⟩))
                (fun _ xs hxs => by fsteps_straight; exact hJmx xs hxs)))
        (fun _ (uMax', ()) huMax' => ?_)
      fsteps_straight
      refine head_wp_call rfl (hSubLo _ _ _ _ fun wLo hwLo => ?_)
      fsteps_straight
      refine head_wp_call rfl (hSubHi _ _ _ _ fun wHi hwHi => ?_)
      fsteps_straight
      refine csc_coord_conj_grp_wp hCoord hf1 rfl hVal hjp fun cj hcj => ?_
      fsteps_straight
      refine wp_jnz_bne (fun hcjExp => ?_) (fun _ => by
        fsteps_straight; exact hPinf out1 m1 hPres1 hf1)
      fsteps_straight
      refine head_wp_call rfl (hAddHi _ _ _ _ fun h2Hi' hAdd => ?_)
      fsteps_straight
      have hj1 := bv64_add1_lt hjp hPpLt64
      have hdec : g1.toNat - (j + 1#64).toNat < g1.toNat - j.toNat := by
        rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt
      have hcjF := (f64IsFinite_iff_expMask cj).mpr hcjExp
      obtain ⟨hwLoF, hwHiF, hcjBd⟩ := hcj hcjF
      obtain ⟨_, hujF, hwLoLe⟩ := hwLo hwLoF
      obtain ⟨_, _, hwHiGe⟩ := hwHi hwHiF
      have hmSpec := huMax' hujF
      have habsBd : (f64ValRat uj).abs ≤ f64ValRat uMax' := by
        have h := hmSpec.2.2; rw [ivAbsMask] at h; rwa [f64ValRat_fabs] at h
      refine ih3b (j + 1#64, uMax', h2Hi', ()) m1 hdec
        ⟨hj1.symm ▸ Nat.le_succ_of_le hjGe, hj1.symm ▸ hjLt, hmSpec.1,
          Rat.le_trans huNN hmSpec.2.1, out1, hPres1, hf1, ?_⟩
      rw [hj1]
      exact elitist_gen_step hjGe hjp hmSpec.2.1 habsBd hH2Inv
        (fun z hlo hhi =>
          hcjBd (P.xtVec θ ⟨j.toNat, hjp⟩ - f64ValRat uj) z
          (rat_sub_bracket_lo hwLoLe hloLe)
          (rat_sub_bracket_hi hwHiGe hhiGe) hlo hhi) hAdd
    · fsteps_straight
      refine head_wp_call rfl (hMulLo _ _ _ _ fun twoGwLo hTwoGw => ?_)
      fsteps_straight
      refine wp_join0_same_eb True (fun Je hJe => ?_) (fun _ _ => by
        fsteps_straight; exact hPinf outL ml hPresL hfL)
      fsteps_straight
      refine wp_jnz_bne (fun h2Exp => ?_) (fun _ => by fsteps_straight; exact hJe trivial)
      fsteps_straight
      refine wp_jnz_split (fun h2Gt => ?_) (fun _ => by fsteps_straight; exact hJe trivial)
      fsteps_straight
      refine head_wp_call rfl (hMulHi _ _ _ _ fun sqHi hSq => ?_)
      fsteps_straight
      refine head_wp_call rfl (hDivHi _ _ _ _ fun h1Hi hDiv => ?_)
      fsteps_straight
      refine head_wp_call rfl (hAddHi _ _ _ _ fun res hAdd => ?_)
      fsteps_straight
      have hjEq : j.toNat = g1.toNat := Nat.le_antisymm hjLe hjGe1
      refine hQflat res outL ml hPresL hfL fun hresF => ?_
      have h2F := (f64IsFinite_iff_expMask twoGwLo).mpr h2Exp
      have h2Pos : 0 < f64ValRat twoGwLo := (fcmpLeaf_gt_zero_iff h2F).mp h2Gt
      have h2Le := (hTwoGw h2F).2.2; dsimp only [Arg.val] at h2Le; rw [f64ValRat_two', hgwV] at h2Le
      obtain ⟨hh1F, hh2F, haddLe⟩ := hAdd hresF
      obtain ⟨hsqF, _, _, hdivLe⟩ := hDiv hh1F
      have hsqLe := (hSq hsqF).2.2
      obtain ⟨u, c, hu, hc, hsum⟩ := hH2Inv hh2F
      rw [hg0Eq, hjEq, hg1Eq] at hsum
      have hdiv1 : ratSq (f64ValRat uMax) / f64ValRat twoGwLo ≤
          f64ValRat sqHi / f64ValRat twoGwLo :=
        rat_div_le_div_of_nonneg_right hsqLe h2Pos
      exact elitist_general_blockConj P gF (P.xtVec θ) u c hKindEl hgwPos huNN
        (fun k hk1 hk2 => hu k (hg0Eq ▸ hk1) (hjEq.symm ▸ hg1Eq ▸ hk2))
        (fun k hk1 hk2 => hc k (hg0Eq ▸ hk1) (hjEq.symm ▸ hg1Eq ▸ hk2))
        h2Pos h2Le (Rat.le_trans hdiv1 hdivLe) hsum haddLe

/-! ## 6. Case 4 (Pure Group/SGL) & Case 5 (General Group/SGL) -/

private theorem csc_case4_pure_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hVal : ValidatedCscProb ps pb M P) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hPres0 : OutPres out0 out0)
    (hf0 : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X (cscCase4PureSglSub probPtr thetaPtr outPtr g0 g1 gw uOverDenHi) mem := by
  unfold cscCase4PureSglSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hPpLt64 : P.p < 2 ^ 64 := nat_maxDim_lt64 P.hp.2
  have hlpL := hVal.hlpL; have hlnL := hVal.hlnL; have hC := hVal.hC
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ hg1LeP
  fsteps_straight
  refine wp_loop_inv_mu (ts := [f64, i64])
    (fun (sqHi, j, ()) ml => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      ∃ outL, OutPres out0 outL ∧
        CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        (f64IsFinite sqHi = true →
          ∃ s : RVec P.p,
            (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
              0 ≤ s k ∧ P.xtVec θ k - P.lamPos k ≤ s k ∧ -P.xtVec θ k - P.lamNeg k ≤ s k) ∧
            rangeSum g0.toNat j.toNat (fun k => ratSq (s k)) ≤ f64ValRat sqHi))
    (fun (_, j, ()) => g1.toNat - j.toNat)
    (fun J4 hJ4 => by
      fsteps_straight
      refine hJ4 (0#64, g0, ()) mem ⟨Nat.le_refl _, hg01, out0, hPres0, hf0, fun _ =>
        ⟨fun _ => 0, fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2), ?_⟩⟩
      rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl)
    (fun J4 (sqHi, j, ()) ml ⟨hjGe, hjLe, outL, hPresL, hfL, hSqInv⟩ ih4 => ?_)
  clear hf0
  fsteps_straight
  refine wp_jnz_ult (fun hjLt => ?_) (fun hjGe1 => ?_)
  · have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
    have hjLp : j.toNat < pb.lpWs.length := hlpL.symm ▸ hjp
    have hjLn : j.toNat < pb.lnWs.length := hlnL.symm ▸ hjp
    fsteps_straight
    refine csc_dot_grp_wp hDot hPresL hfL rfl hVal hthetaL hjp hCtx
      fun ok out1 m1 hPres1 hf1 hok => ?_
    fsteps_straight
    cases ok
    · refine wp_jnz_split (fun h => nomatch h) (fun _ => by
        fsteps_straight; exact hPinf out1 m1 hPres1 hf1)
    obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
    refine wp_jnz_split (fun _ => ?_) (fun h => nomatch h)
    fsteps_straight
    refine wp_grp_ld_out_f64 5 out1.tmp_hi hf1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_grp_ld_prob 8 ps.pLamPos hf1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_grp_ld_f64_idx j (cscGrpMem_lp hf1) rfl hjLp ?_
    fsteps_straight
    refine head_wp_call rfl (hSubHi _ _ _ _ fun sp hsp => ?_)
    fsteps_straight
    refine wp_grp_ld_out_f64 4 out1.tmp_lo hf1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_grp_ld_prob 9 ps.pLamNeg hf1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_grp_ld_f64_idx j (cscGrpMem_ln hf1) rfl hjLn ?_
    fsteps_straight
    refine head_wp_call rfl (hSubHi _ _ _ _ fun sn hsn => ?_)
    fsteps_straight
    refine wp_join0_same_eb True (fun Je hJe => ?_) (fun _ _ => by
      fsteps_straight; exact hPinf out1 m1 hPres1 hf1)
    fsteps_straight
    refine wp_jnz_bne (fun hspExp => ?_) (fun _ => by fsteps_straight; exact hJe trivial)
    fsteps_straight
    refine wp_jnz_bne (fun hsnExp => ?_) (fun _ => by fsteps_straight; exact hJe trivial)
    have hspF := (f64IsFinite_iff_expMask sp).mpr hspExp
    have hsnF := (f64IsFinite_iff_expMask sn).mpr hsnExp
    fsteps_straight
    refine wp_join_same_eb (ts := [f64]) (fun xs => IvMaxSpec sp sn xs.1)
      (fun Jm1 hJm1 => by
        fsteps_straight
        refine wp_jnz_f (ult_expMask_false_of_finite hspF) ?_
        fsteps_straight
        refine wp_jnz_f (ult_expMask_false_of_finite hsnF) ?_
        fsteps_straight
        refine wp_join_same_eb (ts := [f64]) (fun xs => IvMaxSpec sp sn xs.1)
          (fun Js hJs => by
            fsteps_straight
            refine wp_jnz_split
              (fun hgt => by
                fsteps_straight
                exact hJs (sp, ()) ⟨hspF, Rat.le_refl,
                  Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hspF hsnF).mp hgt)⟩)
              (fun hng => by
                fsteps_straight
                exact hJs (sn, ()) ⟨hsnF, f64_le_of_not_gt hspF hsnF hng, Rat.le_refl⟩))
          (fun _ xs hxs => by fsteps_straight; exact hJm1 xs hxs))
      (fun _ (mx1, ()) hmx1 => ?_)
    fsteps_straight
    refine wp_join_same_eb (ts := [f64]) (fun xs => IvMaxSpec 0#64 mx1 xs.1)
      (fun Jm2 hJm2 => by
        fsteps_straight
        refine wp_jnz_f (ult_expMask_false_of_finite f64IsFinite_zero) ?_
        fsteps_straight
        refine wp_jnz_f (ult_expMask_false_of_finite hmx1.1) ?_
        fsteps_straight
        refine wp_join_same_eb (ts := [f64]) (fun xs => IvMaxSpec 0#64 mx1 xs.1)
          (fun Js hJs => by
            fsteps_straight
            refine wp_jnz_split
              (fun hgt => by
                fsteps_straight
                exact hJs (0#64, ()) ⟨f64IsFinite_zero, Rat.le_refl,
                  Rat.le_of_lt ((fcmpLeaf_eq_rat_gt f64IsFinite_zero hmx1.1).mp hgt)⟩)
              (fun hng => by
                fsteps_straight
                exact hJs (mx1, ()) ⟨hmx1.1, f64_le_of_not_gt f64IsFinite_zero hmx1.1 hng,
                  Rat.le_refl⟩))
          (fun _ xs hxs => by fsteps_straight; exact hJm2 xs hxs))
      (fun _ (sj, ()) hsj => ?_)
    fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ _ fun sqj hMul => ?_)
    fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ _ fun sqHi' hAdd => ?_)
    fsteps_straight
    have hj1 := bv64_add1_lt hjp hPpLt64
    have hdec : g1.toNat - (j + 1#64).toNat < g1.toNat - j.toNat := by
      rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt
    have hCj := hC ⟨j.toNat, hjp⟩
    have hspLe := (hsp hspF).2.2; have hsnLe := (hsn hsnF).2.2
    dsimp only [Arg.val] at hspLe hsnLe
    rw [getElem_eq_getD pb.lpWs 0#64 hjLp rfl, hCj.2.1] at hspLe
    rw [getElem_eq_getD pb.lnWs 0#64 hjLn rfl, hCj.2.2.2.1, f64ValRat_neg] at hsnLe
    have h0Le : (0 : Rat) ≤ f64ValRat sj := by have h := hsj.2.1; rwa [f64ValRat_zero] at h
    refine ih4 (sqHi', j + 1#64, ()) m1 hdec
      ⟨hj1.symm ▸ Nat.le_succ_of_le hjGe, hj1.symm ▸ hjLt, out1, hPres1, hf1, ?_⟩
    rw [hj1]
    exact sq_sum_step hjGe hjp hSqInv
      ⟨h0Le, Rat.le_trans (r_sub_le hhiGe) (Rat.le_trans hspLe (Rat.le_trans hmx1.2.1 hsj.2.2)),
        Rat.le_trans (r_sub_le (r_neg_le_neg hloLe))
          (Rat.le_trans hsnLe (Rat.le_trans hmx1.2.2 hsj.2.2))⟩ hMul hAdd
  · fsteps_straight
    refine head_wp_call rfl (hSqrtHi _ _ _ _ fun normHi hSqrt => ?_)
    fsteps_straight
    refine wp_join0_same_eb True (fun Je hJe => ?_) (fun _ _ => by
      fsteps_straight; exact hPinf outL ml hPresL hfL)
    fsteps_straight
    refine wp_jnz_bne (fun hnormExp => ?_) (fun _ => by fsteps_straight; exact hJe trivial)
    fsteps_straight
    refine wp_jnz_split (fun hnormCmp => ?_) (fun _ => by fsteps_straight; exact hJe trivial)
    fsteps_straight
    have hjEq : j.toNat = g1.toNat := Nat.le_antisymm hjLe hjGe1
    refine hQflat 0#64 outL ml hPresL hfL fun _ => ?_
    have hnormF := (f64IsFinite_iff_expMask normHi).mpr hnormExp
    have hnormLe : f64ValRat normHi ≤ P.gWeight gF := by
      rw [← hgwV]; exact (fcmpLeaf_eq_rat_le hnormF hgwF).mp hnormCmp
    obtain ⟨hsqF, _, hnormNN, hsqLe⟩ := hSqrt hnormF
    obtain ⟨s, hs, hsum⟩ := hSqInv hsqF
    rw [hg0Eq, hjEq, hg1Eq] at hsum
    exact groupSgl_pure_blockConj P gF (P.xtVec θ) s hKindSgl
      (fun k hk1 hk2 => hs k (hg0Eq ▸ hk1) (hjEq.symm ▸ hg1Eq ▸ hk2)) hsum hnormNN hsqLe hnormLe

private theorem csc_case5_loop12_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 uOverDenHi scaleJ : BitVec 64} {useBetaDir : Bool}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mJ : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hVal : ValidatedCscProb ps pb M P) (hbetaNe : betaPtr ≠ 0#64)
    (hbetaLen : betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl) (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hJoin : CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
      betaWs thetaWs out0 R useBetaDir scaleJ mJ)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X (cscCase5Loop12Sub probPtr betaPtr thetaPtr outPtr g0 g1 uOverDenHi useBetaDir
      scaleJ) mJ := by
  unfold cscCase5Loop12Sub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hPpLt64 : P.p < 2 ^ 64 := nat_maxDim_lt64 P.hp.2
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ hg1LeP
  rcases hJoin with ⟨outJ, u, hPresJ, hfJ, huNorm, huFalse, huTrue⟩
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64, f64])
    (fun (jF, h2Hi, ()) ml => g0.toNat ≤ jF.toNat ∧ jF.toNat ≤ g1.toNat ∧
      ∃ outL, OutPres out0 outL ∧
        CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        (f64IsFinite h2Hi = true →
          ∃ c : RVec P.p,
            (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < jF.toNat →
              ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
            rangeSum g0.toNat jF.toNat c ≤ f64ValRat h2Hi))
    (fun (jF, _, ()) => g1.toNat - jF.toNat)
    (fun J12 hJ12 => by
      fsteps_straight
      refine hJ12 (g0, 0#64, ()) mJ ⟨Nat.le_refl _, hg01, outJ, hPresJ, hfJ, fun _ =>
        ⟨fun _ => 0, fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2), ?_⟩⟩
      rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl)
    (fun J12 (jF, h2Hi, ()) ml ⟨hjGe, hjLe, outL, hPresL, hfL, hH2Inv⟩ ih12 => ?_)
  clear hfJ
  fsteps_straight
  refine wp_jnz_ult (fun hjLt => ?_) (fun hjGe1 => ?_)
  · have hjp : jF.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
    have hjB : jF.toNat < betaWs.length := hbetaLen.symm ▸ hjp
    fsteps_straight
    refine csc_dot_grp_wp hDot hPresL hfL rfl hVal hthetaL hjp hCtx
      fun ok out1 m1 hPres1 hf1 hok => ?_
    fsteps_straight
    cases ok
    · refine wp_jnz_split (fun h => nomatch h) (fun _ => by
        fsteps_straight; exact hPinf out1 m1 hPres1 hf1)
    obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
    refine wp_jnz_split (fun _ => ?_) (fun h => nomatch h)
    fsteps_straight
    refine wp_join_same_eb (ts := [f64])
      (fun xs => f64IsFinite xs.1 = true → f64ValRat xs.1 = u ⟨jF.toNat, hjp⟩)
      (fun Juj hJuj => by
        fsteps_straight
        refine wp_jnz_split
          (fun hTrue => by
            fsteps_straight
            refine wp_grp_ld_f64_idx jF (cscGrpMem_beta hbetaNe hf1) rfl hjB ?_
            fsteps_straight
            rename_i hRel; revert r hRel; intro uj hRel
            refine hJuj (uj, ()) fun hujF => ?_
            rw [getElem_eq_getD betaWs 0#64 hjB rfl] at hRel
            exact huTrue hTrue ⟨jF.toNat, hjp⟩ (hg0Eq ▸ hjGe) (hg1Eq ▸ hjLt) uj hRel hujF)
          (fun hFalse => by
            fsteps_straight
            refine hJuj (0#64, ()) fun _ => ?_
            rw [f64ValRat_zero, huFalse hFalse ⟨jF.toNat, hjp⟩ (hg0Eq ▸ hjGe) (hg1Eq ▸ hjLt)]))
      (fun _ (uj, ()) hujEq => ?_)
    fsteps_straight
    refine wp_grp_ld_out_f64 4 out1.tmp_lo hf1 rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call rfl (hSubLo _ _ _ _ fun wLo hwLo => ?_)
    fsteps_straight
    refine wp_grp_ld_out_f64 5 out1.tmp_hi hf1 rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call rfl (hSubHi _ _ _ _ fun wHi hwHi => ?_)
    fsteps_straight
    refine csc_coord_conj_grp_wp hCoord hf1 rfl hVal hjp fun cj hcj => ?_
    fsteps_straight
    refine wp_jnz_bne (fun hcjExp => ?_) (fun _ => by
      fsteps_straight; exact hPinf out1 m1 hPres1 hf1)
    fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ _ fun h2Hi' hAdd => ?_)
    fsteps_straight
    have hj1 := bv64_add1_lt hjp hPpLt64
    have hdec : g1.toNat - (jF + 1#64).toNat < g1.toNat - jF.toNat := by
      rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt
    have hcjF := (f64IsFinite_iff_expMask cj).mpr hcjExp
    obtain ⟨hwLoF, hwHiF, hcjBd⟩ := hcj hcjF
    obtain ⟨_, hujF, hwLoLe⟩ := hwLo hwLoF
    obtain ⟨_, _, hwHiGe⟩ := hwHi hwHiF
    have huE := hujEq hujF
    refine ih12 (jF + 1#64, h2Hi', ()) m1 hdec
      ⟨hj1.symm ▸ Nat.le_succ_of_le hjGe, hj1.symm ▸ hjLt, out1, hPres1, hf1, ?_⟩
    rw [hj1]
    exact coord_sum_step (v := fun k => P.xtVec θ k - u k) hjGe hjp hH2Inv
      (fun z hlo hhi => hcjBd (P.xtVec θ ⟨jF.toNat, hjp⟩ - u ⟨jF.toNat, hjp⟩) z
        (huE ▸ rat_sub_bracket_lo hwLoLe hloLe)
        (huE ▸ rat_sub_bracket_hi hwHiGe hhiGe) hlo hhi) hAdd
  · fsteps_straight
    have hjEq : jF.toNat = g1.toNat := Nat.le_antisymm hjLe hjGe1
    refine hQflat h2Hi outL ml hPresL hfL fun hfH => ?_
    obtain ⟨c, hc, hsum⟩ := hH2Inv hfH
    rw [hg0Eq, hjEq, hg1Eq] at hsum
    exact groupSgl_infconv_blockConj P gF (P.xtVec θ) u c hKindSgl huNorm
      (fun k hk1 hk2 => hc k (hg0Eq ▸ hk1) (hjEq.symm ▸ hg1Eq ▸ hk2)) hsum

private theorem csc_case5a_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw bnorm2 j0 : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J5 : Cont [i64, f64]} {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hbetaNe : betaPtr ≠ 0#64) (hbetaLen : betaWs.length = P.p)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hT : fcmpLeaf .gt .d bnorm2 0#64 = true)
    (hPres0 : OutPres out0 out0)
    (hf0 : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hJ5 : ∀ (xs : Tup Val [i64, f64]) (mJ : Mem 64),
      CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
        betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) xs.2.1 mJ → J5 xs mJ) :
    wp Γ Q X (cscCase5aSglSub betaPtr g0 g1 gw bnorm2 j0 (J5, ())) mem := by
  unfold cscCase5aSglSub
  have hPpLt64 : P.p < 2 ^ 64 := nat_maxDim_lt64 P.hp.2
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ hg1LeP
  fsteps_straight
  refine wp_join_same_eb (ts := [f64]) (fun _ => True)
    (fun Jsc hJsc => by
      fsteps_straight
      refine wp_jnz_split (fun _ => by fsteps_straight; exact hJsc (_, ()) trivial)
        (fun _ => by fsteps_straight; exact hJsc (_, ()) trivial))
    (fun _ (scale0, ()) _ => ?_)
  fsteps_straight
  refine wp_join_same_eb (ts := [i64, f64, i32]) (fun _ => True)
    (fun JtrOut hJtrOut => by
      fsteps_straight
      refine wp_loop_inv_same (ts := [i64, f64, i32])
        (fun (_, _, tries, ()) => tries.toNat ≤ 6) (fun (_, _, tries, ()) => 6 - tries.toNat)
        (fun Jtr hJtr => by
          fsteps_straight; exact hJtr (j0, scale0, 0#32, ()) (by dsimp only; decide))
        (fun Jtr (jT, scaleT, tries, ()) htrLe ihtr => ?_)
      fsteps_straight
      refine wp_jnz_ult (fun htLt => ?_) (fun _ => by
        fsteps_straight; exact hJtrOut (jT, scaleT, tries, ()) trivial)
      fsteps_straight
      refine wp_loop_inv_same (ts := [i64, f64])
        (fun (jI, _, ()) => jI.toNat ≤ g1.toNat) (fun (jI, _, ()) => g1.toNat - jI.toNat)
        (fun Ji hJi => by fsteps_straight; exact hJi (g0, 0#64, ()) hg01)
        (fun Ji (jI, usqI, ()) hjILe ihI => ?_)
      fsteps_straight
      refine wp_jnz_ult (fun hjLt => ?_) (fun _ => ?_)
      · have hjp : jI.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
        fsteps_straight
        refine wp_grp_ld_f64_idx jI (cscGrpMem_beta hbetaNe hf0) rfl (hbetaLen.symm ▸ hjp) ?_
        fsteps_straight
        refine head_wp_call rfl (hMulHi _ _ _ _ fun _ _ => ?_)
        fsteps_straight
        refine head_wp_call rfl (hAddHi _ _ _ _ fun _ _ => ?_)
        fsteps_straight
        have hj1 := bv64_add1_lt hjp hPpLt64
        exact ihI (jI + 1#64, _, ()) (by dsimp only; rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt)
          (by dsimp only; rw [hj1]; exact hjLt)
      · fsteps_straight
        refine head_wp_call rfl (hSqrtHi _ _ _ _ fun unormHi _ => ?_)
        fsteps_straight
        refine wp_join0_same_eb True
          (fun Je hJe => by
            fsteps_straight
            refine wp_jnz_bne
              (fun _ => by
                fsteps_straight
                refine wp_jnz_split
                  (fun _ => by fsteps_straight; exact hJtrOut (jI, scaleT, tries, ()) trivial)
                  (fun _ => by fsteps_straight; exact hJe trivial))
              (fun _ => by fsteps_straight; exact hJe trivial))
          (fun _ _ => by
            fsteps_straight
            refine wp_jnz_bne
              (fun _ => by
                fsteps_straight
                refine wp_jnz_split (fun _ => ?_)
                  (fun _ => by fsteps_straight; exact hJtrOut (jI, 0#64, tries, ()) trivial)
                fsteps_straight
                refine head_wp_call rfl (hDivLo _ _ _ _ fun _ _ => ?_)
                fsteps_straight
                refine head_wp_call rfl (hMulLo _ _ _ _ fun _ _ => ?_)
                fsteps_straight
                refine head_wp_call rfl (hDn _ _ _ _ ?_)
                fsteps_straight
                have ht1 := bv32_add1_lt6 htLt
                exact ihtr (jI, _, tries + 1#32, ())
                  (by dsimp only; rw [ht1]; exact Nat.sub_succ_lt_self 6 _ htLt)
                  (by dsimp only; rw [ht1]; exact htLt))
              (fun _ => by fsteps_straight; exact hJtrOut (jI, 0#64, tries, ()) trivial)))
    (fun _ (_, scaleB, _, ()) _ => ?_)
  fsteps_straight
  refine wp_loop_inv_same (ts := [i64, f64])
    (fun (jC, usqChk, ()) => g0.toNat ≤ jC.toNat ∧ jC.toNat ≤ g1.toNat ∧
      (f64IsFinite usqChk = true →
        rangeSum g0.toNat jC.toNat (fun k : Fin P.p =>
          ratSq (f64ValRat (f64Mul scaleB (betaWs.getD k.val 0#64)))) ≤ f64ValRat usqChk))
    (fun (jC, _, ()) => g1.toNat - jC.toNat)
    (fun Jc hJc => by
      fsteps_straight
      refine hJc (g0, 0#64, ()) ⟨Nat.le_refl _, hg01, fun _ => ?_⟩
      rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl)
    (fun Jc (jC, usqChk, ()) ⟨hjGe, hjLe, hUsqInv⟩ ihC => ?_)
  fsteps_straight
  refine wp_jnz_ult (fun hjLt => ?_) (fun hjGe1 => ?_)
  · have hjp : jC.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
    have hjB : jC.toNat < betaWs.length := hbetaLen.symm ▸ hjp
    fsteps_straight
    refine wp_grp_ld_f64_idx jC (cscGrpMem_beta hbetaNe hf0) rfl hjB ?_
    fsteps_straight
    rename_i hRel; revert r hRel; intro uj hRel
    refine head_wp_call rfl (hMulHi _ _ _ _ fun usqj hMul => ?_)
    fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ _ fun usqChk' hAdd => ?_)
    fsteps_straight
    have hj1 := bv64_add1_lt hjp hPpLt64
    have hdec : g1.toNat - (jC + 1#64).toNat < g1.toNat - jC.toNat := by
      rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt
    rw [getElem_eq_getD betaWs 0#64 hjB rfl] at hRel
    refine ihC (jC + 1#64, usqChk', ()) hdec
      ⟨hj1.symm ▸ Nat.le_succ_of_le hjGe, hj1.symm ▸ hjLt, ?_⟩
    rw [hj1]; exact beta_dir_usq_step hjGe hjp hUsqInv hRel hMul hAdd
  · fsteps_straight
    refine head_wp_call rfl (hSqrtHi _ _ _ _ fun unormChk hSqrt => ?_)
    fsteps_straight
    refine wp_join_same_eb (ts := [f64])
      (fun xs => CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
        betaWs thetaWs out0 R true xs.1 mem)
      (fun JscOut hJscOut => by
        fsteps_straight
        refine wp_jnz_bne
          (fun hunExp => by
            fsteps_straight
            refine wp_jnz_split
              (fun hunCmp => by
                fsteps_straight
                have hjEq : jC.toNat = g1.toNat := Nat.le_antisymm hjLe hjGe1
                have hunF := (f64IsFinite_iff_expMask unormChk).mpr hunExp
                have hunLe : f64ValRat unormChk ≤ P.gWeight gF := by
                  rw [← hgwV]; exact (fcmpLeaf_eq_rat_le hunF hgwF).mp hunCmp
                rw [hg0Eq, hjEq, hg1Eq] at hUsqInv
                exact hJscOut (scaleB, ())
                  (csc_case5_join_beta_ok hPres0 hf0 hUsqInv hSqrt hunF hunLe))
              (fun _ => by
                fsteps_straight; exact hJscOut (0#64, ()) (csc_case5_join_zero true hPres0 hf0)))
          (fun _ => by
            fsteps_straight; exact hJscOut (0#64, ()) (csc_case5_join_zero true hPres0 hf0)))
      (fun _ (scaleOut, ()) hScOut => by
        fsteps_straight; exact hJ5 (jC, scaleOut, ()) mem (hT.symm ▸ hScOut))

private theorem csc_case5b_fused_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi scaleS : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J5b : Cont [i64, f64]} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hVal : ValidatedCscProb ps pb M P)
    (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hPresL : OutPres out0 outL)
    (hfL : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R)
    (hJ5b : ∀ (xs : Tup Val [i64, f64]) (mOut : Mem 64),
      CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
        betaWs thetaWs out0 R false xs.2.1 mOut → J5b xs mOut) :
    wp Γ Q X (cscCase5bFusedSub probPtr thetaPtr outPtr g0 g1 gw uOverDenHi (J5b, ()) scaleS)
      ml := by
  unfold cscCase5bFusedSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hPpLt64 : P.p < 2 ^ 64 := nat_maxDim_lt64 P.hp.2
  have hlpL := hVal.hlpL; have hlnL := hVal.hlnL
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ hg1LeP
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64, f64, f64])
    (fun (jT, usqC, h2T, ()) m2 => g0.toNat ≤ jT.toNat ∧ jT.toNat ≤ g1.toNat ∧
      ∃ out2, OutPres out0 out2 ∧
        CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out2 R m2 ∧
        (f64IsFinite usqC = true → f64IsFinite h2T = true →
          ∃ u c : RVec P.p,
            rangeSum g0.toNat jT.toNat (fun k => ratSq (u k)) ≤ f64ValRat usqC ∧
            (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < jT.toNat →
              ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
            rangeSum g0.toNat jT.toNat c ≤ f64ValRat h2T))
    (fun (jT, _, _, ()) => g1.toNat - jT.toNat)
    (fun Jt hJt => by
      fsteps_straight
      refine hJt (g0, 0#64, 0#64, ()) ml ⟨Nat.le_refl _, hg01, outL, hPresL, hfL, fun _ _ =>
        ⟨fun _ => 0, fun _ => 0, ?_, fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2), ?_⟩⟩
      · rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
      · rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl)
    (fun Jt (jT, usqC, h2T, ()) m2 ⟨hjGe, hjLe, out2, hPres2, hf2, hFusedInv⟩ ihT => ?_)
  clear hfL
  fsteps_straight
  refine wp_jnz_ult (fun hjLt => ?_) (fun hjGe1 => ?_)
  · have hjp : jT.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
    have hjLp : jT.toNat < pb.lpWs.length := hlpL.symm ▸ hjp
    have hjLn : jT.toNat < pb.lnWs.length := hlnL.symm ▸ hjp
    fsteps_straight
    refine csc_dot_grp_wp hDot hPres2 hf2 rfl hVal hthetaL hjp hCtx
      fun ok out3 m3 hPres3 hf3 hok => ?_
    fsteps_straight
    cases ok
    · refine wp_jnz_split (fun h => nomatch h) (fun _ => by
        fsteps_straight; exact hPinf out3 m3 hPres3 hf3)
    obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
    refine wp_jnz_split (fun _ => ?_) (fun h => nomatch h)
    fsteps_straight
    refine wp_grp_ld_out_f64 4 out3.tmp_lo hf3 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_grp_ld_out_f64 5 out3.tmp_hi hf3 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_join_same_eb (ts := [f64]) (fun _ => True)
      (fun Jsm hJsm => by
        fsteps_straight
        refine wp_grp_ld_prob 8 ps.pLamPos hf3 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_grp_ld_f64_idx jT (cscGrpMem_lp hf3) rfl hjLp ?_
        fsteps_straight
        refine wp_jnz_split
          (fun _ => by
            fsteps_straight
            refine wp_grp_ld_prob 8 ps.pLamPos hf3 rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_grp_ld_f64_idx jT (cscGrpMem_lp hf3) rfl hjLp ?_
            fsteps_straight; exact hJsm (_, ()) trivial)
          (fun _ => by
            fsteps_straight
            refine wp_join_same_eb (ts := [f64]) (fun _ => True)
              (fun Jsm2 hJsm2 => by
                fsteps_straight
                refine wp_grp_ld_prob 9 ps.pLamNeg hf3 rfl (by decide) rfl ?_
                fsteps_straight
                refine wp_grp_ld_f64_idx jT (cscGrpMem_ln hf3) rfl hjLn ?_
                fsteps_straight
                refine wp_jnz_split
                  (fun _ => by
                    fsteps_straight
                    refine wp_grp_ld_prob 9 ps.pLamNeg hf3 rfl (by decide) rfl ?_
                    fsteps_straight
                    refine wp_grp_ld_f64_idx jT (cscGrpMem_ln hf3) rfl hjLn ?_
                    fsteps_straight; exact hJsm2 (_, ()) trivial)
                  (fun _ => by fsteps_straight; exact hJsm2 (_, ()) trivial))
              (fun _ (sm2, ()) _ => by fsteps_straight; exact hJsm (sm2, ()) trivial)))
      (fun _ (sm, ()) _ => ?_)
    fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ _ fun usqj hMulU => ?_)
    fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ _ fun usqC' hAddU => ?_)
    fsteps_straight
    refine wp_grp_ld_out_f64 4 out3.tmp_lo hf3 rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call rfl (hSubLo _ _ _ _ fun wLo hwLo => ?_)
    fsteps_straight
    refine wp_grp_ld_out_f64 5 out3.tmp_hi hf3 rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call rfl (hSubHi _ _ _ _ fun wHi hwHi => ?_)
    fsteps_straight
    refine csc_coord_conj_grp_wp hCoord hf3 rfl hVal hjp fun cj hcj => ?_
    fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ _ fun h2T' hAddH => ?_)
    fsteps_straight
    have hj1 := bv64_add1_lt hjp hPpLt64
    have hdec : g1.toNat - (jT + 1#64).toNat < g1.toNat - jT.toNat := by
      rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt
    refine ihT (jT + 1#64, usqC', h2T', ()) m3 hdec
      ⟨hj1.symm ▸ Nat.le_succ_of_le hjGe, hj1.symm ▸ hjLt, out3, hPres3, hf3, ?_⟩
    rw [hj1]
    exact fused_sgl_step hjGe hjp hFusedInv hMulU hAddU
      (fun hcjF z hlo hhi => by
        obtain ⟨hwLoF, hwHiF, hcjBd⟩ := hcj hcjF
        obtain ⟨_, _, hwLoLe⟩ := hwLo hwLoF
        obtain ⟨_, _, hwHiGe⟩ := hwHi hwHiF
        exact hcjBd _ z (rat_sub_bracket_lo hwLoLe hloLe)
          (rat_sub_bracket_hi hwHiGe hhiGe) hlo hhi) hAddH
  · fsteps_straight
    refine head_wp_call rfl (hSqrtHi _ _ _ _ fun unormChk hSqrt => ?_)
    fsteps_straight
    refine wp_jnz_bne
      (fun hunExp => by
        fsteps_straight
        refine wp_jnz_split
          (fun hunCmp => by
            fsteps_straight
            refine wp_join_same_eb (ts := [f64]) (fun xs =>
              f64IsFinite xs.1 = true →
                P.BlockConjBound gF (P.xtVec θ) (f64ValRat xs.1))
              (fun Jr hJr => by
                fsteps_straight
                refine wp_jnz_bne
                  (fun _ => by
                    fsteps_straight
                    refine hJr (h2T, ()) fun hh2F => ?_
                    have hjEq : jT.toNat = g1.toNat := Nat.le_antisymm hjLe hjGe1
                    have hunF := (f64IsFinite_iff_expMask unormChk).mpr hunExp
                    have hunLe : f64ValRat unormChk ≤ P.gWeight gF := by
                      rw [← hgwV]; exact (fcmpLeaf_eq_rat_le hunF hgwF).mp hunCmp
                    obtain ⟨husqF, _, hunNN, husqLe⟩ := hSqrt hunF
                    obtain ⟨u, c, husq, hc, hsum⟩ := hFusedInv husqF hh2F
                    rw [hg0Eq, hjEq, hg1Eq] at husq hsum
                    have hsqGw := ratSq_le_of_le_nonneg hunNN hunLe
                    exact groupSgl_infconv_blockConj P gF (P.xtVec θ) u c hKindSgl
                      (Rat.le_trans husq (Rat.le_trans husqLe hsqGw))
                      (fun k hk1 hk2 => hc k (hg0Eq ▸ hk1) (hjEq.symm ▸ hg1Eq ▸ hk2)) hsum)
                  (fun _ => by
                    fsteps_straight
                    exact hJr (ivPInfBits, ()) fun h => by rw [f64IsFinite_pinf] at h; cases h))
              (fun _ (res, ()) hres => by
                fsteps_straight; exact hQflat res out2 m2 hPres2 hf2 hres))
          (fun _ => by
            fsteps_straight
            exact hJ5b (jT, 0#64, ()) m2 (csc_case5_join_zero false hPres2 hf2)))
      (fun _ => by
        fsteps_straight
        exact hJ5b (jT, 0#64, ()) m2 (csc_case5_join_zero false hPres2 hf2))

private theorem csc_case5b_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi bnorm2 : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J5 : Cont [i64, f64]} {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hVal : ValidatedCscProb ps pb M P)
    (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hF : fcmpLeaf .gt .d bnorm2 0#64 = false)
    (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hPres0 : OutPres out0 out0)
    (hf0 : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R)
    (hJ5 : ∀ (xs : Tup Val [i64, f64]) (mJ : Mem 64),
      CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
        betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) xs.2.1 mJ → J5 xs mJ) :
    wp Γ Q X (cscCase5bSglSub probPtr thetaPtr outPtr g0 g1 gw uOverDenHi (J5, ())) mem := by
  change wp Γ Q X (cscCase5bSglSlice probPtr thetaPtr outPtr g0 g1 gw uOverDenHi (J5, ())
    (fun J5b scaleS =>
      cscCase5bFusedSub probPtr thetaPtr outPtr g0 g1 gw uOverDenHi J5b scaleS)) mem
  unfold cscCase5bSglSlice
  have hPpLt64 : P.p < 2 ^ 64 := nat_maxDim_lt64 P.hp.2
  have hlpL := hVal.hlpL; have hlnL := hVal.hlnL
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ hg1LeP
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64, f64])
    (fun (jS, _, ()) ml => jS.toNat ≤ g1.toNat ∧
      ∃ outL, OutPres out0 outL ∧
        CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml)
    (fun (jS, _, ()) => g1.toNat - jS.toNat)
    (fun Js hJs => by fsteps_straight; exact hJs (g0, 0#64, ()) mem ⟨hg01, out0, hPres0, hf0⟩)
    (fun Js (jS, smSq, ()) ml ⟨hjSLe, outL, hPresL, hfL⟩ ihS => ?_)
  clear hf0
  fsteps_straight
  refine wp_jnz_ult (fun hjLt => ?_) (fun _ => ?_)
  · have hjp : jS.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
    have hjLp : jS.toNat < pb.lpWs.length := hlpL.symm ▸ hjp
    have hjLn : jS.toNat < pb.lnWs.length := hlnL.symm ▸ hjp
    fsteps_straight
    refine csc_dot_grp_wp hDot hPresL hfL rfl hVal hthetaL hjp hCtx
      fun ok out1 m1 hPres1 hf1 _ => ?_
    fsteps_straight
    cases ok
    · refine wp_jnz_split (fun h => nomatch h) (fun _ => by
        fsteps_straight; exact hPinf out1 m1 hPres1 hf1)
    refine wp_jnz_split (fun _ => ?_) (fun h => nomatch h)
    fsteps_straight
    refine wp_grp_ld_out_f64 4 out1.tmp_lo hf1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_grp_ld_out_f64 5 out1.tmp_hi hf1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_join_same_eb (ts := [f64]) (fun _ => True)
      (fun Jsm hJsm => by
        fsteps_straight
        refine wp_grp_ld_prob 8 ps.pLamPos hf1 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_grp_ld_f64_idx jS (cscGrpMem_lp hf1) rfl hjLp ?_
        fsteps_straight
        refine wp_jnz_split
          (fun _ => by
            fsteps_straight
            refine wp_grp_ld_prob 8 ps.pLamPos hf1 rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_grp_ld_f64_idx jS (cscGrpMem_lp hf1) rfl hjLp ?_
            fsteps_straight; exact hJsm (_, ()) trivial)
          (fun _ => by
            fsteps_straight
            refine wp_join_same_eb (ts := [f64]) (fun _ => True)
              (fun Jsm2 hJsm2 => by
                fsteps_straight
                refine wp_grp_ld_prob 9 ps.pLamNeg hf1 rfl (by decide) rfl ?_
                fsteps_straight
                refine wp_grp_ld_f64_idx jS (cscGrpMem_ln hf1) rfl hjLn ?_
                fsteps_straight
                refine wp_jnz_split
                  (fun _ => by
                    fsteps_straight
                    refine wp_grp_ld_prob 9 ps.pLamNeg hf1 rfl (by decide) rfl ?_
                    fsteps_straight
                    refine wp_grp_ld_f64_idx jS (cscGrpMem_ln hf1) rfl hjLn ?_
                    fsteps_straight; exact hJsm2 (_, ()) trivial)
                  (fun _ => by fsteps_straight; exact hJsm2 (_, ()) trivial))
              (fun _ (sm2, ()) _ => by fsteps_straight; exact hJsm (sm2, ()) trivial)))
      (fun _ (sm, ()) _ => ?_)
    fsteps_straight
    refine head_wp_call rfl (hMulHi _ _ _ _ fun _ _ => ?_)
    fsteps_straight
    refine head_wp_call rfl (hAddHi _ _ _ _ fun smSq' _ => ?_)
    fsteps_straight
    have hj1 := bv64_add1_lt hjp hPpLt64
    exact ihS (jS + 1#64, smSq', ()) m1
      (by dsimp only; rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt)
      ⟨hj1.symm ▸ hjLt, out1, hPres1, hf1⟩
  · fsteps_straight
    refine head_wp_call rfl (hSqrtHi _ _ _ _ fun smNorm _ => ?_)
    fsteps_straight
    refine wp_join_group (ts := [i64, f64])
      (fun (_, scaleOut, ()) mOut =>
        CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
          betaWs thetaWs out0 R false scaleOut mOut)
      (fun _ (jOut, scaleOut, ()) mOut hInv => by
        fsteps_straight; exact hJ5 (jOut, scaleOut, ()) mOut (hF.symm ▸ hInv))
      (fun J5b hJ5b => ?_)
    fsteps_straight
    refine wp_jnz_bne
      (fun _ => by
        fsteps_straight
        refine wp_jnz_split
          (fun _ => by
            fsteps_straight
            refine wp_join_same_eb (ts := [f64]) (fun _ => True)
              (fun Jsc hJsc => by
                fsteps_straight
                refine wp_jnz_split
                  (fun _ => by fsteps_straight; exact hJsc (0x3FF0000000000000#64, ()) trivial)
                  (fun _ => by
                    fsteps_straight
                    refine head_wp_call rfl (hDivLo _ _ _ _ fun _ _ => ?_)
                    fsteps_straight
                    refine head_wp_call rfl (hDn _ _ _ _ ?_)
                    fsteps_straight; exact hJsc (_, ()) trivial))
              (fun _ (scaleS, ()) _ => by
                dsimp only [Blocks.get]
                exact csc_case5b_fused_wp hAddHi hSubLo hSubHi hMulHi hSqrtHi hDot hCoord
                  hVal hthetaL hg0Eq hg1Eq hKindSgl hgwF hgwV hCtx hPresL hfL hQflat hPinf hJ5b))
          (fun _ => by
            fsteps_straight
            exact hJ5b (jS, 0#64, ()) ml (csc_case5_join_zero false hPresL hfL)))
      (fun _ => by
        fsteps_straight
        exact hJ5b (jS, 0#64, ()) ml (csc_case5_join_zero false hPresL hfL))

private theorem csc_case5_gen_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi : BitVec 64}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hVal : ValidatedCscProb ps pb M P) (hbetaNe : betaPtr ≠ 0#64)
    (hbetaLen : betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hCtx : CscDotDenomCtx P.n uOverDenHi)
    (hPres0 : OutPres out0 out0)
    (hf0 : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X (cscCase5GenSglSub probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi) mem := by
  change wp Γ Q X (cscCase5GenSglSlice betaPtr g0 g1
    (fun useBetaDir scaleJ =>
      cscCase5Loop12Sub probPtr betaPtr thetaPtr outPtr g0 g1 uOverDenHi useBetaDir scaleJ)
    (fun bnorm2 j0 J5 => cscCase5aSglSub betaPtr g0 g1 gw bnorm2 j0 J5)
    (fun J5 => cscCase5bSglSub probPtr thetaPtr outPtr g0 g1 gw uOverDenHi J5)) mem
  unfold cscCase5GenSglSlice
  have hPpLt64 : P.p < 2 ^ 64 := nat_maxDim_lt64 P.hp.2
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ hg1LeP
  fsteps_straight
  refine wp_loop_inv_same (ts := [f64, i64])
    (fun (_, j, ()) => j.toNat ≤ g1.toNat) (fun (_, j, ()) => g1.toNat - j.toNat)
    (fun J50 hJ50 => by fsteps_straight; exact hJ50 (0#64, g0, ()) hg01)
    (fun J50 (bnorm2, j, ()) hj50Le ih50 => ?_)
  fsteps_straight
  refine wp_jnz_ult (fun hjLt => ?_) (fun _ => ?_)
  · have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
    have hjB : j.toNat < betaWs.length := hbetaLen.symm ▸ hjp
    fsteps_straight
    refine wp_grp_ld_f64_idx j (cscGrpMem_beta hbetaNe hf0) rfl hjB ?_
    fsteps_straight
    refine wp_grp_ld_f64_idx j (cscGrpMem_beta hbetaNe hf0) rfl hjB ?_
    fsteps_straight
    have hj1 := bv64_add1_lt hjp hPpLt64
    exact ih50 (_, j + 1#64, ()) (by dsimp only; rw [hj1]; exact Nat.sub_succ_lt_self _ _ hjLt)
      (by dsimp only; rw [hj1]; exact hjLt)
  · fsteps_straight
    refine wp_join_group (ts := [i64, f64])
      (fun (_, scaleJ, ()) mJ =>
        CscCase5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF
          betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) scaleJ mJ)
      (fun _ (_, scaleJ, ()) mJ hJ5 => by
        dsimp only [Blocks.get]
        exact csc_case5_loop12_wp hAddHi hSubLo hSubHi hDot hCoord hVal
          hbetaNe hbetaLen hthetaL hg0Eq hg1Eq hKindSgl hCtx hJ5 hQflat hPinf)
      (fun J5 hJ5 => ?_)
    fsteps_straight
    refine wp_jnz_split
      (fun hT => csc_case5a_sgl_wp hDn hAddHi hMulLo hMulHi hDivLo hSqrtHi
        hbetaNe hbetaLen hg0Eq hg1Eq hgwF hgwV hT hPres0 hf0 hJ5)
      (fun hF => csc_case5b_sgl_wp hDn hAddHi hSubLo hSubHi hMulHi hDivLo hSqrtHi
        hDot hCoord hVal hthetaL hg0Eq hg1Eq hKindSgl hgwF hgwV hF hCtx hPres0 hf0
        hQflat hPinf hJ5)

/-! ## 7. Dispatch & Top-Level `bwen_csc_group_conj_hi_wp` -/

private theorem csc_grp_dispatch_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw : BitVec 64} {kd : BitVec 32}
    {ps : BwenCscProbStruct} {pb : CscProbBufs} {M : CscMat} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hPure : Γ.Has "bwen_csc_group_is_pure" bwenCscGroupIsPureSpec)
    (hVal : ValidatedCscProb ps pb M P) (hbetaL : betaPtr ≠ 0#64 → betaWs.length = P.p)
    (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hkdDec : decodeBlockKind kd.toNat = some (P.gKind gF))
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hPres0 : OutPres out0 out0)
    (hf0 : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R)
    (hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R) :
    wp Γ Q X (cscGrpDispatchSub probPtr betaPtr thetaPtr outPtr ps.n g0 g1 kd gw) mem := by
  change wp Γ Q X (cscGrpDispatchSlice probPtr betaPtr ps.n g0 g1 kd gw
    (fun uOverDenHi => cscCase1BwenSub probPtr thetaPtr outPtr g0 g1 uOverDenHi)
    (fun uOverDenHi => cscCase2PureElitistSub probPtr thetaPtr outPtr g0 g1 gw uOverDenHi)
    (fun uOverDenHi => cscCase3GenElitistSub probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi)
    (fun uOverDenHi => cscCase4PureSglSub probPtr thetaPtr outPtr g0 g1 gw uOverDenHi)
    (fun uOverDenHi => cscCase5GenSglSub probPtr betaPtr thetaPtr outPtr g0 g1 gw uOverDenHi)) mem
  unfold cscGrpDispatchSlice
  have hPn := hVal.hn
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  fsteps_straight
  refine head_wp_call rfl (hMulHi _ _ _ _ fun kuHi hkuHi => ?_)
  fsteps_straight
  refine head_wp_call rfl (hMulHi _ _ _ _ fun twoKuHi h2kuHi => ?_)
  fsteps_straight
  refine head_wp_call rfl (hSubLo _ _ _ _ fun denomLo hdenLo => ?_)
  fsteps_straight
  refine wp_join0_same_eb True (fun Je1 hJe1 => ?_) (fun _ _ => by
    fsteps_straight; exact hPinf out0 mem hPres0 hf0)
  fsteps_straight
  refine wp_jnz_bne (fun hdenExp => ?_) (fun _ => by fsteps_straight; exact hJe1 trivial)
  fsteps_straight
  refine wp_jnz_split (fun hdenGt => ?_) (fun _ => by fsteps_straight; exact hJe1 trivial)
  fsteps_straight
  refine head_wp_call rfl (hDivHi _ _ _ _ fun uOverDenHi huDiv => ?_)
  fsteps_straight
  refine wp_jnz_bne (fun huExp => ?_) (fun _ => by
    fsteps_straight; exact hPinf out0 mem hPres0 hf0)
  have hdenF := (f64IsFinite_iff_expMask denomLo).mpr hdenExp
  have hdenPos : 0 < f64ValRat denomLo := (fcmpLeaf_gt_zero_iff hdenF).mp hdenGt
  have huF := (f64IsFinite_iff_expMask uOverDenHi).mpr huExp
  have hCtx : CscDotDenomCtx P.n uOverDenHi := by
    obtain ⟨_, h2kuF, hdenLe⟩ := hdenLo hdenF
    obtain ⟨_, hkuF, h2kuLe⟩ := h2kuHi h2kuF
    obtain ⟨_, _, hkuLe⟩ := hkuHi hkuF
    obtain ⟨_, _, _, huLe⟩ := huDiv huF
    have hn1Bv : (ps.n + 1#64).toNat = P.n + 1 := by
      have h := bv64_add1_toNat ps.n
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right (hPn ▸ P.hn.2) 1) (by decide))
      rw [hPn] at h; exact h
    have hkfEx := uitofp64_exact_lt_2_53 (P.n + 1)
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right P.hn.2 1) (by decide))
    dsimp only [Arg.val] at hdenLe h2kuLe hkuLe huLe
    rw [show f64ValRat (4607182418800017408 : BitVec 64) = 1 from f64ValRat_one] at hdenLe
    rw [f64ValRat_two'] at h2kuLe
    rw [show f64ValRat (4368491638549381120 : BitVec 64) = u64 from f64ValRat_u64] at hkuLe huLe
    change f64ValRat (f64OfInt ((ps.n + 1#64).toNat : Int)) * u64 ≤ _ at hkuLe
    rw [hn1Bv, hkfEx.2] at hkuLe
    exact ⟨kuHi, twoKuHi, denomLo, hdenPos, hkuLe, h2kuLe, hdenLe, huF, huLe⟩
  have ⟨hElIff, hSglIff, hBwOf⟩ := bwen_gkind_decode_cases hkdDec
  fsteps_straight
  refine wp_join0_same_eb (P.gKind gF = .bwen ∨ P.gWeight gF = 0)
    (fun Jbw hJbw => ?_)
    (fun _ hBw => by
      dsimp only [Blocks.get]
      exact csc_case1_bwen_wp hAddHi hDot hCoord hVal hthetaL hg0Eq hg1Eq hBw hCtx
        hPres0 hf0 hQflat hPinf)
  fsteps_straight
  refine wp_jnz_beq
    (fun hkd0 => by
      fsteps_straight
      exact hJbw (Or.inl (hBwOf (by rw [hkd0]; decide) (by rw [hkd0]; decide))))
    (fun hkdNe0 => ?_)
  fsteps_straight
  refine wp_jnz_split
    (fun hgwEq0 => by
      fsteps_straight
      exact hJbw (Or.inr (hgwV.symm ▸ (fcmpLeaf_eq_zero_iff hgwF).mp hgwEq0)))
    (fun hgwNe0 => ?_)
  have hgwPos : 0 < P.gWeight gF := by
    have hne0 : P.gWeight gF ≠ 0 := fun h0 =>
      Bool.false_ne_true (hgwNe0.symm.trans ((fcmpLeaf_eq_zero_iff hgwF).mpr (hgwV.trans h0)))
    exact Rat.lt_iff_le_and_ne.mpr ⟨P.hgWeight gF, fun h => hne0 h.symm⟩
  fsteps_straight
  refine head_wp_call (vs := (probPtr, g0, g1, ())) rfl
    (hPure (probPtr, g0, g1, ()) mem _ X
      ⟨ps, pb, M, P,
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
          array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R,
        by unfold CscGrpMem at hf0; simpa only [sep_assoc] using hf0, hVal,
        hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1, hg1Eq.symm ▸ hg1LeP, fun isPure _ => ?_⟩)
  fsteps_straight
  refine wp_jnz_beq
    (fun hkd1 => by
      have hKindEl := hElIff.mp hkd1
      fsteps_straight
      refine wp_join0_same_eb True
        (fun Jp hJp => by
          fsteps_straight
          refine wp_jnz_split (fun _ => by fsteps_straight; exact hJp trivial)
            (fun _ => by
              fsteps_straight
              refine wp_jnz_beq (fun _ => by fsteps_straight; exact hJp trivial)
                (fun hbetaNe =>
                  csc_case3_gen_elitist_wp hAddHi hSubLo hSubHi hMulLo hMulHi hDivHi hDot hCoord
                    hVal hbetaNe (hbetaL hbetaNe) hthetaL hg0Eq hg1Eq hKindEl hgwV hgwPos hCtx
                    hPres0 hf0 hQflat hPinf)))
        (fun _ _ => by
          dsimp only [Blocks.get]
          exact csc_case2_pure_elitist_wp hSubHi hMulLo hMulHi hDivHi hDot
            hVal hthetaL hg0Eq hg1Eq hKindEl hgwV hgwPos hCtx hPres0 hf0 hQflat hPinf))
    (fun hkdNe1 => by
      have hKindSgl : P.gKind gF = .groupSgl := by
        by_cases h2 : kd = 2#32
        · exact hSglIff.mp h2
        · have hbw := hBwOf hkdNe1 h2
          have h0 : kd = 0#32 := by
            unfold decodeBlockKind at hkdDec
            rw [hbw] at hkdDec
            match h : kd.toNat with
            | 0 => exact BitVec.eq_of_toNat_eq h
            | 1 => exfalso; exact hkdNe1 (BitVec.eq_of_toNat_eq h)
            | 2 => exfalso; exact h2 (BitVec.eq_of_toNat_eq h)
            | _ + 3 => rw [h] at hkdDec; cases hkdDec
          exact absurd h0 hkdNe0
      fsteps_straight
      refine wp_join0_same_eb True
        (fun Jp hJp => by
          fsteps_straight
          refine wp_jnz_split (fun _ => by fsteps_straight; exact hJp trivial)
            (fun _ => by
              fsteps_straight
              refine wp_jnz_beq (fun _ => by fsteps_straight; exact hJp trivial)
                (fun hbetaNe =>
                  csc_case5_gen_sgl_wp hDn hAddHi hSubLo hSubHi hMulLo hMulHi hDivLo hSqrtHi hDot
                    hCoord hVal hbetaNe (hbetaL hbetaNe) hthetaL hg0Eq hg1Eq hKindSgl hgwF hgwV
                    hCtx hPres0 hf0 hQflat hPinf)))
        (fun _ _ => by
          dsimp only [Blocks.get]
          exact csc_case4_pure_sgl_wp hAddHi hSubHi hMulHi hSqrtHi hDot
            hVal hthetaL hg0Eq hg1Eq hKindSgl hgwF hgwV hCtx hPres0 hf0 hQflat hPinf))

public theorem bwen_csc_group_conj_hi_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "bwen_csc_dot_col" bwenCscDotColSpec)
    (hCoord : Γ.Has "bwen_csc_coord_conj_hi" bwenCscCoordConjHiSpec)
    (hPure : Γ.Has "bwen_csc_group_is_pure" bwenCscGroupIsPureSpec) :
    ∀ xs m Q X, bwenCscGroupConjHiSpec xs m Q X →
      Func.wp Γ bwen_csc_group_conj_hi_body xs m Q X := by
  rintro ⟨probPtr, g, betaPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, M, P, betaWs, thetaWs, out0, R, hm, hVal, hbetaL, hthetaL, hg, hQ⟩
  change wp Γ Q X (cscGrpEntrySlice probPtr g
    (fun n g0 g1 kd gw =>
      cscGrpDispatchSub probPtr betaPtr thetaPtr outPtr n g0 g1 kd gw)) mem
  unfold cscGrpEntrySlice
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  have hPres0 : OutPres out0 out0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hf0 : CscGrpMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem := hm
  have hQflat : CscGrpQFlat Q probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R :=
    fun r outL ml hP hf hFin => hQ r outL ml
      ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2, hf⟩ hFin
  have hPinf : CscGrpPInf Q probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R :=
    fun outL ml hP hf => hQflat ivPInfBits outL ml hP hf
      (fun h => by rw [f64IsFinite_pinf] at h; cases h)
  clear hm
  fsteps_straight
  refine wp_grp_ld_prob 0 ps.n hf0 (BitVec.add_zero probPtr).symm (by decide) rfl ?_
  fsteps_straight
  refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g0 gF)
    (fun Jg0 hJg0 => by
      fsteps_straight
      refine wp_grp_ld_prob 2 ps.nGroups hf0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_jnz_beq
        (fun hng0 => by
          fsteps_straight; exact hJg0 (0#64, ()) ((cscValid_grp_g0 hVal hg).1 hng0))
        (fun hngNe => by
          have hG := (cscValid_grp_g0 hVal hg).2 hngNe
          fsteps_straight
          refine wp_grp_ld_prob 13 ps.pGroupPtr hf0 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_grp_ld32_idx g (cscGrpMem_grp hngNe hf0).1 rfl hG.1 ?_
          fsteps_straight
          refine hJg0 (_, ()) ?_
          rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hG.1 rfl]; exact hG.2))
    (fun _ (g0, ()) hg0Eq => ?_)
  dsimp only [Blocks.get] at *; fsteps_straight
  refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g1 gF)
    (fun Jg1 hJg1 => by
      fsteps_straight
      refine wp_grp_ld_prob 2 ps.nGroups hf0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_jnz_beq
        (fun hng0 => by
          fsteps_straight
          refine wp_grp_ld_prob 1 ps.p hf0 rfl (by decide) rfl ?_
          fsteps_straight; exact hJg1 (ps.p, ()) ((cscValid_grp_g1 hVal hg).1 hng0))
        (fun hngNe => by
          have hG := (cscValid_grp_g1 hVal hg).2 hngNe
          have hg1ToNat : (g + 1#64).toNat = g.toNat + 1 :=
            bv64_add1_lt hg (primal_effNg_lt64 P)
          have hg1Idx : (g + 1#64).toNat < pb.gPtrWs.length := hg1ToNat.symm ▸ hG.1
          fsteps_straight
          refine wp_grp_ld_prob 13 ps.pGroupPtr hf0 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_grp_ld32_idx (g + 1#64) (cscGrpMem_grp hngNe hf0).1 rfl hg1Idx ?_
          fsteps_straight
          refine hJg1 (_, ()) ?_
          rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hg1Idx hg1ToNat]; exact hG.2))
    (fun _ (g1, ()) hg1Eq => ?_)
  dsimp only [Blocks.get] at *; fsteps_straight
  refine wp_join_same_eb (ts := [i32])
    (fun xs => decodeBlockKind xs.1.toNat = some (P.gKind gF))
    (fun Jkd hJkd => by
      fsteps_straight
      refine wp_grp_ld_prob 2 ps.nGroups hf0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_jnz_beq
        (fun hng0 => by
          fsteps_straight; refine hJkd (0#32, ()) ?_
          rw [((cscValid_grp_kind_w hVal hg).1 hng0).1]; rfl)
        (fun hngNe => by
          have hG := (cscValid_grp_kind_w hVal hg).2 hngNe
          fsteps_straight
          refine wp_grp_ld_prob 14 ps.pGroupKind hf0 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_grp_ld32_idx g (cscGrpMem_grp hngNe hf0).2.1 rfl hG.1 ?_
          fsteps_straight
          refine hJkd (_, ()) ?_
          rw [getElem_eq_getD pb.gKindWs 0#32 hG.1 rfl]; exact hG.2.2.1))
    (fun _ (kd, ()) hkdDec => ?_)
  dsimp only [Blocks.get] at *; fsteps_straight
  refine wp_join_same_eb (ts := [f64])
    (fun xs => f64IsFinite xs.1 = true ∧ f64ValRat xs.1 = P.gWeight gF)
    (fun Jgw hJgw => by
      fsteps_straight
      refine wp_grp_ld_prob 2 ps.nGroups hf0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_jnz_beq
        (fun hng0 => by
          fsteps_straight; refine hJgw (0#64, ()) ⟨f64IsFinite_zero, ?_⟩
          rw [f64ValRat_zero, ((cscValid_grp_kind_w hVal hg).1 hng0).2])
        (fun hngNe => by
          have hG := (cscValid_grp_kind_w hVal hg).2 hngNe
          fsteps_straight
          refine wp_grp_ld_prob 15 ps.pGroupW hf0 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_grp_ld_f64_idx g (cscGrpMem_grp hngNe hf0).2.2 rfl hG.2.1 ?_
          fsteps_straight
          refine hJgw (_, ()) ?_
          rw [getElem_eq_getD pb.gWws 0#64 hG.2.1 rfl]; exact ⟨hG.2.2.2.1, hG.2.2.2.2⟩))
    (fun _ (gw, ()) ⟨hgwF, hgwV⟩ => ?_)
  dsimp only [Blocks.get] at *
  exact csc_grp_dispatch_wp hDn hAddHi hSubLo hSubHi hMulLo hMulHi hDivLo hDivHi hSqrtHi
    hDot hCoord hPure hVal hbetaL hthetaL hg0Eq hg1Eq hkdDec hgwF hgwV hPres0 hf0 hQflat hPinf

#assert_std3 bwen_csc_group_conj_hi_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Csc.GroupConjHi
