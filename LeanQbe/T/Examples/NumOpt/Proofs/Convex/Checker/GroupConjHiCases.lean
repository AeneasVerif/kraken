/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# `NumOpt.Proofs.Checker.GroupConjHiCases`: Shared Helpers & Case 1-4 Sub-AST Proofs

Provides the shared framing/callee wrappers, `c0_subexpr!` sub-AST definitions, and
modular WP proofs for Cases 1-4 of `bwen_group_conj_hi`, imported privately by
`GroupConjHi.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model

/-! ## 0. Zero-Bloat Arithmetic, Separation, & Direct WP Micro-Helpers -/

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem bv64_addr_idx8 (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

private theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem bv64_add1_lt_dim {j : BitVec 64} {p : Nat}
    (hj : j.toNat < p) (hp : p ≤ bwenMaxDim) : (j + 1#64).toNat = j.toNat + 1 :=
  bv64_add1_toNat j (Nat.lt_of_le_of_lt (Nat.le_trans hj hp) (by decide))

private theorem bv64_eq_of_le_not_ult {j g1 : BitVec 64} (hle : j.toNat ≤ g1.toNat)
    (hF : decide (j.toNat < g1.toNat) = false) : j.toNat = g1.toNat :=
  Nat.le_antisymm hle (Nat.not_lt.mp (decide_eq_false_iff_not.mp hF))

private theorem nat_lt_of_lt_succ_ne {k j : Nat} (h1 : k < j + 1) (hne : k ≠ j) : k < j :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) hne

private theorem col_fit_le {j n p len : Nat} (hlen : len = n * p) (hj : j < p) :
    j * n + n ≤ len := by
  have h1 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n hj
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p n] at h1
  exact hlen.symm ▸ h1

private theorem col_addr_eq {pX j nBV : BitVec 64} {n p : Nat}
    (hPn : nBV.toNat = n) (hnM : n ≤ bwenMaxDim) (hpM : p ≤ bwenMaxDim) (hj : j.toNat < p) :
    pX + j * nBV * 8#64 = pX + BitVec.ofNat 64 (8 * (j.toNat * n)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hjM : j.toNat ≤ bwenMaxDim := Nat.le_trans (Nat.le_of_lt hj) hpM
  have hjn : j.toNat * n ≤ 1048576 * 1048576 := Nat.mul_le_mul hjM hnM
  have hjnLt : j.toNat * n < 2 ^ 64 := Nat.lt_of_le_of_lt hjn (by decide)
  have h8jn : j.toNat * n * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hjn) (by decide)
  rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjnLt, Nat.mod_eq_of_lt h8jn,
    Nat.mul_comm 8 (j.toNat * n), Nat.mod_eq_of_lt h8jn]

private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans ((Rat.add_le_add_right (c := c)).mpr h1) ((Rat.add_le_add_left (c := b)).mpr h2)

private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact r_add_le h1 (Rat.neg_le_neg h2)

private theorem r_lt_of_not_le {a b : Rat} (h : ¬ a ≤ b) : b < a :=
  Rat.not_le.mp h

private theorem r_le_of_not_lt {a b : Rat} (h : ¬ b < a) : a ≤ b :=
  Rat.not_lt.mp h

private theorem r_sub_le_of_le_add {a b c : Rat} (h : a ≤ c + b) : a - b ≤ c := by
  have h1 := (Rat.add_le_add_right (c := -b)).mpr h
  rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1

private theorem r_abs_le_of_bounds {x m : Rat} (h1 : x ≤ m) (h2 : -x ≤ m) : x.abs ≤ m := by
  rw [rat_abs_eq]
  split
  · exact h1
  · exact h2

private theorem r_div_le_div_of_le_pos {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have h1 := rat_one_div_le_one_div hb hbc
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 ha
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul] at h2
  rwa [Rat.div_def, Rat.div_def]

private theorem sep_ext6_0 {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m := by
  simp only [sep_assoc] at h; exact h

private theorem sep_ext6_1 {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (B ⋆ (A ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m := by
  rw [sep_comm A B] at h; simp only [sep_assoc] at h; exact h

private theorem sep_ext6_2 {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (C ⋆ (A ⋆ (B ⋆ (D ⋆ (E ⋆ F))))) m := by
  rw [sep_comm (A ⋆ B) C] at h; simp only [sep_assoc] at h; exact h

private theorem sep_ext6_3 {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ (E ⋆ F))))) m := by
  rw [sep_comm (A ⋆ B ⋆ C) D] at h; simp only [sep_assoc] at h; exact h

private theorem sep_ext6_4 {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (E ⋆ ((A ⋆ B ⋆ C ⋆ D) ⋆ F)) m := by
  rw [sep_comm (A ⋆ B ⋆ C ⋆ D) E, sep_assoc] at h; exact h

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

private theorem wp_group_unit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [] → Expr Val Cont rs}
    {body : Tup Cont [[]] → Expr Val Cont rs}
    (h : ∀ J : Cont [], (∀ m', wp Γ Q X (cont ()) m' → J () m') → wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) body) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun m' hm' => hJ () m' hm')

/-! ## 1. Shared Math & Step Helpers -/

public theorem blockConjBound_mono {P : UnifiedProb} {g : Fin P.effNg} {v : RVec P.p}
    {C1 C2 : Rat} (h : P.BlockConjBound g v C1) (hle : C1 ≤ C2) :
    P.BlockConjBound g v C2 := fun β s_g hβ hs0 hsbd =>
  Rat.le_trans (h β s_g hβ hs0 hsbd) ((Rat.add_le_add_left (c := P.blockPen g β s_g)).mpr hle)

public theorem rangeSum_update {p g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < p)
    (f : Fin p → Rat) (val : Rat) :
    rangeSum g0 (j + 1) (fun k : Fin p => if k.val = j then val else f k) =
      rangeSum g0 j f + val := by
  rw [rangeSum_step hg0 hj]
  have hhead : rangeSum g0 j (fun k : Fin p => if k.val = j then val else f k) =
      rangeSum g0 j f :=
    rangeSum_congr fun k _ hk2 => by simp [Nat.ne_of_lt hk2]
  rw [hhead]; simp

private theorem ratSoftAsym_bounds {lp ln v : Rat} (hlp : 0 ≤ lp) (hln : 0 ≤ ln) :
    -ln ≤ v - ratSoftAsym lp ln v ∧ v - ratSoftAsym lp ln v ≤ lp := by
  have hnegLn : -ln ≤ 0 := by rw [← Rat.neg_zero]; exact Rat.neg_le_neg hln
  unfold ratSoftAsym
  by_cases hgt : lp < v
  · simp only [hgt, ↓reduceIte]
    have heq : v - (v - lp) = lp := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
    rw [heq]
    exact ⟨Rat.le_trans hnegLn hlp, Rat.le_refl⟩
  · by_cases hlt : v < -ln
    · simp only [hgt, hlt, ↓reduceIte]
      have heq : v - (v + ln) = -ln := by
        rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rw [heq]
      exact ⟨Rat.le_refl, Rat.le_trans hnegLn hlp⟩
    · simp only [hgt, hlt, ↓reduceIte, r_sub_zero]
      exact ⟨r_le_of_not_lt hlt, r_le_of_not_lt hgt⟩

private theorem ratSoftAsym_abs_le {lp ln v mHi : Rat} (_hlp : 0 ≤ lp) (_hln : 0 ≤ ln)
    (hmNN : 0 ≤ mHi) (hp : v - lp ≤ mHi) (hn : -v - ln ≤ mHi) :
    (ratSoftAsym lp ln v).abs ≤ mHi := by
  unfold ratSoftAsym
  by_cases hgt : lp < v
  · simp only [hgt, ↓reduceIte]
    have hnn : 0 ≤ v - lp := by
      have h1 := (Rat.add_le_add_right (c := -lp)).mpr (Rat.le_of_lt hgt)
      rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
    have hneg : -(v - lp) ≤ mHi :=
      Rat.le_trans (by rw [← Rat.neg_zero]; exact Rat.neg_le_neg hnn) hmNN
    exact r_abs_le_of_bounds hp hneg
  · by_cases hlt : v < -ln
    · simp only [hgt, hlt, ↓reduceIte]
      have hle0 : v + ln ≤ 0 := by
        have h1 := (Rat.add_le_add_right (c := ln)).mpr (Rat.le_of_lt hlt)
        rwa [Rat.neg_add_cancel] at h1
      have hneg : -(v + ln) ≤ mHi := by
        rw [Rat.neg_add, ← Rat.sub_eq_add_neg]; exact hn
      exact r_abs_le_of_bounds (Rat.le_trans hle0 hmNN) hneg
    · simp only [hgt, hlt, ↓reduceIte]
      rw [show (0 : Rat).abs = 0 from by rw [rat_abs_eq]; decide]
      exact hmNN

private theorem elitist_pure_blockConj (P : UnifiedProb) (g : Fin P.effNg)
    (v : RVec P.p) {mHi twoGwLo res : Rat}
    (hkind : P.gKind g = .elitist) (hgw : 0 < P.gWeight g)
    (hmNN : 0 ≤ mHi)
    (hmBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      v j - P.lamPos j ≤ mHi ∧ -v j - P.lamNeg j ≤ mHi)
    (htwo : 0 < twoGwLo) (htwoLe : twoGwLo ≤ 2 * P.gWeight g)
    (hres : ratSq mHi / twoGwLo ≤ res) :
    P.BlockConjBound g v res := by
  let u : RVec P.p := fun j => ratSoftAsym (P.lamPos j) (P.lamNeg j) (v j)
  have h0sum : rangeSum (p := P.p) (P.g0 g) (P.g1 g) (fun _ => (0 : Rat)) = 0 := by
    unfold rangeSum
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
  have hbase := P.blockConj_elitist g v u (fun _ => 0) hkind hgw hmNN
    (fun j h1 h2 => by
      have ⟨hp, hn⟩ := hmBd j h1 h2
      exact ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j) hmNN hp hn)
    (fun j _ _ z _ _ => by
      have hrho_nn : 0 ≤ (P.rho j / 2) * ratSq z :=
        Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide)) (ratSq_nonneg z)
      have hvu := ratSoftAsym_bounds (P.hlamPos j) (P.hlamNeg j) (v := v j)
      unfold UnifiedProb.penCoord ratPosPart ratNegPart
      rw [Rat.add_zero]
      by_cases hz : 0 ≤ z
      · by_cases hz0 : z ≤ 0
        · have hzeq : z = 0 := Rat.le_antisymm hz0 hz
          subst hzeq
          simp only [Rat.mul_zero, Rat.neg_zero, ratSq, Rat.add_zero, Rat.le_refl, ↓reduceIte]
        · simp only [hz, hz0, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
          have h1 := Rat.mul_le_mul_of_nonneg_right hvu.2 hz
          have h2 := (Rat.add_le_add_left (c := P.lamPos j * z)).mpr hrho_nn
          rw [Rat.add_zero] at h2
          exact Rat.le_trans h1 h2
      · have hz' : z ≤ 0 := Rat.le_of_lt (r_lt_of_not_le hz)
        simp only [hz, hz', ↓reduceIte, Rat.mul_zero, Rat.zero_add]
        have hnz : 0 ≤ -z := by rw [← Rat.neg_zero]; exact Rat.neg_le_neg hz'
        have hnegv : -(v j - u j) ≤ P.lamNeg j := by
          have h1 := Rat.neg_le_neg hvu.1; rwa [Rat.neg_neg] at h1
        have h1 := Rat.mul_le_mul_of_nonneg_right hnegv hnz
        rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h1
        have h2 := (Rat.add_le_add_left (c := P.lamNeg j * -z)).mpr hrho_nn
        rw [Rat.add_zero] at h2
        exact Rat.le_trans h1 h2)
  rw [h0sum, Rat.add_zero] at hbase
  have hdivLe := r_div_le_div_of_le_pos (ratSq_nonneg mHi) htwo htwoLe
  exact blockConjBound_mono hbase (Rat.le_trans hdivLe hres)

private theorem elitist_general_blockConj (P : UnifiedProb) (g : Fin P.effNg)
    (v u c : RVec P.p) {uMax twoGwLo h1 h2 res : Rat}
    (hkind : P.gKind g = .elitist) (hgw : 0 < P.gWeight g)
    (huMaxNN : 0 ≤ uMax)
    (huBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → (u j).abs ≤ uMax)
    (hcBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
        (v j - u j) * z ≤ P.penCoord j z + c j)
    (htwo : 0 < twoGwLo) (htwoLe : twoGwLo ≤ 2 * P.gWeight g)
    (hh1 : ratSq uMax / twoGwLo ≤ h1)
    (hh2 : rangeSum (P.g0 g) (P.g1 g) c ≤ h2)
    (hres : h1 + h2 ≤ res) :
    P.BlockConjBound g v res := by
  have hbase := P.blockConj_elitist g v u c hkind hgw huMaxNN huBd hcBd
  have hdivLe := r_div_le_div_of_le_pos (ratSq_nonneg uMax) htwo htwoLe
  exact blockConjBound_mono hbase (Rat.le_trans (r_add_le (Rat.le_trans hdivLe hh1) hh2) hres)

public theorem f64ValRat_zero' : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
public theorem f64ValRat_two' : f64ValRat (4611686018427387904 : BitVec 64) = 2 := f64ValRat_two

@[expose] public def IvMaxSpec (a b mx : BitVec 64) : Prop :=
  f64IsFinite mx = true ∧ f64ValRat a ≤ f64ValRat mx ∧ f64ValRat b ≤ f64ValRat mx

private def IvMaxCondAbs (a u mx : BitVec 64) : Prop :=
  f64IsFinite u = true →
    f64IsFinite mx = true ∧ f64ValRat a ≤ f64ValRat mx ∧ (f64ValRat u).abs ≤ f64ValRat mx

public theorem not_abs_gt_expMask_of_finite {a : BitVec 64} (ha : f64IsFinite a = true) :
    ¬(0x7FF0000000000000#64 < (a &&& 0x7FFFFFFFFFFFFFFF#64)) := by
  intro hlt
  have hnan := (f64IsNaN_iff a).mpr hlt
  have hnot := isFloatNaN_of_f64IsFinite_true ha
  rw [hnan] at hnot; cases hnot

public theorem f64_le_of_not_gt {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hng : fcmpLeaf .gt .d a b = false) : f64ValRat a ≤ f64ValRat b := by
  by_cases hle : f64ValRat a ≤ f64ValRat b
  · exact hle
  · exfalso
    have hgt := (fcmpLeaf_eq_rat_gt ha hb).mpr (r_lt_of_not_le hle)
    rw [hgt] at hng; cases hng

public theorem ratSq_le_of_le_nonneg {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) :
    ratSq a ≤ ratSq b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hab ha
  have h2 := Rat.mul_le_mul_of_nonneg_left hab (Rat.le_trans ha hab)
  unfold ratSq; exact Rat.le_trans h1 h2

public theorem rat_sub_bracket_lo {wLo vLo v u : Rat}
    (hw : wLo ≤ vLo - u) (hv : vLo ≤ v) : wLo ≤ v - u :=
  Rat.le_trans hw (r_sub_le hv Rat.le_refl)

public theorem rat_sub_bracket_hi {wHi vHi v u : Rat}
    (hw : vHi - u ≤ wHi) (hv : v ≤ vHi) : v - u ≤ wHi :=
  Rat.le_trans (r_sub_le hv Rat.le_refl) hw

public theorem coord_sum_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {sumHi cj sumHi' : BitVec 64}
    (hPrev : f64IsFinite sumHi = true →
      ∃ c : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z → v k * z ≤ P.penCoord k z + c k) ∧
        rangeSum g0 j c ≤ f64ValRat sumHi)
    (hCj : ∀ z : Rat, loSat (P.lo ⟨j, hj⟩) z → hiSat (P.hi ⟨j, hj⟩) z →
      v ⟨j, hj⟩ * z ≤ P.penCoord ⟨j, hj⟩ z + f64ValRat cj)
    (hAdd : f64IsFinite sumHi' = true →
      f64IsFinite sumHi = true ∧ f64IsFinite cj = true ∧
      f64ValRat sumHi + f64ValRat cj ≤ f64ValRat sumHi') :
    f64IsFinite sumHi' = true →
      ∃ c' : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z → v k * z ≤ P.penCoord k z + c' k) ∧
        rangeSum g0 (j + 1) c' ≤ f64ValRat sumHi' := by
  intro hf'
  obtain ⟨hfS, _, hle⟩ := hAdd hf'
  obtain ⟨c, hc, hsum⟩ := hPrev hfS
  refine ⟨fun k => if k.val = j then f64ValRat cj else c k, ?_, ?_⟩
  · intro k hk1 hk2 z hlo hhi
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]
      have hkeq : k = ⟨j, hj⟩ := Fin.ext hkj
      rw [hkeq]; exact hCj z (hkeq ▸ hlo) (hkeq ▸ hhi)
    · simp only [hkj, ↓reduceIte]; exact hc k hk1 (nat_lt_of_lt_succ_ne hk2 hkj) z hlo hhi
  · rw [rangeSum_update hg0 hj c (f64ValRat cj)]
    exact Rat.le_trans ((Rat.add_le_add_right (c := f64ValRat cj)).mpr hsum) hle

private theorem elitist_gen_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {uMax uMax' uj h2Hi cj h2Hi' : BitVec 64}
    (huLe : f64ValRat uMax ≤ f64ValRat uMax')
    (hujBd : (f64ValRat uj).abs ≤ f64ValRat uMax')
    (hPrev : f64IsFinite h2Hi = true →
      ∃ u c : RVec P.p,
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j → (u k).abs ≤ f64ValRat uMax) ∧
        (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            (v k - u k) * z ≤ P.penCoord k z + c k) ∧
        rangeSum g0 j c ≤ f64ValRat h2Hi)
    (hCj : ∀ z : Rat, loSat (P.lo ⟨j, hj⟩) z → hiSat (P.hi ⟨j, hj⟩) z →
      (v ⟨j, hj⟩ - f64ValRat uj) * z ≤ P.penCoord ⟨j, hj⟩ z + f64ValRat cj)
    (hAdd : f64IsFinite h2Hi' = true →
      f64IsFinite h2Hi = true ∧ f64IsFinite cj = true ∧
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
      exact Rat.le_trans (hu k hk1 (nat_lt_of_lt_succ_ne hk2 hkj)) huLe
  · intro k hk1 hk2 z hlo hhi
    by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]
      have hkeq : k = ⟨j, hj⟩ := Fin.ext hkj
      rw [hkeq]; exact hCj z (hkeq ▸ hlo) (hkeq ▸ hhi)
    · simp only [hkj, ↓reduceIte]
      exact hc k hk1 (nat_lt_of_lt_succ_ne hk2 hkj) z hlo hhi
  · rw [rangeSum_update hg0 hj c (f64ValRat cj)]
    exact Rat.le_trans ((Rat.add_le_add_right (c := f64ValRat cj)).mpr hsum) hle

private theorem dot_col_eq_xtVec {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs : List (BitVec 64)} (hVal : ValidatedProb ps pb P)
    (j : Nat) (hj : j < P.p) :
    let aVec : RVec ps.n.toNat := fun i =>
      f64ValRat (((pb.xWs.drop (j * P.n)).take P.n).getD i.val 0#64)
    let bVec : RVec ps.n.toNat := fun i => f64ValRat (thetaWs.getD i.val 0#64)
    let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
    dot aVec bVec = P.xtVec θ ⟨j, hj⟩ := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only
  rw [dot, UnifiedProb.xtVec, dot,
    finSum_eq_foldl_range _ (fun k =>
      f64ValRat (((pb.xWs.drop (j * P.n)).take P.n).getD k 0#64) *
      f64ValRat (thetaWs.getD k 0#64)) (fun _ => rfl),
    finSum_eq_foldl_range _ (fun k =>
      if hk : k < P.n then P.X ⟨k, hk⟩ ⟨j, hj⟩ * f64ValRat (thetaWs.getD k 0#64) else 0)
      (fun i => by simp [UnifiedProb.col, i.isLt])]
  rw [hPn]
  have aux : ∀ m, m ≤ P.n →
      (List.range m).foldl (fun acc k =>
        acc + f64ValRat (((pb.xWs.drop (j * P.n)).take P.n).getD k 0#64) *
          f64ValRat (thetaWs.getD k 0#64)) 0 =
      (List.range m).foldl (fun acc k =>
        acc + if hk : k < P.n then P.X ⟨k, hk⟩ ⟨j, hj⟩ *
          f64ValRat (thetaWs.getD k 0#64) else 0) 0 := by
    intro m hm; induction m with
    | zero => rfl
    | succ m ih =>
      have hmLt : m < P.n := hm
      rw [List.range_succ, List.foldl_append, List.foldl_append, ih (Nat.le_of_lt hmLt)]
      simp only [List.foldl_cons, List.foldl_nil, hmLt, ↓reduceDIte]
      have hget : ((pb.xWs.drop (j * P.n)).take P.n).getD m 0#64 =
          pb.xWs.getD (j * P.n + m) 0#64 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hmLt, ↓reduceIte,
          List.getElem?_drop]
      rw [hget, (hX ⟨m, hmLt⟩ ⟨j, hj⟩).2]
  exact aux P.n (Nat.le_refl _)

/-! ## 2. Spatial Framing & Callee Wrappers -/

@[expose] public def OutPres (out0 outL : BwenCertOutStruct) : Prop :=
  outL.D_lo = out0.D_lo ∧ outL.P_hi = out0.P_hi ∧ outL.gap_hi = out0.gap_hi ∧
  outL.rad_hi = out0.rad_hi ∧ outL.certified = out0.certified ∧
  outL.screenedCount = out0.screenedCount ∧ outL.errCode = out0.errCode

@[expose] public def BwenCertOutRest (outPtr : BitVec 64) (s : BwenCertOutStruct) : Mem 64 → Prop :=
  array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
  array64 (outPtr + 48#64) [s.certified, s.screenedCount, s.errCode]

private theorem bwenCertOutMem_split_tmp (outPtr : BitVec 64) (s : BwenCertOutStruct) :
    BwenCertOutMem outPtr s =
      (cell64 (outPtr + 32#64) s.tmp_lo ⋆ cell64 (outPtr + 40#64) s.tmp_hi ⋆
        BwenCertOutRest outPtr s) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords BwenCertOutRest
  have h1 := array64_split_at outPtr
    [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi, s.tmp_lo, s.tmp_hi,
     s.certified, s.screenedCount, s.errCode] 4 (by simp)
  have h2 := array64_split_add outPtr
    [s.tmp_lo, s.tmp_hi, s.certified, s.screenedCount, s.errCode] 4 2 (by simp)
  rw [h1]
  change (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
    array64 (outPtr + BitVec.ofNat 64 (8 * 4))
      [s.tmp_lo, s.tmp_hi, s.certified, s.screenedCount, s.errCode]) = _
  rw [h2]
  change (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
    (array64 (outPtr + 32#64) [s.tmp_lo, s.tmp_hi] ⋆
     array64 (outPtr + 48#64) [s.certified, s.screenedCount, s.errCode])) = _
  have hpair : array64 (outPtr + 32#64) [s.tmp_lo, s.tmp_hi] =
      (cell64 (outPtr + 32#64) s.tmp_lo ⋆ cell64 (outPtr + 40#64) s.tmp_hi) := by
    simp only [array64, sep_emp, BitVec.add_assoc]; rfl
  rw [hpair, ← sep_assoc, sep_comm (array64 outPtr _) (cell64 _ s.tmp_lo ⋆ _), sep_assoc]

private theorem bwenCertOutMem_join_tmp (outPtr : BitVec 64) (s : BwenCertOutStruct)
    (lo' hi' : BitVec 64) :
    (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆
      BwenCertOutRest outPtr s) =
      BwenCertOutMem outPtr { s with tmp_lo := lo', tmp_hi := hi' } :=
  (bwenCertOutMem_split_tmp outPtr { s with tmp_lo := lo', tmp_hi := hi' }).symm

@[expose] public def GrpRest (ps : BwenProbStruct) (pb : ProbBufs)
    (thetaPtr : BitVec 64) (thetaWs : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pRho pb.rhoWs ⋆
  array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws) ⋆
  array64 thetaPtr thetaWs ⋆ R

@[expose] public def GrpFlat (probPtr betaPtr thetaPtr outPtr : BitVec 64) (ps : BwenProbStruct)
    (pb : ProbBufs) (betaWs thetaWs : List (BitVec 64)) (outL : BwenCertOutStruct)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
  array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
  (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
  array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
    outL.tmp_lo, outL.tmp_hi, outL.certified, outL.screenedCount, outL.errCode] ⋆
  GrpRest ps pb thetaPtr thetaWs R

private theorem sep_grpFlat_perm {P0 X Y LP LN RH LO HI G B TH O R : Mem 64 → Prop} :
    ((P0 ⋆ X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G) ⋆ B ⋆ TH ⋆ O ⋆ R) =
      (P0 ⋆ LP ⋆ LN ⋆ B ⋆ O ⋆ (X ⋆ Y ⋆ RH ⋆ LO ⋆ HI ⋆ G ⋆ TH ⋆ R)) := by
  have h1 : (P0 ⋆ X ⋆ Y ⋆ LP ⋆ LN) = ((P0 ⋆ LP ⋆ LN) ⋆ (X ⋆ Y)) := by
    rw [sep_assoc P0 X Y, sep_assoc P0 (X ⋆ Y) LP, sep_comm (X ⋆ Y) LP,
      ← sep_assoc P0 LP (X ⋆ Y), sep_assoc (P0 ⋆ LP) (X ⋆ Y) LN, sep_comm (X ⋆ Y) LN,
      ← sep_assoc (P0 ⋆ LP) LN (X ⋆ Y)]
  have h2 : (P0 ⋆ X ⋆ Y ⋆ LP ⋆ LN ⋆ RH ⋆ LO ⋆ HI ⋆ G) =
      ((P0 ⋆ LP ⋆ LN) ⋆ (X ⋆ Y ⋆ RH ⋆ LO ⋆ HI ⋆ G)) := by
    rw [h1, sep_assoc (P0 ⋆ LP ⋆ LN), sep_assoc (P0 ⋆ LP ⋆ LN), sep_assoc (P0 ⋆ LP ⋆ LN),
      sep_assoc (P0 ⋆ LP ⋆ LN)]
  have h3 : (((P0 ⋆ LP ⋆ LN) ⋆ (X ⋆ Y ⋆ RH ⋆ LO ⋆ HI ⋆ G)) ⋆ B ⋆ TH ⋆ O ⋆ R) =
      (((P0 ⋆ LP ⋆ LN) ⋆ (B ⋆ O)) ⋆ ((X ⋆ Y ⋆ RH ⋆ LO ⋆ HI ⋆ G) ⋆ TH ⋆ R)) := by
    let Q := P0 ⋆ LP ⋆ LN
    let S := X ⋆ Y ⋆ RH ⋆ LO ⋆ HI ⋆ G
    change (Q ⋆ S ⋆ B ⋆ TH ⋆ O ⋆ R) = ((Q ⋆ (B ⋆ O)) ⋆ (S ⋆ TH ⋆ R))
    rw [sep_assoc Q S B, sep_comm S B, ← sep_assoc Q B S,
      sep_assoc (Q ⋆ B) S TH, sep_assoc (Q ⋆ B) (S ⋆ TH) O, sep_comm (S ⋆ TH) O,
      ← sep_assoc (Q ⋆ B) O (S ⋆ TH), sep_assoc (Q ⋆ B ⋆ O) (S ⋆ TH) R,
      sep_assoc Q B O]
  rw [h2, h3, ← sep_assoc (P0 ⋆ LP ⋆ LN) B O]

public theorem grpFlat_of_mem {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R) m) :
    GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords at hm
  unfold GrpFlat GrpRest
  exact sep_grpFlat_perm ▸ hm

public theorem mem_of_grpFlat {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m) :
    (ProbMem probPtr ps pb ⋆
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R) m := by
  unfold GrpFlat GrpRest at hf
  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
  exact sep_grpFlat_perm.symm ▸ hf

private theorem probMem_col_slice {probPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ R) m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ∃ Ra, (array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hfit : j.toNat * P.n + P.n ≤ pb.xWs.length := col_fit_le hxL hj
  rw [col_addr_eq hPn P.hn.2 P.hp.2 hj]
  unfold ProbMem at hm
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit] at hm
  rw [sep_comm (BwenProbMem probPtr ps)] at hm
  simp only [sep_assoc] at hm
  exact ⟨_, hm⟩

private theorem sep_split_tmp_eq {PM B TH C1 C2 OR R : Mem 64 → Prop} :
    (PM ⋆ B ⋆ TH ⋆ (C1 ⋆ C2 ⋆ OR) ⋆ R) =
      (C1 ⋆ C2 ⋆ (PM ⋆ B ⋆ TH ⋆ OR ⋆ R)) := by
  let Q := PM ⋆ B ⋆ TH
  change (Q ⋆ (C1 ⋆ C2 ⋆ OR) ⋆ R) = (C1 ⋆ C2 ⋆ (Q ⋆ OR ⋆ R))
  rw [← sep_assoc Q (C1 ⋆ C2) OR, sep_comm Q (C1 ⋆ C2), sep_assoc (C1 ⋆ C2) Q OR,
    sep_assoc (C1 ⋆ C2) (Q ⋆ OR) R]

private theorem sep_pull_theta {PM B TH OR R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PM ⋆ B ⋆ TH ⋆ OR ⋆ R) m) : (TH ⋆ (PM ⋆ B ⋆ OR ⋆ R)) m := by
  rw [sep_comm (PM ⋆ B) TH, sep_assoc TH (PM ⋆ B) OR, sep_assoc TH (PM ⋆ B ⋆ OR) R] at hm
  exact hm

private theorem mem_split_tmp {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R) m) :
    (cell64 (outPtr + 32#64) outL.tmp_lo ⋆ cell64 (outPtr + 40#64) outL.tmp_hi ⋆
      (ProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outL ⋆ R)) m := by
  rw [bwenCertOutMem_split_tmp] at hm
  exact sep_split_tmp_eq ▸ hm

private theorem mem_join_tmp {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {lo' hi' : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆
      (ProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outL ⋆ R)) m) :
    (ProbMem probPtr ps pb ⋆
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 thetaPtr thetaWs ⋆
      BwenCertOutMem outPtr { outL with tmp_lo := lo', tmp_hi := hi' } ⋆ R) m := by
  rw [← bwenCertOutMem_join_tmp outPtr outL lo' hi']
  exact sep_split_tmp_eq.symm ▸ hm

private theorem sep_pull_prob {PM B TH OR R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PM ⋆ B ⋆ TH ⋆ OR ⋆ R) m) : (PM ⋆ (B ⋆ (TH ⋆ (OR ⋆ R)))) m := by
  simp only [sep_assoc] at hm; exact hm

public theorem iv_dot_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    {probPtr betaPtr thetaPtr outPtr j : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
      outPtr + 32#64, outPtr + 40#64, ()))
    (hPres : OutPres out0 outL)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hthetaL : thetaWs.length = P.n)
    (hk : ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
      OutPres out0 out' →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out' R m' →
      (ok = true →
        let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        f64IsFinite out'.tmp_lo = true ∧ f64IsFinite out'.tmp_hi = true ∧
        f64ValRat out'.tmp_lo ≤ P.xtVec θ ⟨j.toNat, hj⟩ ∧
        P.xtVec θ ⟨j.toNat, hj⟩ ≤ f64ValRat out'.tmp_hi) →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call "iv_dot_f64" args k) m := by
  have hm := mem_of_grpFlat hf
  have hPn : ps.n.toNat = P.n := hVal.1
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hdropGe : P.n ≤ pb.xWs.length - j.toNat * P.n := Nat.le_sub_of_add_le' (col_fit_le hxL hj)
  refine head_wp_call hargs ?_
  refine hDot _ m _ X ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, thetaWs,
    outL.tmp_lo, outL.tmp_hi,
    ProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outL ⋆ R,
    mem_split_tmp hm, ?_, ?_, ?_, ?_, ?_⟩
  · intro mR hmR
    exact ⟨probMem_col_slice (sep_pull_prob hmR) hVal hj, ⟨_, sep_pull_theta hmR⟩⟩
  · rw [List.length_take, List.length_drop, Nat.min_eq_left hdropGe, hPn]
  · exact hthetaL.trans hPn.symm
  · exact hPn ▸ Nat.lt_of_le_of_lt P.hn.2 (by decide)
  · intro ok lo' hi' m' hm' hok
    let out' : BwenCertOutStruct := { outL with tmp_lo := lo', tmp_hi := hi' }
    refine hk ok out' m' hPres (grpFlat_of_mem (mem_join_tmp hm')) fun hokT => ?_
    obtain ⟨hloF, hhiF, _, hloLe, hhiGe⟩ := hok hokT
    have hdotEq := dot_col_eq_xtVec (thetaWs := thetaWs) hVal j.toNat hj
    dsimp only at hdotEq
    rw [hdotEq] at hloLe hhiGe
    exact ⟨hloF, hhiF, hloLe, hhiGe⟩

public theorem iv_dot_and_norm_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    {probPtr betaPtr thetaPtr outPtr j : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
      outPtr + 32#64, outPtr + 40#64, ()))
    (hPres : OutPres out0 outL)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hthetaL : thetaWs.length = P.n)
    (hk : ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
      OutPres out0 out' →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out' R m' →
      (ok = true →
        let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        let a : RVec P.n := fun i => P.X i ⟨j.toNat, hj⟩
        f64IsFinite out'.tmp_lo = true ∧ f64IsFinite out'.tmp_hi = true ∧
        0 ≤ f64ValRat out'.tmp_hi ∧
        (∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
          (f64ValRat out'.tmp_lo - dot a θ).abs ≤
            (ratPow (1 + u64) d - 1) * finSum (fun i => (a i * θ i).abs) + c_eta * eta64) ∧
        (∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
          (f64ValRat out'.tmp_hi - normSq a).abs ≤
            (ratPow (1 + u64) d - 1) * normSq a + c_eta * eta64)) →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call "iv_dot_and_norm_f64" args k) m := by
  have hm := mem_of_grpFlat hf; have hPn : ps.n.toNat = P.n := hVal.1
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hdropGe : P.n ≤ pb.xWs.length - j.toNat * P.n := Nat.le_sub_of_add_le' (col_fit_le hxL hj)
  refine head_wp_call hargs (hDotNorm _ m _ X ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, thetaWs,
    outL.tmp_lo, outL.tmp_hi, _, mem_split_tmp hm, ?_,
    by rw [List.length_take, List.length_drop, Nat.min_eq_left hdropGe, hPn],
    hthetaL.trans hPn.symm, hPn ▸ Nat.lt_of_le_of_lt P.hn.2 (by decide),
    fun ok s' a2' m' hm' hok => ?_⟩)
  · intro mR hmR
    exact ⟨probMem_col_slice (sep_pull_prob hmR) hVal hj, ⟨_, sep_pull_theta hmR⟩⟩
  · let out' : BwenCertOutStruct := { outL with tmp_lo := s', tmp_hi := a2' }
    refine hk ok out' m' hPres (grpFlat_of_mem (mem_join_tmp hm')) fun hokT => ?_
    obtain ⟨hsF, ha2F, ha2NN, _, hS, hX⟩ := hok hokT
    have hxEq : ∀ i : Fin ps.n.toNat,
        f64ValRat (((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64) =
        P.X ⟨i.val, hPn ▸ i.isLt⟩ ⟨j.toNat, hj⟩ := fun i => by
      have hiN : i.val < P.n := hPn ▸ i.isLt
      have hXval := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨i.val, hiN⟩ ⟨j.toNat, hj⟩).2
      have h1 : ((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64 =
          pb.xWs.getD (j.toNat * P.n + i.val) 0#64 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hiN, ↓reduceIte,
          List.getElem?_drop]
      rw [h1, hXval]
    have hdotE := dot_col_eq_xtVec (thetaWs := thetaWs) hVal j.toNat hj
    have habsE := finSum_abs_col_eq hPn (thetaWs := thetaWs)
      (xCol := fun i => P.X i ⟨j.toNat, hj⟩) hxEq
    have hnsqE := normSq_col_eq hPn (xCol := fun i => P.X i ⟨j.toNat, hj⟩) hxEq
    dsimp only at hS hX; rw [hdotE, habsE, hPn] at hS; rw [hnsqE, hPn] at hX
    exact ⟨hsF, ha2F, ha2NN, hS, hX⟩

public theorem iv_norm_enclose_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hEnc : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    {probPtr betaPtr thetaPtr outPtr inv1mcHi ctHi etaN : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {j : Nat} (hj : j < P.p)
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [f64, f64, f64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (inv1mcHi, ctHi, etaN, outPtr + 32#64, outPtr + 40#64, ()))
    (hPres : OutPres out0 outL)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hctx : NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN)
    (hS : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat outL.tmp_lo -
          dot (fun i => P.X i ⟨j, hj⟩) (fun i => f64ValRat (thetaWs.getD i.val 0#64))).abs ≤
        (ratPow (1 + u64) d - 1) *
          finSum (fun i => (P.X i ⟨j, hj⟩ * f64ValRat (thetaWs.getD i.val 0#64)).abs) +
        c_eta * eta64)
    (hX : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat outL.tmp_hi - normSq (fun i => P.X i ⟨j, hj⟩)).abs ≤
        (ratPow (1 + u64) d - 1) * normSq (fun i => P.X i ⟨j, hj⟩) + c_eta * eta64)
    (hk : ∀ (ok : Bool) (out' : BwenCertOutStruct) (m' : Mem 64),
      OutPres out0 out' →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out' R m' →
      (ok = true →
        let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        f64IsFinite out'.tmp_lo = true ∧ f64IsFinite out'.tmp_hi = true ∧
        f64ValRat out'.tmp_lo ≤ P.xtVec θ ⟨j, hj⟩ ∧
        P.xtVec θ ⟨j, hj⟩ ≤ f64ValRat out'.tmp_hi) →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call "iv_norm_enclose_pair" args k) m := by
  have hm := mem_of_grpFlat hf
  refine head_wp_call hargs ?_
  refine hEnc _ m _ X
    ⟨outL.tmp_lo, outL.tmp_hi, _, mem_split_tmp hm, fun ok lo' hi' m' hm' hok => ?_⟩
  let out' : BwenCertOutStruct := { outL with tmp_lo := lo', tmp_hi := hi' }
  refine hk ok out' m' hPres (grpFlat_of_mem (mem_join_tmp hm')) fun hokT => ?_
  obtain ⟨hloF, hhiF, hBd⟩ := hok hokT
  obtain ⟨errHi, ca, _, hcaF, hcaNN, hcaSq, herrLe, hloLe0, hhiGe0⟩ :=
    hBd hctx.hinv1mcNN hctx.hctNN
  have hEncBd := norm_dot_enclosure_of_ctx hctx hS hX ⟨ca, hcaF, hcaNN, hcaSq, herrLe⟩
    hloLe0 hhiGe0
  exact ⟨hloF, hhiF, hEncBd.1, hEncBd.2⟩

public theorem coord_conj_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    {probPtr betaPtr thetaPtr outPtr j vLo vHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, f64, f64]}
    {k : Tup Val [f64] → Expr Val Cont rs}
    (hargs : vals args = (probPtr, j, vLo, vHi, ()))
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p)
    (hk : ∀ (cj : BitVec 64),
      (f64IsFinite cj = true →
        f64IsFinite vLo = true ∧ f64IsFinite vHi = true ∧
        ∀ v z : Rat, f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
          loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
          v * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat cj) →
      wp Γ Q X (k (cj, ())) m) :
    wp Γ Q X (Expr.call "bwen_coord_conj_hi_p" args k) m := by
  have hm := mem_of_grpFlat hf
  refine head_wp_call hargs ?_
  exact hCoord _ m _ X ⟨ps, pb, P, _, sep_pull_prob hm, hVal, hj, hk⟩

public theorem groupSgl_infconv_blockConj (P : UnifiedProb) (g : Fin P.effNg)
    (v u c : RVec P.p) {res : Rat}
    (hkind : P.gKind g = .groupSgl)
    (hu : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (u j)) ≤ ratSq (P.gWeight g))
    (hcBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
        (v j - u j) * z ≤ P.penCoord j z + c j)
    (hres : rangeSum (P.g0 g) (P.g1 g) c ≤ res) :
    P.BlockConjBound g v res :=
  blockConjBound_mono (P.blockConj_groupSgl_infconv g v u c hkind hu hcBd) hres

private theorem f64ValRat_fmul_zero_left {b : BitVec 64} (hb : f64IsFinite b = true)
    (hfin : f64IsFinite (f64Mul 0#64 b) = true) :
    f64ValRat (f64Mul 0#64 b) = 0 := by
  have hnear := fmul_isNearestF64 f64IsFinite_zero hb hfin
  have h := hnear.2 0#64 f64IsFinite_zero
  rw [f64ValRat_zero, Rat.zero_mul, r_sub_zero, r_sub_zero,
    show (0 : Rat).abs = 0 from by rw [rat_abs_eq]; decide, rat_abs_le_iff, Rat.neg_zero] at h
  exact Rat.le_antisymm h.2 h.1

public theorem beta_dir_usq_step {p g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < p)
    {scale : BitVec 64} {betaWs : List (BitVec 64)} {usq uj usqj usq' : BitVec 64}
    (hPrev : f64IsFinite usq = true →
      rangeSum g0 j (fun k : Fin p =>
        ratSq (f64ValRat (f64Mul scale (betaWs.getD k.val 0#64)))) ≤ f64ValRat usq)
    (hRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d scale) (unpackFloat .d (betaWs.getD j 0#64))) uj)
    (hMul : f64IsFinite usqj = true →
      f64IsFinite uj = true ∧ f64IsFinite uj = true ∧
      f64ValRat uj * f64ValRat uj ≤ f64ValRat usqj)
    (hAdd : f64IsFinite usq' = true →
      f64IsFinite usq = true ∧ f64IsFinite usqj = true ∧
      f64ValRat usq + f64ValRat usqj ≤ f64ValRat usq') :
    f64IsFinite usq' = true →
      rangeSum g0 (j + 1) (fun k : Fin p =>
        ratSq (f64ValRat (f64Mul scale (betaWs.getD k.val 0#64)))) ≤ f64ValRat usq' := by
  intro hf'
  obtain ⟨hfu, hfq, hadd⟩ := hAdd hf'
  obtain ⟨hujF, _, hmul⟩ := hMul hfq
  have hujEq : uj = f64Mul scale (betaWs.getD j 0#64) :=
    (floatResultRel_eq_pack_of_finite hRel hujF).2
  have hprev := hPrev hfu
  rw [rangeSum_step hg0 hj]
  rw [hujEq] at hmul
  exact Rat.le_trans (r_add_le hprev hmul) hadd

@[expose] public def Case5JoinInv (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (gF : Fin P.effNg)
    (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop)
    (useBetaDir : Bool) (scale : BitVec 64) (mJ : Mem 64) : Prop :=
  ∃ (outJ : BwenCertOutStruct) (u : RVec P.p),
    OutPres out0 outJ ∧
    GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outJ R mJ ∧
    rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (u k)) ≤ ratSq (P.gWeight gF) ∧
    (useBetaDir = false → ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → u k = 0) ∧
    (useBetaDir = true → ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      ∀ uj : BitVec 64,
        floatResultRel .d (UnpackedFloat.mul .binary64
          (unpackFloat .d scale) (unpackFloat .d (betaWs.getD k.val 0#64))) uj →
        f64IsFinite uj = true → f64ValRat uj = u k)

public theorem case5_join_zero {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} (useBetaDir : Bool)
    (hPres : OutPres out0 outL)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m) :
    Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R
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

public theorem case5_join_beta_ok {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {scale usqChk unormChk : BitVec 64}
    (hPres : OutPres out0 outL)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hUsq : f64IsFinite usqChk = true →
      rangeSum (P.g0 gF) (P.g1 gF) (fun k : Fin P.p =>
        ratSq (f64ValRat (f64Mul scale (betaWs.getD k.val 0#64)))) ≤ f64ValRat usqChk)
    (hSqrt : f64IsFinite unormChk = true →
      f64IsFinite usqChk = true ∧ 0 ≤ f64ValRat usqChk ∧ 0 ≤ f64ValRat unormChk ∧
      f64ValRat usqChk ≤ ratSq (f64ValRat unormChk))
    (hunF : f64IsFinite unormChk = true) (hunLe : f64ValRat unormChk ≤ P.gWeight gF) :
    Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P gF betaWs thetaWs out0 R
      true scale m := by
  obtain ⟨husqF, _, hunNN, husqLe⟩ := hSqrt hunF
  have hsqGw := ratSq_le_of_le_nonneg hunNN hunLe
  refine ⟨outL, fun k => f64ValRat (f64Mul scale (betaWs.getD k.val 0#64)), hPres, hf,
    Rat.le_trans (hUsq husqF) (Rat.le_trans husqLe hsqGw), (fun h => nomatch h),
    fun _ k _ _ uj hRel hujF => ?_⟩
  rw [(floatResultRel_eq_pack_of_finite hRel hujF).2]

/-! ## 2b. `O(1)` `GrpFlat` Load Helpers -/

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
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) (sep_ext6_0 hf), hk⟩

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
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 9 rfl hi) (sep_ext6_4 hf), hk⟩

private theorem wp_grp_ld_lp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (ha : a.val = ps.pLamPos + j * 8#64) (hj : j.toNat < pb.lpWs.length)
    (hk : wp Γ Q X (k (pb.lpWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lpWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pLamPos j)) ▸ loadVal_array64 hj (sep_ext6_1 hf), hk⟩

private theorem wp_grp_ld_ln {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (ha : a.val = ps.pLamNeg + j * 8#64) (hj : j.toNat < pb.lnWs.length)
    (hk : wp Γ Q X (k (pb.lnWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lnWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 ps.pLamNeg j)) ▸ loadVal_array64 hj (sep_ext6_2 hf), hk⟩

private theorem wp_grp_ld_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hbetaNe : betaPtr ≠ 0#64)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (ha : a.val = betaPtr + j * 8#64) (hj : j.toNat < betaWs.length)
    (hk : wp Γ Q X (k (betaWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨betaWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 betaPtr j)) ▸
      loadVal_array64 hj (by
        have h3 := sep_ext6_3 hf; simp only [hbetaNe, ↓reduceIte] at h3; exact h3), hk⟩

private theorem f64IsFinite_of_expMask_bne {w : BitVec 64}
    (h : ((w &&& 0x7FF0000000000000#64) != 0x7FF0000000000000#64) = true) :
    f64IsFinite w = true :=
  (f64IsFinite_iff_expMask w).mpr (bne_iff_ne.mp h)

private theorem not_gt_expMask_of_finite_u {a : BitVec 64} (ha : f64IsFinite a = true)
    (h : decide (0x7FF0000000000000 < (a &&& 0x7FFFFFFFFFFFFFFF#64).toNat) = true) : False :=
  not_abs_gt_expMask_of_finite ha (BitVec.lt_def.mpr (decide_eq_true_iff.mp h))

/-! ## 2c. Structural Sub-ASTs (`c0_subexpr!`) for the 5 Dispatch Cases -/

c0_subexpr! case1BwenSub from bwen_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
   to_group, body 0]

c0_subexpr! case23ElitistSub from bwen_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
   to_call "bwen_group_is_pure", callSkip, to_jnz, jnzT]

private c0_subexpr! case2PureElitistSub from case23ElitistSub at
  [to_group, body 0]

private c0_subexpr! case3GenElitistSub from case23ElitistSub at
  [to_group, entry, to_jnz, jnzF, to_jnz, jnzF]

c0_subexpr! case4PureSglSub from bwen_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
   to_call "bwen_group_is_pure", callSkip, to_jnz, jnzF, to_group, body 0]

c0_subexpr! case5GenSglSub from bwen_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
   to_call "bwen_group_is_pure", callSkip, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzF, to_jnz, jnzF]

/-! ## 3. Case 1-4 Modular WP Proofs (`<= 450L`, zero `maxHeartbeats` overrides) -/

public theorem case1_bwen_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 etaN inv1mcHi ctHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    (hVal : ValidatedProb ps pb P) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hBwenOrZero : P.gKind gF = .bwen ∨ P.gWeight gF = 0)
    (hNormCtx : NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : ∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      (f64IsFinite r = true →
        P.BlockConjBound gF (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)))
          (f64ValRat r)) →
      Q (r, ()) ml)
    (hPinf : ∀ (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      Q (ivPInfBits, ()) ml) :
    wp Γ Q X (case1BwenSub probPtr thetaPtr outPtr ps.n g0 g1 etaN inv1mcHi ctHi) mem := by
  dsimp only [case1BwenSub]
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ P.g1_le_p gF
  refine wp_loop_inv_mu (ts := [f64, i64])
    (fun (sumHi, j, ()) ml =>
      g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      ∃ outL, OutPres out0 outL ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        (f64IsFinite sumHi = true →
          ∃ c : RVec P.p,
            (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
              ∀ z, loSat (P.lo k) z → hiSat (P.hi k) z →
                P.xtVec θ k * z ≤ P.penCoord k z + c k) ∧
            rangeSum g0.toNat j.toNat c ≤ f64ValRat sumHi))
    (fun (_, j, ()) => g1.toNat - j.toNat)
    (fun J1 hJ1 => ?_) (fun J1 (sumHi, j, ()) ml hinv1 ih1 => ?_)
  · fsteps_straight
    refine hJ1 (0#64, g0, ()) mem ⟨Nat.le_refl _, hg01, out0, hPres0, hf0, fun _ =>
      ⟨fun _ => 0, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1), ?_⟩⟩
    rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
  · clear hf0
    rcases hinv1 with ⟨hjGe, hjLe, outL, hPresL, hfL, hSumInv⟩
    fsteps_straight
    refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
    · have hjLt : j.toNat < g1.toNat := decide_eq_true_iff.mp hjLtB
      have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
      have hj1 := bv64_add1_lt_dim hjp hpM
      fsteps_straight
      refine wp_join_group
        (fun (xs : Tup Val [f64]) mA =>
          ∃ outA, OutPres out0 outA ∧
            GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outA R mA ∧
            (f64IsFinite xs.1 = true →
              ∀ z, loSat (P.lo ⟨j.toNat, hjp⟩) z → hiSat (P.hi ⟨j.toNat, hjp⟩) z →
                P.xtVec θ ⟨j.toNat, hjp⟩ * z ≤
                  P.penCoord ⟨j.toNat, hjp⟩ z + f64ValRat xs.1))
        (fun _ ⟨cjF, ⟨⟩⟩ mA hCjA => ?_) (fun Jf hJf => ?_)
      · clear hfL
        rcases hCjA with ⟨outA, hPresA, hfA, hcjA⟩
        fsteps_straight
        refine wp_join_group
          (fun (xs : Tup Val [f64]) mB =>
            ∃ outB, OutPres out0 outB ∧
              GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outB R mB ∧
              f64IsFinite xs.1 = true ∧
              (∀ z, loSat (P.lo ⟨j.toNat, hjp⟩) z → hiSat (P.hi ⟨j.toNat, hjp⟩) z →
                P.xtVec θ ⟨j.toNat, hjp⟩ * z ≤
                  P.penCoord ⟨j.toNat, hjp⟩ z + f64ValRat xs.1))
          (fun _ ⟨cjB, ⟨⟩⟩ mB hCjB => ?_) (fun Jb hJb => ?_)
        · clear hfA
          rcases hCjB with ⟨outB, hPresB, hfB, _, hcjB⟩
          fsteps_straight
          refine head_wp_call rfl (hAddHi _ _ _ X fun sumHi' hAdd => ?_)
          fsteps_straight
          refine ih1 (sumHi', j + 1#64, ()) mB
            (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
            ⟨by rw [hj1]; exact Nat.le_trans hjGe (Nat.le_succ _),
             by rw [hj1]; exact hjLt, outB, hPresB, hfB, ?_⟩
          rw [hj1]; exact coord_sum_step hjGe hjp hSumInv hcjB hAdd
        · fsteps_straight
          refine wp_group_unit fun J hJ => ?_
          have hJfb : J () mA := by
            apply hJ mA
            fsteps_straight
            refine wp_grp_ld_prob 3 ps.pX hfA rfl (by decide) rfl ?_
            fsteps_straight
            refine iv_dot_grp_wp hDot rfl hPresA hfA hVal hjp hthetaL
              fun ok2 out2 m2 hPres2 hf2 hok2 => ?_
            fsteps_straight
            cases ok2
            · refine wp_jnz_f rfl ?_
              fsteps_straight; exact hPinf out2 m2 hPres2 hf2
            · obtain ⟨_, _, hloLe, hhiGe⟩ := hok2 rfl
              refine wp_jnz_t rfl ?_
              fsteps_straight
              refine wp_grp_ld_out_f64 4 out2.tmp_lo hf2 rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_grp_ld_out_f64 5 out2.tmp_hi hf2 rfl (by decide) rfl ?_
              fsteps_straight
              refine coord_conj_grp_wp hCoord rfl hf2 hVal hjp fun cj2 hcj2 => ?_
              fsteps_straight
              refine wp_jnz_split (fun hfin => ?_) (fun _ => ?_)
              · fsteps_straight
                have hcj2F := f64IsFinite_of_expMask_bne hfin
                exact hJb (cj2, ()) m2 ⟨out2, hPres2, hf2, hcj2F,
                  fun z hlo hhi =>
                    (hcj2 hcj2F).2.2 (P.xtVec θ ⟨j.toNat, hjp⟩) z hloLe hhiGe hlo hhi⟩
              · fsteps_straight; exact hPinf out2 m2 hPres2 hf2
          clear hJ
          fsteps_straight
          refine wp_jnz_split (fun hfin => ?_) (fun _ => ?_)
          · fsteps_straight
            refine wp_jnz_split (fun _ => ?_) (fun _ => ?_)
            · fsteps_straight; exact hJfb
            · fsteps_straight
              have hcjFF := f64IsFinite_of_expMask_bne hfin
              exact hJb (cjF, ()) mA ⟨outA, hPresA, hfA, hcjFF, hcjA hcjFF⟩
          · fsteps_straight; exact hJfb
      · fsteps_straight
        refine wp_grp_ld_prob 3 ps.pX hfL rfl (by decide) rfl ?_
        fsteps_straight
        refine iv_dot_and_norm_grp_wp hDotNorm rfl hPresL hfL hVal hjp hthetaL
          fun ok1 out1 m1 hPres1 hf1 hok1 => ?_
        clear hfL
        fsteps_straight
        cases ok1
        · refine wp_jnz_f rfl ?_
          fsteps_straight
          exact hJf (ivPInfBits, ()) m1 ⟨out1, hPres1, hf1,
            fun h => by rw [f64IsFinite_pinf] at h; cases h⟩
        · obtain ⟨_, _, _, hS, hX⟩ := hok1 rfl
          refine wp_jnz_t rfl ?_
          fsteps_straight
          refine iv_norm_enclose_grp_wp hEncPair hjp rfl hPres1 hf1 hNormCtx hS hX
            fun okE outE mE hPresE hfE hokE => ?_
          clear hf1
          fsteps_straight
          cases okE
          · refine wp_jnz_f rfl ?_
            fsteps_straight
            exact hJf (ivPInfBits, ()) mE ⟨outE, hPresE, hfE,
              fun h => by rw [f64IsFinite_pinf] at h; cases h⟩
          · obtain ⟨_, _, hloLe, hhiGe⟩ := hokE rfl
            refine wp_jnz_t rfl ?_
            fsteps_straight
            refine wp_grp_ld_out_f64 4 outE.tmp_lo hfE rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_grp_ld_out_f64 5 outE.tmp_hi hfE rfl (by decide) rfl ?_
            fsteps_straight
            refine coord_conj_grp_wp hCoord rfl hfE hVal hjp fun cj1 hcj1 => ?_
            fsteps_straight
            exact hJf (cj1, ()) mE ⟨outE, hPresE, hfE,
              fun hF z hlo hhi =>
                (hcj1 hF).2.2 (P.xtVec θ ⟨j.toNat, hjp⟩) z hloLe hhiGe hlo hhi⟩
    · have hjEq := bv64_eq_of_le_not_ult hjLe hjGeB
      fsteps_straight
      refine hQflat sumHi outL ml hPresL hfL fun hfS => ?_
      obtain ⟨c, hc, hsum⟩ := hSumInv hfS
      rw [hg0Eq, hjEq, hg1Eq] at hsum
      exact blockConjBound_mono
        (P.blockConj_bwen gF (P.xtVec θ) c hBwenOrZero
          (fun k hk1 hk2 => hc k (hg0Eq.symm ▸ hk1) (hjEq.symm ▸ hg1Eq.symm ▸ hk2))) hsum

private theorem wp_iv_max_pair {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {bodies : Tup Cont [[f64]] → Blocks Val Cont rs [[f64]]}
    {entry : Tup Cont [[f64]] → Expr Val Cont rs}
    (hbody : ∀ (J : Cont [f64]) (mx : BitVec 64), IvMaxSpec a b mx →
      wp Γ Q X ((bodies (J, ())).get Member.here (mx, ())) m)
    (hentry : ∀ (J : Cont [f64]), (∀ mx, IvMaxSpec a b mx → J (mx, ()) m) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same (fun xs => IvMaxSpec a b xs.1)
    (fun J ⟨mx, ⟨⟩⟩ h => hbody J mx h)
    (fun J hJ => hentry J fun mx h => hJ (mx, ()) h)

private theorem case2_pure_elitist_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    (hVal : ValidatedProb ps pb P) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindEl : P.gKind gF = .elitist)
    (hgwV : f64ValRat gw = P.gWeight gF) (hgwPos : 0 < P.gWeight gF)
    (hNormCtx : NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : ∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      (f64IsFinite r = true →
        P.BlockConjBound gF (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)))
          (f64ValRat r)) →
      Q (r, ()) ml)
    (hPinf : ∀ (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      Q (ivPInfBits, ()) ml) :
    wp Γ Q X
      (case2PureElitistSub probPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi) mem := by
  dsimp only [case2PureElitistSub]
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hlpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ P.g1_le_p gF
  refine wp_loop_inv_mu (ts := [f64, i64])
    (fun (mHi, j, ()) ml =>
      g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      f64IsFinite mHi = true ∧ 0 ≤ f64ValRat mHi ∧
      ∃ outL, OutPres out0 outL ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
          P.xtVec θ k - P.lamPos k ≤ f64ValRat mHi ∧
          -P.xtVec θ k - P.lamNeg k ≤ f64ValRat mHi))
    (fun (_, j, ()) => g1.toNat - j.toNat)
    (fun J2 hJ2 => ?_) (fun J2 (mHi, j, ()) ml hinv2 ih2 => ?_)
  · fsteps_straight
    exact hJ2 (0#64, g0, ()) mem ⟨Nat.le_refl _, hg01, f64IsFinite_zero,
      by rw [f64ValRat_zero]; decide,
      out0, hPres0, hf0, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
  · clear hf0
    rcases hinv2 with ⟨hjGe, hjLe, hmF, hmNN, outL, hPresL, hfL, hmBd⟩
    fsteps_straight
    refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
    · have hjLt : j.toNat < g1.toNat := decide_eq_true_iff.mp hjLtB
      have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
      have hj1 := bv64_add1_lt_dim hjp hpM
      fsteps_straight
      refine wp_group_unit fun J hJ => ?_
      have hJpinf : ∀ outP mP, OutPres out0 outP →
          GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outP R mP →
          J () mP := fun outP mP hP hfP => by
        apply hJ mP; fsteps_straight; exact hPinf outP mP hP hfP
      clear hJ
      fsteps_straight
      refine wp_grp_ld_prob 3 ps.pX hfL rfl (by decide) rfl ?_
      fsteps_straight
      refine iv_dot_and_norm_grp_wp hDotNorm rfl hPresL hfL hVal hjp hthetaL
        fun ok0 out0' m0' hPres0' hf0' hok0 => ?_
      clear hfL
      fsteps_straight
      cases ok0
      · refine wp_jnz_f rfl ?_
        fsteps_straight; exact hJpinf out0' m0' hPres0' hf0'
      · obtain ⟨_, _, _, hS, hX⟩ := hok0 rfl
        refine wp_jnz_t rfl ?_
        fsteps_straight
        refine iv_norm_enclose_grp_wp hEncPair hjp rfl hPres0' hf0' hNormCtx hS hX
          fun ok out1 m1 hPres1 hf1 hok => ?_
        clear hf0'
        fsteps_straight
        cases ok
        · refine wp_jnz_f rfl ?_
          fsteps_straight; exact hJpinf out1 m1 hPres1 hf1
        · obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
          refine wp_jnz_t rfl ?_
          fsteps_straight
          refine wp_grp_ld_out_f64 5 out1.tmp_hi hf1 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_grp_ld_prob 5 ps.pLamPos hf1 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_grp_ld_lp j hf1 rfl (hlpL.symm ▸ hjp) ?_
          fsteps_straight
          refine head_wp_call rfl (hSubHi _ _ _ X fun sp hsp => ?_)
          fsteps_straight
          refine wp_grp_ld_out_f64 4 out1.tmp_lo hf1 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_grp_ld_prob 6 ps.pLamNeg hf1 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_grp_ld_ln j hf1 rfl (hlnL.symm ▸ hjp) ?_
          fsteps_straight
          refine head_wp_call rfl (hSubHi _ _ _ X fun sn hsn => ?_)
          fsteps_straight
          refine wp_join0_same_unit (fun _ => by fsteps_straight; exact hPinf out1 m1 hPres1 hf1)
            (fun Je hJe => ?_)
          fsteps_straight
          refine wp_jnz_split (fun hspFin => ?_) (fun _ => by fsteps_straight; exact hJe)
          fsteps_straight
          refine wp_jnz_split (fun hsnFin => ?_) (fun _ => by fsteps_straight; exact hJe)
          have hspF := f64IsFinite_of_expMask_bne hspFin
          have hsnF := f64IsFinite_of_expMask_bne hsnFin
          fsteps_straight
          refine wp_iv_max_pair (a := sp) (b := sn) (fun _ mx1 hmx1 => ?_) (fun Jm hJm => ?_)
          · fsteps_straight
            refine wp_iv_max_pair (a := 0#64) (b := mx1)
              (fun _ sj hsj => ?_) (fun Js hJs => ?_)
            · fsteps_straight
              refine wp_iv_max_pair (a := mHi) (b := sj)
                (fun _ mHi' hmHi' => ?_) (fun J3 hJ3 => ?_)
              · fsteps_straight
                have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjp⟩
                have hspLe := (hsp hspF).2.2
                have hsnLe := (hsn hsnF).2.2
                have h0Le : (0 : Rat) ≤ f64ValRat sj := by
                  have h := hsj.2.1; rwa [f64ValRat_zero] at h
                have hmHiGe : f64ValRat sj ≤ f64ValRat mHi' := hmHi'.2.2
                dsimp only [Arg.val] at hspLe hsnLe
                rw [getElem_eq_getD pb.lpWs 0#64 (hlpL.symm ▸ hjp) rfl, hCj.2.1] at hspLe
                rw [getElem_eq_getD pb.lnWs 0#64 (hlnL.symm ▸ hjp) rfl, hCj.2.2.2.1,
                  f64ValRat_neg] at hsnLe
                refine ih2 (mHi', j + 1#64, ()) m1
                  (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
                  ⟨by rw [hj1]; exact Nat.le_trans hjGe (Nat.le_succ _),
                   by rw [hj1]; exact hjLt, hmHi'.1, Rat.le_trans h0Le hmHiGe,
                   out1, hPres1, hf1, fun k hk1 hk2 => ?_⟩
                rw [hj1] at hk2
                by_cases hkj : k.val = j.toNat
                · have hkeq : k = ⟨j.toNat, hjp⟩ := Fin.ext hkj
                  rw [hkeq]
                  have hp1 : P.xtVec θ ⟨j.toNat, hjp⟩ - P.lamPos ⟨j.toNat, hjp⟩ ≤
                      f64ValRat sp := Rat.le_trans (r_sub_le hhiGe Rat.le_refl) hspLe
                  have hn1 : -P.xtVec θ ⟨j.toNat, hjp⟩ - P.lamNeg ⟨j.toNat, hjp⟩ ≤
                      f64ValRat sn :=
                    Rat.le_trans (r_sub_le (Rat.neg_le_neg hloLe) Rat.le_refl) hsnLe
                  exact ⟨Rat.le_trans hp1 (Rat.le_trans hmx1.2.1 (Rat.le_trans hsj.2.2 hmHiGe)),
                    Rat.le_trans hn1 (Rat.le_trans hmx1.2.2 (Rat.le_trans hsj.2.2 hmHiGe))⟩
                · have hprev := hmBd k hk1 (nat_lt_of_lt_succ_ne hk2 hkj)
                  dsimp only [θ] at hprev
                  exact ⟨Rat.le_trans hprev.1 hmHi'.2.1, Rat.le_trans hprev.2 hmHi'.2.1⟩
              · fsteps_straight
                refine wp_jnz_split (fun h => absurd h (not_gt_expMask_of_finite_u hmF))
                  (fun _ => ?_)
                fsteps_straight
                refine wp_jnz_split (fun h => absurd h (not_gt_expMask_of_finite_u hsj.1))
                  (fun _ => ?_)
                fsteps_straight
                refine fun ⟨Js, ⟨⟩⟩ ⟨hJs, _⟩ => ?_
                fsteps_straight
                refine wp_jnz_split (fun hgt => ?_) (fun hng => ?_)
                · fsteps_straight
                  exact hJs (mHi, ()) m1 (by
                    fsteps_straight
                    exact hJ3 mHi ⟨hmF, Rat.le_refl,
                      Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hmF hsj.1).mp hgt)⟩)
                · fsteps_straight
                  exact hJs (sj, ()) m1 (by
                    fsteps_straight
                    exact hJ3 sj ⟨hsj.1, f64_le_of_not_gt hmF hsj.1 hng, Rat.le_refl⟩)
            · fsteps_straight
              refine wp_jnz_split (fun h => absurd h (not_gt_expMask_of_finite_u f64IsFinite_zero))
                (fun _ => ?_)
              fsteps_straight
              refine wp_jnz_split (fun h => absurd h (not_gt_expMask_of_finite_u hmx1.1))
                (fun _ => ?_)
              fsteps_straight
              refine fun ⟨Jg, ⟨⟩⟩ ⟨hJg, _⟩ => ?_
              fsteps_straight
              refine wp_jnz_split (fun hgt => ?_) (fun hng => ?_)
              · fsteps_straight
                exact hJg (0#64, ()) m1 (by
                  fsteps_straight
                  exact hJs 0#64 ⟨f64IsFinite_zero, Rat.le_refl,
                    Rat.le_of_lt ((fcmpLeaf_eq_rat_gt f64IsFinite_zero hmx1.1).mp hgt)⟩)
              · fsteps_straight
                exact hJg (mx1, ()) m1 (by
                  fsteps_straight
                  exact hJs mx1 ⟨hmx1.1, f64_le_of_not_gt f64IsFinite_zero hmx1.1 hng, Rat.le_refl⟩)
          · fsteps_straight
            refine wp_jnz_split (fun h => absurd h (not_gt_expMask_of_finite_u hspF))
              (fun _ => ?_)
            fsteps_straight
            refine wp_jnz_split (fun h => absurd h (not_gt_expMask_of_finite_u hsnF))
              (fun _ => ?_)
            fsteps_straight
            refine fun ⟨Jg, ⟨⟩⟩ ⟨hJg, _⟩ => ?_
            fsteps_straight
            refine wp_jnz_split (fun hgt => ?_) (fun hng => ?_)
            · fsteps_straight
              exact hJg (sp, ()) m1 (by
                fsteps_straight
                exact hJm sp ⟨hspF, Rat.le_refl,
                  Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hspF hsnF).mp hgt)⟩)
            · fsteps_straight
              exact hJg (sn, ()) m1 (by
                fsteps_straight
                exact hJm sn ⟨hsnF, f64_le_of_not_gt hspF hsnF hng, Rat.le_refl⟩)
    · have hjEq := bv64_eq_of_le_not_ult hjLe hjGeB
      fsteps_straight
      refine head_wp_call rfl (hMulLo _ _ _ X fun twoGwLo hTwoGw => ?_)
      fsteps_straight
      refine wp_join0_same_unit (fun _ => by fsteps_straight; exact hPinf outL ml hPresL hfL)
        (fun Je hJe => ?_)
      fsteps_straight
      refine wp_jnz_split (fun h2Fin => ?_) (fun _ => by fsteps_straight; exact hJe)
      fsteps_straight
      refine wp_jnz_split (fun h2Gt => ?_) (fun _ => by fsteps_straight; exact hJe)
      have h2F := f64IsFinite_of_expMask_bne h2Fin
      have h2Pos : 0 < f64ValRat twoGwLo := (fcmpLeaf_gt_zero_iff h2F).mp h2Gt
      fsteps_straight
      refine head_wp_call rfl (hMulHi _ _ _ X fun sqHi hSq => ?_)
      fsteps_straight
      refine head_wp_call rfl (hDivHi _ _ _ X fun res hRes => ?_)
      fsteps_straight
      refine hQflat res outL ml hPresL hfL fun hresF => ?_
      have h2Le := (hTwoGw h2F).2.2
      dsimp only [Arg.val] at h2Le
      rw [f64ValRat_two', hgwV] at h2Le
      obtain ⟨hsqF, _, _, hdivLe⟩ := hRes hresF
      have hsqLe := (hSq hsqF).2.2
      dsimp only [Arg.val] at hsqLe hdivLe
      have hdiv1 : ratSq (f64ValRat mHi) / f64ValRat twoGwLo ≤
          f64ValRat sqHi / f64ValRat twoGwLo :=
        rat_div_le_div_of_nonneg_right (by unfold ratSq; exact hsqLe) h2Pos
      exact elitist_pure_blockConj P gF (P.xtVec θ) hKindEl hgwPos hmNN
        (fun k hk1 hk2 => hmBd k (hg0Eq.symm ▸ hk1) (hjEq.symm ▸ hg1Eq.symm ▸ hk2))
        h2Pos h2Le (Rat.le_trans hdiv1 hdivLe)

private theorem case3_gen_elitist_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64)
    (hbetaLen : betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindEl : P.gKind gF = .elitist)
    (hgwV : f64ValRat gw = P.gWeight gF) (hgwPos : 0 < P.gWeight gF)
    (hNormCtx : NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : ∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      (f64IsFinite r = true →
        P.BlockConjBound gF (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)))
          (f64ValRat r)) →
      Q (r, ()) ml)
    (hPinf : ∀ (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      Q (ivPInfBits, ()) ml) :
    wp Γ Q X
      (case3GenElitistSub probPtr betaPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi)
      mem := by
  dsimp only [case3GenElitistSub]
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : g1.toNat ≤ P.p := hg1Eq.symm ▸ P.g1_le_p gF
  refine wp_loop_inv_same (ts := [f64, i64])
    (fun (_, j, ()) => j.toNat ≤ g1.toNat)
    (fun (_, j, ()) => g1.toNat - j.toNat)
    (fun J3a hJ3a => ?_) (fun J3a (sg, j, ()) hj3aLe ih3a => ?_)
  · fsteps_straight; exact hJ3a (0#64, g0, ()) hg01
  · fsteps_straight
    refine wp_jnz_split (fun hjLtB => ?_) (fun _ => ?_)
    · have hjLt : j.toNat < g1.toNat := decide_eq_true_iff.mp hjLtB
      have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
      have hj1 := bv64_add1_lt_dim hjp hpM
      fsteps_straight
      refine wp_grp_ld_beta j hbetaNe hf0 rfl (hbetaLen.symm ▸ hjp) ?_
      fsteps_straight
      exact ih3a (_, j + 1#64, ()) (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
        (by dsimp only; rw [hj1]; exact hjLt)
    · fsteps_straight
      refine wp_jnz_split (fun _ => ?_)
        (fun _ => by fsteps_straight; exact hPinf out0 mem hPres0 hf0)
      fsteps_straight
      refine wp_loop_inv_mu (ts := [i64, f64, f64])
        (fun (j, uMax, h2Hi, ()) ml =>
          g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
          f64IsFinite uMax = true ∧ 0 ≤ f64ValRat uMax ∧
          ∃ outL, OutPres out0 outL ∧
            GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
            (f64IsFinite h2Hi = true →
              ∃ u c : RVec P.p,
                (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
                  (u k).abs ≤ f64ValRat uMax) ∧
                (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
                  ∀ z, loSat (P.lo k) z → hiSat (P.hi k) z →
                    (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
                rangeSum g0.toNat j.toNat c ≤ f64ValRat h2Hi))
        (fun (j, _, _, ()) => g1.toNat - j.toNat)
        (fun J3b hJ3b => ?_)
        (fun J3b (j, uMax, h2Hi, ()) ml hinv3b ih3b => ?_)
      · fsteps_straight
        refine hJ3b (g0, 0#64, 0#64, ()) mem ⟨Nat.le_refl _, hg01, f64IsFinite_zero,
          by rw [f64ValRat_zero]; decide, out0, hPres0, hf0,
          fun _ => ⟨fun _ => 0, fun _ => 0,
            fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1),
            fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1), ?_⟩⟩
        rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
      · clear hf0
        rcases hinv3b with ⟨hjGe, hjLe, huF, huNN, outL, hPresL, hfL, hInv3⟩
        fsteps_straight
        refine wp_jnz_split (fun hjLtB => ?_) (fun hjGeB => ?_)
        · have hjLt : j.toNat < g1.toNat := decide_eq_true_iff.mp hjLtB
          have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
          have hj1 := bv64_add1_lt_dim hjp hpM
          fsteps_straight
          refine wp_group_unit fun J hJ => ?_
          have hJpinf : ∀ outP mP, OutPres out0 outP →
              GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outP R mP →
              J () mP := fun outP mP hP hfP => by
            apply hJ mP; fsteps_straight; exact hPinf outP mP hP hfP
          clear hJ
          fsteps_straight
          refine wp_grp_ld_prob 3 ps.pX hfL rfl (by decide) rfl ?_
          fsteps_straight
          refine iv_dot_and_norm_grp_wp hDotNorm rfl hPresL hfL hVal hjp hthetaL
            fun ok0 out0' m0' hPres0' hf0' hok0 => ?_
          clear hfL
          fsteps_straight
          cases ok0
          · refine wp_jnz_f rfl ?_
            fsteps_straight; exact hJpinf out0' m0' hPres0' hf0'
          · obtain ⟨_, _, _, hS, hX⟩ := hok0 rfl
            refine wp_jnz_t rfl ?_
            fsteps_straight
            refine iv_norm_enclose_grp_wp hEncPair hjp rfl hPres0' hf0' hNormCtx hS hX
              fun ok out1 m1 hPres1 hf1 hok => ?_
            clear hf0'
            fsteps_straight
            cases ok
            · refine wp_jnz_f rfl ?_
              fsteps_straight; exact hJpinf out1 m1 hPres1 hf1
            · obtain ⟨_, _, hloLe, hhiGe⟩ := hok rfl
              refine wp_jnz_t rfl ?_
              fsteps_straight
              refine wp_grp_ld_out_f64 4 out1.tmp_lo hf1 rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_grp_ld_out_f64 5 out1.tmp_hi hf1 rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_join_same_uncond (ts := [f64])
                (fun _ ⟨uj, ⟨⟩⟩ => ?_) (fun Juj hJuj => ?_)
              · fsteps_straight
                refine wp_join_same (ts := [f64]) (fun xs => IvMaxCondAbs uMax uj xs.1)
                  (fun _ ⟨uMax', ⟨⟩⟩ huMax' => ?_) (fun Jm hJm => ?_)
                · fsteps_straight
                  refine head_wp_call rfl (hSubLo _ _ _ X fun wLo hwLo => ?_)
                  fsteps_straight
                  refine head_wp_call rfl (hSubHi _ _ _ X fun wHi hwHi => ?_)
                  fsteps_straight
                  refine coord_conj_grp_wp hCoord rfl hf1 hVal hjp fun cj hcj => ?_
                  fsteps_straight
                  refine wp_jnz_split (fun hcjFin => ?_)
                    (fun _ => by fsteps_straight; exact hPinf out1 m1 hPres1 hf1)
                  fsteps_straight
                  refine head_wp_call rfl (hAddHi _ _ _ X fun h2Hi' hAdd => ?_)
                  fsteps_straight
                  have hcjF := f64IsFinite_of_expMask_bne hcjFin
                  obtain ⟨hwLoF, hwHiF, hcjBd⟩ := hcj hcjF
                  obtain ⟨_, hujF, hwLoLe⟩ := hwLo hwLoF
                  obtain ⟨_, _, hwHiGe⟩ := hwHi hwHiF
                  obtain ⟨huF', huLe, hujBd⟩ := huMax' hujF
                  refine ih3b (j + 1#64, uMax', h2Hi', ()) m1
                    (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
                    ⟨by rw [hj1]; exact Nat.le_trans hjGe (Nat.le_succ _),
                     by rw [hj1]; exact hjLt, huF', Rat.le_trans huNN huLe,
                     out1, hPres1, hf1, ?_⟩
                  rw [hj1]
                  exact elitist_gen_step hjGe hjp huLe hujBd hInv3
                    (fun z hlo hhi =>
                      hcjBd (P.xtVec θ ⟨j.toNat, hjp⟩ - f64ValRat uj) z
                        (rat_sub_bracket_lo hwLoLe hloLe)
                        (rat_sub_bracket_hi hwHiGe hhiGe) hlo hhi) hAdd
                · fsteps_straight
                  refine wp_jnz_split (fun h => absurd h (not_gt_expMask_of_finite_u huF))
                    (fun _ => ?_)
                  fsteps_straight
                  refine wp_jnz_split (fun hnan => ?_) (fun _ => ?_)
                  · fsteps_straight
                    refine hJm _ fun hujF => ?_
                    have habsF : f64IsFinite (uj &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
                      rwa [f64IsFinite_fabs]
                    exact absurd hnan (not_gt_expMask_of_finite_u habsF)
                  · fsteps_straight
                    refine fun ⟨Jg, ⟨⟩⟩ ⟨hJg, _⟩ => ?_
                    fsteps_straight
                    refine wp_jnz_split (fun hgt => ?_) (fun hng => ?_)
                    · fsteps_straight
                      refine hJg (uMax, ()) m1 (by
                        fsteps_straight
                        refine hJm _ fun hujF => ?_
                        have habsF : f64IsFinite (uj &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
                          rwa [f64IsFinite_fabs]
                        have hgt' := (fcmpLeaf_eq_rat_gt huF habsF).mp hgt
                        rw [f64ValRat_fabs] at hgt'
                        exact ⟨huF, Rat.le_refl, Rat.le_of_lt hgt'⟩)
                    · fsteps_straight
                      refine hJg (uj &&& 0x7FFFFFFFFFFFFFFF#64, ()) m1 (by
                        fsteps_straight
                        refine hJm _ fun hujF => ?_
                        have habsF : f64IsFinite (uj &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
                          rwa [f64IsFinite_fabs]
                        have hle := f64_le_of_not_gt huF habsF hng
                        rw [f64ValRat_fabs] at hle ⊢
                        exact ⟨habsF, hle, Rat.le_refl⟩)
              · fsteps_straight
                refine wp_grp_ld_beta j hbetaNe hf1 rfl (hbetaLen.symm ▸ hjp) ?_
                fsteps_straight
                refine wp_jnz_split (fun _ => by fsteps_straight; exact hJuj _) (fun _ => ?_)
                fsteps_straight
                refine wp_join_same_uncond (ts := [f64])
                  (fun _ _ => by fsteps_straight; exact hJuj _) (fun Js hJs => ?_)
                fsteps_straight
                refine wp_grp_ld_beta j hbetaNe hf1 rfl (hbetaLen.symm ▸ hjp) ?_
                fsteps_straight
                refine wp_jnz_split (fun _ => by fsteps_straight; exact hJs _) (fun _ => ?_)
                fsteps_straight
                refine wp_join_same_uncond (ts := [f64])
                  (fun _ _ => by fsteps_straight; exact hJs _) (fun Jc hJc => ?_)
                refine wp_join0_same_unit (fun _ => by fsteps_straight; exact hJc _)
                  (fun Jn hJn => ?_)
                fsteps_straight
                refine wp_jnz_split (fun _ => by fsteps_straight; exact hJn) (fun _ => ?_)
                fsteps_straight
                refine wp_jnz_split (fun _ => by fsteps_straight; exact hJn) (fun _ => ?_)
                fsteps_straight
                refine wp_jnz_split (fun _ => by fsteps_straight; exact hJn) (fun _ => ?_)
                fsteps_straight
                refine wp_jnz_split (fun _ => by fsteps_straight; exact hJc _) (fun _ => ?_)
                fsteps_straight
                refine wp_jnz_split (fun _ => by fsteps_straight; exact hJc _)
                  (fun _ => by fsteps_straight; exact hJc _)
        · have hjEq := bv64_eq_of_le_not_ult hjLe hjGeB
          fsteps_straight
          refine head_wp_call rfl (hMulLo _ _ _ X fun twoGwLo hTwoGw => ?_)
          fsteps_straight
          refine wp_join0_same_unit (fun _ => by fsteps_straight; exact hPinf outL ml hPresL hfL)
            (fun Je hJe => ?_)
          fsteps_straight
          refine wp_jnz_split (fun h2Fin => ?_) (fun _ => by fsteps_straight; exact hJe)
          fsteps_straight
          refine wp_jnz_split (fun h2Gt => ?_) (fun _ => by fsteps_straight; exact hJe)
          have h2F := f64IsFinite_of_expMask_bne h2Fin
          have h2Pos : 0 < f64ValRat twoGwLo := (fcmpLeaf_gt_zero_iff h2F).mp h2Gt
          fsteps_straight
          refine head_wp_call rfl (hMulHi _ _ _ X fun sqHi hSq => ?_)
          fsteps_straight
          refine head_wp_call rfl (hDivHi _ _ _ X fun h1Hi hH1 => ?_)
          fsteps_straight
          refine head_wp_call rfl (hAddHi _ _ _ X fun res hRes => ?_)
          fsteps_straight
          refine hQflat res outL ml hPresL hfL fun hresF => ?_
          have h2Le := (hTwoGw h2F).2.2
          dsimp only [Arg.val] at h2Le
          rw [f64ValRat_two', hgwV] at h2Le
          obtain ⟨hh1F, hh2F, hresLe⟩ := hRes hresF
          obtain ⟨hsqF, _, _, hdivLe⟩ := hH1 hh1F
          have hsqLe := (hSq hsqF).2.2
          dsimp only [Arg.val] at hsqLe hdivLe hresLe
          obtain ⟨u, c, hu, hc, hsum⟩ := hInv3 hh2F
          rw [hg0Eq, hjEq, hg1Eq] at hsum
          have hdiv1 : ratSq (f64ValRat uMax) / f64ValRat twoGwLo ≤
              f64ValRat sqHi / f64ValRat twoGwLo :=
            rat_div_le_div_of_nonneg_right (by unfold ratSq; exact hsqLe) h2Pos
          exact elitist_general_blockConj P gF (P.xtVec θ) u c hKindEl hgwPos huNN
            (fun k hk1 hk2 => hu k (hg0Eq.symm ▸ hk1) (hjEq.symm ▸ hg1Eq.symm ▸ hk2))
            (fun k hk1 hk2 => hc k (hg0Eq.symm ▸ hk1) (hjEq.symm ▸ hg1Eq.symm ▸ hk2))
            h2Pos h2Le (Rat.le_trans hdiv1 hdivLe) hsum hresLe

public theorem case2_3_elitist_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi : BitVec 64} {isPure : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {gF : Fin P.effNg}
    {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPSpec)
    (hVal : ValidatedProb ps pb P)
    (hbetaL : betaPtr ≠ 0#64 → betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindEl : P.gKind gF = .elitist)
    (hgwV : f64ValRat gw = P.gWeight gF) (hgwPos : 0 < P.gWeight gF)
    (hNormCtx : NormDotCtx P.n (fun i => f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQflat : ∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      (f64IsFinite r = true →
        P.BlockConjBound gF (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)))
          (f64ValRat r)) →
      Q (r, ()) ml)
    (hPinf : ∀ (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      Q (ivPInfBits, ()) ml) :
    wp Γ Q X
      (case23ElitistSub probPtr betaPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi isPure)
      mem := by
  dsimp only [case23ElitistSub]
  refine wp_join0_same_unit (fun _ => ?_) (fun J hJ => ?_)
  · exact case2_pure_elitist_wp hSubHi hMulLo hMulHi hDivHi hDotNorm hEncPair hVal
      hthetaL hg0Eq hg1Eq hKindEl hgwV hgwPos hNormCtx hPres0 hf0 hQflat hPinf
  · fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hJ) (fun _ => ?_)
    fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hJ) (fun hbetaF => ?_)
    have hbetaNe : betaPtr ≠ 0#64 := beq_eq_false_iff_ne.mp hbetaF
    exact case3_gen_elitist_wp hAddHi hSubLo hSubHi hMulLo hMulHi hDivHi hDotNorm hEncPair
      hCoord hVal hbetaNe (hbetaL hbetaNe) hthetaL hg0Eq hg1Eq hKindEl hgwV hgwPos hNormCtx
      hPres0 hf0 hQflat hPinf

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
