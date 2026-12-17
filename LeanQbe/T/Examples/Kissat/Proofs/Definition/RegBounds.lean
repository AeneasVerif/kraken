/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Shared Pure `Nat` & Scratch-Region Bounds Lemmas (`Proofs.Definition.RegBounds`)

Zero-import pure `Nat` arithmetic and `4224 + k * mv` scratch-buffer region bounds shared across
`Kissat/Proofs/Definition/{Fa1Basic, Fa1AnalyzeHelpers, Fa1AnalyzePost, Fa1PropHelpers,
Fa2CorePhases, FcShrinkHelpers, FcShrinkShuffle, kissat_def_kitten_analyze,
kissat_def_kitten_analyze_clause, kissat_def_kitten_assign}` (`<= std3`, `0` tactic imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

/-! ## 1. Pure `Nat` Micro-Kit -/

public theorem n_eq_of_lt_succ {a b : Nat} (h1 : a < b + 1) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h2)

public theorem n_lt_of_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2

public theorem n_div2_lt {l n : Nat} (h : l < 2 * n) : l / 2 < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm 2 n ▸ h)

public theorem n_mul2_le {a b : Nat} (h : a ≤ b) : 2 * a ≤ 2 * b :=
  Nat.mul_le_mul_left 2 h

public theorem n_2lt8 {w nc mv : Nat} (hw : w < 2 * nc) (hnc : nc ≤ 4 * mv) : w < 8 * mv := by
  have h := Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_left 2 hnc)
  rwa [← Nat.mul_assoc] at h

public theorem n_le_u32 {a len : Nat} (ha : a ≤ len) (hl : len < 2 ^ 30) : a < 2 ^ 32 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt ha hl) (by decide)

public theorem n_lt_u32 {a len : Nat} (ha : a < len) (hl : len < 2 ^ 30) : a < 2 ^ 32 :=
  n_le_u32 (Nat.le_of_lt ha) hl

public theorem n_ne_lt_d {a b c : Nat} (h : a < b) (hd : decide (b ≤ c) = true) : a ≠ c :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h (of_decide_eq_true hd))

public theorem n_ne_gt_d {a b c : Nat} (h : b ≤ c) (hd : decide (a < b) = true) : c ≠ a :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (of_decide_eq_true hd) h)

public theorem n_mul_u32 (c : Nat) {mv : Nat} (hmv : mv ≤ 8192)
    (hc : decide (c * 8192 < 2 ^ 32) = true) : c * mv < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c hmv) (of_decide_eq_true hc)

public theorem n_succ_lt_u32 (c : Nat) {a mv : Nat} (ha : a < c * mv) (hmv : mv ≤ 8192)
    (hc : decide (c * 8192 < 2 ^ 32) = true) : a + 1 < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left c hmv)))
    (of_decide_eq_true hc)

public theorem n_xor1_mod2 (l : Nat) : (l ^^^ 1) % 2 = 1 - l % 2 := by
  have ht : (l ^^^ 1).testBit 0 = !(l.testBit 0) := by
    rw [Nat.testBit_xor, show (1 : Nat).testBit 0 = true from rfl, Bool.xor_true]
  rw [Nat.testBit_zero, Nat.testBit_zero] at ht
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (l ^^^ 1) with h' | h' <;>
    simp [h, h'] at ht ⊢

public theorem n_eq_or_xor1 {a b : Nat} (h : a / 2 = b / 2) : a = b ∨ a = b ^^^ 1 := by
  have hdiv : (b ^^^ 1) / 2 = b / 2 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [show (2 : Nat) = 2 ^ 1 from rfl, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
      Nat.testBit_xor]
    have h1 : (1 : Nat).testBit (i + 1) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 1 i)))]
      rfl
    rw [h1, Bool.xor_false]
  have hmod := n_xor1_mod2 b
  have ha := (Nat.div_add_mod a 2).symm
  have hb := (Nat.div_add_mod b 2).symm
  have hx := (Nat.div_add_mod (b ^^^ 1) 2).symm
  rcases Nat.mod_two_eq_zero_or_one a with hma | hma <;>
    rcases Nat.mod_two_eq_zero_or_one b with hmb | hmb
  · exact Or.inl (by rw [ha, hb, h, hma, hmb])
  · exact Or.inr (by rw [ha, hx, hdiv, h, hma, hmod, hmb])
  · exact Or.inr (by rw [ha, hx, hdiv, h, hma, hmod, hmb])
  · exact Or.inl (by rw [ha, hb, h, hma, hmb])

/-! ## 2. Scratch-Buffer `4224 + k * mv` Region Bounds -/

public theorem k_mul1 {a b : Nat} (h : a < b) : a < 1 * b :=
  (Nat.one_mul b).symm ▸ h

public theorem k_ge4224 {a b : Nat} : 4224 ≤ 4224 + a + b :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

public theorem k_hdr_lt {i mv acap len : Nat} (hfit : 4224 + 47 * mv + acap ≤ len)
    (hi : decide (i < 4224) = true) : i < len :=
  Nat.lt_of_lt_of_le (of_decide_eq_true hi)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hfit))

public theorem k_hdr_lt0 {i mv len : Nat} (hb : 4224 + 47 * mv ≤ len)
    (hi : decide (i < 4224) = true) : i < len :=
  Nat.lt_of_lt_of_le (of_decide_eq_true hi) (Nat.le_trans (Nat.le_add_right _ _) hb)

public theorem k_hdr_lt_kbase {i a : Nat} (hi : i < 4224) : i < 4224 + a :=
  Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)

public theorem k_hdr_lt_reg {i a b : Nat} (hi : i < 4224) : i < 4224 + a + b :=
  Nat.lt_of_lt_of_le hi k_ge4224

public theorem k_hdr_ne_reg {i a b : Nat} (hi : i < 4224) : i ≠ 4224 + a + b :=
  Nat.ne_of_lt (k_hdr_lt_reg hi)

public theorem k_hdr_ne_reg_d {i a b : Nat} (hi : decide (i < 4224) = true) :
    i ≠ 4224 + a + b :=
  k_hdr_ne_reg (of_decide_eq_true hi)

public theorem k_hdr_ne_add {i a b : Nat} (hi : decide (i < 4224) = true) :
    4224 + a + b ≠ i :=
  (k_hdr_ne_reg_d hi).symm

public theorem k_base_le_base (k1 k2 : Nat) {mv : Nat} (hk : decide (k1 ≤ k2) = true) :
    4224 + k1 * mv ≤ 4224 + k2 * mv :=
  Nat.add_le_add_left (Nat.mul_le_mul_right mv (of_decide_eq_true hk)) 4224

public theorem k_reg_ge_base (k1 k2 : Nat) {mv x : Nat} (hk : decide (k1 ≤ k2) = true) :
    4224 + k1 * mv ≤ 4224 + k2 * mv + x :=
  Nat.le_trans (k_base_le_base k1 k2 hk) (Nat.le_add_right _ _)

public theorem k_reg_lt_base (k1 c1 k2 : Nat) {mv x : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x < 4224 + k2 * mv := by
  have h1 : (k1 + c1) * mv ≤ k2 * mv := Nat.mul_le_mul_right mv (of_decide_eq_true hk)
  rw [Nat.add_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _)
    (Nat.add_assoc 4224 (k1 * mv) (c1 * mv) ▸ Nat.add_le_add_left h1 4224)

public theorem k_reg_lt_reg (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x < 4224 + k2 * mv + y :=
  Nat.lt_of_lt_of_le (k_reg_lt_base k1 c1 k2 hx hk) (Nat.le_add_right _ _)

public theorem k_reg_lt_len (k c : Nat) {mv x acap len : Nat} (hx : x < c * mv)
    (hfit : 4224 + 47 * mv + acap ≤ len) (hk : decide (k + c ≤ 47) = true) :
    4224 + k * mv + x < len :=
  Nat.lt_of_lt_of_le (k_reg_lt_reg k c 47 hx hk) hfit

public theorem k_reg_lt_len0 (k c : Nat) {mv x len : Nat} (hx : x < c * mv)
    (hb : 4224 + 47 * mv ≤ len) (hk : decide (k + c ≤ 47) = true) :
    4224 + k * mv + x < len :=
  Nat.lt_of_lt_of_le (k_reg_lt_base k c 47 hx hk) hb

public theorem k_ar_lt_len {mv x acap len : Nat} (hx : x < acap)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + 47 * mv + x < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) hfit

public theorem k_ar2_lt_len {mv x y acap len : Nat} (hxy : x + y < acap)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + 47 * mv + x + y < len :=
  Nat.add_assoc (4224 + 47 * mv) x y ▸ k_ar_lt_len hxy hfit

public theorem k_ar3_lt_len {mv x y z acap len : Nat} (hxyz : x + y + z < acap)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + 47 * mv + x + y + z < len := by
  rw [Nat.add_assoc (4224 + 47 * mv) x y, Nat.add_assoc (4224 + 47 * mv) (x + y) z]
  exact k_ar_lt_len hxyz hfit

public theorem k_reg_ne_lo (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x ≠ 4224 + k2 * mv + y :=
  Nat.ne_of_lt (k_reg_lt_reg k1 c1 k2 hx hk)

public theorem k_reg_ne_hi (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k2 * mv + y ≠ 4224 + k1 * mv + x :=
  (k_reg_ne_lo k1 c1 k2 hx hk).symm

public theorem k_reg_ne_ar1 (k1 c1 : Nat) {mv x y z : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ 47) = true) : 4224 + k1 * mv + x ≠ 4224 + 47 * mv + y + z :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_reg_lt_reg k1 c1 47 hx hk) (Nat.le_add_right _ _))

public theorem k_reg0_lt_base (k2 : Nat) {mv x : Nat} (hx : x < mv)
    (hk : decide (1 ≤ k2) = true) : 4224 + x < 4224 + k2 * mv := by
  have h1 := k_reg_lt_base 0 1 k2 (k_mul1 hx) hk
  rwa [Nat.zero_mul, Nat.add_zero] at h1

public theorem k_reg1_lt_base (k2 : Nat) {mv x : Nat} (hx : x < mv)
    (hk : decide (2 ≤ k2) = true) : 4224 + mv + x < 4224 + k2 * mv := by
  have h1 := k_reg_lt_base 1 1 k2 (k_mul1 hx) hk
  rwa [Nat.one_mul] at h1

public theorem k_reg0_lt_reg (k2 : Nat) {mv x y : Nat} (hx : x < mv)
    (hk : decide (1 ≤ k2) = true) : 4224 + x < 4224 + k2 * mv + y :=
  Nat.lt_of_lt_of_le (k_reg0_lt_base k2 hx hk) (Nat.le_add_right _ _)

public theorem k_reg1_lt_reg (k2 : Nat) {mv x y : Nat} (hx : x < mv)
    (hk : decide (2 ≤ k2) = true) : 4224 + mv + x < 4224 + k2 * mv + y :=
  Nat.lt_of_lt_of_le (k_reg1_lt_base k2 hx hk) (Nat.le_add_right _ _)

public theorem k_reg_same_ne {a x y : Nat} (h : x ≠ y) : a + x ≠ a + y :=
  fun heq => h (Nat.add_left_cancel heq)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
