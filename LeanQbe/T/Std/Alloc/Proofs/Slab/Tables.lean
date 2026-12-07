/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Src.Slab
public import LeanQbe.T.Std.Alloc.Spec.Slab
import LeanQbe.T.Std.Alloc.Proofs.Lib.Bitmap256
import LeanQbe.T.Std.Alloc.Proofs.Lib.Dyadic
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.C0Step

/-!
# WP Soundness Proofs for Pure Slab Tables & Bit Helpers (`Proofs/Slab/Tables.lean`)

Verifies all 8 pure (`0`-memory-access) Phase 1b helpers (`framecalc.check true`, `<= std3`):
1. `c0_size_to_class_wp`
2. `c0_slab_stride_wp`
3. `c0_slab_count_wp`
4. `c0_slab_recip_wp`
5. `c0_slab_init_word_wp`
6. `c0_bm_first_bit_wp`
7. `c0_bm_bit_mask_wp`
8. `c0_pages_to_order_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Alloc.Proofs.Slab

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem bv32_eq_cases23 {x : BitVec 32} (h : x.toNat < 23) :
    x = 0#32 ∨ x = 1#32 ∨ x = 2#32 ∨ x = 3#32 ∨ x = 4#32 ∨ x = 5#32 ∨
    x = 6#32 ∨ x = 7#32 ∨ x = 8#32 ∨ x = 9#32 ∨ x = 10#32 ∨ x = 11#32 ∨
    x = 12#32 ∨ x = 13#32 ∨ x = 14#32 ∨ x = 15#32 ∨ x = 16#32 ∨ x = 17#32 ∨
    x = 18#32 ∨ x = 19#32 ∨ x = 20#32 ∨ x = 21#32 ∨ x = 22#32 := by
  have hall : ∀ n : Nat, n < 23 → ∀ y : BitVec 32, y.toNat = n →
      y = 0#32 ∨ y = 1#32 ∨ y = 2#32 ∨ y = 3#32 ∨ y = 4#32 ∨ y = 5#32 ∨
      y = 6#32 ∨ y = 7#32 ∨ y = 8#32 ∨ y = 9#32 ∨ y = 10#32 ∨ y = 11#32 ∨
      y = 12#32 ∨ y = 13#32 ∨ y = 14#32 ∨ y = 15#32 ∨ y = 16#32 ∨ y = 17#32 ∨
      y = 18#32 ∨ y = 19#32 ∨ y = 20#32 ∨ y = 21#32 ∨ y = 22#32 := by
    intro n hn y hy
    match n with
    | 0 => exact Or.inl (BitVec.eq_of_toNat_eq hy)
    | 1 => exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq hy))
    | 2 => exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hy)))
    | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hy))))
    | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hy)))))
    | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hy))))))
    | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (BitVec.eq_of_toNat_eq hy)))))))
    | 7 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (BitVec.eq_of_toNat_eq hy))))))))
    | 8 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (BitVec.eq_of_toNat_eq hy)))))))))
    | 9 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (BitVec.eq_of_toNat_eq hy))))))))))
    | 10 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (BitVec.eq_of_toNat_eq hy)))))))))))
    | 11 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hy))))))))))))
    | 12 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hy)))))))))))))
    | 13 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hy))))))))))))))
    | 14 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hy)))))))))))))))
    | 15 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hy))))))))))))))))
    | 16 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (BitVec.eq_of_toNat_eq hy)))))))))))))))))
    | 17 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (BitVec.eq_of_toNat_eq hy))))))))))))))))))
    | 18 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (BitVec.eq_of_toNat_eq hy)))))))))))))))))))
    | 19 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (BitVec.eq_of_toNat_eq hy))))))))))))))))))))
    | 20 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (BitVec.eq_of_toNat_eq hy)))))))))))))))))))))
    | 21 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (BitVec.eq_of_toNat_eq hy))))))))))))))))))))))
    | 22 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (BitVec.eq_of_toNat_eq hy))))))))))))))))))))))
    | _ + 23 => omega
  exact hall x.toNat h x rfl

private theorem bv32_ge23_slabStride {sc : BitVec 32} (h : 23 ≤ sc.toNat) :
    slabStride sc.toNat = 16 := by
  unfold slabStride; split <;> first | rfl | omega

private theorem bv32_ge23_slabCount {sc : BitVec 32} (h : 23 ≤ sc.toNat) :
    slabCount sc.toNat = 0 := by
  unfold slabCount; split <;> first | rfl | omega

private theorem bv32_ge23_slabRecip {sc : BitVec 32} (h : 23 ≤ sc.toNat) :
    slabRecip sc.toNat = 0 := by
  unfold slabRecip; split <;> first | rfl | omega

private theorem bv32_rev_rev (x : BitVec 32) : x.reverse.reverse = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_reverse, BitVec.getMsbD, hi, decide_true, Bool.true_and]
  rw [show 32 - 1 - i = 31 - i by omega, decide_eq_true (by omega), Bool.true_and,
    show 32 - 1 - (31 - i) = i by omega]

private theorem bv32_clz_upper_pow {x : BitVec 32} (hne : x ≠ 0#32) :
    x.clz.toNat ≤ 31 ∧ x.toNat < 1 <<< (32 - x.clz.toNat) := by
  have ⟨hle, _⟩ := bv32_clz_pow_le hne
  refine ⟨hle, ?_⟩
  rw [shiftLeft_one_eq_pow]
  have hzero_hi : ∀ j, 32 - x.clz.toNat ≤ j → j < 32 → x.getLsbD j = false := by
    intro j hj1 hj2
    have hlt_clz : 31 - j < x.reverse.ctz.toNat := by
      rw [BitVec.ctz_eq_reverse_clz, bv32_rev_rev]; omega
    have hf := BitVec.getLsbD_false_of_lt_ctz hlt_clz
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD, decide_eq_true (by omega), Bool.true_and] at hf
    have hidx : 32 - 1 - (31 - j) = j := by omega
    rwa [hidx] at hf
  have hlt_pow : ∀ (k : Nat), k ≤ 32 → (∀ j, k ≤ j → j < 32 → x.getLsbD j = false) →
      x.toNat < 2 ^ k := by
    intro k hk hall
    have hdiv0 : x.toNat / 2 ^ k = 0 := by
      apply Nat.eq_of_testBit_eq; intro b
      rw [Nat.zero_testBit, Nat.testBit_div_two_pow, Nat.add_comm]
      by_cases hkb : k + b < 32
      · have h0 := hall (k + b) (by omega) hkb
        rwa [BitVec.getLsbD_eq_getElem hkb, BitVec.getElem_eq_testBit_toNat] at h0
      · apply Nat.testBit_lt_two_pow
        have h1 : 2 ^ 32 ≤ 2 ^ (k + b) := Nat.pow_le_pow_right (by decide) (by omega)
        have := x.isLt; omega
    have hdm := Nat.div_add_mod' x.toNat (2 ^ k)
    rw [hdiv0, Nat.zero_mul, Nat.zero_add] at hdm
    have hmod := Nat.mod_lt x.toNat (Nat.two_pow_pos k)
    omega
  exact hlt_pow (32 - x.clz.toNat) (by omega) hzero_hi

private theorem bv32_clz_pos_of_lt_2_31 {n : Nat} (hlo : 1 ≤ n) (hhi : n < 2 ^ 31) :
    1 ≤ (BitVec.ofNat 32 n).clz.toNat := by
  have hne : BitVec.ofNat 32 n ≠ 0#32 := by
    intro hz; have h1 := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; simp at h1; omega
  have hrev_ne : (BitVec.ofNat 32 n).reverse ≠ 0#32 := by
    intro hz; apply hne
    have h1 := congrArg BitVec.reverse hz
    have h0 : (0#32 : BitVec 32).reverse = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_reverse, BitVec.getMsbD]
    rwa [bv32_rev_rev, h0] at h1
  have hmsb : (BitVec.ofNat 32 n).getLsbD 31 = false := by
    rw [BitVec.getLsbD_ofNat, decide_eq_true (by decide), Bool.true_and]
    exact Nat.testBit_lt_two_pow (by omega)
  exact Classical.byContradiction fun h0 => by
    have hcz0 : (BitVec.ofNat 32 n).clz.toNat = 0 := by omega
    have hctz0 : (BitVec.ofNat 32 n).reverse.ctz.toNat = 0 := by
      rw [BitVec.ctz_eq_reverse_clz, bv32_rev_rev]; exact hcz0
    have ht := BitVec.getLsbD_true_ctz_of_ne_zero hrev_ne
    rw [hctz0, BitVec.getLsbD_reverse, BitVec.getMsbD] at ht
    simp only [show (0 : Nat) < 32 by decide, decide_true, Bool.true_and,
      show 32 - 1 - 0 = 31 by decide] at ht
    rw [hmsb] at ht; cases ht

public section

/-- Canonical `Γ`-parametric WP soundness proof for `c0_size_to_class`. -/
theorem c0_size_to_class_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_size_to_class.as) (m : Mem 64)
      (Q : Post c0_size_to_class.rs) (X : XPost),
    c0SizeToClassSpec xs m Q X → Func.wp Γ c0_size_to_class.body xs m Q X := by
  dsimp [c0_size_to_class]
  rintro ⟨sz, ⟨⟩⟩ m Q X hQ
  unfold Func.wp c0_size_to_class_body
  by_cases h16 : sz.toNat ≤ 16
  · sym =>
      fsteps
      · tactic => unfold slabSizeToClass; simp [h16]
      · tactic => unfold Spec.numClasses; decide
  · by_cases h128 : sz.toNat ≤ 128
    · have hsub : (sz - 1#64).toNat = sz.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; rfl
      have hshr : ((sz - 1#64) >>> 4).toNat = (sz.toNat - 1) >>> 4 := by
        rw [BitVec.toNat_ushiftRight, hsub, Nat.shiftRight_eq_div_pow]
      have hlt8 : (sz.toNat - 1) >>> 4 < 8 := by rw [Nat.shiftRight_eq_div_pow]; omega
      sym =>
        fsteps
        · tactic =>
            unfold slabSizeToClass; simp only [h16, h128, ↓reduceIte]
            rw [BitVec.toNat_setWidth]
            change ((sz - 1#64) >>> 4).toNat % 2 ^ 32 = (sz.toNat - 1) >>> 4
            rw [hshr, Nat.mod_eq_of_lt (by omega)]
        · tactic =>
            rw [BitVec.toNat_setWidth]
            change ((sz - 1#64) >>> 4).toNat % 2 ^ 32 < Spec.numClasses
            rw [hshr, Nat.mod_eq_of_lt (by omega)]
            unfold Spec.numClasses; omega
    · sym =>
        fsteps
        all_goals tactic =>
          first
          | (unfold Spec.numClasses; decide)
          | (try simp only [
               show (16 : BitVec 64).toNat = 16 from rfl,
               show (128 : BitVec 64).toNat = 128 from rfl,
               show (160 : BitVec 64).toNat = 160 from rfl,
               show (192 : BitVec 64).toNat = 192 from rfl,
               show (224 : BitVec 64).toNat = 224 from rfl,
               show (256 : BitVec 64).toNat = 256 from rfl,
               show (288 : BitVec 64).toNat = 288 from rfl,
               show (336 : BitVec 64).toNat = 336 from rfl,
               show (400 : BitVec 64).toNat = 400 from rfl,
               show (448 : BitVec 64).toNat = 448 from rfl,
               show (512 : BitVec 64).toNat = 512 from rfl,
               show (576 : BitVec 64).toNat = 576 from rfl,
               show (672 : BitVec 64).toNat = 672 from rfl,
               show (816 : BitVec 64).toNat = 816 from rfl,
               show (1024 : BitVec 64).toNat = 1024 from rfl,
               show (1360 : BitVec 64).toNat = 1360 from rfl] at *
             unfold slabSizeToClass
             repeat (split <;> try (first | rfl | omega)))

/-- Canonical `Γ`-parametric WP soundness proof for `c0_slab_stride`. -/
theorem c0_slab_stride_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_slab_stride.as) (m : Mem 64)
      (Q : Post c0_slab_stride.rs) (X : XPost),
    c0SlabStrideSpec xs m Q X → Func.wp Γ c0_slab_stride.body xs m Q X := by
  dsimp [c0_slab_stride]
  rintro ⟨sc, ⟨⟩⟩ m Q X hQ
  dsimp only [c0SlabStrideSpec] at hQ
  unfold Func.wp c0_slab_stride_body
  by_cases hlt : sc.toNat < 23
  · rcases bv32_eq_cases23 hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only; sym => fsteps; all_goals tactic => exact hQ)
  · have hge : 23 ≤ sc.toNat := by omega
    rw [bv32_ge23_slabStride hge] at hQ
    sym => fsteps; all_goals tactic => exact hQ

/-- Canonical `Γ`-parametric WP soundness proof for `c0_slab_count`. -/
theorem c0_slab_count_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_slab_count.as) (m : Mem 64)
      (Q : Post c0_slab_count.rs) (X : XPost),
    c0SlabCountSpec xs m Q X → Func.wp Γ c0_slab_count.body xs m Q X := by
  dsimp [c0_slab_count]
  rintro ⟨sc, ⟨⟩⟩ m Q X hQ
  dsimp only [c0SlabCountSpec] at hQ
  unfold Func.wp c0_slab_count_body
  by_cases hlt : sc.toNat < 23
  · rcases bv32_eq_cases23 hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only; sym => fsteps; all_goals tactic => exact hQ)
  · have hge : 23 ≤ sc.toNat := by omega
    rw [bv32_ge23_slabCount hge] at hQ
    sym => fsteps; all_goals tactic => exact hQ

/-- Canonical `Γ`-parametric WP soundness proof for `c0_slab_recip`. -/
theorem c0_slab_recip_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_slab_recip.as) (m : Mem 64)
      (Q : Post c0_slab_recip.rs) (X : XPost),
    c0SlabRecipSpec xs m Q X → Func.wp Γ c0_slab_recip.body xs m Q X := by
  dsimp [c0_slab_recip]
  rintro ⟨sc, ⟨⟩⟩ m Q X hQ
  dsimp only [c0SlabRecipSpec] at hQ
  unfold Func.wp c0_slab_recip_body
  by_cases hlt : sc.toNat < 23
  · rcases bv32_eq_cases23 hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only; sym => fsteps; all_goals tactic => exact hQ)
  · have hge : 23 ≤ sc.toNat := by omega
    rw [bv32_ge23_slabRecip hge] at hQ
    sym => fsteps; all_goals tactic => exact hQ

/-- Canonical `Γ`-parametric WP soundness proof for `c0_slab_init_word`. -/
theorem c0_slab_init_word_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_slab_init_word.as) (m : Mem 64)
      (Q : Post c0_slab_init_word.rs) (X : XPost),
    c0SlabInitWordSpec xs m Q X → Func.wp Γ c0_slab_init_word.body xs m Q X := by
  dsimp [c0_slab_init_word]
  rintro ⟨cnt, base, ⟨⟩⟩ m Q X hQ
  dsimp only [c0SlabInitWordSpec] at hQ
  unfold Func.wp c0_slab_init_word_body
  by_cases hle : cnt.toNat ≤ base.toNat
  · sym =>
      fsteps
      tactic =>
        have hv : slabInitWordVal cnt.toNat base.toNat = 0#64 := by
          unfold slabInitWordVal; simp [hle]
        rw [hv] at hQ; exact hQ
  · have hsub : (cnt - base).toNat = cnt.toNat - base.toNat :=
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
    by_cases h64 : 64 ≤ cnt.toNat - base.toNat
    · sym =>
        fsteps
        tactic =>
          have hv : slabInitWordVal cnt.toNat base.toNat = 0xFFFFFFFFFFFFFFFF#64 := by
            unfold slabInitWordVal; simp [hle, h64]
          rw [hv] at hQ; exact hQ
    · sym =>
        fsteps
        tactic =>
          have hmod : (BitVec.setWidth 64 (cnt - base)).toNat % 64 = cnt.toNat - base.toNat := by
            rw [bv32_setWidth64_toNat, hsub, Nat.mod_eq_of_lt (by omega)]
          have hv : slabInitWordVal cnt.toNat base.toNat =
              (1#64 <<< (cnt.toNat - base.toNat)) - 1#64 := by
            unfold slabInitWordVal; simp [hle, h64]
          rw [hv] at hQ; rw [hmod]; exact hQ

/-- Canonical `Γ`-parametric WP soundness proof for `c0_bm_first_bit`. -/
theorem c0_bm_first_bit_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bm_first_bit.as) (m : Mem 64)
      (Q : Post c0_bm_first_bit.rs) (X : XPost),
    c0BmFirstBitSpec xs m Q X → Func.wp Γ c0_bm_first_bit.body xs m Q X := by
  dsimp [c0_bm_first_bit]
  rintro ⟨w0, w1, w2, w3, ⟨⟩⟩ m Q X ⟨hne, hQ⟩
  unfold Func.wp c0_bm_first_bit_body
  by_cases h0 : w0 = 0#64
  · by_cases h1 : w1 = 0#64
    · by_cases h2 : w2 = 0#64
      · have h3 : w3 ≠ 0#64 := by rcases hne with h | h | h | h <;> simp_all
        have hlt : w3.reverse.clz.toNat < 64 := (ctz64_lt_64_iff w3).mpr h3
        have hbit : w3.getLsbD w3.reverse.clz.toNat = true := getLsbD_ctz64 h3
        have hto : (192#32 + BitVec.setWidth 32 w3.reverse.clz).toNat =
            192 + w3.reverse.clz.toNat := by
          rw [BitVec.toNat_add, show (192#32 : BitVec 32).toNat = 192 from rfl,
            BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        sym =>
          fsteps
          · tactic =>
              change (192#32 + BitVec.setWidth 32 w3.reverse.clz).toNat < 256
              rw [hto]; omega
          · tactic =>
              change (bmTo256 ⟨[w0, w1, w2, w3], rfl⟩).getLsbD
                (192#32 + BitVec.setWidth 32 w3.reverse.clz).toNat = true
              rw [hto, bmTo256_getLsbD]
              unfold c0ArrToBm bmIsSet Bitmap256.ofWords
              have hd : (192 + w3.reverse.clz.toNat) / 64 = 3 := by omega
              have hm : (192 + w3.reverse.clz.toNat) % 64 = w3.reverse.clz.toNat := by omega
              simp [show 192 + w3.reverse.clz.toNat < 256 by omega, hd, hm, C0Arr.get, hbit]
      · have hlt : w2.reverse.clz.toNat < 64 := (ctz64_lt_64_iff w2).mpr h2
        have hbit : w2.getLsbD w2.reverse.clz.toNat = true := getLsbD_ctz64 h2
        have hto : (128#32 + BitVec.setWidth 32 w2.reverse.clz).toNat =
            128 + w2.reverse.clz.toNat := by
          rw [BitVec.toNat_add, show (128#32 : BitVec 32).toNat = 128 from rfl,
            BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        sym =>
          fsteps
          · tactic =>
              change (128#32 + BitVec.setWidth 32 w2.reverse.clz).toNat < 256
              rw [hto]; omega
          · tactic =>
              change (bmTo256 ⟨[w0, w1, w2, w3], rfl⟩).getLsbD
                (128#32 + BitVec.setWidth 32 w2.reverse.clz).toNat = true
              rw [hto, bmTo256_getLsbD]
              unfold c0ArrToBm bmIsSet Bitmap256.ofWords
              have hd : (128 + w2.reverse.clz.toNat) / 64 = 2 := by omega
              have hm : (128 + w2.reverse.clz.toNat) % 64 = w2.reverse.clz.toNat := by omega
              simp [show 128 + w2.reverse.clz.toNat < 256 by omega, hd, hm, C0Arr.get, hbit]
    · have hlt : w1.reverse.clz.toNat < 64 := (ctz64_lt_64_iff w1).mpr h1
      have hbit : w1.getLsbD w1.reverse.clz.toNat = true := getLsbD_ctz64 h1
      have hto : (64#32 + BitVec.setWidth 32 w1.reverse.clz).toNat =
          64 + w1.reverse.clz.toNat := by
        rw [BitVec.toNat_add, show (64#32 : BitVec 32).toNat = 64 from rfl,
          BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      sym =>
        fsteps
        · tactic => change (64#32 + BitVec.setWidth 32 w1.reverse.clz).toNat < 256; rw [hto]; omega
        · tactic =>
            change (bmTo256 ⟨[w0, w1, w2, w3], rfl⟩).getLsbD
              (64#32 + BitVec.setWidth 32 w1.reverse.clz).toNat = true
            rw [hto, bmTo256_getLsbD]
            unfold c0ArrToBm bmIsSet Bitmap256.ofWords
            have hd : (64 + w1.reverse.clz.toNat) / 64 = 1 := by omega
            have hm : (64 + w1.reverse.clz.toNat) % 64 = w1.reverse.clz.toNat := by omega
            simp [show 64 + w1.reverse.clz.toNat < 256 by omega, hd, hm, C0Arr.get, hbit]
  · have hlt : w0.reverse.clz.toNat < 64 := (ctz64_lt_64_iff w0).mpr h0
    have hbit : w0.getLsbD w0.reverse.clz.toNat = true := getLsbD_ctz64 h0
    have hto : (BitVec.setWidth 32 w0.reverse.clz).toNat = w0.reverse.clz.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    sym =>
      fsteps
      · tactic => rw [hto]; omega
      · tactic =>
          rw [hto, bmTo256_getLsbD]
          unfold c0ArrToBm bmIsSet Bitmap256.ofWords
          simp [show w0.reverse.clz.toNat < 256 by omega, Nat.div_eq_of_lt hlt,
            Nat.mod_eq_of_lt hlt, C0Arr.get, hbit]

/-- Canonical `Γ`-parametric WP soundness proof for `c0_bm_bit_mask`. -/
theorem c0_bm_bit_mask_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bm_bit_mask.as) (m : Mem 64)
      (Q : Post c0_bm_bit_mask.rs) (X : XPost),
    c0BmBitMaskSpec xs m Q X → Func.wp Γ c0_bm_bit_mask.body xs m Q X := by
  dsimp [c0_bm_bit_mask]
  rintro ⟨slot, wordIdx, ⟨⟩⟩ m Q X ⟨hs, hQ⟩
  unfold Func.wp c0_bm_bit_mask_body
  have hshr : (slot >>> 6).toNat = slot.toNat / 64 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hand : (slot &&& 63#32).toNat = slot.toNat % 64 := by
    rw [BitVec.toNat_and, show (63#32 : BitVec 32).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  by_cases heq : slot.toNat / 64 = wordIdx.toNat
  · have hbv : slot >>> 6 = wordIdx := BitVec.eq_of_toNat_eq (hshr.trans heq)
    sym =>
      fsteps
      tactic =>
        have hmod : (BitVec.setWidth 64 (slot &&& 63#32)).toNat % 64 = slot.toNat % 64 := by
          rw [bv32_setWidth64_toNat, hand, Nat.mod_eq_of_lt (by omega)]
        have hv : bmBitMaskVal slot.toNat wordIdx.toNat = 1#64 <<< (slot.toNat % 64) := by
          unfold bmBitMaskVal; simp [heq]
        rw [hv] at hQ
        change Q (1#64 <<< ((BitVec.setWidth 64 (slot &&& 63#32)).toNat % 64), ()) m
        rw [hmod]; exact hQ
  · have hbv : slot >>> 6 ≠ wordIdx := fun h => heq (hshr ▸ congrArg BitVec.toNat h)
    sym =>
      fsteps
      tactic =>
        have hv : bmBitMaskVal slot.toNat wordIdx.toNat = 0#64 := by
          unfold bmBitMaskVal; simp [heq]
        rw [hv] at hQ; exact hQ

/-- Canonical `Γ`-parametric WP soundness proof for `c0_pages_to_order`. -/
theorem c0_pages_to_order_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_pages_to_order.as) (m : Mem 64)
      (Q : Post c0_pages_to_order.rs) (X : XPost),
    c0PagesToOrderSpec xs m Q X → Func.wp Γ c0_pages_to_order.body xs m Q X := by
  dsimp [c0_pages_to_order]
  rintro ⟨pages, ⟨⟩⟩ m Q X ⟨hlo, hhi, hQ⟩
  unfold Func.wp c0_pages_to_order_body
  by_cases hle1 : pages.toNat ≤ 1
  · sym =>
      fsteps
      · tactic => unfold natPagesToOrder; simp [hle1]
      · tactic => decide
      · tactic => change pages.toNat ≤ 1 <<< 0; omega
  · have hsub : (pages - 1#64).toNat = pages.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; rfl
    have hsw : BitVec.setWidth 32 (pages - 1#64) = BitVec.ofNat 32 (pages.toNat - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, hsub, BitVec.toNat_ofNat]
    have hlt31 : pages.toNat - 1 < 2 ^ 31 := by unfold maxPages at hhi; omega
    have hne : BitVec.ofNat 32 (pages.toNat - 1) ≠ 0#32 := by
      intro hz; have h1 := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; simp at h1; omega
    have ⟨hclz_le, hupper⟩ := bv32_clz_upper_pow hne
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hupper
    have hclz_pos : 1 ≤ (BitVec.ofNat 32 (pages.toNat - 1)).clz.toNat :=
      bv32_clz_pos_of_lt_2_31 (by omega) hlt31
    have hord_toNat : (32#32 - (BitVec.ofNat 32 (pages.toNat - 1)).clz).toNat =
        32 - (BitVec.ofNat 32 (pages.toNat - 1)).clz.toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; rfl
    sym =>
      fsteps
      · tactic =>
          change (32#32 - (BitVec.setWidth 32 (pages - 1#64)).clz).toNat =
            natPagesToOrder pages.toNat
          rw [hsw, hord_toNat]; unfold natPagesToOrder; simp [hle1]
      · tactic =>
          change (32#32 - (BitVec.setWidth 32 (pages - 1#64)).clz).toNat < 32
          rw [hsw, hord_toNat]; omega
      · tactic =>
          change pages.toNat ≤ 1 <<< (32#32 - (BitVec.setWidth 32 (pages - 1#64)).clz).toNat
          rw [hsw, hord_toNat]; omega

end

end LeanQbe.T.Std.Alloc.Proofs.Slab
