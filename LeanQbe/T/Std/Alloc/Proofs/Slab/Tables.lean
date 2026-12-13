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

/-!
# WP Soundness Proofs for Pure Slab Tables & Bit Helpers (`Proofs/Slab/Tables.lean`)

Verifies all 8 pure (`0`-memory-access) Phase 1b helpers (`framecalc.check true`, `<= std3`) plus
shared division-free reciprocal slot decode lemmas consumed by `c0_malloc_usable_size` and
`c0_slab_free`.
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

private theorem bv32_ge23_eq {f : Nat → Nat} {d : Nat} (hge : ∀ k, f (k + 23) = d)
    {sc : BitVec 32} (h : 23 ≤ sc.toNat) : f sc.toNat = d := by
  rw [show sc.toNat = (sc.toNat - 23) + 23 by omega, hge]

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
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD, decide_eq_true (by omega), Bool.true_and,
      show 32 - 1 - (31 - j) = j by omega] at hf
    exact hf
  let k := 32 - x.clz.toNat
  have hdiv0 : x.toNat / 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.zero_testBit, Nat.testBit_div_two_pow, Nat.add_comm]
    by_cases hkb : k + b < 32
    · have h0 := hzero_hi (k + b) (by omega) hkb
      rwa [BitVec.getLsbD_eq_getElem hkb, BitVec.getElem_eq_testBit_toNat] at h0
    · apply Nat.testBit_lt_two_pow
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 32 ≤ k + b)
      have := x.isLt; omega
  have hdm := Nat.div_add_mod' x.toNat (2 ^ k)
  rw [hdiv0, Nat.zero_mul, Nat.zero_add] at hdm
  have hmod := Nat.mod_lt x.toNat (Nat.two_pow_pos k); dsimp only [k] at hdm hmod; omega

private theorem bv32_clz_pos_of_lt_2_31 {n : Nat} (hlo : 1 ≤ n) (hhi : n < 2 ^ 31) :
    1 ≤ (BitVec.ofNat 32 n).clz.toNat := by
  have hne : BitVec.ofNat 32 n ≠ 0#32 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this; omega
  have hrev_ne : (BitVec.ofNat 32 n).reverse ≠ 0#32 := fun hz => hne (by
    have h1 := congrArg BitVec.reverse hz
    have h0 : (0#32 : BitVec 32).reverse = 0#32 :=
      BitVec.eq_of_getLsbD_eq fun i _ => by simp [BitVec.getLsbD_reverse, BitVec.getMsbD]
    rwa [bv32_rev_rev, h0] at h1)
  have hmsb : (BitVec.ofNat 32 n).getLsbD 31 = false := by
    rw [BitVec.getLsbD_ofNat, decide_eq_true (by decide), Bool.true_and]
    exact Nat.testBit_lt_two_pow (by omega)
  exact Classical.byContradiction fun h0 => by
    have hctz0 : (BitVec.ofNat 32 n).reverse.ctz.toNat = 0 := by
      rw [BitVec.ctz_eq_reverse_clz, bv32_rev_rev]; omega
    have ht := BitVec.getLsbD_true_ctz_of_ne_zero hrev_ne
    rw [hctz0, BitVec.getLsbD_reverse, BitVec.getMsbD] at ht
    simp only [show (0 : Nat) < 32 by decide, decide_true, Bool.true_and,
      show 32 - 1 - 0 = 31 by decide, hmsb] at ht
    cases ht

private theorem bmTo256_ctz_hit (w0 w1 w2 w3 : BitVec 64) {k : Nat} (hk : k < 4)
    {w : BitVec 64} (hw : ([w0, w1, w2, w3].getD k 0#64) = w) (hne : w ≠ 0#64) :
    (BitVec.ofNat 32 (64 * k) + BitVec.setWidth 32 w.reverse.clz).toNat < 256 ∧
    (bmTo256 ⟨[w0, w1, w2, w3], rfl⟩).getLsbD
      (BitVec.ofNat 32 (64 * k) + BitVec.setWidth 32 w.reverse.clz).toNat = true := by
  have hlt : w.reverse.clz.toNat < 64 := (ctz64_lt_64_iff w).mpr hne
  have hbit : w.getLsbD w.reverse.clz.toNat = true := getLsbD_ctz64 hne
  have hto : (BitVec.ofNat 32 (64 * k) + BitVec.setWidth 32 w.reverse.clz).toNat =
      64 * k + w.reverse.clz.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hlt256 : 64 * k + w.reverse.clz.toNat < 256 := by omega
  refine ⟨by rw [hto]; exact hlt256, ?_⟩
  rw [hto, bmTo256_getLsbD]; unfold c0ArrToBm bmIsSet Bitmap256.ofWords C0Arr.get
  have hd : (64 * k + w.reverse.clz.toNat) / 64 = k := by omega
  have hm : (64 * k + w.reverse.clz.toNat) % 64 = w.reverse.clz.toNat := by omega
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · simp only [List.getD_cons_zero] at hw; subst hw
    simp [show w0.reverse.clz.toNat < 256 by omega, Nat.div_eq_of_lt hlt,
      Nat.mod_eq_of_lt hlt, hbit]
  all_goals
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hw; subst hw
    simp [hlt256, hd, hm, hbit]

local fc_simp_set! slabIfSimp := [↓reduceIte]

local fc_recipe! sc_leaf := "
  sym =>
    fsteps
    · tactic => unfold slabSizeToClass; fsimp [slabIfSimp, *]; rfl
    · tactic => unfold Spec.numClasses; decide
"

/-- Canonical `Γ`-parametric WP soundness proof for `c0_size_to_class`. -/
public theorem c0_size_to_class_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_size_to_class.as) (m : Mem 64)
      (Q : Post c0_size_to_class.rs) (X : XPost),
    c0SizeToClassSpec xs m Q X → Func.wp Γ c0_size_to_class.body xs m Q X := by
  dsimp [c0_size_to_class]; rintro ⟨sz, ⟨⟩⟩ m Q X hQ; unfold Func.wp c0_size_to_class_body
  by_cases h16 : sz.toNat ≤ 16
  · sym =>
      fsteps
      · tactic => unfold slabSizeToClass; simp [h16]
      · tactic => unfold Spec.numClasses; decide
  · by_cases h128 : sz.toNat ≤ 128
    · have hshr : (BitVec.setWidth 32 ((sz - 1#64) >>> 4)).toNat = (sz.toNat - 1) >>> 4 := by
        have hsub : (sz - 1#64).toNat = sz.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; rfl
        rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hsub, Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega)]
      sym =>
        fsteps
        · tactic => unfold slabSizeToClass; simp only [h16, h128, ↓reduceIte]; exact hshr
        · tactic =>
            change (BitVec.setWidth 32 ((sz - 1#64) >>> 4)).toNat < Spec.numClasses
            unfold Spec.numClasses; rw [hshr, Nat.shiftRight_eq_div_pow]; omega
    · by_cases h448 : sz.toNat ≤ 448
      · by_cases h256 : sz.toNat ≤ 256
        · by_cases h192 : sz.toNat ≤ 192
          · by_cases h160 : sz.toNat ≤ 160 <;> frecipe sc_leaf
          · by_cases h224 : sz.toNat ≤ 224 <;> frecipe sc_leaf
        · by_cases h336 : sz.toNat ≤ 336
          · by_cases h288 : sz.toNat ≤ 288 <;> frecipe sc_leaf
          · by_cases h400 : sz.toNat ≤ 400 <;> frecipe sc_leaf
      · by_cases h816 : sz.toNat ≤ 816
        · by_cases h576 : sz.toNat ≤ 576
          · by_cases h512 : sz.toNat ≤ 512 <;> frecipe sc_leaf
          · by_cases h672 : sz.toNat ≤ 672 <;> frecipe sc_leaf
        · by_cases h1360 : sz.toNat ≤ 1360
          · by_cases h1024 : sz.toNat ≤ 1024 <;> frecipe sc_leaf
          · frecipe sc_leaf

local fc_recipe! prove_table23_wp (fn spec body tbl defVal) := "
  dsimp [$fn]; rintro ⟨sc, ⟨⟩⟩ m Q X hQ
  dsimp only [$spec] at hQ; unfold Func.wp $body
  by_cases hlt : sc.toNat < 23
  · have hsc : sc = BitVec.ofNat 32 sc.toNat := by simp
    rw [hsc] at hQ ⊢; generalize sc.toNat = n at hlt hQ ⊢
    match n, hlt with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
    | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ =>
      dsimp only; sym => fsteps; all_goals tactic => exact hQ
    | _ + 23, h => omega
  · rw [bv32_ge23_eq (f := $tbl) (d := $defVal) (fun _ => rfl) (by omega)] at hQ
    sym => fsteps; all_goals tactic => exact hQ
"

/-- Canonical `Γ`-parametric WP soundness proof for `c0_slab_stride`. -/
public theorem c0_slab_stride_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_slab_stride.as) (m : Mem 64)
      (Q : Post c0_slab_stride.rs) (X : XPost),
    c0SlabStrideSpec xs m Q X → Func.wp Γ c0_slab_stride.body xs m Q X := by
  frecipe prove_table23_wp c0_slab_stride c0SlabStrideSpec c0_slab_stride_body slabStride 16

/-- Canonical `Γ`-parametric WP soundness proof for `c0_slab_count`. -/
public theorem c0_slab_count_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_slab_count.as) (m : Mem 64)
      (Q : Post c0_slab_count.rs) (X : XPost),
    c0SlabCountSpec xs m Q X → Func.wp Γ c0_slab_count.body xs m Q X := by
  frecipe prove_table23_wp c0_slab_count c0SlabCountSpec c0_slab_count_body slabCount 0

/-- Canonical `Γ`-parametric WP soundness proof for `c0_slab_recip`. -/
public theorem c0_slab_recip_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_slab_recip.as) (m : Mem 64)
      (Q : Post c0_slab_recip.rs) (X : XPost),
    c0SlabRecipSpec xs m Q X → Func.wp Γ c0_slab_recip.body xs m Q X := by
  frecipe prove_table23_wp c0_slab_recip c0SlabRecipSpec c0_slab_recip_body slabRecip 0

/-- Canonical `Γ`-parametric WP soundness proof for `c0_slab_init_word`. -/
public theorem c0_slab_init_word_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_slab_init_word.as) (m : Mem 64)
      (Q : Post c0_slab_init_word.rs) (X : XPost),
    c0SlabInitWordSpec xs m Q X → Func.wp Γ c0_slab_init_word.body xs m Q X := by
  dsimp [c0_slab_init_word]; rintro ⟨cnt, base, ⟨⟩⟩ m Q X hQ
  dsimp only [c0SlabInitWordSpec] at hQ; unfold Func.wp c0_slab_init_word_body
  by_cases hle : cnt.toNat ≤ base.toNat
  · sym => fsteps; tactic => rw [show slabInitWordVal cnt.toNat base.toNat = 0#64 by
      unfold slabInitWordVal; simp [hle]] at hQ; exact hQ
  · have hsub : (cnt - base).toNat = cnt.toNat - base.toNat :=
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
    by_cases h64 : 64 ≤ cnt.toNat - base.toNat
    · sym => fsteps; tactic =>
        rw [show slabInitWordVal cnt.toNat base.toNat = 0xFFFFFFFFFFFFFFFF#64 by
        unfold slabInitWordVal; simp [hle, h64]] at hQ; exact hQ
    · sym =>
        fsteps
        tactic =>
          have hmod : (BitVec.setWidth 64 (cnt - base)).toNat % 64 = cnt.toNat - base.toNat := by
            rw [bv32_setWidth64_toNat, hsub, Nat.mod_eq_of_lt (by omega)]
          rw [show slabInitWordVal cnt.toNat base.toNat =
              (1#64 <<< (cnt.toNat - base.toNat)) - 1#64 by
            unfold slabInitWordVal; simp [hle, h64]] at hQ
          rw [hmod]; exact hQ

local fc_recipe! close_bm_hit (w0 w1 w2 w3 k hnz) := "
  have ⟨h1', h2'⟩ := bmTo256_ctz_hit $w0 $w1 $w2 $w3 (k := $k) (by decide) rfl $hnz
  try simp only [Nat.mul_zero, BitVec.zero_add] at h1' h2'
  sym =>
    fsteps
    · tactic => exact h1'
    · tactic => exact h2'
"

/-- Canonical `Γ`-parametric WP soundness proof for `c0_bm_first_bit`. -/
public theorem c0_bm_first_bit_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bm_first_bit.as) (m : Mem 64)
      (Q : Post c0_bm_first_bit.rs) (X : XPost),
    c0BmFirstBitSpec xs m Q X → Func.wp Γ c0_bm_first_bit.body xs m Q X := by
  dsimp [c0_bm_first_bit]; rintro ⟨w0, w1, w2, w3, ⟨⟩⟩ m Q X ⟨hne, hQ⟩
  unfold Func.wp c0_bm_first_bit_body
  by_cases h0 : w0 = 0#64
  · by_cases h1 : w1 = 0#64
    · by_cases h2 : w2 = 0#64
      · have h3 : w3 ≠ 0#64 := by rcases hne with h | h | h | h <;> first | contradiction | exact h
        frecipe close_bm_hit w0 w1 w2 w3 3 h3
      · frecipe close_bm_hit w0 w1 w2 w3 2 h2
    · frecipe close_bm_hit w0 w1 w2 w3 1 h1
  · frecipe close_bm_hit w0 w1 w2 w3 0 h0

/-- Canonical `Γ`-parametric WP soundness proof for `c0_bm_bit_mask`. -/
public theorem c0_bm_bit_mask_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_bm_bit_mask.as) (m : Mem 64)
      (Q : Post c0_bm_bit_mask.rs) (X : XPost),
    c0BmBitMaskSpec xs m Q X → Func.wp Γ c0_bm_bit_mask.body xs m Q X := by
  dsimp [c0_bm_bit_mask]; rintro ⟨slot, wordIdx, ⟨⟩⟩ m Q X ⟨hs, hQ⟩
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
        rw [show bmBitMaskVal slot.toNat wordIdx.toNat = 1#64 <<< (slot.toNat % 64) by
          unfold bmBitMaskVal; simp [heq]] at hQ
        change Q (1#64 <<< ((BitVec.setWidth 64 (slot &&& 63#32)).toNat % 64), ()) m
        rw [hmod]; exact hQ
  · have hbv : slot >>> 6 ≠ wordIdx := fun h => heq (hshr ▸ congrArg BitVec.toNat h)
    sym => fsteps; tactic => rw [show bmBitMaskVal slot.toNat wordIdx.toNat = 0#64 by
      unfold bmBitMaskVal; simp [heq]] at hQ; exact hQ

/-- Canonical `Γ`-parametric WP soundness proof for `c0_pages_to_order`. -/
public theorem c0_pages_to_order_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_pages_to_order.as) (m : Mem 64)
      (Q : Post c0_pages_to_order.rs) (X : XPost),
    c0PagesToOrderSpec xs m Q X → Func.wp Γ c0_pages_to_order.body xs m Q X := by
  dsimp [c0_pages_to_order]; rintro ⟨pages, ⟨⟩⟩ m Q X ⟨hlo, hhi, hQ⟩
  unfold Func.wp c0_pages_to_order_body
  by_cases hle1 : pages.toNat ≤ 1
  · sym =>
      fsteps
      · tactic => unfold natPagesToOrder; simp [hle1]
      · tactic => decide
      · tactic => change pages.toNat ≤ 1 <<< 0; omega
  · have hsub : (pages - 1#64).toNat = pages.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; rfl
    have hsw : BitVec.setWidth 32 (pages - 1#64) = BitVec.ofNat 32 (pages.toNat - 1) :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hsub, BitVec.toNat_ofNat])
    have hlt31 : pages.toNat - 1 < 2 ^ 31 := by unfold maxPages at hhi; omega
    have hne : BitVec.ofNat 32 (pages.toNat - 1) ≠ 0#32 := fun hz => by
      have := congrArg BitVec.toNat hz; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this; omega
    have ⟨hclz_le, hupper⟩ := bv32_clz_upper_pow hne
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hupper
    have hclz_pos := bv32_clz_pos_of_lt_2_31 (by omega) hlt31
    have hord : (32#32 - (BitVec.ofNat 32 (pages.toNat - 1)).clz).toNat =
        32 - (BitVec.ofNat 32 (pages.toNat - 1)).clz.toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; rfl
    sym =>
      fsteps
      · tactic =>
          change (32#32 - (BitVec.setWidth 32 (pages - 1#64)).clz).toNat =
            natPagesToOrder pages.toNat
          rw [hsw, hord]; unfold natPagesToOrder; simp [hle1]
      · tactic =>
          change (32#32 - (BitVec.setWidth 32 (pages - 1#64)).clz).toNat < 32
          rw [hsw, hord]; omega
      · tactic =>
          change pages.toNat ≤ 1 <<< (32#32 - (BitVec.setWidth 32 (pages - 1#64)).clz).toNat
          rw [hsw, hord]; omega

/-- Non-16-byte-aligned intra-page offset `po` cannot align to any `slabStride scNat`. -/
public theorem po_mod16_ne_zero_not_stride {po : BitVec 32} (scNat : Nat)
    (hc : (po &&& 15#32) ≠ 0#32) : ¬(po.toNat % slabStride scNat = 0) := fun h0 => by
  have hand15 : (po &&& 15#32).toNat = po.toNat % 16 := by
    rw [BitVec.toNat_and, show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hmod16 : po.toNat % 16 ≠ 0 := fun hz =>
    hc (BitVec.eq_of_toNat_eq (by change (po &&& 15#32).toNat = 0; rw [hand15, hz]))
  have hmul : po.toNat = slabStride scNat * (po.toNat / slabStride scNat) := by
    have := Nat.div_add_mod po.toNat (slabStride scNat); omega
  exact hmod16 (by rw [hmul, Nat.mul_mod, slabStride_align16 scNat, Nat.zero_mul, Nat.zero_mod])

/-- Shared division-free reciprocal `BitVec` evaluation facts for `c0_malloc_usable_size` and
`c0_slab_free`. -/
public theorem slab_recip_decode_props {po : BitVec 32} (scNat : Nat)
    (hpo_lt : po.toNat < Spec.pageSize) (hc16 : (po &&& 15#32) = 0#32) :
    po.toNat % 16 = 0 ∧
    (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16).toNat =
      ((po.toNat >>> 4) * slabRecip scNat) >>> 16 ∧
    (BitVec.ofNat 32 (slabCount scNat)).toNat = slabCount scNat ∧
    (BitVec.ofNat 64 (slabStride scNat)).toNat = slabStride scNat := by
  have hand15 : (po &&& 15#32).toNat = po.toNat % 16 := by
    rw [BitVec.toNat_and, show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hmod0 : po.toNat % 16 = 0 := by
    have h1 := congrArg BitVec.toNat hc16
    change (po &&& 15#32).toNat = 0 at h1; rwa [hand15] at h1
  have hrec : (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16).toNat =
      ((po.toNat >>> 4) * slabRecip scNat) >>> 16 := by
    have hq : (po >>> 4).toNat = po.toNat >>> 4 := BitVec.toNat_ushiftRight po 4
    have hq_lt : po.toNat >>> 4 < 256 := by
      rw [Nat.shiftRight_eq_div_pow]; unfold Spec.pageSize at hpo_lt; omega
    have hr_le := slabRecip_le_65536 scNat
    have hr_to : (BitVec.ofNat 32 (slabRecip scNat)).toNat = slabRecip scNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hmul_lt : (po.toNat >>> 4) * slabRecip scNat < 2 ^ 32 := by
      have := Nat.mul_le_mul (show po.toNat >>> 4 ≤ 255 by omega) hr_le; omega
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, hq, hr_to, Nat.mod_eq_of_lt hmul_lt]
  have hcnt : (BitVec.ofNat 32 (slabCount scNat)).toNat = slabCount scNat := by
    have := slabCount_le_256 scNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hstr : (BitVec.ofNat 64 (slabStride scNat)).toNat = slabStride scNat := by
    have := slabStride_le_2048 scNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hmod0, hrec, hcnt, hstr⟩

/-- Refutes the fallthrough branch `slot < cnt ∧ (u64)slot * stride == (u64)po` when `¬hvalid`. -/
public theorem slab_recip_invalid_absurd {po : BitVec 32} {scNat : Nat}
    (hrec_eq : (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16).toNat =
      ((po.toNat >>> 4) * slabRecip scNat) >>> 16)
    (hstr_toNat : (BitVec.ofNat 64 (slabStride scNat)).toNat = slabStride scNat)
    (hvalid : ¬((((po.toNat >>> 4) * slabRecip scNat) >>> 16) < slabCount scNat ∧
      (((po.toNat >>> 4) * slabRecip scNat) >>> 16) * slabStride scNat = po.toNat))
    (hc_lt : ¬(slabCount scNat % 2 ^ 32 ≤
      (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16).toNat))
    (hc_eq : BitVec.setWidth 64 (((po >>> 4) * BitVec.ofNat 32 (slabRecip scNat)) >>> 16) *
      BitVec.ofNat 64 (slabStride scNat) = BitVec.setWidth 64 po) : False := by
  apply hvalid
  rw [hrec_eq] at hc_lt
  have hcnt_le := slabCount_le_256 scNat
  have hlt_s : ((po.toNat >>> 4) * slabRecip scNat) >>> 16 < slabCount scNat := by omega
  refine ⟨hlt_s, ?_⟩
  have h1 := congrArg BitVec.toNat hc_eq
  rw [BitVec.toNat_mul, bv32_setWidth64_toNat, bv32_setWidth64_toNat, hrec_eq, hstr_toNat] at h1
  have hlt64 : (((po.toNat >>> 4) * slabRecip scNat) >>> 16) * slabStride scNat < 2 ^ 64 := by
    have := Nat.mul_le_mul
      (show ((po.toNat >>> 4) * slabRecip scNat) >>> 16 ≤ 256 by omega)
      (slabStride_le_2048 scNat)
    omega
  rwa [Nat.mod_eq_of_lt hlt64] at h1

end LeanQbe.T.Std.Alloc.Proofs.Slab
