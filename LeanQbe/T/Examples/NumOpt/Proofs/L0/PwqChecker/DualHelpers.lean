/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0.PwqChecker.DualHelpers`: Pure Duality, Screening, & Framing Helpers (`<= std3`)

Shared zero-`grind`, zero-`omega` helper library for `PwqChecker.{Dual, Screen, Stack}`:
1. Pure `Nat`/`BitVec`/`List`/`Rat`/`f64` micro-kit and `decodePwqStack` congruence lemmas.
2. Separation-logic array/row/column split & read-only framing helpers for `PwqProbMem` /
   `PwqStateMem` / `PwqCertRo` / `PwqStepRo`.
3. Direct `PwqEvalDualTopPost` weak duality (`pwq_eval_dual_top_weak_duality`) via
   `Spec.pwq_dataFit_fenchel`, `PwqPoolInv` dual-prune/close-leaf transitions, and all four
   verified safe screening rules (`FIX0`, `FIX1` std & `COMP_DISTINCT`, `MP_COMP`, `MP_DOM0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

/-! ## 1. Pure `Nat`, `BitVec`, `List`, `Rat`, & `f64` Micro-Kit -/

public section

theorem pwq_d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h

theorem pwq_r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
theorem pwq_r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
theorem pwq_r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
theorem pwq_r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  pwq_r_tr (pwq_r_ar h1) (pwq_r_al h2)
theorem pwq_r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact pwq_r_add_le h1 (Rat.neg_le_neg h2)
theorem pwq_r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
theorem pwq_r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := pwq_r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
theorem pwq_r_sub_np {a b : Rat} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := pwq_r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
theorem pwq_r_le_of_sub_nn {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := pwq_r_ar (c := b) h; rwa [Rat.zero_add, Rat.sub_add_cancel] at h1
theorem pwq_r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (pwq_r_tr h2 h)
theorem pwq_r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (pwq_r_tr h h1)
theorem pwq_r_max0_ge_l (a : Rat) : 0 ≤ max (0 : Rat) a := L0BwenProb.rat_max_ge_left 0 a
theorem pwq_r_max0_ge_r (a : Rat) : a ≤ max (0 : Rat) a := L0BwenProb.rat_max_ge_right 0 a
theorem pwq_r_max0_eq_of_le {a : Rat} (h : 0 ≤ a) : max (0 : Rat) a = a := by
  change (if (0 : Rat) ≤ a then a else 0) = a; rw [ite_eq_left h]
theorem pwq_r_max0_eq_zero {a : Rat} (h : a ≤ 0) : max (0 : Rat) a = 0 := by
  change (if (0 : Rat) ≤ a then a else 0) = 0
  by_cases h0 : (0 : Rat) ≤ a
  · rw [ite_eq_left h0, Rat.le_antisymm h h0]
  · rw [ite_eq_right h0]
theorem pwq_r_max_sub_max (x μ : Rat) :
    max (0 : Rat) (x - μ) - max (0 : Rat) (μ - x) = x - μ := by
  by_cases h : μ ≤ x
  · rw [pwq_r_max0_eq_of_le (pwq_r_sub_nn h), pwq_r_max0_eq_zero (pwq_r_sub_np h), pwq_r_sub_zero]
  · have hlt := Rat.le_of_lt (Rat.not_le.mp h)
    rw [pwq_r_max0_eq_zero (pwq_r_sub_np hlt), pwq_r_max0_eq_of_le (pwq_r_sub_nn hlt),
      Rat.sub_eq_add_neg 0, Rat.zero_add, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
      Rat.add_comm, ← Rat.sub_eq_add_neg]

theorem pwq_n_le_align8 (x : Nat) : x ≤ bwenAlign8 x := by
  have h1 := Nat.div_add_mod (x + 7) 8
  have h2 : (x + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (x + 7) (by decide : 0 < 8))
  rw [bwenAlign8, Nat.mul_comm]
  exact Nat.le_of_add_le_add_right (h1 ▸ Nat.add_le_add_left h2 _)

theorem pwq_n_align8_le (x : Nat) : bwenAlign8 x ≤ x + 7 := by
  rw [bwenAlign8, Nat.mul_comm]
  exact Nat.le_trans (Nat.le_add_right _ ((x + 7) % 8)) (Nat.le_of_eq (Nat.div_add_mod (x + 7) 8))

theorem pwq_n_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2

theorem pwq_n_lt_succ_iff_ne {a b : Nat} (hne : a ≠ b) : (a < b + 1) ↔ (a < b) :=
  ⟨fun h => pwq_n_lt_succ_ne h hne, Nat.lt_succ_of_lt⟩

theorem pwq_n_sub_succ_lt {a b : Nat} (h : b < a) : a - (b + 1) < a - b :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self b)

theorem pwq_n_sub1_add1 {a : Nat} (h : 0 < a) : a = (a - 1) + 1 := (Nat.sub_add_cancel h).symm
theorem pwq_n_sub1_lt {a : Nat} (h : 0 < a) : a - 1 < a := Nat.sub_lt h Nat.zero_lt_one
theorem pwq_n_sub1_ne {a : Nat} (h : 0 < a) : a - 1 ≠ a := Nat.ne_of_lt (pwq_n_sub1_lt h)

theorem pwq_n_mul_add_lt {a b c d : Nat} (ha : a < d) (hb : b < c) : a * c + b < d * c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) (Nat.succ_mul a c ▸ Nat.mul_le_mul_right c ha)

theorem pwq_n_mul8_lt64 {x : Nat} (h : x < 2 ^ 58) : 8 * x < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (pwq_d_true rfl)) (pwq_d_true rfl)

theorem pwq_prod_lt {p md : Nat} (hp : p ≤ pwq1MaxP) (hmd : md ≤ p + 2) :
    md * bwenAlign8 p < 2 ^ 40 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans hmd (Nat.add_le_add_right hp 2))
    (Nat.le_trans (pwq_n_align8_le p) (Nat.add_le_add_right hp 7))) (by decide)

theorem pwq_bv64_add1 {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := bv64_add1_toNat x h

theorem pwq_bv64_sub1 {x : BitVec 64} (h : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (show (1#64 : BitVec 64) ≤ x from h)

theorem pwq_bv64_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := bv64_add_toNat a b h

theorem pwq_bv_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)

theorem pwq_bv64_eq_of_bne_false {a b : BitVec 64} (h : (a != b) = false) : a = b :=
  Classical.byContradiction fun hne => Bool.noConfusion ((bne_iff_ne.mpr hne).symm.trans h)

theorem pwq_ult_true_lt {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat :=
  of_decide_eq_true (BitVec.ult_eq_decide ▸ h)

theorem pwq_ult_false_not_lt {a b : BitVec 64} (h : a.ult b = false) : ¬(a.toNat < b.toNat) :=
  of_decide_eq_false (BitVec.ult_eq_decide ▸ h)

theorem pwq_bv8_w32_toNat (a : BitVec 8) : (BitVec.setWidth 32 a).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (pwq_d_true rfl))]

theorem pwq_bv8_eq_of_w32_eq {a b : BitVec 8}
    (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : a = b :=
  BitVec.eq_of_toNat_eq (by
    have h1 := congrArg BitVec.toNat h; rwa [pwq_bv8_w32_toNat, pwq_bv8_w32_toNat] at h1)

theorem pwq_bv8_ne_of_w32_ne {a b : BitVec 8}
    (h : BitVec.setWidth 32 a ≠ BitVec.setWidth 32 b) : a ≠ b :=
  fun heq => h (congrArg (BitVec.setWidth 32) heq)

theorem pwq_bv8_3_add_toNat (g : Fin 64) : (BitVec.ofNat 8 (3 + g.val)).toNat = 3 + g.val := by
  rw [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left g.isLt 3) (pwq_d_true rfl))]

theorem pwq_bv8_3_add_ne (g : Fin 64) :
    BitVec.ofNat 8 (3 + g.val) ≠ 0#8 ∧ BitVec.ofNat 8 (3 + g.val) ≠ 1#8 ∧
    BitVec.ofNat 8 (3 + g.val) ≠ 2#8 ∧ BitVec.ofNat 8 (3 + g.val) ≠ 255#8 := by
  have ht := pwq_bv8_3_add_toNat g
  have hge : 3 ≤ (BitVec.ofNat 8 (3 + g.val)).toNat := by rw [ht]; exact Nat.le_add_right 3 g.val
  have hlt : (BitVec.ofNat 8 (3 + g.val)).toNat < 67 := by
    rw [ht]; exact Nat.add_lt_add_left g.isLt 3
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg BitVec.toNat h; rw [this] at hge; cases hge
  · have := congrArg BitVec.toNat h; rw [this] at hge; exact absurd hge (by decide)
  · have := congrArg BitVec.toNat h; rw [this] at hge; exact absurd hge (by decide)
  · have := congrArg BitVec.toNat h; rw [this] at hlt; exact absurd hlt (by decide)

theorem pwq_bv8_3_add_inj {g₁ g₂ : Fin 64}
    (h : BitVec.ofNat 8 (3 + g₁.val) = BitVec.ofNat 8 (3 + g₂.val)) : g₁ = g₂ := by
  have h1 := congrArg BitVec.toNat h
  rw [pwq_bv8_3_add_toNat g₁, pwq_bv8_3_add_toNat g₂] at h1
  exact Fin.ext (Nat.add_left_cancel h1)

theorem pwq_bv8_eq_3_add {a : BitVec 8} (h3 : 3 ≤ a.toNat) :
    a = BitVec.ofNat 8 (3 + (a.toNat - 3)) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.add_sub_of_le h3, Nat.mod_eq_of_lt a.isLt])

theorem pwq_bv8_of_sub3_eq {a : BitVec 8} {g : Nat} (hge : 3 ≤ a.toNat)
    (heq : a.toNat - 3 = g) : a = BitVec.ofNat 8 (3 + g) := by
  rw [← heq]; exact pwq_bv8_eq_3_add hge

theorem pwq_bv8_sub3_toNat {a : BitVec 8} (h3 : 3 ≤ a.toNat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 a - 3#32)).toNat = a.toNat - 3 := by
  have hsub : (BitVec.setWidth 32 a - 3#32).toNat = a.toNat - 3 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [pwq_bv8_w32_toNat]; exact h3)),
      pwq_bv8_w32_toNat]; rfl
  rw [BitVec.toNat_setWidth, hsub,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans a.isLt (pwq_d_true rfl)))]

theorem pwq_bv8_setWidth8_3_add (g : BitVec 64) (hg : g.toNat < 64) :
    BitVec.setWidth 8 (3#64 + g) = BitVec.ofNat 8 (3 + g.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hlt8 : 3 + g.toNat < 256 := Nat.lt_trans (Nat.add_lt_add_left hg 3) (pwq_d_true rfl)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (3 : Nat) % 2 ^ 64 = 3 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans hlt8 (pwq_d_true rfl)), Nat.mod_eq_of_lt hlt8]

theorem pwq_bv8_eq0_of_lt3 {a : BitVec 8} (h3 : a.toNat < 3) (h1 : a ≠ 1#8) (h2 : a ≠ 2#8) :
    a = 0#8 := by
  match h0 : a.toNat with
  | 0 => exact BitVec.eq_of_toNat_eq h0
  | 1 => exact absurd (BitVec.eq_of_toNat_eq h0) h1
  | 2 => exact absurd (BitVec.eq_of_toNat_eq h0) h2
  | _ + 3 => exact absurd (h0 ▸ h3) (Nat.not_lt_of_ge (Nat.le_add_left 3 _))

theorem pwq_bv8_eq1_of_lt3 {a : BitVec 8} (h3 : a.toNat < 3) (h0 : a ≠ 0#8) (h2 : a ≠ 2#8) :
    a = 1#8 := by
  match hm : a.toNat with
  | 0 => exact absurd (BitVec.eq_of_toNat_eq hm) h0
  | 1 => exact BitVec.eq_of_toNat_eq hm
  | 2 => exact absurd (BitVec.eq_of_toNat_eq hm) h2
  | _ + 3 => exact absurd (hm ▸ h3) (Nat.not_lt_of_ge (Nat.le_add_left 3 _))

theorem pwq_bv8_eq_0_or_1_of_lt3_ne2 {a : BitVec 8}
    (hne2 : BitVec.setWidth 32 a ≠ 2#32) (hlt3 : a.toNat < 3) : a = 0#8 ∨ a = 1#8 := by
  match h0 : a.toNat with
  | 0 => exact Or.inl (BitVec.eq_of_toNat_eq h0)
  | 1 => exact Or.inr (BitVec.eq_of_toNat_eq h0)
  | 2 => exact absurd ((BitVec.eq_of_toNat_eq h0 : a = 2#8) ▸ rfl) hne2
  | _ + 3 => exact absurd (h0 ▸ hlt3) (Nat.not_lt_of_ge (Nat.le_add_left 3 _))

theorem pwq_bv8_ge3_of_ne012 {a : BitVec 8} (h0 : a ≠ 0#8) (h1 : a ≠ 1#8) (h2 : a ≠ 2#8) :
    3 ≤ a.toNat := by
  match hm : a.toNat with
  | 0 => exact absurd (BitVec.eq_of_toNat_eq hm) h0
  | 1 => exact absurd (BitVec.eq_of_toNat_eq hm) h1
  | 2 => exact absurd (BitVec.eq_of_toNat_eq hm) h2
  | n + 3 => exact Nat.le_add_left 3 n

theorem pwq_bv8_ge3_of_uge3_true {s : BitVec 8}
    (h : BitVec.ule 3#32 (BitVec.setWidth 32 s) = true) : 3 ≤ s.toNat := by
  have hle : (3#32 : BitVec 32).toNat ≤ (BitVec.setWidth 32 s).toNat :=
    of_decide_eq_true (BitVec.ule_eq_decide ▸ h)
  rwa [pwq_bv8_w32_toNat] at hle

theorem pwq_bv8_lt3_of_uge3_false {s : BitVec 8}
    (h : BitVec.ule 3#32 (BitVec.setWidth 32 s) = false) : s.toNat < 3 := by
  have hnl : ¬((3#32 : BitVec 32).toNat ≤ (BitVec.setWidth 32 s).toNat) :=
    of_decide_eq_false (BitVec.ule_eq_decide ▸ h)
  rw [pwq_bv8_w32_toNat] at hnl
  exact Nat.lt_of_not_ge hnl

theorem pwq_bit_test_ne_zero_iff {x : BitVec 64} {k : Nat} :
    ((x >>> k) &&& 1#64) ≠ 0#64 ↔ ((x >>> k) &&& 1#64) = 1#64 := by
  constructor
  · intro hne
    apply BitVec.eq_of_getLsbD_eq; intro b
    cases b with
    | zero =>
      simp only [BitVec.getLsbD_one]
      cases hv : ((x >>> k) &&& 1#64).getLsbD 0
      · exfalso; apply hne; apply BitVec.eq_of_getLsbD_eq; intro j
        cases j with
        | zero => intro _; exact hv
        | succ j' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      · simp
    | succ b' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
  · intro h1; rw [h1]; decide

theorem pwq_bit64_or_shl_test_self (mm : BitVec 64) {g : Nat} (hg : g < 64) :
    (((mm ||| (1#64 <<< g)) >>> g) &&& 1#64) = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  cases b with
  | zero => simp [hg]
  | succ b' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]

theorem pwq_bit64_or_shl_test_of_eq1 (mm : BitVec 64) {g g' : Nat}
    (h : ((mm >>> g') &&& 1#64) = 1#64) :
    (((mm ||| (1#64 <<< g)) >>> g') &&& 1#64) = 1#64 := by
  have hbit : mm.getLsbD g' = true := by
    have h0 := congrArg (fun v : BitVec 64 => v.getLsbD 0) h
    simpa [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight] using h0
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  cases b with
  | zero => simp [BitVec.getLsbD_or, hbit]
  | succ b' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]

theorem pwq_bit64_or_shl_test_ne (mm : BitVec 64) {g g' : Nat} (hne : g' ≠ g) :
    (((mm ||| (1#64 <<< g)) >>> g') &&& 1#64) = ((mm >>> g') &&& 1#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  cases b with
  | zero =>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
    by_cases hlt : g' < g
    · simp [hlt]
    · have hne0 : g' - g ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt
        (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm))
      simp [hlt, hne0]
  | succ b' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]

theorem pwq_bit64_or_shl_iff (mm : BitVec 64) (g g' : Fin 64) :
    (((mm ||| (1#64 <<< g.val)) >>> g'.val) &&& 1#64) = 1#64 ↔
      (((mm >>> g'.val) &&& 1#64) = 1#64 ∨ g' = g) := by
  by_cases hgg : g' = g
  · subst hgg; simp [pwq_bit64_or_shl_test_self mm g'.isLt]
  · have hne : g'.val ≠ g.val := fun h => hgg (Fin.ext h)
    rw [pwq_bit64_or_shl_test_ne mm hne]; simp [hgg]

theorem pwq_bit64_and_not_shl_iff (mm : BitVec 64) (g g' : Fin 64) :
    (((mm &&& ~~~(1#64 <<< g.val)) >>> g'.val) &&& 1#64) = 1#64 ↔
      (((mm >>> g'.val) &&& 1#64) = 1#64 ∧ g' ≠ g) := by
  have hlt := g.isLt; have hlt' := g'.isLt
  constructor
  · intro h
    have h0 := congrArg (fun bv => bv.getLsbD 0) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, Nat.add_zero] at h0
    have hne : g' ≠ g := fun he => by subst he; simp [hlt] at h0
    refine ⟨?_, hne⟩
    apply BitVec.eq_of_getLsbD_eq; intro k
    cases k with
    | zero =>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one, Nat.add_zero]
      cases hm : mm.getLsbD g'.val
      · simp at hm; simp [hm, hlt'] at h0
      · simp
    | succ k' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
  · rintro ⟨h1, hne⟩
    have h1' := congrArg (fun bv => bv.getLsbD 0) h1
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one,
      Nat.add_zero] at h1'
    have hmmT : mm.getLsbD g'.val = true := by simpa [hlt'] using h1'
    apply BitVec.eq_of_getLsbD_eq; intro k
    cases k with
    | zero =>
      have hneV : g'.val ≠ g.val := fun hv => hne (Fin.ext hv)
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, Nat.add_zero]
      by_cases hltg : g'.val < g.val
      · simp [hlt', hltg, hmmT]
      · have hsub : g'.val - g.val ≠ 0 :=
          Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hltg) hneV.symm))
        simp [hlt', hltg, hmmT, hsub]
    | succ k' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]

theorem pwq_finCount_lt_zero {n : Nat} (q : Fin n → Bool) :
    finCount (fun k : Fin n => decide (k.val < 0) && q k) = 0 := by
  have h : (finCount (fun k : Fin n => decide (k.val < 0) && q k) : Rat) = 0 := by
    rw [finCount_cast_rat]
    have hz : (fun k : Fin n => if (decide (k.val < 0) && q k) = true then (1 : Rat) else 0) =
        fun _ => 0 := funext fun _ => by simp
    rw [hz]; exact finSum_zero
  exact Rat.natCast_inj.mp h

theorem pwq_finCount_lt_full {n : Nat} (q : Fin n → Bool) :
    finCount (fun k : Fin n => decide (k.val < n) && q k) = finCount q := by
  congr 1; funext k; simp [k.isLt]

theorem pwq_finCount_lt_step {n j : Nat} (hj : j < n) (q : Fin n → Bool) :
    finCount (fun k : Fin n => decide (k.val < j + 1) && q k) =
      finCount (fun k : Fin n => decide (k.val < j) && q k) + (if q ⟨j, hj⟩ then 1 else 0) := by
  have hrat : (finCount (fun k : Fin n => decide (k.val < j + 1) && q k) : Rat) =
      (finCount (fun k : Fin n => decide (k.val < j) && q k) : Rat) +
        (if q ⟨j, hj⟩ then (1 : Rat) else 0) := by
    rw [finCount_cast_rat, finCount_cast_rat,
      show (if q ⟨j, hj⟩ then (1 : Rat) else 0) =
        finSum (fun k : Fin n => if k = ⟨j, hj⟩ then
          (if q ⟨j, hj⟩ then (1 : Rat) else 0) else 0) from
        (finSum_ite_eq ⟨j, hj⟩ _).symm, ← finSum_add]
    refine finSum_congr fun k => ?_
    by_cases hk : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hk; subst hkf
      cases hq : q ⟨j, hj⟩ <;> simp [Rat.add_zero, Rat.zero_add]
    · have hne : k ≠ ⟨j, hj⟩ := fun h => hk (congrArg Fin.val h)
      simp [hne, pwq_n_lt_succ_iff_ne hk, Rat.add_zero]
  have hcast : ((finCount (fun k : Fin n => decide (k.val < j) && q k) +
      (if q ⟨j, hj⟩ then 1 else 0) : Nat) : Rat) =
      (finCount (fun k : Fin n => decide (k.val < j) && q k) : Rat) +
        (if q ⟨j, hj⟩ then (1 : Rat) else 0) := by
    cases q ⟨j, hj⟩ <;> simp [Rat.natCast_add, Rat.add_zero]
  exact Rat.natCast_inj.mp (hrat.trans hcast.symm)

theorem pwq_finSum_lt_zero {n : Nat} (f : Fin n → Rat) :
    finSum (fun k : Fin n => if k.val < 0 then f k else 0) = 0 := by
  have hz : (fun k : Fin n => if k.val < 0 then f k else 0) = fun _ => 0 :=
    funext fun _ => by simp
  rw [hz]; exact finSum_zero

theorem pwq_finSum_lt_full {n : Nat} (f : Fin n → Rat) :
    finSum (fun k : Fin n => if k.val < n then f k else 0) = finSum f :=
  finSum_congr fun k => by simp [k.isLt]

theorem pwq_finSum_lt_step {n g : Nat} (hg : g < n) (f : Fin n → Rat) :
    finSum (fun k : Fin n => if k.val < g + 1 then f k else 0) =
      finSum (fun k : Fin n => if k.val < g then f k else 0) + f ⟨g, hg⟩ := by
  rw [show f ⟨g, hg⟩ = finSum (fun k : Fin n => if k = ⟨g, hg⟩ then f ⟨g, hg⟩ else 0) from
      (finSum_ite_eq ⟨g, hg⟩ _).symm, ← finSum_add]
  refine finSum_congr fun k => ?_
  by_cases hkg : k.val = g
  · have hkf : k = ⟨g, hg⟩ := Fin.ext hkg; subst hkf; simp; exact (Rat.zero_add _).symm
  · have hne : k ≠ ⟨g, hg⟩ := fun h => hkg (congrArg Fin.val h)
    simp [hne, pwq_n_lt_succ_iff_ne hkg]; exact (Rat.add_zero _).symm

theorem pwq_decodeStack_cons {p stride sp : Nat} {sa : List (BitVec 8)} {sm : List (BitVec 64)}
    (hsp : 0 < sp) :
    decodePwqStack p stride sa sm sp =
      decodePwqNode p stride sa sm (sp - 1) :: decodePwqStack p stride sa sm (sp - 1) := by
  cases sp with
  | zero => exact absurd hsp (Nat.lt_irrefl 0)
  | succ k => rfl

theorem pwq_decodeStack_congr {p stride : Nat}
    {a1 a2 : List (BitVec 8)} {m1 m2 : List (BitVec 64)} :
    ∀ k : Nat,
      (∀ r < k, ∀ j : Fin p, a1.getD (r * stride + j.val) 0#8 = a2.getD (r * stride + j.val) 0#8) →
      (∀ r < k, m1.getD r 0#64 = m2.getD r 0#64) →
      decodePwqStack p stride a1 m1 k = decodePwqStack p stride a2 m2 k
  | 0, _, _ => rfl
  | k + 1, ha, hm => by
    simp only [decodePwqStack]; congr 1
    · unfold decodePwqNode; congr 1
      · funext j; exact ha k (Nat.lt_succ_self k) j
      · exact hm k (Nat.lt_succ_self k)
    · exact pwq_decodeStack_congr k
        (fun r hr => ha r (Nat.lt_succ_of_lt hr)) (fun r hr => hm r (Nat.lt_succ_of_lt hr))

theorem pwq_f64_ge_zero_of_cmp {x : BitVec 64}
    (hf : f64IsFinite x = true) (hge : fcmpLeaf .ge .d x 0#64 = true) : 0 ≤ f64ValRat x := by
  have h := (fcmpLeaf_eq_rat_ge hf f64IsFinite_zero).mp hge
  rwa [f64ValRat_zero] at h

theorem pwq_f64_gt_zero_of_cmp {x : BitVec 64}
    (hf : f64IsFinite x = true) (hgt : fcmpLeaf .gt .d x 0#64 = true) : 0 < f64ValRat x :=
  (fcmpLeaf_gt_zero_iff hf).mp hgt

theorem pwq_f64_gt_zero_false_le {x : BitVec 64}
    (hf : f64IsFinite x = true) (hgt : fcmpLeaf .gt .d x 0#64 = false) : f64ValRat x ≤ 0 :=
  Classical.byContradiction fun h => by
    have ht := (fcmpLeaf_gt_zero_iff hf).mpr (Rat.not_le.mp h)
    rw [ht] at hgt; cases hgt

theorem pwq_f64_lt_zero_of_cmp {x : BitVec 64}
    (hf : f64IsFinite x = true) (hlt : fcmpLeaf .lt .d x 0#64 = true) : f64ValRat x < 0 := by
  have h := (fcmpLeaf_eq_rat_lt hf f64IsFinite_zero).mp hlt
  rwa [f64ValRat_zero] at h

theorem pwq_f64_lt_zero_false_ge {x : BitVec 64}
    (hf : f64IsFinite x = true) (hlt : fcmpLeaf .lt .d x 0#64 = false) : 0 ≤ f64ValRat x :=
  Classical.byContradiction fun h => by
    have ht := (fcmpLeaf_eq_rat_lt hf f64IsFinite_zero).mpr
      (by rw [f64ValRat_zero]; exact Rat.not_le.mp h)
    rw [ht] at hlt; cases hlt

theorem pwq_fcmp_gt_false_le {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hf : fcmpLeaf .gt .d a b = false) : f64ValRat a ≤ f64ValRat b :=
  Classical.byContradiction fun h => by
    have ht := (fcmpLeaf_eq_rat_gt ha hb).mpr (Rat.not_le.mp h)
    rw [ht] at hf; cases hf

theorem pwq_fcmp_lt_false_ge {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hf : fcmpLeaf .lt .d a b = false) : f64ValRat b ≤ f64ValRat a :=
  Classical.byContradiction fun h => by
    have ht := (fcmpLeaf_eq_rat_lt ha hb).mpr (Rat.not_le.mp h)
    rw [ht] at hf; cases hf

theorem pwq_f64_ge_loBound {x b : BitVec 64} {loO : Option Rat}
    (hxF : f64IsFinite x = true) (hdec : decodeLoBound b = some loO)
    (hge : fcmpLeaf .ge .d x b = true) : loSat loO (f64ValRat x) := by
  unfold decodeLoBound at hdec
  by_cases hbF : f64IsFinite b = true
  · simp only [hbF, ↓reduceIte, Option.some.injEq] at hdec
    rw [← hdec]; exact (fcmpLeaf_eq_rat_ge hxF hbF).mp hge
  · simp only [hbF, Bool.false_eq_true, ↓reduceIte] at hdec
    by_cases hni : (b == ivNInfBits) = true
    · dsimp only [ivNInfBits] at hni; rw [ite_eq_left hni] at hdec
      cases hdec; trivial
    · dsimp only [ivNInfBits] at hni; rw [ite_eq_right hni] at hdec; cases hdec

theorem pwq_f64_le_hiBound {x b : BitVec 64} {hiO : Option Rat}
    (hxF : f64IsFinite x = true) (hdec : decodeHiBound b = some hiO)
    (hle : fcmpLeaf .le .d x b = true) : hiSat hiO (f64ValRat x) := by
  unfold decodeHiBound at hdec
  by_cases hbF : f64IsFinite b = true
  · simp only [hbF, ↓reduceIte, Option.some.injEq] at hdec
    rw [← hdec]; exact (fcmpLeaf_eq_rat_le hxF hbF).mp hle
  · simp only [hbF, Bool.false_eq_true, ↓reduceIte] at hdec
    by_cases hpi : (b == ivPInfBits) = true
    · dsimp only [ivPInfBits] at hpi; rw [ite_eq_left hpi] at hdec
      cases hdec; trivial
    · dsimp only [ivPInfBits] at hpi; rw [ite_eq_right hpi] at hdec; cases hdec

theorem pwq_csConsts_nCoeff_nonneg {n : Nat} {nCoeffHi etaN : BitVec 64}
    (h : PwqCsConstsOk n nCoeffHi etaN) : 0 ≤ f64ValRat nCoeffHi := by
  rcases h with ⟨_, _, nuHi, denLo, _, _, hnu, _, hdenPos, hcoeff, _⟩
  have h1 : (0 : Rat) ≤ (n : Rat) * u64 :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)
  exact pwq_r_tr (rat_div_nonneg (pwq_r_tr h1 hnu) hdenPos) hcoeff

theorem pwq_cs_err_hi_bound {nCoeffHi etaN cnJ tauHi ctHi prod errHi : BitVec 64}
    (hcn0 : 0 ≤ f64ValRat cnJ)
    (hctLe : f64ValRat nCoeffHi * f64ValRat tauHi ≤ f64ValRat ctHi)
    (hprodLe : f64ValRat cnJ * f64ValRat ctHi ≤ f64ValRat prod)
    (herrLe : f64ValRat prod + f64ValRat etaN ≤ f64ValRat errHi) :
    f64ValRat nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) + f64ValRat etaN ≤ f64ValRat errHi := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hctLe hcn0
  have heq : f64ValRat cnJ * (f64ValRat nCoeffHi * f64ValRat tauHi) =
      f64ValRat nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) := by ac_rfl
  rw [heq] at h1
  exact pwq_r_tr (pwq_r_ar (pwq_r_tr h1 hprodLe)) herrLe

/-! ## 2. Separation-Logic Array, Row, Column, & Read-Only Framing Helpers -/

theorem pwq_sep_lc (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

theorem pwq_array64_one (a x : BitVec 64) : array64 a [x] = cell64 a x := by
  change (cell64 a x ⋆ emp) = _; rw [sep_emp]

theorem pwq_array64_det {a : BitVec 64} : ∀ {ws : List (BitVec 64)} {m1 m2 : Mem 64},
    array64 a ws m1 → array64 a ws m2 → m1 = m2
  | [], _, _, h1, h2 => by
      rw [array64] at h1 h2; rw [emp_iff] at h1 h2; exact h1.trans h2.symm
  | _ :: _, _, _, h1, h2 => by
      rw [array64] at h1 h2
      rcases sep_iff.mp h1 with ⟨c1, r1, rfl, _, hc1, hr1⟩
      rcases sep_iff.mp h2 with ⟨c2, r2, rfl, _, hc2, hr2⟩
      unfold cell64 at hc1 hc2; rw [← hc1, ← hc2, pwq_array64_det hr1 hr2]

theorem pwq_norm_ro_split {A R : Mem 64 → Prop} {ptr : BitVec 64} {ws : List (BitVec 64)}
    {m : Mem 64} (hm : (A ⋆ R) m) (hro : ∀ mR, R mR → ∃ Rx, (array64 ptr ws ⋆ Rx) mR) :
    ∃ (P : Mem 64 → Prop),
      (A ⋆ (array64 ptr ws ⋆ P)) m ∧
      ∀ (B : Mem 64 → Prop) (m' : Mem 64), (B ⋆ (array64 ptr ws ⋆ P)) m' → (B ⋆ R) m' := by
  rcases sep_iff.mp hm with ⟨mA, mR, rfl, hdisj, hA, hR⟩
  obtain ⟨Rx, hRx⟩ := hro mR hR
  rcases sep_iff.mp hRx with ⟨mW, mX, hmReq, hdisjW, hW, _⟩
  refine ⟨fun m0 => m0 = mX, ?_, ?_⟩
  · have hWX : (array64 ptr ws ⋆ fun m0 => m0 = mX) mR :=
      sep_iff.mpr ⟨mW, mX, hmReq, hdisjW, hW, rfl⟩
    exact sep_iff.mpr ⟨mA, mR, rfl, hdisj, hA, hWX⟩
  · intro B m' hm'
    rcases sep_iff.mp hm' with ⟨mB, m2, rfl, hdisj2, hB, h2⟩
    rcases sep_iff.mp h2 with ⟨mW', mX', rfl, _, hW', rfl⟩
    rw [pwq_array64_det hW' hW, hmReq] at hdisj2 ⊢
    exact sep_iff.mpr ⟨mB, mR, rfl, hdisj2, hB, hR⟩

theorem pwq_lift_ro {P R Q : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ R) m) (hro : ∀ mR, R mR → ∃ Rx, (Q ⋆ Rx) mR) :
    ∃ Rx, (Q ⋆ Rx) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
  obtain ⟨Rx, hRx⟩ := hro m2 h2
  refine ⟨P ⋆ Rx, ?_⟩
  have h12 : (P ⋆ (Q ⋆ Rx)) (m1 ∪ m2) := sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRx⟩
  rwa [pwq_sep_lc] at h12

theorem pwq_certRo_lift {P R : Mem 64 → Prop} {m : Mem 64}
    {flags lam0Ptr compPtr certWPtr : BitVec 64} {lam0Ws compWs certWs : List (BitVec 64)}
    (hm : (P ⋆ R) m) (hRo : PwqCertRo flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R) :
    (∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) m) ∧
    (pwq1HasCompDist flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) m) ∧
    (∃ Rw, (array64 certWPtr certWs ⋆ Rw) m) :=
  ⟨pwq_lift_ro hm (fun mR hR => (hRo mR hR).1),
   fun hcd => pwq_lift_ro hm (fun mR hR => (hRo mR hR).2.1 hcd),
   pwq_lift_ro hm (fun mR hR => (hRo mR hR).2.2)⟩

theorem pwq_stepRo_lift {P R : Mem 64 → Prop} {m : Mem 64}
    {flags compPtr certWPtr : BitVec 64} {compWs certWs : List (BitVec 64)}
    (hm : (P ⋆ R) m) (hRo : PwqStepRo flags compPtr certWPtr compWs certWs R) :
    (pwq1HasCompDist flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) m) ∧
    (∃ Rw, (array64 certWPtr certWs ⋆ Rw) m) :=
  ⟨fun hcd => pwq_lift_ro hm (fun mR hR => (hRo mR hR).1 hcd),
   pwq_lift_ro hm (fun mR hR => (hRo mR hR).2)⟩

theorem pwq_array64_slice_ro {base : BitVec 64} {ws : List (BitVec 64)}
    {off len : Nat} {m : Mem 64} {Rw : Mem 64 → Prop}
    (hm : (array64 base ws ⋆ Rw) m) (hfit : off + len ≤ ws.length) :
    ∃ R', (array64 (base + BitVec.ofNat 64 (8 * off)) ((ws.drop off).take len) ⋆ R') m := by
  rw [array64_split_at base ws off (Nat.le_trans (Nat.le_add_right _ _) hfit),
    array64_split_at (base + BitVec.ofNat 64 (8 * off)) (ws.drop off) len
      (List.length_drop ▸ Nat.le_sub_of_add_le' hfit)] at hm
  simp only [sep_assoc] at hm
  rw [pwq_sep_lc (array64 base (ws.take off))] at hm
  exact ⟨_, hm⟩

theorem pwq_certRo_slice_cert {flags lam0Ptr compPtr certWPtr : BitVec 64}
    {lam0Ws compWs certWs : List (BitVec 64)} {off len : Nat} {R : Mem 64 → Prop}
    (hRo : PwqCertRo flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hfit : off + len ≤ certWs.length) :
    PwqCertRo flags lam0Ptr compPtr (certWPtr + BitVec.ofNat 64 (8 * off))
      lam0Ws compWs ((certWs.drop off).take len) R := by
  intro mR hR
  obtain ⟨hL, hC, ⟨Rw, hRw⟩⟩ := hRo mR hR
  exact ⟨hL, hC, pwq_array64_slice_ro hRw hfit⟩

theorem pwq_bv64_addr_idx8 (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm j.toNat 8])

theorem pwq_bv64_addr_idx1 (base j : BitVec 64) :
    base + j = base + BitVec.ofNat 64 (i8.bytes * j.toNat) := by
  have h1 : i8.bytes = 1 := rfl
  rw [h1, Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem pwq_loadVal_u64_bv {a : BitVec 64} {xs : List (BitVec 64)} {i : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m i64 (a + i * 8#64) = some xs[i.toNat] := by
  rw [pwq_bv64_addr_idx8]; exact loadVal_array64 hi h

theorem pwq_loadVal_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + BitVec.ofNat 64 (8 * i)) = some xs[i] := by
  rw [array64_focus a xs hi, sep_assoc] at h
  exact loadVal_cell (t := f64) (by decide) h

theorem pwq_loadVal_f64_bv {a : BitVec 64} {xs : List (BitVec 64)} {i : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + i * 8#64) = some xs[i.toNat] := by
  rw [pwq_bv64_addr_idx8]; exact pwq_loadVal_f64_array64 hi h

theorem pwq_store_u64_bv {a : BitVec 64} {xs : List (BitVec 64)} {i : BitVec 64}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m i64 (a + i * 8#64) ∧
      (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + i * 8#64) v) := by
  rw [pwq_bv64_addr_idx8]; exact store_array64 v hi h

theorem pwq_store_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v (by decide) h
  exact ⟨h1, by rwa [array64_set a xs hi, sep_assoc]⟩

theorem pwq_store_f64_bv {a : BitVec 64} {xs : List (BitVec 64)} {i : BitVec 64}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + i * 8#64) ∧
      (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m f64 (a + i * 8#64) v) := by
  rw [pwq_bv64_addr_idx8]; exact pwq_store_f64_array64 v hi h

theorem pwq_loadVal_i8_bv {a : BitVec 64} {xs : List (BitVec 8)} {i : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length)
    (h : (array (t := i8) a xs ⋆ R) m) :
    loadVal m i8 (a + i) = some xs[i.toNat] := by
  rw [pwq_bv64_addr_idx1]; exact loadVal_array (t := i8) (by decide) hi h

theorem pwq_store_i8_bv {a : BitVec 64} {xs : List (BitVec 8)} {i : BitVec 64}
    (v : BitVec 8) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i.toNat < xs.length) (h : (array (t := i8) a xs ⋆ R) m) :
    storeOk m i8 (a + i) ∧
      (array (t := i8) a (xs.set i.toNat v) ⋆ R) (storeMem m i8 (a + i) v) := by
  rw [pwq_bv64_addr_idx1]; exact store_array (t := i8) v (by decide) hi h

theorem pwq_array64_col_split {base : BitVec 64} {xs : List (BitVec 64)}
    {n p : Nat} {jBV nBV : BitVec 64}
    (hlen : xs.length = n * p) (hj : jBV.toNat < p) (hnEq : nBV.toNat = n)
    (hnM : n ≤ pwq1MaxDim) (hpM : p ≤ pwq1MaxP) :
    array64 base xs =
      (array64 (base + jBV * nBV * 8#64) ((xs.drop (jBV.toNat * n)).take n) ⋆
        (array64 base (xs.take (jBV.toNat * n)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (jBV.toNat * n + n)))
           (xs.drop (jBV.toNat * n + n)))) := by
  have h1 : jBV.toNat * n ≤ xs.length := by
    rw [hlen, Nat.mul_comm n p]; exact Nat.mul_le_mul_right n (Nat.le_of_lt hj)
  have h2 : jBV.toNat * n + n ≤ xs.length := by
    rw [hlen, Nat.mul_comm n p,
      show jBV.toNat * n + n = (jBV.toNat + 1) * n from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right n hj
  have hprod : jBV.toNat * n < 2 ^ 35 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hj) hpM) hnM) (by decide)
  have hprod2 : jBV.toNat * n + n < 2 ^ 36 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt hprod) hnM) (by decide)
  have hlt58_1 : jBV.toNat * n < 2 ^ 58 := Nat.lt_trans hprod (by decide)
  have hlt58_2 : jBV.toNat * n + n < 2 ^ 58 := Nat.lt_trans hprod2 (by decide)
  have hlt58_n : n < 2 ^ 58 := Nat.lt_of_le_of_lt hnM (by decide)
  have haddr : base + BitVec.ofNat 64 (8 * (jBV.toNat * n)) = base + jBV * nBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hnEq]
    have h8 : (8 : Nat) % 2 ^ 64 = 8 := rfl
    rw [h8, Nat.mod_eq_of_lt (pwq_n_mul8_lt64 hlt58_1),
      Nat.mod_eq_of_lt (Nat.lt_trans hlt58_1 (by decide)),
      Nat.mul_comm (jBV.toNat * n) 8, Nat.mod_eq_of_lt (pwq_n_mul8_lt64 hlt58_1)]
  have haddr2 :
      base + BitVec.ofNat 64 (8 * (jBV.toNat * n)) + BitVec.ofNat 64 (8 * n) =
        base + BitVec.ofNat 64 (8 * (jBV.toNat * n + n)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (pwq_n_mul8_lt64 hlt58_1),
      Nat.mod_eq_of_lt (pwq_n_mul8_lt64 hlt58_n),
      ← Nat.mul_add, Nat.mod_eq_of_lt (pwq_n_mul8_lt64 hlt58_2)]
  rw [array64_split_at base xs (jBV.toNat * n) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * (jBV.toNat * n)))
      (xs.drop (jBV.toNat * n)) n (List.length_drop ▸ Nat.le_sub_of_add_le' h2),
    List.drop_drop, haddr2, haddr, pwq_sep_lc]

theorem pwq_col_take_getD {xs : List (BitVec 64)} {j n i : Nat} (hi : i < n) :
    ((xs.drop (j * n)).take n).getD i 0#64 = xs.getD (j * n + i) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hi, ↓reduceIte]

theorem pwq_i8_row_take_len {bs : List (BitVec 8)} {rows stride r : Nat}
    (hlen : bs.length = rows * stride) (hr : r < rows) :
    ((bs.drop (r * stride)).take stride).length = stride := by
  simp only [List.length_take, List.length_drop, hlen]
  exact Nat.min_eq_left (Nat.le_sub_of_add_le'
    ((Nat.succ_mul r stride).symm ▸ Nat.mul_le_mul_right stride hr))

theorem pwq_i8_row_take_getD {bs : List (BitVec 8)} {r stride j : Nat} (hj : j < stride) :
    ((bs.drop (r * stride)).take stride).getD j 0#8 = bs.getD (r * stride + j) 0#8 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]

theorem pwq_array_i8_split_at (base : BitVec 64) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) :
    array (t := i8) base bs =
      (array (t := i8) base (bs.take k) ⋆
        array (t := i8) (base + BitVec.ofNat 64 k) (bs.drop k)) := by
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  have h1 : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  conv => lhs; rw [h1]
  rw [array_append, hlen]
  have hsz : i8.bytes * k = k := Nat.one_mul k
  rw [hsz]

theorem pwq_array_i8_row_split {base : BitVec 64} {bs : List (BitVec 8)}
    {rows stride : Nat} {rBV sBV : BitVec 64}
    (hlen : bs.length = rows * stride) (hr : rBV.toNat < rows) (hsEq : sBV.toNat = stride)
    (hprod : rows * stride < 2 ^ 40) :
    array (t := i8) base bs =
      (array (t := i8) (base + rBV * sBV) ((bs.drop (rBV.toNat * stride)).take stride) ⋆
        (array (t := i8) base (bs.take (rBV.toNat * stride)) ⋆
         array (t := i8) (base + BitVec.ofNat 64 (rBV.toNat * stride + stride))
           (bs.drop (rBV.toNat * stride + stride)))) := by
  have h1 : rBV.toNat * stride ≤ bs.length := hlen ▸ Nat.mul_le_mul_right stride (Nat.le_of_lt hr)
  have h2 : rBV.toNat * stride + stride ≤ bs.length :=
    hlen ▸ (Nat.succ_mul rBV.toNat stride).symm ▸ Nat.mul_le_mul_right stride hr
  have hlt2 : rBV.toNat * stride + stride < 2 ^ 40 := Nat.lt_of_le_of_lt h2 (hlen ▸ hprod)
  have hlt1 : rBV.toNat * stride < 2 ^ 40 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt2
  have hstrLt : stride < 2 ^ 40 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt2
  have haddr : base + BitVec.ofNat 64 (rBV.toNat * stride) = base + rBV * sBV := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hsEq]
  have haddr2 :
      base + BitVec.ofNat 64 (rBV.toNat * stride) + BitVec.ofNat 64 stride =
        base + BitVec.ofNat 64 (rBV.toNat * stride + stride) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt1 (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hstrLt (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hlt2 (by decide))]
  rw [pwq_array_i8_split_at base bs (rBV.toNat * stride) h1,
    pwq_array_i8_split_at (base + BitVec.ofNat 64 (rBV.toNat * stride))
      (bs.drop (rBV.toNat * stride)) stride (List.length_drop ▸ Nat.le_sub_of_add_le' h2),
    List.drop_drop, haddr2, haddr, pwq_sep_lc]

theorem pwq_array_i8_row_rejoin {base : BitVec 64} {bs rowNew : List (BitVec 8)}
    {rows stride : Nat} {rBV sBV : BitVec 64}
    (hlen : bs.length = rows * stride) (hrow : rowNew.length = stride)
    (hr : rBV.toNat < rows) (hsEq : sBV.toNat = stride) (hprod : rows * stride < 2 ^ 40) :
    let bs' := bs.take (rBV.toNat * stride) ++ rowNew ++ bs.drop (rBV.toNat * stride + stride)
    bs'.length = rows * stride ∧
    (∀ k : Nat, k < rows → ∀ j : Nat, j < stride →
      bs'.getD (k * stride + j) 0#8 =
        if k = rBV.toNat then rowNew.getD j 0#8 else bs.getD (k * stride + j) 0#8) ∧
    (array (t := i8) (base + rBV * sBV) rowNew ⋆
      (array (t := i8) base (bs.take (rBV.toNat * stride)) ⋆
       array (t := i8) (base + BitVec.ofNat 64 (rBV.toNat * stride + stride))
         (bs.drop (rBV.toNat * stride + stride)))) = array (t := i8) base bs' := by
  have h1 : rBV.toNat * stride ≤ bs.length := hlen ▸ Nat.mul_le_mul_right stride (Nat.le_of_lt hr)
  have h2 : rBV.toNat * stride + stride ≤ bs.length :=
    hlen ▸ (Nat.succ_mul rBV.toNat stride).symm ▸ Nat.mul_le_mul_right stride hr
  have hlt1 : (bs.take (rBV.toNat * stride)).length = rBV.toNat * stride :=
    List.length_take_of_le h1
  have hlen12 : (bs.take (rBV.toNat * stride) ++ rowNew).length = rBV.toNat * stride + stride := by
    rw [List.length_append, hlt1, hrow]
  have hlen' :
      (bs.take (rBV.toNat * stride) ++ rowNew ++ bs.drop (rBV.toNat * stride + stride)).length =
        rows * stride := by
    rw [List.length_append, hlen12, List.length_drop, Nat.add_sub_of_le h2, hlen]
  refine ⟨hlen', ?_, ?_⟩
  · intro k _ j hj
    by_cases hlt : k < rBV.toNat
    · have hidx : k * stride + j < rBV.toNat * stride := pwq_n_mul_add_lt hlt hj
      have hne : k ≠ rBV.toNat := Nat.ne_of_lt hlt
      simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (hlen12 ▸ Nat.lt_of_lt_of_le hidx (Nat.le_add_right _ _)),
        List.getElem?_append_left (hlt1 ▸ hidx), List.getElem?_take, hidx, ↓reduceIte]
    · by_cases heq : k = rBV.toNat
      · subst heq
        simp only [↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (hlen12 ▸ Nat.add_lt_add_left hj _),
          List.getElem?_append_right (by rw [hlt1]; exact Nat.le_add_right _ j),
          hlt1, Nat.add_sub_cancel_left]
      · have hgt : rBV.toNat < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        have hge : rBV.toNat * stride + stride ≤ k * stride + j :=
          Nat.le_trans ((Nat.succ_mul rBV.toNat stride).symm ▸ Nat.mul_le_mul_right stride hgt)
            (Nat.le_add_right _ j)
        simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (hlen12 ▸ hge), hlen12, List.getElem?_drop,
          Nat.add_sub_of_le hge]
  · symm
    have hsp := pwq_array_i8_row_split (base := base)
      (bs := bs.take (rBV.toNat * stride) ++ rowNew ++ bs.drop (rBV.toNat * stride + stride))
      hlen' hr hsEq hprod
    have htake : (bs.take (rBV.toNat * stride) ++ rowNew ++
        bs.drop (rBV.toNat * stride + stride)).take (rBV.toNat * stride) =
        bs.take (rBV.toNat * stride) := by
      rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_eq hlt1.symm),
        List.take_of_length_le (Nat.le_of_eq hlt1)]
    have hmid : ((bs.take (rBV.toNat * stride) ++ rowNew ++
        bs.drop (rBV.toNat * stride + stride)).drop (rBV.toNat * stride)).take stride = rowNew := by
      rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_eq hlt1.symm),
        List.drop_of_length_le (Nat.le_of_eq hlt1), List.nil_append,
        List.take_append_of_le_length (Nat.le_of_eq hrow.symm),
        List.take_of_length_le (Nat.le_of_eq hrow)]
    have hdrop : (bs.take (rBV.toNat * stride) ++ rowNew ++
        bs.drop (rBV.toNat * stride + stride)).drop (rBV.toNat * stride + stride) =
        bs.drop (rBV.toNat * stride + stride) := by
      rw [List.drop_append_of_le_length (Nat.le_of_eq hlen12.symm),
        List.drop_of_length_le (Nat.le_of_eq hlen12), List.nil_append]
    rw [htake, hmid, hdrop] at hsp; exact hsp

theorem pwq_array_i8_adj_rows_split {base : BitVec 64} {bs : List (BitVec 8)}
    {rows stride : Nat} {spBV sBV : BitVec 64}
    (hlen : bs.length = rows * stride) (hsp0 : 0 < spBV.toNat) (hspR : spBV.toNat < rows)
    (hsEq : sBV.toNat = stride) (hprod : rows * stride < 2 ^ 40) :
    array (t := i8) base bs =
      (array (t := i8) (base + (spBV - 1#64) * sBV)
        ((bs.drop ((spBV.toNat - 1) * stride)).take stride) ⋆
        array (t := i8) (base + spBV * sBV) ((bs.drop (spBV.toNat * stride)).take stride) ⋆
        (array (t := i8) base (bs.take ((spBV.toNat - 1) * stride)) ⋆
         array (t := i8) (base + BitVec.ofNat 64 (spBV.toNat * stride + stride))
           (bs.drop (spBV.toNat * stride + stride)))) := by
  have hpm1 : (spBV - 1#64).toNat = spBV.toNat - 1 := pwq_bv64_sub1 hsp0
  have h1 : (spBV.toNat - 1) * stride ≤ bs.length :=
    hlen ▸ Nat.mul_le_mul_right stride (Nat.le_trans (Nat.sub_le _ 1) (Nat.le_of_lt hspR))
  have h2 : (spBV.toNat - 1) * stride + stride = spBV.toNat * stride := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hsp0]
  have h3 : spBV.toNat * stride + stride ≤ bs.length :=
    hlen ▸ (Nat.succ_mul spBV.toNat stride).symm ▸ Nat.mul_le_mul_right stride hspR
  have hlt3 : spBV.toNat * stride + stride < 2 ^ 40 := Nat.lt_of_le_of_lt h3 (hlen ▸ hprod)
  have hlt2 : spBV.toNat * stride < 2 ^ 40 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt3
  have hlt1 : (spBV.toNat - 1) * stride < 2 ^ 40 := Nat.lt_of_le_of_lt h1 (hlen ▸ hprod)
  have hstrLt : stride < 2 ^ 40 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt3
  have haddr_lo : base + BitVec.ofNat 64 ((spBV.toNat - 1) * stride) =
      base + (spBV - 1#64) * sBV := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hsEq, hpm1]
  have haddr_hi : base + BitVec.ofNat 64 ((spBV.toNat - 1) * stride) + BitVec.ofNat 64 stride =
      base + spBV * sBV := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hsEq]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt1 (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hstrLt (by decide)), h2,
      Nat.mod_eq_of_lt (Nat.lt_trans hlt2 (by decide))]
  have haddr_tail : base + spBV * sBV + BitVec.ofNat 64 stride =
      base + BitVec.ofNat 64 (spBV.toNat * stride + stride) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hsEq]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt2 (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hstrLt (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hlt3 (by decide))]
  rw [pwq_array_i8_split_at base bs ((spBV.toNat - 1) * stride) h1,
    pwq_array_i8_split_at (base + BitVec.ofNat 64 ((spBV.toNat - 1) * stride))
      (bs.drop ((spBV.toNat - 1) * stride)) stride
      (List.length_drop ▸ Nat.le_sub_of_add_le' (h2.symm ▸ Nat.le_trans (Nat.le_add_right _ _) h3)),
    List.drop_drop, h2, haddr_hi,
    pwq_array_i8_split_at (base + spBV * sBV) (bs.drop (spBV.toNat * stride)) stride
      (List.length_drop ▸ Nat.le_sub_of_add_le' h3),
    List.drop_drop, haddr_tail, haddr_lo]
  simp only [sep_assoc]
  rw [pwq_sep_lc (array (t := i8) base _), pwq_sep_lc (array (t := i8) base _)]

theorem pwq_array_i8_adj_rows_rejoin {base : BitVec 64} {bs r0 r1 : List (BitVec 8)}
    {rows stride : Nat} {spBV sBV : BitVec 64}
    (hlen : bs.length = rows * stride) (hr0 : r0.length = stride) (hr1 : r1.length = stride)
    (hsp0 : 0 < spBV.toNat) (hspR : spBV.toNat < rows)
    (hsEq : sBV.toNat = stride) (hprod : rows * stride < 2 ^ 40) :
    let bs' := bs.take ((spBV.toNat - 1) * stride) ++ r0 ++ r1 ++
      bs.drop (spBV.toNat * stride + stride)
    bs'.length = rows * stride ∧
    (∀ k : Nat, k < rows → ∀ j : Nat, j < stride →
      bs'.getD (k * stride + j) 0#8 =
        if k = spBV.toNat - 1 then r0.getD j 0#8
        else if k = spBV.toNat then r1.getD j 0#8
        else bs.getD (k * stride + j) 0#8) ∧
    (array (t := i8) (base + (spBV - 1#64) * sBV) r0 ⋆
      array (t := i8) (base + spBV * sBV) r1 ⋆
      (array (t := i8) base (bs.take ((spBV.toNat - 1) * stride)) ⋆
       array (t := i8) (base + BitVec.ofNat 64 (spBV.toNat * stride + stride))
         (bs.drop (spBV.toNat * stride + stride)))) = array (t := i8) base bs' := by
  have h1 : (spBV.toNat - 1) * stride ≤ bs.length :=
    hlen ▸ Nat.mul_le_mul_right stride (Nat.le_trans (Nat.sub_le _ 1) (Nat.le_of_lt hspR))
  have h2 : (spBV.toNat - 1) * stride + stride = spBV.toNat * stride := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hsp0]
  have h3 : spBV.toNat * stride + stride ≤ bs.length :=
    hlen ▸ (Nat.succ_mul spBV.toNat stride).symm ▸ Nat.mul_le_mul_right stride hspR
  have htL : (bs.take ((spBV.toNat - 1) * stride)).length = (spBV.toNat - 1) * stride :=
    List.length_take_of_le h1
  have hlen0 : (bs.take ((spBV.toNat - 1) * stride) ++ r0).length = spBV.toNat * stride := by
    rw [List.length_append, htL, hr0, h2]
  have hlen1 : (bs.take ((spBV.toNat - 1) * stride) ++ r0 ++ r1).length =
      spBV.toNat * stride + stride := by rw [List.length_append, hlen0, hr1]
  have hlen' : (bs.take ((spBV.toNat - 1) * stride) ++ r0 ++ r1 ++
      bs.drop (spBV.toNat * stride + stride)).length = rows * stride := by
    rw [List.length_append, hlen1, List.length_drop, Nat.add_sub_cancel' h3, hlen]
  refine ⟨hlen', ?_, ?_⟩
  · intro k _ j hj
    by_cases hlt : k < spBV.toNat - 1
    · have hidx : k * stride + j < (spBV.toNat - 1) * stride := pwq_n_mul_add_lt hlt hj
      have hn1 : k ≠ spBV.toNat - 1 := Nat.ne_of_lt hlt
      have hn2 : k ≠ spBV.toNat := Nat.ne_of_lt (Nat.lt_trans hlt (pwq_n_sub1_lt hsp0))
      have hidx0 : k * stride + j < spBV.toNat * stride :=
        h2 ▸ Nat.lt_of_lt_of_le hidx (Nat.le_add_right _ _)
      simp only [hn1, hn2, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (hlen1 ▸ Nat.lt_of_lt_of_le hidx0 (Nat.le_add_right _ _)),
        List.getElem?_append_left (hlen0 ▸ hidx0),
        List.getElem?_append_left (htL ▸ hidx), List.getElem?_take, hidx, ↓reduceIte]
    · by_cases he1 : k = spBV.toNat - 1
      · subst he1
        have hidx0 : (spBV.toNat - 1) * stride + j < spBV.toNat * stride :=
          h2 ▸ Nat.add_lt_add_left hj _
        simp only [↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (hlen1 ▸ Nat.lt_of_lt_of_le hidx0 (Nat.le_add_right _ _)),
          List.getElem?_append_left (hlen0 ▸ hidx0),
          List.getElem?_append_right (by rw [htL]; exact Nat.le_add_right _ j), htL,
          Nat.add_sub_cancel_left]
      · by_cases he2 : k = spBV.toNat
        · subst he2
          simp only [he1, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (hlen1 ▸ Nat.add_lt_add_left hj _),
            List.getElem?_append_right (by rw [hlen0]; exact Nat.le_add_right _ j),
            hlen0, Nat.add_sub_cancel_left]
        · have hge1 : spBV.toNat - 1 < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm he1)
          have hgt : spBV.toNat < k :=
            Nat.lt_of_le_of_ne (Nat.sub_add_cancel hsp0 ▸ hge1) (Ne.symm he2)
          have hge : spBV.toNat * stride + stride ≤ k * stride + j :=
            Nat.le_trans ((Nat.succ_mul spBV.toNat stride).symm ▸ Nat.mul_le_mul_right stride hgt)
              (Nat.le_add_right _ j)
          simp only [he1, he2, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (hlen1 ▸ hge), hlen1, List.getElem?_drop,
            Nat.add_sub_cancel' hge]
  · symm
    have hsp := pwq_array_i8_adj_rows_split (base := base)
      (bs := bs.take ((spBV.toNat - 1) * stride) ++ r0 ++ r1 ++
        bs.drop (spBV.toNat * stride + stride))
      hlen' hsp0 hspR hsEq hprod
    have htk : (bs.take ((spBV.toNat - 1) * stride) ++ r0 ++ r1 ++
        bs.drop (spBV.toNat * stride + stride)).take ((spBV.toNat - 1) * stride) =
        bs.take ((spBV.toNat - 1) * stride) := by
      rw [List.append_assoc, List.append_assoc,
        List.take_append_of_le_length (Nat.le_of_eq htL.symm),
        List.take_of_length_le (Nat.le_of_eq htL)]
    have hm0 : ((bs.take ((spBV.toNat - 1) * stride) ++ r0 ++ r1 ++
        bs.drop (spBV.toNat * stride + stride)).drop ((spBV.toNat - 1) * stride)).take stride =
          r0 := by
      rw [List.append_assoc, List.append_assoc,
        List.drop_append_of_le_length (Nat.le_of_eq htL.symm),
        List.drop_of_length_le (Nat.le_of_eq htL), List.nil_append,
        List.take_append_of_le_length (Nat.le_of_eq hr0.symm),
        List.take_of_length_le (Nat.le_of_eq hr0)]
    have hm1 : ((bs.take ((spBV.toNat - 1) * stride) ++ r0 ++ r1 ++
        bs.drop (spBV.toNat * stride + stride)).drop (spBV.toNat * stride)).take stride = r1 := by
      rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_eq hlen0.symm),
        List.drop_of_length_le (Nat.le_of_eq hlen0), List.nil_append,
        List.take_append_of_le_length (Nat.le_of_eq hr1.symm),
        List.take_of_length_le (Nat.le_of_eq hr1)]
    have hdr : (bs.take ((spBV.toNat - 1) * stride) ++ r0 ++ r1 ++
        bs.drop (spBV.toNat * stride + stride)).drop (spBV.toNat * stride + stride) =
        bs.drop (spBV.toNat * stride + stride) := by
      rw [List.drop_append_of_le_length (Nat.le_of_eq hlen1.symm),
        List.drop_of_length_le (Nat.le_of_eq hlen1), List.nil_append]
    rw [htk, hm0, hm1, hdr] at hsp; exact hsp

theorem pwq_wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m := ⟨ht, he⟩

theorem pwq_wp_group_t {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs m', wp Γ Q X (cont xs) m' → J xs m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) entry) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J hJ

theorem pwq_wp_group_unit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [] → Expr Val Cont rs} {entry : Tup Cont [[]] → Expr Val Cont rs}
    (h : ∀ J : Cont [], (∀ m', wp Γ Q X (cont ()) m' → J () m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) entry) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun m' hm' => hJ () m' hm')

theorem pwq_wp_join_group_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs m', Inv xs m' → J xs m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', Inv xs m' →
      wp Γ Q X ((bodies (J, ())).get Member.here xs) m') :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group Inv hbody hentry

theorem pwq_wp_with_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (h : ∀ m' : Mem 64, m' = m → wp Γ Q X e m') :
    wp Γ Q X e m := h m rfl

/-! ## 3. Direct `PwqEvalDualTopPost` Weak Duality & Verified Safe Screening Bridges -/

private theorem pwq_finSum_partition {p : Nat} {flags : BitVec 64} {compId : Fin p → Nat}
    {nd : PwqNode p} (hwf : PwqNodeWf flags compId nd) (h : Fin p → Rat)
    (h1z : ∀ j : Fin p, nd.raw j = 1#8 → h j = 0)
    (h2z : ∀ j : Fin p, nd.raw j = 2#8 → h j = 0) :
    finSum h =
      finSum (fun j : Fin p => if nd.raw j = 0#8 then h j else 0) +
      finSum (fun g : Fin 64 =>
        if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
          finSum (fun j : Fin p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then h j else 0)
        else 0) := by
  have hsw : finSum (fun g : Fin 64 =>
      if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
        finSum (fun j : Fin p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then h j else 0)
      else 0) =
    finSum (fun j : Fin p => finSum (fun g : Fin 64 =>
      if (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val)
      then h j else 0)) := by
    rw [finSum_swap]; refine finSum_congr fun g => ?_
    by_cases hg : (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true <;> simp [hg, finSum_zero]
  rw [hsw, ← finSum_add]; refine finSum_congr fun j => ?_
  rcases hwf.1 j with h0 | h1 | h2 | ⟨g0, hraw0, hbit0⟩
  · have hno : ∀ g : Fin 64, nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) :=
      fun g heq => (pwq_bv8_3_add_ne g).1 (heq.symm.trans h0)
    have hz : finSum (fun g : Fin 64 =>
        if (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val)
        then h j else 0) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun g => by simp [hno g]), finSum_zero]
    rw [hz, ite_eq_left h0, Rat.add_zero]
  · have hno : ∀ g : Fin 64, nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) :=
      fun g heq => (pwq_bv8_3_add_ne g).2.1 (heq.symm.trans h1)
    have hz : finSum (fun g : Fin 64 =>
        if (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val)
        then h j else 0) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun g => by simp [hno g]), finSum_zero]
    have hne0 : ¬(nd.raw j = 0#8) := by rw [h1]; decide
    rw [hz, ite_eq_right hne0, h1z j h1, Rat.add_zero]
  · have hno : ∀ g : Fin 64, nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) :=
      fun g heq => (pwq_bv8_3_add_ne g).2.2.1 (heq.symm.trans h2)
    have hz : finSum (fun g : Fin 64 =>
        if (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val)
        then h j else 0) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun g => by simp [hno g]), finSum_zero]
    have hne0 : ¬(nd.raw j = 0#8) := by rw [h2]; decide
    rw [hz, ite_eq_right hne0, h2z j h2, Rat.add_zero]
  · have hne0 : ¬(nd.raw j = 0#8) := by rw [hraw0]; exact (pwq_bv8_3_add_ne g0).1
    have hg0t : (((nd.mm >>> g0.val) &&& 1#64) == 1#64) = true := beq_iff_eq.mpr hbit0
    have huniq : finSum (fun g : Fin 64 =>
        if (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true ∧ nd.raw j = BitVec.ofNat 8 (3 + g.val)
        then h j else 0) = finSum (fun g : Fin 64 => if g = g0 then h j else 0) := by
      refine finSum_congr fun g => ?_
      by_cases hgg : g = g0
      · subst hgg; simp [hg0t, hraw0]
      · have hneq : nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) :=
          fun heq => hgg (pwq_bv8_3_add_inj (heq.symm.trans hraw0))
        simp [hgg, hneq]
    rw [huniq, finSum_ite_eq, ite_eq_right hne0, Rat.zero_add]

/-- Core partition decomposition directly from `Spec.pwq_dataFit_fenchel` and `PwqEvalDualTopPost`,
handling BOTH standard and `MIN_EFFECT` modes uniformly. -/
theorem pwq_eval_decomp {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {nComps K : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {nd : PwqNode P.p} {thWs clgWs mmaxWs mcntWs cjWs dhpWs : List (BitVec 64)}
    {muB fitBit dLoBit : BitVec 64} {β : RVec P.p}
    (hValid : PwqValidChannels ch)
    (hwf : PwqNodeWf flags compId nd)
    (hEval : PwqEvalDualTopPost P ch lam0 flags nComps K dmin compId nd thWs muB fitBit dLoBit
      clgWs mmaxWs mcntWs cjWs dhpWs)
    (hfeas : PwqFeas P flags K dmin compId β)
    (hcons : PwqNodeConsistentRaw nd β) :
    let C : Fin P.p → Rat := fun j => f64ValRat (cjWs.getD j.val 0#64)
    let μ := f64ValRat muB
    let f : Fin P.p → Rat := fun j =>
      if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
      else if β j ≠ 0 then C j - lam0 j - μ else 0
    f64ValRat fitBit - ((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) * μ +
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0) -
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then C j else 0) -
      (finSum (fun j : Fin P.p => if nd.raw j = 0#8 then f j else 0) +
       finSum (fun g : Fin 64 =>
         if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
           finSum (fun j : Fin P.p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0)
         else 0)) ≤
      pwqL0Obj P ch lam0 β := by
  intro C μ f
  rcases hEval with ⟨_, hμ, _, _, hTh, hFitLe, _, hC, _, _, _, _⟩
  let θ : RVec P.n := fun i => f64ValRat (thWs.getD i.val 0#64)
  have hfit := pwq_dataFit_fenchel P ch hValid β θ (fun i => (hTh i).2)
  have hmv : dot (P.matVec β) θ = finSum (fun j : Fin P.p => β j * P.xtVec θ j) :=
    unifiedL0_dot_matVec P β θ
  have hcoord : finSum (fun j : Fin P.p => β j * P.xtVec θ j) -
      finSum (fun j : Fin P.p => P.penCoord j (β j) + if β j = 0 then 0 else lam0 j) ≤
      finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j else 0) := by
    rw [← finSum_sub]; refine finSum_le fun j => ?_
    by_cases hz : β j = 0
    · rw [hz, unifiedL0_penCoord_zero P j]; simp [Rat.zero_mul, Rat.add_zero, Rat.sub_self]
    · have hne1 : nd.raw j ≠ 1#8 := fun h1 => hz (hcons.1 j h1)
      have hfc := (hC j hne1).2 (β j) (hfeas.1 j).1 (hfeas.1 j).2 hz
        (fun hme => (hfeas.2.2.1 hme j).resolve_left hz)
      rw [Rat.mul_comm] at hfc
      simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte]
      have h1 := pwq_r_sub_le (pwq_r_ar (c := -P.penCoord j (β j)) hfc) (Rat.le_refl (a := lam0 j))
      have hL : β j * P.xtVec θ j + -P.penCoord j (β j) - lam0 j =
          β j * P.xtVec θ j - (P.penCoord j (β j) + lam0 j) := by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
      have hR : P.penCoord j (β j) + C j + -P.penCoord j (β j) - lam0 j = C j - lam0 j := by
        simp only [Rat.sub_eq_add_neg]
        rw [show P.penCoord j (β j) + C j + -P.penCoord j (β j) + -lam0 j =
            (P.penCoord j (β j) + -P.penCoord j (β j)) + (C j + -lam0 j) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]
      rwa [hL, hR] at h1
  have hbase : f64ValRat fitBit -
      finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j else 0) ≤ pwqL0Obj P ch lam0 β := by
    unfold pwqL0Obj
    have h1 := pwq_r_sub_le (pwq_r_tr hFitLe hfit) hcoord
    rw [hmv] at h1
    have heq : pwqDataFit ch (P.res β) + finSum (fun j => β j * P.xtVec θ j) -
        (finSum (fun j => β j * P.xtVec θ j) -
          finSum (fun j => P.penCoord j (β j) + if β j = 0 then 0 else lam0 j)) =
        pwqDataFit ch (P.res β) +
          finSum (fun j => P.penCoord j (β j) + if β j = 0 then 0 else lam0 j) := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [show pwqDataFit ch (P.res β) + finSum (fun j => β j * P.xtVec θ j) +
            (-finSum (fun j => β j * P.xtVec θ j) +
              finSum (fun j => P.penCoord j (β j) + if β j = 0 then 0 else lam0 j)) =
          pwqDataFit ch (P.res β) +
            finSum (fun j => P.penCoord j (β j) + if β j = 0 then 0 else lam0 j) +
            (finSum (fun j => β j * P.xtVec θ j) + -finSum (fun j => β j * P.xtVec θ j)) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero]
    rwa [heq] at h1
  have hcap : (pwq1CardMode flags K).cap = K := by unfold pwq1CardMode; split <;> rfl
  have hcard : supportCount β ≤ K := by
    have := cardFeas_le_cap hfeas.2.1; rwa [hcap] at this
  have hrem_cnt : finCount (fun j : Fin P.p => decide (nd.raw j ≠ 1#8 ∧ nd.raw j ≠ 2#8 ∧ β j ≠ 0)) =
      supportCount β - finCount (fun j : Fin P.p => nd.raw j == 2#8) := by
    have hsplit : (fun j : Fin P.p => decide (β j ≠ 0)) =
        (fun j : Fin P.p =>
          (nd.raw j == 2#8) || decide (nd.raw j ≠ 1#8 ∧ nd.raw j ≠ 2#8 ∧ β j ≠ 0)) := by
      funext j
      by_cases h2 : nd.raw j = 2#8
      · simp [h2, hcons.2.1 j h2]
      · by_cases h1 : nd.raw j = 1#8
        · simp [h1, hcons.1 j h1]
        · by_cases hz : β j = 0 <;> simp [h1, h2, hz]
    have hdisj : ∀ j : Fin P.p, (nd.raw j == 2#8) = true →
        decide (nd.raw j ≠ 1#8 ∧ nd.raw j ≠ 2#8 ∧ β j ≠ 0) = false := by
      intro j hj; simp only [beq_iff_eq] at hj; simp [hj]
    have hadd := finCount_add_disjoint (fun j : Fin P.p => nd.raw j == 2#8)
      (fun j : Fin P.p => decide (nd.raw j ≠ 1#8 ∧ nd.raw j ≠ 2#8 ∧ β j ≠ 0)) hdisj
    have hsupp : supportCount β = finCount (fun j : Fin P.p => decide (β j ≠ 0)) := by
      unfold supportCount; refine finCount_congr fun j => ?_
      by_cases hz : β j = 0 <;> simp [hz]
    rw [hsupp, hsplit, hadd, Nat.add_sub_cancel_left]
  have hmu_term :
      (finCount (fun j : Fin P.p => decide (nd.raw j ≠ 1#8 ∧ nd.raw j ≠ 2#8 ∧ β j ≠ 0)) : Rat) * μ ≤
        ((K - finCount (fun j : Fin P.p => nd.raw j == 2#8) : Nat) : Rat) * μ :=
    Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (hrem_cnt ▸ Nat.sub_le_sub_right hcard _)) hμ
  have hsum_eq :
      finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j else 0) =
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then C j else 0) -
      finSum (fun j : Fin P.p => if nd.raw j = 2#8 then lam0 j else 0) +
      finSum f +
      (finCount (fun j : Fin P.p =>
        decide (nd.raw j ≠ 1#8 ∧ nd.raw j ≠ 2#8 ∧ β j ≠ 0)) : Rat) * μ := by
    rw [finCount_cast_rat,
      show finSum (fun j : Fin P.p =>
          if decide (nd.raw j ≠ 1#8 ∧ nd.raw j ≠ 2#8 ∧ β j ≠ 0) = true then (1 : Rat) else 0) * μ =
        finSum (fun j : Fin P.p =>
          if decide (nd.raw j ≠ 1#8 ∧ nd.raw j ≠ 2#8 ∧ β j ≠ 0) = true then μ else 0) from by
        rw [Rat.mul_comm, ← finSum_mul_left]
        refine finSum_congr fun _ => by split <;> simp [Rat.mul_one, Rat.mul_zero]]
    rw [← finSum_sub, ← finSum_add, ← finSum_add]
    refine finSum_congr fun j => ?_; dsimp only [f]
    by_cases h1 : nd.raw j = 1#8
    · have hne2 : nd.raw j ≠ 2#8 := by rw [h1]; decide
      simp [hne2, hcons.1 j h1, pwq_r_sub_zero, Rat.add_zero]
    · by_cases h2 : nd.raw j = 2#8
      · simp [h2, hcons.2.1 j h2, Rat.add_zero]
      · by_cases hz : β j = 0
        · simp [h1, h2, hz, pwq_r_sub_zero, Rat.add_zero]
        · simp only [h1, h2, hz, ↓reduceIte, ne_eq, not_false_eq_true, and_self,
            decide_eq_true_eq, pwq_r_sub_zero, Rat.zero_add, Rat.sub_add_cancel]
  rw [pwq_finSum_partition hwf f (fun j h1 => by dsimp only [f]; simp [h1])
    (fun j h2 => by dsimp only [f]; simp [h2])] at hsum_eq
  rw [hsum_eq] at hbase
  have h1 := pwq_r_sub_le (Rat.le_refl (a := f64ValRat fitBit))
    (pwq_r_al (c := finSum (fun j => if nd.raw j = 2#8 then C j else 0) -
      finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
      (finSum (fun j => if nd.raw j = 0#8 then f j else 0) +
       finSum (fun g : Fin 64 =>
         if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
           finSum (fun j => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0)
         else 0))) hmu_term)
  have heq : f64ValRat fitBit - (finSum (fun j => if nd.raw j = 2#8 then C j else 0) -
      finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) +
      (finSum (fun j => if nd.raw j = 0#8 then f j else 0) +
       finSum (fun g : Fin 64 =>
         if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
           finSum (fun j => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0)
         else 0)) +
      ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * μ) =
      f64ValRat fitBit - ((K - finCount (fun j => nd.raw j == 2#8) : Nat) : Rat) * μ +
      finSum (fun j => if nd.raw j = 2#8 then lam0 j else 0) -
      finSum (fun j => if nd.raw j = 2#8 then C j else 0) -
      (finSum (fun j => if nd.raw j = 0#8 then f j else 0) +
       finSum (fun g : Fin 64 =>
         if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
           finSum (fun j => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0)
         else 0)) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  rw [heq] at h1
  exact pwq_r_tr h1 hbase

private theorem pwq_eval_combine {dLo fit muK lam1 c1 mpNeg ub uSum mpSum obj δ : Rat}
    (hdec : fit - muK + lam1 - c1 - (uSum + mpSum) ≤ obj)
    (hsum : uSum + mpSum ≤ ub - mpNeg - δ)
    (hDbd : dLo ≤ fit - muK + lam1 + mpNeg - (c1 + ub)) : dLo + δ ≤ obj := by
  have h1 := pwq_r_sub_le (Rat.le_refl (a := fit - muK + lam1 - c1)) hsum
  have heq : fit - muK + lam1 - c1 - (ub - mpNeg - δ) =
      fit - muK + lam1 + mpNeg - (c1 + ub) + δ := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  rw [heq] at h1
  exact pwq_r_tr (pwq_r_ar hDbd) (pwq_r_tr h1 hdec)

private theorem pwq_std_sum_split {p : Nat} {flags : BitVec 64} {compId : Fin p → Nat}
    {nd : PwqNode p} (hwf : PwqNodeWf flags compId nd) (C D lam0 : Fin p → Rat) (μ : Rat) :
    finSum (fun j : Fin p =>
      if nd.raw j = 1#8 then 0
      else if nd.raw j = 2#8 then C j
      else if nd.raw j = 0#8 then D j
      else max 0 (C j - lam0 j - μ)) =
    finSum (fun j : Fin p => if nd.raw j = 2#8 then C j else 0) +
    (finSum (fun j : Fin p => if nd.raw j = 0#8 then D j else 0) +
     finSum (fun g : Fin 64 =>
       if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
         finSum (fun j : Fin p =>
           if nd.raw j = BitVec.ofNat 8 (3 + g.val) then max 0 (C j - lam0 j - μ) else 0)
       else 0)) := by
  let tail : Fin p → Rat := fun j =>
    if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
    else if nd.raw j = 0#8 then D j else max 0 (C j - lam0 j - μ)
  have h1 : finSum (fun j : Fin p =>
      if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then C j
      else if nd.raw j = 0#8 then D j else max 0 (C j - lam0 j - μ)) =
      finSum (fun j : Fin p => if nd.raw j = 2#8 then C j else 0) + finSum tail := by
    rw [← finSum_add]; refine finSum_congr fun j => ?_; dsimp only [tail]
    by_cases h1 : nd.raw j = 1#8
    · simp [h1, Rat.add_zero]
    · by_cases h2 : nd.raw j = 2#8
      · simp [h2, Rat.add_zero]
      · simp only [h1, h2, ↓reduceIte, Rat.zero_add]
  rw [h1, pwq_finSum_partition hwf tail (fun j h1j => by dsimp only [tail]; simp [h1j])
    (fun j h2j => by dsimp only [tail]; simp [h2j])]
  have hU : finSum (fun j : Fin p => if nd.raw j = 0#8 then tail j else 0) =
      finSum (fun j : Fin p => if nd.raw j = 0#8 then D j else 0) := by
    refine finSum_congr fun j => ?_; dsimp only [tail]
    by_cases h0 : nd.raw j = 0#8
    · simp [h0]
    · simp [h0]
  have hM : finSum (fun g : Fin 64 =>
        if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
          finSum (fun j : Fin p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then tail j else 0)
        else 0) =
      finSum (fun g : Fin 64 =>
        if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
          finSum (fun j : Fin p =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) then max 0 (C j - lam0 j - μ) else 0)
        else 0) := by
    refine finSum_congr fun g => ?_
    by_cases hg : (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true
    · simp only [hg, ↓reduceIte]; refine finSum_congr fun j => ?_; dsimp only [tail]
      by_cases hmj : nd.raw j = BitVec.ofNat 8 (3 + g.val)
      · have hne := pwq_bv8_3_add_ne g
        simp [hmj, hne.1, hne.2.1, hne.2.2.1]
      · simp [hmj]
    · simp [hg]
  rw [hU, hM]

private theorem pwq_std_mp_bound {p : Nat} {lam0 C : Fin p → Rat} {nd : PwqNode p}
    {mpMax : Fin 64 → Rat} (μ : Rat) {β : RVec p}
    (hcons : PwqNodeConsistentRaw nd β)
    (hmp : ∀ g : Fin 64, (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true →
      ∀ j : Fin p, nd.raw j = BitVec.ofNat 8 (3 + g.val) → C j - lam0 j ≤ mpMax g) :
    let f : Fin p → Rat := fun j =>
      if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
      else if β j ≠ 0 then C j - lam0 j - μ else 0
    finSum (fun g : Fin 64 =>
      if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
        finSum (fun j : Fin p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0)
      else 0) ≤
    finSum (fun g : Fin 64 =>
      if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
        finSum (fun j : Fin p =>
          if nd.raw j = BitVec.ofNat 8 (3 + g.val) then max 0 (C j - lam0 j - μ) else 0)
      else 0) -
    finSum (fun g : Fin 64 =>
      if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then max 0 (μ - mpMax g) else 0) := by
  intro f; rw [← finSum_sub]; refine finSum_le fun g => ?_
  by_cases hg : (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true
  · simp only [hg, ↓reduceIte]
    by_cases hlt : mpMax g < μ
    · obtain ⟨j0, hmp0, hnz0⟩ := hcons.2.2 g (beq_iff_eq.mp hg)
      have hne := pwq_bv8_3_add_ne g
      have hsum_le : finSum (fun j : Fin p =>
          if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0) ≤ mpMax g - μ := by
        have h1 := finSum_le
          (f := fun j => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0)
          (g := fun j => if j = j0 then mpMax g - μ else 0) fun j => by
          by_cases hj : j = j0
          · subst hj; dsimp only [f]; simp only [hmp0, hne.2.1, hne.2.2.1, hnz0, ne_eq,
              not_false_eq_true, ↓reduceIte]
            exact pwq_r_sub_le (hmp g hg j hmp0) Rat.le_refl
          · simp only [hj, ↓reduceIte]
            by_cases hrj : nd.raw j = BitVec.ofNat 8 (3 + g.val)
            · simp only [hrj, ↓reduceIte]
              by_cases hz : β j = 0
              · dsimp only [f]; simp [hrj, hz]
              · dsimp only [f]; simp only [hrj, hne.2.1, hne.2.2.1, hz, ne_eq,
                  not_false_eq_true, ↓reduceIte]
                exact pwq_r_tr (pwq_r_sub_le (hmp g hg j hrj) Rat.le_refl)
                  (pwq_r_sub_np (Rat.le_of_lt hlt))
            · simp [hrj]
        rwa [finSum_ite_eq] at h1
      have hnn : 0 ≤ finSum (fun j : Fin p =>
          if nd.raw j = BitVec.ofNat 8 (3 + g.val) then max 0 (C j - lam0 j - μ) else 0) :=
        finSum_nonneg fun j => by
          by_cases hrj : nd.raw j = BitVec.ofNat 8 (3 + g.val)
          · simp [hrj, pwq_r_max0_ge_l]
          · simp [hrj]
      rw [pwq_r_max0_eq_of_le (pwq_r_sub_nn (Rat.le_of_lt hlt))]
      have h1 := pwq_r_sub_le hnn (Rat.le_refl (a := μ - mpMax g))
      have heq : 0 - (μ - mpMax g) = mpMax g - μ := by
        simp only [Rat.sub_eq_add_neg, Rat.zero_add, Rat.neg_add, Rat.neg_neg]; ac_rfl
      rw [heq] at h1; exact pwq_r_tr hsum_le h1
    · rw [pwq_r_max0_eq_zero (pwq_r_sub_np (Rat.not_lt.mp hlt)), pwq_r_sub_zero]
      refine finSum_le fun j => ?_
      by_cases hrj : nd.raw j = BitVec.ofNat 8 (3 + g.val)
      · have hne := pwq_bv8_3_add_ne g
        simp only [hrj, ↓reduceIte]; dsimp only [f]
        by_cases hz : β j = 0
        · simp [hrj, hne.2.1, hne.2.2.1, hz, pwq_r_max0_ge_l]
        · simp [hrj, hne.2.1, hne.2.2.1, hz, pwq_r_max0_ge_r]
      · simp [hrj]
  · simp [hg, Rat.sub_self]

private theorem pwq_comp_mp_bound {p : Nat} {flags : BitVec 64} {compId : Fin p → Nat}
    {lam0 C : Fin p → Rat} {nd : PwqNode p} {mpMax : Fin 64 → Rat} (μ : Rat) {β : RVec p}
    (hcd : pwq1HasCompDist flags = true) (hwf : PwqNodeWf flags compId nd)
    (hcomp : PwqCompDisjointFeasNat compId β) (hcons : PwqNodeConsistentRaw nd β)
    (hmp : ∀ g : Fin 64, (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true →
      ∀ j : Fin p, nd.raw j = BitVec.ofNat 8 (3 + g.val) → C j - lam0 j ≤ mpMax g) :
    let f : Fin p → Rat := fun j =>
      if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
      else if β j ≠ 0 then C j - lam0 j - μ else 0
    finSum (fun g : Fin 64 =>
      if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
        finSum (fun j : Fin p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then f j else 0)
      else 0) ≤
    finSum (fun g : Fin 64 =>
      if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then max 0 (mpMax g - μ) else 0) -
    finSum (fun g : Fin 64 =>
      if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then max 0 (μ - mpMax g) else 0) := by
  intro f; rw [← finSum_sub]; refine finSum_le fun g => ?_
  by_cases hg : (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true
  · simp only [hg, ↓reduceIte, pwq_r_max_sub_max]
    obtain ⟨j0, hmp0, hnz0⟩ := hcons.2.2 g (beq_iff_eq.mp hg)
    have hne := pwq_bv8_3_add_ne g
    rw [finSum_congr (g := fun j => if j = j0 then f j0 else 0) (fun j => by
      by_cases hj : j = j0
      · subst hj; simp [hmp0]
      · simp only [hj, ↓reduceIte]
        by_cases hrj : nd.raw j = BitVec.ofNat 8 (3 + g.val)
        · have hz := (hcomp j j0 hj (hwf.2 hcd g j j0 hrj hmp0)).resolve_right hnz0
          dsimp only [f]; simp [hrj, hz]
        · simp [hrj]), finSum_ite_eq]
    dsimp only [f]; simp only [hmp0, hne.2.1, hne.2.2.1, hnz0, ne_eq, not_false_eq_true, ↓reduceIte]
    exact pwq_r_sub_le (hmp g hg j0 hmp0) Rat.le_refl
  · simp [hg, Rat.sub_self]

private theorem pwq_comp_undec_part {p nComps : Nat} {compId : Fin p → Nat}
    (hCid : ∀ j : Fin p, compId j < nComps) (nd : PwqNode p) (f : Fin p → Rat) :
    finSum (fun j : Fin p => if nd.raw j = 0#8 then f j else 0) =
    finSum (fun c : Fin nComps =>
      finSum (fun j : Fin p =>
        if compId j = c.val then (if nd.raw j = 0#8 then f j else 0) else 0)) := by
  rw [finSum_swap]; refine finSum_congr fun j => ?_
  let cj : Fin nComps := ⟨compId j, hCid j⟩
  rw [finSum_congr (g := fun c : Fin nComps =>
      if c = cj then (if nd.raw j = 0#8 then f j else 0) else 0)
    (fun c => by
      by_cases h : c = cj
      · subst h; simp [cj]
      · have hne : compId j ≠ c.val := fun hv => h (Fin.ext hv.symm)
        simp [h, hne]), finSum_ite_eq]

private theorem pwq_comp_undec_bound {p nComps : Nat} {compId : Fin p → Nat}
    {lam0 C : Fin p → Rat} {nd : PwqNode p} {clG : Nat → Rat} (μ : Rat) {β : RVec p}
    (hCid : ∀ j : Fin p, compId j < nComps) (hcomp : PwqCompDisjointFeasNat compId β)
    (hcl : ∀ c : Fin nComps, 0 ≤ clG c.val ∧
      ∀ j : Fin p, compId j = c.val → nd.raw j = 0#8 → β j ≠ 0 → C j - lam0 j - μ ≤ clG c.val) :
    let f : Fin p → Rat := fun j =>
      if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
      else if β j ≠ 0 then C j - lam0 j - μ else 0
    finSum (fun j : Fin p => if nd.raw j = 0#8 then f j else 0) ≤
      finSum (fun c : Fin nComps => clG c.val) := by
  intro f; rw [pwq_comp_undec_part hCid nd f]; refine finSum_le fun c => ?_
  by_cases hex : ∃ j0 : Fin p, compId j0 = c.val ∧ nd.raw j0 = 0#8 ∧ β j0 ≠ 0
  · obtain ⟨j0, hcj0, hu0, hnz0⟩ := hex
    rw [finSum_congr (g := fun j => if j = j0 then f j0 else 0) (fun j => by
      by_cases hj : j = j0
      · subst hj; simp [hcj0, hu0]
      · simp only [hj, ↓reduceIte]
        by_cases hcj : compId j = c.val
        · have hz := (hcomp j j0 hj (hcj.trans hcj0.symm)).resolve_right hnz0
          dsimp only [f]; simp [hcj, hz]
        · simp [hcj]), finSum_ite_eq]
    have hn1 : nd.raw j0 ≠ 1#8 := by rw [hu0]; decide
    have hn2 : nd.raw j0 ≠ 2#8 := by rw [hu0]; decide
    dsimp only [f]; simp only [hn1, hn2, hnz0, ne_eq, not_false_eq_true, ↓reduceIte]
    exact (hcl c).2 j0 hcj0 hu0 hnz0
  · rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
      by_cases hcj : compId j = c.val
      · by_cases hu : nd.raw j = 0#8
        · by_cases hz : β j = 0
          · dsimp only [f]; simp [hcj, hu, hz]
          · exact False.elim (hex ⟨j, hcj, hu, hz⟩)
        · simp [hcj, hu]
      · simp [hcj]), finSum_zero]
    exact (hcl c).1

private theorem pwq_r_add_sub_shift {a b c d e f : Rat}
    (h1 : a ≤ c - f) (h2 : b ≤ d - e) : a + b ≤ (c + d) - e - f := by
  have h := pwq_r_add_le h1 h2
  have heq : c - f + (d - e) = c + d - e - f := by simp only [Rat.sub_eq_add_neg]; ac_rfl
  rwa [heq] at h

private theorem pwq_r_add_sub_shift_r {a b c d e f : Rat}
    (h1 : a ≤ c) (h2 : b ≤ d - e - f) : a + b ≤ (c + d) - e - f := by
  have h := pwq_r_add_le h1 h2
  have heq : c + (d - e - f) = c + d - e - f := by simp only [Rat.sub_eq_add_neg]; ac_rfl
  rwa [heq] at h

private theorem pwq_r_add_sub_zero {a b c d e : Rat}
    (h1 : a ≤ c) (h2 : b ≤ d - e) : a + b ≤ (c + d) - e - 0 := by
  rw [pwq_r_sub_zero]
  have h := pwq_r_add_le h1 h2
  have heq : c + (d - e) = c + d - e := by simp only [Rat.sub_eq_add_neg]; ac_rfl
  rwa [heq] at h

private theorem pwq_r_dlo_reassoc {a b c d e : Rat}
    (h : a ≤ b - ((c + d) + e)) : a ≤ b - (c + (d + e)) := by
  rwa [Rat.add_assoc c d e] at h

/-- Full weak duality directly from `PwqEvalDualTopPost` (standard AND `COMP_DISTINCT`, with or
without `MIN_EFFECT`, with outward-rounded `dhp_buf`). -/
theorem pwq_eval_dual_top_weak_duality {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {nComps K : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {nd : PwqNode P.p} {thWs clgWs mmaxWs mcntWs cjWs dhpWs : List (BitVec 64)}
    {muB fitBit dLoBit : BitVec 64} {β : RVec P.p}
    (hValid : PwqValidProb P ch lam0 flags nComps compId)
    (hwf : PwqNodeWf flags compId nd)
    (hEval : PwqEvalDualTopPost P ch lam0 flags nComps K dmin compId nd thWs muB fitBit dLoBit
      clgWs mmaxWs mcntWs cjWs dhpWs)
    (hfeas : PwqFeas P flags K dmin compId β)
    (hcons : PwqNodeConsistentRaw nd β) :
    f64ValRat dLoBit ≤ pwqL0Obj P ch lam0 β := by
  have hdec := pwq_eval_decomp hValid.2.2.2.1 hwf hEval hfeas hcons
  dsimp only at hdec
  rcases hEval with ⟨_, _, _, _, _, _, _, _, hD, hMp, hCl, hDlo⟩
  dsimp only at hD hMp hCl hDlo
  by_cases hcd : pwq1HasCompDist flags = true
  · rw [ite_eq_left hcd] at hDlo
    have hVcd := hValid.2.2.2.2.2; rw [ite_eq_left hcd] at hVcd
    have hU := pwq_comp_undec_bound
      (C := fun j : Fin P.p => f64ValRat (cjWs.getD j.val 0#64))
      (clG := fun c => f64ValRat (clgWs.getD c 0#64))
      (f64ValRat muB) hVcd.2.2 (hfeas.2.2.2 hcd)
      (fun c => ⟨(hCl hcd c.val c.isLt).2.1, fun j hcj hu _ =>
        pwq_r_tr (hD j hu).2.2 ((hCl hcd c.val c.isLt).2.2 j hcj hu)⟩)
    dsimp only at hU
    have hM := pwq_comp_mp_bound
      (C := fun j : Fin P.p => f64ValRat (cjWs.getD j.val 0#64))
      (mpMax := fun g : Fin 64 => f64ValRat (mmaxWs.getD g.val 0#64))
      (f64ValRat muB) hcd hwf (hfeas.2.2.2 hcd) hcons
      (fun g hg j hmj => (hMp g hg).2.2 j hmj)
    dsimp only at hM
    have hcomb := pwq_eval_combine (δ := 0) hdec (pwq_r_add_sub_zero hU hM)
      (pwq_r_dlo_reassoc hDlo)
    rwa [Rat.add_zero] at hcomb
  · rw [ite_eq_right hcd] at hDlo
    rw [pwq_std_sum_split hwf (fun j => f64ValRat (cjWs.getD j.val 0#64))
      (fun j => f64ValRat (dhpWs.getD j.val 0#64)) lam0 (f64ValRat muB)] at hDlo
    have hU : finSum (fun j : Fin P.p => if nd.raw j = 0#8 then
          (if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
           else if β j ≠ 0 then f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB
           else 0) else 0) ≤
        finSum (fun j : Fin P.p =>
          if nd.raw j = 0#8 then f64ValRat (dhpWs.getD j.val 0#64) else 0) :=
      finSum_le fun j => by
        by_cases hu : nd.raw j = 0#8
        · have hn1 : (0#8 : BitVec 8) ≠ 1#8 := by decide
          have hn2 : (0#8 : BitVec 8) ≠ 2#8 := by decide
          simp only [hu, hn1, hn2, ↓reduceIte]
          by_cases hz : β j = 0
          · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]; exact (hD j hu).2.1
          · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte]; exact (hD j hu).2.2
        · simp only [hu, ↓reduceIte]; exact Rat.le_refl
    have hM := pwq_std_mp_bound
      (C := fun j : Fin P.p => f64ValRat (cjWs.getD j.val 0#64))
      (mpMax := fun g : Fin 64 => f64ValRat (mmaxWs.getD g.val 0#64))
      (f64ValRat muB) hcons (fun g hg j hmj => (hMp g hg).2.2 j hmj)
    dsimp only at hM
    have hcomb := pwq_eval_combine (δ := 0) hdec (pwq_r_add_sub_zero hU hM) hDlo
    rwa [Rat.add_zero] at hcomb

/-- `OP_DUAL_PRUNE` preserves `PwqPoolInv` by popping the pruned top node. -/
theorem pwq_poolInv_dual_prune {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd : PwqNode P.p} {rest : List (PwqNode P.p)} {dLo : Rat}
    (hInv : PwqPoolInv P ch lam0 flags K dmin compId M pool tol (nd :: rest))
    (hfull : pool.len = M) (hM : 0 < M)
    (hWd : ∀ β : RVec P.p, PwqFeas P flags K dmin compId β → PwqNodeConsistentRaw nd β →
      dLo ≤ pwqL0Obj P ch lam0 β)
    (hGap : pool.pHi (M - 1) - dLo ≤ tol) :
    PwqPoolInv P ch lam0 flags K dmin compId M pool tol rest := by
  refine ⟨hInv.1, fun x hx => hInv.2.1 x (List.mem_cons_of_mem _ hx), fun β hβ => ?_⟩
  rcases hInv.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | h3
  · exact Or.inl h1
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact Or.inr (Or.inr ⟨hfull, hM,
        pwq_r_tr (pwq_r_sub_le Rat.le_refl (hWd β hβ hcons)) hGap⟩)
    · exact Or.inr (Or.inl ⟨x, hr, hcons⟩)
  · exact Or.inr (Or.inr h3)

/-- `OP_CLOSE_LEAF` (same-support match `hit_a < pool.len`) preserves `PwqPoolInv`. -/
theorem pwq_poolInv_close_leaf_hit {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd : PwqNode P.p} {rest : List (PwqNode P.p)} {hitA : Nat} {dLo : Rat}
    (hInv : PwqPoolInv P ch lam0 flags K dmin compId M pool tol (nd :: rest))
    (hHitLt : hitA < pool.len)
    (hAllFixed : ∀ j : Fin P.p, nd.raw j = 1#8 ∨ nd.raw j = 2#8)
    (hHitCons : ∀ j : Fin P.p,
      (nd.raw j = 1#8 → pool.beta hitA j = 0) ∧ (nd.raw j = 2#8 → pool.beta hitA j ≠ 0))
    (hWd : ∀ β : RVec P.p, PwqFeas P flags K dmin compId β → PwqNodeConsistentRaw nd β →
      dLo ≤ pwqL0Obj P ch lam0 β)
    (hGap : pool.pHi hitA - dLo ≤ tol) :
    PwqPoolInv P ch lam0 flags K dmin compId M pool tol rest := by
  refine ⟨hInv.1, fun x hx => hInv.2.1 x (List.mem_cons_of_mem _ hx), fun β hβ => ?_⟩
  rcases hInv.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | h3
  · exact Or.inl h1
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · refine Or.inl ⟨hitA, hHitLt, ?_,
        pwq_r_tr (pwq_r_sub_le Rat.le_refl (hWd β hβ hcons)) hGap⟩
      intro j
      rcases hAllFixed j with h1 | h2
      · simp [hcons.1 j h1, (hHitCons j).1 h1]
      · simp [hcons.2.1 j h2, (hHitCons j).2 h2]
    · exact Or.inr (Or.inl ⟨x, hr, hcons⟩)
  · exact Or.inr (Or.inr h3)

/-- Monotonic node refinement relation across `pwq1_step_screen`. -/
@[expose] def PwqScreenRefine {p : Nat} (ndA ndB : PwqNode p) : Prop :=
  (∀ j : Fin p, ndA.raw j = 1#8 → ndB.raw j = 1#8) ∧
  (∀ j : Fin p, ndA.raw j = 2#8 → ndB.raw j = 2#8) ∧
  (∀ j : Fin p, ndB.raw j = 0#8 → ndA.raw j = 0#8) ∧
  (∀ g : Fin 64, ((ndA.mm >>> g.val) &&& 1#64) = 1#64 →
    ((ndB.mm >>> g.val) &&& 1#64) = 1#64 ∧
    ∀ j : Fin p, ndB.raw j = BitVec.ofNat 8 (3 + g.val) →
      ndA.raw j = BitVec.ofNat 8 (3 + g.val))

theorem pwqScreenRefine_refl {p : Nat} (nd : PwqNode p) : PwqScreenRefine nd nd :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ hg => ⟨hg, fun _ h => h⟩⟩

theorem pwqScreenRefine_trans {p : Nat} {a b c : PwqNode p}
    (hab : PwqScreenRefine a b) (hbc : PwqScreenRefine b c) : PwqScreenRefine a c :=
  ⟨fun j h => hbc.1 j (hab.1 j h), fun j h => hbc.2.1 j (hab.2.1 j h),
   fun j h => hab.2.2.1 j (hbc.2.2.1 j h),
   fun g hg =>
     let ⟨hgb, hjb⟩ := hab.2.2.2 g hg
     let ⟨hgc, hjc⟩ := hbc.2.2.2 g hgb
     ⟨hgc, fun j hj => hjb j (hjc j hj)⟩⟩

theorem pwqScreenRefine_consistent {p : Nat} {nd0 ndCur : PwqNode p} {β : RVec p}
    (href : PwqScreenRefine nd0 ndCur) (hcons : PwqNodeConsistentRaw ndCur β) :
    PwqNodeConsistentRaw nd0 β :=
  ⟨fun j h1 => hcons.1 j (href.1 j h1), fun j h2 => hcons.2.1 j (href.2.1 j h2),
   fun g hg => by
     obtain ⟨hgCur, hjBack⟩ := href.2.2.2 g hg
     obtain ⟨j, hjCur, hnz⟩ := hcons.2.2 g hgCur
     exact ⟨j, hjBack j hjCur, hnz⟩⟩

private theorem pwq_contra_gap {uM dLo g obj δ : Rat}
    (hGap : uM - dLo ≤ g) (hU : obj ≤ uM) (hD : dLo + δ ≤ obj) (hscr : g < δ) : False := by
  have h1 : uM - dLo < δ := pwq_r_le_lt hGap hscr
  have h2 := Rat.add_lt_add_right (c := dLo).mpr h1
  rw [Rat.sub_add_cancel, Rat.add_comm δ dLo] at h2
  exact Rat.not_le.mpr (pwq_r_lt_le h2 hD) hU

/-- Screening Rule 0 (`FIX0`): valid for both `!comp_d` and `comp_d`, and with `MIN_EFFECT`. -/
theorem pwq_eval_screen_fix0 {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {nComps K : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {nd : PwqNode P.p} {thWs clgWs mmaxWs mcntWs cjWs dhpWs : List (BitVec 64)}
    {muB fitBit dLoBit : BitVec 64} {uM G : Rat} {β : RVec P.p}
    (hValid : PwqValidProb P ch lam0 flags nComps compId)
    (hwf : PwqNodeWf flags compId nd)
    (hEval : PwqEvalDualTopPost P ch lam0 flags nComps K dmin compId nd thWs muB fitBit dLoBit
      clgWs mmaxWs mcntWs cjWs dhpWs)
    (hGap : uM - f64ValRat dLoBit ≤ G)
    (hfeas : PwqFeas P flags K dmin compId β)
    (hcons : PwqNodeConsistentRaw nd β)
    (hObj : pwqL0Obj P ch lam0 β ≤ uM)
    (j0 : Fin P.p) (hu0 : nd.raw j0 = 0#8)
    (hscr : f64ValRat (cjWs.getD j0.val 0#64) + G < lam0 j0 + f64ValRat muB) :
    β j0 = 0 := Classical.byContradiction fun hnz0 => by
  have hdec := pwq_eval_decomp hValid.2.2.2.1 hwf hEval hfeas hcons
  dsimp only at hdec
  rcases hEval with ⟨_, _, _, _, _, _, _, _, hD, hMp, hCl, hDlo⟩
  dsimp only at hD hMp hCl hDlo
  let δ := lam0 j0 + f64ValRat muB - f64ValRat (cjWs.getD j0.val 0#64)
  have hscr' : G < δ := by
    have h := Rat.add_lt_add_right (c := -f64ValRat (cjWs.getD j0.val 0#64)).mpr hscr
    rwa [Rat.add_comm (f64ValRat (cjWs.getD j0.val 0#64)), Rat.add_assoc, Rat.add_neg_cancel,
      Rat.add_zero, ← Rat.sub_eq_add_neg] at h
  have hf_j0 : (if nd.raw j0 = 1#8 then 0 else if nd.raw j0 = 2#8 then 0
      else if β j0 ≠ 0 then f64ValRat (cjWs.getD j0.val 0#64) - lam0 j0 - f64ValRat muB
      else 0) = -δ := by
    simp only [hu0, hnz0, ne_eq, not_false_eq_true, ↓reduceIte]
    change f64ValRat (cjWs.getD j0.val 0#64) - lam0 j0 - f64ValRat muB = -δ
    dsimp only [δ]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  by_cases hcd : pwq1HasCompDist flags = true
  · rw [ite_eq_left hcd] at hDlo
    have hVcd := hValid.2.2.2.2.2; rw [ite_eq_left hcd] at hVcd
    let c0 : Fin nComps := ⟨compId j0, hVcd.2.2 j0⟩
    have hU : finSum (fun j : Fin P.p => if nd.raw j = 0#8 then
          (if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
           else if β j ≠ 0 then f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB
           else 0) else 0) ≤
        finSum (fun c : Fin nComps => f64ValRat (clgWs.getD c.val 0#64)) - δ := by
      let f : Fin P.p → Rat := fun j =>
        if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
        else if β j ≠ 0 then f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB else 0
      rw [pwq_comp_undec_part hVcd.2.2 nd f,
        show finSum (fun c : Fin nComps => f64ValRat (clgWs.getD c.val 0#64)) - δ =
          finSum (fun c : Fin nComps =>
            f64ValRat (clgWs.getD c.val 0#64) - if c = c0 then δ else 0) from by
          rw [finSum_sub, finSum_ite_eq]]
      refine finSum_le fun c => ?_
      by_cases hc : c = c0
      · subst hc; simp only [↓reduceIte]
        rw [finSum_congr (g := fun j => if j = j0 then f j0 else 0) (fun j => by
          by_cases hj : j = j0
          · subst hj; simp [c0, hu0]
          · simp only [hj, ↓reduceIte]
            by_cases hcj : compId j = c0.val
            · have hz := (hfeas.2.2.2 hcd j j0 hj hcj).resolve_right hnz0
              dsimp only [f]; simp [hcj, hz]
            · simp [hcj]), finSum_ite_eq]
        change (if nd.raw j0 = 1#8 then 0 else if nd.raw j0 = 2#8 then 0
          else if β j0 ≠ 0 then f64ValRat (cjWs.getD j0.val 0#64) - lam0 j0 - f64ValRat muB
          else 0) ≤ _
        rw [hf_j0]
        have h1 := pwq_r_sub_le (hCl hcd c0.val c0.isLt).2.1 (Rat.le_refl (a := δ))
        rwa [Rat.sub_eq_add_neg, Rat.zero_add] at h1
      · simp only [hc, ↓reduceIte, pwq_r_sub_zero]
        by_cases hex : ∃ j1 : Fin P.p, compId j1 = c.val ∧ nd.raw j1 = 0#8 ∧ β j1 ≠ 0
        · obtain ⟨j1, hcj1, hu1, hnz1⟩ := hex
          rw [finSum_congr (g := fun j => if j = j1 then f j1 else 0) (fun j => by
            by_cases hj : j = j1
            · subst hj; simp [hcj1, hu1]
            · simp only [hj, ↓reduceIte]
              by_cases hcj : compId j = c.val
              · have hz := (hfeas.2.2.2 hcd j j1 hj (hcj.trans hcj1.symm)).resolve_right hnz1
                dsimp only [f]; simp [hcj, hz]
              · simp [hcj]), finSum_ite_eq]
          dsimp only [f]; simp only [hu1, hnz1, ne_eq, not_false_eq_true, ↓reduceIte]
          change f64ValRat (cjWs.getD j1.val 0#64) - lam0 j1 - f64ValRat muB ≤ _
          exact pwq_r_tr (hD j1 hu1).2.2 ((hCl hcd c.val c.isLt).2.2 j1 hcj1 hu1)
        · rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
            by_cases hcj : compId j = c.val
            · by_cases hu : nd.raw j = 0#8
              · by_cases hz : β j = 0
                · dsimp only [f]; simp [hcj, hu, hz]
                · exact False.elim (hex ⟨j, hcj, hu, hz⟩)
              · simp [hcj, hu]
            · simp [hcj]), finSum_zero]
          exact (hCl hcd c.val c.isLt).2.1
    have hM := pwq_comp_mp_bound
      (C := fun j : Fin P.p => f64ValRat (cjWs.getD j.val 0#64))
      (mpMax := fun g : Fin 64 => f64ValRat (mmaxWs.getD g.val 0#64))
      (f64ValRat muB) hcd hwf (hfeas.2.2.2 hcd) hcons (fun g hg j hmj => (hMp g hg).2.2 j hmj)
    dsimp only at hM
    have hDlift := pwq_eval_combine (δ := δ) hdec (pwq_r_add_sub_shift hU hM)
      (pwq_r_dlo_reassoc hDlo)
    exact pwq_contra_gap hGap hObj hDlift hscr'
  · rw [ite_eq_right hcd] at hDlo
    rw [pwq_std_sum_split hwf (fun j => f64ValRat (cjWs.getD j.val 0#64))
      (fun j => f64ValRat (dhpWs.getD j.val 0#64)) lam0 (f64ValRat muB)] at hDlo
    have hU : finSum (fun j : Fin P.p => if nd.raw j = 0#8 then
          (if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
           else if β j ≠ 0 then f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB
           else 0) else 0) ≤
        finSum (fun j : Fin P.p =>
          if nd.raw j = 0#8 then f64ValRat (dhpWs.getD j.val 0#64) else 0) - δ := by
      rw [show finSum (fun j : Fin P.p =>
            if nd.raw j = 0#8 then f64ValRat (dhpWs.getD j.val 0#64) else 0) - δ =
          finSum (fun j : Fin P.p =>
            (if nd.raw j = 0#8 then f64ValRat (dhpWs.getD j.val 0#64) else 0) -
              if j = j0 then δ else 0) from by
          rw [finSum_sub, finSum_ite_eq]]
      refine finSum_le fun j => ?_
      by_cases hj : j = j0
      · subst hj; simp only [hu0, ↓reduceIte]
        rw [show (if (0#8 : BitVec 8) = 1#8 then 0 else if (0#8 : BitVec 8) = 2#8 then 0
            else if β j ≠ 0 then f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB
            else 0) = -δ from by rw [← hu0]; exact hf_j0]
        have h1 := pwq_r_sub_le (hD j hu0).2.1 (Rat.le_refl (a := δ))
        rwa [Rat.sub_eq_add_neg, Rat.zero_add] at h1
      · simp only [hj, ↓reduceIte, pwq_r_sub_zero]
        by_cases hu : nd.raw j = 0#8
        · have hn1 : (0#8 : BitVec 8) ≠ 1#8 := by decide
          have hn2 : (0#8 : BitVec 8) ≠ 2#8 := by decide
          simp only [hu, hn1, hn2, ↓reduceIte]
          by_cases hz : β j = 0
          · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]; exact (hD j hu).2.1
          · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte]; exact (hD j hu).2.2
        · simp only [hu, ↓reduceIte]; exact Rat.le_refl
    have hM := pwq_std_mp_bound
      (C := fun j : Fin P.p => f64ValRat (cjWs.getD j.val 0#64))
      (mpMax := fun g : Fin 64 => f64ValRat (mmaxWs.getD g.val 0#64))
      (f64ValRat muB) hcons (fun g hg j hmj => (hMp g hg).2.2 j hmj)
    dsimp only at hM
    have hDlift := pwq_eval_combine (δ := δ) hdec (pwq_r_add_sub_shift hU hM) hDlo
    exact pwq_contra_gap hGap hObj hDlift hscr'

/-- Screening Rule 1a (`FIX1`, `!comp_d`): directly uses outward-rounded `dhp_buf[j0] > G`! -/
theorem pwq_eval_screen_fix1_std {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {nComps K : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {nd : PwqNode P.p} {thWs clgWs mmaxWs mcntWs cjWs dhpWs : List (BitVec 64)}
    {muB fitBit dLoBit : BitVec 64} {uM G : Rat} {β : RVec P.p}
    (hValid : PwqValidProb P ch lam0 flags nComps compId)
    (hNoCd : pwq1HasCompDist flags = false)
    (hwf : PwqNodeWf flags compId nd)
    (hEval : PwqEvalDualTopPost P ch lam0 flags nComps K dmin compId nd thWs muB fitBit dLoBit
      clgWs mmaxWs mcntWs cjWs dhpWs)
    (hGap : uM - f64ValRat dLoBit ≤ G)
    (hfeas : PwqFeas P flags K dmin compId β)
    (hcons : PwqNodeConsistentRaw nd β)
    (hObj : pwqL0Obj P ch lam0 β ≤ uM)
    (j0 : Fin P.p) (hu0 : nd.raw j0 = 0#8)
    (hscr : G < f64ValRat (dhpWs.getD j0.val 0#64)) :
    β j0 ≠ 0 := fun hz0 => by
  have hdec := pwq_eval_decomp hValid.2.2.2.1 hwf hEval hfeas hcons
  dsimp only at hdec
  rcases hEval with ⟨_, _, _, _, _, _, _, _, hD, hMp, _, hDlo⟩
  dsimp only at hD hMp hDlo
  rw [hNoCd] at hDlo; simp only [Bool.false_eq_true, ↓reduceIte] at hDlo
  rw [pwq_std_sum_split hwf (fun j => f64ValRat (cjWs.getD j.val 0#64))
    (fun j => f64ValRat (dhpWs.getD j.val 0#64)) lam0 (f64ValRat muB)] at hDlo
  have hU : finSum (fun j : Fin P.p => if nd.raw j = 0#8 then
        (if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
         else if β j ≠ 0 then f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB
         else 0) else 0) ≤
      finSum (fun j : Fin P.p =>
        if nd.raw j = 0#8 then f64ValRat (dhpWs.getD j.val 0#64) else 0) -
        f64ValRat (dhpWs.getD j0.val 0#64) := by
    rw [show finSum (fun j : Fin P.p =>
          if nd.raw j = 0#8 then f64ValRat (dhpWs.getD j.val 0#64) else 0) -
          f64ValRat (dhpWs.getD j0.val 0#64) =
        finSum (fun j : Fin P.p =>
          (if nd.raw j = 0#8 then f64ValRat (dhpWs.getD j.val 0#64) else 0) -
            if j = j0 then f64ValRat (dhpWs.getD j0.val 0#64) else 0) from by
        rw [finSum_sub, finSum_ite_eq]]
    refine finSum_le fun j => ?_
    by_cases hj : j = j0
    · subst hj; simp [hu0, hz0, Rat.sub_self]
    · simp only [hj, ↓reduceIte, pwq_r_sub_zero]
      by_cases hu : nd.raw j = 0#8
      · have hn1 : (0#8 : BitVec 8) ≠ 1#8 := by decide
        have hn2 : (0#8 : BitVec 8) ≠ 2#8 := by decide
        simp only [hu, hn1, hn2, ↓reduceIte]
        by_cases hz : β j = 0
        · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]; exact (hD j hu).2.1
        · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte]; exact (hD j hu).2.2
      · simp only [hu, ↓reduceIte]; exact Rat.le_refl
  have hM := pwq_std_mp_bound
    (C := fun j : Fin P.p => f64ValRat (cjWs.getD j.val 0#64))
    (mpMax := fun g : Fin 64 => f64ValRat (mmaxWs.getD g.val 0#64))
    (f64ValRat muB) hcons (fun g hg j hmj => (hMp g hg).2.2 j hmj)
  dsimp only at hM
  have hDlift := pwq_eval_combine (δ := f64ValRat (dhpWs.getD j0.val 0#64)) hdec
    (pwq_r_add_sub_shift hU hM) hDlo
  exact pwq_contra_gap hGap hObj hDlift hscr

/-- Helper for `COMP_DISTINCT` cluster cap replacement (`FIX1` and `MP_COMP`). -/
theorem pwq_eval_comp_replace_clG_contra {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {flags : BitVec 64} {nComps K : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {nd : PwqNode P.p} {thWs clgWs mmaxWs mcntWs cjWs dhpWs : List (BitVec 64)}
    {muB fitBit dLoBit : BitVec 64} {uM G newCap : Rat} {β : RVec P.p}
    (hValid : PwqValidProb P ch lam0 flags nComps compId)
    (hcd : pwq1HasCompDist flags = true)
    (hwf : PwqNodeWf flags compId nd)
    (hEval : PwqEvalDualTopPost P ch lam0 flags nComps K dmin compId nd thWs muB fitBit dLoBit
      clgWs mmaxWs mcntWs cjWs dhpWs)
    (hGap : uM - f64ValRat dLoBit ≤ G)
    (hfeas : PwqFeas P flags K dmin compId β)
    (hcons : PwqNodeConsistentRaw nd β)
    (hObj : pwqL0Obj P ch lam0 β ≤ uM)
    (cid : Nat) (hcid : cid < nComps) (hnew0 : 0 ≤ newCap)
    (hnew : ∀ j : Fin P.p, compId j = cid → nd.raw j = 0#8 → β j ≠ 0 →
      f64ValRat (dhpWs.getD j.val 0#64) ≤ newCap)
    (hscr : G < f64ValRat (clgWs.getD cid 0#64) - newCap) : False := by
  have hdec := pwq_eval_decomp hValid.2.2.2.1 hwf hEval hfeas hcons
  rcases hEval with ⟨_, _, _, _, _, _, _, _, hD, hMp, hCl, hDlo⟩
  dsimp only at hD hMp hCl hDlo
  rw [ite_eq_left hcd] at hDlo
  have hVcd := hValid.2.2.2.2.2; rw [ite_eq_left hcd] at hVcd
  let c0 : Fin nComps := ⟨cid, hcid⟩
  let δ := f64ValRat (clgWs.getD cid 0#64) - newCap
  let clG' : Nat → Rat := fun c => if c = cid then newCap else f64ValRat (clgWs.getD c 0#64)
  have hU0 := pwq_comp_undec_bound (clG := clG') (f64ValRat muB) hVcd.2.2 (hfeas.2.2.2 hcd)
    (fun c => by
      dsimp only [clG']
      by_cases hc : c.val = cid
      · rw [ite_eq_left hc]
        exact ⟨hnew0, fun j hcj hu hnz => pwq_r_tr (hD j hu).2.2 (hnew j (hcj.trans hc) hu hnz)⟩
      · rw [ite_eq_right hc]
        exact ⟨(hCl hcd c.val c.isLt).2.1, fun j hcj hu _ =>
          pwq_r_tr (hD j hu).2.2 ((hCl hcd c.val c.isLt).2.2 j hcj hu)⟩)
  have hclDiff : finSum (fun c : Fin nComps => clG' c.val) =
      finSum (fun c : Fin nComps => f64ValRat (clgWs.getD c.val 0#64)) - δ := by
    rw [show finSum (fun c : Fin nComps => f64ValRat (clgWs.getD c.val 0#64)) - δ =
        finSum (fun c : Fin nComps =>
          f64ValRat (clgWs.getD c.val 0#64) - if c = c0 then δ else 0) from by
        rw [finSum_sub, finSum_ite_eq]]
    refine finSum_congr fun c => ?_; dsimp only [clG', δ]
    by_cases hc : c = c0
    · subst hc; simp only [c0, ↓reduceIte]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [show f64ValRat (clgWs.getD cid 0#64) + (-(f64ValRat (clgWs.getD cid 0#64)) + newCap) =
          newCap + (f64ValRat (clgWs.getD cid 0#64) + -(f64ValRat (clgWs.getD cid 0#64))) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero]
    · have hne : c.val ≠ cid := fun hv => hc (Fin.ext hv)
      simp [hc, hne, pwq_r_sub_zero]
  rw [hclDiff] at hU0
  have hM := pwq_comp_mp_bound (f64ValRat muB) hcd hwf (hfeas.2.2.2 hcd) hcons
    (fun g hg j hmj => (hMp g hg).2.2 j hmj)
  have hDlift := pwq_eval_combine (δ := δ) hdec (pwq_r_add_sub_shift hU0 hM)
    (pwq_r_dlo_reassoc hDlo)
  exact pwq_contra_gap hGap hObj hDlift hscr

/-- Screening Rule 3 (`MP_DOM0` under `COMP_DISTINCT`). -/
theorem pwq_eval_screen_mp_dom0 {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {nComps K : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {nd : PwqNode P.p} {thWs clgWs mmaxWs mcntWs cjWs dhpWs : List (BitVec 64)}
    {muB fitBit dLoBit : BitVec 64} {uM G : Rat} {β : RVec P.p}
    (hValid : PwqValidProb P ch lam0 flags nComps compId)
    (hcd : pwq1HasCompDist flags = true)
    (hwf : PwqNodeWf flags compId nd)
    (hEval : PwqEvalDualTopPost P ch lam0 flags nComps K dmin compId nd thWs muB fitBit dLoBit
      clgWs mmaxWs mcntWs cjWs dhpWs)
    (hGap : uM - f64ValRat dLoBit ≤ G)
    (hfeas : PwqFeas P flags K dmin compId β)
    (hcons : PwqNodeConsistentRaw nd β)
    (hObj : pwqL0Obj P ch lam0 β ≤ uM)
    (g0 : Fin 64) (hg0 : (((nd.mm >>> g0.val) &&& 1#64) == 1#64) = true)
    (j0 : Fin P.p) (hmp0 : nd.raw j0 = BitVec.ofNat 8 (3 + g0.val))
    (hscr : G < f64ValRat (mmaxWs.getD g0.val 0#64) -
      (f64ValRat (cjWs.getD j0.val 0#64) - lam0 j0)) :
    β j0 = 0 := Classical.byContradiction fun hnz0 => by
  have hdec := pwq_eval_decomp hValid.2.2.2.1 hwf hEval hfeas hcons
  dsimp only at hdec
  rcases hEval with ⟨_, _, _, _, _, _, _, _, hD, hMp, hCl, hDlo⟩
  dsimp only at hD hMp hCl hDlo
  rw [ite_eq_left hcd] at hDlo
  have hVcd := hValid.2.2.2.2.2; rw [ite_eq_left hcd] at hVcd
  let δ := f64ValRat (mmaxWs.getD g0.val 0#64) - (f64ValRat (cjWs.getD j0.val 0#64) - lam0 j0)
  have hU := pwq_comp_undec_bound
    (C := fun j : Fin P.p => f64ValRat (cjWs.getD j.val 0#64))
    (clG := fun c => f64ValRat (clgWs.getD c 0#64))
    (f64ValRat muB) hVcd.2.2 (hfeas.2.2.2 hcd)
    (fun c => ⟨(hCl hcd c.val c.isLt).2.1, fun j hcj hu _ =>
      pwq_r_tr (hD j hu).2.2 ((hCl hcd c.val c.isLt).2.2 j hcj hu)⟩)
  dsimp only at hU
  have hM : finSum (fun g : Fin 64 =>
        if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
          finSum (fun j : Fin P.p => if nd.raw j = BitVec.ofNat 8 (3 + g.val) then
            (if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
             else if β j ≠ 0 then f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB
             else 0) else 0)
        else 0) ≤
      finSum (fun g : Fin 64 =>
        if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
          max 0 (f64ValRat (mmaxWs.getD g.val 0#64) - f64ValRat muB) else 0) -
      finSum (fun g : Fin 64 =>
        if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
          max 0 (f64ValRat muB - f64ValRat (mmaxWs.getD g.val 0#64)) else 0) - δ := by
    let f : Fin P.p → Rat := fun j =>
      if nd.raw j = 1#8 then 0 else if nd.raw j = 2#8 then 0
      else if β j ≠ 0 then f64ValRat (cjWs.getD j.val 0#64) - lam0 j - f64ValRat muB else 0
    rw [show finSum (fun g : Fin 64 =>
          if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
            max 0 (f64ValRat (mmaxWs.getD g.val 0#64) - f64ValRat muB) else 0) -
        finSum (fun g : Fin 64 =>
          if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
            max 0 (f64ValRat muB - f64ValRat (mmaxWs.getD g.val 0#64)) else 0) - δ =
        finSum (fun g : Fin 64 =>
          (if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
            max 0 (f64ValRat (mmaxWs.getD g.val 0#64) - f64ValRat muB) else 0) -
          (if (((nd.mm >>> g.val) &&& 1#64) == 1#64) then
            max 0 (f64ValRat muB - f64ValRat (mmaxWs.getD g.val 0#64)) else 0) -
          (if g = g0 then δ else 0)) from by
      rw [finSum_sub, finSum_sub, finSum_ite_eq]]
    refine finSum_le fun g => ?_
    by_cases hg : (((nd.mm >>> g.val) &&& 1#64) == 1#64) = true
    · simp only [hg, ↓reduceIte, pwq_r_max_sub_max]
      by_cases hgg : g = g0
      · subst hgg; simp only [↓reduceIte]
        have hne := pwq_bv8_3_add_ne g
        rw [finSum_congr (g := fun j => if j = j0 then f j0 else 0) (fun j => by
          by_cases hj : j = j0
          · subst hj; simp [hmp0, f]
          · simp only [hj, ↓reduceIte]
            by_cases hrj : nd.raw j = BitVec.ofNat 8 (3 + g.val)
            · have hz := (hfeas.2.2.2 hcd j j0 hj (hwf.2 hcd g j j0 hrj hmp0)).resolve_right hnz0
              simp [hrj, hz]
            · simp [hrj]), finSum_ite_eq]
        dsimp only [f, δ]; simp only [hmp0, hne.2.1, hne.2.2.1, hnz0, ne_eq, not_false_eq_true,
          ↓reduceIte]
        have heq : ∀ a b c : Rat, a - b - (a - c) = c - b := fun a b c => by
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          rw [show a + -b + (-a + c) = c + -b + (a + -a) by ac_rfl,
            Rat.add_neg_cancel, Rat.add_zero]
        rw [heq]; exact Rat.le_refl
      · simp only [hgg, ↓reduceIte, pwq_r_sub_zero]
        obtain ⟨j1, hmp1, hnz1⟩ := hcons.2.2 g (beq_iff_eq.mp hg)
        have hne := pwq_bv8_3_add_ne g
        rw [finSum_congr (g := fun j => if j = j1 then f j1 else 0) (fun j => by
          by_cases hj : j = j1
          · subst hj; simp [hmp1, f]
          · simp only [hj, ↓reduceIte]
            by_cases hrj : nd.raw j = BitVec.ofNat 8 (3 + g.val)
            · have hz := (hfeas.2.2.2 hcd j j1 hj (hwf.2 hcd g j j1 hrj hmp1)).resolve_right hnz1
              simp [hrj, hz]
            · simp [hrj]), finSum_ite_eq]
        dsimp only [f]; simp only [hmp1, hne.2.1, hne.2.2.1, hnz1, ne_eq, not_false_eq_true,
          ↓reduceIte]
        exact pwq_r_sub_le ((hMp g hg).2.2 j1 hmp1) Rat.le_refl
    · have hne : g ≠ g0 := fun he => hg (he ▸ hg0)
      simp [hg, hne, Rat.sub_self]
  have hDlift := pwq_eval_combine (δ := δ) hdec (pwq_r_add_sub_shift_r hU hM)
    (pwq_r_dlo_reassoc hDlo)
  exact pwq_contra_gap hGap hObj hDlift hscr

end

#assert_std3 pwq_eval_decomp
#assert_std3 pwq_eval_dual_top_weak_duality
#assert_std3 pwq_poolInv_dual_prune
#assert_std3 pwq_poolInv_close_leaf_hit
#assert_std3 pwq_eval_screen_fix0
#assert_std3 pwq_eval_screen_fix1_std
#assert_std3 pwq_eval_comp_replace_clG_contra
#assert_std3 pwq_eval_screen_mp_dom0

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualHelpers
