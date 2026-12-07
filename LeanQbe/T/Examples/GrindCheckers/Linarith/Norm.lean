/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.ProcFi

/-!
# `GrindCheckers.Linarith.Norm`: `O(1)` Hypothesis Normalization Lemmas

Compact `O(1)` normalization lemmas (`<= std3`) bridging user-facing linear and difference-logic
hypotheses directly into the canonical `hypsHoldK` / `orderHypsHoldK` normal form checked by
the Lean kernel in linear `O(|problem|)` time.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Lean.Grind

private theorem add_le_zero_of_le {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α] {a b : α} (h : a ≤ b) :
    a - b ≤ 0 := by
  have h1 := (OrderedAdd.add_le_left_iff (-b)).mp h
  rw [AddCommGroup.add_neg_cancel, ← AddCommGroup.sub_eq_add_neg] at h1
  exact h1

private theorem add_lt_zero_of_lt {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α] {a b : α} (h : a < b) :
    a - b < 0 := by
  have h1 := (OrderedAdd.add_lt_left_iff (-b)).mp h
  rw [AddCommGroup.add_neg_cancel, ← AddCommGroup.sub_eq_add_neg] at h1
  exact h1

/-- Normalize `(3 : Int) • a ≤ (2 : Int) • b + c` to `LFK1` `≤ 0` term order in `O(1)`. -/
public theorem lfk_norm_le_3_2_1 {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α] {a b c : α}
    (h : (3 : Int) • a ≤ (2 : Int) • b + c) :
    (3 : Int) • a + ((-2 : Int) • b + ((-1 : Int) • c + 0)) ≤ 0 := by
  have h1 := add_le_zero_of_le h
  have h2 : (3 : Int) • a + ((-2 : Int) • b + ((-1 : Int) • c + 0)) =
      (3 : Int) • a - ((2 : Int) • b + c) := by
    rw [AddCommMonoid.add_zero, IntModule.neg_zsmul, IntModule.neg_zsmul, IntModule.one_zsmul,
      AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_add]
  rw [h2]; exact h1

/-- Normalize `(3 : Int) • a < (2 : Int) • b + c` to `LFK1` `< 0` term order in `O(1)`. -/
public theorem lfk_norm_lt_3_2_1 {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α] {a b c : α}
    (h : (3 : Int) • a < (2 : Int) • b + c) :
    (3 : Int) • a + ((-2 : Int) • b + ((-1 : Int) • c + 0)) < 0 := by
  have h1 := add_lt_zero_of_lt h
  have h2 : (3 : Int) • a + ((-2 : Int) • b + ((-1 : Int) • c + 0)) =
      (3 : Int) • a - ((2 : Int) • b + c) := by
    rw [AddCommMonoid.add_zero, IntModule.neg_zsmul, IntModule.neg_zsmul, IntModule.one_zsmul,
      AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_add]
  rw [h2]; exact h1

/-- Normalize `p • a ≤ q • b` to `LFK1` `≤ 0` term order in `O(1)`. -/
public theorem lfk_norm_le_pq {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α] {p q : Int} {a b : α}
    (h : p • a ≤ q • b) :
    p • a + ((-q) • b + 0) ≤ 0 := by
  have h1 := add_le_zero_of_le h
  rw [AddCommMonoid.add_zero, IntModule.neg_zsmul, ← AddCommGroup.sub_eq_add_neg]
  exact h1

/-- Normalize `p • a < q • b` to `LFK1` `< 0` term order in `O(1)`. -/
public theorem lfk_norm_lt_pq {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α] {p q : Int} {a b : α}
    (h : p • a < q • b) :
    p • a + ((-q) • b + 0) < 0 := by
  have h1 := add_lt_zero_of_lt h
  rw [AddCommMonoid.add_zero, IntModule.neg_zsmul, ← AddCommGroup.sub_eq_add_neg]
  exact h1

/-- Normalize `a ≤ b - n` to `a ≤ b + Int.cast (-n)` for `ORD1` on `Int`. -/
public theorem ord_norm_le_sub_int {a b n : Int} (h : a ≤ b - n) :
    a ≤ b + @Int.cast Int Ring.intCast (-n) := by
  have heq : @Int.cast Int Ring.intCast (-n) = -n := rfl
  rw [heq, ← Int.sub_eq_add_neg]
  exact h

/-- Normalize `a ≤ b + k` to `a ≤ b + Int.cast k` for `ORD1` on `Int`. -/
public theorem ord_norm_le_add_int {a b k : Int} (h : a ≤ b + k) :
    a ≤ b + @Int.cast Int Ring.intCast k := h

/-! ## Computable `Spec6At` Witnesses for `FastInterp` (`Verified6.ofSpec`) -/

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp

/-- Membership of `lfk_check_bytes` in `lfkUnit.mod.fns`. -/
public theorem lfk_check_bytes_mem : lfk_check_bytes ∈ lfkUnit.mod.fns := by
  simp [lfkUnit, lfkModule, lfkFns, lfkCore_fns]

/-- Membership of `order_check_unsat_bytes` in `orderUnit.mod.fns`. -/
public theorem order_check_unsat_bytes_mem : order_check_unsat_bytes ∈ orderUnit.mod.fns := by
  simp [orderUnit, ordC0_module, ordC0_fns]

/-- Computable-entry `Spec6At` for `lfk_check_bytes` (`<= std3`, zero `Exists.choose`). -/
public theorem lfkSpec6At (workLen : Nat) :
    Spec6At lfkUnit.env lfkUnit.mod lfk_check_bytes
      (fun bs1 bs2 n' => n' = workLen ∧ lfkCanon3Dom workLen #[bs1, bs2] = true)
      (fun bs1 bs2 n' rc m' =>
        ∃ out, m'.loadBytes (po bs1.length bs2.length) n' = some out ∧
          lfkPost #[bs1, bs2] ⟨rc, #[out]⟩) := by
  obtain ⟨body, hmem, hsp⟩ := Spec6At.ofQbeCallSpec (lfk_callSpec_canon3Buf workLen)
  have heq : (⟨"lfk_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], body⟩ : Fn) =
      lfk_check_bytes := by
    simp only [lfkUnit, lfkModule, lfkFns, lfkCore_fns, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | exact h
      | exact Bool.noConfusion (congrArg (fun f => f.name == "lfk_check_bytes") h)
  rw [← heq]; exact hsp

/-- Computable-entry `Spec6At` for `order_check_unsat_bytes` (`<= std3`, zero `Exists.choose`). -/
public theorem orderSpec6At (workLen : Nat) :
    Spec6At orderUnit.env orderUnit.mod order_check_unsat_bytes
      (fun bs1 bs2 n' => n' = workLen ∧ orderCanon3Dom workLen #[bs1, bs2] = true)
      (fun bs1 bs2 n' rc m' =>
        ∃ out, m'.loadBytes (po bs1.length bs2.length) n' = some out ∧
          orderPost #[bs1, bs2] ⟨rc, #[out]⟩) := by
  obtain ⟨body, hmem, hsp⟩ := Spec6At.ofQbeCallSpec (order_callSpec_canon3Buf workLen)
  have heq : (⟨"order_check_unsat_bytes", [i64, i64, i64, i64, i64, i64], [i64], body⟩ : Fn) =
      order_check_unsat_bytes := by
    simp only [orderUnit, ordC0_module, ordC0_fns, List.mem_cons, List.not_mem_nil,
      or_false] at hmem
    rcases hmem with h | h | h | h
    all_goals first
      | exact h
      | exact Bool.noConfusion (congrArg (fun f => f.name == "order_check_unsat_bytes") h)
  rw [← heq]; exact hsp

end LeanQbe.T.Examples.GrindCheckers.Linarith
