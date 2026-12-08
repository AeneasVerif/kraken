/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Arith
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase

/-!
# `LimbGrind`: `[grind hom]` / `[grind hom_pred]` Pack for Saturated Limb Arithmetic

Leaf proof-automation library (zero tactic/meta imports) registering `limbsVal`, `limbsArg`,
`Arg.val`, `UInt{8,64}.ofBitVec`, `List.take`/`List.drop` over `List.set`, and `Int.toBytes`
lemmas for Lean 4's `grind` (`hom := true`, including bounded `ematch := 0` sessions).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.LimbGrind

open LeanQbe.T

/-! ## 1. Operand & Unsigned BitVec Bridges -/

theorem arg_val_var {t : Ty} (v : Val t) : (Arg.var v).val = v := rfl

theorem arg_val_imm {t : Ty} (c : Val t) : (Arg.imm c).val = c := rfl

theorem uint8_ofBitVec_toNat (x : BitVec 8) : (UInt8.ofBitVec x).toNat = x.toNat := rfl

theorem uint64_ofBitVec_toNat (x : BitVec 64) : (UInt64.ofBitVec x).toNat = x.toNat := rfl

/-! ## 2. `List.take` / `List.drop` Over `List.set` -/

theorem list_take_set_of_le {α : Type _} (xs : List α) (k n : Nat) (v : α) (h : n ≤ k) :
    (xs.set k v).take n = xs.take n := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, List.getElem?_set_ne (by omega)]
  · simp [List.getElem?_take, hi]

theorem list_drop_set_of_lt {α : Type _} (xs : List α) (k n : Nat) (v : α) (h : k < n) :
    (xs.set k v).drop n = xs.drop n := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop, List.getElem?_drop, List.getElem?_set_ne (by omega)]

/-! ## 3. Positional `limbsVal` Lemmas -/

theorem limbsVal_snoc {n : Nat} (xs : List (BitVec n)) (x : BitVec n) :
    limbsVal (xs ++ [x]) = limbsVal xs + 2 ^ (n * xs.length) * x.toNat := by
  rw [limbsVal_append, limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]

theorem limbsVal_take_succ {n : Nat} {xs : List (BitVec n)} {k : Nat} (hk : k < xs.length) :
    limbsVal (xs.take (k + 1)) = limbsVal (xs.take k) + 2 ^ (n * k) * (xs[k]'hk).toNat := by
  rw [List.take_succ_eq_append_getElem hk, limbsVal_snoc, List.length_take_of_le (Nat.le_of_lt hk)]

theorem limbsVal_take_succ_set {n : Nat} {xs : List (BitVec n)} {k : Nat} {v : BitVec n}
    (hk : k < xs.length) :
    limbsVal ((xs.set k v).take (k + 1)) = limbsVal (xs.take k) + 2 ^ (n * k) * v.toNat := by
  have hk' : k < (xs.set k v).length := by simp [hk]
  rw [limbsVal_take_succ hk', list_take_set_of_le _ _ _ _ (Nat.le_refl k),
    List.getElem_set_self hk']

theorem limbsVal_drop_cons {n : Nat} {xs : List (BitVec n)} {i : Nat} (hi : i < xs.length) :
    limbsVal (xs.drop i) = (xs[i]'hi).toNat + 2 ^ n * limbsVal (xs.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, limbsVal_cons]

theorem limbsVal_replicate_zero {n : Nat} (k : Nat) :
    limbsVal (List.replicate k (0#n)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem limbsVal_pos_of_top {n : Nat} {xs : List (BitVec n)} {k : Nat}
    (hk0 : 0 < k) (hle : k ≤ xs.length) (htop : xs[k - 1]! ≠ 0#n) :
    0 < limbsVal (xs.take k) := by
  have hk : k - 1 < xs.length := by omega
  have heq : xs.take k = xs.take (k - 1 + 1) := by congr 1; omega
  rw [heq, limbsVal_take_succ hk]
  have hget : xs[k - 1]! = xs[k - 1]'hk := by simp [hk]
  rw [hget] at htop
  have hpos : 0 < (xs[k - 1]'hk).toNat := by
    have : (xs[k - 1]'hk).toNat ≠ 0 := fun h0 => htop (BitVec.eq_of_toNat_eq h0)
    omega
  have hmul : 0 < 2 ^ (n * (k - 1)) * (xs[k - 1]'hk).toNat :=
    Nat.mul_pos (Nat.two_pow_pos _) hpos
  omega

theorem list4_bv_eq {n : Nat} {xs : List (BitVec n)} (h : xs.length = 4) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl⟩

theorem limbsVal5_split (u0 u1 u2 u3 u4 : BitVec 64) :
    limbsVal [u0, u1, u2, u3, u4] = limbsVal [u0, u1, u2, u3] + 2 ^ 256 * u4.toNat := by
  have h := limbsVal_snoc [u0, u1, u2, u3] u4
  simpa using h

theorem limbsVal8_split (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 64) :
    limbsVal [r0, r1, r2, r3, r4, r5, r6, r7] =
      limbsVal [r0, r1, r2, r3] + 2 ^ 256 * limbsVal [r4, r5, r6, r7] := by
  have h := limbsVal_append [r0, r1, r2, r3] [r4, r5, r6, r7]
  simpa using h

/-! ## 4. Byte Encoding Bridge -/

theorem int_toBytes_nat (k : Nat) (x : BitVec (8 * k)) :
    Int.toBytes k x.toInt = Int.toBytes k (x.toNat : Int) := by
  have h1 := LeanQbe.T.FC.toBytes_ofInt_eq k (x.toNat : Int)
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1
  exact h1

/-! ## 5. Scoped `grind` Registration -/

attribute [scoped grind hom]
  limbsVal_nil limbsVal_cons limbsVal_append limbsVal_snoc limbsVal_replicate_zero
  limbsArg_nil limbsArg_cons limbsArg_eq_limbsVal
  arg_val_var arg_val_imm
  BitVec.truncate_eq_setWidth
  uint8_ofBitVec_toNat uint64_ofBitVec_toNat

attribute [scoped grind hom_pred] limbsVal_lt_pow

attribute [scoped grind =]
  list_take_set_of_le list_drop_set_of_lt
  limbsVal_take_succ limbsVal_take_succ_set limbsVal_drop_cons
  int_toBytes_nat

end LeanQbe.T.LimbGrind

end
