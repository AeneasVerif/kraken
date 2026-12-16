module

public import LeanQbe.T.Logic.Bytes

/-!
# Zero-terminated arrays of 32-bit integers for `LeanQbe.T`

Typed-IR separation-logic predicate and lemmas for `ZeroTermInts`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std.ExtHashMap

/-- A 0-terminated 32-bit integer array at address `p` containing `xs ++ [0]`. -/
@[expose] public def ZeroTermInts (p : BitVec 64) (xs : List (BitVec 64)) : Mem 64 → Prop :=
  int4Array p (xs ++ [0])

public section

@[simp] theorem zeroTermInts_nil (p : BitVec 64) :
    ZeroTermInts p [] = int4 p 0 := by
  simp [ZeroTermInts, sep_emp]

@[simp] theorem zeroTermInts_cons (p x : BitVec 64) (xs : List (BitVec 64)) :
    ZeroTermInts p (x :: xs) = (int4 p x ⋆ ZeroTermInts (p + 4) xs) := rfl

theorem zeroTermInts_eq_append (p : BitVec 64) (xs : List (BitVec 64)) :
    ZeroTermInts p xs =
      (int4Array p xs ⋆ int4 (p + BitVec.ofNat 64 (4 * xs.length)) 0) := by
  simp [ZeroTermInts, int4Array_append, sep_emp]

theorem zeroTermInts_focus_elem (p : BitVec 64) (xs : List (BitVec 64)) {i : Nat}
    (hi : i < xs.length) :
    ZeroTermInts p xs =
      (int4 (p + BitVec.ofNat 64 (4 * i)) xs[i] ⋆
        (int4Array p (xs.take i) ⋆
          ZeroTermInts (p + BitVec.ofNat 64 (4 * i) + 4) (xs.drop (i + 1)))) := by
  unfold ZeroTermInts
  rw [int4Array_focus p (xs ++ [0]) (i := i) (by simp; omega)]
  rw [List.getElem_append_left hi, List.take_append_of_le_length (Nat.le_of_lt hi),
    List.drop_append_of_le_length (Nat.succ_le_of_lt hi)]

theorem zeroTermInts_focus_end (p : BitVec 64) (xs : List (BitVec 64)) :
    ZeroTermInts p xs =
      (int4 (p + BitVec.ofNat 64 (4 * xs.length)) 0 ⋆ int4Array p xs) := by
  rw [zeroTermInts_eq_append, sep_comm]

theorem zeroTermInts_split_head (p : BitVec 64) (xs : List (BitVec 64)) :
    ZeroTermInts p xs =
      (int4 p ((xs ++ [0])[0]'(by simp)) ⋆ int4Array (p + 4) (xs ++ [0]).tail) := by
  cases xs with
  | nil => simp [ZeroTermInts]
  | cons x xs => rfl

theorem load_zeroTerm_head {p : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (ZeroTermInts p xs ⋆ R) m) :
    loadVal m i32 p = some (((xs ++ [0])[0]'(by simp)).setWidth 32) := by
  rw [zeroTermInts_split_head p xs, sep_assoc] at h
  exact load_int4 h

theorem zeroTerm_jnz_step {p : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {T E : BitVec 32 → Prop}
    (hi : i ≤ xs.length) (h32 : ∀ x ∈ xs, IsInt32 x) (hne0 : ∀ x ∈ xs, x ≠ 0)
    (hm : (ZeroTermInts p xs ⋆ R) m)
    (hnz : ∀ hlt : i < xs.length, T (xs[i].setWidth 32))
    (hz : i = xs.length → E 0#32) :
    ∃ v, loadVal m i32 (p + BitVec.ofNat 64 (4 * i)) = some v ∧
      ((v ≠ 0#32 → T v) ∧ (v = 0#32 → E v)) := by
  by_cases hlt : i < xs.length
  · rw [zeroTermInts_focus_elem p xs hlt, sep_assoc] at hm
    refine ⟨xs[i].setWidth 32, load_int4 hm, fun _ => hnz hlt, fun heq => ?_⟩
    have hsext := sext32 xs[i] (h32 _ (List.getElem_mem hlt))
    rw [heq] at hsext
    exact absurd (by simpa using hsext.symm) (hne0 _ (List.getElem_mem hlt))
  · obtain rfl : i = xs.length := by omega
    rw [zeroTermInts_focus_end p xs, sep_assoc] at hm
    exact ⟨0#32, load_int4 hm, fun hne => absurd rfl hne, fun _ => hz rfl⟩

theorem zeroTermInts_to_region {a : BitVec 64} {xs : List (BitVec 64)} {f : Mem 64}
    (h : 4 * (xs.length + 1) ≤ 2 ^ 64) (hf : ZeroTermInts a xs f) :
    region a (4 * (xs.length + 1)) f := by
  unfold ZeroTermInts at hf
  have hr := int4Array_to_region (by simpa using h) hf
  simpa using hr

end

end LeanQbe.T
