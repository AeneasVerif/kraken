module

public import LeanQbe.T.Logic.Bytes
public import LeanQbe.Bedrock2.Test.LratTrimCheckProof

/-!
# Zero-terminated arrays of 32-bit integers for `LeanQbe.T`

Typed-IR separation-logic lemmas for `ZeroTermInts`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

open Std Std.ExtHashMap
open LeanQbe.Bedrock2.Test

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

end LeanQbe.T
