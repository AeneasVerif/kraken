module

public import Kraken.SeparationMem
import all Kraken.Separation
import all Kraken.Mem

/-!
# Architecture-independent stack memory predicates

* `Owned n a`: `n` bytes at `a` the procedure owns but knows nothing about;
* `Reserve d r`: the `d` bytes of free stack just below `r`: the procedure's *stack reservation*
  (Bedrock's `reserving` clause). The caller supplies it for use by the callee, and it comes
  back as owned bytes. It is an exact size.
-/

public section

open Std
open Std.ExtHashMap

namespace Kraken.Stack

/-- `n` bytes at `a`, owned, contents unknown. -/
@[expose] def Owned (n : Nat) (a : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ bs : List UInt8, bs.length = n ∧ Eq (bs.At a) m

theorem Owned.elim {n : Nat} {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Owned n a ⋆ R) : ∃ bs : List UInt8, bs.length = n ∧ (m =⋆ Eq (bs.At a) ⋆ R) :=
  let ⟨x, y, hu, hd, ⟨bs, hl, hx⟩, hy⟩ := h
  ⟨bs, hl, x, y, hu, hd, hx, hy⟩

theorem Owned.intro {n : Nat} {a : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Eq (bs.At a) ⋆ R) (hl : bs.length = n) : m =⋆ Owned n a ⋆ R :=
  ExtHashMap.sep_mono (fun _ hx => ⟨bs, hl, hx⟩) (fun _ h => h) h

@[simp] theorem Owned.zero (a : BitVec 64) : Owned 0 a = emp := by
  ext m; simp [Owned, emp, List.At]

theorem Owned.split (i j : Nat) (a : BitVec 64) (h : i + j ≤ 2 ^ 64) :
    Owned (i + j) a = Owned i a ⋆ Owned j (a + .ofNat 64 i) := by
  funext m; apply propext; constructor
  · rintro ⟨bs, hl, rfl⟩
    have hAt := Mem.At_append_sep (bs.take i) (bs.drop i) a (by simp; omega)
    rw [List.take_append_drop] at hAt
    have hti : (bs.take i).length = i := by simp; omega
    rw [hti] at hAt
    have h2 : (Eq ((bs.take i).At a) ⋆ Eq ((bs.drop i).At (a + .ofNat 64 i))) (bs.At a) := by
      rw [← hAt]
    exact ExtHashMap.sep_mono (fun _ hx => ⟨_, hti, hx⟩) (fun _ hx => ⟨_, by simp; omega, hx⟩) h2
  · rintro ⟨x, y, hu, hd, ⟨b1, h1, rfl⟩, ⟨b2, h2, rfl⟩⟩
    refine ⟨b1 ++ b2, by simp; omega, ?_⟩
    have hAt := Mem.At_append_sep b1 b2 a (by omega)
    have h3 : (Eq (b1.At a) ⋆ Eq (b2.At (a + .ofNat 64 b1.length))) m := by
      rw [h1]
      exact ⟨_, _, hu, hd, rfl, rfl⟩
    rw [← hAt] at h3
    exact h3

/-- `d` bytes of free stack just below `r`. -/
abbrev Reserve (d : Nat) (r : BitVec 64) : Mem 64 → Prop := Owned d (r - .ofNat 64 d)

end Kraken.Stack
