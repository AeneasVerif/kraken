module

meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free List-Level ABI Cleanliness Helpers (`LeanQbe.T.Native.AbiCleanCommon`)

Generic list-folding predicate `abiCleanList` and its structural lemmas (`nil`, `cons`, `append`,
`flatten`, `iff_forall`, membership projection), shared verbatim by
`LeanQbe.T.Amd64.Native.AbiClean` and `LeanQbe.T.Arm64.Native.AbiClean` (`0` ISA imports,
`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

/-- Decidable, kernel-evaluable list fold enforcing `dirClean` on every element of a program. -/
@[expose] public def abiCleanList {α : Type} (dirClean : α → Bool) : List α → Bool
  | [] => true
  | d :: ds => dirClean d && abiCleanList dirClean ds

public theorem abiCleanList_nil {α : Type} (dirClean : α → Bool) :
    abiCleanList dirClean [] = true := rfl
#assert_std3 abiCleanList_nil

public theorem abiCleanList_cons {α : Type} (dirClean : α → Bool) (d : α) (ds : List α) :
    abiCleanList dirClean (d :: ds) = (dirClean d && abiCleanList dirClean ds) := rfl
#assert_std3 abiCleanList_cons

public theorem abiCleanList_append {α : Type} (dirClean : α → Bool) (xs ys : List α) :
    abiCleanList dirClean (xs ++ ys) =
      (abiCleanList dirClean xs && abiCleanList dirClean ys) := by
  induction xs with
  | nil => simp [abiCleanList]
  | cons d ds ih => simp [abiCleanList, ih, Bool.and_assoc]
#assert_std3 abiCleanList_append

/-- `abiCleanList` distributes over `List.flatten` for `O(K)` chunked composition. -/
public theorem abiCleanList_flatten {α : Type} (dirClean : α → Bool) :
    ∀ {chunks : List (List α)},
      (∀ ds ∈ chunks, abiCleanList dirClean ds = true) →
      abiCleanList dirClean chunks.flatten = true
  | [], _ => rfl
  | ds :: rest, h => by
    simp only [List.flatten_cons, abiCleanList_append, Bool.and_eq_true]
    exact ⟨h ds List.mem_cons_self,
      abiCleanList_flatten dirClean fun c hc => h c (List.mem_cons_of_mem _ hc)⟩
#assert_std3 abiCleanList_flatten

public theorem abiCleanList_iff_forall {α : Type} (dirClean : α → Bool) (prog : List α) :
    abiCleanList dirClean prog = true ↔ ∀ d ∈ prog, dirClean d = true := by
  induction prog with
  | nil => simp [abiCleanList]
  | cons d ds ih =>
    constructor
    · intro h x hx
      simp only [abiCleanList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact ih.1 h.2 x hx
    · intro h
      simp only [abiCleanList, Bool.and_eq_true]
      exact ⟨h d (by simp), ih.2 fun x hx => h x (by simp [hx])⟩
#assert_std3 abiCleanList_iff_forall

public theorem dirClean_of_abiCleanList {α : Type} {dirClean : α → Bool} {prog : List α} {d : α}
    (h : abiCleanList dirClean prog = true) (hmem : d ∈ prog) : dirClean d = true :=
  (abiCleanList_iff_forall dirClean prog).1 h d hmem
#assert_std3 dirClean_of_abiCleanList

public theorem not_mem_of_abiCleanList_false {α : Type} {dirClean : α → Bool} {prog : List α}
    {d : α} (h : abiCleanList dirClean prog = true) (hf : dirClean d = false) : d ∉ prog :=
  fun hm => Bool.false_ne_true (hf ▸ dirClean_of_abiCleanList h hm)
#assert_std3 not_mem_of_abiCleanList_false

end LeanQbe.T.Native
