module

public import Kraken.Data.List.Infix

/-!
# List Contiguous Slice Predicate (`List.IsInfixAt`)

Relocates LeanQbe's `List.isInfixAt_singleton` helper out of `Kraken/Data/List/Infix.lean`
so `Kraken/Data/List/Infix.lean` stays verbatim upstream `120924f90`. Once `Kraken/*/WP`
is replaced by `LeanQbe/T/{CodeHost,CodeWp}` in the next step, this module will inline
`List.IsInfixAt` and drop the `Kraken.Data.List.Infix` import completely.
-/

set_option autoImplicit false

@[expose] public section

namespace List

universe u

theorem isInfixAt_singleton {α : Type u} {d : α} {l₂ : List α} {k : Nat} :
    [d].IsInfixAt l₂ k ↔ l₂[k]? = some d := by
  rw [isInfixAt_iff_getElem?]
  refine ⟨fun h => by simpa using h 0 (by simp), fun h i hi => ?_⟩
  obtain rfl : i = 0 := by simpa using hi
  simpa using h

end List
