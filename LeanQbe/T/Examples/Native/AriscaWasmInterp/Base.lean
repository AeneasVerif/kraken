/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.InterpCodec

/-!
# Sharded Interp-Realization Helpers (`LeanQbe.T.Examples.Native.AriscaWasmInterp.Base`)

Small `<= std3` list-slicing lemmas used by the sharded `AriscaWasmInterp` guest and host slices
and by `AriscaWasmShipped.shippedAriscaInterpReal`:
- `fm_map_cons`: inductive step for `(idxs.filterMap f).map g = slice` without reducing `g`.
- `map_filterMap_flatten`: distributes `(·.filterMap f |>.map g)` over `List.flatten`.
- `flat_pair_cons`: inductive step for `(ps.map Prod.fst).flatten = (xs.map f).flatten`.
- `drop_take_chain`: chains `(xs.drop a).take b ++ rest = xs.drop a`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp

universe u v w

/-- One step of `(idxs.filterMap f).map g = slice` without expanding `g`. -/
public theorem fm_map_cons {α : Type u} {β : Type v} {γ : Type w}
    (f : γ → Option α) (g : α → β)
    (i : γ) (is : List γ) (x : α) (xs : List β)
    (hx : f i = some x)
    (hrest : (is.filterMap f).map g = xs) :
    ((i :: is).filterMap f).map g = g x :: xs := by
  simp only [List.filterMap_cons, hx, List.map_cons, hrest]

/-- Map-after-filterMap distributes across `List.flatten`. -/
public theorem map_filterMap_flatten {α : Type u} {β : Type v} {γ : Type w}
    (f : γ → Option α) (g : α → β) :
    ∀ xss : List (List γ),
      (xss.flatten.filterMap f).map g =
        (xss.map (fun xs => (xs.filterMap f).map g)).flatten
  | [] => rfl
  | xs :: xss => by
      simp only [List.flatten_cons, List.filterMap_append, List.map_append, List.map_cons,
        map_filterMap_flatten f g xss]

/-- Step for showing `(ps.map Prod.fst).flatten = (xs.map f).flatten` without `simp`. -/
public theorem flat_pair_cons {α : Type u} {β : Type v} {γ : Type w}
    (p : List α × γ) (ps : List (List α × γ))
    (x : β) (f : β → List α) (xs : List β)
    (hp : p.1 = f x)
    (hrest : (ps.map Prod.fst).flatten = (xs.map f).flatten) :
    ((p :: ps).map Prod.fst).flatten = ((x :: xs).map f).flatten := by
  simp only [List.map_cons, List.flatten_cons, hp, hrest]

/-- Telescope `(xs.drop a).take b ++ xs.drop (a + b) = xs.drop a`. -/
public theorem drop_take_append {α : Type u} (xs : List α) (a b : Nat) :
    (xs.drop a).take b ++ xs.drop (a + b) = xs.drop a := by
  have h := List.take_append_drop b (xs.drop a)
  simpa [List.drop_drop, Nat.add_comm] using h

/-- Chain a contiguous `(xs.drop a).take b` slice ahead of `xs.drop (a + b) = rest`. -/
public theorem drop_take_chain {α : Type u} (xs slice rest : List α) (a b : Nat)
    (h1 : slice = (xs.drop a).take b)
    (h2 : rest = xs.drop (a + b)) :
    slice ++ rest = xs.drop a := by
  rw [h1, h2]
  exact drop_take_append xs a b

end LeanQbe.T.Examples.Native.AriscaWasmInterp
