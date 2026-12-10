module

/-
Reproducer for **KT-05** (kraken_bugs_ledger.md):
`Kraken/Effects.lean` (`Effects.run`) passes the exact same hash `h` unchanged into sequential
`.undefined` continuations (`(cont (t.from_hash h)).run h`), forcing distinct undefined values
in the same step (e.g. `mulq`'s `sf`, `zf`, `af`, `pf` flags) to always collide!
-/

import Kraken.Effects
meta import Kraken.Effects

-- Expected: two sequential `.undefined` draws in `Effects.run` must not reuse the exact same hash.
#guard
  let e : Kraken.Effects Nat :=
    .undefined (α := BitVec 32) fun a =>
    .undefined (α := BitVec 32) fun b =>
    .done ⟨0, if a == b then 1 else 2⟩
  match e.run 7 with
  | .ok st => st.pc == 2
  | .error _ => false
