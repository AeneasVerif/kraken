/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base

/-!
# Specification of `kissat_factor_heap_down` (`Spec.Factor.kissat_factor_heap_down`)

Small-footprint contract for `kissat_factor_heap_down(hp, ps, deg, p, n)` (`0` `Proof.*` imports,
`0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Factor

open LeanQbe.T

/-- Small-footprint contract for `kissat_factor_heap_down(hp, ps, deg, p, n)`: sifts index `p`
down in `hp[0 ..< n]` while permuting `hp[0 ..< n]`, preserving `hp[n ..]` and array
lengths. -/
@[expose] def factorHeapDownSpec : Spec [i64, i64, i64, i32, i32] [] :=
  fun (hp, ps, deg, p, n, ()) m Q _ =>
    ∃ (lim : Nat) (hpa psa dg : List (BitVec 32)) (R : Mem 64 → Prop),
      lim ≤ hpa.length ∧ lim ≤ psa.length ∧ lim ≤ dg.length ∧ lim < 2 ^ 30 ∧
      p.toNat < n.toNat ∧ n.toNat ≤ lim ∧
      (∀ i < n.toNat, (hpa[i]?.getD 0#32).toNat < lim) ∧
      (array (t := i32) hp hpa ⋆ array (t := i32) ps psa ⋆ array (t := i32) deg dg ⋆ R) m ∧
      ∀ (hpa' psa' : List (BitVec 32)) (m' : Mem 64),
        hpa'.length = hpa.length →
        psa'.length = psa.length →
        (∀ i < n.toNat, ∃ j < n.toNat, hpa'[i]? = hpa[j]?) →
        (∀ i, n.toNat ≤ i → hpa'[i]? = hpa[i]?) →
        (array (t := i32) hp hpa' ⋆ array (t := i32) ps psa' ⋆ array (t := i32) deg dg ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Factor
