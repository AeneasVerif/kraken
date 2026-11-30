/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base

/-!
# Specification of `kissat_compact_heap_sift` (`Spec.Compact.kissat_compact_heap_sift`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open LeanQbe.T

/-- Small-footprint `3`-array specification of `kissat_compact_heap_sift(sc, hp, ps, start, n)`:
max-heap sift-down over `hp[0 ..< n)` ordered by read-only EVSIDS `sc` (`score`), maintaining
heap positions in `ps`. -/
@[expose] def compactSiftHSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (scp, hpp, psp, start, n, ()) m Q _ =>
    ∃ (sc : List (BitVec 64)) (hp ps : List (BitVec 32)) (R : Mem 64 → Prop),
      start.toNat < n.toNat ∧ n.toNat ≤ hp.length ∧ n.toNat ≤ ps.length ∧ n.toNat < 2 ^ 62 ∧
      (∀ k < n.toNat,
        (hp[k]?.getD 0#32).toNat < sc.length ∧ (hp[k]?.getD 0#32).toNat < ps.length) ∧
      (array64 scp sc ⋆ array (t := i32) hpp hp ⋆ array (t := i32) psp ps ⋆ R) m ∧
      ∀ (hp' ps' : List (BitVec 32)) (m' : Mem 64),
        hp'.length = hp.length → ps'.length = ps.length →
        (∀ k, n.toNat ≤ k → hp'[k]? = hp[k]?) →
        (∀ k < n.toNat, ∃ j < n.toNat, hp'[k]? = hp[j]?) →
        (array64 scp sc ⋆ array (t := i32) hpp hp' ⋆ array (t := i32) psp ps' ⋆ R) m' →
        Q () m'

theorem compactSiftHSpec_xfree : Spec.XFree compactSiftHSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Compact
