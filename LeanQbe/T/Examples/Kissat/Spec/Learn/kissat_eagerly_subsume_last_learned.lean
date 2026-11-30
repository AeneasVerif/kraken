/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.Base

/-!
# Specification of `kissat_eagerly_subsume_last_learned`
(`Spec.Learn.kissat_eagerly_subsume_last_learned`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Learn

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce

/-- Small-footprint (`7`-array explicit-atom) specification of
`kissat_eagerly_subsume_last_learned(h, new_ref)`: marks recently learned non-reason clauses
subsumed by `tmp_lits[0 ..< tmp_len)` as garbage, restores `lit_mark`, updates `last_learned`,
and mutates only `arena_garbage`, `num_redundant`, and `eager_sub_cnt` in `FullHdr`. -/
@[expose] def eagerSubsumeSpec : Spec [i64, i64] [] :=
  fun (hp, new_ref, ()) m Q _ =>
    ∃ (h : FullHdr) (lm vals : List (BitVec 8)) (tmp ar ll lvl rsns : List (BitVec 32))
      (R : Mem 64 → Prop),
      EagerSubsumePre h new_ref lm vals tmp ar ll lvl rsns ∧
      (EagerSubsumeMem hp h lm vals tmp ar ll lvl rsns ⋆ R) m ∧
      ∀ ag' nr' es' ar' ll' m',
        let h' := eagerSubsumeHdr h ag' nr' es'
        EagerSubsumeArenaRel h vals lvl rsns ar ar' →
        ll'.length = 16 →
        LastLearnedWf h' ar' ll' →
        (EagerSubsumeMem hp h' lm vals tmp ar' ll' lvl rsns ⋆ R) m' →
        Q () m'

theorem eagerSubsumeSpec_xfree : Spec.XFree eagerSubsumeSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Learn
