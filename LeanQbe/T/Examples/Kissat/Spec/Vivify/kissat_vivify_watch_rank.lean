/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_watch_rank` (`Spec.Vivify.kissat_vivify_watch_rank`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`2` arrays) read-only specification of
`kissat_vivify_watch_rank(h, lit)`: 2WL watch-selection priority key. -/
@[expose] def vivWatchRankSpec : Spec [i64, i32] [i64] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧
      ArrLensOk h vivWatchRankArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h vivWatchRankArrs vs ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

theorem vivWatchRankSpec_xfree : Spec.XFree vivWatchRankSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
