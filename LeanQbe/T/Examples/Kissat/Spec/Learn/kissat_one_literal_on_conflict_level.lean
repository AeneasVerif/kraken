/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.Base

/-!
# Specification of `kissat_one_literal_on_conflict_level`
(`Spec.Learn.kissat_one_literal_on_conflict_level`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Learn

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint (`ArrSet`-framed, `18` arrays) specification of
`kissat_one_literal_on_conflict_level(h)`: chronological-backtracking fast path for conflicts
with at most one literal on `cur_level`. -/
@[expose] def oneLitConflSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      OneLitLengthsOk h vs ∧
      LearnCutCoreInvW F0 F_cur cut h vs ∧
      Spec.Reduce.SparseWatchLargePairs0 h vs ∧
      LearnConflictOkCut F_cur cut h vs ∧
      (OneLitMem hp h vs ⋆ R) m ∧
      ∀ r h' vs' m',
        OneLitConflPost F0 F_cur h h' vs vs' r →
        (OneLitMem hp h' vs' ⋆ R) m' →
        Q (r, ()) m'

theorem oneLitConflSpec_xfree : Spec.XFree oneLitConflSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Learn
