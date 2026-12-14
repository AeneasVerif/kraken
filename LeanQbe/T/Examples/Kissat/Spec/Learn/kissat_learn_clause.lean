/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.Base

/-!
# Specification of `kissat_learn_clause` (`Spec.Learn.kissat_learn_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Learn

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint (`ArrSet`-framed, `31` arrays + `M6HdrExt`) specification of
`kissat_learn_clause(h, glue)`: backtracks, installs the learned unit/binary/large clause
(invoking forced reduction / purge on arena pressure), assigns the 1UIP literal, and runs
eager subsumption on `last_learned`. -/
@[expose] def learnClauseSpec : Spec [i64, i64] [i64] :=
  fun (hp, _glue, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      LearnClausePre F0 F_cur hp h ext vs ∧
      (LearnClauseMem hp h ext vs ⋆ R) m ∧
      ∀ r h' ext' vs' m',
        LearnClausePost F0 F_cur hp h h' ext' vs vs' r →
        (LearnClauseMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

theorem learnClauseSpec_xfree : Spec.XFree learnClauseSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Learn
