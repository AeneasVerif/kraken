/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base

/-!
# Specification of `kissat_eliminate_variable_score`
(`Spec.Gates.kissat_eliminate_variable_score`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint read-only specification of `kissat_eliminate_variable_score(h, v)`:
computes the BVE heap priority key for variable `v` without mutating memory (reading `work_stk2`
when `h.ant_sz = 1#64` and `kissat_count_watches` otherwise). -/
@[expose] def eliminateVariableScoreSpec : Spec [i64, i32] [i64] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk qs : List (BitVec 32)) (sc : List (BitVec 64))
      (ws2 : Option (List (BitVec 32))) (R : Mem 64 → Prop),
      BveVarScoreOk h wvec wstk qs sc ∧
      BveOccOk h ws2 ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.q_stamp qs ⋆
        array64 h.score sc ⋆ bveOccFrame h ws2 ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

end LeanQbe.T.Examples.Kissat.Spec.Gates