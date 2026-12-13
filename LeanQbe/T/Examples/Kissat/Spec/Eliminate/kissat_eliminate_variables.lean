/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base

/-!
# Specification of `kissat_eliminate_variables`
(`Spec.Eliminate.kissat_eliminate_variables`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-- Small-footprint `ArrSet` (`32` arrays) specification of
`kissat_eliminate_variables(h, res_lim)`: runs up to `2` rounds of dense forward subsumption,
connected unit flushing, priority-heap BVE elimination, large-watch flushing, and dense arena
collection, returning `1#64` or `20#64` (`F0.Unsat`) while preserving `CoreWitnessInv`,
`LitMarksClear`, `TmkZeroArr`, `ArenaVarsNodup`, and `LastLearnedWf`. -/
@[expose] def eliminateVariablesSpec : Spec [i64, i64] [i64] :=
  fun (hp, _res_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ElimVarsCapBounds h ∧ ArrLensOk h elimVarsArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h elimVarsArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ElimVarsFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' elimVarsArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        (r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem eliminateVariablesSpec_xfree : Spec.XFree eliminateVariablesSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Eliminate
