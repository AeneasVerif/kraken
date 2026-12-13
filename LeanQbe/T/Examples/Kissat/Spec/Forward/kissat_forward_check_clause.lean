/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base

/-!
# Specification of `kissat_forward_check_clause` (`Spec.Forward.kissat_forward_check_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Forward

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`20` arrays) specification of `kissat_forward_check_clause(h, cref)`:
tests candidate clause `cref` for forward subsumption or self-subsuming resolution strengthening
in dense mode, returning `false` only on `F0.Unsat`, while framing `red_refs`, `tarjan_mark`,
`last_learned`, `mark`, and `scratch_buf`. -/
@[expose] def forwardCheckClauseSpec : Spec [i64, i32] [.bool] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h checkClauseArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h checkClauseArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ForwardDenseFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' checkClauseArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (ok = false → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' checkClauseArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

theorem forwardCheckClauseSpec_xfree : Spec.XFree forwardCheckClauseSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Forward
