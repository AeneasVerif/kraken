/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base

/-!
# Specification of `kissat_eliminate`
(`Spec.Eliminate.kissat_eliminate`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward

/-- Small-footprint M6 + `ArrSet` (`33` arrays) specification of `kissat_eliminate(h, initial)`:
runs top-level bounded variable elimination (scheduling, dense-mode entry, forward subsumption,
BVE rounds, sparse-mode resumption, and `bigbig` classification), returning `1#64` or `20#64`
(`F0.Unsat`) in sparse level-0 mode. -/
@[expose] def eliminateSpec : Spec [i64, .bool] [i64] :=
  fun (hp, _initial, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ ElimM6CapBounds h ∧
      ArrLensOk h eliminateArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      DenseWatchLargeOk h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h eliminateArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        EliminateFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' eliminateArrs vs' →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        (r = 1#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        (r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' eliminateArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem eliminateSpec_xfree : Spec.XFree eliminateSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Eliminate
