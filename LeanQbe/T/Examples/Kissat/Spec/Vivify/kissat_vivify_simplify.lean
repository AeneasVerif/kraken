/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_simplify` (`Spec.Vivify.kissat_vivify_simplify`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`21` arrays) specification of `kissat_vivify_simplify(h, cref)`:
level-0 simplification (satisfied drop, unit via `assign_unit`, binary via
`new_binary_clause_impl`, or in-place arena shrink with glue lowering). Returns `0`, `1`, `2`
(OOM), or `20` (UNSAT). -/
@[expose] def vivSimplifySpec : Spec [i64, i32] [i64] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      ArrLensOk h vivSimplifyArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      h.cur_level = 0#64 ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      arenaClauseGarb vs.arena cref.toNat = false ∧
      (Eq (h.At hp) ⋆ ArrSet h vivSimplifyArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' →
        DenseHdrBounds h' →
        ArrLensOk h' vivSimplifyArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.cur_level = 0#64 →
        h'.dense_mode = 0#64 →
        h'.cur_vars = h.cur_vars →
        h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        h'.probing = h.probing →
        h'.fuel = h.fuel →
        h'.tmp_len = h.tmp_len →
        h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len →
        (r = 0#64 → h'.oom = h.oom) →
        (r = 2#64 → h'.oom ≠ 0#64) →
        (BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
          BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk) →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (∀ a, a ∉ vivSimplifyArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (r = 0#64 →
          cref.toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat ∧
          arenaClauseGarb vs'.arena cref.toNat = false) →
        (Eq (h'.At hp) ⋆ ArrSet h' vivSimplifyArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem vivSimplifySpec_xfree : Spec.XFree vivSimplifySpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
