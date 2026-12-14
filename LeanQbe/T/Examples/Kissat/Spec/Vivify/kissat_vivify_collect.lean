/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_collect` (`Spec.Vivify.kissat_vivify_collect`)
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

/-- Small-footprint `ArrSet` (`23` arrays) specification of `kissat_vivify_collect(h, tier_mode)`:
2-pass candidate collection into `red_refs[0 ..< bn)`, literal-occurrence counting into
`tarjan_reach` on pass `1`, and level-0 `kissat_vivify_simplify` on matching clauses. -/
@[expose] def vivCollectSpec : Spec [i64, i64] [i64] :=
  fun (hp, _tier_mode, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      VivCapBounds h ∧
      ArrLensOk h vivCollectArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      h.cur_level = 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs vs ⋆ R) m ∧
      ∀ (bn : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' →
        DenseHdrBounds h' →
        ArrLensOk h' vivCollectArrs vs' →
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
        bn.toNat ≤ h.red_cap.toNat →
        (BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
          BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk) →
        (h'.inconsistent ≠ 0#64 → F0.Unsat) →
        (h'.inconsistent = 0#64 → h'.oom = 0#64 →
          ∀ k < bn.toNat,
            (vs'.red_refs[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (∀ a, a ∉ vivCollectArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' vivCollectArrs vs' ⋆ R) m' →
        Q (bn, ()) m'

theorem vivCollectSpec_xfree : Spec.XFree vivCollectSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
