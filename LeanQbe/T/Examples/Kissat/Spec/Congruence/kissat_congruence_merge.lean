/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_merge` (`Spec.Congruence.kissat_congruence_merge`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`11` arrays) specification of `kissat_congruence_merge(h, a, b)`. -/
@[expose] def congMergeSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (ar : List (BitVec 32)) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h congMergeArrs vs ∧
      ClauseTrailOk F0 F_cur h vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        ar vs.watch_vec vs.watch_stk ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      a.toNat < 2 * h.cur_vars.toNat ∧ b.toNat < 2 * h.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) a.toNat b.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h congMergeArrs vs ⋆ R) m ∧
      ∀ (ch : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → DenseHdrBounds h' → ArrLensOk h' congMergeArrs vs' →
        ClauseTrailOk F0 F_cur h' vs' →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
          ar vs'.watch_vec vs'.watch_stk →
        h'.cur_level = 0#64 → h'.dense_mode = h.dense_mode →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len →
        h'.d = h.d →
        vs'.frame_trail = vs.frame_trail →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' congMergeArrs vs' ⋆ R) m' → Q (ch, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
