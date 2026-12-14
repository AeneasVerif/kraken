/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_cong_restore_bins`
(`Spec.Congruence.kissat_cong_restore_bins`)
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

/-- Small-footprint `ArrSet` (`14` header arrays + `array (t := i32) buf_p buf`) specification of
`kissat_cong_restore_bins(h, buf, nb_words)`. -/
@[expose] def congRestoreBinsSpec : Spec [i64, i64, i64] [] :=
  fun (hp, buf_p, nb_words, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (ar buf : List (BitVec 32)) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h (congRestoreBinsArrs ++ [.wsort]) vs ∧
      ClauseTrailOk F0 F_cur h vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        ar vs.watch_vec vs.watch_stk ∧
      h.cur_level = 0#64 ∧
      nb_words.toNat ≤ buf.length ∧ buf.length < 2 ^ 61 ∧ nb_words.toNat % 2 = 0 ∧
      (∀ k, 2 * k + 1 < nb_words.toNat →
        (buf[2 * k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
        (buf[2 * k + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [(buf[2 * k]?.getD 0#32).toNat, (buf[2 * k + 1]?.getD 0#32).toNat])) ∧
      (Eq (h.At hp) ⋆ ArrSet h (congRestoreBinsArrs ++ [.wsort]) vs ⋆
        array (t := i32) buf_p buf ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → DenseHdrBounds h' → ArrLensOk h' (congRestoreBinsArrs ++ [.wsort]) vs' →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        h'.cur_level = 0#64 → h'.dense_mode = h.dense_mode →
        ClauseTrailOk F0 F_cur h' vs' →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
          ar vs'.watch_vec vs'.watch_stk →
        (h'.inconsistent ≠ 0#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' (congRestoreBinsArrs ++ [.wsort]) vs' ⋆
          array (t := i32) buf_p buf ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
