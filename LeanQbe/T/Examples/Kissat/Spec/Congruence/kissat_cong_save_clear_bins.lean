/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_cong_save_clear_bins`
(`Spec.Congruence.kissat_cong_save_clear_bins`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-- Small-footprint `ArrSet` (`4` header arrays + `array (t := i32) buf_p buf`) specification of
`kissat_cong_save_clear_bins(h, buf, cap)`. -/
@[expose] def congSaveClearBinsSpec : Spec [i64, i64, i64] [i64] :=
  fun (hp, buf_p, cap, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (ar buf : List (BitVec 32)) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧ h.arena_cap.toNat < 2 * dimacsBound ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ArrLensOk h congSaveClearBinsArrs vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        ar vs.watch_vec vs.watch_stk ∧
      CongValsSound F_cur h.cur_vars.toNat vs.values ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      h.cur_level = 0#64 ∧
      cap.toNat ≤ buf.length ∧ buf.length < 2 ^ 61 ∧
      (Eq (h.At hp) ⋆ ArrSet h congSaveClearBinsArrs vs ⋆ array (t := i32) buf_p buf ⋆ R) m ∧
      ∀ (nb nb_bin' oom' : BitVec 64) (wv' : List (BitVec 32)) (lm' : List (BitVec 8))
        (buf' : List (BitVec 32)) (m' : Mem 64),
        let wlen' : BitVec 64 := if 0 < h.wcap.toNat then 1#64 else 0#64
        let h' := (((h.set_wlen wlen').set_wusable 0#64).set_num_binary nb_bin').set_oom oom'
        let vs' := (vs.set .watch_vec wv').set .lit_mark lm'
        ArrLensOk h' congSaveClearBinsArrs vs' →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
          ar vs'.watch_vec vs'.watch_stk →
        CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        buf'.length = buf.length → nb.toNat ≤ cap.toNat → nb.toNat % 2 = 0 →
        (∀ k, 2 * k + 1 < nb.toNat →
          (buf'[2 * k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
          (buf'[2 * k + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause [(buf'[2 * k]?.getD 0#32).toNat, (buf'[2 * k + 1]?.getD 0#32).toNat])) →
        (Eq (h'.At hp) ⋆ ArrSet h' congSaveClearBinsArrs vs' ⋆
          array (t := i32) buf_p buf' ⋆ R) m' →
        Q (nb, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
