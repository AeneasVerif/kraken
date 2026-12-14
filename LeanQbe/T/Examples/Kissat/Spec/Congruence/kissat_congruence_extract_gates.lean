/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_extract_gates`
(`Spec.Congruence.kissat_congruence_extract_gates`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`13` arrays) specification of
`kissat_congruence_extract_gates(h, g_start, g_cap, tick_lim)`. -/
@[expose] def congExtractGatesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (hp, g_start, g_cap, _tick_lim, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ CongCapBounds h ∧ ArrLensOk h congExtractGatesArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      CongValsSound F_cur h.cur_vars.toNat vs.values ∧
      ExtUnsatSound F0 h.cur_vars.toNat F_cur ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      g_start.toNat ≤ g_cap.toNat ∧ g_cap.toNat ≤ h.scratch_cap.toNat ∧
      CongGateSeqOk 64 F_cur h.cur_vars.toNat vs.scratch_buf g_start.toNat 0 ∧
      (Eq (h.At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m ∧
      ∀ (ret rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := h.set_res_sz rsz'
        ArrLensOk h' congExtractGatesArrs vs' →
        vs'.arena = vs.arena → vs'.values = vs.values →
        vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
        CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        g_start.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
        CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs'.scratch_buf ret.toNat 0 →
        (Eq (h'.At hp) ⋆ ArrSet h' congExtractGatesArrs vs' ⋆ R) m' → Q (ret, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
