/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_extract_ites`
(`Spec.Congruence.kissat_congruence_extract_ites`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`10` arrays) specification of
`kissat_congruence_extract_ites(h, g_len, g_cap, tick_lim)`. -/
@[expose] def congExtractItesSpec : Spec [i64, i32, i32, i64] [i32] :=
  fun (hp, g_len, g_cap, _tick_lim, ()) m Q _ =>
    ∃ (maxA : Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      3 ≤ maxA ∧ maxA ≤ congAndArityMax ∧
      DenseHdrBounds h ∧ CongCapBounds h ∧ ArrLensOk h congExtractItesArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      CongValsSound F_cur h.cur_vars.toNat vs.values ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      g_len.toNat ≤ g_cap.toNat ∧ g_cap.toNat ≤ h.scratch_cap.toNat ∧
      CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0 ∧
      (Eq (h.At hp) ⋆ ArrSet h congExtractItesArrs vs ⋆ R) m ∧
      ∀ (ret : BitVec 32) (wlen' wu' oom' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := ((h.set_wlen wlen').set_wusable wu').set_oom oom'
        DenseHdrBounds h' → ArrLensOk h' congExtractItesArrs vs' →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
          vs'.arena vs'.watch_vec vs'.watch_stk →
        vs'.flags = vs.flags → vs'.values = vs.values → vs'.arena = vs.arena →
        g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
        (∀ idx < g_len.toNat, vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
        CongGateSeqOk maxA F_cur h'.cur_vars.toNat vs'.scratch_buf ret.toNat 0 →
        (Eq (h'.At hp) ⋆ ArrSet h' congExtractItesArrs vs' ⋆ R) m' → Q (ret, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
