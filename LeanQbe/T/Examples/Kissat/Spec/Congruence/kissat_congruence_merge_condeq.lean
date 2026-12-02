/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_merge_condeq`
(`Spec.Congruence.kissat_congruence_merge_condeq`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint specification of
`kissat_congruence_merge_condeq(h, cond, pos_n, neg_n, g_len, g_cap)`
over `.scratch_buf` (`u32`) and `.work_stk1` / `.work_stk2` (`u64`). -/
@[expose] def congMergeCondeqSpec : Spec [i64, i32, i64, i64, i32, i32] [i32] :=
  fun (hp, cond, pos_n, neg_n, g_len, g_cap, ()) m Q _ =>
    ∃ (maxA : Nat) (F_cur : List (List Nat)) (h : FullHdr)
      (scr : List (BitVec 32)) (wk1 wk2 : List (BitVec 64)) (R : Mem 64 → Prop),
      3 ≤ maxA ∧ maxA ≤ congAndArityMax ∧
      h.max_vars.toNat < 2 * dimacsBound ∧ h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.scratch_cap.toNat < dimacsBound ∧
      3 ≤ h.cur_vars.toNat ∧ cond.toNat < 2 * h.cur_vars.toNat ∧
      scr.length = h.scratch_cap.toNat ∧ g_cap.toNat ≤ h.scratch_cap.toNat ∧
      pos_n.toNat ≤ wk1.length ∧ neg_n.toNat ≤ wk2.length ∧
      wk1.length < 2 ^ 61 ∧ wk2.length < 2 ^ 61 ∧
      (∀ k < pos_n.toNat,
        CondEqElemOk F_cur h.cur_vars.toNat (litNeg cond.toNat) (wk1[k]?.getD 0#64)) ∧
      (∀ k < neg_n.toNat,
        CondEqElemOk F_cur h.cur_vars.toNat cond.toNat (wk2[k]?.getD 0#64)) ∧
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr g_len.toNat 0 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆
        array64 h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2 ⋆ R) m ∧
      ∀ (ret : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = h.scratch_cap.toNat →
        (g_len.toNat ≤ g_cap.toNat → g_len.toNat ≤ ret.toNat ∧ ret.toNat ≤ g_cap.toNat) →
        (∀ idx < g_len.toNat, scr'[idx]? = scr[idx]?) →
        CongGateSeqOk maxA F_cur h.cur_vars.toNat scr' ret.toNat 0 →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
          array64 h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2 ⋆ R) m' → Q (ret, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
