/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_eval_gate`
(`Spec.Congruence.kissat_congruence_eval_gate`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`24` arrays) specification of
`kissat_congruence_eval_gate(h, g, ht_off, ht_sz, next_ep, ctrl_off)`. -/
@[expose] def congEvalGateSpec : Spec [i64, i64, i64, i64, i32, i64] [i64] :=
  fun (hp, g, ht_off, ht_sz, _next_ep, ctrl_off, ()) m Q _ =>
    ∃ (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (scr0 : List (BitVec 32)) (g_len occ_bkt bkt_off tail_off inq_off q_off : Nat)
      (R : Mem 64 → Prop),
      maxA ≤ congAndArityMax ∧ ArrLensOk h congEvalGateArrs vs ∧
      CongDenseCore F0 F_cur h vs ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      0 < ht_sz.toNat ∧ ht_sz.toNat < 2 ^ 30 ∧
      g.toNat < g_len ∧ g_len ≤ ht_off.toNat ∧
      ht_off.toNat + ht_sz.toNat ≤ h.scratch_cap.toNat ∧
      (∀ idx < g_len, vs.scratch_buf[idx]? = scr0[idx]?) ∧
      CongGateAt maxA F_cur h.cur_vars.toNat scr0 g_len g.toNat ∧
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr0 g_len 0 ∧
      CongGateInSeq scr0 g_len g.toNat 0 ∧
      CongHtInv maxA F_cur h.cur_vars.toNat scr0 vs.scratch_buf
        g_len ht_off.toNat ht_sz.toNat ∧
      CongCtrlLayout h vs.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off
        inq_off q_off ht_off.toNat ht_sz.toNat ∧
      let mode := vs.scratch_buf[ctrl_off.toNat + 10]?.getD 0#32
      let dst := vs.scratch_buf[ctrl_off.toNat + 11]?.getD 0#32
      ((mode ≠ 0xFFFFFFFF#32 ∧ mode ≠ 0xFFFFFFFE#32 ∧ mode ≠ 0xFFFFFFFD#32) →
        dst.toNat < 2 * h.cur_vars.toNat ∧ LitEquiv (cnfOfClauses F_cur) mode.toNat dst.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h congEvalGateArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → ArrLensOk h' congEvalGateArrs vs' →
        CongDenseCore F0 F_cur h' vs' →
        CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        let stride0 := congGateStride (scr0[g.toNat + 1]?.getD 0#32)
        (∀ idx < g_len, (idx < g.toNat ∨ g.toNat + 2 + stride0 ≤ idx) →
          vs'.scratch_buf[idx]? = scr0[idx]?) →
        CongGateSeqOk maxA F_cur h'.cur_vars.toNat vs'.scratch_buf g_len 0 →
        congGateStride (vs'.scratch_buf[g.toNat + 1]?.getD 0#32) = stride0 →
        congGateArity (vs'.scratch_buf[g.toNat + 1]?.getD 0#32) ≤
          congGateArity (scr0[g.toNat + 1]?.getD 0#32) →
        CongHtInv maxA F_cur h'.cur_vars.toNat vs'.scratch_buf vs'.scratch_buf
          g_len ht_off.toNat ht_sz.toNat →
        CongCtrlLayout h' vs'.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off
          inq_off q_off ht_off.toNat ht_sz.toNat →
        vs'.scratch_buf[ctrl_off.toNat + 4]? = vs.scratch_buf[ctrl_off.toNat + 4]? ∧
        vs'.scratch_buf[ctrl_off.toNat + 8]? = vs.scratch_buf[ctrl_off.toNat + 8]? ∧
        vs'.scratch_buf[ctrl_off.toNat + 9]? = some (BitVec.ofNat 32 tail_off) ∧
        vs'.scratch_buf[ctrl_off.toNat + 10]? = vs.scratch_buf[ctrl_off.toNat + 10]? ∧
        vs'.scratch_buf[ctrl_off.toNat + 11]? = vs.scratch_buf[ctrl_off.toNat + 11]? ∧
        (∀ idx < h.scratch_cap.toNat, idx < ht_off.toNat →
          (idx < g.toNat ∨ g.toNat + 2 + stride0 ≤ idx) →
          idx ≠ ctrl_off.toNat + 5 →
          ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
          ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
          vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
        ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' congEvalGateArrs vs' ⋆ R) m' → Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
