/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_worklist_extract`
(`Spec.Congruence.kissat_congruence_worklist_extract`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Valid 3-word occurrence node offset in `[g_len, occ_end)`. -/
@[expose] def CongOccNodeOff (g_len occ_end nd : Nat) : Prop :=
  g_len ≤ nd ∧ nd + 2 < occ_end ∧ (nd - g_len) % 3 = 0

/-- Singly-linked occurrence pointer chain starting at `cur` through `scr[u + 2]`,
terminated by `0xFFFFFFFF`. -/
@[expose] def CongOccNext (scr : List (BitVec 32)) : BitVec 32 → List Nat → Prop
  | cur, [] => cur = 0xFFFFFFFF#32
  | cur, u :: rest =>
      cur = BitVec.ofNat 32 u ∧
      CongOccNext scr (scr[u + 2]?.getD 0xFFFFFFFF#32) rest

/-- FIFO tail pointer of an occurrence bucket chain (`0xFFFFFFFF` if empty, last node otherwise). -/
@[expose] def CongOccTail (tail : BitVec 32) : List Nat → Prop
  | [] => tail = 0xFFFFFFFF#32
  | [u] => tail = BitVec.ofNat 32 u
  | _ :: v :: rest => CongOccTail tail (v :: rest)

/-- Disjoint acyclic FIFO bucket-list invariant on `scr[g_len ..< occ_end)`,
`scr[bkt_off ..< bkt_off + occ_bkt)`, and `scr[tail_off ..< tail_off + occ_bkt)`. -/
@[expose] def CongOccListsOk (g_len occ_end ctrl_off occ_bkt bkt_off tail_off : Nat)
    (scr : List (BitVec 32)) : Prop :=
  g_len ≤ occ_end ∧ occ_end ≤ ctrl_off ∧ (occ_end - g_len) % 3 = 0 ∧
  (∀ nd, CongOccNodeOff g_len occ_end nd →
    let gn := scr[nd]?.getD 0#32
    gn.toNat < g_len ∧ CongGateInSeq scr g_len gn.toNat 0) ∧
  ∃ chains : Nat → List Nat,
    (∀ b < occ_bkt,
      (∀ u ∈ chains b, CongOccNodeOff g_len occ_end u) ∧
      (chains b).Nodup ∧
      CongOccNext scr (scr[bkt_off + b]?.getD 0xFFFFFFFF#32) (chains b) ∧
      CongOccTail (scr[tail_off + b]?.getD 0xFFFFFFFF#32) (chains b)) ∧
    (∀ b1 < occ_bkt, ∀ b2 < occ_bkt, b1 ≠ b2 → ∀ u ∈ chains b1, u ∉ chains b2)

/-- Small-footprint `ArrSet` (`24` arrays) specification of
`kissat_congruence_worklist_extract(h, g_len, ctrl_off, tick_lim)`. -/
@[expose] def congWorklistExtractSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (hp, g_len, ctrl_off, _tick_lim, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat) (R : Mem 64 → Prop),
      ArrLensOk h congEvalGateArrs vs ∧
      CongDenseCore F0 F_cur h vs ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      0 < g_len.toNat ∧ g_len.toNat ≤ ctrl_off.toNat ∧
      CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0 ∧
      CongCtrlLayout h vs.scratch_buf g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off
        inq_off q_off ht_off ht_sz ∧
      CongHtInv congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf vs.scratch_buf
        g_len.toNat ht_off ht_sz ∧
      (Eq (h.At hp) ⋆ ArrSet h congEvalGateArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (ht_sz' : Nat) (m' : Mem 64),
        h.CfgEq h' → ArrLensOk h' congEvalGateArrs vs' →
        CongDenseCore F0 F_cur h' vs' →
        CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        CongGateSeqOk congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf g_len.toNat 0 →
        CongCtrlLayout h' vs'.scratch_buf g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off
          inq_off q_off ht_off ht_sz' →
        CongHtInv congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf vs'.scratch_buf
          g_len.toNat ht_off ht_sz' →
        (∃ occ_end, CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
          vs'.scratch_buf) →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' congEvalGateArrs vs' ⋆ R) m' → Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
