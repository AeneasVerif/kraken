/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_extract_xor_k`
(`Spec.Congruence.kissat_congruence_extract_xor_k`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`10` arrays) specification of
`kissat_congruence_extract_xor_k(h, k_neg, g_len, g_cap, ht_off, ht_sz)`. -/
@[expose] def congExtractXorKSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (hp, k_neg, g_len, g_cap, ht_off, ht_sz, ()) m Q _ =>
    let k : BitVec 32 := k_neg.setWidth 32
    let neg_p : BitVec 32 := (k_neg >>> 32).setWidth 32
    ∃ (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      4 ≤ maxA ∧ maxA ≤ congAndArityMax ∧
      DenseHdrBounds h ∧ CongCapBounds h ∧ ArrLensOk h congExtractXorKArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      (∀ l < 2 * h.cur_vars.toNat,
        vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
        vs.values[l]?.getD 0#8 = 0xFF#8) ∧
      (∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])) ∧
      ExtUnsatSound F0 h.cur_vars.toNat F_cur ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      h.cur_level = 0#64 ∧ 3 ≤ k.toNat ∧ k.toNat ≤ 5 ∧ k.toNat ≤ h.cur_vars.toNat ∧
      g_len.toNat ≤ g_cap.toNat ∧ g_cap.toNat ≤ h.scratch_cap.toNat ∧
      CongClHtInv h vs ht_off.toNat ht_sz.toNat ∧
      CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0 ∧
      (∀ i < k.toNat, (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (neg_p &&& 1#32).toNat = (List.range k.toNat).foldl
        (fun acc i => acc ^^^ ((vs.work_stk2[i]?.getD 0#32).toNat % 2)) 0 ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause
        ((List.range k.toNat).map fun i => (vs.work_stk2[i]?.getD 0#32).toNat)) ∧
      (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs ⋆ R) m ∧
      ∀ (ret : BitVec 64) (tmp' : List (BitVec 32)) (lm' : List (BitVec 8))
        (scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := ((vs.set .tmp_lits tmp').set .lit_mark lm').set .scratch_buf scr'
        tmp'.length = h.max_vars.toNat → lm'.length = 2 * h.max_vars.toNat →
        scr'.length = h.scratch_cap.toNat →
        CongLitMarksClear h.max_vars.toNat lm' →
        g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
        (∀ idx < g_len.toNat, scr'[idx]? = vs.scratch_buf[idx]?) →
        (∀ idx, g_cap.toNat ≤ idx → scr'[idx]? = vs.scratch_buf[idx]?) →
        CongGateSeqOk maxA F_cur h.cur_vars.toNat scr' ret.toNat 0 →
        (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs' ⋆ R) m' → Q (ret, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
