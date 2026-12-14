/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Substitute.Base

/-!
# Specification of `kissat_tarjan_pop_scc` (`Spec.Substitute.kissat_tarjan_pop_scc`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Substitute

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Exact `5`-array (`tarjanPopArrs`) specification of
`kissat_tarjan_pop_scc(h, root_lit, lit, mark_root)`: pops one SCC slice `work_stk1[k0 ..< tmp_cnt)`
off the Tarjan stack, assigns the minimum representative to every member, detects direct
contradictions (`repr[x ^ 1] == min_lit` → sets `inconsistent = 1` and records unit), and detects
failed-root literals (`mark_root ≤ tarjan_mark[x ^ 1]` → pushes `root_lit ^ 1`). -/
@[expose] public def tarjanPopSccSpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, root_lit, lit, mark_root, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (k0 : Nat) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h tarjanPopArrs vs ∧ h.inconsistent = 0#64 ∧
      root_lit.toNat < 2 * h.cur_vars.toNat ∧ lit.toNat < 2 * h.cur_vars.toNat ∧
      h.tmp_cnt.toNat ≤ 2 * h.cur_vars.toNat ∧ h.res_sz.toNat ≤ h.max_vars.toNat ∧
      k0 < h.tmp_cnt.toNat ∧ vs.work_stk1[k0]?.getD 0#32 = lit ∧
      (∀ j, k0 < j → j < h.tmp_cnt.toNat → vs.work_stk1[j]?.getD 0#32 ≠ lit) ∧
      (∀ j < h.tmp_cnt.toNat, (vs.work_stk1[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (∀ j, k0 ≤ j → j < h.tmp_cnt.toNat →
        LitEquiv (cnfOfClauses F_cur) (vs.work_stk1[j]?.getD 0#32).toNat lit.toNat) ∧
      PartialReprInv F_cur h.cur_vars.toNat vs.repr ∧
      UnitsSoundInv F_cur h.cur_vars.toNat vs.shrink_stk h.res_sz.toNat ∧
      (mark_root ≠ 0xFFFFFFFF#32 →
        (∀ j, k0 ≤ j → j < h.tmp_cnt.toNat →
          BinReach (cnfOfClauses F_cur) root_lit.toNat (vs.work_stk1[j]?.getD 0#32).toNat) ∧
        (∀ l < 2 * h.cur_vars.toNat,
          mark_root.toNat ≤ (vs.tarjan_mark[l]?.getD 0#32).toNat →
          BinReach (cnfOfClauses F_cur) root_lit.toNat l)) ∧
      (SubstMem hp h tarjanPopArrs vs ⋆ R) m ∧
      ∀ (failed' : Bool) (inc' res_sz' : BitVec 64)
        (repr' trc' units' : List (BitVec 32)) (m' : Mem 64),
        let h' := ((h.set_tmp_cnt (BitVec.ofNat 64 k0)).set_res_sz res_sz').set_inconsistent inc'
        let vs' := { vs with repr := repr', tarjan_reach := trc', shrink_stk := units' }
        repr'.length = 2 * h.max_vars.toNat →
        trc'.length = 2 * h.max_vars.toNat →
        units'.length = h.max_vars.toNat →
        res_sz'.toNat ≤ h.max_vars.toNat →
        PartialReprInv F_cur h.cur_vars.toNat repr' →
        UnitsSoundInv F_cur h.cur_vars.toNat units' res_sz'.toNat →
        (inc' = 0#64 ∨ inc' = 1#64) →
        (inc' ≠ 0#64 → (cnfOfClauses F_cur).Unsat) →
        (inc' = 0#64 →
          (∀ j, k0 ≤ j → j < h.tmp_cnt.toNat →
            let x := (vs.work_stk1[j]?.getD 0#32).toNat
            repr'[x]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
            trc'[x]?.getD 0#32 = 0xFFFFFFFF#32) ∧
          (∀ l < 2 * h.cur_vars.toNat,
            (∀ j, k0 ≤ j → j < h.tmp_cnt.toNat → (vs.work_stk1[j]?.getD 0#32).toNat ≠ l) →
            repr'[l]? = vs.repr[l]? ∧ trc'[l]? = vs.tarjan_reach[l]?)) →
        (SubstMem hp h' tarjanPopArrs vs' ⋆ R) m' →
        Q (failed', ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Substitute
