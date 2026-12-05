/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_find_gates_dir`
(`Spec.Definition.kissat_find_gates_dir`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates

/-- Canonical witness-free `20`-array V2 contract for `kissat_find_gates_dir(h, v, np, nn, swap)`.
Supports M8 BVE gate extraction (including `kissat_bve_elim_clause` on satisfied arena clauses)
and falls back to `kissat_find_definition_dir`. -/
@[expose] def findGatesDirSpec : Spec [i64, i32, i32, i32, .bool] [] :=
  fun (hp, v, np, nn, _swap, ()) m Q _ =>
    ∃ (h : FullHdr) (F : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DefGatesM8Bounds h ∧ DefArrLensOk h defGatesM8Arrs vs ∧
      DefValsOk F h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      LitMarkClear vs.lit_mark ∧ TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      v.toNat < h.cur_vars.toNat ∧ np.toNat ≤ m8NegOff ∧ nn.toNat ≤ m8NegOff ∧
      (∀ i < np.toNat,
        DefEntryOk F vs.arena h.cur_vars.toNat (2 * v.toNat)
          (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        DefEntryOk F vs.arena h.cur_vars.toNat (2 * v.toNat + 1)
          (vs.scratch_buf[m8NegOff + j]?.getD 0#32)) ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      DefNonBinDisjoint vs.scratch_buf vs.arena np.toNat nn.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h defGatesM8Arrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DefGatesM8Ext F np.toNat nn.toNat vs.scratch_buf (h, vs) (h', vs') →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs.scratch_buf[m8NegOff + j]?) →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' defGatesM8Arrs vs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Definition