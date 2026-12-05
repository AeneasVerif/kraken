/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_find_gates_fallback`
(`Spec.Definition.kissat_find_gates_fallback`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates

/-- Canonical witness-free contract for `kissat_find_gates_fallback`. -/
@[expose] def findGatesFallbackSpec : Spec [i64, i32, i32, i32] [] :=
  fun (hp, v, np, nn, ()) m Q _ =>
    ∃ (h : FullHdr) (F : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defGatesArrs vs ∧
      DefValsOk F h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      LitMarkClear vs.lit_mark ∧ TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧
      m7MinCap ≤ h.scratch_cap.toNat ∧
      v.toNat < h.cur_vars.toNat ∧ np.toNat ≤ m7NegOff ∧ nn.toNat ≤ m7NegOff ∧
      (∀ i < np.toNat,
        DefEntryOk F vs.arena h.cur_vars.toNat (2 * v.toNat)
          (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        DefEntryOk F vs.arena h.cur_vars.toNat (2 * v.toNat + 1)
          (vs.scratch_buf[m7NegOff + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defGatesArrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DefUnitExt F true (h, vs) (h', vs') →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (∀ j < nn.toNat, vs'.scratch_buf[m7NegOff + j]? = vs.scratch_buf[m7NegOff + j]?) →
        (1059 < h.scratch_cap.toNat → vs'.scratch_buf[1059]? = vs.scratch_buf[1059]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defGatesArrs vs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Definition
