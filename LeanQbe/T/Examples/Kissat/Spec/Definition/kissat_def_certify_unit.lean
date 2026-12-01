/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_def_certify_unit`
(`Spec.Definition.kissat_def_certify_unit`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Canonical witness-free contract for `kissat_def_certify_unit`. -/
@[expose] def defCertifyUnitSpec : Spec [i64, i32, i32, i32, i32, i32] [.bool] :=
  fun (hp, _v, unit, side_off, side_cnt, side_mask, ()) m Q _ =>
    ∃ (h : FullHdr) (F : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defUnitArrs vs ∧
      DefValsOk F h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧ m7DefMinCap ≤ h.scratch_cap.toNat ∧
      unit.toNat < 2 * h.cur_vars.toNat ∧
      side_cnt.toNat ≤ m8NegOff ∧ side_off.toNat + side_cnt.toNat ≤ m8PosMask ∧
      (side_mask = 1024#32 ∨ side_mask = 1040#32 ∨
        side_mask = 4002#32 ∨ side_mask = 4066#32) ∧
      ((side_mask = 1024#32 ∨ side_mask = 1040#32) → side_cnt.toNat ≤ m7NegOff) ∧
      (∀ i < side_cnt.toNat,
        DefEntryOk F vs.arena h.cur_vars.toNat unit.toNat
          (vs.scratch_buf[side_off.toNat + i]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DefUnitExt F false (h, vs) (h', vs') →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (∀ i < fidK6Base, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Definition
