/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_def_kitten_extract_and_solve`
(`Spec.Definition.kissat_def_kitten_extract_and_solve`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates

/-- Canonical witness-free `6`-array contract for `kissat_def_kitten_extract_and_solve`. -/
@[expose] def defKittenExtractAndSolveSpec : Spec [i64, i32, i32, i32, .bool, i32] [.bool] :=
  fun (hp, v, np, nn, _second_pass, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defExtractArrs vs ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧ m8MinCap ≤ h.scratch_cap.toNat ∧
      v.toNat < h.cur_vars.toNat ∧ np.toNat ≤ m8NegOff ∧ nn.toNat ≤ m8NegOff ∧
      (∀ i < np.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[m8NegOff + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defExtractArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (fuel' : BitVec 64)
        (tmp' wsort' tmk' scr' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_fuel fuel'
        let vs' :=
          { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk', scratch_buf := scr' }
        DefArrLensOk h' defExtractArrs vs' →
        TmkZeroArr tmk' h.cur_vars.toNat →
        fuel'.toNat ≤ h.fuel.toNat →
        (∀ i < m8PosMask, scr'[i]? = vs.scratch_buf[i]?) →
        (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = vs.scratch_buf[i]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defExtractArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Definition
