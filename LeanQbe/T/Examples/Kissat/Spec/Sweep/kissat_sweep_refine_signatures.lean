/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_refine_signatures`
(`Spec.Sweep.kissat_sweep_refine_signatures`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint `ArrSet` (`4` arrays: `work_stk1`, `sim_sig`, `glue_used`, `scratch_buf`)
specification of `kissat_sweep_refine_signatures(h, nv, bit_idx)`. -/
@[expose] def sweepRefineSigSpec : Spec [i64, i32, i32] [] :=
  fun (hp, nv, _bit_idx, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L vs.scratch_buf
      h.max_vars.toNat < 2 * dimacsBound ∧ h.scratch_cap.toNat < dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ ArrLensOk h sweepSimArrs vs ∧
      swpValidEffV L.maxV ks.max_v.toNat ∧ nv.toNat ≤ L.maxV ∧
      ks.nv.toNat ≤ ks.max_v.toNat ∧ nv.toNat ≤ 2 * h.max_vars.toNat ∧
      (∀ i < nv.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepSimArrs vs ⋆ R) m ∧
      ∀ (sig' : List (BitVec 64)) (m' : Mem 64),
        sig'.length = h.max_vars.toNat →
        (Eq (h.At hp) ⋆ ArrSet h sweepSimArrs { vs with sim_sig := sig' } ⋆ R) m' →
        Q () m'

theorem sweepRefineSigSpec_xfree : Spec.XFree sweepRefineSigSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
