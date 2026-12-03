/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_build_partition_table`
(`Spec.Sweep.kissat_sweep_build_partition_table`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint `ArrSet` (`4` arrays: `values`, `work_stk1`, `sim_sig`, `scratch_buf`)
specification of `kissat_sweep_build_partition_table(h, nv, smask)`. -/
@[expose] def sweepBuildPhtSpec : Spec [i64, i32, i64] [] :=
  fun (hp, nv, _smask, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      h.max_vars.toNat < 2 * dimacsBound ∧ h.scratch_cap.toNat < dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ ArrLensOk h sweepBuildPhtArrs vs ∧
      0 < L.maxV ∧ nv.toNat ≤ L.maxV ∧ nv.toNat ≤ 2 * h.max_vars.toNat ∧
      (∀ i < nv.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepBuildPhtArrs vs ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = h.scratch_cap.toNat →
        (∀ i < h.scratch_cap.toNat, i < swpPhtHead ∨ L.phtMerged ≤ i →
          scr'[i]? = vs.scratch_buf[i]?) →
        SweepPhtOk nv.toNat scr' →
        (Eq (h.At hp) ⋆ ArrSet h sweepBuildPhtArrs { vs with scratch_buf := scr' } ⋆ R) m' →
        Q () m'

theorem sweepBuildPhtSpec_xfree : Spec.XFree sweepBuildPhtSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
