/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_extract_partition_table`
(`Spec.Sweep.kissat_sweep_extract_partition_table`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint `ArrSet` (`5` arrays: `min_clr`, `shrink_stk`, `work_stk1`, `sim_sig`,
`scratch_buf`) specification of `kissat_sweep_extract_partition_table(h, nv, smask)`. -/
@[expose] def sweepExtractPhtSpec : Spec [i64, i32, i64] [i32] :=
  fun (hp, nv, _smask, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      h.max_vars.toNat < 2 * dimacsBound ∧ h.scratch_cap.toNat < dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ ArrLensOk h sweepExtractPhtArrs vs ∧
      nv.toNat ≤ L.maxV ∧ nv.toNat ≤ h.max_vars.toNat ∧
      (∀ i < nv.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
      SweepPhtOk nv.toNat vs.scratch_buf ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepExtractPhtArrs vs ⋆ R) m ∧
      ∀ (ncls : BitVec 32) (scr' sstk' mclr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with scratch_buf := scr', shrink_stk := sstk', min_clr := mclr' }
        scr'.length = h.scratch_cap.toNat →
        sstk'.length = h.max_vars.toNat → mclr'.length = h.max_vars.toNat →
        (∀ i < h.scratch_cap.toNat, i < swpPhtHead ∨ L.phtMerged ≤ i →
          scr'[i]? = vs.scratch_buf[i]?) →
        ncls.toNat ≤ h.max_vars.toNat → SweepPartitionOk nv.toNat ncls.toNat scr' sstk' →
        (Eq (h.At hp) ⋆ ArrSet h sweepExtractPhtArrs vs' ⋆ R) m' →
        Q (ncls, ()) m'

theorem sweepExtractPhtSpec_xfree : Spec.XFree sweepExtractPhtSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
