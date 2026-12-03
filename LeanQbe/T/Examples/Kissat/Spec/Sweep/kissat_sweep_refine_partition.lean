/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_refine_partition`
(`Spec.Sweep.kissat_sweep_refine_partition`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint `ArrSet` (`6` arrays: `values`, `min_clr`, `shrink_stk`, `wsort`, `work_stk1`,
`scratch_buf`) specification of `kissat_sweep_refine_partition(h, nv, ncls)`. -/
@[expose] def sweepRefinePartSpec : Spec [i64, i32, i32] [i32] :=
  fun (hp, nv, ncls, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L vs.scratch_buf
      h.max_vars.toNat < 2 * dimacsBound ∧ h.scratch_cap.toNat < dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ ArrLensOk h sweepRefinePartArrs vs ∧
      swpValidEffV L.maxV ks.max_v.toNat ∧ nv.toNat ≤ ks.max_v.toNat ∧
      nv.toNat ≤ h.max_vars.toNat ∧ ncls.toNat ≤ h.max_vars.toNat ∧
      (∀ i < nv.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
      SweepPartitionOk nv.toNat ncls.toNat vs.scratch_buf vs.shrink_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepRefinePartArrs vs ⋆ R) m ∧
      ∀ (new_n : BitVec 32) (scr' sstk' wsort' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with scratch_buf := scr', shrink_stk := sstk', wsort := wsort' }
        scr'.length = h.scratch_cap.toNat →
        sstk'.length = h.max_vars.toNat → wsort'.length = 2 * h.max_vars.toNat →
        (∀ i < h.scratch_cap.toNat, i < swpPhtNext ∨ L.phtMerged ≤ i →
          scr'[i]? = vs.scratch_buf[i]?) →
        new_n.toNat ≤ h.max_vars.toNat → SweepPartitionOk nv.toNat new_n.toNat scr' sstk' →
        (Eq (h.At hp) ⋆ ArrSet h sweepRefinePartArrs vs' ⋆ R) m' →
        Q (new_n, ()) m'

theorem sweepRefinePartSpec_xfree : Spec.XFree sweepRefinePartSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
