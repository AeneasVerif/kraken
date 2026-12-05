/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_refine_partition_stack`
(`Spec.Sweep.kissat_sweep_refine_partition_stack`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint `ArrSet` (`5` arrays) specification of
`kissat_sweep_refine_partition_stack(h, nv, part_n)`: splits equivalence classes in `sim_sig`
by the current Kitten assignment `kvals` using `wsort` scratch space while dropping singletons
and assigned/eliminated variables. -/
@[expose] def sweepRefinePartStackSpec : Spec [i64, i32, i32] [i32] :=
  fun (hp, nv, part_n, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L vs.scratch_buf
      SweepKittenHdr h hp ∧ ArrLensOk h sweepRefinePartStackArrs vs ∧
      nv.toNat ≤ L.maxV ∧ swpValidEffV L.maxV ks.max_v.toNat ∧
      ks.nv.toNat ≤ ks.max_v.toNat ∧ ks.nv.toNat ≤ h.max_vars.toNat ∧
      (∀ ki < ks.nv.toNat,
        (vs.scratch_buf[1280 + L.maxV + ki]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
      SweepPartStackOk ks.nv.toNat h.max_vars.toNat part_n.toNat vs.sim_sig ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepRefinePartStackArrs vs ⋆ R) m ∧
      ∀ (out_n : BitVec 32) (wsrt' : List (BitVec 32)) (sig' : List (BitVec 64))
        (m' : Mem 64),
        let vs' := (vs.set .wsort wsrt').set .sim_sig sig'
        wsrt'.length = 2 * h.max_vars.toNat → sig'.length = h.max_vars.toNat →
        SweepPartStackOk ks.nv.toNat h.max_vars.toNat out_n.toNat sig' →
        (Eq (h.At hp) ⋆ ArrSet h sweepRefinePartStackArrs vs' ⋆ R) m' →
        Q (out_n, ()) m'

theorem sweepRefinePartStackSpec_xfree : Spec.XFree sweepRefinePartStackSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
