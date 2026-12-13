/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_simulate` (`Spec.Sweep.kissat_sweep_simulate`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint `ArrSet` (`4` arrays: `work_stk1`, `sim_sig`, `glue_used`, `scratch_buf`)
specification of `kissat_sweep_simulate(h, nv, tick_lim)`. Updates `h.fuel`, `sim_sig`,
`glue_used[2..3]`, and `scratch_buf`, returning `0xFFFFFFFF#32` only when `F_cur` is unsatisfiable.
-/
@[expose] def sweepSimSpec : Spec [i64, i32, i64] [i32] :=
  fun (hp, nv, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepKittenHdr h hp ∧ ArrLensOk h sweepSimArrs vs ∧
      SweepConeOk F_cur h vs nv.toNat ∧ SweepHwmOk h vs.glue_used vs.scratch_buf ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepSimArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 32) (fuel' : BitVec 64) (sig' : List (BitVec 64))
        (gu' scr' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_fuel fuel'
        let vs' := ((vs.set .sim_sig sig').set .glue_used gu').set .scratch_buf scr'
        let L := kittenLayoutOfCap h.scratch_cap.toNat
        sig'.length = h.max_vars.toNat → gu'.length = 64 →
        scr'.length = h.scratch_cap.toNat → fuel'.toNat ≤ h.fuel.toNat →
        (∀ i < 64, i ≠ 2 → i ≠ 3 → gu'[i]? = vs.glue_used[i]?) →
        (∀ i < L.k6Base, scr'[i]? = vs.scratch_buf[i]?) →
        (kittenStateOfScratch L scr').nv = (kittenStateOfScratch L vs.scratch_buf).nv →
        SweepConeOk F_cur h' vs' nv.toNat → SweepHwmOk h' vs'.glue_used vs'.scratch_buf →
        (r = 0xFFFFFFFF#32 → (cnfOfClauses F_cur).Unsat) →
        (r ≠ 0xFFFFFFFF#32 → r.toNat ≤ 64) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepSimArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem sweepSimSpec_xfree : Spec.XFree sweepSimSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
