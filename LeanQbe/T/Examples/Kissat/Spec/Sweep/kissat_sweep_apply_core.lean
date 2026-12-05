/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_apply_core` (`Spec.Sweep.kissat_sweep_apply_core`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint `ArrSet` (`17` arrays) specification of
`kissat_sweep_apply_core(h, start_off, core_cnt)`: scans `core_cnt` Kitten core CIDs in
`arena[start_off ..< start_off + core_cnt)` and derives global level-0 units or conflict while
preserving `SweepCoreInvW` and `scratch_buf`. -/
@[expose] def sweepApplyCoreSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, start_off, core_cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L vs.scratch_buf
      SweepKittenHdr h hp ∧ SweepCoreInvW F0 F_cur h vs ∧ ArrLensOk h sweepApplyCoreArrs vs ∧
      KittenInv L (ConeModelSet F_cur (sweepKExt L vs.scratch_buf) ks.nv.toNat) ks ∧
      (∀ ki < ks.nv.toNat,
        (vs.scratch_buf[1280 + L.maxV + ki]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
      start_off.toNat + core_cnt.toNat ≤ ks.acap.toNat ∧
      (∀ i < core_cnt.toNat,
        (ks.arena[start_off.toNat + i]?.getD 0xFFFFFFFF#32).toNat < ks.nc.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepApplyCoreArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.fuel = h.fuel →
        SweepHdrBounds h' → SweepCoreInvW F0 F_cur h' vs' →
        ArrLensOk h' sweepApplyCoreArrs vs' →
        (∀ a : ArrayFieldTag, a ∉ sweepApplyCoreArrs → vs' a = vs a) →
        vs'.scratch_buf = vs.scratch_buf →
        (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (ok = true → h'.inconsistent = 0#64) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepApplyCoreArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

theorem sweepApplyCoreSpec_xfree : Spec.XFree sweepApplyCoreSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
