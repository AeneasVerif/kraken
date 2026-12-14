/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_equivalence_classes`
(`Spec.Sweep.kissat_sweep_equivalence_classes`)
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

/-- Small-footprint `ArrSet` (`30` arrays) specification of
`kissat_sweep_equivalence_classes(h, nv, part_n, tick_lim)`: refines partition stack
`sim_sig[0 ..< part_n)` to proven literal equivalences in `repr` and `work_stk2`, substituting
equivalent literals immediately via `kissat_sweep_substitute_literal`. -/
@[expose] def sweepClassesSpec : Spec [i64, i32, i32, i64] [i64] :=
  fun (hp, nv, rbit_in, _tlim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L vs.scratch_buf
      SweepKittenHdr h hp ∧ SweepDenseInvW F0 F_cur h vs ∧ ArrLensOk h sweepClassesArrs vs ∧
      SweepConeOk F_cur h vs nv.toNat ∧
      SweepPartStackOk ks.nv.toNat h.max_vars.toNat rbit_in.toNat vs.sim_sig ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      SweepHwmOk h vs.glue_used vs.scratch_buf ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        let L' := kittenLayoutOfCap h'.scratch_cap.toNat
        let ks' := kittenStateOfScratch L' vs'.scratch_buf
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.fuel.toNat ≤ h.fuel.toNat →
        SweepHdrBounds h' → SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepClassesArrs vs' →
        (∀ a : ArrayFieldTag, a ∉ sweepClassesArrs → vs' a = vs a) →
        vs'.work_stk1 = vs.work_stk1 →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        (∀ i < 64, i ≠ 2 → i ≠ 3 → i ≠ 24 → i ≠ 25 → i ≠ swpGuHwm →
          vs'.glue_used[i]? = vs.glue_used[i]?) →
        KittenHwmClean L' (vs'.glue_used[swpGuHwm]?.getD 0#32) ks' →
        (r = 1#64 ∨ r = 20#64) →
        (r = 1#64 → h'.inconsistent = 0#64 ∧
          SweepEqBufOk F_cur h'.cur_vars.toNat vs'.work_stk2 ks'.neq.toNat) →
        (r = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem sweepClassesSpec_xfree : Spec.XFree sweepClassesSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
