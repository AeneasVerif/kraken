/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_variable` (`Spec.Sweep.kissat_sweep_variable`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint `ArrSet` (`31` arrays) specification of
`kissat_sweep_variable(h, root_v, tick_lim)`: sweeps a single root variable `root_v`, restoring
`SweepTmkZero` and preserving `SweepDenseInvW`, `CongReprInv`, and `KittenHwmClean`. -/
@[expose] def sweepVarSpec : Spec [i64, i32, i64] [i64] :=
  fun (hp, root_v, _tlim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepKittenHdr h hp ∧ SweepDenseInvW F0 F_cur h vs ∧ ArrLensOk h sweepVarArrs vs ∧
      root_v.toNat < h.cur_vars.toNat ∧ SweepTmkZero h.cur_vars.toNat vs.tarjan_mark ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (vs.glue_used[swpGuHwm]?.getD 0#32)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf) ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepVarArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.fuel.toNat ≤ h.fuel.toNat →
        SweepKittenHdr h' hp → SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepVarArrs vs' →
        (∀ a : ArrayFieldTag, a ∉ sweepVarArrs → vs' a = vs a) →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        SweepTmkZero h'.cur_vars.toNat vs'.tarjan_mark →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        (∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 →
          i ≠ 24 → i ≠ 25 → i ≠ swpGuHwm → i ≠ swpGuImported →
          vs'.glue_used[i]? = vs.glue_used[i]?) →
        KittenHwmClean (kittenLayoutOfCap h'.scratch_cap.toNat)
          (vs'.glue_used[swpGuHwm]?.getD 0#32)
          (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf) →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepVarArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem sweepVarSpec_xfree : Spec.XFree sweepVarSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
