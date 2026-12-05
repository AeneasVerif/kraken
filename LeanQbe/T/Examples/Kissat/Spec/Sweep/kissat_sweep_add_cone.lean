/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_add_cone` (`Spec.Sweep.kissat_sweep_add_cone`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint `ArrSet` (`12` arrays) specification of `kissat_sweep_add_cone(h, root_v)`:
extracts a bounded transitive cone into `Kitten` (`nv | nc << 16`) with lazy variable import,
`SweepConeOk`, and `SweepHwmOk`. -/
@[expose] def sweepConeSpec : Spec [i64, i32] [i64] :=
  fun (hp, root_v, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepHdrBounds h ∧ kittenMinScr ≤ h.scratch_cap.toNat ∧
      SweepDenseInvW F0 F_cur h vs ∧ ArrLensOk h sweepConeArrs vs ∧
      root_v.toNat < h.cur_vars.toNat ∧ SweepTmkZero h.cur_vars.toNat vs.tarjan_mark ∧
      KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (vs.glue_used[swpGuHwm]?.getD 0#32)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf) ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        let nv := (r &&& 0xFFFF#64).toNat
        let nc := (r >>> 16).toNat
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.wlen = h.wlen →
        h'.fuel = h.fuel → h'.trail_end = h.trail_end → h'.propagated = h.propagated →
        h'.inconsistent = h.inconsistent → h'.oom = h.oom →
        SweepHdrBounds h' →
        (∀ a : ArrayFieldTag, a ∉ sweepConeArrs → vs' a = vs a) →
        vs'.values = vs.values → vs'.watch_vec = vs.watch_vec →
        vs'.watch_stk = vs.watch_stk → vs'.repr = vs.repr →
        (∀ v < h.max_vars.toNat,
          (vs'.flags[v]?.getD 0#32 &&& ~~~0x00000400#32) =
          (vs.flags[v]?.getD 0#32 &&& ~~~0x00000400#32)) →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepConeArrs vs' →
        SweepConeOk F_cur h' vs' nv → nc ≤ 3 * kittenMaxVars h'.scratch_cap.toNat →
        r.toNat = nv + nc * 2 ^ 16 →
        (∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 →
          i ≠ swpGuHwm → i ≠ swpGuImported → vs'.glue_used[i]? = vs.glue_used[i]?) →
        SweepHwmOk h' vs'.glue_used vs'.scratch_buf →
        (∀ v < h.cur_vars.toNat, vs'.tarjan_mark[v]?.getD 0#32 ≠ 0#32 →
          ∃ i < nv, (vs'.work_stk1[i]?.getD 0#32).toNat = v) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem sweepConeSpec_xfree : Spec.XFree sweepConeSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
