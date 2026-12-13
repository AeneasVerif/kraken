/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base

/-!
# Specification of `kissat_reduce` (`Spec.Reduce.kissat_reduce`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Reduce

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint (`ArrSet`-framed) specification of `kissat_reduce(h, force)`: clause-database
reduction over the `29`-array footprint `reduceArrays` with optional root-level compaction when
`force = false` and witnessed `ReduceForcePost` when `force = true`. -/
@[expose] def reduceSpec : Spec [i64, .bool] [i64] :=
  fun (hp, force, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      ReduceInvW F0 F_cur hp h ext vs ∧
      (force = false → h.delayed_cap.toNat < dimacsBound) ∧
      ((if force then Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h reduceArrays vs
        else ReduceMem hp h ext vs) ⋆ R) m ∧
      ∀ r h' ext' vs' m',
        ReduceCfgCompat h h' →
        ReduceInv F0 hp h' ext' vs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        h'.cur_vars.toNat ≤ h.cur_vars.toNat →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.tmp_len = h.tmp_len →
        h'.min_clr_len = h.min_clr_len →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → h'.cur_level.toNat ≤ h.cur_level.toNat) →
        (force = true → ReduceForcePost F0 F_cur hp h h' ext' vs vs' r) →
        ((vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
          (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) →
        ((if force then Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' reduceArrays vs'
          else ReduceMem hp h' ext' vs') ⋆ R) m' →
        Q (r, ()) m'

theorem reduceSpec_xfree : Spec.XFree reduceSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Reduce
