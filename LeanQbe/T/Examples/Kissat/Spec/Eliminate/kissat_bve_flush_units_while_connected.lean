/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base

/-!
# Specification of `kissat_bve_flush_units_while_connected`
(`Spec.Eliminate.kissat_bve_flush_units_while_connected`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates

/-- Small-footprint `ArrSet` (`15`-array) specification of
`kissat_bve_flush_units_while_connected(h, has_heap)`: propagates pending level-0 units in dense
mode while the occurrence lists are connected, removes satisfied clauses from occurrence watches
(marking them `PH_GARB`, updating `flags` and optionally the BVE heap when
`has_heap && 2048 ≤ h.scratch_cap`), and returns `false` iff `F0.Unsat`. -/
@[expose] def bveFlushUnitsWhileConnectedSpec : Spec [i64, .bool] [.bool] :=
  fun (hp, has_heap, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h bveFlushArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (has_heap = true → 2048 ≤ h.scratch_cap.toNat →
        (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h bveFlushArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BveFlushFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' bveFlushArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        vs'.frame_trail = vs.frame_trail →
        (has_heap = false → vs'.scratch_buf = vs.scratch_buf) →
        (has_heap = true → 2048 ≤ h.scratch_cap.toNat →
          ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) ∧
          (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
        (ok = false → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' bveFlushArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

theorem bveFlushUnitsWhileConnectedSpec_xfree :
    Spec.XFree bveFlushUnitsWhileConnectedSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Eliminate