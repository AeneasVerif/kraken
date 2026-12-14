/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base

/-!
# Specification of `kissat_compact` (`Spec.Compact.kissat_compact`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint M6 + `ArrSet` (`28` arrays + `swpSchedRegion`) specification of top-level
`kissat_compact(h)`: performs full dead-variable compaction and rewatching (including at positive
decision levels) while preserving `CompactHdrFrame` (`CompactCfgCompat`), `M6ExtW2aRel`,
`CoreWitnessInv`, `ArenaVarsNodup`, `LastLearnedWf`, `FrameDecOk`, and UNSAT soundness
(`r = 20 → F0.Unsat`). -/
@[expose] def compactSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ CompactHdrBounds h ∧
      ArrLensOk h compactArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      FrameDecOk h vs.frame_dec ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h compactArrs vs ⋆
        swpSchedRegion h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        CompactHdrFrame h h' → CompactHdrBounds h' →
        ArrLensOk h' compactArrs vs' →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        FrameDecOk h' vs'.frame_dec →
        h'.dense_mode = 0#64 →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        h'.cur_vars.toNat ≤ h.cur_vars.toNat →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        ((vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
          (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' compactArrs vs' ⋆
          swpSchedRegion h' ⋆ R) m' →
        Q (r, ()) m'

theorem compactSpec_xfree : Spec.XFree compactSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Compact
