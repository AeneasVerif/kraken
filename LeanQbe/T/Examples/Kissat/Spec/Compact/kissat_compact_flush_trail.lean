/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base

/-!
# Specification of `kissat_compact_flush_trail` (`Spec.Compact.kissat_compact_flush_trail`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint M6 + `ArrSet` (`22` arrays) specification of `kissat_compact_flush_trail(h)`:
flushes the root-level trail (or unflushed level-0 literals) before variable compaction while
preserving `M6ExtW2aRel`, `DenseHdrFrame`, `CoreWitnessInv`, `ArenaVarsNodup`, and
`arenaClauseRefs`. -/
@[expose] def compactFlushSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ h.delayed_cap.toNat < dimacsBound ∧
      ArrLensOk h compactFlushArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h compactFlushArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        DenseHdrFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' compactFlushArrs vs' →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.dense_mode = 0#64 →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        h'.first_reducible = h.first_reducible →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → h'.unflushed = 0#64 ∧ h'.propagated = h'.trail_end ∧
          h'.inconsistent = 0#64 ∧ (h'.cur_level = 0#64 → h'.trail_end = 0#64)) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' compactFlushArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem compactFlushSpec_xfree : Spec.XFree compactFlushSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Compact
