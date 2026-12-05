/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base

/-!
# Specification of `kissat_resume_sparse_nosort` (`Spec.Dense.kissat_resume_sparse_nosort`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Dense

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint M6 + `ArrSet` (`14` arrays) specification of `kissat_resume_sparse_nosort(h)`:
rebuilds sparse 2WL watches from level-0 dense occurrence lists and propagates to fixpoint. -/
@[expose] def resumeSparseNosortSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h resumeSparseArrs vs ∧
      (∃ F_cur, Level0WitnessInv F0 F_cur h vs) ∧
      (vs.frame_trail[0]?.getD 0#32).toNat ≤ h.trail_end.toNat ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h resumeSparseArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        DenseHdrFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' resumeSparseArrs vs' →
        (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        h'.dense_mode = 0#64 →
        (r ≠ 20#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        ((vs.frame_trail[0]?.getD 0#32).toNat ≤ h.trail_end.toNat →
          (vs'.frame_trail[0]?.getD 0#32).toNat ≤ h'.trail_end.toNat) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' resumeSparseArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem resumeSparseNosortSpec_xfree : Spec.XFree resumeSparseNosortSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Dense
