/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Transitive.Base

/-!
# Specification of `kissat_transitive_reduction`
(`Spec.Transitive.kissat_transitive_reduction`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Transitive

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint M6 + `ArrSet` (`21` arrays) specification of
`kissat_transitive_reduction(h, tick_lim)`: root-level transitive binary implication reduction
returning `1#64` or `20#64` (`F0.Unsat`), preserving `M6ExtW2aRel`, `TransReductionFrame`,
`CoreWitnessInv`, and `ArenaPermEq`, while framing `mark`, `lit_mark`, `last_learned`, `frame_dec`,
`red_refs`, `extend_stk`, and all other non-`Transitive` arrays. -/
@[expose] def transitiveReductionSpec : Spec [i64, i64] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h transReductionArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h transReductionArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64))
        (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        TransReductionFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' transReductionArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → (h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
        (r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' transReductionArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem transitiveReductionSpec_xfree : Spec.XFree transitiveReductionSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Transitive
