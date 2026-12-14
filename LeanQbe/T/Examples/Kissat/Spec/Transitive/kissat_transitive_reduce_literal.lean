/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Transitive.Base

/-!
# Specification of `kissat_transitive_reduce_literal`
(`Spec.Transitive.kissat_transitive_reduce_literal`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Transitive

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`16` arrays) specification of
`kissat_transitive_reduce_literal(h, src, stop_early)`: bounded level-0 binary-implication BFS
removing transitively redundant binary watches from `src` and assigning `src` as a unit on failed
literal detection, while framing `arena`, `work_stk1`, `mark`, `lit_mark`, `last_learned`,
`wsort`, `delayed`, and `scratch_buf`. -/
@[expose] def transitiveReduceLiteralSpec : Spec [i64, i32, .bool] [.bool] :=
  fun (hp, src, _stop_early, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ ArrLensOk h transLitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      src.toNat < 2 * h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h transLitArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        TransLitFrame h h' → vs'.arena = vs.arena →
        DenseHdrBounds h' → ArrLensOk h' transLitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        (ok = false → F0.Unsat) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' transLitArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

theorem transitiveReduceLiteralSpec_xfree : Spec.XFree transitiveReduceLiteralSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Transitive
