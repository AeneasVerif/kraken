/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base

/-!
# Specification of `kissat_propagate_beyond_conflicts`
(`Spec.PropSearch.kissat_propagate_beyond_conflicts`)

(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `public section`, `1` `: Spec` decl.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.PropSearch

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint (`19`-array `propSearchArrs` + `M6HdrExt`) specification of
`kissat_propagate_beyond_conflicts(h)`. -/
@[expose] public def propagateBeyondConflictsSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ PropSearchHdrBounds h ∧ ArrLensOk h propSearchArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode = 0#64 ∧
      (PropSearchM6Mem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64))
        (vs' : ArrVals) (m' : Mem 64),
        SearchPropPost false true 0xFFFFFFFF#64 F0 F_cur hp h h' ext ext' vs vs' r →
        (PropSearchM6Mem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

public theorem propagateBeyondConflictsSpec_xfree :
    Spec.XFree propagateBeyondConflictsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.PropSearch
