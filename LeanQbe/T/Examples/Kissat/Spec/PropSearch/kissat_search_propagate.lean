/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base

/-!
# Specification of `kissat_search_propagate` (`Spec.PropSearch.kissat_search_propagate`)

(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `public section`, `1` `: Spec` decl.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.PropSearch

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint (`19`-array `propSearchArrs` + `M6HdrExt`) specification of
`kissat_search_propagate(h)`. -/
@[expose] public def searchPropagateSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ PropSearchHdrBounds h ∧ ArrLensOk h propSearchArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode = 0#64 ∧
      (PropSearchM6Mem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64))
        (vs' : ArrVals) (m' : Mem 64),
        (DenseWatchLargeOk h vs →
          SearchPropPost true false 0xFFFFFFFF#64 F0 F_cur hp h h' ext ext' vs vs' r) →
        (h.oom ≠ 0#64 → SearchPropOomPost F0 F_cur hp h h' ext ext' vs vs' r) →
        (PropSearchM6Mem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

public theorem searchPropagateSpec_xfree : Spec.XFree searchPropagateSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.PropSearch
