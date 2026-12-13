/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.Cardinality.Base

/-!
# Specification of `vibesat_card_refute` (`Vibesat.Spec.Cardinality.vibesat_card_refute`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.Cardinality

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search

/-- FrameCalc specification of `vibesat_card_refute(h)`:
runs the exact root-level (`h.cur_level = 0#64`) AMO-clique / pigeonhole cardinality refuter
using only scratch arrays (`work_stk1`, `work_stk2`, `wsort`, `tarjan_reach`), preserving
`SearchSparseInv` and `h` on `1ULL` return, and certifying `F0.Unsat` (with
`h'.inconsistent = 1#64` whenever `h.inconsistent = 0#64`) on `20ULL` return. -/
@[expose] def vibesatCardRefuteSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      (SearchPrepMem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → SearchHdrBounds h' → ArrLensOk h' preprocessArrs vs' →
        (r = 1#64 ∨ r = 20#64) →
        h'.fuel = h.fuel → h'.cur_level = 0#64 →
        (r = 1#64 → h' = h ∧ SearchSparseInv F0 h' vs') →
        (r = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64 ∧
          (h.inconsistent = 0#64 → h'.inconsistent = 1#64)) →
        (SearchPrepMem hp h' ext vs' ⋆ R) m' →
        Q (r, ()) m'

theorem vibesatCardRefuteSpec_xfree : Spec.XFree vibesatCardRefuteSpec := by
  unfold vibesatCardRefuteSpec
  xfree

end LeanQbe.T.Examples.Vibesat.Spec.Cardinality
