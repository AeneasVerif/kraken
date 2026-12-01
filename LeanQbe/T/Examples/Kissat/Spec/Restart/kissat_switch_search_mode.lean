/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Restart.Base

/-!
# Specification of `kissat_switch_search_mode` (`Spec.Restart.kissat_switch_search_mode`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Restart

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint contract for `kissat_switch_search_mode(h)`: owns `FullHdr`, `M6HdrExt`, and
the `6` arrays `switchModeArrs`, toggling focused/stable search mode and updating `M6HdrExt` and
heap/queue/average state (`SwitchModePost`). -/
@[expose] def switchModeSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SwitchModeOk h vs ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h switchModeArrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        SwitchModePost hp h h' ext' vs vs' →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' switchModeArrs vs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Restart
