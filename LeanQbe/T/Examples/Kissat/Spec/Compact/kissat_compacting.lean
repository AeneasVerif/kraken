/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base

/-!
# Specification of `kissat_compacting` (`Spec.Compact.kissat_compacting`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `1`-array read-only specification of `kissat_compacting(h)`:
returns `true` only in sparse mode when inactive variable count exceeds 10% (`0 < cur_vars`). -/
@[expose] def compactNeededSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (fl : List (BitVec 32)) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      fl.length = h.max_vars.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ R) m ∧
      ∀ res : Bool,
        (res = true → h.dense_mode = 0#64 ∧ 0 < h.cur_vars.toNat) →
        Q (res, ()) m

theorem compactNeededSpec_xfree : Spec.XFree compactNeededSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Compact
