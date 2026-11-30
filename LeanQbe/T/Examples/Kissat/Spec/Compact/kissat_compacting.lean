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
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint header-only read-only specification of `kissat_compacting(h)`:
returns `true` only at root level in sparse mode with `> 10%` fixed variables (`0` arrays). -/
@[expose] def compactNeededSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      h.cur_vars.toNat < 2 ^ 60 ∧
      (Eq (h.At hp) ⋆ R) m ∧
      ∀ res : Bool,
        (res = true → h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
          0 < h.cur_vars.toNat ∧ h.unassigned.toNat < h.cur_vars.toNat ∧
          h.cur_vars.toNat < 10 * (h.cur_vars.toNat - h.unassigned.toNat)) →
        Q (res, ()) m

theorem compactNeededSpec_xfree : Spec.XFree compactNeededSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Compact
