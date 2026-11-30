/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.Base

/-!
# Specification of `ar_cfrom_small` (`Arisca.Spec.Header.ar_cfrom_small`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Header

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Spec

/-- WP specification for `ar_cfrom_small(cx, v)`. -/
@[expose] def arCfromSmallSpec : Spec [i64, i64] [i64, i64] :=
  fun ⟨cx, v, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (R : Mem 64 → Prop),
      MasksOk s.modW s.mlo s.mhi ∧
      (arCtxMem cx s ⋆ R) m ∧
      (∀ lo hi : BitVec 64,
        coeff128 s.modW lo hi = BitVec.ofInt s.modW v.toInt →
        Q (lo, hi, ⟨⟩) m)

theorem arCfromSmallSpec_xfree : Spec.XFree arCfromSmallSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Header

end
