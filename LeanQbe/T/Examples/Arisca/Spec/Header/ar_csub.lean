/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.Base

/-!
# Specification of `ar_csub` (`Arisca.Spec.Header.ar_csub`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Header

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Spec

/-- WP specification for `ar_csub(cx, al, ah, bl, bh)`. -/
@[expose] def arCsubSpec : Spec [i64, i64, i64, i64, i64] [i64, i64] :=
  fun ⟨cx, al, ah, bl, bh, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (R : Mem 64 → Prop),
      MasksOk s.modW s.mlo s.mhi ∧
      (arCtxMem cx s ⋆ R) m ∧
      (∀ lo hi : BitVec 64,
        coeff128 s.modW lo hi =
          coeff128 s.modW al ah - coeff128 s.modW bl bh →
        Q (lo, hi, ⟨⟩) m)

theorem arCsubSpec_xfree : Spec.XFree arCsubSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Header

end
