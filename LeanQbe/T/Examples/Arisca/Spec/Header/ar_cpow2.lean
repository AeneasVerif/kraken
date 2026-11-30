/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.Base

/-!
# Specification of `ar_cpow2` (`Arisca.Spec.Header.ar_cpow2`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Header

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Spec

/-- WP specification for `ar_cpow2(cx, e)`. -/
@[expose] def arCpow2Spec : Spec [i64, i32] [i64, i64] :=
  fun ⟨cx, e, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (R : Mem 64 → Prop),
      MasksOk s.modW s.mlo s.mhi ∧
      (arCtxMem cx s ⋆ R) m ∧
      (∀ lo hi : BitVec 64,
        coeff128 s.modW lo hi =
          (if e.toNat < 128 then BitVec.ofNat s.modW (2 ^ e.toNat) else 0#(s.modW)) →
        Q (lo, hi, ⟨⟩) m)

theorem arCpow2Spec_xfree : Spec.XFree arCpow2Spec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Header

end
