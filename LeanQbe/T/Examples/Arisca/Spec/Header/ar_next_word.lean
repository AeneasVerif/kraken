/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.Base

/-!
# Specification of `ar_next_word` (`Arisca.Spec.Header.ar_next_word`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Header

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Spec

/-- WP specification for `ar_next_word(cx)`. -/
@[expose] def arNextWordSpec : Spec [i64] [.bool, i32] :=
  fun ⟨cx, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (artBytes : List UInt8) (R : Mem 64 → Prop),
      s.art.toNat + artBytes.length < 2 ^ 64 ∧
      4 * s.nw.toNat ≤ artBytes.length ∧
      (arCtxMem cx s ⋆ bytes s.art artBytes ⋆ R) m ∧
      (∀ (ok : Bool) (v : BitVec 32) (s' : ArCtxState) (m' : Mem 64),
        (if s.pos.toNat < s.nw.toNat then
          ok = true ∧ v = BitVec.ofNat 32 (wordAt artBytes s.pos.toNat) ∧
          s' = { s with pos := s.pos + 1 }
        else
          ok = false ∧ v = 0#32 ∧ s' = s) →
        (arCtxMem cx s' ⋆ bytes s.art artBytes ⋆ R) m' →
        Q (ok, v, ⟨⟩) m')

theorem arNextWordSpec_xfree : Spec.XFree arNextWordSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Header

end
