/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.Base

/-!
# Specification of `ar_aalloc` (`Arisca.Spec.Header.ar_aalloc`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Header

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Spec

/-- WP specification for `ar_aalloc(cx, nbytes)`. -/
@[expose] def arAallocSpec : Spec [i64, i64] [i64] :=
  fun ⟨cx, nbytes, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (R : Mem 64 → Prop),
      0 < s.w.toNat ∧
      s.top.toNat ≤ s.wlen.toNat ∧
      s.w.toNat + s.wlen.toNat < 2 ^ 64 ∧
      (arCtxMem cx s ⋆ region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R) m ∧
      (∀ (ret : BitVec 64) (s' : ArCtxState) (m' : Mem 64),
        let pad := (8 - s.top.toNat % 8) % 8
        let t := s.top.toNat + pad
        ((ret = 0#64 ∧ s' = s ∧
           (arCtxMem cx s ⋆ region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R) m') ∨
         (ret ≠ 0#64 ∧ t + nbytes.toNat ≤ s.wlen.toNat ∧
           ret = s.w + BitVec.ofNat 64 t ∧
           s' = { s with top := BitVec.ofNat 64 (t + nbytes.toNat) } ∧
           (arCtxMem cx s' ⋆
             region (s.w + s.top) pad ⋆
             region ret nbytes.toNat ⋆
             region (s.w + BitVec.ofNat 64 (t + nbytes.toNat))
               (s.wlen.toNat - (t + nbytes.toNat)) ⋆ R) m')) →
        Q (ret, ⟨⟩) m')

theorem arAallocSpec_xfree : Spec.XFree arAallocSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Header

end
