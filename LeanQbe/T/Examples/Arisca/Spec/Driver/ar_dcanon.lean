/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base

/-!
# Specification of `ar_dcanon` (`Arisca.Spec.Driver.ar_dcanon`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly

/-- WP specification for `ar_dcanon(cx, D)`. -/
@[expose] def arDcanonSpec : Spec [i64, i64] [i32] :=
  fun ⟨cx, dPtr, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (d gcl gch : List (BitVec 64)) (gsy : List (BitVec 32))
      (R : Mem 64 → Prop), MasksOk s.modW s.mlo s.mhi ∧
      16 ≤ d.length ∧ 85 ≤ gsy.length ∧ 16 ≤ gcl.length ∧ 16 ≤ gch.length ∧
      (arCtxMem cx s ⋆ array64 dPtr d ⋆ arrayPad i32 s.gsy gsy ⋆
       array64 s.gcl gcl ⋆ array64 s.gch gch ⋆ R) m ∧
      (∀ (k : BitVec 32) (gsy' : List (BitVec 32)) (gcl' gch' : List (BitVec 64))
         (m' : Mem 64), k.toNat ≤ 16 →
         gsy'.length = gsy.length → gcl'.length = gcl.length → gch'.length = gch.length →
         (∀ i < k.toNat, MonoSliceOk gsy' (5 * i) 80 ∧ (gsy'.getD (5 * i) 0#32).toNat ≤ 4 ∧
           ∀ sym ∈ symListAt gsy' (5 * i), ∃ j < 4, sym = (s.g_vs.getD j 0#32).toNat) →
         (∀ i < k.toNat, MonoSorted gsy' (5 * i)) →
         (∀ σ : Nat → Bool, polyEval s.modW σ gsy' gsyMOff gcl' gch' k.toNat =
             denseEvalNOut s.modW σ s.g_vs d) →
         (arCtxMem cx s ⋆ array64 dPtr d ⋆ arrayPad i32 s.gsy gsy' ⋆
          array64 s.gcl gcl' ⋆ array64 s.gch gch' ⋆ R) m' →
         Q (k, ⟨⟩) m')

theorem arDcanonSpec_xfree : Spec.XFree arDcanonSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Driver

end
