/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base

/-!
# Specification of `ar_mcmp` (`Arisca.Spec.Poly.ar_mcmp`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- Shared-array precondition mode for `ar_mcmp(a, b)` (used by `Poly` callers). -/
@[expose] def arMcmpSharedPre (aPtr bPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) : Prop :=
  ∃ (base : BitVec 64) (xs : List (BitVec 32)) (offA offB : Nat) (R : Mem 64 → Prop),
    aPtr = base + BitVec.ofNat 64 (4 * offA) ∧
    bPtr = base + BitVec.ofNat 64 (4 * offB) ∧
    MonoSliceOk xs offA xs.length ∧
    MonoSliceOk xs offB xs.length ∧
    (xs.getD offA 0#32).toNat + 1 < 2 ^ 32 ∧
    (array (t := i32) base xs ⋆ R) m ∧
    (∀ ret : BitVec 32,
      (ret = 0#32 → symListAt xs offA = symListAt xs offB) →
      Q (ret, ⟨⟩) m)

/-- Disjoint-slice precondition mode for `ar_mcmp(a, b)` (used by `ar_dcanon`). -/
@[expose] def arMcmpSlicePre (aPtr bPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) : Prop :=
  ∃ (ma mb : List (BitVec 32)) (R : Mem 64 → Prop),
    MonoSliceOk ma 0 ma.length ∧
    MonoSliceOk mb 0 mb.length ∧
    (ma.getD 0 0#32).toNat + 1 < 2 ^ 32 ∧
    (array (t := i32) aPtr ma ⋆ array (t := i32) bPtr mb ⋆ R) m ∧
    (∀ r : BitVec 32, (r = 0#32 → symListAt ma 0 = symListAt mb 0) → Q (r, ⟨⟩) m)

/-- Combined WP spec for `ar_mcmp(a, b)` covering shared-array (`Poly`) and disjoint-slice
(`ar_dcanon`) callers. -/
@[expose] def arMcmpCombSpec : Spec [i64, i64] [i32] :=
  fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ =>
    arMcmpSharedPre aPtr bPtr m Q ∨ arMcmpSlicePre aPtr bPtr m Q

theorem arMcmpCombSpec_xfree : Spec.XFree arMcmpCombSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
