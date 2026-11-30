/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base

/-!
# Specification of `ar_ttsim` (`Arisca.Spec.Driver.ar_ttsim`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly

/-- WP specification for `ar_ttsim(cx, lit, nleaf, all)`. -/
@[expose] def arTtsimSpec : Spec [i64, i32, i32, i64] [.bool, i64] :=
  fun ⟨cx, lit, nleaf, all, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (g : Aig) (aig : List (BitVec 64)) (olit : List (BitVec 32))
      (stkN stkP memoN : List (BitVec 32)) (memoV dense : List (BitVec 64))
      (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64)) (R : Mem 64 → Prop),
      s.I.toNat = g.I ∧ s.M.toNat = g.M ∧ AigRep g aig olit ∧
      nleaf.toNat ≤ 6 ∧ 160 ≤ stkN.length ∧ 160 ≤ stkP.length ∧
      64 ≤ memoN.length ∧ 64 ≤ memoV.length ∧ (arCtxMem cx s ⋆ aigArraysMem s aig olit ⋆
       gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆ R) m ∧
      (∀ (ok : Bool) (v : BitVec 64)
         (stkN' stkP' memoN' : List (BitVec 32)) (memoV' : List (BitVec 64)) (m' : Mem 64),
         stkN'.length = stkN.length → stkP'.length = stkP.length →
         memoN'.length = memoN.length → memoV'.length = memoV.length →
         (ok = true → ∀ (t : Nat) (ρ : Nat → Bool), t < 64 → all.toNat.testBit t = true →
           (∀ j < nleaf.toNat, (s.g_lmask.getD j 0#64).toNat.testBit t =
               g.nodeVal ρ (s.g_lnode.getD j 0#32).toNat) →
           v.toNat.testBit t = g.litVal ρ lit.toNat) →
         (arCtxMem cx s ⋆ aigArraysMem s aig olit ⋆
          gateScratchMem s stkN' stkP' memoN' memoV' dense gsy gcl gch ⋆ R) m' →
         Q (ok, v, ⟨⟩) m')

theorem arTtsimSpec_xfree : Spec.XFree arTtsimSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Driver

end
