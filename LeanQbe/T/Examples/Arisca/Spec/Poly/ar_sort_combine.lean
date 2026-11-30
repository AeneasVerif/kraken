/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base

/-!
# Specification of `ar_sort_combine` (`Arisca.Spec.Poly.ar_sort_combine`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_sort_combine(cx)`. -/
@[expose] def arSortCombineSpec : Spec [i64] [i32] :=
  fun ⟨cx, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (tm0 tm1 : List (BitVec 32))
      (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)) (pool0 pool1 : List (BitVec 32))
      (qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
      (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
      (R : Mem 64 → Prop),
      let srcPool := if s.pc.toNat = 0 then pool0 else pool1
      s.pc.toNat < 2 ∧
      s.qn.toNat ≤ s.qcap.toNat ∧ s.qcap.toNat + 16 < 2 ^ 32 ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      s.qcap.toNat ≤ qm.length ∧ s.qcap.toNat ≤ qs.length ∧
      s.qcap.toNat ≤ ql.length ∧ s.qcap.toNat ≤ qh.length ∧
      s.qcap.toNat ≤ ix.length ∧ s.qcap.toNat ≤ ix2.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      (∀ i < s.qn.toNat,
        MonoSliceOk srcPool (qm.getD i 0#32).toNat srcPool.length ∧
        (srcPool.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (arCtxMem cx s ⋆ tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R) m ∧
      (∀ (k : BitVec 32) (s' : ArCtxState) (ql' qh' : List (BitVec 64))
          (ix' ix2' : List (BitVec 32)) (m' : Mem 64),
        k.toNat ≤ s.qn.toNat →
        ql'.length = ql.length → qh'.length = qh.length →
        s.qcap.toNat ≤ ix'.length → s.qcap.toNat ≤ ix2'.length →
        ((s'.ix = s.ix ∧ s'.ix2 = s.ix2 ∧
          ix'.length = ix.length ∧ ix2'.length = ix2.length) ∨
         (s'.ix = s.ix2 ∧ s'.ix2 = s.ix ∧
          ix'.length = ix2.length ∧ ix2'.length = ix.length)) →
        s' = { s with ix := s'.ix, ix2 := s'.ix2 } →
        (∀ p < k.toNat, (ix'.getD p 0#32).toNat < s.qn.toNat) →
        ((List.range k.toNat).map (fun p => (ix'.getD p 0#32).toNat)).Nodup →
        (∀ σ : Nat → Bool,
          polyEvalIdxOf s.modW σ srcPool qm ql' qh' ix' 0 k.toNat =
            polyEval s.modW σ srcPool qm ql qh s.qn.toNat) →
        (arCtxMem cx s' ⋆ tMem s' tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
          qMem s' qm qs ql' qh' ix' ix2' bx vqOff vq vqSkip ⋆ R) m' →
        Q (k, ⟨⟩) m')

theorem arSortCombineSpec_xfree : Spec.XFree arSortCombineSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
