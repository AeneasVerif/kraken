/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base

/-!
# Specification of `ar_merge_products` (`Arisca.Spec.Poly.ar_merge_products`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_merge_products(cx, nb)`. -/
@[expose] def arMergeProductsSpec : Spec [i64, i32] [] :=
  fun ⟨cx, nb, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (tm0 tm1 : List (BitVec 32))
      (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)) (pool0 pool1 : List (BitVec 32))
      (qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
      (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
      (R : Mem 64 → Prop),
      let srcPool := if s.pc.toNat = 0 then pool0 else pool1
      let srcTm := if s.tc.toNat = 0 then tm0 else tm1
      let srcTs := if s.tc.toNat = 0 then ts0 else ts1
      s.pc.toNat < 2 ∧ s.tc.toNat < 2 ∧
      s.tn.toNat ≤ s.tcap.toNat ∧ s.qn.toNat ≤ s.qcap.toNat ∧
      s.ptop.toNat ≤ s.pcap.toNat ∧
      s.tcap.toNat < 2 ^ 30 ∧ s.qcap.toNat + 16 < 2 ^ 32 ∧
      (s.tn.toNat - nb.toNat) + s.qn.toNat ≤ s.tcap.toNat ∧
      nb.toNat ≤ s.tn.toNat ∧ nb.toNat ≤ bx.length ∧
      strictIncBelow bx nb.toNat s.tn.toNat ∧
      s.tcap.toNat ≤ tm0.length ∧ s.tcap.toNat ≤ tm1.length ∧
      s.tcap.toNat ≤ ts0.length ∧ s.tcap.toNat ≤ tl0.length ∧ s.tcap.toNat ≤ th0.length ∧
      s.tcap.toNat ≤ ts1.length ∧ s.tcap.toNat ≤ tl1.length ∧ s.tcap.toNat ≤ th1.length ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      s.qcap.toNat ≤ qm.length ∧ s.qcap.toNat ≤ qs.length ∧
      s.qcap.toNat ≤ ql.length ∧ s.qcap.toNat ≤ qh.length ∧
      s.qcap.toNat ≤ ix.length ∧ s.qcap.toNat ≤ ix2.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      (∀ i < s.tn.toNat,
        MonoSliceOk srcPool (srcTm.getD i 0#32).toNat s.ptop.toNat ∧
        (srcPool.getD (srcTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (∀ i < s.qn.toNat,
        MonoSliceOk srcPool (qm.getD i 0#32).toNat s.ptop.toNat ∧
        (srcPool.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (∀ i < s.tn.toNat, MonoSorted srcPool (srcTm.getD i 0#32).toNat) ∧
      (∀ i < s.qn.toNat, MonoSorted srcPool (qm.getD i 0#32).toNat) ∧
      SigOk srcPool srcTm srcTs s.tn.toNat ∧
      SigOk srcPool qm qs s.qn.toNat ∧
      (arCtxMem cx s ⋆ tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R) m ∧
      (∀ (s' : ArCtxState) (tm0' tm1' : List (BitVec 32))
          (ts0' tl0' th0' ts1' tl1' th1' ql' qh' : List (BitVec 64))
          (ix' ix2' : List (BitVec 32)) (m' : Mem 64),
        let srcTl := if s.tc.toNat = 0 then tl0 else tl1
        let srcTh := if s.tc.toNat = 0 then th0 else th1
        let dstTm := if s.tc.toNat = 0 then tm1' else tm0'
        let dstTs := if s.tc.toNat = 0 then ts1' else ts0'
        let dstTl := if s.tc.toNat = 0 then tl1' else tl0'
        let dstTh := if s.tc.toNat = 0 then th1' else th0'
        s'.tc.toNat = 1 - s.tc.toNat →
        s'.tn.toNat ≤ (s.tn.toNat - nb.toNat) + s.qn.toNat →
        s'.tn.toNat ≤ s.tcap.toNat →
        s' = { s with tc := s'.tc, tn := s'.tn, ix := s'.ix, ix2 := s'.ix2 } →
        tm0'.length = tm0.length → tm1'.length = tm1.length →
        ts0'.length = ts0.length → tl0'.length = tl0.length → th0'.length = th0.length →
        ts1'.length = ts1.length → tl1'.length = tl1.length → th1'.length = th1.length →
        ql'.length = ql.length → qh'.length = qh.length →
        ((s'.ix = s.ix ∧ s'.ix2 = s.ix2 ∧
          ix'.length = ix.length ∧ ix2'.length = ix2.length) ∨
         (s'.ix = s.ix2 ∧ s'.ix2 = s.ix ∧
          ix'.length = ix2.length ∧ ix2'.length = ix.length)) →
        s.qcap.toNat ≤ ix'.length → s.qcap.toNat ≤ ix2'.length →
        (if s.tc.toNat = 0 then tm0' = tm0 ∧ ts0' = ts0 ∧ tl0' = tl0 ∧ th0' = th0
          else tm1' = tm1 ∧ ts1' = ts1 ∧ tl1' = tl1 ∧ th1' = th1) →
        (∀ i < s'.tn.toNat,
          MonoSliceOk srcPool (dstTm.getD i 0#32).toNat s.ptop.toNat ∧
          (srcPool.getD (dstTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) →
        (∀ i < s'.tn.toNat, MonoSorted srcPool (dstTm.getD i 0#32).toNat) →
        SigOk srcPool dstTm dstTs s'.tn.toNat →
        monoTotalWords srcPool dstTm s'.tn.toNat ≤
          monoTotalWords srcPool srcTm s.tn.toNat + monoTotalWords srcPool qm s.qn.toNat →
        (∀ bd : Nat, SymsBound srcPool srcTm s.tn.toNat bd →
          SymsBound srcPool qm s.qn.toNat bd → SymsBound srcPool dstTm s'.tn.toNat bd) →
        (∀ σ : Nat → Bool,
          polyEval s.modW σ srcPool dstTm dstTl dstTh s'.tn.toNat =
            nonBxTermSum s.modW σ srcPool srcTm srcTl srcTh bx nb.toNat s.tn.toNat +
              polyEval s.modW σ srcPool qm ql qh s.qn.toNat) →
        (arCtxMem cx s' ⋆ tMem s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0 pool1 ⋆
          qMem s' qm qs ql' qh' ix' ix2' bx vqOff vq vqSkip ⋆ R) m' →
        Q () m')

theorem arMergeProductsSpec_xfree : Spec.XFree arMergeProductsSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
