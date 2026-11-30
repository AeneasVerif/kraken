/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base

/-!
# Specification of `ar_add_q` (`Arisca.Spec.Poly.ar_add_q`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_add_q(cx, len, s0, s1, l, h)`. -/
@[expose] def arAddQSpec : Spec [i64, i32, i32, i32, i64, i64] [.bool] :=
  fun ⟨cx, len, s0, s1, l, h, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (tm0 tm1 : List (BitVec 32))
      (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)) (pool0 pool1 : List (BitVec 32))
      (qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
      (partnerArr : List (BitVec 32)) (Valid : (Nat → Bool) → Prop) (R : Mem 64 → Prop),
      let srcPool := if s.pc.toNat = 0 then pool0 else pool1
      s.pc.toNat < 2 ∧ s.tc.toNat < 2 ∧
      s.qn.toNat ≤ s.qcap.toNat ∧ s.qcap.toNat + 16 < 2 ^ 32 ∧
      s.ptop.toNat ≤ s.pcap.toNat ∧ s.pcap.toNat < 2 ^ 32 ∧
      s.n_nets.toNat ≤ 0x3FFFFFFF ∧ 2 * s.n_nets.toNat < 2 ^ 32 ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      s.qcap.toNat ≤ qm.length ∧ s.qcap.toNat ≤ qs.length ∧
      s.qcap.toNat ≤ ql.length ∧ s.qcap.toNat ≤ qh.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      (∃ σ₀, Valid σ₀) ∧
      (∀ σ, Valid σ → PartnerRep σ s.n_nets.toNat partnerArr) ∧
      (∀ i < s.qn.toNat,
        MonoSliceOk srcPool (qm.getD i 0#32).toNat s.ptop.toNat ∧
        (srcPool.getD (qm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (∀ i < s.qn.toNat, MonoSorted srcPool (qm.getD i 0#32).toNat) ∧
      SigOk srcPool qm qs s.qn.toNat ∧
      (len.toNat = 2 → s0.toNat < s1.toNat) ∧
      monoTotalWords srcPool qm s.qn.toNat ≤ s.ptop.toNat ∧
      (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
        tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        array (t := i32) s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆
        array64 s.qh qh ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState) (pool0' pool1' qm' : List (BitVec 32))
          (qs' ql' qh' : List (BitVec 64)) (m' : Mem 64),
        let dstPool := if s.pc.toNat = 0 then pool0' else pool1'
        s'.qn.toNat ≤ s.qcap.toNat → s'.ptop.toNat ≤ s.pcap.toNat →
        s' = { s with qn := s'.qn, ptop := s'.ptop } →
        pool0'.length = pool0.length → pool1'.length = pool1.length →
        qm'.length = qm.length → qs'.length = qs.length →
        ql'.length = ql.length → qh'.length = qh.length →
        (if s.pc.toNat = 0 then pool1' = pool1 else pool0' = pool0) →
        (∀ idx < s.ptop.toNat, dstPool.getD idx 0#32 = srcPool.getD idx 0#32) →
        (∀ i < s.qn.toNat, qm'.getD i 0#32 = qm.getD i 0#32 ∧
          ql'.getD i 0#64 = ql.getD i 0#64 ∧ qh'.getD i 0#64 = qh.getD i 0#64) →
        (ok = true →
          (∀ i < s'.qn.toNat,
            MonoSliceOk dstPool (qm'.getD i 0#32).toNat s'.ptop.toNat ∧
            (dstPool.getD (qm'.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
          (∀ i < s'.qn.toNat, MonoSorted dstPool (qm'.getD i 0#32).toNat) ∧
          SigOk dstPool qm' qs' s'.qn.toNat ∧
          monoTotalWords dstPool qm' s'.qn.toNat ≤ s'.ptop.toNat ∧
          (∀ σ, Valid σ →
            polyEval s.modW σ dstPool qm' ql' qh' s'.qn.toNat =
              polyEval s.modW σ srcPool qm ql qh s.qn.toNat +
                (if monoValL σ (addQSyms len.toNat s0.toNat s1.toNat)
                 then coeff128 s.modW l h else 0#(s.modW)))) →
        (arCtxMem cx s' ⋆ array (t := i32) s'.partner partnerArr ⋆
          tMem s' tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0' pool1' ⋆
          array (t := i32) s'.qm qm' ⋆ array64 s'.qs qs' ⋆ array64 s'.ql ql' ⋆
          array64 s'.qh qh' ⋆ R) m' →
        Q (ok, ⟨⟩) m')

theorem arAddQSpec_xfree : Spec.XFree arAddQSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
