/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base

/-!
# Specification of `ar_apply` (`Arisca.Spec.Poly.ar_apply`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_apply(cx, s)`. -/
@[expose] def arApplySpec : Spec [i64, i32] [.bool] :=
  fun ⟨cx, sym, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (tm0 tm1 : List (BitVec 32))
      (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64)) (pool0 pool1 : List (BitVec 32))
      (qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
      (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
      (partnerArr curRm : List (BitVec 32)) (curRl curRh : List (BitVec 64))
      (curRp : List (BitVec 32)) (Valid : (Nat → Bool) → Prop) (R : Mem 64 → Prop),
      let srcPool := if s.pc.toNat = 0 then pool0 else pool1
      let srcTm := if s.tc.toNat = 0 then tm0 else tm1
      let srcTs := if s.tc.toNat = 0 then ts0 else ts1
      let srcTl := if s.tc.toNat = 0 then tl0 else tl1
      let srcTh := if s.tc.toNat = 0 then th0 else th1
      s.pc.toNat < 2 ∧ s.tc.toNat < 2 ∧
      s.tn.toNat ≤ s.tcap.toNat ∧ s.tcap.toNat < 2 ^ 30 ∧
      16 ≤ s.qcap.toNat ∧ s.qcap.toNat + 16 < 2 ^ 32 ∧
      s.ptop.toNat ≤ s.pcap.toNat ∧ s.pcap.toNat < 2 ^ 32 ∧
      s.n_nets.toNat ≤ 0x3FFFFFFF ∧ 2 * s.n_nets.toNat < 2 ^ 32 ∧
      s.tcap.toNat ≤ tm0.length ∧ s.tcap.toNat ≤ tm1.length ∧
      s.tcap.toNat ≤ ts0.length ∧ s.tcap.toNat ≤ tl0.length ∧ s.tcap.toNat ≤ th0.length ∧
      s.tcap.toNat ≤ ts1.length ∧ s.tcap.toNat ≤ tl1.length ∧ s.tcap.toNat ≤ th1.length ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      s.qcap.toNat ≤ qm.length ∧ s.qcap.toNat ≤ qs.length ∧
      s.qcap.toNat ≤ ql.length ∧ s.qcap.toNat ≤ qh.length ∧
      s.qcap.toNat ≤ ix.length ∧ s.qcap.toNat ≤ ix2.length ∧
      s.tcap.toNat ≤ bx.length ∧ s.qcap.toNat ≤ bx.length ∧ s.qcap.toNat + 1 ≤ vqOff.length ∧
      s.pcap.toNat ≤ vq.length ∧ s.qcap.toNat ≤ vqSkip.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      (∃ σ₀, Valid σ₀) ∧
      (∀ σ, Valid σ → PartnerRep σ s.n_nets.toNat partnerArr) ∧
      (∀ σ, Valid σ → CurRRep s.modW σ s.cur_nr.toNat sym.toNat curRm curRl curRh curRp) ∧
      (∀ r < s.cur_nr.toNat, MonoSorted curRp (curRm.getD r 0#32).toNat) ∧
      (∀ r < s.cur_nr.toNat, (curRp.getD (curRm.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      monoTotalWords curRp curRm s.cur_nr.toNat ≤ 4000000000 ∧
      (∀ i < s.tn.toNat,
        MonoSliceOk srcPool (srcTm.getD i 0#32).toNat s.ptop.toNat ∧
        (srcPool.getD (srcTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      (∀ i < s.tn.toNat, MonoSorted srcPool (srcTm.getD i 0#32).toNat) ∧
      SigOk srcPool srcTm srcTs s.tn.toNat ∧
      monoTotalWords srcPool srcTm s.tn.toNat ≤ s.ptop.toNat ∧
      (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
        array (t := i32) s.cur_rm curRm ⋆ array64 s.cur_rl curRl ⋆ array64 s.cur_rh curRh ⋆
        array (t := i32) s.cur_rp curRp ⋆
        tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState) (tm0' tm1' : List (BitVec 32))
          (ts0' tl0' th0' ts1' tl1' th1' : List (BitVec 64))
          (pool0' pool1' qm' : List (BitVec 32)) (qs' ql' qh' : List (BitVec 64))
          (ix' ix2' bx' vqOff' vq' : List (BitVec 32)) (vqSkip' : List (BitVec 8))
          (m' : Mem 64),
        let dstPool := if s'.pc.toNat = 0 then pool0' else pool1'
        let dstTm := if s'.tc.toNat = 0 then tm0' else tm1'
        let dstTs := if s'.tc.toNat = 0 then ts0' else ts1'
        let dstTl := if s'.tc.toNat = 0 then tl0' else tl1'
        let dstTh := if s'.tc.toNat = 0 then th0' else th1'
        s'.pc.toNat < 2 → s'.tc.toNat < 2 →
        s'.ptop.toNat ≤ s.pcap.toNat → s'.tn.toNat ≤ s.tcap.toNat →
        s' = { s with
          tc := s'.tc, tn := s'.tn, pc := s'.pc, ptop := s'.ptop,
          qn := s'.qn, ix := s'.ix, ix2 := s'.ix2 } →
        tm0'.length = tm0.length → tm1'.length = tm1.length →
        ts0'.length = ts0.length → tl0'.length = tl0.length → th0'.length = th0.length →
        ts1'.length = ts1.length → tl1'.length = tl1.length → th1'.length = th1.length →
        pool0'.length = pool0.length → pool1'.length = pool1.length →
        qm'.length = qm.length → qs'.length = qs.length →
        ql'.length = ql.length → qh'.length = qh.length →
        ((s'.ix = s.ix ∧ s'.ix2 = s.ix2 ∧
          ix'.length = ix.length ∧ ix2'.length = ix2.length) ∨
         (s'.ix = s.ix2 ∧ s'.ix2 = s.ix ∧
          ix'.length = ix2.length ∧ ix2'.length = ix.length)) →
        bx'.length = bx.length → vqOff'.length = vqOff.length →
        vq'.length = vq.length → vqSkip'.length = vqSkip.length →
        (ok = true →
          (∀ i < s'.tn.toNat,
            MonoSliceOk dstPool (dstTm.getD i 0#32).toNat s'.ptop.toNat ∧
            (dstPool.getD (dstTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
          (∀ i < s'.tn.toNat, MonoSorted dstPool (dstTm.getD i 0#32).toNat) ∧
          SigOk dstPool dstTm dstTs s'.tn.toNat ∧
          monoTotalWords dstPool dstTm s'.tn.toNat ≤ s'.ptop.toNat ∧
          (∀ bd : Nat, SymsBound srcPool srcTm s.tn.toNat bd →
            SymsBound curRp curRm s.cur_nr.toNat bd →
            SymsBound dstPool dstTm s'.tn.toNat bd) ∧
          (∀ σ, Valid σ →
            polyEval s.modW σ dstPool dstTm dstTl dstTh s'.tn.toNat =
              polyEval s.modW σ srcPool srcTm srcTl srcTh s.tn.toNat)) →
        (arCtxMem cx s' ⋆ array (t := i32) s'.partner partnerArr ⋆
          array (t := i32) s'.cur_rm curRm ⋆ array64 s'.cur_rl curRl ⋆
          array64 s'.cur_rh curRh ⋆ array (t := i32) s'.cur_rp curRp ⋆
          tMem s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' ⋆
          qMem s' qm' qs' ql' qh' ix' ix2' bx' vqOff' vq' vqSkip' ⋆ R) m' →
        Q (ok, ⟨⟩) m')

theorem arApplySpec_xfree : Spec.XFree arApplySpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
