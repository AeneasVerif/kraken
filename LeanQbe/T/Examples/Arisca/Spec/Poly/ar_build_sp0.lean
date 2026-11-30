/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base

/-!
# Specification of `ar_build_sp0` (`Arisca.Spec.Poly.ar_build_sp0`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-- WP specification for `ar_build_sp0(cx)` (universal over AIG assignments `ρ`). -/
@[expose] def arBuildSp0Spec : Spec [i64] [.bool] :=
  fun ⟨cx, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (g : Aig)
      (bindArr inNetArr outRefArr partnerArr olit ruleN : List (BitVec 32))
      (tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
      (pool0 pool1 qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
      (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
      (R : Mem 64 → Prop),
      s.pc.toNat < 2 ∧ s.tc.toNat < 2 ∧
      s.tcap.toNat < 2 ^ 30 ∧ 16 ≤ s.qcap.toNat ∧ s.qcap.toNat + 16 < 2 ^ 32 ∧
      s.pcap.toNat < 2 ^ 32 ∧ s.n_nets.toNat ≤ 0x3FFFFFFF ∧ 2 * s.n_nets.toNat < 2 ^ 32 ∧
      (s.spec = 0#32 ∨ s.spec = 1#32 ∨ s.spec = 2#32) ∧
      olit.length = g.outs.length ∧
      (∀ j < g.outs.length, (olit.getD j 0#32).toNat = g.outs.getD j 0) ∧
      s.n_nets.toNat ≤ ruleN.length ∧
      s.tcap.toNat ≤ tm0.length ∧ s.tcap.toNat ≤ tm1.length ∧
      s.tcap.toNat ≤ ts0.length ∧ s.tcap.toNat ≤ tl0.length ∧ s.tcap.toNat ≤ th0.length ∧
      s.tcap.toNat ≤ ts1.length ∧ s.tcap.toNat ≤ tl1.length ∧ s.tcap.toNat ≤ th1.length ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      s.qcap.toNat ≤ qm.length ∧ s.qcap.toNat ≤ qs.length ∧
      s.qcap.toNat ≤ ql.length ∧ s.qcap.toNat ≤ qh.length ∧
      s.qcap.toNat ≤ ix.length ∧ s.qcap.toNat ≤ ix2.length ∧ ix.length = ix2.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      BindRep s g bindArr inNetArr outRefArr ∧
      (∀ ρ : Nat → Bool, PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr) ∧
      (arCtxMem cx s ⋆ array (t := i32) s.bind bindArr ⋆ array (t := i32) s.in_net inNetArr ⋆
        array (t := i32) s.out_ref outRefArr ⋆ array (t := i32) s.partner partnerArr ⋆
        array (t := i32) s.olit olit ⋆ array (t := i32) s.rule_n ruleN ⋆
        tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState) (tm0' tm1' : List (BitVec 32))
          (ts0' tl0' th0' ts1' tl1' th1' : List (BitVec 64))
          (pool0' pool1' qm' : List (BitVec 32)) (qs' ql' qh' : List (BitVec 64))
          (ix' ix2' : List (BitVec 32)) (m' : Mem 64),
        let dstPool := if s'.pc.toNat = 0 then pool0' else pool1'
        let dstTm := if s'.tc.toNat = 0 then tm0' else tm1'
        let dstTs := if s'.tc.toNat = 0 then ts0' else ts1'
        let dstTl := if s'.tc.toNat = 0 then tl0' else tl1'
        let dstTh := if s'.tc.toNat = 0 then th0' else th1'
        s'.pc.toNat < 2 → s'.tc.toNat < 2 →
        s'.tn.toNat ≤ s.tcap.toNat → s'.ptop.toNat ≤ s.pcap.toNat → s'.qn.toNat ≤ s.qcap.toNat →
        s' = { s with
          tc := s'.tc, tn := s'.tn, ptop := s'.ptop, qn := s'.qn, ix := s'.ix, ix2 := s'.ix2 } →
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
        (ok = true →
          (∀ i < s'.tn.toNat,
            MonoSliceOk dstPool (dstTm.getD i 0#32).toNat s'.ptop.toNat ∧
            (dstPool.getD (dstTm.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
          (∀ i < s'.tn.toNat, MonoSorted dstPool (dstTm.getD i 0#32).toNat) ∧
          SigOk dstPool dstTm dstTs s'.tn.toNat ∧
          monoTotalWords dstPool dstTm s'.tn.toNat ≤ s'.ptop.toNat ∧
          (∀ ρ : Nat → Bool,
            polyEval s.modW (cSig g ρ bindArr) dstPool dstTm dstTl dstTh s'.tn.toNat =
              sp0TargetEval s.spec s.modW g ρ)) →
        (arCtxMem cx s' ⋆ array (t := i32) s'.bind bindArr ⋆ array (t := i32) s'.in_net inNetArr ⋆
          array (t := i32) s'.out_ref outRefArr ⋆ array (t := i32) s'.partner partnerArr ⋆
          array (t := i32) s'.olit olit ⋆ array (t := i32) s'.rule_n ruleN ⋆
          tMem s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' ⋆
          qMem s' qm' qs' ql' qh' ix' ix2' bx vqOff vq vqSkip ⋆ R) m' →
        Q (ok, ⟨⟩) m')

theorem arBuildSp0Spec_xfree : Spec.XFree arBuildSp0Spec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
