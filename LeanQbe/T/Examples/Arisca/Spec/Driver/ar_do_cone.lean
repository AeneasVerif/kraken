/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base

/-!
# Specification of `ar_do_cone` (`Arisca.Spec.Driver.ar_do_cone`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly

/-- WP specification for `ar_do_cone(cx)` (universal over `Valid : (Nat → Bool) → Prop`). -/
@[expose] def arDoConeSpec : Spec [i64] [.bool] :=
  fun ⟨cx, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (artBytes : List UInt8)
      (ruleOff ruleN partnerArr rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64))
      (rsPool tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
      (pool0 pool1 qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
      (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
      (Valid : (Nat → Bool) → Prop) (R : Mem 64 → Prop),
      s.pc.toNat < 2 ∧ s.tc.toNat < 2 ∧
      s.tcap.toNat < 2 ^ 30 ∧ 16 ≤ s.qcap.toNat ∧ s.qcap.toNat + 16 < 2 ^ 32 ∧
      s.pcap.toNat < 2 ^ 32 ∧ s.rs_cap.toNat < 2 ^ 30 ∧
      s.rs_pcap.toNat < 2 ^ 32 ∧ s.rs_pcap.toNat ≤ 4000000000 ∧
      s.n_nets.toNat ≤ 0x3FFFFFFF ∧ 2 * s.n_nets.toNat < 2 ^ 32 ∧
      s.art.toNat + artBytes.length < 2 ^ 64 ∧ 4 * s.nw.toNat ≤ artBytes.length ∧
      s.tcap.toNat ≤ tm0.length ∧ s.tcap.toNat ≤ tm1.length ∧
      s.tcap.toNat ≤ ts0.length ∧ s.tcap.toNat ≤ tl0.length ∧ s.tcap.toNat ≤ th0.length ∧
      s.tcap.toNat ≤ ts1.length ∧ s.tcap.toNat ≤ tl1.length ∧ s.tcap.toNat ≤ th1.length ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      s.qcap.toNat ≤ qm.length ∧ s.qcap.toNat ≤ qs.length ∧
      s.qcap.toNat ≤ ql.length ∧ s.qcap.toNat ≤ qh.length ∧
      s.qcap.toNat ≤ ix.length ∧ s.qcap.toNat ≤ ix2.length ∧ ix.length = ix2.length ∧
      s.tcap.toNat ≤ bx.length ∧ s.qcap.toNat ≤ bx.length ∧ s.qcap.toNat + 1 ≤ vqOff.length ∧
      s.pcap.toNat ≤ vq.length ∧ s.qcap.toNat ≤ vqSkip.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      monoTotalWords rsPool rsM s.rs_n.toNat ≤ s.rs_ptop.toNat ∧
      (∀ i < s.rs_n.toNat, (rsPool.getD (rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      RulesSorted rsPool rsM s.rs_n.toNat ∧
      (∃ σ0 : Nat → Bool, Valid σ0) ∧
      (∀ σ : Nat → Bool, Valid σ →
        PartnerRep σ s.n_nets.toNat partnerArr ∧
        RulesRep s.modW σ s ruleOff ruleN rsM rsL rsH rsPool) ∧
      (arCtxMem cx s ⋆ bytes s.art artBytes ⋆ array (t := i32) s.rule_off ruleOff ⋆
        array (t := i32) s.rule_n ruleN ⋆ array (t := i32) s.partner partnerArr ⋆
        rsMem s rsM rsL rsH rsPool ⋆
        tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState)
          (ruleOff' ruleN' rsM' : List (BitVec 32)) (rsL' rsH' : List (BitVec 64))
          (rsPool' tm0' tm1' : List (BitVec 32))
          (ts0' tl0' th0' ts1' tl1' th1' : List (BitVec 64))
          (pool0' pool1' qm' : List (BitVec 32)) (qs' ql' qh' : List (BitVec 64))
          (ix' ix2' bx' vqOff' vq' : List (BitVec 32)) (vqSkip' : List (BitVec 8))
          (m' : Mem 64),
        s'.pc.toNat < 2 → s'.tc.toNat < 2 →
        s'.rs_n.toNat ≤ s.rs_cap.toNat → s'.rs_ptop.toNat ≤ s.rs_pcap.toNat →
        (s.pos.toNat ≤ s.nw.toNat → s'.pos.toNat ≤ s.nw.toNat) →
        s' = { s with
          pos := s'.pos, rs_n := s'.rs_n, rs_ptop := s'.rs_ptop,
          tc := s'.tc, tn := s'.tn, pc := s'.pc, ptop := s'.ptop, qn := s'.qn,
          ix := s'.ix, ix2 := s'.ix2, cur_rm := s'.cur_rm, cur_rl := s'.cur_rl,
          cur_rh := s'.cur_rh, cur_rp := s'.cur_rp, cur_nr := s'.cur_nr } →
        ruleOff'.length = ruleOff.length → ruleN'.length = ruleN.length →
        rsM'.length = rsM.length → rsL'.length = rsL.length →
        rsH'.length = rsH.length → rsPool'.length = rsPool.length →
        tm0'.length = tm0.length → tm1'.length = tm1.length →
        ts0'.length = ts0.length → tl0'.length = tl0.length → th0'.length = th0.length →
        ts1'.length = ts1.length → tl1'.length = tl1.length → th1'.length = th1.length →
        pool0'.length = pool0.length → pool1'.length = pool1.length →
        qm'.length = qm.length → qs'.length = qs.length →
        ql'.length = ql.length → qh'.length = qh.length →
        ix'.length = ix.length → ix2'.length = ix2.length →
        ((s'.ix = s.ix ∧ s'.ix2 = s.ix2) ∨ (s'.ix = s.ix2 ∧ s'.ix2 = s.ix)) →
        bx'.length = bx.length → vqOff'.length = vqOff.length →
        vq'.length = vq.length → vqSkip'.length = vqSkip.length →
        (ok = true →
          monoTotalWords rsPool' rsM' s'.rs_n.toNat ≤ s'.rs_ptop.toNat ∧
          (SymsBound rsPool rsM s.rs_n.toNat s.n_nets.toNat →
            SymsBound rsPool' rsM' s'.rs_n.toNat s.n_nets.toNat) ∧
          (∀ i < s'.rs_n.toNat,
            (rsPool'.getD (rsM'.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
          RulesSorted rsPool' rsM' s'.rs_n.toNat ∧
          (∀ σ : Nat → Bool, Valid σ →
            RulesRep s'.modW σ s' ruleOff' ruleN' rsM' rsL' rsH' rsPool')) →
        (arCtxMem cx s' ⋆ bytes s'.art artBytes ⋆ array (t := i32) s'.rule_off ruleOff' ⋆
          array (t := i32) s'.rule_n ruleN' ⋆ array (t := i32) s'.partner partnerArr ⋆
          rsMem s' rsM' rsL' rsH' rsPool' ⋆
          tMem s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' ⋆
          qMem s' qm' qs' ql' qh' ix' ix2' bx' vqOff' vq' vqSkip' ⋆ R) m' →
        Q (ok, ⟨⟩) m')

theorem arDoConeSpec_xfree : Spec.XFree arDoConeSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Driver

end
