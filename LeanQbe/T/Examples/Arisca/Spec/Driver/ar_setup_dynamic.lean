/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base

/-!
# Specification of `ar_setup_dynamic` (`Arisca.Spec.Driver.ar_setup_dynamic`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly

/-- WP specification for `ar_setup_dynamic(cx)`. -/
@[expose] def arSetupDynamicSpec : Spec [i64] [.bool] :=
  fun ⟨cx, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (baseTop : Nat) (R : Mem 64 → Prop),
      0 < s.w.toNat ∧
      s.w.toNat + s.wlen.toNat < 2 ^ 64 ∧
      baseTop ≤ s.top.toNat ∧
      s.top.toNat ≤ s.wlen.toNat ∧
      s.rs_n = 0#32 ∧ s.rs_ptop = 0#64 ∧
      s.ptop = 0#64 ∧ s.tn = 0#32 ∧ s.qn = 0#32 ∧
      s.pc = 0#32 ∧ s.tc = 0#32 ∧ s.cur_nr = 0#32 ∧
      (arCtxMem cx s ⋆
        region (s.w + BitVec.ofNat 64 baseTop) (s.top.toNat - baseTop) ⋆
        region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R) m ∧
      (∀ (ok : Bool) (m' : Mem 64),
        ((ok = false ∧ ∃ s' : ArCtxState,
            s'.w = s.w ∧ s'.wlen = s.wlen ∧
            (arCtxMem cx s' ⋆
              region (s.w + BitVec.ofNat 64 baseTop) (s.wlen.toNat - baseTop) ⋆ R) m') ∨
         (ok = true ∧ ∃ (s' : ArCtxState)
            (rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64)) (rsPool : List (BitVec 32))
            (tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
            (pool0 pool1 qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
            (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
            (rm : List (BitVec 32)) (rl rh : List (BitVec 64))
            (rm2 : List (BitVec 32)) (rl2 rh2 : List (BitVec 64))
            (rpool : List (BitVec 32)),
            let cap := s'.qcap.toNat
            let pw := s'.pcap.toNat
            16 ≤ cap ∧ cap ≤ 300000000 ∧ pw = 12 * cap ∧
            s'.rs_cap = s'.qcap ∧ s'.tcap = s'.qcap ∧ s'.rcap = s'.qcap ∧
            s'.rs_pcap = s'.pcap ∧ s'.rpcap = s'.pcap ∧
            s'.top.toNat ≤ s'.wlen.toNat ∧
            DynGeom s' s.top.toNat cap ∧
            s' = { s with
              top := s'.top, rs_cap := s'.rs_cap, rs_pcap := s'.rs_pcap,
              tcap := s'.tcap, pcap := s'.pcap, qcap := s'.qcap,
              rcap := s'.rcap, rpcap := s'.rpcap,
              rs_m := s'.rs_m, rs_l := s'.rs_l, rs_h := s'.rs_h, rs_pool := s'.rs_pool,
              tm := s'.tm, ts := s'.ts, tl := s'.tl, th := s'.th, pool := s'.pool,
              qm := s'.qm, qs := s'.qs, ql := s'.ql, qh := s'.qh,
              ix := s'.ix, ix2 := s'.ix2, bx := s'.bx,
              vq_off := s'.vq_off, vq := s'.vq, vq_skip := s'.vq_skip,
              rm := s'.rm, rl := s'.rl, rh := s'.rh,
              rm2 := s'.rm2, rl2 := s'.rl2, rh2 := s'.rh2, rpool := s'.rpool } ∧
            rsM.length = cap ∧ rsL.length = cap ∧ rsH.length = cap ∧ rsPool.length = pw ∧
            tm0.length = cap ∧ tm1.length = cap ∧
            ts0.length = cap ∧ tl0.length = cap ∧ th0.length = cap ∧
            ts1.length = cap ∧ tl1.length = cap ∧ th1.length = cap ∧
            pool0.length = pw ∧ pool1.length = pw ∧
            qm.length = cap ∧ qs.length = cap ∧ ql.length = cap ∧ qh.length = cap ∧
            ix.length = cap ∧ ix2.length = cap ∧ bx.length = cap ∧
            vqOff.length = cap + 1 ∧ vq.length = pw ∧ vqSkip.length = cap ∧
            rm.length = cap ∧ rl.length = cap ∧ rh.length = cap ∧
            rm2.length = cap ∧ rl2.length = cap ∧ rh2.length = cap ∧ rpool.length = pw ∧
            (arCtxMem cx s' ⋆
              region (s.w + BitVec.ofNat 64 baseTop) (align8 s.top.toNat - baseTop) ⋆
              rsMem s' rsM rsL rsH rsPool ⋆
              tMem s' tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
              qMem s' qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆
              rMem s' rm rl rh rm2 rl2 rh2 rpool ⋆
              region (s'.w + s'.top) (s'.wlen.toNat - s'.top.toNat) ⋆ R) m')) →
        Q (ok, ⟨⟩) m')

theorem arSetupDynamicSpec_xfree : Spec.XFree arSetupDynamicSpec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Driver

end
