/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Src.Driver
public import LeanQbe.T.Examples.Arisca.Spec.Driver.arisca_check_aig
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_setup_dynamic
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_do_gate
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_do_cone
public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_parse_art_header_and_tables
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_build_sp0
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_build_R
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_apply
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_next_word
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cneg
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Arisca.Proofs.Driver.Driver0Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Driver.D2Arena
import LeanQbe.T.Examples.Arisca.Proofs.Driver.D2Loop
import LeanQbe.T.Examples.Arisca.Proofs.Driver.D2MainBase
import LeanQbe.T.Examples.Arisca.Proofs.Driver.D2MainLoop
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Driver
import LeanQbe.T.Examples.Arisca.Proofs.Parse.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1Helpers

/-!
# WP Soundness Proof for `arisca_check_aig` (`Arisca.Proofs.Driver.arisca_check_aig`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Driver
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Parse
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Parse
open LeanQbe.T.Examples.Arisca.Proofs.Poly

private theorem tablesEndTop_ge776 (A O nNets nIn nOut : Nat) :
    776 ≤ tablesEndTop A O nNets nIn nOut := by
  dsimp only [tablesEndTop]
  omega

private theorem bindRep_rw {s0 s : ArCtxState} {g : Aig}
    {bindArr inNetArr outRefArr : List (BitVec 32)}
    (hb : BindRep s0 g bindArr inNetArr outRefArr)
    (h1 : s.n_nets = s0.n_nets) (h2 : s.n_in = s0.n_in)
    (h3 : s.n_out = s0.n_out) (h4 : s.spec = s0.spec) :
    BindRep s g bindArr inNetArr outRefArr :=
  { nets_le := h1 ▸ hb.nets_le,
    bind_len := h1 ▸ hb.bind_len,
    bind_bound := h1 ▸ hb.bind_bound,
    spec_bd := h4 ▸ hb.spec_bd,
    in_len := h2 ▸ hb.in_len,
    in_eq := h2 ▸ hb.in_eq,
    i_even := h4 ▸ hb.i_even,
    in_ok := fun i hi => by rw [h2] at hi; rw [h1, h4]; exact hb.in_ok i hi,
    out_len := h3 ▸ hb.out_len,
    out_eq := h3 ▸ hb.out_eq,
    out_even := h4 ▸ hb.out_even,
    out_bounds := by
      rw [show s.modW = s0.modW by simp only [ArCtxState.modW, h4, h3]]
      exact hb.out_bounds,
    out_ok := fun j hj => by rw [h3] at hj; rw [h1, h4]; exact hb.out_ok j hj }

private theorem arena_unpack_sp0 {s0 s : ArCtxState} {top0 : Nat}
    {t : CmTabArrs} {d : CmDynArrs}
    {g_lmask g_tin g_tto : List (BitVec 64)}
    {g_outs g_innet g_inneg g_lnode g_vs : List (BitVec 32)}
    (hs : s = { s0 with
      pos := s.pos, rs_n := s.rs_n, rs_ptop := s.rs_ptop,
      g_lmask := g_lmask, g_tin := g_tin, g_tto := g_tto,
      g_outs := g_outs, g_innet := g_innet, g_inneg := g_inneg,
      g_lnode := g_lnode, g_vs := g_vs,
      tc := s.tc, tn := s.tn, pc := s.pc, ptop := s.ptop, qn := s.qn,
      ix := s.ix, ix2 := s.ix2, cur_rm := s.cur_rm, cur_rl := s.cur_rl,
      cur_rh := s.cur_rh, cur_rp := s.cur_rp, cur_nr := s.cur_nr }) :
    cmArenaMem s s0 top0 t d =
      (array (t := i32) s.bind t.bindArr ⋆ array (t := i32) s.in_net t.inNetArr ⋆
       array (t := i32) s.out_ref t.outRefArr ⋆ array (t := i32) s.partner t.partnerArr ⋆
       array (t := i32) s.olit t.olit ⋆ array (t := i32) s.rule_n t.ruleN ⋆
       tMem s d.tm0 d.tm1 d.ts0 d.tl0 d.th0 d.ts1 d.tl1 d.th1 d.pool0 d.pool1 ⋆
       qMem s d.qm d.qs d.ql d.qh d.ix d.ix2 d.bx d.vqOff d.vq d.vqSkip ⋆
       (array64 s0.aig t.aig ⋆
        u32PadTail s0.olit t.olit.length ⋆
        u32PadTail s0.bind t.bindArr.length ⋆ arrayPad i32 s0.rule_off t.ruleOff ⋆
        u32PadTail s0.rule_n t.ruleN.length ⋆ u32PadTail s0.partner t.partnerArr.length ⋆
        arrayPad i8 s0.flipped t.flippedArr ⋆ u32PadTail s0.in_net t.inNetArr.length ⋆
        u32PadTail s0.out_ref t.outRefArr.length ⋆
        gateScratchMem s0 t.stkN t.stkP t.memoN t.memoV t.dense t.gsy t.gcl t.gch ⋆
        region (s0.w + BitVec.ofNat 64 top0) (align8 top0 - top0) ⋆
        rsMem s0 d.rsM d.rsL d.rsH d.rsPool ⋆
        rMem s0 d.rm d.rl d.rh d.rm2 d.rl2 d.rh2 d.rpool ⋆
        region (s0.w + s0.top) (s0.wlen.toNat - s0.top.toNat))) := by
  dsimp only [cmArenaMem, aigArraysMem]
  have h2 : gateScratchMem s t.stkN t.stkP t.memoN t.memoV t.dense t.gsy t.gcl t.gch =
      gateScratchMem s0 t.stkN t.stkP t.memoN t.memoV t.dense t.gsy t.gcl t.gch := by
    (conv => lhs; rw [hs]); rfl
  have h3 : rsMem s d.rsM d.rsL d.rsH d.rsPool = rsMem s0 d.rsM d.rsL d.rsH d.rsPool := by
    (conv => lhs; rw [hs]); rfl
  have h4 : rMem s d.rm d.rl d.rh d.rm2 d.rl2 d.rh2 d.rpool =
      rMem s0 d.rm d.rl d.rh d.rm2 d.rl2 d.rh2 d.rpool := by
    (conv => lhs; rw [hs]); rfl
  rw [h2, h3, h4, d2_netTablesMem_unpack]
  simp only [arrayPad_u32_unfold,
    show s.aig = s0.aig by rw [hs], show s.olit = s0.olit by rw [hs],
    show s.bind = s0.bind by rw [hs], show s.rule_off = s0.rule_off by rw [hs],
    show s.rule_n = s0.rule_n by rw [hs], show s.partner = s0.partner by rw [hs],
    show s.flipped = s0.flipped by rw [hs], show s.in_net = s0.in_net by rw [hs],
    show s.out_ref = s0.out_ref by rw [hs], show s.w = s0.w by rw [hs],
    show s.top = s0.top by rw [hs], show s.wlen = s0.wlen by rw [hs]]
  funext m; apply propext; constructor <;> (intro h; framecalc using h [-FC.region_open])

private theorem main_sp0_phase (Γ : LeanQbe.T.Env)
    (hBuildSp0 : ∀ xs m Q X, arBuildSp0Spec xs m Q X → Γ "ar_build_sp0" [i64] [.bool] xs m Q X)
    (hNW : ∀ xs m Q X, arNextWordSpec xs m Q X → Γ "ar_next_word" [i64] [.bool, i32] xs m Q X)
    (hBuildR : ∀ xs m Q X, arBuildRSpec xs m Q X → Γ "ar_build_R" [i64, i32] [.bool] xs m Q X)
    (hApply : ∀ xs m Q X, arApplySpec xs m Q X → Γ "ar_apply" [i64, i32] [.bool] xs m Q X)
    (hCneg : ∀ xs m Q X, arCnegSpec xs m Q X →
      Γ "ar_cneg" [i64, i64, i64] [i64, i64] xs m Q X)
    {cx aig aigLen art artLen : Val i64} {Q : Post [.bool]} {X : XPost}
    {s0 s1 s2 : ArCtxState} {g : Aig} {top0 : Nat} {aigBytes artBytes : List UInt8}
    {t2 : CmTabArrs} {d2 : CmDynArrs} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hb : CmBase s0 g top0 aigBytes artBytes)
    (htLen : t2.LenOk g s0) (hdLen : d2.LenOk s0.qcap.toNat)
    (hOlEq : ∀ j < g.outs.length, (t2.olit.getD j 0#32).toNat = g.outs.getD j 0)
    (hBind : BindRep s0 g t2.bindArr t2.inNetArr t2.outRefArr)
    (hs1 : s1 = { s0 with
      pos := s1.pos, rs_n := s1.rs_n, rs_ptop := s1.rs_ptop,
      g_lmask := s1.g_lmask, g_tin := s1.g_tin, g_tto := s1.g_tto,
      g_outs := s1.g_outs, g_innet := s1.g_innet, g_inneg := s1.g_inneg,
      g_lnode := s1.g_lnode, g_vs := s1.g_vs })
    (hs2 : s2 = { s1 with
      pos := s2.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
      tc := s2.tc, tn := s2.tn, pc := s2.pc, ptop := s2.ptop, qn := s2.qn,
      ix := s2.ix, ix2 := s2.ix2, cur_rm := s2.cur_rm, cur_rl := s2.cur_rl,
      cur_rh := s2.cur_rh, cur_rp := s2.cur_rp, cur_nr := s2.cur_nr })
    (hixSw2 : (s2.ix = s0.ix ∧ s2.ix2 = s0.ix2) ∨ (s2.ix = s0.ix2 ∧ s2.ix2 = s0.ix))
    (hpc2 : s2.pc.toNat < 2) (htc2 : s2.tc.toNat < 2) (hpos2 : s2.pos.toNat ≤ s0.nw.toNat)
    (hrsn2 : s2.rs_n.toNat ≤ s0.rs_cap.toNat) (hrspt2 : s2.rs_ptop.toNat ≤ s0.rs_pcap.toNat)
    (hTot2 : monoTotalWords d2.rsPool d2.rsM s2.rs_n.toNat ≤ s2.rs_ptop.toNat)
    (hSy2 : SymsBound d2.rsPool d2.rsM s2.rs_n.toNat s0.n_nets.toNat)
    (hOk2 : ∀ i < s2.rs_n.toNat,
      (d2.rsPool.getD (d2.rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hSort2 : RulesSorted d2.rsPool d2.rsM s2.rs_n.toNat)
    (hRep2 : ∀ ρ : Nat → Bool,
      PartnerRep (cSig g ρ t2.bindArr) s0.n_nets.toNat t2.partnerArr ∧
      RulesRep s0.modW (cSig g ρ t2.bindArr) s2 t2.ruleOff t2.ruleN
        d2.rsM d2.rsL d2.rsH d2.rsPool)
    (hm2 : (arCtxMem cx s2 ⋆ bytes s0.art artBytes ⋆ cmArenaMem s2 s0 top0 t2 d2 ⋆
      bytes aig aigBytes ⋆ R) m2)
    (hFail : ∀ (s' : ArCtxState) (m' : Mem 64),
      (arCtxMem cx s' ⋆ region (s0.w + 776#64) (s0.wlen.toNat - 776) ⋆
        bytes aig aigBytes ⋆ bytes s0.art artBytes ⋆ R) m' → Q (false, ⟨⟩) m')
    (hTrue : ∀ (s' : ArCtxState) (m' : Mem 64),
      ariscaCircuitProp s0.spec g →
      (arCtxMem cx s' ⋆ region (s0.w + 776#64) (s0.wlen.toNat - 776) ⋆
        bytes aig aigBytes ⋆ bytes s0.art artBytes ⋆ R) m' → Q (true, ⟨⟩) m') :
    wp Γ Q X (cmSp0Expr cx aig aigLen art artLen) m2 := by
  have htcap30 : s0.tcap.toNat < 2 ^ 30 := by rw [hb.tcap_eq]; have := hb.cap_hi; omega
  have hqcap32 : s0.qcap.toNat + 16 < 2 ^ 32 := by have := hb.cap_hi; omega
  have hpcap32 : s0.pcap.toNat < 2 ^ 32 := by rw [hb.pcap_eq]; have := hb.cap_hi; omega
  have h2nn32 : 2 * s0.n_nets.toNat < 2 ^ 32 := by have := hb.nnets_bd; omega
  have hs2_s0 : s2 = { s0 with
      pos := s2.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
      g_lmask := s1.g_lmask, g_tin := s1.g_tin, g_tto := s1.g_tto,
      g_outs := s1.g_outs, g_innet := s1.g_innet, g_inneg := s1.g_inneg,
      g_lnode := s1.g_lnode, g_vs := s1.g_vs,
      tc := s2.tc, tn := s2.tn, pc := s2.pc, ptop := s2.ptop, qn := s2.qn,
      ix := s2.ix, ix2 := s2.ix2, cur_rm := s2.cur_rm, cur_rl := s2.cur_rl,
      cur_rh := s2.cur_rh, cur_rp := s2.cur_rp, cur_nr := s2.cur_nr } := by
    rw [hs2, hs1]
  let Rsp0 : Mem 64 → Prop :=
    array64 s0.aig t2.aig ⋆
    u32PadTail s0.olit t2.olit.length ⋆
    u32PadTail s0.bind t2.bindArr.length ⋆ arrayPad i32 s0.rule_off t2.ruleOff ⋆
    u32PadTail s0.rule_n t2.ruleN.length ⋆ u32PadTail s0.partner t2.partnerArr.length ⋆
    arrayPad i8 s0.flipped t2.flippedArr ⋆ u32PadTail s0.in_net t2.inNetArr.length ⋆
    u32PadTail s0.out_ref t2.outRefArr.length ⋆
    gateScratchMem s0 t2.stkN t2.stkP t2.memoN t2.memoV t2.dense t2.gsy t2.gcl t2.gch ⋆
    region (s0.w + BitVec.ofNat 64 top0) (align8 top0 - top0) ⋆
    rsMem s0 d2.rsM d2.rsL d2.rsH d2.rsPool ⋆
    rMem s0 d2.rm d2.rl d2.rh d2.rm2 d2.rl2 d2.rh2 d2.rpool ⋆
    region (s0.w + s0.top) (s0.wlen.toNat - s0.top.toNat) ⋆
    bytes s0.art artBytes ⋆ bytes aig aigBytes ⋆ R
  have hm_sp0 : (arCtxMem cx s2 ⋆ array (t := i32) s2.bind t2.bindArr ⋆
      array (t := i32) s2.in_net t2.inNetArr ⋆ array (t := i32) s2.out_ref t2.outRefArr ⋆
      array (t := i32) s2.partner t2.partnerArr ⋆
      array (t := i32) s2.olit t2.olit ⋆ array (t := i32) s2.rule_n t2.ruleN ⋆
      tMem s2 d2.tm0 d2.tm1 d2.ts0 d2.tl0 d2.th0 d2.ts1 d2.tl1 d2.th1 d2.pool0 d2.pool1 ⋆
      qMem s2 d2.qm d2.qs d2.ql d2.qh d2.ix d2.ix2 d2.bx d2.vqOff d2.vq d2.vqSkip ⋆
      Rsp0) m2 := by
    rw [arena_unpack_sp0 hs2_s0] at hm2
    dsimp only [Rsp0]; framecalc using hm2
  have hBind2 : BindRep s2 g t2.bindArr t2.inNetArr t2.outRefArr :=
    bindRep_rw hBind (by rw [hs2_s0]) (by rw [hs2_s0]) (by rw [hs2_s0]) (by rw [hs2_s0])
  have ⟨_, lol, _, _, lrn, _⟩ := htLen
  have ⟨lrm, lrl, lrh, lrp, ltm0, ltm1, lts0, ltl0, lth0, lts1, ltl1, lth1,
    lp0, lp1, lqm, lqs, lql, lqh, lix, lix2, lbx, lvqo, lvq, lvqs,
    lrm_, lrl_, lrh_, lrm2, lrl2, lrh2, lrp_⟩ := hdLen
  have hs2_tcap : s2.tcap = s0.tcap := by rw [hs2_s0]
  have hs2_tcap_q : s2.tcap.toNat = s0.qcap.toNat := by rw [hs2_tcap, hb.tcap_eq]
  have hs2_pcap : s2.pcap = s0.pcap := by rw [hs2_s0]
  have hs2_qcap : s2.qcap = s0.qcap := by rw [hs2_s0]
  have hs2_nn : s2.n_nets = s0.n_nets := by rw [hs2_s0]
  have hs2_spec : s2.spec = s0.spec := by rw [hs2_s0]
  have hs2_modW : s2.modW = s0.modW := by
    simp only [ArCtxState.modW, hs2_spec, show s2.n_out = s0.n_out by rw [hs2_s0]]
  unfold cmSp0Expr cmConesExpr cmGatesExpr
  apply wp_call_of_spec
  refine hBuildSp0 _ _ _ _ ⟨s2, g, t2.bindArr, t2.inNetArr, t2.outRefArr, t2.partnerArr,
    t2.olit, t2.ruleN,
    d2.tm0, d2.tm1, d2.ts0, d2.tl0, d2.th0, d2.ts1, d2.tl1, d2.th1, d2.pool0, d2.pool1,
    d2.qm, d2.qs, d2.ql, d2.qh, d2.ix, d2.ix2, d2.bx, d2.vqOff, d2.vq, d2.vqSkip, Rsp0,
    hpc2, htc2, hs2_tcap ▸ htcap30, hs2_qcap ▸ hb.cap_lo, hs2_qcap ▸ hqcap32,
    hs2_pcap ▸ hpcap32, hs2_nn ▸ hb.nnets_bd, hs2_nn ▸ h2nn32, hs2_spec ▸ hb.spec_bd,
    lol, hOlEq,
    Nat.le_of_eq (by rw [hs2_nn, lrn]),
    Nat.le_of_eq (by rw [hs2_tcap_q, ltm0]), Nat.le_of_eq (by rw [hs2_tcap_q, ltm1]),
    Nat.le_of_eq (by rw [hs2_tcap_q, lts0]), Nat.le_of_eq (by rw [hs2_tcap_q, ltl0]),
    Nat.le_of_eq (by rw [hs2_tcap_q, lth0]), Nat.le_of_eq (by rw [hs2_tcap_q, lts1]),
    Nat.le_of_eq (by rw [hs2_tcap_q, ltl1]), Nat.le_of_eq (by rw [hs2_tcap_q, lth1]),
    Nat.le_of_eq (by rw [hs2_pcap, hb.pcap_eq, lp0]),
    Nat.le_of_eq (by rw [hs2_pcap, hb.pcap_eq, lp1]),
    Nat.le_of_eq (by rw [hs2_qcap, lqm]), Nat.le_of_eq (by rw [hs2_qcap, lqs]),
    Nat.le_of_eq (by rw [hs2_qcap, lql]), Nat.le_of_eq (by rw [hs2_qcap, lqh]),
    Nat.le_of_eq (by rw [hs2_qcap, lix]), Nat.le_of_eq (by rw [hs2_qcap, lix2]),
    by rw [lix, lix2],
    by rw [hs2_modW, show s2.mlo = s0.mlo by rw [hs2_s0],
         show s2.mhi = s0.mhi by rw [hs2_s0]]; exact hb.masks,
    hBind2, fun ρ => hs2_nn ▸ (hRep2 ρ).1, hm_sp0,
    fun ok s3 tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' qm' qs' ql' qh' ix' ix2' m3
      hpc3 htc3 htn3 hpt3 hqn3 hs3_eq ltm0' ltm1' lts0' ltl0' lth0' lts1' ltl1' lth1' lp0' lp1'
      lqm' lqs' lql' lqh' hixSw3' hok3 hm3 => ?_⟩
  have hs3_s2 : s3 = { s2 with
      pos := s3.pos, rs_n := s3.rs_n, rs_ptop := s3.rs_ptop,
      tc := s3.tc, tn := s3.tn, pc := s3.pc, ptop := s3.ptop, qn := s3.qn,
      ix := s3.ix, ix2 := s3.ix2, cur_rm := s3.cur_rm, cur_rl := s3.cur_rl,
      cur_rh := s3.cur_rh, cur_rp := s3.cur_rp, cur_nr := s3.cur_nr } := by
    rw [hs3_eq]
  have hs3_s1 : s3 = { s1 with
      pos := s3.pos, rs_n := s3.rs_n, rs_ptop := s3.rs_ptop,
      tc := s3.tc, tn := s3.tn, pc := s3.pc, ptop := s3.ptop, qn := s3.qn,
      ix := s3.ix, ix2 := s3.ix2, cur_rm := s3.cur_rm, cur_rl := s3.cur_rl,
      cur_rh := s3.cur_rh, cur_rp := s3.cur_rp, cur_nr := s3.cur_nr } := by
    rw [hs3_eq, hs2]
  have hs3_s0 : s3 = { s0 with
      pos := s3.pos, rs_n := s3.rs_n, rs_ptop := s3.rs_ptop,
      g_lmask := s1.g_lmask, g_tin := s1.g_tin, g_tto := s1.g_tto,
      g_outs := s1.g_outs, g_innet := s1.g_innet, g_inneg := s1.g_inneg,
      g_lnode := s1.g_lnode, g_vs := s1.g_vs,
      tc := s3.tc, tn := s3.tn, pc := s3.pc, ptop := s3.ptop, qn := s3.qn,
      ix := s3.ix, ix2 := s3.ix2, cur_rm := s3.cur_rm, cur_rl := s3.cur_rl,
      cur_rh := s3.cur_rh, cur_rp := s3.cur_rp, cur_nr := s3.cur_nr } := by
    rw [hs3_eq, hs2_s0]
  have hixSw3 : (s3.ix = s0.ix ∧ s3.ix2 = s0.ix2) ∨ (s3.ix = s0.ix2 ∧ s3.ix2 = s0.ix) := by
    rcases hixSw2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hixSw3' with ⟨h3, h4, _⟩ | ⟨h3, h4, _⟩
    · exact Or.inl ⟨h3.trans h1, h4.trans h2⟩
    · exact Or.inr ⟨h3.trans h2, h4.trans h1⟩
    · exact Or.inr ⟨h3.trans h1, h4.trans h2⟩
    · exact Or.inl ⟨h3.trans h2, h4.trans h1⟩
  have lix3 : ix'.length = s0.qcap.toNat ∧ ix2'.length = s0.qcap.toNat := by
    rcases hixSw3' with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
    · exact ⟨h1.trans lix, h2.trans lix2⟩
    · exact ⟨h1.trans lix2, h2.trans lix⟩
  let d3 : CmDynArrs := { d2 with
    tm0 := tm0', tm1 := tm1', ts0 := ts0', tl0 := tl0', th0 := th0',
    ts1 := ts1', tl1 := tl1', th1 := th1', pool0 := pool0', pool1 := pool1',
    qm := qm', qs := qs', ql := ql', qh := qh', ix := ix', ix2 := ix2' }
  have hdLen3 : d3.LenOk s0.qcap.toNat :=
    ⟨lrm, lrl, lrh, lrp, ltm0'.trans ltm0, ltm1'.trans ltm1, lts0'.trans lts0,
     ltl0'.trans ltl0, lth0'.trans lth0, lts1'.trans lts1, ltl1'.trans ltl1, lth1'.trans lth1,
     lp0'.trans lp0, lp1'.trans lp1, lqm'.trans lqm, lqs'.trans lqs, lql'.trans lql,
     lqh'.trans lqh, lix3.1, lix3.2, lbx, lvqo, lvq, lvqs, lrm_, lrl_, lrh_, lrm2, lrl2, lrh2,
     lrp_⟩
  have hm3_ar : (arCtxMem cx s3 ⋆ bytes s0.art artBytes ⋆ cmArenaMem s3 s0 top0 t2 d3 ⋆
      bytes aig aigBytes ⋆ R) m3 := by
    rw [arena_unpack_sp0 hs3_s0]
    dsimp only [Arg.val, Rsp0] at hm3
    dsimp only [Rsp0, d3]; framecalc [-LeanQbe.T.FC.region_open]
  cases ok
  · refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
    have hdGeom3 : DynGeom s3 top0 s0.qcap.toNat := by
      refine DynGeom.preserve hb.dgeom ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hixSw3
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [hs3_s0]
    have htGeom3 := by
      refine tgeom_rw (s := s3) hb.tgeom ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        rw [hs3_s0]
    exact FC.Head.head_wp_ret rfl (hFail s3 m3 (collapse_dyn_and_tables hb htLen hdLen3 hdGeom3
      (by rw [hs3_s0]) (by rw [hs3_s0])
      (by rw [show s3.top = s0.top by rw [hs3_s0], show s3.wlen = s0.wlen by rw [hs3_s0]]
          exact hb.top_le_wlen)
      htGeom3 hm3_ar))
  · refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
    sym =>
      fsteps_nogrp
      ftactic =>
        obtain ⟨hSl3, hSort3, hSig3, hTot3, hEv3⟩ := hok3 rfl
        have hMm : wp Γ Q X (cmMainExpr cx aig aigLen art artLen) m3 :=
          main_main_loop_wp Γ hNW hBuildR hApply hCneg hb htLen hdLen3 hs1 hs3_s1 hixSw3
            hpc3 htc3
            (by rw [show s0.tcap = s2.tcap by rw [hs2_s0]]; exact htn3)
            (by rw [show s0.pcap = s2.pcap by rw [hs2_s0]]; exact hpt3)
            (by rw [show s3.pos = s2.pos by rw [hs3_eq]]; exact hpos2)
            (by rw [show s3.rs_n = s2.rs_n by rw [hs3_eq]]; exact hrsn2)
            (by rw [show s3.rs_ptop = s2.rs_ptop by rw [hs3_eq]]; exact hrspt2)
            (by rw [show s3.rs_n = s2.rs_n by rw [hs3_eq],
                    show s3.rs_ptop = s2.rs_ptop by rw [hs3_eq]]
                exact hTot2)
            (by rw [show s3.rs_n = s2.rs_n by rw [hs3_eq]]; exact hSy2)
            (by rw [show s3.rs_n = s2.rs_n by rw [hs3_eq]]; exact hOk2)
            (by rw [show s3.rs_n = s2.rs_n by rw [hs3_eq]]; exact hSort2)
            (fun ρ => by
              obtain ⟨hp, hr⟩ := hRep2 ρ
              refine ⟨hp, ?_⟩
              dsimp only [RulesRep, d3] at hr ⊢
              rw [show s3.n_nets = s2.n_nets by rw [hs3_s2],
                  show s3.rs_n = s2.rs_n by rw [hs3_eq],
                  show s3.rs_cap = s2.rs_cap by rw [hs3_s2],
                  show s3.rs_ptop = s2.rs_ptop by rw [hs3_eq],
                  show s3.rs_pcap = s2.rs_pcap by rw [hs3_s2]]
              exact hr)
            hSl3 hSort3 hSig3 hTot3
            (fun ρ => by
              rw [show s0.modW = s2.modW by
                    simp only [ArCtxState.modW, show s2.spec = s0.spec by rw [hs2_s0],
                      show s2.n_out = s0.n_out by rw [hs2_s0]],
                  show s0.spec = s2.spec by rw [hs2_s0]]
              exact hEv3 ρ)
            hm3_ar hFail (fun s' m' hzero hm' =>
              hTrue s' m' (sp0TargetEval_zero_iff hBind hzero) hm')
        unfold cmMainExpr cmSp0Expr cmConesExpr cmGatesExpr at hMm
        dsimp only [cmAig1, cmJnzF, cmStepB, cmLoad32, cmStep64, cmStep32, cmGrpHere,
          arisca_check_aig_body] at hMm
        exact hMm

private theorem aigLo32_mask_d2 (e : BitVec 64) :
    (e &&& 0xFFFFFFFF#64).setWidth 32 = aigLo32 e := by
  rw [aigLo32, BitVec.setWidth_and,
    show (0xFFFFFFFF#64).setWidth 32 = BitVec.allOnes 32 from rfl, BitVec.and_allOnes]

private theorem aigHi32_shr_d2 (e : BitVec 64) :
    (e >>> ((32#64 : BitVec 64).toNat % 64)).setWidth 32 = aigHi32 e := by
  rw [show ((32#64 : BitVec 64).toNat % 64) = 32 from rfl]; rfl

private theorem aig_check_preflight (Γ : LeanQbe.T.Env)
    {cx art artLen : Val i64} {Q : Post [.bool]} {X : XPost}
    {s : ArCtxState} {g : Aig} {aig : List (BitVec 64)} {olit : List (BitVec 32)}
    {artBytes : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (_hwPos : 0 < s.w.toNat) (hwFit : s.w.toNat + s.wlen.toNat < 2 ^ 64)
    (htop : s.top.toNat = 776 + 8 * (g.I + 1 + g.ands.length) + 4 * g.outs.length)
    (htle : s.top.toNat ≤ s.wlen.toNat)
    (haig : s.aig = s.w + 776#64)
    (hol : s.olit = s.w + BitVec.ofNat 64 (776 + 8 * (g.I + 1 + g.ands.length)))
    (hAigArr : AigArraysRep g aig olit)
    (hM : s.M.toNat = g.M) (hI : s.I.toNat = g.I)
    (hA : s.A.toNat = g.ands.length) (hO : s.O.toNat = g.outs.length)
    (hm : (arCtxMem cx s ⋆ array64 s.aig aig ⋆
      array (t := i32) s.olit olit ⋆ region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆
      bytes art artBytes ⋆ R) m)
    (hFail : ∀ (m' : Mem 64),
      (∃ s' : ArCtxState,
        (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
          bytes art artBytes ⋆ R) m') → Q (false, ⟨⟩) m')
    (hCont : g.M ≤ 0x3FFFFFF0 → AigRep g aig olit →
      wp Γ Q X (cmJnzF (cmStepB (cmLoad32 (cmStep64 (cmGrpHere (cmJnzF (cmStepB (cmLoad32
        (cmStep64 (cmAig1 cx art artLen)))))))))) m) :
    Func.wp Γ arisca_check_aig_body (cx, art, artLen, ⟨⟩) m Q X := by
  have hFail0 : Q (false, ⟨⟩) m := by
    have htop' : s.top.toNat = 776 + 8 * aig.length + 4 * olit.length := by
      rw [hAigArr.aig_len, hAigArr.olit_len]; exact htop
    have hol' : s.olit = s.w + BitVec.ofNat 64 (776 + 8 * aig.length) := by
      rw [hAigArr.aig_len]; exact hol
    have hcol := aigArraysPre_collapse (m := m) (R := arCtxMem cx s ⋆ bytes art artBytes ⋆ R)
      hwFit htop' htle haig hol' (by framecalc)
    exact hFail m ⟨s, by framecalc using hcol⟩
  generalize hRpre : (region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆
    bytes art artBytes ⋆ R) = Rpre
  have hm_assoc :
      (arCtxMem cx s ⋆ (array64 s.aig aig ⋆ array (t := i32) s.olit olit ⋆ Rpre)) m := by
    rw [← hRpre]; exact sep_cast hm (by ac_rfl)
  have hm_open :
      (bytes cx s.toArCtx.toBytes ⋆
        (array64 s.aig aig ⋆ array (t := i32) s.olit olit ⋆ Rpre)) m :=
    sep_mono (fun m0 h0 => (arCtxMem_to_bytes_rule cx s m0 h0).2) hm_assoc
  clear hm hm_assoc hRpre
  sym =>
    fsteps_nogrp
    · ftactic => exact hFail0
    · ftactic => exact hFail0
    · ftactic =>
        have hMg : g.M ≤ 0x3FFFFFF0 := by c0_grind
        have hI32 : s.I.toNat < 2 ^ 32 := s.I.isLt
        have hA32 : s.A.toNat < 2 ^ 32 := s.A.isLt
        have hM32 : s.M.toNat < 2 ^ 32 := s.M.isLt
        have hmeq : g.M = g.I + g.ands.length := by c0_grind
        have hmax_nat : (2#32 * s.M + 1#32).toNat = 2 * g.M + 1 := by
          rw [BitVec.toNat_add, BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl,
            show (1#32 : BitVec 32).toNat = 1 from rfl, hM,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        refine wp_loop_group (fun (rem : Nat) (args : Tup Val [i32]) (mL : Mem 64) =>
            let ⟨k, ⟨⟩⟩ := args
            m = mL ∧ k.toNat ≤ s.O.toNat ∧ rem = s.O.toNat - k.toNat ∧
            ∀ j < k.toNat, g.outs.getD j 0 / 2 ≤ g.M) ?_ ?_
        · intro J rem ⟨k, ⟨⟩⟩ mL hrec ⟨hmL, hk_le, _, hk_wf⟩
          subst mL
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hkO : k.toNat < s.O.toNat := by c0_grind
                have hk_ol : k.toNat < olit.length := by rw [hAigArr.olit_len, ← hO]; exact hkO
                have hk_ol64 : (BitVec.setWidth 64 k).toNat < olit.length := by
                  rw [bv64_sw_toNat]; exact hk_ol
                sym =>
                  fsteps
                  · ftactic => exact hFail0
                  · ftactic =>
                      have hle_max : (olit.getD k.toNat 0#32).toNat ≤ 2 * g.M + 1 := by
                        simp only [List.getD_eq_getElem?_getD, bv64_sw_toNat,
                          List.getElem?_eq_getElem hk_ol] at *
                        c0_grind
                      have hkp1 : (k + 1#32).toNat = k.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by have := s.O.isLt; omega)]
                      exact hrec (s.O.toNat - (k + 1#32).toNat) (k + 1#32, ⟨⟩) m (by omega)
                        ⟨rfl, by rw [hkp1]; omega, by rw [hkp1], fun j hj => by
                          rw [hkp1] at hj
                          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
                          · exact hk_wf j hlt
                          · have ho := hAigArr.olit_eq k.toNat (by omega); omega⟩
            · ftactic =>
                have hkO : k.toNat = g.outs.length := by c0_grind
                have houts_wf : ∀ j < g.outs.length, g.outs.getD j 0 / 2 ≤ g.M := by
                  intro j hj; exact hk_wf j (hkO ▸ hj)
                refine wp_loop_group (fun (rem : Nat) (args : Tup Val [i32]) (mL : Mem 64) =>
                    let ⟨k, ⟨⟩⟩ := args
                    m = mL ∧ k.toNat ≤ s.A.toNat ∧ rem = s.A.toNat - k.toNat ∧
                    ∀ j < k.toNat,
                      (g.ands.getD j (0, 0)).1 / 2 < g.I + 1 + j ∧
                      (g.ands.getD j (0, 0)).2 / 2 < g.I + 1 + j) ?_ ?_
                · intro J rem ⟨k, ⟨⟩⟩ mL hrec ⟨hmL, hk_le, _, hk_wf⟩
                  subst mL
                  sym =>
                    fsteps
                    · ftactic =>
                        have hkA : k.toNat < s.A.toNat := by c0_grind
                        have hnd_nat : (s.I + 1#32 + k).toNat = g.I + 1 + k.toNat := by
                          rw [BitVec.toNat_add, BitVec.toNat_add, hI,
                            show (1#32 : BitVec 32).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                        have hk_aig : (s.I + 1#32 + k).toNat < aig.length := by
                          rw [hnd_nat, hAigArr.aig_len]; omega
                        have hk_aig64 :
                            (BitVec.setWidth 64 (s.I + 1#32 + k)).toNat < aig.length := by
                          rw [bv64_sw_toNat]; exact hk_aig
                        sym =>
                          fsteps
                          · ftactic => exact hFail0
                          · ftactic => exact hFail0
                          · ftactic =>
                              let eNd := aig[(BitVec.setWidth 64 (s.I + 1#32 + k)).toNat]'hk_aig64
                              have hlo_ok : (aigLo32 eNd).toNat / 2 < g.I + 1 + k.toNat := by
                                have hlo_eq :
                                    ((eNd &&& 0xFFFFFFFF#64).setWidth 32).toNat =
                                      (aigLo32 eNd).toNat := by
                                  rw [aigLo32_mask_d2]
                                dsimp only [eNd] at *
                                simp only [List.getD_eq_getElem?_getD] at *
                                c0_grind
                              have hhi_ok : (aigHi32 eNd).toNat / 2 < g.I + 1 + k.toNat := by
                                have hhi_eq : ((eNd >>> 32#64).setWidth 32).toNat =
                                    (aigHi32 eNd).toNat := rfl
                                dsimp only [eNd] at *
                                simp only [List.getD_eq_getElem?_getD] at *
                                c0_grind
                              have he_eq := hAigArr.ands_eq k.toNat (by omega)
                              rw [show g.I + 1 + k.toNat =
                                  (BitVec.setWidth 64 (s.I + 1#32 + k)).toNat by
                                rw [bv64_sw_toNat, hnd_nat]] at he_eq
                              have hget_e :
                                  (aig.getD (BitVec.setWidth 64 (s.I + 1#32 + k)).toNat 0#64) =
                                    eNd :=
                                getD_eq_getElem aig 0#64 hk_aig64
                              rw [hget_e] at he_eq
                              have hr0_ok :
                                  (g.ands.getD k.toNat (0, 0)).1 / 2 < g.I + 1 + k.toNat := by
                                rcases he_eq with ⟨hl, _⟩ | ⟨_, hh⟩ <;> omega
                              have hr1_ok :
                                  (g.ands.getD k.toNat (0, 0)).2 / 2 < g.I + 1 + k.toNat := by
                                rcases he_eq with ⟨_, hh⟩ | ⟨hl, _⟩ <;> omega
                              have hkp1 : (k + 1#32).toNat = k.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by have := s.A.isLt; omega)]
                              exact hrec (s.A.toNat - (k + 1#32).toNat) (k + 1#32, ⟨⟩) m
                                (by omega)
                                ⟨rfl, by rw [hkp1]; omega, by rw [hkp1], fun j hj => by
                                  rw [hkp1] at hj
                                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
                                  · exact hk_wf j hlt
                                  · exact ⟨hr0_ok, hr1_ok⟩⟩
                    · ftactic =>
                        have hkA : k.toNat = g.ands.length := by c0_grind
                        have hAig : AigRep g aig olit :=
                          { i_le_m := by omega,
                            m_eq := hmeq,
                            aig_len := hAigArr.aig_len,
                            olit_len := hAigArr.olit_len,
                            ands_eq := hAigArr.ands_eq,
                            olit_eq := hAigArr.olit_eq,
                            ands_wf := fun j hj => hk_wf j (hkA ▸ hj),
                            outs_wf := houts_wf }
                        have hC := hCont hMg hAig
                        dsimp only [cmAig1, cmJnzF, cmStepB, cmLoad32, cmStep64, cmStep32,
                          cmGrpHere, arisca_check_aig_body] at hC
                        exact hC
                · intro J hJ
                  sym =>
                    fsteps
                    ftactic =>
                      exact hJ s.A.toNat (0#32, ⟨⟩) m
                        ⟨rfl, Nat.zero_le _, Nat.sub_zero _,
                         fun j hj => absurd hj (Nat.not_lt_zero j)⟩
        · intro J hJ
          sym =>
            fsteps
            ftactic =>
              exact hJ s.O.toNat (0#32, ⟨⟩) m
                ⟨rfl, Nat.zero_le _, Nat.sub_zero _,
                 fun j hj => absurd hj (Nat.not_lt_zero j)⟩

/-- Preflight + header-parse failure path for `arisca_check_aig`: if the parsed AIG/artifact
cannot satisfy both `AigRep.outs_wf` and the non-miter dimension bounds, `arisca_check_aig`
returns `false`. -/
public theorem aig_check_preflight_parse_fail (Γ : LeanQbe.T.Env)
    (hParseArt : ∀ xs m Q X, arParseArtHeaderAndTablesSpec xs m Q X →
      Γ "ar_parse_art_header_and_tables" [i64, i64, i64] [.bool] xs m Q X)
    {cx art artLen : Val i64} {Q : Post [.bool]} {X : XPost}
    {s : ArCtxState} {g : Aig} {aig : List (BitVec 64)} {olit : List (BitVec 32)}
    {artBytes : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hwPos : 0 < s.w.toNat) (hwFit : s.w.toNat + s.wlen.toNat < 2 ^ 64)
    (htop : s.top.toNat = 776 + 8 * (g.I + 1 + g.ands.length) + 4 * g.outs.length)
    (htle : s.top.toNat ≤ s.wlen.toNat)
    (haig : s.aig = s.w + 776#64)
    (hol : s.olit = s.w + BitVec.ofNat 64 (776 + 8 * (g.I + 1 + g.ands.length)))
    (hAigArr : AigArraysRep g aig olit)
    (hM : s.M.toNat = g.M) (hI : s.I.toNat = g.I)
    (hA : s.A.toNat = g.ands.length) (hO : s.O.toNat = g.outs.length)
    (hrsn : s.rs_n = 0#32) (hrspt : s.rs_ptop = 0#64)
    (hrscap : s.rs_cap = 0#32) (hrspcap : s.rs_pcap = 0#64)
    (hartLen : artLen.toNat = artBytes.length) (hartFit : art.toNat + artBytes.length < 2 ^ 64)
    (hm : (arCtxMem cx s ⋆ array64 s.aig aig ⋆
      array (t := i32) s.olit olit ⋆ region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆
      bytes art artBytes ⋆ R) m)
    (hNot : ¬ ((∀ j < g.outs.length, g.outs.getD j 0 / 2 ≤ g.M) ∧
      (BitVec.ofNat 32 (wordAt artBytes 2) ≠ 2#32 →
        g.I % 2 = 0 ∧ 2 ≤ g.I ∧ 1 ≤ g.outs.length ∧ g.outs.length ≤ 128)))
    (hFail : ∀ (m' : Mem 64),
      (∃ s' : ArCtxState,
        (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
          bytes art artBytes ⋆ R) m') → Q (false, ⟨⟩) m') :
    Func.wp Γ arisca_check_aig_body (cx, art, artLen, ⟨⟩) m Q X := by
  refine aig_check_preflight Γ hwPos hwFit htop htle haig hol hAigArr hM hI hA hO hm hFail
    (fun hMg hAig => ?_)
  dsimp only [cmAig1, cmJnzF, cmStepB, cmLoad32, cmStep64, cmStep32, cmGrpHere,
    arisca_check_aig_body]
  apply wp_call_of_spec
  refine hParseArt (cx, art, artLen, ()) _ _ _ ⟨s, g, aig, olit, artBytes, R,
    hwPos, hwFit, htop, htle, haig, hol, hAig, hMg, hM, hI, hA, hO,
    hrsn, hrspt, hrscap, hrspcap, hartLen, hartFit, hm, fun okP m2 hP => ?_⟩
  rcases hP with ⟨rfl, s', _, _, hm2⟩ |
    ⟨rfl, s2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, hs2spec_w, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, hBind2, _⟩
  · refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
    exact FC.Head.head_wp_ret rfl (hFail m2 ⟨s', by framecalc using hm2⟩)
  · exfalso; apply hNot; refine ⟨hAig.outs_wf, fun hne => ?_⟩
    have hne2 : s2.spec ≠ 2#32 := hs2spec_w ▸ hne
    have hi := hBind2.i_even hne2
    have hob := hBind2.out_bounds
    simp only [ArCtxState.modW, hne2, ↓reduceIte, hBind2.out_eq] at hob
    exact ⟨hi.1, hi.2, hob.1, hob.2⟩

/-- WP soundness for `arisca_check_aig(cx, art, art_len)`. -/
public theorem arisca_check_aig_wp (Γ : LeanQbe.T.Env)
    (hParseArt : ∀ xs m Q X, arParseArtHeaderAndTablesSpec xs m Q X →
      Γ "ar_parse_art_header_and_tables" [i64, i64, i64] [.bool] xs m Q X)
    (hSetupDyn : ∀ xs m Q X, arSetupDynamicSpec xs m Q X →
      Γ "ar_setup_dynamic" [i64] [.bool] xs m Q X)
    (hGate : ∀ xs m Q X, arDoGateSpec xs m Q X → Γ "ar_do_gate" [i64] [.bool] xs m Q X)
    (hCone : ∀ xs m Q X, arDoConeSpec xs m Q X → Γ "ar_do_cone" [i64] [.bool] xs m Q X)
    (hBuildSp0 : ∀ xs m Q X, arBuildSp0Spec xs m Q X → Γ "ar_build_sp0" [i64] [.bool] xs m Q X)
    (hNW : ∀ xs m Q X, arNextWordSpec xs m Q X → Γ "ar_next_word" [i64] [.bool, i32] xs m Q X)
    (hBuildR : ∀ xs m Q X, arBuildRSpec xs m Q X → Γ "ar_build_R" [i64, i32] [.bool] xs m Q X)
    (hApply : ∀ xs m Q X, arApplySpec xs m Q X → Γ "ar_apply" [i64, i32] [.bool] xs m Q X)
    (hCneg : ∀ xs m Q X, arCnegSpec xs m Q X →
      Γ "ar_cneg" [i64, i64, i64] [i64, i64] xs m Q X) :
    ∀ xs m Q X, ariscaCheckAigSpec xs m Q X →
      Func.wp Γ arisca_check_aig_body xs m Q X := by
  rintro ⟨cx, art, artLen, ⟨⟩⟩ m Q X ⟨s1, g, aig, olit, artBytes, R,
    hs1wPos, hs1wFit, hs1top, hs1tlen, hs1aig, hs1ol, hAigArr,
    hs1M, hs1I, hs1A, hs1O, hs1rsn, hs1rspt, hs1rscap, hs1rspcap,
    hs1ptop, hs1tn, hs1qn, hs1pc, hs1tc, hs1cnr, hartLen, hartFit, hm1, hQ⟩
  refine aig_check_preflight Γ hs1wPos hs1wFit hs1top hs1tlen hs1aig hs1ol hAigArr
    hs1M hs1I hs1A hs1O hm1 (fun m' hs' => hQ false m' (fun h => by cases h) hs')
    (fun hMg hAig => ?_)
  dsimp only [cmAig1, cmJnzF, cmStepB, cmLoad32, cmStep64, cmStep32, cmGrpHere,
    arisca_check_aig_body]
  apply wp_call_of_spec
  refine hParseArt (cx, art, artLen, ()) _ _ _ ⟨s1, g, aig, olit, artBytes, R,
    hs1wPos, hs1wFit, hs1top, hs1tlen, hs1aig, hs1ol,
    hAig, hMg, hs1M, hs1I, hs1A, hs1O, hs1rsn, hs1rspt, hs1rscap, hs1rspcap,
    hartLen, hartFit, hm1, fun okP m2 hP => ?_⟩
  rcases hP with ⟨rfl, s', hs'w, hs'wl, hm2⟩ |
    ⟨rfl, s2, bindArr, ruleOff, ruleN, partnerArr, flippedArr, inNetArr, outRefArr,
      stkN, stkP, memoN, memoV, dense, gsy, gcl, gch,
      hs2w, hs2wl, hs2art, hs2nw, hs2pos, hs2pos_nw, hs2M, hs2I, hs2A, hs2O,
      hs2nn, hs2spec_w, hs2spec, hs2rsn, hs2rspt, hs2rscap, hs2rspcap, hs2ptop, hs2tn, hs2qn,
      hs2pc, hs2tc, hs2cnr, hs2top, hs2tlen, hs2tg, hs2masks, hBind2,
      lbd, lro, lrn, lpa, lfl, lin, lou, lsn, lsp, lmn, lmv, ldn, lgy, lgl, lgh,
      hfl0, hRep2, hm2⟩
  · refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
    exact FC.Head.head_wp_ret rfl (hQ false m2 (fun h => by cases h) ⟨s', by framecalc using hm2⟩)
  · refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
    let Rsetup : Mem 64 → Prop :=
      aigArraysMem s2 aig olit ⋆
      netTablesMem s2 bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
      gateScratchMem s2 stkN stkP memoN memoV dense gsy gcl gch ⋆
      bytes s2.art artBytes ⋆ R
    have hm2_setup : (arCtxMem cx s2 ⋆
        region (s2.w + BitVec.ofNat 64 s2.top.toNat) (s2.top.toNat - s2.top.toNat) ⋆
        region (s2.w + s2.top) (s2.wlen.toNat - s2.top.toNat) ⋆ Rsetup) m2 := by
      dsimp only [Rsetup]; rw [hs2art]; framecalc using hm2
    apply wp_call_of_spec
    refine hSetupDyn (cx, ()) _ _ _ ⟨s2, s2.top.toNat, Rsetup,
      by rw [hs2w]; exact hs1wPos, by rw [hs2w, hs2wl]; exact hs1wFit,
      le_refl _, hs2tlen,
      hs2rsn, hs2rspt, hs2ptop.trans hs1ptop, hs2tn.trans hs1tn,
      hs2qn.trans hs1qn, hs2pc.trans hs1pc, hs2tc.trans hs1tc, hs2cnr.trans hs1cnr,
      hm2_setup, fun okD m3 hD => ?_⟩
    rcases hD with ⟨rfl, s', hs'w, hs'wl, hm3⟩ |
      ⟨rfl, s3, rsM, rsL, rsH, rsPool, tm0, tm1, ts0, tl0, th0, ts1, tl1, th1,
        pool0, pool1, qm, qs, ql, qh, ix, ix2, bx, vqOff, vq, vqSkip,
        rm, rl, rh, rm2, rl2, rh2, rpool,
        hcap_lo, hcap_hi, hpcap, hrscap, htcap, hrcap, hrspcap, hrpcap,
        hs3tlen, hs3dg, hs3_eq,
        lrm, lrl, lrh, lrp, ltm0, ltm1, lts0, ltl0, lth0, lts1, ltl1, lth1,
        lp0, lp1, lqm, lqs, lql, lqh, lix, lix2, lbx, lvqo, lvq, lvqs,
        lrm_, lrl_, lrh_, lrm2, lrl2, lrh2, lrp_, hm3⟩
    · refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
      have hm3_col : (aigArraysMem s2 aig olit ⋆
          netTablesMem s2 bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
          gateScratchMem s2 stkN stkP memoN memoV dense gsy gcl gch ⋆
          region (s2.w + BitVec.ofNat 64 s2.top.toNat) (s2.wlen.toNat - s2.top.toNat) ⋆
          (arCtxMem cx s' ⋆ bytes s2.art artBytes ⋆ R)) m3 := by
        dsimp only [Rsetup] at hm3; framecalc using hm3
      have hm3_t := tables_collapse_avail hs2tg
        (hs2top ▸ tablesEndTop_ge776 _ _ _ _ _) hs2tlen
        (by rw [hs2w, hs2wl]; exact hs1wFit)
        hAig.aig_len hAig.olit_len lbd lro lrn lpa lfl lin lou
        lsn lsp lmn lmv ldn lgy lgl lgh hm3_col
      rw [hs2w, hs2wl, hs2art] at hm3_t
      exact FC.Head.head_wp_ret rfl
        (hQ false m3 (fun h => by cases h) ⟨s', by framecalc using hm3_t⟩)
    · refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
      have hs3w : s3.w = s1.w := by rw [hs3_eq, hs2w]
      have hs3wl : s3.wlen = s1.wlen := by rw [hs3_eq, hs2wl]
      have hs3_no : s3.n_out = s2.n_out := by rw [hs3_eq]
      have hs3_spec : s3.spec = s2.spec := by rw [hs3_eq]
      have hs3_art : s3.art = art := by rw [hs3_eq, hs2art]
      have htop0_le : s2.top.toNat ≤ s3.top.toNat := by
        rw [hs3dg.top_eq, hs2top]
        refine le_trans (align8_ge _) ?_
        dsimp only [dynEndTop]; simp only [Nat.add_assoc]; exact Nat.le_add_right _ _
      have hM3 : s3.M.toNat = g.M := by rw [show s3.M = s2.M by rw [hs3_eq], hs2M, hs1M]
      have hI3 : s3.I.toNat = g.I := by rw [show s3.I = s2.I by rw [hs3_eq], hs2I, hs1I]
      have hA3 : s3.A.toNat = g.ands.length := by rw [show s3.A = s2.A by rw [hs3_eq], hs2A, hs1A]
      have hO3 : s3.O.toNat = g.outs.length := by rw [show s3.O = s2.O by rw [hs3_eq], hs2O, hs1O]
      have hnw3 : 4 * s3.nw.toNat = artBytes.length := by
        rw [show s3.nw = s2.nw by rw [hs3_eq], hs2nw]
      have hnn3 : s3.n_nets.toNat ≤ 0x3FFFFFFF := by
        rw [show s3.n_nets = s2.n_nets by rw [hs3_eq]]; exact hs2nn
      have hspec3 : s3.spec = 0#32 ∨ s3.spec = 1#32 ∨ s3.spec = 2#32 := by
        rw [hs3_spec]; exact hs2spec
      have hspec_w3 : s3.spec = BitVec.ofNat 32 (wordAt artBytes 2) := by
        rw [hs3_spec]; exact hs2spec_w
      have htg3 : TablesGeom s3 (g.I + 1 + g.ands.length) g.outs.length
          s3.n_nets.toNat s3.n_in.toNat s3.n_out.toNat s2.top.toNat := by
        rw [show s3.n_nets = s2.n_nets by rw [hs3_eq],
            show s3.n_in = s2.n_in by rw [hs3_eq], hs3_no]
        refine tgeom_rw (s := s3) hs2tg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          rw [hs3_eq]
      have hmasks3 : MasksOk s3.modW s3.mlo s3.mhi := by
        rw [show s3.modW = s2.modW by simp only [ArCtxState.modW, hs3_spec, hs3_no],
            show s3.mlo = s2.mlo by rw [hs3_eq], show s3.mhi = s2.mhi by rw [hs3_eq]]
        exact hs2masks
      let hb : CmBase s3 g s2.top.toNat [] artBytes :=
        { w_pos := by rw [hs3w]; exact hs1wPos,
          w_fit := by rw [hs3w, hs3wl]; exact hs1wFit,
          top0_ge := hs2top ▸ tablesEndTop_ge776 _ _ _ _ _,
          top0_le_top := htop0_le,
          top_le_wlen := hs3tlen, cap_lo := hcap_lo, cap_hi := hcap_hi, pcap_eq := hpcap,
          rs_cap_eq := hrscap, tcap_eq := htcap, rcap_eq := hrcap,
          rs_pcap_eq := hrspcap, rpcap_eq := hrpcap, g_M_le := hMg,
          s_M := hM3, s_I := hI3, s_A := hA3, s_O := hO3,
          art_fit := by rw [hs3_art]; exact hartFit,
          nw4 := hnw3, nnets_bd := hnn3, spec_bd := hspec3, spec_word := hspec_w3,
          tgeom := htg3, dgeom := hs3dg, masks := hmasks3 }
      let t0 : CmTabArrs :=
        { aig, olit, bindArr, ruleOff, ruleN, partnerArr, flippedArr,
          inNetArr, outRefArr, stkN, stkP, memoN, memoV, dense, gsy, gcl, gch }
      let d0 : CmDynArrs :=
        { rsM, rsL, rsH, rsPool, tm0, tm1, ts0, tl0, th0, ts1, tl1, th1, pool0, pool1,
          qm, qs, ql, qh, ix, ix2, bx, vqOff, vq, vqSkip,
          rm, rl, rh, rm2, rl2, rh2, rpool }
      have htLen : t0.LenOk g s3 :=
        ⟨hAig.aig_len, hAig.olit_len,
         by rw [show s3.n_nets = s2.n_nets by rw [hs3_eq]]; exact lbd,
         by rw [show s3.n_nets = s2.n_nets by rw [hs3_eq]]; exact lro,
         by rw [show s3.n_nets = s2.n_nets by rw [hs3_eq]]; exact lrn,
         by rw [show s3.n_nets = s2.n_nets by rw [hs3_eq]]; exact lpa,
         by rw [show s3.n_nets = s2.n_nets by rw [hs3_eq]]; exact lfl,
         by rw [show s3.n_in = s2.n_in by rw [hs3_eq]]; exact lin,
         by rw [show s3.n_out = s2.n_out by rw [hs3_eq]]; exact lou,
         lsn, lsp, lmn, lmv, ldn, lgy, lgl, lgh⟩
      have hdLen : d0.LenOk s3.qcap.toNat :=
        ⟨lrm, lrl, lrh, hpcap ▸ lrp, ltm0, ltm1, lts0, ltl0, lth0, lts1, ltl1, lth1,
         hpcap ▸ lp0, hpcap ▸ lp1, lqm, lqs, lql, lqh, lix, lix2, lbx, lvqo, hpcap ▸ lvq, lvqs,
         lrm_, lrl_, lrh_, lrm2, lrl2, lrh2, hpcap ▸ lrp_⟩
      have hBind3 : BindRep s3 g t0.bindArr t0.inNetArr t0.outRefArr :=
        bindRep_rw hBind2 (by rw [hs3_eq]) (by rw [hs3_eq]) (by rw [hs3_eq]) (by rw [hs3_eq])
      have hrsn3 : s3.rs_n = 0#32 := by rw [hs3_eq]; exact hs2rsn
      have hrsn3_n : s3.rs_n.toNat = 0 := by rw [hrsn3]; rfl
      have hm3_ar : (arCtxMem cx s3 ⋆ bytes s3.art artBytes ⋆
          cmArenaMem s3 s3 s2.top.toNat t0 d0 ⋆ bytes 0#64 [] ⋆ R) m3 := by
        have haig_eq : aigArraysMem s3 aig olit = aigArraysMem s2 aig olit := by
          (conv => lhs; rw [hs3_eq]); rfl
        have hnet_eq : netTablesMem s3 bindArr ruleOff ruleN partnerArr flippedArr
            inNetArr outRefArr = netTablesMem s2 bindArr ruleOff ruleN partnerArr flippedArr
            inNetArr outRefArr := by
          (conv => lhs; rw [hs3_eq]); rfl
        have hgs_eq : gateScratchMem s3 stkN stkP memoN memoV dense gsy gcl gch =
            gateScratchMem s2 stkN stkP memoN memoV dense gsy gcl gch := by
          (conv => lhs; rw [hs3_eq]); rfl
        dsimp only [cmArenaMem, t0, d0, Rsetup] at hm3 ⊢
        rw [haig_eq, hnet_eq, hgs_eq, show s3.art = s2.art by rw [hs3_eq]]
        rw [show s2.w = s3.w by rw [hs3_eq]] at hm3
        framecalc using hm3
      have hFail' : ∀ (s' : ArCtxState) (m' : Mem 64),
          (arCtxMem cx s' ⋆ region (s3.w + 776#64) (s3.wlen.toNat - 776) ⋆
            bytes 0#64 [] ⋆ bytes s3.art artBytes ⋆ R) m' → Q (false, ⟨⟩) m' := by
        intro s' m' hm'
        rw [hs3w, hs3wl, hs3_art] at hm'
        exact hQ false m' (fun h => by cases h) ⟨s', by framecalc using hm'⟩
      have hTrue' : ∀ (s' : ArCtxState) (m' : Mem 64),
          ariscaCircuitProp s3.spec g →
          (arCtxMem cx s' ⋆ region (s3.w + 776#64) (s3.wlen.toNat - 776) ⋆
            bytes 0#64 [] ⋆ bytes s3.art artBytes ⋆ R) m' → Q (true, ⟨⟩) m' := by
        intro s' m' hprop hm'
        rw [hs3w, hs3wl, hs3_art] at hm'
        rw [hspec_w3] at hprop
        exact hQ true m' (fun _ => hprop) ⟨s', by framecalc using hm'⟩
      have hGates : wp Γ Q X (cmGatesExpr cx 0#64 0#64 art artLen) m3 :=
        main_gates_loop_wp Γ hGate hb htLen hdLen hAig hBind3
          (by rw [show s3.pos = s2.pos by rw [hs3_eq], show s3.nw = s2.nw by rw [hs3_eq]]
              exact hs2pos_nw)
          (by rw [hrsn3_n]; exact Nat.zero_le _)
          (by rw [show s3.rs_ptop = s2.rs_ptop by rw [hs3_eq], hs2rspt]; exact Nat.zero_le _)
          (by rw [hrsn3_n, monoTotalWords_zero]; exact Nat.zero_le _)
          (fun _ hi => by rw [hrsn3_n] at hi; omega)
          (fun _ hi => by rw [hrsn3_n] at hi; omega)
          (fun _ hi => by rw [hrsn3_n] at hi; omega)
          (fun ρ => by
            obtain ⟨hp2, hr2⟩ := hRep2 (cSig g ρ bindArr)
            have hnn_eq : s3.n_nets = s2.n_nets := by rw [hs3_eq]
            refine ⟨by rw [hnn_eq]; exact hp2, ?_⟩
            dsimp only [RulesRep, t0, d0] at hr2 ⊢
            refine ⟨by rw [hnn_eq]; exact Nat.le_of_eq lro.symm,
              by rw [hnn_eq]; exact Nat.le_of_eq lrn.symm,
              by rw [hrsn3_n]; exact Nat.zero_le _,
              by rw [show s3.rs_ptop = 0#64 by rw [hs3_eq, hs2rspt]]; exact Nat.zero_le _,
              by rw [hrscap]; exact Nat.le_of_eq lrm.symm,
              by rw [hrscap]; exact Nat.le_of_eq lrl.symm,
              by rw [hrscap]; exact Nat.le_of_eq lrh.symm,
              by rw [hrspcap]; exact Nat.le_of_eq lrp.symm,
              fun _ hi => by rw [hrsn3_n] at hi; omega,
              fun v hv hne => ?_⟩
            rw [hnn_eq] at hv
            obtain ⟨hoff0, hev0⟩ := hr2.2.2.2.2.2.2.2.2.2 v hv hne
            rw [show s2.rs_n = 0#32 from hs2rsn,
              show (0#32 : BitVec 32).toNat = 0 from rfl] at hoff0
            have hcnt0 : (ruleN.getD v 0#32).toNat = 0 := by omega
            refine ⟨by rw [hrsn3_n]; omega, ?_⟩
            simp only [hcnt0, polyEvalRange, List.range_zero, List.foldl_nil] at hev0 ⊢
            rwa [show s3.modW = s2.modW by simp only [ArCtxState.modW, hs3_spec, hs3_no]])
          hm3_ar hFail' (fun sG tG dG mG htLenG hdLenG hsG_eq hposG hrsnG hrsptG hTotG hSyG hOkG
            hSortG hRepG haigG holG hbdG hflG hinG houtG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ _ _ hmG => by
            have hpcG : sG.pc.toNat < 2 := by
              rw [show sG.pc = s3.pc by rw [hsG_eq], show s3.pc = s2.pc by rw [hs3_eq],
                  hs2pc.trans hs1pc]; decide
            have htcG : sG.tc.toNat < 2 := by
              rw [show sG.tc = s3.tc by rw [hsG_eq], show s3.tc = s2.tc by rw [hs3_eq],
                  hs2tc.trans hs1tc]; decide
            have hBindG : BindRep s3 g tG.bindArr tG.inNetArr tG.outRefArr := by
              rw [hbdG, hinG, houtG]; exact hBind3
            refine main_cones_loop_wp Γ hCone hb htLenG hdLenG hsG_eq hpcG htcG
              hposG hrsnG hrsptG hTotG hSyG hOkG hSortG
              (fun ρ => by rw [← hbdG] at hRepG; exact hRepG ρ)
              hmG hFail' (fun sC tC dC mC htLenC hdLenC hsC_eq hixC hpcC htcC hposC hrsnC hrsptC
                hTotC hSyC hOkC hSortC hRepC haigC holC hbdC hpaC hflC hinC houtC _ _ _ _ _ _ _
                hmC => by
                have hBindC : BindRep s3 g tC.bindArr tC.inNetArr tC.outRefArr := by
                  rw [hbdC, hinC, houtC]; exact hBindG
                have holEqC :
                    ∀ j < g.outs.length, (tC.olit.getD j 0#32).toNat = g.outs.getD j 0 := by
                  rw [holC, holG]; exact hAig.olit_eq
                refine main_sp0_phase Γ hBuildSp0 hNW hBuildR hApply hCneg hb htLenC hdLenC holEqC
                  hBindC hsG_eq hsC_eq hixC hpcC htcC hposC hrsnC hrsptC hTotC hSyC hOkC hSortC
                  (fun ρ => by rw [← hbdC] at hRepC; exact hRepC ρ)
                  hmC hFail' hTrue'))
      sym =>
        fsteps_nogrp
        ftactic =>
          unfold cmGatesExpr at hGates
          dsimp only [cmAig1, cmJnzF, cmStepB, cmLoad32, cmStep64, cmStep32, cmGrpHere,
            arisca_check_aig_body] at hGates
          exact hGates

end LeanQbe.T.Examples.Arisca.Proofs.Driver
