/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proofs.Driver.D2MainBase
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_next_word
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cneg
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_build_R
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_apply
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Arisca.Proofs.Driver.Driver0Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Driver.D2MainHelpers
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Driver
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic

/-!
# Top-Level `n_main` Loop of `ar_check_main` (`Arisca.Proofs.Driver.D2MainLoop`)

WP proof for the `n_main` replay/flip loop and final `pos == nw` / `tn == 0` checks of
`ar_check_main` (`main_main_loop_wp`).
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
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Poly

private theorem main_even_buildR_call (Γ : LeanQbe.T.Env)
    (hBuildR : ∀ xs m Q X, arBuildRSpec xs m Q X →
      Γ "ar_build_R" [i64, i32] [.bool] xs m Q X)
    (hApply : ∀ xs m Q X, arApplySpec xs m Q X → Γ "ar_apply" [i64, i32] [.bool] xs m Q X)
    {cx aig : Val i64} {v : BitVec 32} {Q : Post [.bool]} {X : XPost} {J : Cont []}
    {s0 s1 s2 s1' : ArCtxState} {g : Aig} {top0 : Nat} {aigBytes artBytes : List UInt8}
    {t : CmTabArrs} {flL : List (BitVec 8)} {d0 dL : CmDynArrs}
    {Rbr R : Mem 64 → Prop} {m1' : Mem 64}
    (hb : CmBase s0 g top0 aigBytes artBytes)
    (htLen : t.LenOk g s0) (hdL : dL.LenOk s0.qcap.toNat) (lfl : flL.length = t.flippedArr.length)
    (hrsm_eq : dL.rsM = d0.rsM) (hrsl_eq : dL.rsL = d0.rsL)
    (hrsh_eq : dL.rsH = d0.rsH) (hrsp_eq : dL.rsPool = d0.rsPool)
    (hs1_eq : s1 = { s0 with
      pos := s1.pos, rs_n := s1.rs_n, rs_ptop := s1.rs_ptop,
      g_lmask := s1.g_lmask, g_tin := s1.g_tin, g_tto := s1.g_tto,
      g_outs := s1.g_outs, g_innet := s1.g_innet, g_inneg := s1.g_inneg,
      g_lnode := s1.g_lnode, g_vs := s1.g_vs })
    (hs1'_s1 : s1' = { s1 with
      pos := s1'.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
      tc := s1'.tc, tn := s1'.tn, pc := s1'.pc, ptop := s1'.ptop, qn := s1'.qn,
      ix := s1'.ix, ix2 := s1'.ix2, cur_rm := s1'.cur_rm, cur_rl := s1'.cur_rl,
      cur_rh := s1'.cur_rh, cur_rp := s1'.cur_rp, cur_nr := s1'.cur_nr })
    (hixSw1' : (s1'.ix = s0.ix ∧ s1'.ix2 = s0.ix2) ∨ (s1'.ix = s0.ix2 ∧ s1'.ix2 = s0.ix))
    (hpcL : s1'.pc.toNat < 2) (htcL : s1'.tc.toNat < 2)
    (htnL : s1'.tn.toNat ≤ s0.tcap.toNat) (hptL : s1'.ptop.toNat ≤ s0.pcap.toNat)
    (_hs1'_pos : s1'.pos.toNat ≤ s0.nw.toNat)
    (hv_lt : v.toNat < s0.n_nets.toNat) (hs2_nn : s2.n_nets = s0.n_nets)
    (hv_ne : t.ruleN.getD v.toNat 0#32 ≠ cNone32)
    (_hv_fl : (BitVec.setWidth 64 v).toNat < flL.length) (h2v1_lt : 2 * v.toNat + 1 < 2 ^ 32)
    (hSortRs : RulesSorted d0.rsPool d0.rsM s2.rs_n.toNat)
    (hOkRs : ∀ j < s2.rs_n.toNat,
      (d0.rsPool.getD (d0.rsM.getD j 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hTotRs : monoTotalWords d0.rsPool d0.rsM s2.rs_n.toNat ≤ s2.rs_ptop.toNat)
    (hSyRs : SymsBound d0.rsPool d0.rsM s2.rs_n.toNat s0.n_nets.toNat)
    (hRep : ∀ ρ : Nat → Bool, PartnerRep (cSig g ρ t.bindArr) s0.n_nets.toNat t.partnerArr ∧
      RulesRep s0.modW (cSig g ρ t.bindArr) s2 t.ruleOff t.ruleN
        d0.rsM d0.rsL d0.rsH d0.rsPool)
    (hRep1' : ∀ ρ : Nat → Bool,
      RulesRep s0.modW (cSig g ρ t.bindArr) s1' t.ruleOff t.ruleN
        dL.rsM dL.rsL dL.rsH dL.rsPool)
    (hSlL : ∀ j < s1'.tn.toNat,
      MonoSliceOk (if s1'.pc.toNat = 0 then dL.pool0 else dL.pool1)
        ((if s1'.tc.toNat = 0 then dL.tm0 else dL.tm1).getD j 0#32).toNat s1'.ptop.toNat ∧
      ((if s1'.pc.toNat = 0 then dL.pool0 else dL.pool1).getD
        ((if s1'.tc.toNat = 0 then dL.tm0 else dL.tm1).getD j 0#32).toNat 0#32).toNat + 1 <
        2 ^ 32)
    (hSortL : ∀ j < s1'.tn.toNat,
      MonoSorted (if s1'.pc.toNat = 0 then dL.pool0 else dL.pool1)
        ((if s1'.tc.toNat = 0 then dL.tm0 else dL.tm1).getD j 0#32).toNat)
    (hSigL : SigOk (if s1'.pc.toNat = 0 then dL.pool0 else dL.pool1)
      (if s1'.tc.toNat = 0 then dL.tm0 else dL.tm1)
      (if s1'.tc.toNat = 0 then dL.ts0 else dL.ts1) s1'.tn.toNat)
    (hTotL : monoTotalWords (if s1'.pc.toNat = 0 then dL.pool0 else dL.pool1)
      (if s1'.tc.toNat = 0 then dL.tm0 else dL.tm1) s1'.tn.toNat ≤ s1'.ptop.toNat)
    (hEvL : ∀ ρ : Nat → Bool,
      polyEval s0.modW (cSig g ρ t.bindArr)
          (if s1'.pc.toNat = 0 then dL.pool0 else dL.pool1)
          (if s1'.tc.toNat = 0 then dL.tm0 else dL.tm1)
          (if s1'.tc.toNat = 0 then dL.tl0 else dL.tl1)
          (if s1'.tc.toNat = 0 then dL.th0 else dL.th1) s1'.tn.toNat =
        sp0TargetEval s0.spec s0.modW g ρ)
    (hRbr : Rbr =
      (aigArraysMem s1' t.aig t.olit ⋆ arrayPad i32 s1'.bind t.bindArr ⋆
       u32PadTail s1'.rule_off t.ruleOff.length ⋆ u32PadTail s1'.rule_n t.ruleN.length ⋆
       arrayPad i32 s1'.partner t.partnerArr ⋆ u8PadTail s1'.flipped flL.length ⋆
       arrayPad i32 s1'.in_net t.inNetArr ⋆ arrayPad i32 s1'.out_ref t.outRefArr ⋆
       gateScratchMem s1' t.stkN t.stkP t.memoN t.memoV t.dense t.gsy t.gcl t.gch ⋆
       region (s0.w + BitVec.ofNat 64 top0) (align8 top0 - top0) ⋆
       tMem s1' dL.tm0 dL.tm1 dL.ts0 dL.tl0 dL.th0 dL.ts1 dL.tl1 dL.th1 dL.pool0 dL.pool1 ⋆
       arrayPad i32 s1'.qm dL.qm ⋆ array64 s1'.qs dL.qs ⋆ array64 s1'.ql dL.ql ⋆
       array64 s1'.qh dL.qh ⋆ u32PadTail s1'.ix dL.ix.length ⋆
       u32PadTail s1'.ix2 dL.ix2.length ⋆ arrayPad i32 s1'.bx dL.bx ⋆
       arrayPad i32 s1'.vq_off dL.vqOff ⋆ arrayPad i32 s1'.vq dL.vq ⋆
       arrayPad i8 s1'.vq_skip dL.vqSkip ⋆
       region (s1'.w + s1'.top) (s1'.wlen.toNat - s1'.top.toNat) ⋆
       bytes s0.art artBytes ⋆ bytes aig aigBytes ⋆ R))
    (hm_br : (arCtxMem cx s1' ⋆ array (t := i32) s1'.rule_off t.ruleOff ⋆
      array (t := i32) s1'.rule_n t.ruleN ⋆ array (t := i8) s1'.flipped flL ⋆
      rsMem s1' dL.rsM dL.rsL dL.rsH dL.rsPool ⋆
      rMem s1' dL.rm dL.rl dL.rh dL.rm2 dL.rl2 dL.rh2 dL.rpool ⋆
      array (t := i32) s1'.ix dL.ix ⋆ array (t := i32) s1'.ix2 dL.ix2 ⋆ Rbr) m1')
    (hFail : ∀ (s' : ArCtxState) (m' : Mem 64),
      (arCtxMem cx s' ⋆ region (s0.w + 776#64) (s0.wlen.toNat - 776) ⋆
        bytes aig aigBytes ⋆ bytes s0.art artBytes ⋆ R) m' → Q (false, ⟨⟩) m')
    (hkJ : ∀ (sB : ArCtxState) (dB : CmDynArrs) (mB : Mem 64),
      dB.LenOk s0.qcap.toNat →
      dB.rsM = d0.rsM → dB.rsL = d0.rsL → dB.rsH = d0.rsH → dB.rsPool = d0.rsPool →
      sB = { s1 with
        pos := sB.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
        tc := sB.tc, tn := sB.tn, pc := sB.pc, ptop := sB.ptop, qn := sB.qn,
        ix := sB.ix, ix2 := sB.ix2, cur_rm := sB.cur_rm, cur_rl := sB.cur_rl,
        cur_rh := sB.cur_rh, cur_rp := sB.cur_rp, cur_nr := sB.cur_nr } →
      ((sB.ix = s0.ix ∧ sB.ix2 = s0.ix2) ∨ (sB.ix = s0.ix2 ∧ sB.ix2 = s0.ix)) →
      sB.pc.toNat < 2 → sB.tc.toNat < 2 →
      sB.tn.toNat ≤ s0.tcap.toNat → sB.ptop.toNat ≤ s0.pcap.toNat → sB.pos = s1'.pos →
      (∀ j < sB.tn.toNat,
        MonoSliceOk (if sB.pc.toNat = 0 then dB.pool0 else dB.pool1)
          ((if sB.tc.toNat = 0 then dB.tm0 else dB.tm1).getD j 0#32).toNat sB.ptop.toNat ∧
        ((if sB.pc.toNat = 0 then dB.pool0 else dB.pool1).getD
          ((if sB.tc.toNat = 0 then dB.tm0 else dB.tm1).getD j 0#32).toNat 0#32).toNat + 1 <
          2 ^ 32) →
      (∀ j < sB.tn.toNat,
        MonoSorted (if sB.pc.toNat = 0 then dB.pool0 else dB.pool1)
          ((if sB.tc.toNat = 0 then dB.tm0 else dB.tm1).getD j 0#32).toNat) →
      SigOk (if sB.pc.toNat = 0 then dB.pool0 else dB.pool1)
        (if sB.tc.toNat = 0 then dB.tm0 else dB.tm1)
        (if sB.tc.toNat = 0 then dB.ts0 else dB.ts1) sB.tn.toNat →
      monoTotalWords (if sB.pc.toNat = 0 then dB.pool0 else dB.pool1)
        (if sB.tc.toNat = 0 then dB.tm0 else dB.tm1) sB.tn.toNat ≤ sB.ptop.toNat →
      (∀ ρ : Nat → Bool,
        polyEval s0.modW (cSig g ρ t.bindArr)
            (if sB.pc.toNat = 0 then dB.pool0 else dB.pool1)
            (if sB.tc.toNat = 0 then dB.tm0 else dB.tm1)
            (if sB.tc.toNat = 0 then dB.tl0 else dB.tl1)
            (if sB.tc.toNat = 0 then dB.th0 else dB.th1) sB.tn.toNat =
          sp0TargetEval s0.spec s0.modW g ρ) →
      (arCtxMem cx sB ⋆ bytes s0.art artBytes ⋆
        cmArenaMem sB s0 top0 { t with flippedArr := flL } dB ⋆ bytes aig aigBytes ⋆ R) mB →
      wp Γ Q X (Expr.jump J ()) mB) :
    let kOk := @Expr.group Val Cont [.bool] [[i32]]
      (fun _Js =>
        Blocks.cons
          (fun p =>
            @Expr.call Val Cont [.bool] "ar_apply" [i64, i32] [.bool]
              (Arg.var cx, Arg.var p.fst, ())
              (fun p => Expr.jnz (Arg.var p.fst) (Expr.jump J ()) (Expr.ret (Arg.imm false, ())))
              .auto)
          Blocks.nil)
      fun Js =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var cx, Arg.imm 136, ()) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var ld, Arg.var p.fst, ()) } fun p =>
              Expr.load i8 (Arg.var p.fst) fun ld =>
                Expr.let_
                  { sig := [i32], code := OpCode.trunc 32 8,
                    args := (Arg.imm 0, ()) } fun p =>
                  Expr.let_
                    { sig := [i8], code := OpCode.zext 8 32,
                      args := (Arg.var ld, ()) } fun p_1 =>
                    Expr.let_
                      { sig := [i8], code := OpCode.zext 8 32,
                        args := (Arg.var p.fst, ()) } fun p =>
                      Expr.let_
                        { sig := [i32, i32],
                          code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                          args := (Arg.var p_1.fst, Arg.var p.fst, ()) } fun p =>
                        Expr.jnz (Arg.var p.fst)
                          (Expr.let_
                            { sig := [i32, i32], code := OpCode.mul i32,
                              args := (Arg.imm 2, Arg.var v, ()) } fun p =>
                            Expr.let_
                              { sig := [i32, i32], code := OpCode.add i32,
                                args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                              Expr.jump Js.fst (Arg.var p.fst, ()))
                          (Expr.let_
                            { sig := [i32, i32], code := OpCode.mul i32,
                              args := (Arg.imm 2, Arg.var v, ()) } fun p =>
                            Expr.jump Js.fst (Arg.var p.fst, ()))
    wp Γ Q X (@Expr.call Val Cont [.bool] "ar_build_R" [i64, i32] [.bool]
      (Arg.var cx, Arg.var v, ())
      (fun p => Expr.jnz (Arg.var p.fst) kOk (Expr.ret (Arg.imm false, ()))) .auto) m1' := by
  have hqcap32 : s0.qcap.toNat + 16 < 2 ^ 32 := by have := hb.cap_hi; omega
  have hpcap32 : s0.pcap.toNat < 2 ^ 32 := by rw [hb.pcap_eq]; have := hb.cap_hi; omega
  have hrcap30 : s0.rs_cap.toNat < 2 ^ 30 := by rw [hb.rs_cap_eq]; have := hb.cap_hi; omega
  have hrpcap32 : s0.rs_pcap.toNat < 2 ^ 32 := by
    rw [hb.rs_pcap_eq, hb.pcap_eq]; have := hb.cap_hi; omega
  apply wp_call_of_spec
  refine hBuildR _ _ _ _ ⟨s1', t.ruleOff, t.ruleN, dL.rsM, dL.rsL, dL.rsH, dL.rsPool,
    flL, dL.rm, dL.rl, dL.rh, dL.rm2, dL.rl2, dL.rh2, dL.rpool, dL.ix, dL.ix2,
    fun σ => ∃ ρ : Nat → Bool, σ = cSig g ρ t.bindArr, Rbr,
    by rw [show s1'.n_nets = s0.n_nets by rw [hs1'_s1, hs1_eq]]; exact hv_lt, hv_ne,
    by rw [show s1'.n_nets = s0.n_nets by rw [hs1'_s1, hs1_eq]]; exact hb.nnets_bd,
    by rw [show s1'.n_nets = s0.n_nets by rw [hs1'_s1, hs1_eq], lfl]
       have := htLen.2.2.2.2.2.2.1; omega,
    by rw [show s1'.qcap = s0.qcap by rw [hs1'_s1, hs1_eq]]; exact hb.cap_lo,
    by rw [show s1'.qcap = s0.qcap by rw [hs1'_s1, hs1_eq]]; exact hqcap32,
    by rw [show s1'.rcap = s0.rcap by rw [hs1'_s1, hs1_eq],
           show s1'.qcap = s0.qcap by rw [hs1'_s1, hs1_eq], hb.rcap_eq]
       exact Nat.le_refl _,
    by rw [show s1'.rpcap = s0.rpcap by rw [hs1'_s1, hs1_eq], hb.rpcap_eq]
       exact hpcap32,
    by rw [show s1'.rs_cap = s0.rs_cap by rw [hs1'_s1, hs1_eq]]; exact hrcap30,
    by rw [show s1'.rs_pcap = s0.rs_pcap by rw [hs1'_s1, hs1_eq]]; exact hrpcap32,
    by rw [show s1'.rcap = s0.rcap by rw [hs1'_s1, hs1_eq], hb.rcap_eq, CmDynArrs.len_rm hdL]
       exact Nat.le_refl _,
    by rw [show s1'.rcap = s0.rcap by rw [hs1'_s1, hs1_eq], hb.rcap_eq, CmDynArrs.len_rl hdL]
       exact Nat.le_refl _,
    by rw [show s1'.rcap = s0.rcap by rw [hs1'_s1, hs1_eq], hb.rcap_eq, CmDynArrs.len_rh hdL]
       exact Nat.le_refl _,
    by rw [show s1'.rcap = s0.rcap by rw [hs1'_s1, hs1_eq], hb.rcap_eq, CmDynArrs.len_rm2 hdL]
       exact Nat.le_refl _,
    by rw [show s1'.rcap = s0.rcap by rw [hs1'_s1, hs1_eq], hb.rcap_eq, CmDynArrs.len_rl2 hdL]
       exact Nat.le_refl _,
    by rw [show s1'.rcap = s0.rcap by rw [hs1'_s1, hs1_eq], hb.rcap_eq, CmDynArrs.len_rh2 hdL]
       exact Nat.le_refl _,
    by rw [show s1'.rpcap = s0.rpcap by rw [hs1'_s1, hs1_eq], hb.rpcap_eq, hb.pcap_eq,
           CmDynArrs.len_rpool hdL]
       exact Nat.le_refl _,
    by rw [show s1'.qcap = s0.qcap by rw [hs1'_s1, hs1_eq], CmDynArrs.len_ix hdL]
       exact Nat.le_refl _,
    by rw [show s1'.qcap = s0.qcap by rw [hs1'_s1, hs1_eq], CmDynArrs.len_ix2 hdL]
       exact Nat.le_refl _,
    by rw [CmDynArrs.len_ix hdL, CmDynArrs.len_ix2 hdL],
    by rw [show s1'.modW = s0.modW by
             simp only [ArCtxState.modW, show s1'.spec = s0.spec by rw [hs1'_s1, hs1_eq],
               show s1'.n_out = s0.n_out by rw [hs1'_s1, hs1_eq]],
           show s1'.mlo = s0.mlo by rw [hs1'_s1, hs1_eq],
           show s1'.mhi = s0.mhi by rw [hs1'_s1, hs1_eq]]; exact hb.masks,
    ⟨cSig g (fun _ => false) t.bindArr, fun _ => false, rfl⟩,
    fun σ ⟨ρ, hρ⟩ => by
      subst hρ
      rw [show s1'.n_nets = s0.n_nets by rw [hs1'_s1, hs1_eq],
          show s1'.modW = s0.modW by
            simp only [ArCtxState.modW, show s1'.spec = s0.spec by rw [hs1'_s1, hs1_eq],
              show s1'.n_out = s0.n_out by rw [hs1'_s1, hs1_eq]]]
      exact ⟨fun w _ => cSig_odd g ρ t.bindArr w, hRep1' ρ⟩,
    by rw [hrsm_eq, hrsp_eq, show s1'.rs_n = s2.rs_n by rw [hs1'_s1]]; exact hSortRs,
    by rw [hrsm_eq, hrsp_eq, show s1'.rs_n = s2.rs_n by rw [hs1'_s1]]; exact hOkRs,
    by rw [hrsm_eq, hrsp_eq, show s1'.rs_n = s2.rs_n by rw [hs1'_s1],
           show s1'.rs_ptop = s2.rs_ptop by rw [hs1'_s1]]; exact hTotRs,
    by rw [hrsm_eq, hrsp_eq, show s1'.rs_n = s2.rs_n by rw [hs1'_s1],
           show s1'.n_nets = s0.n_nets by rw [hs1'_s1, hs1_eq]]; exact hSyRs,
    hm_br,
    fun okR sR rmR rlR rhR rm2R rl2R rh2R rpoolR ixR ix2R mR
      hsR lrmR lrlR lrhR lrm2R lrl2R lrh2R lrpR lixR lix2R hokR hmR => ?_⟩
  let dR : CmDynArrs := { dL with
    rm := rmR, rl := rlR, rh := rhR, rm2 := rm2R, rl2 := rl2R, rh2 := rh2R,
    rpool := rpoolR, ix := ixR, ix2 := ix2R }
  have hdLenR := d_LenOk_buildR hdL lrmR lrlR lrhR lrm2R lrl2R lrh2R lrpR lixR lix2R
  have hsR_s1 : sR = { s1 with
      pos := sR.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
      tc := sR.tc, tn := sR.tn, pc := sR.pc, ptop := sR.ptop, qn := sR.qn,
      ix := sR.ix, ix2 := sR.ix2, cur_rm := sR.cur_rm, cur_rl := sR.cur_rl,
      cur_rh := sR.cur_rh, cur_rp := sR.cur_rp, cur_nr := sR.cur_nr } := by
    rw [hsR, hs1'_s1]
  have hixSwR : (sR.ix = s0.ix ∧ sR.ix2 = s0.ix2) ∨ (sR.ix = s0.ix2 ∧ sR.ix2 = s0.ix) := by
    rw [show sR.ix = s1'.ix by rw [hsR], show sR.ix2 = s1'.ix2 by rw [hsR]]; exact hixSw1'
  have hmR_ar := cmArena_buildR_repack (cx := cx) (aig := aig) (s0 := s0) (top0 := top0)
    (aigBytes := aigBytes) (artBytes := artBytes) (tL := { t with flippedArr := flL })
    (dR := dR) (R := R) hsR rfl lixR lix2R
    (by
      have hmR' := hmR
      rw [hRbr] at hmR'
      dsimp only [Arg.val] at hmR'
      dsimp only [dR]
      exact sep_cast hmR' (by ac_rfl))
  cases hokR_v : okR
  · refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
    exact FC.Head.head_wp_ret rfl
      (main_fail_collapse hb htLen hs1_eq lfl hdLenR hsR_s1 hixSwR hmR_ar hFail)
  · refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
    obtain hR_cases := hokR hokR_v
    dsimp only [Arg.val] at hR_cases
    have hsw_v : (BitVec.setWidth 64 v).toNat = v.toNat := by
      have hv32 := v.isLt
      simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)]
    have hv_in : v.toNat < flL.length := by
      rw [lfl]; have := htLen.2.2.2.2.2.2.1; have := hv_lt; omega
    have hv_lt2 : v.toNat < s2.n_nets.toNat := by rw [hs2_nn]; exact hv_lt
    have hrs_tot_bd : monoTotalWords d0.rsPool d0.rsM s2.rs_n.toNat ≤ 4000000000 := by
      have hrspt1' : s1'.rs_ptop.toNat ≤ s1'.rs_pcap.toNat :=
        (hRep1' (fun _ => false)).2.2.2.1
      have hrspt2 : s2.rs_ptop.toNat ≤ s0.rs_pcap.toNat := by
        rw [show s2.rs_ptop = s1'.rs_ptop by rw [hs1'_s1],
            show s0.rs_pcap = s1'.rs_pcap by rw [hs1'_s1, hs1_eq]]
        exact hrspt1'
      rw [hb.rs_pcap_eq, hb.pcap_eq] at hrspt2
      have := hTotRs; have := hb.cap_hi; omega
    refine wp_join_state1 (fun sym : BitVec 32 => sym)
      (fun sym mJ => sym.toNat =
          (if flL.getD v.toNat 0#8 ≠ 0#8 then 2 * v.toNat + 1 else 2 * v.toNat) ∧ mJ = mR)
      (fun _ sym _ ⟨hsym_val, hmJ⟩ => by
        subst hmJ
        exact main_even_apply Γ hApply hb htLen hdLenR lfl hs1_eq hs1'_s1 hsR hixSwR
          hsR_s1 hrsm_eq hrsl_eq hrsh_eq hrsp_eq hv_lt hv_lt2 hv_ne hsym_val
          (by rw [hsR]; exact hpcL) (by rw [hsR]; exact htcL)
          (by rw [hsR]; exact htnL) (by rw [hsR]; exact hptL)
          hSortRs hOkRs hrs_tot_bd hRep hRep1' hrsm_eq hrsl_eq hrsh_eq hrsp_eq
          (by rw [show sR.pc = s1'.pc by rw [hsR], show sR.tc = s1'.tc by rw [hsR],
                  show sR.ptop = s1'.ptop by rw [hsR], show sR.tn = s1'.tn by rw [hsR]]
              dsimp only [dR]; exact hSlL)
          (by rw [show sR.pc = s1'.pc by rw [hsR], show sR.tc = s1'.tc by rw [hsR],
                  show sR.tn = s1'.tn by rw [hsR]]; dsimp only [dR]; exact hSortL)
          (by rw [show sR.pc = s1'.pc by rw [hsR], show sR.tc = s1'.tc by rw [hsR],
                  show sR.tn = s1'.tn by rw [hsR]]; dsimp only [dR]; exact hSigL)
          (by rw [show sR.pc = s1'.pc by rw [hsR], show sR.tc = s1'.tc by rw [hsR],
                  show sR.ptop = s1'.ptop by rw [hsR], show sR.tn = s1'.tn by rw [hsR]]
              dsimp only [dR]; exact hTotL)
          (fun ρ => by
            rw [show sR.pc = s1'.pc by rw [hsR], show sR.tc = s1'.tc by rw [hsR],
                show sR.tn = s1'.tn by rw [hsR]]; dsimp only [dR]; exact hEvL ρ)
          (hR_cases.imp id (fun ⟨h1, h2, h3, h4, _, h5⟩ => ⟨h1, h2, h3, h4, h5⟩))
          hmR_ar hFail hkJ)
      (fun Js hJs => by
        generalize hRf : (array (t := i32) sR.rule_off t.ruleOff ⋆
          array (t := i32) sR.rule_n t.ruleN ⋆ rsMem sR dL.rsM dL.rsL dL.rsH dL.rsPool ⋆
          rMem sR rmR rlR rhR rm2R rl2R rh2R rpoolR ⋆ array (t := i32) sR.ix ixR ⋆
          array (t := i32) sR.ix2 ix2R ⋆ Rbr) = Rf
        have hmR_fl : (arCtxMem cx sR ⋆ array (t := i8) sR.flipped flL ⋆ Rf) mR := by
          rw [← hRf]; dsimp only [Arg.val] at hmR; exact sep_cast hmR (by ac_rfl)
        clear hmR hmR_ar hRf
        have hv_fl64 : (BitVec.setWidth 64 v).toNat < flL.length := by rw [hsw_v]; exact hv_in
        sym =>
          fsteps
          · ftactic =>
              refine ⟨?_, rfl⟩
              have hc' : flL.getD v.toNat 0#8 ≠ 0#8 := by
                simp only [List.getD_eq_getElem?_getD, hsw_v,
                  List.getElem?_eq_getElem hv_in] at *
                c0_grind
              simp only [hc', ↓reduceIte, not_false_eq_true]
              rw [BitVec.toNat_add, BitVec.toNat_mul,
                Nat.mod_eq_of_lt (by simp [BitVec.toNat_ofNat]; omega),
                Nat.mod_eq_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
              rfl
          · ftactic =>
              refine ⟨?_, rfl⟩
              have hc' : ¬ (flL.getD v.toNat 0#8 ≠ 0#8) := by
                simp only [List.getD_eq_getElem?_getD, hsw_v,
                  List.getElem?_eq_getElem hv_in] at *
                c0_grind
              simp only [hc', ↓reduceIte]
              rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
              rfl)

private theorem main_loop_exit_ok {cx : Val i64} {Q : Post [.bool]}
    {s0 s1 sL : ArCtxState} {rsN : BitVec 32} {rsPtop : BitVec 64}
    {g : Aig} {top0 : Nat} {aigBytes artBytes : List UInt8}
    {t : CmTabArrs} {flL : List (BitVec 8)} {dL : CmDynArrs} {R : Mem 64 → Prop} {mL : Mem 64}
    {aig : Val i64}
    (hb : CmBase s0 g top0 aigBytes artBytes)
    (htLen : t.LenOk g s0) (lfl : flL.length = t.flippedArr.length)
    (hdL : dL.LenOk s0.qcap.toNat)
    (hs1_eq : s1 = { s0 with
      pos := s1.pos, rs_n := s1.rs_n, rs_ptop := s1.rs_ptop,
      g_lmask := s1.g_lmask, g_tin := s1.g_tin, g_tto := s1.g_tto,
      g_outs := s1.g_outs, g_innet := s1.g_innet, g_inneg := s1.g_inneg,
      g_lnode := s1.g_lnode, g_vs := s1.g_vs })
    (hsL : sL = { s1 with
      pos := sL.pos, rs_n := rsN, rs_ptop := rsPtop,
      tc := sL.tc, tn := sL.tn, pc := sL.pc, ptop := sL.ptop, qn := sL.qn,
      ix := sL.ix, ix2 := sL.ix2, cur_rm := sL.cur_rm, cur_rl := sL.cur_rl,
      cur_rh := sL.cur_rh, cur_rp := sL.cur_rp, cur_nr := sL.cur_nr })
    (hixSw : (sL.ix = s0.ix ∧ sL.ix2 = s0.ix2) ∨ (sL.ix = s0.ix2 ∧ sL.ix2 = s0.ix))
    (htn0 : sL.tn = 0#32)
    (hEvL : ∀ ρ : Nat → Bool,
      polyEval s0.modW (cSig g ρ t.bindArr)
          (if sL.pc.toNat = 0 then dL.pool0 else dL.pool1)
          (if sL.tc.toNat = 0 then dL.tm0 else dL.tm1)
          (if sL.tc.toNat = 0 then dL.tl0 else dL.tl1)
          (if sL.tc.toNat = 0 then dL.th0 else dL.th1) sL.tn.toNat =
        sp0TargetEval s0.spec s0.modW g ρ)
    (hmL : (arCtxMem cx sL ⋆ bytes s0.art artBytes ⋆
      cmArenaMem sL s0 top0 { t with flippedArr := flL } dL ⋆ bytes aig aigBytes ⋆ R) mL)
    (hTrue : ∀ (s' : ArCtxState) (m' : Mem 64),
      (∀ ρ : Nat → Bool,
        0#(s0.modW) = sp0TargetEval s0.spec s0.modW g ρ) →
      (arCtxMem cx s' ⋆ region (s0.w + 776#64) (s0.wlen.toNat - 776) ⋆
        bytes aig aigBytes ⋆ bytes s0.art artBytes ⋆ R) m' → Q (true, ⟨⟩) m') :
    Q (true, ⟨⟩) mL := by
  have htn0_nat : sL.tn.toNat = 0 := by rw [htn0]; rfl
  have htLenL : ({ t with flippedArr := flL } : CmTabArrs).LenOk g s0 :=
    ⟨htLen.1, htLen.2.1, htLen.2.2.1, htLen.2.2.2.1, htLen.2.2.2.2.1,
     htLen.2.2.2.2.2.1, lfl ▸ htLen.2.2.2.2.2.2.1,
     htLen.2.2.2.2.2.2.2⟩
  have hdGeomL : DynGeom sL top0 s0.qcap.toNat := by
    refine DynGeom.preserve hb.dgeom ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hixSw
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [hsL, hs1_eq]
  have htGeomL := by
    refine tgeom_rw (s := sL) hb.tgeom ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      rw [hsL, hs1_eq]
  have hcol := collapse_dyn_and_tables (t := { t with flippedArr := flL })
    hb htLenL hdL hdGeomL (by rw [hsL, hs1_eq]) (by rw [hsL, hs1_eq])
    (by rw [show sL.top = s0.top by rw [hsL, hs1_eq],
            show sL.wlen = s0.wlen by rw [hsL, hs1_eq]]; exact hb.top_le_wlen)
    htGeomL hmL
  refine hTrue sL mL (fun ρ => ?_) hcol
  have h1 := hEvL ρ; rw [htn0_nat, polyEval_zero] at h1
  exact h1

private c0_subexpr! mainOddSub from Src.Driver.arisca_check_aig_body at
  [to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF,
   to_jnz, jnzT, to_call "ar_setup_dynamic", callSkip 1, jnzT,
   to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF,
   to_call "ar_build_sp0", callSkip 1, jnzT,
   to_group, body 0, to_jnz, jnzT, to_call "ar_next_word", callSkip 1,
   to_jnz, jnzT, to_jnz, jnzF, entry, to_jnz, jnzF,
   letSkip 1, loadSkip 1, letSkip 2]

local elab "subst_set_eqs" : tactic => open Lean Meta Elab Tactic in do
  let mut progress := true
  while progress do
    progress := ← (← getMainGoal).withContext do
      for d in (← getLCtx) do
        if !d.isImplementationDetail then
          if let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? then
            if lhs.isFVar && rhs.isAppOf ``List.set then
              if let some g' ← observing? (Lean.Meta.subst (← getMainGoal) d.fvarId) then
                replaceMainGoal [g']
                return true
      return false

private theorem main_odd_flip_branch (Γ : LeanQbe.T.Env)
    (hApply : ∀ xs m Q X, arApplySpec xs m Q X → Γ "ar_apply" [i64, i32] [.bool] xs m Q X)
    (hCneg : ∀ xs m Q X, arCnegSpec xs m Q X →
      Γ "ar_cneg" [i64, i64, i64] [i64, i64] xs m Q X)
    {cx aig : Val i64} {v : BitVec 32} {Q : Post [.bool]} {X : XPost} {J : Cont []}
    {s0 s1 s2 s1' : ArCtxState} {g : Aig} {top0 : Nat} {aigBytes artBytes : List UInt8}
    {t : CmTabArrs} {flL : List (BitVec 8)} {d0 dL : CmDynArrs}
    {R : Mem 64 → Prop} {m1' : Mem 64}
    (hb : CmBase s0 g top0 aigBytes artBytes)
    (htLen : t.LenOk g s0) (hdL : dL.LenOk s0.qcap.toNat) (lfl : flL.length = t.flippedArr.length)
    (hrsm_eq : dL.rsM = d0.rsM) (hrsl_eq : dL.rsL = d0.rsL)
    (hrsh_eq : dL.rsH = d0.rsH) (hrsp_eq : dL.rsPool = d0.rsPool)
    (hs1_eq : s1 = { s0 with
      pos := s1.pos, rs_n := s1.rs_n, rs_ptop := s1.rs_ptop,
      g_lmask := s1.g_lmask, g_tin := s1.g_tin, g_tto := s1.g_tto,
      g_outs := s1.g_outs, g_innet := s1.g_innet, g_inneg := s1.g_inneg,
      g_lnode := s1.g_lnode, g_vs := s1.g_vs })
    (hs1'_s1 : s1' = { s1 with
      pos := s1'.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
      tc := s1'.tc, tn := s1'.tn, pc := s1'.pc, ptop := s1'.ptop, qn := s1'.qn,
      ix := s1'.ix, ix2 := s1'.ix2, cur_rm := s1'.cur_rm, cur_rl := s1'.cur_rl,
      cur_rh := s1'.cur_rh, cur_rp := s1'.cur_rp, cur_nr := s1'.cur_nr })
    (hixSw1' : (s1'.ix = s0.ix ∧ s1'.ix2 = s0.ix2) ∨ (s1'.ix = s0.ix2 ∧ s1'.ix2 = s0.ix))
    (hpcL : s1'.pc.toNat < 2) (htcL : s1'.tc.toNat < 2)
    (htnL : s1'.tn.toNat ≤ s0.tcap.toNat) (hptL : s1'.ptop.toNat ≤ s0.pcap.toNat)
    (hs1'_pos : s1'.pos.toNat ≤ s0.nw.toNat)
    (hv_fl : (BitVec.setWidth 64 v).toNat < flL.length)
    (h2v1_lt : 2 * v.toNat + 1 < 2 ^ 32)
    (hRep : ∀ ρ : Nat → Bool, PartnerRep (cSig g ρ t.bindArr) s0.n_nets.toNat t.partnerArr ∧
      RulesRep s0.modW (cSig g ρ t.bindArr) s2 t.ruleOff t.ruleN
        d0.rsM d0.rsL d0.rsH d0.rsPool)
    (hSlL : ∀ j < s1'.tn.toNat,
      MonoSliceOk (if s1'.pc.toNat = 0 then dL.pool0 else dL.pool1)
        ((if s1'.tc.toNat = 0 then dL.tm0 else dL.tm1).getD j 0#32).toNat s1'.ptop.toNat ∧
      ((if s1'.pc.toNat = 0 then dL.pool0 else dL.pool1).getD
        ((if s1'.tc.toNat = 0 then dL.tm0 else dL.tm1).getD j 0#32).toNat 0#32).toNat + 1 <
        2 ^ 32)
    (hSortL : ∀ j < s1'.tn.toNat,
      MonoSorted (if s1'.pc.toNat = 0 then dL.pool0 else dL.pool1)
        ((if s1'.tc.toNat = 0 then dL.tm0 else dL.tm1).getD j 0#32).toNat)
    (hSigL : SigOk (if s1'.pc.toNat = 0 then dL.pool0 else dL.pool1)
      (if s1'.tc.toNat = 0 then dL.tm0 else dL.tm1)
      (if s1'.tc.toNat = 0 then dL.ts0 else dL.ts1) s1'.tn.toNat)
    (hTotL : monoTotalWords (if s1'.pc.toNat = 0 then dL.pool0 else dL.pool1)
      (if s1'.tc.toNat = 0 then dL.tm0 else dL.tm1) s1'.tn.toNat ≤ s1'.ptop.toNat)
    (hEvL : ∀ ρ : Nat → Bool,
      polyEval s0.modW (cSig g ρ t.bindArr)
          (if s1'.pc.toNat = 0 then dL.pool0 else dL.pool1)
          (if s1'.tc.toNat = 0 then dL.tm0 else dL.tm1)
          (if s1'.tc.toNat = 0 then dL.tl0 else dL.tl1)
          (if s1'.tc.toNat = 0 then dL.th0 else dL.th1) s1'.tn.toNat =
        sp0TargetEval s0.spec s0.modW g ρ)
    (hm1_ar : (arCtxMem cx s1' ⋆ bytes s0.art artBytes ⋆
      cmArenaMem s1' s0 top0 { t with flippedArr := flL } dL ⋆ bytes aig aigBytes ⋆ R) m1')
    (hFail : ∀ (s' : ArCtxState) (m' : Mem 64),
      (arCtxMem cx s' ⋆ region (s0.w + 776#64) (s0.wlen.toNat - 776) ⋆
        bytes aig aigBytes ⋆ bytes s0.art artBytes ⋆ R) m' → Q (false, ⟨⟩) m')
    (hkJ : ∀ (sB : ArCtxState) (flB : List (BitVec 8)) (dB : CmDynArrs) (mB : Mem 64),
      flB.length = t.flippedArr.length → dB.LenOk s0.qcap.toNat →
      dB.rsM = d0.rsM → dB.rsL = d0.rsL → dB.rsH = d0.rsH → dB.rsPool = d0.rsPool →
      sB = { s1 with
        pos := sB.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
        tc := sB.tc, tn := sB.tn, pc := sB.pc, ptop := sB.ptop, qn := sB.qn,
        ix := sB.ix, ix2 := sB.ix2, cur_rm := sB.cur_rm, cur_rl := sB.cur_rl,
        cur_rh := sB.cur_rh, cur_rp := sB.cur_rp, cur_nr := sB.cur_nr } →
      ((sB.ix = s0.ix ∧ sB.ix2 = s0.ix2) ∨ (sB.ix = s0.ix2 ∧ sB.ix2 = s0.ix)) →
      sB.pc.toNat < 2 → sB.tc.toNat < 2 →
      sB.tn.toNat ≤ s0.tcap.toNat → sB.ptop.toNat ≤ s0.pcap.toNat → sB.pos = s1'.pos →
      (∀ j < sB.tn.toNat,
        MonoSliceOk (if sB.pc.toNat = 0 then dB.pool0 else dB.pool1)
          ((if sB.tc.toNat = 0 then dB.tm0 else dB.tm1).getD j 0#32).toNat sB.ptop.toNat ∧
        ((if sB.pc.toNat = 0 then dB.pool0 else dB.pool1).getD
          ((if sB.tc.toNat = 0 then dB.tm0 else dB.tm1).getD j 0#32).toNat 0#32).toNat + 1 <
          2 ^ 32) →
      (∀ j < sB.tn.toNat,
        MonoSorted (if sB.pc.toNat = 0 then dB.pool0 else dB.pool1)
          ((if sB.tc.toNat = 0 then dB.tm0 else dB.tm1).getD j 0#32).toNat) →
      SigOk (if sB.pc.toNat = 0 then dB.pool0 else dB.pool1)
        (if sB.tc.toNat = 0 then dB.tm0 else dB.tm1)
        (if sB.tc.toNat = 0 then dB.ts0 else dB.ts1) sB.tn.toNat →
      monoTotalWords (if sB.pc.toNat = 0 then dB.pool0 else dB.pool1)
        (if sB.tc.toNat = 0 then dB.tm0 else dB.tm1) sB.tn.toNat ≤ sB.ptop.toNat →
      (∀ ρ : Nat → Bool,
        polyEval s0.modW (cSig g ρ t.bindArr)
            (if sB.pc.toNat = 0 then dB.pool0 else dB.pool1)
            (if sB.tc.toNat = 0 then dB.tm0 else dB.tm1)
            (if sB.tc.toNat = 0 then dB.tl0 else dB.tl1)
            (if sB.tc.toNat = 0 then dB.th0 else dB.th1) sB.tn.toNat =
          sp0TargetEval s0.spec s0.modW g ρ) →
      (arCtxMem cx sB ⋆ bytes s0.art artBytes ⋆
        cmArenaMem sB s0 top0 { t with flippedArr := flB } dB ⋆ bytes aig aigBytes ⋆ R) mB →
      wp Γ Q X (Expr.jump J ()) mB) :
    wp Γ Q X (mainOddSub cx v (J, ()) (s1'.flipped + BitVec.setWidth 64 v)) m1' := by
  have hv_fl_raw : (BitVec.setWidth 64 v).toNat < flL.length := hv_fl
  have hrm_l16 : 16 ≤ dL.rm.length := by rw [CmDynArrs.len_rm hdL]; exact hb.cap_lo
  have hrl_l16 : 16 ≤ dL.rl.length := by rw [CmDynArrs.len_rl hdL]; exact hb.cap_lo
  have hrh_l16 : 16 ≤ dL.rh.length := by rw [CmDynArrs.len_rh hdL]; exact hb.cap_lo
  have hrp_l192 : 192 ≤ dL.rpool.length := by
    rw [CmDynArrs.len_rpool hdL]; have := hb.cap_lo; omega
  let Rflip0 : Mem 64 → Prop :=
    aigArraysMem s1' t.aig t.olit ⋆ arrayPad i32 s1'.bind t.bindArr ⋆
    arrayPad i32 s1'.rule_off t.ruleOff ⋆ arrayPad i32 s1'.rule_n t.ruleN ⋆
    u32PadTail s1'.partner t.partnerArr.length ⋆ u8PadTail s1'.flipped flL.length ⋆
    arrayPad i32 s1'.in_net t.inNetArr ⋆ arrayPad i32 s1'.out_ref t.outRefArr ⋆
    gateScratchMem s1' t.stkN t.stkP t.memoN t.memoV t.dense t.gsy t.gcl t.gch ⋆
    region (s0.w + BitVec.ofNat 64 top0) (align8 top0 - top0) ⋆
    rsMem s1' dL.rsM dL.rsL dL.rsH dL.rsPool ⋆ u32PadTail s1'.rm dL.rm.length ⋆
    arrayPad i32 s1'.rm2 dL.rm2 ⋆ array64 s1'.rl2 dL.rl2 ⋆ array64 s1'.rh2 dL.rh2 ⋆
    u32PadTail s1'.rpool dL.rpool.length ⋆
    region (s1'.w + s1'.top) (s1'.wlen.toNat - s1'.top.toNat)
  have hm_fl0 : (arCtxMem cx s1' ⋆ array (t := i8) s1'.flipped flL ⋆
      array (t := i32) s1'.rm dL.rm ⋆ array64 s1'.rl dL.rl ⋆
      array64 s1'.rh dL.rh ⋆ array (t := i32) s1'.rpool dL.rpool ⋆
      array (t := i32) s1'.partner t.partnerArr ⋆
      tMem s1' dL.tm0 dL.tm1 dL.ts0 dL.tl0 dL.th0 dL.ts1 dL.tl1 dL.th1 dL.pool0 dL.pool1 ⋆
      qMem s1' dL.qm dL.qs dL.ql dL.qh dL.ix dL.ix2 dL.bx dL.vqOff dL.vq dL.vqSkip ⋆
      Rflip0 ⋆ bytes s0.art artBytes ⋆ bytes aig aigBytes ⋆ R) m1' := by
    have hm1_tmp := hm1_ar
    rw [arena_unpack_apply] at hm1_tmp
    dsimp only [rMem] at hm1_tmp
    rw [arrayPad_u8_unfold s1'.flipped flL,
      arrayPad_u32_unfold s1'.rm dL.rm,
      arrayPad_u32_unfold s1'.rpool dL.rpool] at hm1_tmp
    exact sep_cast hm1_tmp (by dsimp only [Rflip0]; ac_rfl)
  have hFail1' : Q (false, ⟨⟩) m1' :=
    main_fail_collapse hb htLen hs1_eq lfl hdL hs1'_s1 hixSw1' hm1_ar hFail
  have hlens1' : ArCtxLengthsOk s1' := by ar_ctx_lengths
  generalize hRtail :
    (array (t := i32) s1'.partner t.partnerArr ⋆
     tMem s1' dL.tm0 dL.tm1 dL.ts0 dL.tl0 dL.th0 dL.ts1 dL.tl1 dL.th1 dL.pool0 dL.pool1 ⋆
     qMem s1' dL.qm dL.qs dL.ql dL.qh dL.ix dL.ix2 dL.bx dL.vqOff dL.vq dL.vqSkip ⋆
     Rflip0 ⋆ bytes s0.art artBytes ⋆ bytes aig aigBytes ⋆ R) = Rtail
  have hm_fl_small : (arCtxMem cx s1' ⋆ array (t := i8) s1'.flipped flL ⋆
      array (t := i32) s1'.rm dL.rm ⋆ array64 s1'.rl dL.rl ⋆
      array64 s1'.rh dL.rh ⋆ array (t := i32) s1'.rpool dL.rpool ⋆
      Rtail) m1' := by
    rw [← hRtail]; exact sep_cast hm_fl0 (by ac_rfl)
  have hmasks1' : MasksOk s1'.modW s1'.mlo s1'.mhi := by
    rw [show s1'.modW = s0.modW by
          simp only [ArCtxState.modW,
            show s1'.spec = s0.spec by rw [hs1'_s1, hs1_eq],
            show s1'.n_out = s0.n_out by rw [hs1'_s1, hs1_eq]],
        show s1'.mlo = s0.mlo by rw [hs1'_s1, hs1_eq],
        show s1'.mhi = s0.mhi by rw [hs1'_s1, hs1_eq]]
    exact hb.masks
  clear hm1_ar hm_fl0
  dsimp only [mainOddSub]
  sym =>
    fsteps
    · ftactic => exact hFail1'
    · fcall hCneg
      fsteps
      ftactic =>
        rename_i nl nh hcneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m_post hm_post
        have hrp_noop : s1'.toArCtx.set_rpool s1'.toArCtx.rpool = s1'.toArCtx := by
          cases s1'; rfl
        rw [hrp_noop, toArCtxState_toArCtx hlens1'] at hcneg
        let sF : ArCtxState := { s1' with
          cur_rm := s1'.rm, cur_rl := s1'.rl, cur_rh := s1'.rh,
          cur_rp := s1'.rpool, cur_nr := 2#32 }
        have hlensF : ArCtxLengthsOk sF := by dsimp only [sF]; ar_ctx_lengths
        rw [hrp_noop, toArCtx_set_cur_rm, toArCtx_set_cur_rl,
          toArCtx_set_cur_rh, toArCtx_set_cur_rp, toArCtx_set_cur_nr] at hm_post
        subst_set_eqs
        have h1 := sep_mono
          (fun m0 h0 => arCtxMem_of_bytes_rule cx sF hlensF m0 h0) hm_post
        rw [← hRtail] at h1
        have hsF_fl : sF.flipped = s1'.flipped := rfl
        have hsF_rm : sF.rm = s1'.rm := rfl
        have hsF_rl : sF.rl = s1'.rl := rfl
        have hsF_rh : sF.rh = s1'.rh := rfl
        have hsF_rp : sF.rpool = s1'.rpool := rfl
        have hsF_pa : sF.partner = s1'.partner := rfl
        have hsF_tm : tMem sF dL.tm0 dL.tm1 dL.ts0 dL.tl0 dL.th0
            dL.ts1 dL.tl1 dL.th1 dL.pool0 dL.pool1 =
          tMem s1' dL.tm0 dL.tm1 dL.ts0 dL.tl0 dL.th0
            dL.ts1 dL.tl1 dL.th1 dL.pool0 dL.pool1 := rfl
        have hsF_qm : qMem sF dL.qm dL.qs dL.ql dL.qh dL.ix dL.ix2 dL.bx
            dL.vqOff dL.vq dL.vqSkip =
          qMem s1' dL.qm dL.qs dL.ql dL.qh dL.ix dL.ix2 dL.bx
            dL.vqOff dL.vq dL.vqSkip := rfl
        rw [← hsF_fl, ← hsF_rm, ← hsF_rl, ← hsF_rh, ← hsF_rp,
          ← hsF_pa, ← hsF_tm, ← hsF_qm] at h1
        simp only [← Std.ExtHashMap.sep_assoc] at h1
        dsimp only [Arg.val]
        exact main_odd_flip_apply (aig := aig) (v := v) (nl := nl) (nh := nh)
          (Rflip0 := Rflip0) (R := R) Γ hApply hb htLen hdL lfl
          hrsm_eq hrsl_eq hrsh_eq hrsp_eq hs1_eq hs1'_s1 hixSw1'
          hpcL htcL htnL hptL hs1'_pos hv_fl h2v1_lt hcneg rfl hRep
          hSlL hSortL hSigL hTotL hEvL h1 hFail hkJ
      ftactic => exact hmasks1'

/-- `n_main` loop and final `pos == nw` / `tn == 0` checks of `ar_check_main`. -/
public theorem main_main_loop_wp (Γ : LeanQbe.T.Env)
    (hNW : ∀ xs m Q X, arNextWordSpec xs m Q X →
      Γ "ar_next_word" [i64] [.bool, i32] xs m Q X)
    (hBuildR : ∀ xs m Q X, arBuildRSpec xs m Q X →
      Γ "ar_build_R" [i64, i32] [.bool] xs m Q X)
    (hApply : ∀ xs m Q X, arApplySpec xs m Q X → Γ "ar_apply" [i64, i32] [.bool] xs m Q X)
    (hCneg : ∀ xs m Q X, arCnegSpec xs m Q X →
      Γ "ar_cneg" [i64, i64, i64] [i64, i64] xs m Q X)
    {cx aig aigLen art artLen : Val i64} {Q : Post [.bool]} {X : XPost}
    {s0 s1 s2 : ArCtxState} {g : Aig} {top0 : Nat} {aigBytes artBytes : List UInt8}
    {t : CmTabArrs} {d0 : CmDynArrs} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hb : CmBase s0 g top0 aigBytes artBytes)
    (htLen : t.LenOk g s0) (hdLen : d0.LenOk s0.qcap.toNat)
    (hs1_eq : s1 = { s0 with
      pos := s1.pos, rs_n := s1.rs_n, rs_ptop := s1.rs_ptop,
      g_lmask := s1.g_lmask, g_tin := s1.g_tin, g_tto := s1.g_tto,
      g_outs := s1.g_outs, g_innet := s1.g_innet, g_inneg := s1.g_inneg,
      g_lnode := s1.g_lnode, g_vs := s1.g_vs })
    (hs2_eq : s2 = { s1 with
      pos := s2.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
      tc := s2.tc, tn := s2.tn, pc := s2.pc, ptop := s2.ptop, qn := s2.qn,
      ix := s2.ix, ix2 := s2.ix2, cur_rm := s2.cur_rm, cur_rl := s2.cur_rl,
      cur_rh := s2.cur_rh, cur_rp := s2.cur_rp, cur_nr := s2.cur_nr })
    (hixSw2 : (s2.ix = s0.ix ∧ s2.ix2 = s0.ix2) ∨ (s2.ix = s0.ix2 ∧ s2.ix2 = s0.ix))
    (hpc2 : s2.pc.toNat < 2) (htc2 : s2.tc.toNat < 2)
    (htn2 : s2.tn.toNat ≤ s0.tcap.toNat) (hpt2 : s2.ptop.toNat ≤ s0.pcap.toNat)
    (hpos2 : s2.pos.toNat ≤ s0.nw.toNat)
    (_hrsn2 : s2.rs_n.toNat ≤ s0.rs_cap.toNat) (_hrspt2 : s2.rs_ptop.toNat ≤ s0.rs_pcap.toNat)
    (hTotRs : monoTotalWords d0.rsPool d0.rsM s2.rs_n.toNat ≤ s2.rs_ptop.toNat)
    (hSyRs : SymsBound d0.rsPool d0.rsM s2.rs_n.toNat s0.n_nets.toNat)
    (hOkRs : ∀ j < s2.rs_n.toNat,
      (d0.rsPool.getD (d0.rsM.getD j 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hSortRs : RulesSorted d0.rsPool d0.rsM s2.rs_n.toNat)
    (hRep : ∀ ρ : Nat → Bool,
      PartnerRep (cSig g ρ t.bindArr) s0.n_nets.toNat t.partnerArr ∧
      RulesRep s0.modW (cSig g ρ t.bindArr) s2 t.ruleOff t.ruleN
        d0.rsM d0.rsL d0.rsH d0.rsPool)
    (hSl2 : ∀ j < s2.tn.toNat,
      MonoSliceOk (if s2.pc.toNat = 0 then d0.pool0 else d0.pool1)
        ((if s2.tc.toNat = 0 then d0.tm0 else d0.tm1).getD j 0#32).toNat s2.ptop.toNat ∧
      ((if s2.pc.toNat = 0 then d0.pool0 else d0.pool1).getD
        ((if s2.tc.toNat = 0 then d0.tm0 else d0.tm1).getD j 0#32).toNat 0#32).toNat + 1 <
        2 ^ 32)
    (hSort2 : ∀ j < s2.tn.toNat,
      MonoSorted (if s2.pc.toNat = 0 then d0.pool0 else d0.pool1)
        ((if s2.tc.toNat = 0 then d0.tm0 else d0.tm1).getD j 0#32).toNat)
    (hSig2 : SigOk (if s2.pc.toNat = 0 then d0.pool0 else d0.pool1)
      (if s2.tc.toNat = 0 then d0.tm0 else d0.tm1)
      (if s2.tc.toNat = 0 then d0.ts0 else d0.ts1) s2.tn.toNat)
    (hTot2 : monoTotalWords (if s2.pc.toNat = 0 then d0.pool0 else d0.pool1)
      (if s2.tc.toNat = 0 then d0.tm0 else d0.tm1) s2.tn.toNat ≤ s2.ptop.toNat)
    (hEv2 : ∀ ρ : Nat → Bool,
      polyEval s0.modW (cSig g ρ t.bindArr)
          (if s2.pc.toNat = 0 then d0.pool0 else d0.pool1)
          (if s2.tc.toNat = 0 then d0.tm0 else d0.tm1)
          (if s2.tc.toNat = 0 then d0.tl0 else d0.tl1)
          (if s2.tc.toNat = 0 then d0.th0 else d0.th1) s2.tn.toNat =
        sp0TargetEval s0.spec s0.modW g ρ)
    (hm2 : (arCtxMem cx s2 ⋆ bytes s0.art artBytes ⋆ cmArenaMem s2 s0 top0 t d0 ⋆
      bytes aig aigBytes ⋆ R) m2)
    (hFail : ∀ (s' : ArCtxState) (m' : Mem 64),
      (arCtxMem cx s' ⋆ region (s0.w + 776#64) (s0.wlen.toNat - 776) ⋆
        bytes aig aigBytes ⋆ bytes s0.art artBytes ⋆ R) m' → Q (false, ⟨⟩) m')
    (hTrue : ∀ (s' : ArCtxState) (m' : Mem 64),
      (∀ ρ : Nat → Bool,
        0#(s0.modW) = sp0TargetEval s0.spec s0.modW g ρ) →
      (arCtxMem cx s' ⋆ region (s0.w + 776#64) (s0.wlen.toNat - 776) ⋆
        bytes aig aigBytes ⋆ bytes s0.art artBytes ⋆ R) m' → Q (true, ⟨⟩) m') :
    wp Γ Q X (cmMainExpr cx aig aigLen art artLen) m2 := by
  unfold cmMainExpr cmSp0Expr cmConesExpr cmGatesExpr
  have hnw4 : 4 * s0.nw.toNat ≤ artBytes.length := by rw [hb.nw4]; exact Nat.le_refl _
  refine wp_loop_group (fun (rem : Nat) (args : Tup Val [i32]) (mL : Mem 64) =>
      let ⟨i, ⟨⟩⟩ := args
      i.toNat ≤ s0.n_main.toNat ∧ rem = s0.n_main.toNat - i.toNat ∧
      ∃ (sL : ArCtxState) (flL : List (BitVec 8)) (dL : CmDynArrs),
        let tL : CmTabArrs := { t with flippedArr := flL }
        flL.length = t.flippedArr.length ∧ dL.LenOk s0.qcap.toNat ∧
        dL.rsM = d0.rsM ∧ dL.rsL = d0.rsL ∧ dL.rsH = d0.rsH ∧ dL.rsPool = d0.rsPool ∧
        sL = { s1 with
          pos := sL.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
          tc := sL.tc, tn := sL.tn, pc := sL.pc, ptop := sL.ptop, qn := sL.qn,
          ix := sL.ix, ix2 := sL.ix2, cur_rm := sL.cur_rm, cur_rl := sL.cur_rl,
          cur_rh := sL.cur_rh, cur_rp := sL.cur_rp, cur_nr := sL.cur_nr } ∧
        ((sL.ix = s0.ix ∧ sL.ix2 = s0.ix2) ∨ (sL.ix = s0.ix2 ∧ sL.ix2 = s0.ix)) ∧
        sL.pc.toNat < 2 ∧ sL.tc.toNat < 2 ∧
        sL.tn.toNat ≤ s0.tcap.toNat ∧ sL.ptop.toNat ≤ s0.pcap.toNat ∧
        sL.pos.toNat ≤ s0.nw.toNat ∧
        (∀ j < sL.tn.toNat,
          MonoSliceOk (if sL.pc.toNat = 0 then dL.pool0 else dL.pool1)
            ((if sL.tc.toNat = 0 then dL.tm0 else dL.tm1).getD j 0#32).toNat sL.ptop.toNat ∧
          ((if sL.pc.toNat = 0 then dL.pool0 else dL.pool1).getD
            ((if sL.tc.toNat = 0 then dL.tm0 else dL.tm1).getD j 0#32).toNat 0#32).toNat + 1 <
            2 ^ 32) ∧
        (∀ j < sL.tn.toNat,
          MonoSorted (if sL.pc.toNat = 0 then dL.pool0 else dL.pool1)
            ((if sL.tc.toNat = 0 then dL.tm0 else dL.tm1).getD j 0#32).toNat) ∧
        SigOk (if sL.pc.toNat = 0 then dL.pool0 else dL.pool1)
          (if sL.tc.toNat = 0 then dL.tm0 else dL.tm1)
          (if sL.tc.toNat = 0 then dL.ts0 else dL.ts1) sL.tn.toNat ∧
        monoTotalWords (if sL.pc.toNat = 0 then dL.pool0 else dL.pool1)
          (if sL.tc.toNat = 0 then dL.tm0 else dL.tm1) sL.tn.toNat ≤ sL.ptop.toNat ∧
        (∀ ρ : Nat → Bool,
          polyEval s0.modW (cSig g ρ t.bindArr)
              (if sL.pc.toNat = 0 then dL.pool0 else dL.pool1)
              (if sL.tc.toNat = 0 then dL.tm0 else dL.tm1)
              (if sL.tc.toNat = 0 then dL.tl0 else dL.tl1)
              (if sL.tc.toNat = 0 then dL.th0 else dL.th1) sL.tn.toNat =
            sp0TargetEval s0.spec s0.modW g ρ) ∧
        (arCtxMem cx sL ⋆ bytes s0.art artBytes ⋆ cmArenaMem sL s0 top0 tL dL ⋆
          bytes aig aigBytes ⋆ R) mL) ?_ ?_
  · intro J rem ⟨i, ⟨⟩⟩ mL hrec
      ⟨hi_le, _, sL, flL, dL, lfl, hdL, hrsm_eq, hrsl_eq, hrsh_eq, hrsp_eq,
       hsL, hixSw, hpcL, htcL, htnL, hptL, hposL, hSlL, hSortL, hSigL, hTotL, hEvL, hmL⟩
    have hnm_eq : sL.n_main = s0.n_main := by rw [hsL, hs1_eq]
    sym =>
      fsteps
      · ftactic =>
          have hi_lt : i.toNat < s0.n_main.toNat := by c0_grind
          have hip1 := bv32_add1_lt hi_lt
          let tL : CmTabArrs := { t with flippedArr := flL }
          have hmL_nw : (arCtxMem cx sL ⋆ bytes sL.art artBytes ⋆
              (cmArenaMem sL s0 top0 tL dL ⋆ bytes aig aigBytes ⋆ R)) mL := by
            rw [show sL.art = s0.art by rw [hsL, hs1_eq]]; exact sep_cast hmL (by ac_rfl)
          dsimp only [Arg.val]; apply wp_call_of_spec
          refine hNW _ _ _ _ ⟨sL, artBytes, cmArenaMem sL s0 top0 tL dL ⋆ bytes aig aigBytes ⋆ R,
            by rw [show sL.art = s0.art by rw [hsL, hs1_eq]]; exact hb.art_fit,
            by rw [show sL.nw = s0.nw by rw [hsL, hs1_eq]]; exact hnw4, hmL_nw,
            fun ok1 op s1' m1' hif1 hm1' => ?_⟩
          cases hok1 : ok1
          · rw [hok1] at hif1; dsimp only
            refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
            have hs1'_eq : s1' = sL := by
              by_cases hlt : sL.pos.toNat < sL.nw.toNat <;> simp only [hlt, ↓reduceIte] at hif1
              · cases hif1.1
              · exact hif1.2.2
            have hm1_ar : (arCtxMem cx s1' ⋆ bytes s0.art artBytes ⋆
                cmArenaMem s1' s0 top0 tL dL ⋆ bytes aig aigBytes ⋆ R) m1' := by
              rw [show sL.art = s0.art by rw [hsL, hs1_eq], ← hs1'_eq] at hm1'
              exact sep_cast hm1' (by ac_rfl)
            exact FC.Head.head_wp_ret rfl (main_fail_collapse hb htLen hs1_eq lfl hdL
              (by rw [hs1'_eq, hsL])
              (by rw [show s1'.ix = sL.ix by rw [hs1'_eq], show s1'.ix2 = sL.ix2 by rw [hs1'_eq]]
                  exact hixSw) hm1_ar hFail)
          · rw [hok1] at hif1; dsimp only
            refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
            have hpos_lt : sL.pos.toNat < sL.nw.toNat := by
              by_cases hlt : sL.pos.toNat < sL.nw.toNat <;> simp only [hlt, ↓reduceIte] at hif1
              · exact hlt
              · cases hif1.1
            simp only [hpos_lt, ↓reduceIte] at hif1
            rcases hif1 with ⟨_, _, hs1'_eq⟩
            have hs1'_pos : s1'.pos.toNat ≤ s0.nw.toNat := by
              have := s0.nw.isLt; rw [show sL.nw = s0.nw by rw [hsL, hs1_eq]] at hpos_lt
              rw [hs1'_eq, BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]; omega
            have hs1'_s1 : s1' = { s1 with
                pos := s1'.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
                tc := s1'.tc, tn := s1'.tn, pc := s1'.pc, ptop := s1'.ptop, qn := s1'.qn,
                ix := s1'.ix, ix2 := s1'.ix2, cur_rm := s1'.cur_rm, cur_rl := s1'.cur_rl,
                cur_rh := s1'.cur_rh, cur_rp := s1'.cur_rp, cur_nr := s1'.cur_nr } := by
              rw [hs1'_eq, hsL]
            have hm1_ar : (arCtxMem cx s1' ⋆ bytes s0.art artBytes ⋆
                cmArenaMem s1' s0 top0 tL dL ⋆ bytes aig aigBytes ⋆ R) m1' := by
              rw [show sL.art = s0.art by rw [hsL, hs1_eq]] at hm1'
              rw [s1'_ar_eq (by rw [hs1'_eq])]; exact sep_cast hm1' (by ac_rfl)
            clear hm1'
            have hixSw1' : (s1'.ix = s0.ix ∧ s1'.ix2 = s0.ix2) ∨
                (s1'.ix = s0.ix2 ∧ s1'.ix2 = s0.ix) := by
              rw [show s1'.ix = sL.ix by rw [hs1'_eq], show s1'.ix2 = sL.ix2 by rw [hs1'_eq]]
              exact hixSw
            sym =>
              fsteps
              · ftactic =>
                  exact main_fail_collapse hb htLen hs1_eq lfl hdL hs1'_s1 hixSw1' hm1_ar hFail
              · -- Even (`APPLY`) branch (`(op & 1) == 0`), paused at `cx->rule_n[v]`
                ftactic =>
                  let v := op >>> 1#32
                  have hv_lt : v.toNat < s0.n_nets.toNat := by
                    have hnn1' : s1'.n_nets = s0.n_nets := by rw [hs1'_s1, hs1_eq]
                    dsimp only [v]; c0_grind
                  have hv_rn : (BitVec.setWidth 64 v).toNat < t.ruleN.length := by
                    rw [bv64_sw_toNat]; have := htLen.2.2.2.2.1; omega
                  have hv_fl : (BitVec.setWidth 64 v).toNat < flL.length := by
                    rw [bv64_sw_toNat, lfl]; have := htLen.2.2.2.2.2.2.1; omega
                  have h2v1_lt : 2 * v.toNat + 1 < 2 ^ 32 := by have := hb.nnets_bd; omega
                  have hRep1' :=
                    main_rulesRep_step hs2_eq hs1'_s1 hrsm_eq hrsl_eq hrsh_eq hrsp_eq hRep
                  have hs1'_L : s1'.pc = sL.pc ∧ s1'.tc = sL.tc ∧ s1'.tn = sL.tn ∧
                      s1'.ptop = sL.ptop := by simp [hs1'_eq]
                  let Rbr : Mem 64 → Prop :=
                    aigArraysMem s1' tL.aig tL.olit ⋆ arrayPad i32 s1'.bind tL.bindArr ⋆
                    u32PadTail s1'.rule_off tL.ruleOff.length ⋆
                    u32PadTail s1'.rule_n tL.ruleN.length ⋆
                    arrayPad i32 s1'.partner tL.partnerArr ⋆
                    u8PadTail s1'.flipped tL.flippedArr.length ⋆
                    arrayPad i32 s1'.in_net tL.inNetArr ⋆ arrayPad i32 s1'.out_ref tL.outRefArr ⋆
                    gateScratchMem s1' tL.stkN tL.stkP tL.memoN tL.memoV tL.dense tL.gsy
                      tL.gcl tL.gch ⋆
                    region (s0.w + BitVec.ofNat 64 top0) (align8 top0 - top0) ⋆
                    tMem s1' dL.tm0 dL.tm1 dL.ts0 dL.tl0 dL.th0 dL.ts1 dL.tl1 dL.th1
                      dL.pool0 dL.pool1 ⋆
                    arrayPad i32 s1'.qm dL.qm ⋆ array64 s1'.qs dL.qs ⋆ array64 s1'.ql dL.ql ⋆
                    array64 s1'.qh dL.qh ⋆ u32PadTail s1'.ix dL.ix.length ⋆
                    u32PadTail s1'.ix2 dL.ix2.length ⋆ arrayPad i32 s1'.bx dL.bx ⋆
                    arrayPad i32 s1'.vq_off dL.vqOff ⋆ arrayPad i32 s1'.vq dL.vq ⋆
                    arrayPad i8 s1'.vq_skip dL.vqSkip ⋆
                    region (s1'.w + s1'.top) (s1'.wlen.toNat - s1'.top.toNat) ⋆
                    bytes s0.art artBytes ⋆ bytes aig aigBytes ⋆ R
                  have hFail1' : Q (false, ⟨⟩) m1' :=
                    main_fail_collapse hb htLen hs1_eq lfl hdL hs1'_s1 hixSw1' hm1_ar hFail
                  have hm_br0 : (arCtxMem cx s1' ⋆ array (t := i32) s1'.rule_off t.ruleOff ⋆
                      array (t := i32) s1'.rule_n t.ruleN ⋆ array (t := i8) s1'.flipped flL ⋆
                      rsMem s1' dL.rsM dL.rsL dL.rsH dL.rsPool ⋆
                      rMem s1' dL.rm dL.rl dL.rh dL.rm2 dL.rl2 dL.rh2 dL.rpool ⋆
                      array (t := i32) s1'.ix dL.ix ⋆ array (t := i32) s1'.ix2 dL.ix2 ⋆
                      Rbr) m1' := by
                    rw [arena_unpack_buildR] at hm1_ar
                    exact sep_cast hm1_ar (by dsimp only [Rbr]; ac_rfl)
                  clear hm1_ar
                  generalize hRrn : (array (t := i32) s1'.rule_off t.ruleOff ⋆
                    array (t := i8) s1'.flipped flL ⋆
                    rsMem s1' dL.rsM dL.rsL dL.rsH dL.rsPool ⋆
                    rMem s1' dL.rm dL.rl dL.rh dL.rm2 dL.rl2 dL.rh2 dL.rpool ⋆
                    array (t := i32) s1'.ix dL.ix ⋆ array (t := i32) s1'.ix2 dL.ix2 ⋆
                    Rbr) = Rrn
                  have h_eq_br :
                      (arCtxMem cx s1' ⋆ array (t := i32) s1'.rule_off t.ruleOff ⋆
                        array (t := i32) s1'.rule_n t.ruleN ⋆ array (t := i8) s1'.flipped flL ⋆
                        rsMem s1' dL.rsM dL.rsL dL.rsH dL.rsPool ⋆
                        rMem s1' dL.rm dL.rl dL.rh dL.rm2 dL.rl2 dL.rh2 dL.rpool ⋆
                        array (t := i32) s1'.ix dL.ix ⋆ array (t := i32) s1'.ix2 dL.ix2 ⋆ Rbr) =
                      (arCtxMem cx s1' ⋆ array (t := i32) s1'.rule_n t.ruleN ⋆ Rrn) := by
                    rw [← hRrn]; ac_rfl
                  have hm_rn :
                      (arCtxMem cx s1' ⋆ array (t := i32) s1'.rule_n t.ruleN ⋆ Rrn) m1' :=
                    h_eq_br ▸ hm_br0
                  clear hm_br0 hRrn
                  have hv_rn_raw : (BitVec.setWidth 64 (op >>> 1#32)).toNat < t.ruleN.length :=
                    hv_rn
                  sym =>
                    fsteps
                    · ftactic => exact hFail1'
                    · ftactic =>
                        have hm_br := h_eq_br.symm ▸ hm_rn
                        have hv_ne : t.ruleN.getD v.toNat 0#32 ≠ cNone32 := by
                          have hv_in_rn : v.toNat < t.ruleN.length := by
                            have := htLen.2.2.2.2.1; omega
                          dsimp only [v, cNone32] at *
                          simp only [List.getD_eq_getElem?_getD, bv64_sw_toNat,
                            List.getElem?_eq_getElem hv_in_rn] at *
                          c0_grind
                        dsimp only [Arg.val]
                        refine main_even_buildR_call Γ hBuildR hApply hb htLen hdL lfl
                          hrsm_eq hrsl_eq hrsh_eq hrsp_eq hs1_eq hs1'_s1 hixSw1'
                          (by rw [hs1'_L.1]; exact hpcL) (by rw [hs1'_L.2.1]; exact htcL)
                          (by rw [hs1'_L.2.2.1]; exact htnL) (by rw [hs1'_L.2.2.2]; exact hptL)
                          hs1'_pos hv_lt (by rw [hs2_eq, hs1_eq]) hv_ne hv_fl h2v1_lt
                          hSortRs hOkRs hTotRs hSyRs hRep hRep1'
                          (by rw [hs1'_L.1, hs1'_L.2.1, hs1'_L.2.2.1, hs1'_L.2.2.2]; exact hSlL)
                          (by rw [hs1'_L.1, hs1'_L.2.1, hs1'_L.2.2.1]; exact hSortL)
                          (by rw [hs1'_L.1, hs1'_L.2.1, hs1'_L.2.2.1]; exact hSigL)
                          (by rw [hs1'_L.1, hs1'_L.2.1, hs1'_L.2.2.1, hs1'_L.2.2.2]; exact hTotL)
                          (fun ρ => by rw [hs1'_L.1, hs1'_L.2.1, hs1'_L.2.2.1]; exact hEvL ρ)
                          rfl hm_br hFail ?_
                        intro sB dB mB hdB hrsM hrsL hrsH hrsP hsB_s1 hixB hpcB htcB htnB hptB
                          hposB hSlB hSortB hSigB hTotB hEvB hmB_ar
                        sym =>
                          fsteps
                          ftactic =>
                            exact hrec (s0.n_main.toNat - (i + 1#32).toNat) (i + 1#32, ⟨⟩) mB
                              (by omega)
                              ⟨by omega, by rw [hip1], sB, flL, dB, lfl, hdB,
                                hrsM, hrsL, hrsH, hrsP, hsB_s1, hixB, hpcB, htcB, htnB, hptB,
                                by rw [hposB]; exact hs1'_pos, hSlB, hSortB, hSigB, hTotB, hEvB,
                                hmB_ar⟩
              · -- Odd (`FLIP`) branch (`(op & 1) != 0`), paused at `cx->flipped[v]`
                ftactic =>
                  let v := op >>> 1#32
                  have hv_lt : v.toNat < s0.n_nets.toNat := by
                    have hnn1' : s1'.n_nets = s0.n_nets := by rw [hs1'_s1, hs1_eq]
                    dsimp only [v]; c0_grind
                  have hv_fl : (BitVec.setWidth 64 v).toNat < flL.length := by
                    rw [bv64_sw_toNat, lfl]; have := htLen.2.2.2.2.2.2.1; omega
                  have h2v1_lt : 2 * v.toNat + 1 < 2 ^ 32 := by have := hb.nnets_bd; omega
                  have hs1'_L : s1'.pc = sL.pc ∧ s1'.tc = sL.tc ∧ s1'.tn = sL.tn ∧
                      s1'.ptop = sL.ptop := by simp [hs1'_eq]
                  have hv_nat : op >>> (1 : Nat) = v := by
                    dsimp only [v]
                    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight]
                  rw [hv_nat]
                  refine main_odd_flip_branch Γ hApply hCneg hb htLen hdL lfl
                    hrsm_eq hrsl_eq hrsh_eq hrsp_eq hs1_eq hs1'_s1 hixSw1'
                    (by rw [hs1'_L.1]; exact hpcL) (by rw [hs1'_L.2.1]; exact htcL)
                    (by rw [hs1'_L.2.2.1]; exact htnL) (by rw [hs1'_L.2.2.2]; exact hptL)
                    hs1'_pos hv_fl h2v1_lt hRep
                    (by rw [hs1'_L.1, hs1'_L.2.1, hs1'_L.2.2.1, hs1'_L.2.2.2]; exact hSlL)
                    (by rw [hs1'_L.1, hs1'_L.2.1, hs1'_L.2.2.1]; exact hSortL)
                    (by rw [hs1'_L.1, hs1'_L.2.1, hs1'_L.2.2.1]; exact hSigL)
                    (by rw [hs1'_L.1, hs1'_L.2.1, hs1'_L.2.2.1, hs1'_L.2.2.2]; exact hTotL)
                    (fun ρ => by rw [hs1'_L.1, hs1'_L.2.1, hs1'_L.2.2.1]; exact hEvL ρ)
                    hm1_ar hFail ?_
                  intro sB flB dB mB lflB hdB hrsM hrsL hrsH hrsP hsB_s1 hixB
                    hpcB htcB htnB hptB hposB hSlB hSortB hSigB hTotB hEvB hmB_ar
                  sym =>
                    fsteps
                    ftactic =>
                      exact hrec (s0.n_main.toNat - (i + 1#32).toNat) (i + 1#32, ⟨⟩) mB
                        (by omega)
                        ⟨by omega, by rw [hip1], sB, flB, dB, lflB, hdB,
                          hrsM, hrsL, hrsH, hrsP, hsB_s1, hixB, hpcB, htcB, htnB, hptB,
                          by rw [hposB]; exact hs1'_pos, hSlB, hSortB, hSigB, hTotB, hEvB,
                          hmB_ar⟩
      · ftactic =>
          exact main_fail_collapse hb htLen hs1_eq lfl hdL hsL hixSw hmL hFail
      · ftactic =>
          exact main_fail_collapse hb htLen hs1_eq lfl hdL hsL hixSw hmL hFail
      · ftactic =>
          have htn0 : sL.tn = 0#32 := by c0_grind
          exact main_loop_exit_ok hb htLen lfl hdL hs1_eq hsL hixSw htn0 hEvL hmL hTrue
  · intro J hJ
    sym =>
      fsteps
      ftactic =>
        exact hJ s0.n_main.toNat (0#32, ⟨⟩) m2 ⟨Nat.zero_le _, Nat.sub_zero _, s2,
          t.flippedArr, d0, rfl, hdLen, rfl, rfl, rfl, rfl, hs2_eq, hixSw2, hpc2, htc2,
          htn2, hpt2, hpos2, hSl2, hSort2, hSig2, hTot2, hEv2, hm2⟩

end LeanQbe.T.Examples.Arisca.Proofs.Driver
