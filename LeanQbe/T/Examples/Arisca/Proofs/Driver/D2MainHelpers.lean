/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proofs.Driver.D2MainBase
import LeanQbe.T.Examples.Arisca.Proofs.Driver.Driver0Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Sem
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import Kraken.Separation

/-!
# Apply & Flip Helpers for `n_main` Loop (`Arisca.Proofs.Driver.D2MainHelpers`)

`ar_apply` dispatch (`main_even_apply`, `main_odd_flip_apply`), 1-net flip bundle invariant
(`flip_cur_bundle`), and `array64` store step (`wp_store_arr64_abs`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Proofs.Poly

public theorem main_even_apply (Γ : LeanQbe.T.Env)
    (hApply : ∀ xs m Q X, arApplySpec xs m Q X → Γ "ar_apply" [i64, i32] [.bool] xs m Q X)
    {cx aig : Val i64} {sym : BitVec 32} {v : BitVec 32}
    {s0 s1 s2 s1' sR : ArCtxState} {g : Aig} {top0 : Nat}
    {aigBytes artBytes : List UInt8} {t : CmTabArrs} {flL : List (BitVec 8)}
    {d0 dL dR : CmDynArrs} {R : Mem 64 → Prop} {mR : Mem 64}
    {Q : Post [.bool]} {X : XPost} {kNext : Expr Val Cont [.bool]}
    (hb : CmBase s0 g top0 aigBytes artBytes)
    (htLen : t.LenOk g s0) (hdLenR : dR.LenOk s0.qcap.toNat)
    (lfl : flL.length = t.flippedArr.length)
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
    (hsR : sR = { s1' with
      cur_rm := sR.cur_rm, cur_rl := sR.cur_rl,
      cur_rh := sR.cur_rh, cur_rp := sR.cur_rp, cur_nr := sR.cur_nr })
    (hixSwR : (sR.ix = s0.ix ∧ sR.ix2 = s0.ix2) ∨ (sR.ix = s0.ix2 ∧ sR.ix2 = s0.ix))
    (hsR_s1 : sR = { s1 with
      pos := sR.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
      tc := sR.tc, tn := sR.tn, pc := sR.pc, ptop := sR.ptop, qn := sR.qn,
      ix := sR.ix, ix2 := sR.ix2, cur_rm := sR.cur_rm, cur_rl := sR.cur_rl,
      cur_rh := sR.cur_rh, cur_rp := sR.cur_rp, cur_nr := sR.cur_nr })
    (hrsm_eq : dR.rsM = d0.rsM) (hrsl_eq : dR.rsL = d0.rsL)
    (hrsh_eq : dR.rsH = d0.rsH) (hrsp_eq : dR.rsPool = d0.rsPool)
    (hv_lt : v.toNat < s0.n_nets.toNat) (hv_lt2 : v.toNat < s2.n_nets.toNat)
    (hv_ne : t.ruleN.getD v.toNat 0#32 ≠ cNone32)
    (hsym_val : sym.toNat =
      if flL.getD v.toNat 0#8 ≠ 0#8 then 2 * v.toNat + 1 else 2 * v.toNat)
    (hpcR : sR.pc.toNat < 2) (htcR : sR.tc.toNat < 2)
    (htnR : sR.tn.toNat ≤ s0.tcap.toNat) (hptR : sR.ptop.toNat ≤ s0.pcap.toNat)
    (hSortRs : RulesSorted d0.rsPool d0.rsM s2.rs_n.toNat)
    (hOkRs : ∀ j < s2.rs_n.toNat,
      (d0.rsPool.getD (d0.rsM.getD j 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hrs_tot_bd : monoTotalWords d0.rsPool d0.rsM s2.rs_n.toNat ≤ 4000000000)
    (hRep : ∀ ρ : Nat → Bool,
      PartnerRep (cSig g ρ t.bindArr) s0.n_nets.toNat t.partnerArr ∧
      RulesRep s0.modW (cSig g ρ t.bindArr) s2 t.ruleOff t.ruleN
        d0.rsM d0.rsL d0.rsH d0.rsPool)
    (hRep1' : ∀ ρ : Nat → Bool,
      RulesRep s0.modW (cSig g ρ t.bindArr) s1' t.ruleOff t.ruleN
        dL.rsM dL.rsL dL.rsH dL.rsPool)
    (hrsmL : dL.rsM = d0.rsM) (hrslL : dL.rsL = d0.rsL)
    (hrshL : dL.rsH = d0.rsH) (_hrspL : dL.rsPool = d0.rsPool)
    (hSlR : ∀ j < sR.tn.toNat,
      MonoSliceOk (if sR.pc.toNat = 0 then dR.pool0 else dR.pool1)
        ((if sR.tc.toNat = 0 then dR.tm0 else dR.tm1).getD j 0#32).toNat sR.ptop.toNat ∧
      ((if sR.pc.toNat = 0 then dR.pool0 else dR.pool1).getD
        ((if sR.tc.toNat = 0 then dR.tm0 else dR.tm1).getD j 0#32).toNat 0#32).toNat + 1 <
        2 ^ 32)
    (hSortR : ∀ j < sR.tn.toNat,
      MonoSorted (if sR.pc.toNat = 0 then dR.pool0 else dR.pool1)
        ((if sR.tc.toNat = 0 then dR.tm0 else dR.tm1).getD j 0#32).toNat)
    (hSigR : SigOk (if sR.pc.toNat = 0 then dR.pool0 else dR.pool1)
      (if sR.tc.toNat = 0 then dR.tm0 else dR.tm1)
      (if sR.tc.toNat = 0 then dR.ts0 else dR.ts1) sR.tn.toNat)
    (hTotR : monoTotalWords (if sR.pc.toNat = 0 then dR.pool0 else dR.pool1)
      (if sR.tc.toNat = 0 then dR.tm0 else dR.tm1) sR.tn.toNat ≤ sR.ptop.toNat)
    (hEvR : ∀ ρ : Nat → Bool,
      polyEval s0.modW (cSig g ρ t.bindArr)
          (if sR.pc.toNat = 0 then dR.pool0 else dR.pool1)
          (if sR.tc.toNat = 0 then dR.tm0 else dR.tm1)
          (if sR.tc.toNat = 0 then dR.tl0 else dR.tl1)
          (if sR.tc.toNat = 0 then dR.th0 else dR.th1) sR.tn.toNat =
        sp0TargetEval s0.spec s0.modW g ρ)
    (hR_cases :
      (flL.getD v.toNat 0#8 = 0#8 ∧
        sR.cur_rm = s1'.rs_m + BitVec.ofNat 64 (4 * (t.ruleOff.getD v.toNat 0#32).toNat) ∧
        sR.cur_rl = s1'.rs_l + BitVec.ofNat 64 (8 * (t.ruleOff.getD v.toNat 0#32).toNat) ∧
        sR.cur_rh = s1'.rs_h + BitVec.ofNat 64 (8 * (t.ruleOff.getD v.toNat 0#32).toNat) ∧
        sR.cur_rp = s1'.rs_pool ∧ sR.cur_nr = t.ruleN.getD v.toNat 0#32) ∨
      (sR.cur_rm = s1'.rm2 ∧ sR.cur_rl = s1'.rl2 ∧ sR.cur_rh = s1'.rh2 ∧
        sR.cur_rp = s1'.rpool ∧
        (∀ σ : Nat → Bool, (∃ ρ, σ = cSig g ρ t.bindArr) →
          CurRRep s1'.modW σ sR.cur_nr.toNat
            (if flL.getD v.toNat 0#8 ≠ 0#8 then 2 * v.toNat + 1 else 2 * v.toNat)
            dR.rm2 dR.rl2 dR.rh2 dR.rpool) ∧
        (∀ r < sR.cur_nr.toNat, MonoSorted dR.rpool (dR.rm2.getD r 0#32).toNat) ∧
        (∀ r < sR.cur_nr.toNat,
          (dR.rpool.getD (dR.rm2.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
        monoTotalWords dR.rpool dR.rm2 sR.cur_nr.toNat ≤ s1'.rpcap.toNat))
    (hmR_ar : (arCtxMem cx sR ⋆ bytes s0.art artBytes ⋆
      cmArenaMem sR s0 top0 { t with flippedArr := flL } dR ⋆ bytes aig aigBytes ⋆ R) mR)
    (hFail : ∀ (s' : ArCtxState) (m' : Mem 64),
      (arCtxMem cx s' ⋆ region (s0.w + 776#64) (s0.wlen.toNat - 776) ⋆
        bytes aig aigBytes ⋆ bytes s0.art artBytes ⋆ R) m' → Q (false, ⟨⟩) m')
    (hkDone : ∀ (sB : ArCtxState) (dB : CmDynArrs) (mB : Mem 64),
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
      wp Γ Q X kNext mB) :
    wp Γ Q X (@Expr.call Val Cont [.bool] "ar_apply" [i64, i32] [.bool]
      (Arg.var cx, Arg.var sym, ()) fun p =>
      Expr.jnz (Arg.var p.fst) kNext (Expr.ret (Arg.imm false, ())) ) mR := by
  rcases hR_cases with ⟨hfl0, hcm, hcl, hch, hcp, hcnr⟩ |
      ⟨hcm, hcl, hch, hcp, hCurR', hCurSort', hCurOk', hCurTot'⟩
  · let off := (t.ruleOff.getD v.toNat 0#32).toNat
    have hRep0 := hRep1' (fun _ => false)
    have hv_lt1' : v.toNat < s1'.n_nets.toNat := by
      rw [show s1'.n_nets = s0.n_nets by rw [hs1'_s1, hs1_eq]]; exact hv_lt
    have hoff_cnt := (hRep0.2.2.2.2.2.2.2.2.2 v.toNat hv_lt1' hv_ne).1
    have hrsn_le : s1'.rs_n.toNat ≤ s1'.rs_cap.toNat := hRep0.2.2.1
    have hoff_m : off ≤ dR.rsM.length := by
      have := hRep0.2.2.2.2.1; rw [hrsmL, ← hrsm_eq] at this; omega
    have hoff_l : off ≤ dR.rsL.length := by
      have := hRep0.2.2.2.2.2.1; rw [hrslL, ← hrsl_eq] at this; omega
    have hoff_h : off ≤ dR.rsH.length := by
      have := hRep0.2.2.2.2.2.2.1; rw [hrshL, ← hrsh_eq] at this; omega
    let Rapply : Mem 64 → Prop :=
      aigArraysMem sR t.aig t.olit ⋆ arrayPad i32 sR.bind t.bindArr ⋆
      arrayPad i32 sR.rule_off t.ruleOff ⋆ arrayPad i32 sR.rule_n t.ruleN ⋆
      u32PadTail sR.partner t.partnerArr.length ⋆ arrayPad i8 sR.flipped flL ⋆
      arrayPad i32 sR.in_net t.inNetArr ⋆ arrayPad i32 sR.out_ref t.outRefArr ⋆
      gateScratchMem sR t.stkN t.stkP t.memoN t.memoV t.dense t.gsy t.gcl t.gch ⋆
      region (s0.w + BitVec.ofNat 64 top0) (align8 top0 - top0) ⋆
      array (t := i32) sR.rs_m (dR.rsM.take off) ⋆
      array64 sR.rs_l (dR.rsL.take off) ⋆ array64 sR.rs_h (dR.rsH.take off) ⋆
      u32PadTail sR.rs_m dR.rsM.length ⋆ u32PadTail sR.rs_pool dR.rsPool.length ⋆
      rMem sR dR.rm dR.rl dR.rh dR.rm2 dR.rl2 dR.rh2 dR.rpool ⋆
      region (sR.w + sR.top) (sR.wlen.toNat - sR.top.toNat)
    have hmR_sp : (arCtxMem cx sR ⋆ array (t := i32) sR.partner t.partnerArr ⋆
        array (t := i32) sR.cur_rm (dR.rsM.drop off) ⋆
        array64 sR.cur_rl (dR.rsL.drop off) ⋆ array64 sR.cur_rh (dR.rsH.drop off) ⋆
        array (t := i32) sR.cur_rp dR.rsPool ⋆
        tMem sR dR.tm0 dR.tm1 dR.ts0 dR.tl0 dR.th0 dR.ts1 dR.tl1 dR.th1 dR.pool0 dR.pool1 ⋆
        qMem sR dR.qm dR.qs dR.ql dR.qh dR.ix dR.ix2 dR.bx dR.vqOff dR.vq dR.vqSkip ⋆
        Rapply ⋆ bytes s0.art artBytes ⋆ bytes aig aigBytes ⋆ R) mR := by
      rw [arena_unpack_apply, d2_rsMem_unpack, d2_rs_split_at hoff_m hoff_l hoff_h] at hmR_ar
      rw [hcm, hcl, hch, hcp,
        show s1'.rs_m = sR.rs_m by rw [hsR], show s1'.rs_l = sR.rs_l by rw [hsR],
        show s1'.rs_h = sR.rs_h by rw [hsR], show s1'.rs_pool = sR.rs_pool by rw [hsR]]
      exact sep_cast hmR_ar (by dsimp only [Rapply]; ac_rfl)
    have hrsn_eq : s1'.rs_n = s2.rs_n := by rw [hs1'_s1]
    refine main_apply_step Γ hApply hb htLen hdLenR
      (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq])
      (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq])
      (by rw [hsR_s1, hs1_eq])
      (by simp only [ArCtxState.modW, show sR.spec = s0.spec by rw [hsR_s1, hs1_eq],
            show sR.n_out = s0.n_out by rw [hsR_s1, hs1_eq]])
      (by rw [hsR_s1, hs1_eq])
      (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq])
      (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq])
      (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq])
      (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq])
      (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq])
      hpcR htcR htnR hptR hixSwR (fun ρ => (hRep ρ).1)
      (fun ρ => by
        rw [hsym_val, hcnr, hrsm_eq, hrsl_eq, hrsh_eq, hrsp_eq]
        simp only [hfl0, ne_eq, not_true_eq_false, ↓reduceIte]
        exact d2_curRRep_of_rulesRep_drop (hRep ρ).2 hv_lt2 hv_ne)
      (fun r hr => by
        rw [hcnr] at hr
        have hdrop : (dR.rsM.drop off).getD r 0#32 = dR.rsM.getD (off + r) 0#32 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [hdrop, hrsm_eq, hrsp_eq]
        exact hSortRs (off + r) (by rw [← hrsn_eq]; omega))
      (fun r hr => by
        rw [hcnr] at hr
        have hdrop : (dR.rsM.drop off).getD r 0#32 = dR.rsM.getD (off + r) 0#32 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [hdrop, hrsm_eq, hrsp_eq]
        exact hOkRs (off + r) (by rw [← hrsn_eq]; omega))
      (by
        rw [hcnr, hrsm_eq, hrsp_eq]
        have h1 := d2_monoTotalWords_drop_le (pool := d0.rsPool) (rsM := d0.rsM)
          (off := off) (cnt := (t.ruleN.getD v.toNat 0#32).toNat) (n := s2.rs_n.toNat)
          (by rw [← hrsn_eq]; omega)
        omega)
      hSlR hSortR hSigR hTotR hEvR hmR_sp
      (fun sB dB mB hdB hsB hixB hrsM hrsL hrsH hrsP hrm hrl hrh hrm2 hrl2 hrh2 hrp hmB => by
        have hsB_s1 : sB = { s1 with
            pos := sB.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
            tc := sB.tc, tn := sB.tn, pc := sB.pc, ptop := sB.ptop, qn := sB.qn,
            ix := sB.ix, ix2 := sB.ix2, cur_rm := sB.cur_rm, cur_rl := sB.cur_rl,
            cur_rh := sB.cur_rh, cur_rp := sB.cur_rp, cur_nr := sB.cur_nr } := by
          rw [hsB, hsR_s1]
        exact main_fail_collapse hb htLen hs1_eq lfl hdB hsB_s1 hixB
          (cmArena_apply_rs_repack hsR hsB hcm hcl hch hcp hoff_m hoff_l hoff_h
            hrsM hrsL hrsH hrsP hrm hrl hrh hrm2 hrl2 hrh2 hrp hmB) hFail)
      (fun sB dB mB hdB hsB hixB hrsM hrsL hrsH hrsP hrm hrl hrh hrm2 hrl2 hrh2 hrp
        hpcB htcB htnB hptB hSlB hSortB hSigB hTotB hEvB hmB =>
        have hsB_s1 : sB = { s1 with
            pos := sB.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
            tc := sB.tc, tn := sB.tn, pc := sB.pc, ptop := sB.ptop, qn := sB.qn,
            ix := sB.ix, ix2 := sB.ix2, cur_rm := sB.cur_rm, cur_rl := sB.cur_rl,
            cur_rh := sB.cur_rh, cur_rp := sB.cur_rp, cur_nr := sB.cur_nr } := by
          rw [hsB, hsR_s1]
        hkDone sB dB mB hdB (hrsM.trans hrsm_eq) (hrsL.trans hrsl_eq) (hrsH.trans hrsh_eq)
          (hrsP.trans hrsp_eq) hsB_s1 hixB hpcB htcB htnB hptB
          (by rw [show sB.pos = sR.pos by rw [hsB], show sR.pos = s1'.pos by rw [hsR]])
          hSlB hSortB hSigB hTotB hEvB
          (cmArena_apply_rs_repack hsR hsB hcm hcl hch hcp hoff_m hoff_l hoff_h
            hrsM hrsL hrsH hrsP hrm hrl hrh hrm2 hrl2 hrh2 hrp hmB))
  · let Rapply : Mem 64 → Prop :=
      aigArraysMem sR t.aig t.olit ⋆ arrayPad i32 sR.bind t.bindArr ⋆
      arrayPad i32 sR.rule_off t.ruleOff ⋆ arrayPad i32 sR.rule_n t.ruleN ⋆
      u32PadTail sR.partner t.partnerArr.length ⋆ arrayPad i8 sR.flipped flL ⋆
      arrayPad i32 sR.in_net t.inNetArr ⋆ arrayPad i32 sR.out_ref t.outRefArr ⋆
      gateScratchMem sR t.stkN t.stkP t.memoN t.memoV t.dense t.gsy t.gcl t.gch ⋆
      region (s0.w + BitVec.ofNat 64 top0) (align8 top0 - top0) ⋆
      rsMem sR dR.rsM dR.rsL dR.rsH dR.rsPool ⋆
      arrayPad i32 sR.rm dR.rm ⋆ array64 sR.rl dR.rl ⋆ array64 sR.rh dR.rh ⋆
      u32PadTail sR.rm2 dR.rm2.length ⋆ u32PadTail sR.rpool dR.rpool.length ⋆
      region (sR.w + sR.top) (sR.wlen.toNat - sR.top.toNat)
    have hmR_sp : (arCtxMem cx sR ⋆ array (t := i32) sR.partner t.partnerArr ⋆
        array (t := i32) sR.cur_rm dR.rm2 ⋆ array64 sR.cur_rl dR.rl2 ⋆
        array64 sR.cur_rh dR.rh2 ⋆ array (t := i32) sR.cur_rp dR.rpool ⋆
        tMem sR dR.tm0 dR.tm1 dR.ts0 dR.tl0 dR.th0 dR.ts1 dR.tl1 dR.th1 dR.pool0 dR.pool1 ⋆
        qMem sR dR.qm dR.qs dR.ql dR.qh dR.ix dR.ix2 dR.bx dR.vqOff dR.vq dR.vqSkip ⋆
        Rapply ⋆ bytes s0.art artBytes ⋆ bytes aig aigBytes ⋆ R) mR := by
      rw [arena_unpack_apply] at hmR_ar
      dsimp only [rMem] at hmR_ar
      rw [arrayPad_u32_unfold sR.rm2 dR.rm2, arrayPad_u32_unfold sR.rpool dR.rpool] at hmR_ar
      rw [hcm, hcl, hch, hcp,
        show s1'.rm2 = sR.rm2 by rw [hsR], show s1'.rl2 = sR.rl2 by rw [hsR],
        show s1'.rh2 = sR.rh2 by rw [hsR], show s1'.rpool = sR.rpool by rw [hsR]]
      exact sep_cast hmR_ar (by dsimp only [Rapply]; ac_rfl)
    refine main_apply_step Γ hApply hb htLen hdLenR
      (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq])
      (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq])
      (by rw [hsR_s1, hs1_eq])
      (by simp only [ArCtxState.modW, show sR.spec = s0.spec by rw [hsR_s1, hs1_eq],
            show sR.n_out = s0.n_out by rw [hsR_s1, hs1_eq]])
      (by rw [hsR_s1, hs1_eq])
      (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq])
      (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq])
      (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq])
      (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq])
      (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq]) (by rw [hsR_s1, hs1_eq])
      hpcR htcR htnR hptR hixSwR (fun ρ => (hRep ρ).1)
      (fun ρ => by
        rw [hsym_val]
        have h1 := hCurR' (cSig g ρ t.bindArr) ⟨ρ, rfl⟩
        rw [show s1'.modW = s0.modW by
          simp only [ArCtxState.modW, show s1'.spec = s0.spec by rw [hs1'_s1, hs1_eq],
            show s1'.n_out = s0.n_out by rw [hs1'_s1, hs1_eq]]] at h1
        exact h1)
      hCurSort' hCurOk'
      (by
        have h1 : s1'.rpcap.toNat ≤ 4000000000 := by
          rw [show s1'.rpcap = s0.rpcap by rw [hs1'_s1, hs1_eq], hb.rpcap_eq, hb.pcap_eq]
          have := hb.cap_hi; omega
        omega)
      hSlR hSortR hSigR hTotR hEvR hmR_sp
      (fun sB dB mB hdB hsB hixB hrsM hrsL hrsH hrsP hrm hrl hrh hrm2 hrl2 hrh2 hrp hmB => by
        have hsB_s1 : sB = { s1 with
            pos := sB.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
            tc := sB.tc, tn := sB.tn, pc := sB.pc, ptop := sB.ptop, qn := sB.qn,
            ix := sB.ix, ix2 := sB.ix2, cur_rm := sB.cur_rm, cur_rl := sB.cur_rl,
            cur_rh := sB.cur_rh, cur_rp := sB.cur_rp, cur_nr := sB.cur_nr } := by
          rw [hsB, hsR_s1]
        exact main_fail_collapse hb htLen hs1_eq lfl hdB hsB_s1 hixB
          (cmArena_apply_r2_repack hsR hsB hcm hcl hch hcp
            hrsM hrsL hrsH hrsP hrm hrl hrh hrm2 hrl2 hrh2 hrp hmB) hFail)
      (fun sB dB mB hdB hsB hixB hrsM hrsL hrsH hrsP hrm hrl hrh hrm2 hrl2 hrh2 hrp
        hpcB htcB htnB hptB hSlB hSortB hSigB hTotB hEvB hmB =>
        have hsB_s1 : sB = { s1 with
            pos := sB.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
            tc := sB.tc, tn := sB.tn, pc := sB.pc, ptop := sB.ptop, qn := sB.qn,
            ix := sB.ix, ix2 := sB.ix2, cur_rm := sB.cur_rm, cur_rl := sB.cur_rl,
            cur_rh := sB.cur_rh, cur_rp := sB.cur_rp, cur_nr := sB.cur_nr } := by
          rw [hsB, hsR_s1]
        hkDone sB dB mB hdB (hrsM.trans hrsm_eq) (hrsL.trans hrsl_eq) (hrsH.trans hrsh_eq)
          (hrsP.trans hrsp_eq) hsB_s1 hixB hpcB htcB htnB hptB
          (by rw [show sB.pos = sR.pos by rw [hsB], show sR.pos = s1'.pos by rw [hsR]])
          hSlB hSortB hSigB hTotB hEvB
          (cmArena_apply_r2_repack hsR hsB hcm hcl hch hcp
            hrsM hrsL hrsH hrsP hrm hrl hrh hrm2 hrl2 hrh2 hrp hmB))

public theorem flip_cur_bundle {nOut : Nat} {g : Aig} {bindArr : List (BitVec 32)}
    {v : BitVec 32} {mlo mhi nl nh : BitVec 64}
    {rpool rm : List (BitVec 32)} {rl rh : List (BitVec 64)}
    (hm : MasksOk nOut mlo mhi)
    (hrm_len : 16 ≤ rm.length) (hrl_len : 16 ≤ rl.length) (hrh_len : 16 ≤ rh.length)
    (hrp_len : 192 ≤ rpool.length) (h2v1 : 2 * v.toNat + 1 < 2 ^ 32)
    (hcneg : coeff128 nOut nl nh = -coeff128 nOut 1#64 0#64) :
    let rpF := ((rpool.set 0 0#32).set 1 1#32).set 2 (2#32 * v + 1#32)
    let rmF := (rm.set 0 0#32).set 1 1#32
    let rlF := (rl.set 0 (1#64 &&& mlo)).set 1 nl
    let rhF := (rh.set 0 0#64).set 1 nh
    (∀ ρ, CurRRep nOut (cSig g ρ bindArr) 2 (2 * v.toNat) rmF rlF rhF rpF) ∧
    (∀ r < 2, MonoSorted rpF (rmF.getD r 0#32).toNat) ∧
    (∀ r < 2, (rpF.getD (rmF.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
    monoTotalWords rpF rmF 2 ≤ 4000000000 := by
  intro rpF rmF rlF rhF
  have hrp0 : rpF.getD 0 0#32 = 0#32 := by
    dsimp only [rpF]
    rw [getD_set_ne _ 0#32 _ (by omega), getD_set_ne _ 0#32 _ (by omega),
      d_getD_set_eq _ 0#32 _ (by omega)]
  have hrp1 : rpF.getD 1 0#32 = 1#32 := by
    dsimp only [rpF]
    rw [getD_set_ne _ 0#32 _ (by omega),
      d_getD_set_eq _ 0#32 _ (by simp only [List.length_set]; omega)]
  have hrp2 : rpF.getD 2 0#32 = BitVec.ofNat 32 (2 * v.toNat + 1) := by
    dsimp only [rpF]
    rw [d_getD_set_eq _ 0#32 _ (by simp only [List.length_set]; omega)]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 * v.toNat < 2 ^ 32), Nat.mod_eq_of_lt h2v1]
  have hrm0 : rmF.getD 0 0#32 = 0#32 := by
    dsimp only [rmF]; rw [getD_set_ne _ 0#32 _ (by omega), d_getD_set_eq _ 0#32 _ (by omega)]
  have hrm1 : rmF.getD 1 0#32 = 1#32 := by
    dsimp only [rmF]; rw [d_getD_set_eq _ 0#32 _ (by simp only [List.length_set]; omega)]
  have hrl0 : rlF.getD 0 0#64 = 1#64 &&& mlo := by
    dsimp only [rlF]; rw [getD_set_ne _ 0#64 _ (by omega), d_getD_set_eq _ 0#64 _ (by omega)]
  have hrh0 : rhF.getD 0 0#64 = 0#64 := by
    dsimp only [rhF]; rw [getD_set_ne _ 0#64 _ (by omega), d_getD_set_eq _ 0#64 _ (by omega)]
  have hrl1 : rlF.getD 1 0#64 = nl := by
    dsimp only [rlF]; rw [d_getD_set_eq _ 0#64 _ (by simp only [List.length_set]; omega)]
  have hrh1 : rhF.getD 1 0#64 = nh := by
    dsimp only [rhF]; rw [d_getD_set_eq _ 0#64 _ (by simp only [List.length_set]; omega)]
  refine ⟨fun ρ => flip_curRRep hm (cSig_odd g ρ bindArr v.toNat)
      (by simpa [rmF] using hrm_len) (by simpa [rlF] using hrl_len)
      (by simpa [rhF] using hrh_len) (by simpa [rpF] using hrp_len)
      hrp0 hrp1 hrp2 h2v1 hrm0 hrm1 hrl0 hrh0 hrl1 hrh1 hcneg,
    fun r hr => ?_, fun r hr => ?_, ?_⟩
  · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · rw [hrm0, show (0#32 : BitVec 32).toNat = 0 from rfl]
      exact monoSorted_of_le1 (by rw [hrp0]; decide)
    · rw [hrm1, show (1#32 : BitVec 32).toNat = 1 from rfl]
      exact monoSorted_of_le1 (by rw [hrp1]; decide)
  · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · rw [hrm0, show (0#32 : BitVec 32).toNat = 0 from rfl, hrp0]
      simp only [BitVec.toNat_ofNat]; omega
    · rw [hrm1, show (1#32 : BitVec 32).toNat = 1 from rfl, hrp1]
      simp only [BitVec.toNat_ofNat]; omega
  · rw [monoTotalWords, show List.range 2 = [0, 1] from rfl]
    simp only [List.getD_eq_getElem?_getD] at hrm0 hrm1 hrp0 hrp1
    simp [hrm0, hrm1, hrp0, hrp1]

public theorem wp_store_arr64_abs {Γ : T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {v : Arg Val i64} {a : Arg Val i64} {val : BitVec 64}
    {k : Expr Val Cont rs} {base : BitVec 64} {xs : List (BitVec 64)} {idx : BitVec 64}
    {R : Mem 64 → Prop} (hv : v.val = val) (ha : a.val = base + idx * 8)
    (hi : idx.toNat < xs.length) (hm : (array64 base xs ⋆ R) m)
    (hk : ∀ m', (array64 base (xs.set idx.toNat val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m := by
  have ha' : a.val = base + BitVec.ofNat 64 (8 * idx.toNat) := by
    rw [ha]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm idx.toNat 8]
  exact FC.Head.head_wp_store hv ha' (store_array64 val hi hm) hk

public theorem main_odd_flip_apply (Γ : LeanQbe.T.Env)
    (hApply : ∀ xs m Q X, arApplySpec xs m Q X → Γ "ar_apply" [i64, i32] [.bool] xs m Q X)
    {cx aig : Val i64} {v : BitVec 32} {nl nh : BitVec 64}
    {s0 s1 s2 s1' : ArCtxState} {g : Aig} {top0 : Nat} {aigBytes artBytes : List UInt8}
    {t : CmTabArrs} {flL : List (BitVec 8)} {d0 dL : CmDynArrs}
    {Rflip0 R : Mem 64 → Prop} {mF : Mem 64}
    {Q : Post [.bool]} {X : XPost} {J : Cont []}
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
    (hv_fl : (BitVec.setWidth 64 v).toNat < flL.length)
    (h2v1_lt : 2 * v.toNat + 1 < 2 ^ 32)
    (hcneg : coeff128 s1'.modW nl nh = -coeff128 s1'.modW 1#64 0#64)
    (hRflip0 : Rflip0 =
      (aigArraysMem s1' t.aig t.olit ⋆ arrayPad i32 s1'.bind t.bindArr ⋆
       arrayPad i32 s1'.rule_off t.ruleOff ⋆ arrayPad i32 s1'.rule_n t.ruleN ⋆
       u32PadTail s1'.partner t.partnerArr.length ⋆ u8PadTail s1'.flipped flL.length ⋆
       arrayPad i32 s1'.in_net t.inNetArr ⋆ arrayPad i32 s1'.out_ref t.outRefArr ⋆
       gateScratchMem s1' t.stkN t.stkP t.memoN t.memoV t.dense t.gsy t.gcl t.gch ⋆
       region (s0.w + BitVec.ofNat 64 top0) (align8 top0 - top0) ⋆
       rsMem s1' dL.rsM dL.rsL dL.rsH dL.rsPool ⋆
       u32PadTail s1'.rm dL.rm.length ⋆
       arrayPad i32 s1'.rm2 dL.rm2 ⋆ array64 s1'.rl2 dL.rl2 ⋆ array64 s1'.rh2 dL.rh2 ⋆
       u32PadTail s1'.rpool dL.rpool.length ⋆
       region (s1'.w + s1'.top) (s1'.wlen.toNat - s1'.top.toNat)))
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
    (hmF : let rpF := ((dL.rpool.set 0 0#32).set 1 1#32).set 2 (2#32 * v + 1#32)
      let rmF := (dL.rm.set 0 0#32).set 1 1#32
      let rlF := (dL.rl.set 0 (1#64 &&& s1'.mlo)).set 1 nl
      let rhF := (dL.rh.set 0 0#64).set 1 nh
      let sF : ArCtxState := { s1' with
        cur_rm := s1'.rm, cur_rl := s1'.rl, cur_rh := s1'.rh,
        cur_rp := s1'.rpool, cur_nr := 2#32 }
      (arCtxMem cx sF ⋆ array (t := i8) sF.flipped flL ⋆ array (t := i32) sF.rm rmF ⋆
        array64 sF.rl rlF ⋆ array64 sF.rh rhF ⋆ array (t := i32) sF.rpool rpF ⋆
        array (t := i32) sF.partner t.partnerArr ⋆
        tMem sF dL.tm0 dL.tm1 dL.ts0 dL.tl0 dL.th0 dL.ts1 dL.tl1 dL.th1 dL.pool0 dL.pool1 ⋆
        qMem sF dL.qm dL.qs dL.ql dL.qh dL.ix dL.ix2 dL.bx dL.vqOff dL.vq dL.vqSkip ⋆
        Rflip0 ⋆ bytes s0.art artBytes ⋆ bytes aig aigBytes ⋆ R) mF)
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
    let kTrue := Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var cx, Arg.imm 136, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var ld, Arg.var p.fst, ()) } fun p =>
            Expr.let_
              { sig := [i32], code := OpCode.trunc 32 8,
                args := (Arg.imm 1, ()) } fun pv =>
              Expr.store (Arg.var pv.fst) (Arg.var p.fst) (Expr.jump J ())
    wp Γ Q X (@Expr.call Val Cont [.bool] "ar_apply" [i64, i32] [.bool]
      (Arg.var cx, Arg.var (2#32 * v), ()) fun p =>
      Expr.jnz (Arg.var p.fst) kTrue (Expr.ret (Arg.imm false, ())) ) mF := by
  have hrm_l16 : 16 ≤ dL.rm.length := by rw [CmDynArrs.len_rm hdL]; exact hb.cap_lo
  have hrl_l16 : 16 ≤ dL.rl.length := by rw [CmDynArrs.len_rl hdL]; exact hb.cap_lo
  have hrh_l16 : 16 ≤ dL.rh.length := by rw [CmDynArrs.len_rh hdL]; exact hb.cap_lo
  have hrp_l192 : 192 ≤ dL.rpool.length := by
    rw [CmDynArrs.len_rpool hdL]; have := hb.cap_lo; omega
  let rpF := ((dL.rpool.set 0 0#32).set 1 1#32).set 2 (2#32 * v + 1#32)
  let rmF := (dL.rm.set 0 0#32).set 1 1#32
  let rlF := (dL.rl.set 0 (1#64 &&& s1'.mlo)).set 1 nl
  let rhF := (dL.rh.set 0 0#64).set 1 nh
  let sF : ArCtxState := { s1' with
    cur_rm := s1'.rm, cur_rl := s1'.rl, cur_rh := s1'.rh,
    cur_rp := s1'.rpool, cur_nr := 2#32 }
  have hsF_1 : sF = { s1' with
      cur_rm := s1'.rm, cur_rl := s1'.rl, cur_rh := s1'.rh,
      cur_rp := s1'.rpool, cur_nr := 2#32 } := rfl
  have hsF_s1 : sF = { s1 with
      pos := sF.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
      tc := sF.tc, tn := sF.tn, pc := sF.pc, ptop := sF.ptop, qn := sF.qn,
      ix := sF.ix, ix2 := sF.ix2, cur_rm := sF.cur_rm, cur_rl := sF.cur_rl,
      cur_rh := sF.cur_rh, cur_rp := sF.cur_rp, cur_nr := sF.cur_nr } := by
    dsimp only [sF]; rw [hs1'_s1]
  let dF : CmDynArrs := { dL with rm := rmF, rl := rlF, rh := rhF, rpool := rpF }
  have lrmF : rmF.length = dL.rm.length := by simp [rmF]
  have lrlF : rlF.length = dL.rl.length := by simp [rlF]
  have lrhF : rhF.length = dL.rh.length := by simp [rhF]
  have lrpF : rpF.length = dL.rpool.length := by simp [rpF]
  have hdLenF : dF.LenOk s0.qcap.toNat := d_LenOk_flip hdL lrmF lrlF lrhF lrpF
  have h2v_eq : (2#32 * v).toNat = 2 * v.toNat := by
    rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hcneg' : coeff128 s0.modW nl nh = -coeff128 s0.modW 1#64 0#64 := by
    rw [show s1'.modW = s0.modW by
      simp only [ArCtxState.modW, show s1'.spec = s0.spec by rw [hs1'_s1, hs1_eq],
        show s1'.n_out = s0.n_out by rw [hs1'_s1, hs1_eq]]] at hcneg
    exact hcneg
  have ⟨hCurRF, hCurSortF, hCurOkF, hCurTotF⟩ := flip_cur_bundle (g := g)
    (bindArr := t.bindArr) (v := v) hb.masks hrm_l16 hrl_l16 hrh_l16 hrp_l192
    h2v1_lt hcneg'
  let RcurF : Mem 64 → Prop := array (t := i8) sF.flipped flL ⋆ Rflip0
  have hmF_sp : (arCtxMem cx sF ⋆ array (t := i32) sF.partner t.partnerArr ⋆
      array (t := i32) sF.cur_rm rmF ⋆ array64 sF.cur_rl rlF ⋆
      array64 sF.cur_rh rhF ⋆ array (t := i32) sF.cur_rp rpF ⋆
      tMem sF dF.tm0 dF.tm1 dF.ts0 dF.tl0 dF.th0 dF.ts1 dF.tl1 dF.th1 dF.pool0 dF.pool1 ⋆
      qMem sF dF.qm dF.qs dF.ql dF.qh dF.ix dF.ix2 dF.bx dF.vqOff dF.vq dF.vqSkip ⋆
      RcurF ⋆ bytes s0.art artBytes ⋆ bytes aig aigBytes ⋆ R) mF := by
    dsimp only [RcurF, sF, dF, rmF, rlF, rhF, rpF] at hmF ⊢
    exact sep_cast hmF (by ac_rfl)
  refine main_apply_step Γ hApply hb htLen hdLenF (sA := sF)
    (by rw [hsF_s1, hs1_eq]) (by rw [hsF_s1, hs1_eq]) (by rw [hsF_s1, hs1_eq])
    (by rw [hsF_s1, hs1_eq]) (by rw [hsF_s1, hs1_eq]) (by rw [hsF_s1, hs1_eq])
    (by rw [hsF_s1, hs1_eq])
    (by simp only [ArCtxState.modW, show sF.spec = s0.spec by rw [hsF_s1, hs1_eq],
          show sF.n_out = s0.n_out by rw [hsF_s1, hs1_eq]])
    (by rw [hsF_s1, hs1_eq])
    (by rw [hsF_s1, hs1_eq]) (by rw [hsF_s1, hs1_eq]) (by rw [hsF_s1, hs1_eq])
    (by rw [hsF_s1, hs1_eq]) (by rw [hsF_s1, hs1_eq]) (by rw [hsF_s1, hs1_eq])
    (by rw [hsF_s1, hs1_eq]) (by rw [hsF_s1, hs1_eq]) (by rw [hsF_s1, hs1_eq])
    (by rw [hsF_s1, hs1_eq]) (by rw [hsF_s1, hs1_eq]) (by rw [hsF_s1, hs1_eq])
    (by rw [hsF_s1, hs1_eq]) (by rw [hsF_s1, hs1_eq]) (by rw [hsF_s1, hs1_eq])
    hpcL htcL htnL hptL hixSw1' (fun ρ => (hRep ρ).1)
    (fun ρ => by
      dsimp only [rmF, rlF, rhF, rpF]
      rw [h2v_eq, show sF.cur_nr.toNat = 2 from rfl,
        show s1'.mlo = s0.mlo by rw [hs1'_s1, hs1_eq]]
      exact hCurRF ρ)
    (by dsimp only [rpF, rmF]; rw [show sF.cur_nr.toNat = 2 from rfl]; exact hCurSortF)
    (by dsimp only [rpF, rmF]; rw [show sF.cur_nr.toNat = 2 from rfl]; exact hCurOkF)
    (by dsimp only [rpF, rmF]; rw [show sF.cur_nr.toNat = 2 from rfl]; exact hCurTotF)
    (by dsimp only [dF]; exact hSlL) (by dsimp only [dF]; exact hSortL)
    (by dsimp only [dF]; exact hSigL) (by dsimp only [dF]; exact hTotL)
    (fun ρ => by dsimp only [dF]; exact hEvL ρ) hmF_sp
    (fun sB dB mB hdB hsB hixB hrsM hrsL hrsH hrsP hrmB hrlB hrhB
      hrm2B hrl2B hrh2B hrpB hmB => by
      have hsB_s1 : sB = { s1 with
          pos := sB.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
          tc := sB.tc, tn := sB.tn, pc := sB.pc, ptop := sB.ptop, qn := sB.qn,
          ix := sB.ix, ix2 := sB.ix2, cur_rm := sB.cur_rm, cur_rl := sB.cur_rl,
          cur_rh := sB.cur_rh, cur_rp := sB.cur_rp, cur_nr := sB.cur_nr } := by
        rw [hsB, hsF_s1]
      have hmB_ar := cmArena_apply_r1_repack (cx := cx) (aig := aig) (s0 := s0) (top0 := top0)
        (aigBytes := aigBytes) (artBytes := artBytes) (t := t)
        (flL := flL) (flB := flL) (dF := dF) (dB := dB) (R := R)
        hsF_1 hsB rfl hrsM hrsL hrsH hrsP hrmB hrlB hrhB hrm2B hrl2B hrh2B hrpB
        (by
          dsimp only [RcurF] at hmB
          rw [hRflip0] at hmB
          dsimp only [dF]
          rw [lrmF, lrpF]
          exact sep_cast hmB (by ac_rfl))
      exact main_fail_collapse hb htLen hs1_eq lfl hdB hsB_s1 hixB hmB_ar hFail)
    (fun sB dB mB hdB hsB hixB hrsM hrsL hrsH hrsP hrmB hrlB hrhB
      hrm2B hrl2B hrh2B hrpB hpcB htcB htnB hptB hSlB hSortB hSigB hTotB hEvB hmB => by
      have hmB_fl : (arCtxMem cx sB ⋆ array (t := i8) sB.flipped flL ⋆
          (array (t := i32) sB.partner t.partnerArr ⋆
           array (t := i32) sB.cur_rm rmF ⋆ array64 sB.cur_rl rlF ⋆
           array64 sB.cur_rh rhF ⋆ array (t := i32) sB.cur_rp rpF ⋆
           tMem sB dB.tm0 dB.tm1 dB.ts0 dB.tl0 dB.th0 dB.ts1 dB.tl1 dB.th1
             dB.pool0 dB.pool1 ⋆
           qMem sB dB.qm dB.qs dB.ql dB.qh dB.ix dB.ix2 dB.bx dB.vqOff dB.vq
             dB.vqSkip ⋆
           Rflip0 ⋆ bytes s0.art artBytes ⋆ bytes aig aigBytes ⋆ R)) mB := by
        dsimp only [RcurF] at hmB
        rw [show sF.flipped = sB.flipped by rw [hsB]] at hmB
        exact sep_cast hmB (by ac_rfl)
      ar_hsteps_nogrp
      let flB := flL.set (BitVec.setWidth 64 v).toNat 1#8
      have lflB : flB.length = t.flippedArr.length := by simp [flB, lfl]
      have hsB_s1 : sB = { s1 with
          pos := sB.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
          tc := sB.tc, tn := sB.tn, pc := sB.pc, ptop := sB.ptop, qn := sB.qn,
          ix := sB.ix, ix2 := sB.ix2, cur_rm := sB.cur_rm, cur_rl := sB.cur_rl,
          cur_rh := sB.cur_rh, cur_rp := sB.cur_rp, cur_nr := sB.cur_nr } := by
        rw [hsB, hsF_s1]
      have hmB_ar := cmArena_apply_r1_repack (cx := cx) (aig := aig) (s0 := s0) (top0 := top0)
        (aigBytes := aigBytes) (artBytes := artBytes) (t := t)
        (flL := flL) (flB := flB) (dF := dF) (dB := dB) (R := R)
        hsF_1 hsB (lflB.trans lfl.symm)
        hrsM hrsL hrsH hrsP hrmB hrlB hrhB hrm2B hrl2B hrh2B hrpB
        (by
          have hmB_next : (array (t := i8) sB.flipped
              (flL.set (BitVec.setWidth 64 v).toNat 1#8) ⋆ _) _ := ‹_›
          rw [hRflip0, show sB.flipped = sF.flipped by rw [hsB]] at hmB_next
          dsimp only [dF, flB]
          rw [lrmF, lrpF]
          exact sep_cast hmB_next (by ac_rfl))
      exact hkJ sB flB dB _ lflB hdB (hrsM.trans hrsm_eq) (hrsL.trans hrsl_eq)
        (hrsH.trans hrsh_eq) (hrsP.trans hrsp_eq) hsB_s1 hixB hpcB htcB htnB hptB
        (by rw [show sB.pos = sF.pos by rw [hsB]]) hSlB hSortB hSigB hTotB hEvB hmB_ar)

end LeanQbe.T.Examples.Arisca.Proofs.Driver
