/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.FsmChHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `srv_send_hrr` (`Proofs.Ssl.Tls13Server.srv_send_hrr`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem evpMdRo_lookup {ro : RoState} (hMd : EvpMdRo ro) (c : Tls13Cipher) :
    ∃ mdPtr, ro.addr (evpMdSym c.hash) = some mdPtr ∧ mdPtr ≠ 0#64 := by
  cases hc : c.hash with
  | sha256 => obtain ⟨p, _, _, ha, hn, _⟩ := hMd.1; exact ⟨p, ha, hn⟩
  | sha384 => obtain ⟨p, _, _, ha, hn, _⟩ := hMd.2; exact ⟨p, ha, hn⟩

private theorem sidLen_or_hrr_bits {sidLen : BitVec 64} (hle : sidLen.toNat ≤ 32) :
    ((sidLen ||| 0x100#64) &&& 0xff#64).toNat = sidLen.toNat ∧
    decide ((((sidLen ||| 0x100#64) >>> 8) &&& 1#64) ≠ 0#64) = true := by
  have hlt : sidLen.toNat < 256 := by omega
  have h1 : (sidLen ||| 0x100#64) &&& 0xff#64 = sidLen := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    by_cases h8 : i < 8
    · have h256 : (0x100#64 : BitVec 64).getLsbD i = false := by
        simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
          show (0x100 : Nat) = 2 ^ 8 from rfl, Nat.testBit_two_pow,
          decide_eq_false (show 8 ≠ i by omega)]
      have hff : (0xff#64 : BitVec 64).getLsbD i = true := by
        simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
          show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one, decide_eq_true h8]
      rw [h256, hff, Bool.or_false, Bool.and_true]
    · have hff : (0xff#64 : BitVec 64).getLsbD i = false := by
        simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
          show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one,
          decide_eq_false (show ¬ i < 8 by omega)]
      have hsid : sidLen.getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
        exact Nat.testBit_lt_two_pow (by
          have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega); omega)
      rw [hff, Bool.and_false, hsid]
  have h2 : (((sidLen ||| 0x100#64) >>> 8) &&& 1#64) ≠ 0#64 := by
    intro h0
    have hb := congrArg (fun x : BitVec 64 => x.getLsbD 0) h0
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_ofNat, show (0 : Nat) < 64 by decide, show (8 : Nat) < 64 by decide,
      decide_true, Bool.true_and, Nat.add_zero] at hb
    have h100 : Nat.testBit 0x100 8 = true := by decide
    have h1b : Nat.testBit 1 0 = true := by decide
    have h0b : Nat.testBit 0 0 = false := by decide
    rw [h100, h1b, h0b, Bool.or_true, Bool.true_and] at hb
    nomatch hb
  exact ⟨congrArg BitVec.toNat h1, decide_eq_true h2⟩

private theorem same_dom_ctx_tr_out {ctxPtr outPtr outLenPtr : BitVec 64} {outCap : Nat}
    {cA cB : SSL_SERVER_CTX} {tbA tbB : List UInt8} {mR mA mB : Mem 64}
    (hbuf : cA.hs.transcript.buffer = cB.hs.transcript.buffer)
    (htb : cA.hs.transcript.buffer ≠ 0#64 → tbA.length = tbB.length)
    (hA : (Eq (cA.At ctxPtr) ⋆ TrBufMem cA.hs.transcript tbA ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ region outLenPtr 8 ⋆ Eq mR) mA)
    (hB : (Eq (cB.At ctxPtr) ⋆ TrBufMem cB.hs.transcript tbB ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ region outLenPtr 8 ⋆ Eq mR) mB) :
    ∀ k, k ∈ mA ↔ k ∈ mB :=
  sep_same_dom_srv (A1 := Eq (cA.At ctxPtr)) (A2 := Eq (cB.At ctxPtr))
    (B1 := TrBufMem cA.hs.transcript tbA ⋆
      ((if outPtr = 0#64 then emp else region outPtr outCap) ⋆ (region outLenPtr 8 ⋆ Eq mR)))
    (B2 := TrBufMem cB.hs.transcript tbB ⋆
      ((if outPtr = 0#64 then emp else region outPtr outCap) ⋆ (region outLenPtr 8 ⋆ Eq mR)))
    (fun _ _ h1 h2 => by
      subst h1; subst h2; exact at_same_dom_of_len_srv (by simp [SSL_SERVER_CTX.toBytes_length]))
    (fun _ _ h1 h2 => sep_same_dom_srv (trBufMem_same_dom_srv hbuf htb)
      (fun _ _ h1 h2 => sep_same_dom_srv (fun _ _ ha hb => by
          by_cases h0 : outPtr = 0#64
          · rw [ite_eq_left h0] at ha hb
            rw [emp_iff.mp ha, emp_iff.mp hb]; exact fun _ => Iff.rfl
          · rw [ite_eq_right h0] at ha hb; exact region_same_dom_srv ha hb)
        (fun _ _ h1 h2 => sep_same_dom_srv (fun _ _ => region_same_dom_srv) eq_same_dom_srv h1 h2)
        h1 h2) h1 h2)
    (by fperm hA) (by fperm hB)

private theorem srvOutSliceMem_empty_hrr {outPtr outLenPtr : BitVec 64} {outCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((if outPtr = 0#64 then emp else region outPtr outCap) ⋆
      cell64 outLenPtr 0#64 ⋆ F) m) :
    (SrvOutSliceMem outPtr outLenPtr outCap [] ⋆ F) m := by
  unfold SrvOutSliceMem
  by_cases h0 : outPtr = 0#64
  · rw [ite_eq_left h0] at hm ⊢; fperm hm
  · rw [ite_eq_right h0] at hm ⊢
    simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
    rw [show Eq (([] : List UInt8).At outPtr) = emp from bytes_nil_eq_emp outPtr]
    fperm hm

private theorem srvCtxMatchesPure_failClosed_hrr {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {trX : SSL_TRANSCRIPT} {hsBufBs trBuf trBuf' : List UInt8}
    {st : SrvPureState} (alert : BitVec 32)
    (hDead : st.dead = false)
    (hM : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hTrBuf : trX.buffer = ctx.hs.transcript.buffer)
    (hTrCap : trX.buffer_cap = ctx.hs.transcript.buffer_cap)
    (hTrL : ctx.hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBuf.length) :
    let ctxCur := (ctx.set_in_len 0#64).set_hs (ctx.hs.set_transcript trX)
    SrvCtxMatchesPure ro ctxPtr (srvCtxFailClosed ctxCur alert) hsBufBs trBuf'
      (srvFailPure st alert) := by
  rcases hM with ⟨_, hSendCcs, _, _, _, hInHs, hIsSrv, hHrr, hFinV, hCcs, hCid, hGrp, hHL, hKL,
    hSidL, hSid, hRand, _, _, _, _, _, _, _, _, hEmp, hWarn, hConsec, hPeerAl, _, hUnp, hHsEn,
    hHsBuf, hWcap, hWlim, _, _, _, _, hTrWf0, _, _⟩
  have hTrWf := hTrWf0 hDead
  refine ⟨rfl, hSendCcs, rfl, rfl, (by decide : decide (1#8 ≠ 0#8) = true), hInHs, hIsSrv, hHrr,
    hFinV, hCcs, hCid, hGrp, hHL,
    hKL, hSidL, hSid, hRand, c0ArrToByteList_zero 32, c0ArrToByteList_zero 32,
    c0ArrToByteList_zero 65, c0ArrToByteList_zero 32, c0ArrToByteList_zero 65,
    c0ArrToByteList_zero 32, (fun _ h => by cases h), (fun _ h => by cases h),
    hEmp, hWarn, hConsec, hPeerAl, rfl, hUnp, hHsEn, hHsBuf, hWcap, hWlim,
    rfl, (fun _ _ _ h => by cases h), rfl, (fun _ _ _ h => by cases h),
    (fun h => by cases h), (fun _ => ⟨?_, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩),
    (fun ⟨_, h⟩ => by cases h)⟩
  unfold TrBufWf; dsimp only [srvCtxFailClosed, hsFailClosed,
    SSL_SERVER_CTX.set_srv_state, SSL_SERVER_CTX.set_hs, SSL_HANDSHAKE.set_transcript]
  by_cases hb0 : ctx.hs.transcript.buffer = 0#64
  · left; exact hTrBuf.trans hb0
  · right
    rcases hTrWf.2.1 with h0 | ⟨hcap, _, hmax⟩
    · exact absurd h0 hb0
    · refine ⟨hTrCap.trans (hcap.trans (by rw [hTrL hb0])), Nat.zero_le _, ?_⟩
      rw [hTrL hb0]; exact hmax

private theorem srvCtxMatchesPure_hrr_ok {ro : RoState} {ctxPtr : BitVec 64}
    {ctx ctxF : SSL_SERVER_CTX} {c : Tls13Cipher} {bt' : BufferedTranscript}
    {hsBufBs trBuf trBuf' : List UInt8} {st : SrvPureState} {ccsOpt : List UInt8}
    (hDead : st.dead = false)
    (hM : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hCcsOpt : ccsOpt = if st.sendCcs ∧ !st.ccsSent then ccsRecordBytes else [])
    (hSrvSt : ctxF.srv_state = 1#32) (hSendCcs : ctxF.send_ccs = ctx.send_ccs)
    (hHsSt : ctxF.hs.state = ctx.hs.state) (hWait : ctxF.hs.wait = ctx.hs.wait)
    (hHsDead : ctxF.hs.dead = ctx.hs.dead) (hInHs : ctxF.hs.in_handshake = ctx.hs.in_handshake)
    (hIsSrv : ctxF.hs.is_server = ctx.hs.is_server) (hHrr : ctxF.hs.hrr_received = 1#8)
    (hFinV : ctxF.hs.finished_verified = ctx.hs.finished_verified)
    (hCcs : decide (ctxF.hs.ccs_sent ≠ 0#8) = (st.ccsSent || !ccsOpt.isEmpty))
    (hCid : ctxF.hs.cipher_id = ctx.hs.cipher_id)
    (hGrp : ctxF.hs.selected_group = ctx.hs.selected_group)
    (hHL : ctxF.hs.hash_len = ctx.hs.hash_len) (hKL : ctxF.hs.key_len = ctx.hs.key_len)
    (hSidL : ctxF.hs.legacy_session_id_len = ctx.hs.legacy_session_id_len)
    (hSid : ctxF.hs.legacy_session_id = ctx.hs.legacy_session_id)
    (hRand : ctxF.hs.server_random = ctx.hs.server_random)
    (hPriv : ctxF.hs.ecdhe_private = ctx.hs.ecdhe_private)
    (hPubX : ctxF.hs.ecdhe_public = ctx.hs.ecdhe_public)
    (hPubP : ctxF.hs.ecdhe_public_p256 = ctx.hs.ecdhe_public_p256)
    (hPeerX : ctxF.hs.peer_pubkey = ctx.hs.peer_pubkey)
    (hPeerP : ctxF.hs.peer_ecdhe_p256 = ctx.hs.peer_ecdhe_p256)
    (hSh : ctxF.hs.ecdhe_shared = ctx.hs.ecdhe_shared)
    (hSec : ctxF.hs.secret = ctx.hs.secret)
    (hChs : ctxF.hs.client_handshake_secret = ctx.hs.client_handshake_secret)
    (hShs : ctxF.hs.server_handshake_secret = ctx.hs.server_handshake_secret)
    (hCts : ctxF.hs.client_traffic_secret_0 = ctx.hs.client_traffic_secret_0)
    (hSts : ctxF.hs.server_traffic_secret_0 = ctx.hs.server_traffic_secret_0)
    (hRes : ctxF.hs.resumption_master_secret = ctx.hs.resumption_master_secret)
    (hEvd : ctxF.hs.expected_verify_data = ctx.hs.expected_verify_data)
    (hEmp : ctxF.hs.empty_record_count = ctx.hs.empty_record_count)
    (hWarn : ctxF.hs.warning_alert_count = ctx.hs.warning_alert_count)
    (hConsec : ctxF.hs.consec_ccs_count = ctx.hs.consec_ccs_count)
    (hPeerAl : ctxF.hs.peer_alert_received = ctx.hs.peer_alert_received)
    (hLastAl : ctxF.hs.last_alert = ctx.hs.last_alert)
    (hUnp : ctxF.hs.hs_has_unprocessed = ctx.hs.hs_has_unprocessed)
    (hBufP : SrvCtxBufPreserved ctxF ctx) (hLenP : ctxF.hs.hs_buf_len = ctx.hs.hs_buf_len)
    (hRdA : ctxF.hs.read_aead = ctx.hs.read_aead) (hWrA : ctxF.hs.write_aead = ctx.hs.write_aead)
    (hTrWf' : SrvTrWf ro ctxPtr ctxF.hs bt' (some c) trBuf') :
    SrvCtxMatchesPure ro ctxPtr ctxF hsBufBs trBuf'
      { st with
        srvState := 1#32, hrrReceived := true,
        ccsSent := st.ccsSent || !ccsOpt.isEmpty, bt := bt', btCid? := some c } := by
  let _ := hCcsOpt
  rcases hM with ⟨_, hSend0, hSt0, hWt0, hDd0, hIn0, hSrv0, _, hFv0, _, hCid0, hGrp0, hHL0, hKL0,
    hSL0, hSd0, hRn0, hPr0, hPX0, hPP0, hPeX0, hPeP0, hSh0, hSecs0, hRes0, hEm0, hWa0, hCo0, hPa0,
    hLa0, hUn0, hEn0, hHB0, hWc0, hWl0, hRa0, hRs0, hWaA0, hWs0, _, _, hWip0⟩
  have hWlimEq : srvWlim ctxF.hs = srvWlim ctx.hs := by
    unfold srvWlim; rw [hBufP.1.2.2.2.1, hBufP.1.2.2.2.2.1, hBufP.1.2.2.2.2.2.1]
  refine ⟨hSrvSt, hSendCcs ▸ hSend0, hHsSt ▸ hSt0, hWait ▸ hWt0, hHsDead ▸ hDd0, hInHs ▸ hIn0,
    hIsSrv ▸ hSrv0, (by rw [hHrr]; exact (by decide : decide (1#8 ≠ 0#8) = true)),
    hFinV ▸ hFv0, hCcs, hCid ▸ hCid0, hGrp ▸ hGrp0,
    hHL ▸ hHL0, hKL ▸ hKL0, hSidL ▸ hSL0, hSid ▸ hSd0, hRand ▸ hRn0, hPriv ▸ hPr0, hPubX ▸ hPX0,
    hPubP ▸ hPP0, hPeerX ▸ hPeX0, hPeerP ▸ hPeP0, hSh ▸ hSh0,
    (fun secs hs => by rw [hSec, hChs, hShs, hCts, hSts]; exact hSecs0 secs hs),
    (fun r hr => by rw [hRes]; exact hRes0 r hr),
    hEmp ▸ hEm0, hWarn ▸ hWa0, hConsec ▸ hCo0, hPeerAl ▸ hPa0, hLastAl ▸ hLa0, hUnp ▸ hUn0,
    (by rw [hBufP.1.2.2.2.2.2.1, hBufP.1.2.2.2.2.2.2.1]; exact hEn0),
    (by rw [hBufP.1.2.2.2.2.2.2.1, hLenP]; exact hHB0),
    (by rw [hBufP.1.2.2.2.2.1]; exact hWc0), hWlimEq.trans hWl0,
    hRdA ▸ hRa0, (fun c k s h => hRdA ▸ hRs0 c k s h),
    hWrA ▸ hWaA0, (fun c k s h => hWrA ▸ hWs0 c k s h),
    (fun _ => hTrWf'), (fun h => absurd (hDead.symm.trans h) (by decide)),
    (fun h => by
      obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hWip0 h
      exact ⟨hEvd ▸ w1, hSec ▸ w2, hChs ▸ w3, hShs ▸ w4, hPriv ▸ w5, hSh ▸ w6⟩)⟩

private theorem tr_eq_of_at_eq {trPtr : BitVec 64} {tr1 tr2 : SSL_TRANSCRIPT}
    (h : tr1.At trPtr = tr2.At trPtr) : tr1 = tr2 := by
  have h1L := SSL_TRANSCRIPT.toBytes_length tr1
  have h2L := SSL_TRANSCRIPT.toBytes_length tr2
  have htb : tr1.toBytes = tr2.toBytes := by
    apply List.ext_getElem (by omega)
    intro i hi1 hi2
    have hl1 := load_byte_off_ro RoState.empty trPtr tr1.toBytes 248 i emp (tr1.At trPtr)
      h1L (by omega) (by decide) (by rw [sep_emp])
    have hl2 := load_byte_off_ro RoState.empty trPtr tr2.toBytes 248 i emp (tr2.At trPtr)
      h2L (by omega) (by decide) (by rw [sep_emp])
    rw [h] at hl1; rw [hl1] at hl2
    exact UInt8.toBitVec_inj.mp (Option.some.inj hl2)
  rw [← SSL_TRANSCRIPT.fromBytes_toBytes tr1, ← SSL_TRANSCRIPT.fromBytes_toBytes tr2, htb]

private theorem wpRoInd_with_mem_hrr {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {e : Expr Val Cont rs} {m : Mem 64} {P : Mem 64 → Prop}
    (hm : P m) (k : ∀ m', P m' → wpRoInd ro Γ Ψ Q X e m') :
    wpRoInd ro Γ Ψ Q X e m := k m hm

private theorem ccs_region_split6 (p : BitVec 64) {n : Nat} (hn : 6 ≤ n) (hmax : n ≤ 2 ^ 64) :
    region p n =
      (region p 1 ⋆ region (p + 1#64) 1 ⋆ region (p + 2#64) 1 ⋆ region (p + 3#64) 1 ⋆
        region (p + 4#64) 1 ⋆ region (p + 5#64) 1 ⋆ region (p + 6#64) (n - 6)) := by
  have h := regionList_eq p [1, 1, 1, 1, 1, 1, n - 6] (by simp; omega)
  dsimp only [regionList, List.sum_cons, List.sum_nil] at h
  simp only [bv64_add_ofNat_srv, sep_emp] at h
  have hsum : 1 + (1 + (1 + (1 + (1 + (1 + (n - 6 + 0)))))) = n := by omega
  rw [hsum] at h
  change (region p 1 ⋆ (region (p + 1#64) 1 ⋆ (region (p + 2#64) 1 ⋆ (region (p + 3#64) 1 ⋆
    (region (p + 4#64) 1 ⋆ (region (p + 5#64) 1 ⋆ region (p + 6#64) (n - 6))))))) = region p n at h
  rw [← h]; funext m; exact propext ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩

private theorem pack_ccs6_bytes (p : BitVec 64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i8) p 20#8 ⋆ cell (t := i8) (p + 1#64) 3#8 ⋆
      cell (t := i8) (p + 2#64) 3#8 ⋆ cell (t := i8) (p + 3#64) 0#8 ⋆
      cell (t := i8) (p + 4#64) 1#8 ⋆ cell (t := i8) (p + 5#64) 1#8 ⋆ F) m) :
    (Eq (ccsRecordBytes.At p) ⋆ F) m := by
  have hc : ccsRecordBytes = [20, 3, 3, 0, 1, 1] := rfl
  change (bytes p ccsRecordBytes ⋆ F) m
  rw [hc, bytes_cons_eq_cell_i8 _ _ _ (by decide), bytes_cons_eq_cell_i8 _ _ _ (by decide),
    bytes_cons_eq_cell_i8 _ _ _ (by decide), bytes_cons_eq_cell_i8 _ _ _ (by decide),
    bytes_cons_eq_cell_i8 _ _ _ (by decide), bytes_cons_eq_cell_i8 _ _ _ (by decide),
    bytes_nil_eq_emp]
  simp only [bv64_add_ofNat_srv, sep_emp]
  framecalc using hm

private theorem srv_hrr_init_hash_step (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hTrInitHash : Γ.Has "bssl_transcript_init_hash" (bsslTranscriptInitHashSpec ro))
    {ctxPtr outPtr outLenPtr : BitVec 64} {outCap : Nat}
    {ctx1 : SSL_SERVER_CTX} {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    {chBs trBuf : List UInt8} {m1 mR : Mem 64} {Q : Post [i32]} {X : XPost}
    {k : Tup Val [i32] → Expr Val Cont [i32]}
    (hCtxV : CtxPtrValid ctxPtr) (hTrWf : SrvTrWf ro ctxPtr ctx1.hs bt cid? trBuf)
    (hEvpMd : EvpMdRo ro) (hDisj1 : m1.inter ro.mem = ∅)
    (hCidRel : ∀ c, cipherIdToCipher? ctx1.hs.cipher_id = some c →
      ((cid? = none ∧ bt.md? = none) ∨ (cid? = some c ∧ bt.md? = some c.hash)) ∧
      bt.buffer.length + bt.hashedMsgs.length + chBs.length + 256 < maxHashMsgBytes c.hash)
    (hm1 : (Eq (ctx1.At ctxPtr) ⋆ TrBufMem ctx1.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
      cell64 outLenPtr 0#64 ⋆ Eq mR) m1)
    (hFailK : (bt.err = true ∨ cipherIdToCipher? ctx1.hs.cipher_id = none) →
      wpRoInd ro Γ Ψ Q X (k (0#32, ())) m1)
    (hOkK : ∀ (c : Tls13Cipher) (tr1 : SSL_TRANSCRIPT) (bt1 : BufferedTranscript)
      (trBuf1 : List UInt8) (m2 : Mem 64),
      cipherIdToCipher? ctx1.hs.cipher_id = some c →
      bt.err = false → bt1 = (bt.initHash (UInt16.ofBitVec ctx1.hs.cipher_id)).2 →
      bt1.err = false → bt1.md? = some c.hash →
      bt1.bufferCap = bt.bufferCap →
      bt1.hashedMsgs.length + chBs.length + 256 < maxHashMsgBytes c.hash →
      tr1.buffer = ctx1.hs.transcript.buffer →
      tr1.buffer_cap = ctx1.hs.transcript.buffer_cap →
      (ctx1.hs.transcript.buffer ≠ 0#64 → trBuf1.length = trBuf.length) →
      SrvTrWf ro ctxPtr (ctx1.hs.set_transcript tr1) bt1 (some c) trBuf1 →
      m2.inter ro.mem = ∅ →
      (Eq ((ctx1.set_hs (ctx1.hs.set_transcript tr1)).At ctxPtr) ⋆
        TrBufMem ctx1.hs.transcript trBuf1 ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
        cell64 outLenPtr 0#64 ⋆ Eq mR) m2 →
      wpRoInd ro Γ Ψ Q X (k (1#32, ())) m2) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i16]) (bs := [i32]) "bssl_transcript_init_hash"
        (Arg.var (ctxPtr + 48#64), Arg.var ctx1.hs.cipher_id, ()) k) m1 := by
  have hTrNN : ctxPtr + 48#64 ≠ 0#64 := ptr_add_ne_zero hCtxV.1 hCtxV.2 (by decide)
  have hsp := ctx_split_tr_fch ctxPtr ctx1 (by fperm hm1)
  have htrSt := hTrWf.1
  let OutReg : Mem 64 → Prop := if outPtr = 0#64 then emp else region outPtr outCap
  let Fbase : Mem 64 → Prop :=
    Eq ((ctx1.hs.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
    Eq ((ctx1.hs.toBytes.take 48).At ctxPtr) ⋆
    Eq ((ctx1.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
    TrBufMem ctx1.hs.transcript trBuf ⋆ OutReg ⋆
    cell64 outLenPtr 0#64 ⋆ Eq mR
  by_cases herr : bt.err = true
  · refine ⟨fun r m2 => r = (0#32, ()) ∧ m2 = m1, X, hTrInitHash _ m1 _ X ?_,
      fun ⟨rc, ⟨⟩⟩ m2 ⟨hrc, hm2⟩ => by cases hrc; cases hm2; exact hFailK (Or.inl herr),
      fun _ _ _ _ hx => hx⟩
    dsimp only [bsslTranscriptInitHashSpec, vals, Arg.val]
    rw [ite_eq_right hTrNN]
    refine ⟨bt, cid?, ctx1.hs.transcript.buffer, Fbase, ?_, ?_⟩
    · obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp (by dsimp only [Fbase, OutReg]; fperm hsp :
        (Eq (ctx1.hs.transcript.At (ctxPtr + 48#64)) ⋆ Fbase) m1)
      exact sep_iff.mpr ⟨ma, mb, hu, hd, hma ▸ htrSt, hmb⟩
    · rw [herr]; exact ⟨rfl, rfl⟩
  · have herrF : bt.err = false := Bool.eq_false_iff.mpr herr
    cases hcid : cipherFromId? (UInt16.ofBitVec ctx1.hs.cipher_id) with
    | none =>
      refine ⟨fun r m2 => r = (0#32, ()) ∧ m2 = m1, X, hTrInitHash _ m1 _ X ?_,
        fun ⟨rc, ⟨⟩⟩ m2 ⟨hrc, hm2⟩ => by cases hrc; cases hm2; exact hFailK (Or.inr hcid),
        fun _ _ _ _ hx => hx⟩
      dsimp only [bsslTranscriptInitHashSpec, vals, Arg.val]
      rw [ite_eq_right hTrNN]
      refine ⟨bt, cid?, ctx1.hs.transcript.buffer, Fbase, ?_, ?_⟩
      · obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp (by dsimp only [Fbase, OutReg]; fperm hsp :
          (Eq (ctx1.hs.transcript.At (ctxPtr + 48#64)) ⋆ Fbase) m1)
        exact sep_iff.mpr ⟨ma, mb, hu, hd, hma ▸ htrSt, hmb⟩
      · rw [herrF]; simp only [Bool.false_eq_true, ↓reduceIte, hcid]; exact ⟨trivial, trivial⟩
    | some c =>
      have hcidC : cipherIdToCipher? ctx1.hs.cipher_id = some c := hcid
      obtain ⟨hRel, hHashBound⟩ := hCidRel c hcidC
      obtain ⟨mdPtr, hMdAddr, _⟩ := evpMdRo_lookup hEvpMd c
      rcases hRel with ⟨hcidN, hmdN⟩ | ⟨hcidS, hmdS⟩
      · let bt1 := (bt.initHash (UInt16.ofBitVec ctx1.hs.cipher_id)).2
        have hbt1Eq : bt1 = { bt with md? := some c.hash, hashedMsgs := bt.buffer, buffer := [] } :=
          by simp [bt1, BufferedTranscript.initHash, herrF, hmdN, hcid]
        let trBuf1 :=
          if ctx1.hs.transcript.buffer = 0#64 then trBuf
          else List.replicate bt.buffer.length 0 ++ trBuf.drop bt.buffer.length
        have htrBuf1L : ctx1.hs.transcript.buffer ≠ 0#64 → trBuf1.length = trBuf.length := by
          intro hb
          dsimp only [trBuf1]; rw [ite_eq_right hb]
          have htk := hTrWf.2.2.2 hb
          have hbl : bt.buffer.length ≤ trBuf.length := by
            have hlt := congrArg List.length htk; rw [List.length_take] at hlt; omega
          rw [List.length_append, List.length_replicate, List.length_drop]; omega
        have hbtBuf0 : ctx1.hs.transcript.buffer = 0#64 → bt.buffer = [] := by
          intro hb; have hc0 := hTrWf.2.2.1 hb; have hle := htrSt.2.1
          exact List.eq_nil_of_length_eq_zero (by omega)
        let Rest1 : Mem 64 → Prop :=
          (if ctx1.hs.transcript.buffer = 0#64 then emp
           else Eq ((trBuf.drop bt.buffer.length).At
             (ctx1.hs.transcript.buffer + BitVec.ofNat 64 bt.buffer.length))) ⋆
          Eq ((ctx1.hs.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
          Eq ((ctx1.hs.toBytes.take 48).At ctxPtr) ⋆
          Eq ((ctx1.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
          OutReg ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR
        have htrSp : (TranscriptStructMem ro (ctxPtr + 48#64) bt none ctx1.hs.transcript.buffer ⋆
            Eq (bt.buffer.At ctx1.hs.transcript.buffer) ⋆ Rest1) m1 := by
          obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp (by dsimp only [OutReg]; fperm hsp :
            (Eq (ctx1.hs.transcript.At (ctxPtr + 48#64)) ⋆
              (TrBufMem ctx1.hs.transcript trBuf ⋆
                (Eq ((ctx1.hs.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
                  Eq ((ctx1.hs.toBytes.take 48).At ctxPtr) ⋆
                  Eq ((ctx1.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
                  OutReg ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR))) m1)
          have hstN : TranscriptStructMem ro (ctxPtr + 48#64) bt none
              ctx1.hs.transcript.buffer ma :=
            hcidN ▸ (hma ▸ htrSt)
          have hmb' : (Eq (bt.buffer.At ctx1.hs.transcript.buffer) ⋆ Rest1) mb := by
            dsimp only [Rest1]
            by_cases hb : ctx1.hs.transcript.buffer = 0#64
            · rw [TrBufMem, ite_eq_left hb] at hmb
              rw [ite_eq_left hb, hbtBuf0 hb]
              have hnil : Eq (([] : List UInt8).At ctx1.hs.transcript.buffer) = emp :=
                bytes_nil_eq_emp _
              rw [hnil]; fperm hmb
            · rw [TrBufMem, ite_eq_right hb] at hmb; rw [ite_eq_right hb]
              rcases hTrWf.2.1 with h0 | ⟨_, _, hmax⟩
              · exact absurd h0 hb
              · have htk := hTrWf.2.2.2 hb
                have hbl : bt.buffer.length ≤ trBuf.length := by
                  have hlt := congrArg List.length htk; rw [List.length_take] at hlt; omega
                have hspB := bytes_split_n ctx1.hs.transcript.buffer trBuf bt.buffer.length hbl
                  (by omega)
                rw [htk] at hspB
                change (bytes ctx1.hs.transcript.buffer trBuf ⋆ _) mb at hmb
                rw [hspB] at hmb; framecalc using hmb
          have hcomb := sep_iff.mpr ⟨ma, mb, hu, hd, hstN, hmb'⟩; fperm hcomb
        refine ⟨fun r m2 => r = (1#32, ()) ∧
            (TranscriptStructMem ro (ctxPtr + 48#64) bt1 (some c) ctx1.hs.transcript.buffer ⋆
              Eq ((List.replicate bt.buffer.length 0).At ctx1.hs.transcript.buffer) ⋆ Rest1) m2,
          X, hTrInitHash _ m1 _ X ?_, fun ⟨rc, ⟨⟩⟩ m2 ⟨hrc, hm2⟩ => ?_, fun _ _ _ _ hx => hx⟩
        · dsimp only [bsslTranscriptInitHashSpec, vals, Arg.val]
          rw [ite_eq_right hTrNN]
          refine ⟨bt, none, ctx1.hs.transcript.buffer,
            Eq (bt.buffer.At ctx1.hs.transcript.buffer) ⋆ Rest1, by fperm htrSp, ?_⟩
          rw [herrF]; simp only [Bool.false_eq_true, ↓reduceIte, hcid]
          refine ⟨mdPtr, hMdAddr, ?_⟩
          rw [hmdN]; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          exact ⟨Rest1, by omega, hDisj1, by fperm htrSp, fun m' hm' => ⟨trivial, by fperm hm'⟩⟩
        · cases hrc
          have hm2A : (TranscriptStructMem ro (ctxPtr + 48#64) bt1 (some c)
              ctx1.hs.transcript.buffer ⋆
              (Eq ((List.replicate bt.buffer.length 0).At ctx1.hs.transcript.buffer) ⋆ Rest1)) m2 :=
            by fperm hm2
          obtain ⟨mTr, mO, hu2, hd2, hst2, hO⟩ := sep_iff.mp hm2A
          obtain ⟨tr1, rfl, htr1Buf, htr1Len, htr1Cap⟩ := transcriptStructMem_to_struct_fch hst2
          have hm2Tr : (Eq (tr1.At (ctxPtr + 48#64)) ⋆
              Eq ((ctx1.hs.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
              Eq ((ctx1.hs.toBytes.take 48).At ctxPtr) ⋆
              Eq ((ctx1.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
              (TrBufMem ctx1.hs.transcript trBuf1 ⋆ OutReg ⋆
                cell64 outLenPtr 0#64 ⋆ Eq mR)) m2 := by
            have hO' : (TrBufMem ctx1.hs.transcript trBuf1 ⋆
                Eq ((ctx1.hs.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
                Eq ((ctx1.hs.toBytes.take 48).At ctxPtr) ⋆
                Eq ((ctx1.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
                OutReg ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) mO := by
              dsimp only [Rest1] at hO
              by_cases hb : ctx1.hs.transcript.buffer = 0#64
              · rw [ite_eq_left hb] at hO; rw [TrBufMem, ite_eq_left hb]
                have hnil : Eq ((List.replicate bt.buffer.length 0).At ctx1.hs.transcript.buffer) =
                    emp := by rw [hbtBuf0 hb]; exact bytes_nil_eq_emp _
                rw [hnil] at hO; fperm hO
              · rw [ite_eq_right hb] at hO; rw [TrBufMem, ite_eq_right hb]
                dsimp only [trBuf1]; rw [ite_eq_right hb]
                rcases hTrWf.2.1 with h0 | ⟨_, _, hmax⟩
                · exact absurd h0 hb
                · have hbl : bt.buffer.length ≤ trBuf.length := by
                    have hlt := congrArg List.length (hTrWf.2.2.2 hb)
                    rw [List.length_take] at hlt; omega
                  have hApp := bytes_append_eq ctx1.hs.transcript.buffer
                    (List.replicate bt.buffer.length 0) (trBuf.drop bt.buffer.length)
                    (by simp [List.length_drop]; omega)
                  rw [List.length_replicate] at hApp
                  change (Eq ((List.replicate bt.buffer.length 0).At ctx1.hs.transcript.buffer) ⋆
                    Eq ((trBuf.drop bt.buffer.length).At
                      (ctx1.hs.transcript.buffer + BitVec.ofNat 64 bt.buffer.length))) =
                    Eq ((List.replicate bt.buffer.length 0 ++ trBuf.drop bt.buffer.length).At
                      ctx1.hs.transcript.buffer) at hApp
                  rw [← hApp]; fperm hO
            have hcomb := sep_iff.mpr ⟨tr1.At (ctxPtr + 48#64), mO, hu2, hd2, rfl, hO'⟩
            fperm hcomb
          have hm2Ctx : (Eq ((ctx1.set_hs (ctx1.hs.set_transcript tr1)).At ctxPtr) ⋆
              TrBufMem ctx1.hs.transcript trBuf1 ⋆ OutReg ⋆
              cell64 outLenPtr 0#64 ⋆ Eq mR) m2 := by
            have h := ctx_repack_tr_fch ctxPtr ctx1 tr1 hm2Tr; fperm h
          have hdom12 := same_dom_ctx_tr_out (outPtr := outPtr) (outCap := outCap)
            (mA := m1) (mB := m2) (cA := ctx1)
            (cB := ctx1.set_hs (ctx1.hs.set_transcript tr1)) (tbA := trBuf) (tbB := trBuf1)
            htr1Buf.symm (fun hb => (htrBuf1L hb).symm)
            (by framecalc using hm1)
            (by
              have hbufEq : (ctx1.set_hs (ctx1.hs.set_transcript tr1)).hs.transcript.buffer =
                  ctx1.hs.transcript.buffer := htr1Buf
              have htbEq : TrBufMem (ctx1.set_hs (ctx1.hs.set_transcript tr1)).hs.transcript
                  trBuf1 = TrBufMem ctx1.hs.transcript trBuf1 := by unfold TrBufMem; rw [hbufEq]
              rw [htbEq]; dsimp only [OutReg] at hm2Ctx; framecalc using hm2Ctx)
          have hDisj2 := mem_inter_ro_of_same_dom_srv hdom12 hDisj1
          have htrCapEq : tr1.buffer_cap = ctx1.hs.transcript.buffer_cap := by
            obtain ⟨tr0, hAt0, _, _, hcap0⟩ := transcriptStructMem_to_struct_fch htrSt
            rw [tr_eq_of_at_eq hAt0, hcap0, htr1Cap, hbt1Eq]
          have hWf2 : SrvTrWf ro ctxPtr (ctx1.hs.set_transcript tr1) bt1 (some c) trBuf1 :=
            srvTrWf_of_trStruct hst2 htr1Buf htr1Len htr1Cap
              (fun hb => by rw [hbt1Eq]; exact hTrWf.2.2.1 hb)
              (fun hb => by
                rcases hTrWf.2.1 with h0 | ⟨hc, _, hmax⟩
                · exact absurd h0 hb
                · have hcapNat : bt.bufferCap = trBuf.length := by
                    rw [← htrCapEq, htr1Cap, hbt1Eq] at hc
                    have h1 := congrArg BitVec.toNat hc
                    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htrSt.1,
                      Nat.mod_eq_of_lt hmax] at h1
                    exact h1
                  rw [hbt1Eq]
                  exact ⟨hcapNat.trans (htrBuf1L hb).symm,
                    by rw [htrBuf1L hb]; exact hmax, by simp⟩)
          exact hOkK c tr1 bt1 trBuf1 m2 hcidC herrF rfl (by rw [hbt1Eq]; exact herrF)
            (by rw [hbt1Eq]) (by rw [hbt1Eq]) (by rw [hbt1Eq]; dsimp only; omega)
            htr1Buf htrCapEq htrBuf1L hWf2 hDisj2 hm2Ctx
      · refine ⟨fun r m2 => r = (1#32, ()) ∧ m2 = m1, X, hTrInitHash _ m1 _ X ?_,
          fun ⟨rc, ⟨⟩⟩ m2 ⟨hrc, hm2⟩ => ?_, fun _ _ _ _ hx => hx⟩
        · dsimp only [bsslTranscriptInitHashSpec, vals, Arg.val]
          rw [ite_eq_right hTrNN]
          refine ⟨bt, some c, ctx1.hs.transcript.buffer, Fbase, ?_, ?_⟩
          · obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp
              (by dsimp only [Fbase, OutReg]; fperm hsp :
                (Eq (ctx1.hs.transcript.At (ctxPtr + 48#64)) ⋆ Fbase) m1)
            exact sep_iff.mpr ⟨ma, mb, hu, hd, hcidS ▸ (hma ▸ htrSt), hmb⟩
          · rw [herrF]; simp only [Bool.false_eq_true, ↓reduceIte, hcid]
            refine ⟨mdPtr, hMdAddr, ?_⟩
            rw [hmdS]; simp only [Option.isSome_some, ↓reduceIte]; exact ⟨trivial, trivial⟩
        · cases hrc; cases hm2
          have hSetEq : ctx1.hs.set_transcript ctx1.hs.transcript = ctx1.hs := by cases ctx1.hs; rfl
          have hSetCtx : ctx1.set_hs (ctx1.hs.set_transcript ctx1.hs.transcript) = ctx1 := by
            rw [hSetEq]; cases ctx1; rfl
          exact hOkK c ctx1.hs.transcript bt trBuf m1 hcidC herrF
            (by simp [BufferedTranscript.initHash, hmdS]) herrF hmdS rfl
            (by omega) rfl rfl (fun _ => rfl)
            (by rw [hSetEq, ← hcidS]; exact hTrWf) hDisj1 (by rw [hSetCtx]; exact hm1)

private theorem srv_hrr_update_step (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro))
    {ctxPtr dataPtr dataLen : BitVec 64} {ctx : SSL_SERVER_CTX} {c : Tls13Cipher}
    {bt : BufferedTranscript} {dataBs trBuf : List UInt8} {OutMem : Mem 64 → Prop}
    {m mR : Mem 64} {Q : Post [i32]} {X : XPost} {k : Tup Val [i32] → Expr Val Cont [i32]}
    (hTrWf : SrvTrWf ro ctxPtr ctx.hs bt (some c) trBuf)
    (herr : bt.err = false) (hmd : bt.md? = some c.hash)
    (hLen : dataBs.length = dataLen.toNat)
    (hBound : bt.hashedMsgs.length + dataBs.length < maxHashMsgBytes c.hash)
    (hDisj : m.inter ro.mem = ∅)
    (hm : (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆ OutMem ⋆ Eq mR) m)
    (hDataBr : TrFrameBytesReadable ro m (TrBufMem ctx.hs.transcript trBuf ⋆ OutMem ⋆ Eq mR)
      dataPtr dataBs)
    (hOkK : ∀ (tr' : SSL_TRANSCRIPT) (m' : Mem 64),
      tr'.buffer = ctx.hs.transcript.buffer →
      tr'.buffer_cap = ctx.hs.transcript.buffer_cap →
      SrvTrWf ro ctxPtr (ctx.hs.set_transcript tr') (bt.update dataBs).2 (some c) trBuf →
      m'.inter ro.mem = ∅ →
      (Eq ((ctx.set_hs (ctx.hs.set_transcript tr')).At ctxPtr) ⋆
        TrBufMem ctx.hs.transcript trBuf ⋆ OutMem ⋆ Eq mR) m' →
      wpRoInd ro Γ Ψ Q X (k (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64, i64]) (bs := [i32]) "bssl_transcript_update"
        (Arg.var (ctxPtr + 48#64), Arg.var dataPtr, Arg.var dataLen, ()) k) m := by
  have hsp := ctx_split_tr_fch ctxPtr ctx (by fperm hm)
  have htrSt := hTrWf.1
  let Frest : Mem 64 → Prop :=
    Eq ((ctx.hs.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
    Eq ((ctx.hs.toBytes.take 48).At ctxPtr) ⋆
    Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
    (TrBufMem ctx.hs.transcript trBuf ⋆ OutMem ⋆ Eq mR)
  have hmF : (Eq (ctx.hs.transcript.At (ctxPtr + 48#64)) ⋆ Frest) m := by
    dsimp only [Frest]; fperm hsp
  obtain ⟨mTr0, mF0, hu0, hd0, hTr0, hF0⟩ := sep_iff.mp hmF
  have hstEq : (TranscriptStructMem ro (ctxPtr + 48#64) bt (some c) ctx.hs.transcript.buffer ⋆
      Eq mF0) m := sep_iff.mpr ⟨mTr0, mF0, hu0, hd0, hTr0 ▸ htrSt, rfl⟩
  have hDataF0 : TrFrameBytesReadable ro m (Eq mF0) dataPtr dataBs := fun mr hmr => by
    subst hmr
    obtain ⟨m1, m2, hu, hd, _, h2⟩ := sep_iff.mp (by dsimp only [Frest] at hF0; fperm hF0 :
      ((Eq ((ctx.hs.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
        Eq ((ctx.hs.toBytes.take 48).At ctxPtr) ⋆
        Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))) ⋆
       (TrBufMem ctx.hs.transcript trBuf ⋆ OutMem ⋆ Eq mR)) mF0)
    obtain ⟨R', hR'⟩ := hDataBr m2 h2
    exact ⟨Eq m1 ⋆ R', by have h := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR'⟩; fperm h⟩
  refine ⟨fun r m' => r = (1#32, ()) ∧
      (TranscriptStructMem ro (ctxPtr + 48#64) (bt.update dataBs).2 (some c)
        ctx.hs.transcript.buffer ⋆ Eq mF0) m',
    X, hTrUpd _ m _ X ?_, fun ⟨rc, ⟨⟩⟩ m' ⟨hrc, hm'⟩ => ?_, fun _ _ _ _ hx => hx⟩
  · dsimp only [bsslTranscriptUpdateSpec, vals, Arg.val]
    refine ⟨bt, some c, ctx.hs.transcript.buffer, Eq mF0, ?_⟩
    rw [herr]; simp only [Bool.false_eq_true, ↓reduceIte, hmd]
    exact ⟨dataBs, hLen, hBound, hDisj, hstEq, hDataF0, fun m1 hm1 => ⟨trivial, hm1⟩⟩
  · cases hrc
    obtain ⟨mTr', mF', hu', hd', hst', hEqF'⟩ := sep_iff.mp hm'
    subst hEqF'
    obtain ⟨tr', rfl, htr'Buf, htr'Len, htr'Cap⟩ := transcriptStructMem_to_struct_fch hst'
    have hm'Tr : (Eq (tr'.At (ctxPtr + 48#64)) ⋆
        Eq ((ctx.hs.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
        Eq ((ctx.hs.toBytes.take 48).At ctxPtr) ⋆
        Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
        (TrBufMem ctx.hs.transcript trBuf ⋆ OutMem ⋆ Eq mR)) m' := by
      have h1 : (Eq (tr'.At (ctxPtr + 48#64)) ⋆ Frest) m' :=
        sep_iff.mpr ⟨tr'.At (ctxPtr + 48#64), mF0, hu', hd', rfl, hF0⟩
      dsimp only [Frest] at h1; fperm h1
    have hm'Ctx := ctx_repack_tr_fch ctxPtr ctx tr' hm'Tr
    have hdom : ∀ k, k ∈ m ↔ k ∈ m' :=
      sep_same_dom_srv (A1 := Eq (ctx.hs.transcript.At (ctxPtr + 48#64)))
        (A2 := Eq (tr'.At (ctxPtr + 48#64))) (B1 := Eq mF0) (B2 := Eq mF0)
        (fun _ _ h1 h2 => by
          subst h1; subst h2
          exact at_same_dom_of_len_srv (by simp [SSL_TRANSCRIPT.toBytes_length]))
        eq_same_dom_srv
        (sep_iff.mpr ⟨mTr0, mF0, hu0, hd0, hTr0, rfl⟩)
        (sep_iff.mpr ⟨tr'.At (ctxPtr + 48#64), mF0, hu', hd', rfl, rfl⟩)
    have hDisj' := mem_inter_ro_of_same_dom_srv hdom hDisj
    have hbtUpd : (bt.update dataBs).2 = { bt with hashedMsgs := bt.hashedMsgs ++ dataBs } := by
      simp [BufferedTranscript.update, herr, hmd]
    have htrCapEq : tr'.buffer_cap = ctx.hs.transcript.buffer_cap := by
      obtain ⟨tr0, hAt0, _, _, hcap0⟩ := transcriptStructMem_to_struct_fch htrSt
      rw [tr_eq_of_at_eq hAt0, hcap0, htr'Cap, hbtUpd]
    have hWf' : SrvTrWf ro ctxPtr (ctx.hs.set_transcript tr') (bt.update dataBs).2 (some c) trBuf :=
      srvTrWf_of_trStruct hst' htr'Buf htr'Len htr'Cap
        (fun hb => by rw [hbtUpd]; exact hTrWf.2.2.1 hb)
        (fun hb => by
          rcases hTrWf.2.1 with h0 | ⟨hc, _, hmax⟩
          · exact absurd h0 hb
          · have hcapNat : bt.bufferCap = trBuf.length := by
              rw [← htrCapEq, htr'Cap, hbtUpd] at hc
              have h1 := congrArg BitVec.toNat hc
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htrSt.1,
                Nat.mod_eq_of_lt hmax] at h1
              exact h1
            rw [hbtUpd]; exact ⟨hcapNat, hmax, hTrWf.2.2.2 hb⟩)
    exact hOkK tr' m' htr'Buf htrCapEq hWf' hDisj' (by fperm hm'Ctx)

private theorem srv_hrr_update_for_hrr_step (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hTrHrr : Γ.Has "bssl_transcript_update_for_hrr" (bsslTranscriptUpdateForHrrSpec ro))
    {ctxPtr outPtr outLenPtr : BitVec 64} {outCap : Nat}
    {ctx : SSL_SERVER_CTX} {c : Tls13Cipher} {bt : BufferedTranscript} {trBuf : List UInt8}
    {m mR : Mem 64} {Q : Post [i32]} {X : XPost} {k : Tup Val [i32] → Expr Val Cont [i32]}
    (hCtxV : CtxPtrValid ctxPtr) (hTrWf : SrvTrWf ro ctxPtr ctx.hs bt (some c) trBuf)
    (herr : bt.err = false) (hmd : bt.md? = some c.hash)
    (hDisj : m.inter ro.mem = ∅)
    (hm : (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
      cell64 outLenPtr 0#64 ⋆ Eq mR) m)
    (hOkK : ∀ (tr' : SSL_TRANSCRIPT) (trBuf' : List UInt8) (m' : Mem 64),
      tr'.buffer = ctx.hs.transcript.buffer →
      tr'.buffer_cap = ctx.hs.transcript.buffer_cap →
      (ctx.hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBuf.length) →
      SrvTrWf ro ctxPtr (ctx.hs.set_transcript tr') bt.updateForHrr.2 (some c) trBuf' →
      m'.inter ro.mem = ∅ →
      (Eq ((ctx.set_hs (ctx.hs.set_transcript tr')).At ctxPtr) ⋆
        TrBufMem ctx.hs.transcript trBuf' ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
        cell64 outLenPtr 0#64 ⋆ Eq mR) m' →
      wpRoInd ro Γ Ψ Q X (k (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64]) (bs := [i32]) "bssl_transcript_update_for_hrr"
        (Arg.var (ctxPtr + 48#64), ()) k) m := by
  have hTrNN : ctxPtr + 48#64 ≠ 0#64 := ptr_add_ne_zero hCtxV.1 hCtxV.2 (by decide)
  have hsp := ctx_split_tr_fch ctxPtr ctx (by fperm hm)
  have htrSt := hTrWf.1
  let OutReg : Mem 64 → Prop := if outPtr = 0#64 then emp else region outPtr outCap
  let hasBuf := ctx.hs.transcript.buffer ≠ 0#64 ∧ 0 < bt.buffer.length
  let trBuf' :=
    if hasBuf then List.replicate bt.buffer.length 0 ++ trBuf.drop bt.buffer.length else trBuf
  have htrBuf'L : ctx.hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBuf.length := by
    intro hb
    dsimp only [trBuf']
    split
    · have hbl : bt.buffer.length ≤ trBuf.length := by
        have hlt := congrArg List.length (hTrWf.2.2.2 hb); rw [List.length_take] at hlt; omega
      rw [List.length_append, List.length_replicate, List.length_drop]; omega
    · rfl
  let RestH : Mem 64 → Prop :=
    (if hasBuf then
      Eq ((trBuf.drop bt.buffer.length).At
        (ctx.hs.transcript.buffer + BitVec.ofNat 64 bt.buffer.length))
     else TrBufMem ctx.hs.transcript trBuf) ⋆
    Eq ((ctx.hs.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
    Eq ((ctx.hs.toBytes.take 48).At ctxPtr) ⋆
    Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
    OutReg ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR
  have hpre : (TranscriptStructMem ro (ctxPtr + 48#64) bt (some c) ctx.hs.transcript.buffer ⋆
      (if hasBuf then region ctx.hs.transcript.buffer bt.buffer.length else emp) ⋆ RestH) m := by
    obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp (by dsimp only [OutReg]; fperm hsp :
      (Eq (ctx.hs.transcript.At (ctxPtr + 48#64)) ⋆
        (TrBufMem ctx.hs.transcript trBuf ⋆
          (Eq ((ctx.hs.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
            Eq ((ctx.hs.toBytes.take 48).At ctxPtr) ⋆
            Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
            OutReg ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR))) m)
    have hmb' : ((if hasBuf then region ctx.hs.transcript.buffer bt.buffer.length else emp) ⋆
        RestH) mb := by
      dsimp only [RestH]
      by_cases hb : hasBuf
      · rw [ite_eq_left hb, ite_eq_left hb]
        rw [TrBufMem, ite_eq_right hb.1] at hmb
        rcases hTrWf.2.1 with h0 | ⟨_, _, hmax⟩
        · exact absurd h0 hb.1
        · have htk := hTrWf.2.2.2 hb.1
          have hbl : bt.buffer.length ≤ trBuf.length := by
            have hlt := congrArg List.length htk; rw [List.length_take] at hlt; omega
          change (bytes ctx.hs.transcript.buffer trBuf ⋆ _) mb at hmb
          rw [bytes_split_n ctx.hs.transcript.buffer trBuf bt.buffer.length hbl (by omega)] at hmb
          have htkL : (trBuf.take bt.buffer.length).length = bt.buffer.length :=
            List.length_take_of_le hbl
          framecalc using hmb
      · rw [ite_eq_right hb, ite_eq_right hb, emp_sep]; fperm hmb
    have hcomb := sep_iff.mpr ⟨ma, mb, hu, hd, hma ▸ htrSt, hmb'⟩; fperm hcomb
  refine ⟨fun r m' => r = (1#32, ()) ∧
      (TranscriptStructMem ro (ctxPtr + 48#64) bt.updateForHrr.2 (some c)
        ctx.hs.transcript.buffer ⋆
        (if hasBuf then Eq ((List.replicate bt.buffer.length 0).At ctx.hs.transcript.buffer)
         else emp) ⋆ RestH) m',
    X, hTrHrr _ m _ X ?_, fun ⟨rc, ⟨⟩⟩ m' ⟨hrc, hm'⟩ => ?_, fun _ _ _ _ hx => hx⟩
  · dsimp only [bsslTranscriptUpdateForHrrSpec, vals, Arg.val]
    rw [ite_eq_right hTrNN]
    refine ⟨bt, some c, ctx.hs.transcript.buffer,
      (if hasBuf then region ctx.hs.transcript.buffer bt.buffer.length else emp) ⋆ RestH,
      by fperm hpre, ?_⟩
    rw [herr, hmd]; simp only [Option.isNone_some, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact ⟨RestH, hDisj, by fperm hpre, fun m1 hm1 => ⟨trivial, by fperm hm1⟩⟩
  · cases hrc
    have hm'A : (TranscriptStructMem ro (ctxPtr + 48#64) bt.updateForHrr.2 (some c)
        ctx.hs.transcript.buffer ⋆
        ((if hasBuf then Eq ((List.replicate bt.buffer.length 0).At ctx.hs.transcript.buffer)
          else emp) ⋆ RestH)) m' := by fperm hm'
    obtain ⟨mTr', mO, hu', hd', hst', hO⟩ := sep_iff.mp hm'A
    obtain ⟨tr', rfl, htr'Buf, htr'Len, htr'Cap⟩ := transcriptStructMem_to_struct_fch hst'
    have hm'Tr : (Eq (tr'.At (ctxPtr + 48#64)) ⋆
        Eq ((ctx.hs.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
        Eq ((ctx.hs.toBytes.take 48).At ctxPtr) ⋆
        Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
        (TrBufMem ctx.hs.transcript trBuf' ⋆ OutReg ⋆
          cell64 outLenPtr 0#64 ⋆ Eq mR)) m' := by
      have hO' : (TrBufMem ctx.hs.transcript trBuf' ⋆
          Eq ((ctx.hs.toBytes.drop 296).At (ctxPtr + 296#64)) ⋆
          Eq ((ctx.hs.toBytes.take 48).At ctxPtr) ⋆
          Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
          OutReg ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) mO := by
        dsimp only [RestH, trBuf'] at hO ⊢
        by_cases hb : hasBuf
        · rw [ite_eq_left hb, ite_eq_left hb] at hO
          rw [ite_eq_left hb, TrBufMem, ite_eq_right hb.1]
          rcases hTrWf.2.1 with h0 | ⟨_, _, hmax⟩
          · exact absurd h0 hb.1
          · have hbl : bt.buffer.length ≤ trBuf.length := by
              have hlt := congrArg List.length (hTrWf.2.2.2 hb.1); rw [List.length_take] at hlt
              omega
            have hApp := bytes_append_eq ctx.hs.transcript.buffer
              (List.replicate bt.buffer.length 0) (trBuf.drop bt.buffer.length)
              (by simp [List.length_drop]; omega)
            rw [List.length_replicate] at hApp
            change (Eq ((List.replicate bt.buffer.length 0).At ctx.hs.transcript.buffer) ⋆
              Eq ((trBuf.drop bt.buffer.length).At
                (ctx.hs.transcript.buffer + BitVec.ofNat 64 bt.buffer.length))) =
              Eq ((List.replicate bt.buffer.length 0 ++ trBuf.drop bt.buffer.length).At
                ctx.hs.transcript.buffer) at hApp
            rw [← hApp]; fperm hO
        · rw [ite_eq_right hb, ite_eq_right hb, emp_sep] at hO
          rw [ite_eq_right hb]; fperm hO
      have hcomb := sep_iff.mpr ⟨tr'.At (ctxPtr + 48#64), mO, hu', hd', rfl, hO'⟩; fperm hcomb
    have hm'Ctx : (Eq ((ctx.set_hs (ctx.hs.set_transcript tr')).At ctxPtr) ⋆
        TrBufMem ctx.hs.transcript trBuf' ⋆ OutReg ⋆
        cell64 outLenPtr 0#64 ⋆ Eq mR) m' := by
      have h := ctx_repack_tr_fch ctxPtr ctx tr' hm'Tr; fperm h
    have hdom := same_dom_ctx_tr_out (outPtr := outPtr) (outCap := outCap)
      (mA := m) (mB := m') (cA := ctx)
      (cB := ctx.set_hs (ctx.hs.set_transcript tr'))
      (tbA := trBuf) (tbB := trBuf') htr'Buf.symm (fun hb => (htrBuf'L hb).symm)
      (by framecalc using hm)
      (by
        have hbufEq : (ctx.set_hs (ctx.hs.set_transcript tr')).hs.transcript.buffer =
            ctx.hs.transcript.buffer := htr'Buf
        have htbEq : TrBufMem (ctx.set_hs (ctx.hs.set_transcript tr')).hs.transcript trBuf' =
            TrBufMem ctx.hs.transcript trBuf' := by unfold TrBufMem; rw [hbufEq]
        rw [htbEq]; dsimp only [OutReg] at hm'Ctx; framecalc using hm'Ctx)
    have hDisj' := mem_inter_ro_of_same_dom_srv hdom hDisj
    have hbtHrr : bt.updateForHrr.2 =
        { bt with
          hashedMsgs := [tls3MtMessageHash, 0x00, 0x00, UInt8.ofNat c.hash.digestLen] ++
            c.hash.hash bt.hashedMsgs
          buffer := [] } := by
      simp [BufferedTranscript.updateForHrr, herr, hmd]
    have htrCapEq : tr'.buffer_cap = ctx.hs.transcript.buffer_cap := by
      obtain ⟨tr0, hAt0, _, _, hcap0⟩ := transcriptStructMem_to_struct_fch htrSt
      rw [tr_eq_of_at_eq hAt0, hcap0, htr'Cap, hbtHrr]
    have hWf' : SrvTrWf ro ctxPtr (ctx.hs.set_transcript tr') bt.updateForHrr.2 (some c) trBuf' :=
      srvTrWf_of_trStruct hst' htr'Buf htr'Len htr'Cap
        (fun hb => by rw [hbtHrr]; exact hTrWf.2.2.1 hb)
        (fun hb => by
          rcases hTrWf.2.1 with h0 | ⟨hc, _, hmax⟩
          · exact absurd h0 hb
          · have hcapNat : bt.bufferCap = trBuf.length := by
              rw [← htrCapEq, htr'Cap, hbtHrr] at hc
              have h1 := congrArg BitVec.toNat hc
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htrSt.1,
                Nat.mod_eq_of_lt hmax] at h1
              exact h1
            rw [hbtHrr]; exact ⟨hcapNat.trans (htrBuf'L hb).symm, by rw [htrBuf'L hb]; exact hmax,
              by simp⟩)
    exact hOkK tr' trBuf' m' htr'Buf htrCapEq htrBuf'L hWf' hDisj' hm'Ctx

private theorem srv_hrr_emit_step (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hEmitSh : Γ.Has "bssl_emit_tls13_sh_rec" (bsslEmitTls13ShRecSpec ro))
    {ctxPtr sidPtr hrrPtr outPtr outLenPtr sidLen : BitVec 64} {outCap : Nat}
    {ctx : SSL_SERVER_CTX} {sidBs trBuf : List UInt8} {m mR : Mem 64}
    {Q : Post [i32]} {X : XPost} {k : Tup Val [i32] → Expr Val Cont [i32]}
    (hCtxV : CtxPtrValid ctxPtr) (hOutNN : outPtr ≠ 0#64) (hOutLenNN : outLenPtr ≠ 0#64)
    (hOutCapMax : outCap ≤ 2 ^ 64)
    (hSidL : sidBs.length = sidLen.toNat) (hSidLe : sidLen.toNat ≤ 32)
    (hHrrNN : hrrPtr ≠ 0#64) (hHrrRo : ∃ R_ro, (Eq (kHelloRetryRequest.At hrrPtr) ⋆ R_ro) ro.mem)
    (hDisj : m.inter ro.mem = ∅)
    (hSidInfo : 0 < sidBs.length →
      (sidPtr = ctxPtr + 2280#64 ∧
        sidBs = (c0ArrToByteList ctx.hs.legacy_session_id).take sidBs.length) ∨
      (sidPtr ≠ 0#64 ∧ BytesReadableDisj ro (Eq mR) m sidPtr sidBs))
    (hFit :
      (emitShRecBytes ctx.hs.selected_group ctx.hs.cipher_id true sidBs kHelloRetryRequest
        (c0ArrToByteList ctx.hs.ecdhe_public) (c0ArrToByteList ctx.hs.ecdhe_public_p256)).length ≤
        outCap)
    (hm : (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) m)
    (hOkK : ∀ m', m'.inter ro.mem = ∅ →
      let hrrRec := emitShRecBytes ctx.hs.selected_group ctx.hs.cipher_id true sidBs
        kHelloRetryRequest (c0ArrToByteList ctx.hs.ecdhe_public)
        (c0ArrToByteList ctx.hs.ecdhe_public_p256)
      (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆ Eq (hrrRec.At outPtr) ⋆
        region (outPtr + BitVec.ofNat 64 hrrRec.length) (outCap - hrrRec.length) ⋆
        cell64 outLenPtr (BitVec.ofNat 64 hrrRec.length) ⋆ Eq mR) m' →
      wpRoInd ro Γ Ψ Q X (k (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i32]) "bssl_emit_tls13_sh_rec"
        (Arg.var ctxPtr, Arg.var sidPtr, Arg.var (sidLen ||| 0x100#64), Arg.var hrrPtr,
          Arg.var outPtr, Arg.var outLenPtr, ()) k) m := by
  let hrrRec := emitShRecBytes ctx.hs.selected_group ctx.hs.cipher_id true sidBs kHelloRetryRequest
    (c0ArrToByteList ctx.hs.ecdhe_public) (c0ArrToByteList ctx.hs.ecdhe_public_p256)
  obtain ⟨hSidMask, hIsHrr⟩ := sidLen_or_hrr_bits hSidLe
  have hSidNN : 0 < sidLen.toNat → sidPtr ≠ 0#64 := by
    intro hpos
    rcases hSidInfo (by omega) with ⟨rfl, _⟩ | ⟨hnn, _⟩
    · exact ptr_add_ne_zero hCtxV.1 hCtxV.2 (by decide)
    · exact hnn
  have hNoNull : ¬ (ctxPtr = 0#64 ∨ hrrPtr = 0#64 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64 ∨
      32 < ((sidLen ||| 0x100#64) &&& 0xff#64).toNat ∨
      (0 < ((sidLen ||| 0x100#64) &&& 0xff#64).toNat ∧ sidPtr = 0#64)) := by
    rw [hSidMask]
    rintro (h | h | h | h | h | ⟨hpos, h0⟩)
    · exact hCtxV.1 h
    · exact hHrrNN h
    · exact hOutNN h
    · exact hOutLenNN h
    · omega
    · exact hSidNN hpos h0
  let Frem : Mem 64 → Prop := Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆ Eq mR
  refine ⟨fun r m' => r = (1#32, ()) ∧
      (Eq (hrrRec.At outPtr) ⋆
        region (outPtr + BitVec.ofNat 64 hrrRec.length) (outCap - hrrRec.length) ⋆
        cell64 outLenPtr (BitVec.ofNat 64 hrrRec.length) ⋆ Frem) m',
    X, hEmitSh _ m _ X ?_, fun ⟨rc, ⟨⟩⟩ m' ⟨hrc, hm'⟩ => ?_, fun _ _ _ _ hx => hx⟩
  · dsimp only [bsslEmitTls13ShRecSpec, vals, Arg.val]
    rw [ite_eq_right hNoNull, hSidMask, hIsHrr]
    have hkL : kHelloRetryRequest.length = 32 := by decide
    refine ⟨ctx.hs, sidBs, kHelloRetryRequest, 0#64, outCap, Frem, hSidL, hkL, hFit, hOutCapMax,
      by simp only [BitVec.add_zero]; dsimp only [Frem]; fperm hm, ?_, ?_, ?_, ?_⟩
    · left; intro mr hmr
      dsimp only [Frem] at hmr; rw [ctx_split_hs_fch] at hmr
      exact ⟨_, by fperm hmr⟩
    · exact Or.inr ⟨hDisj, hHrrRo⟩
    · intro hpos
      rcases hSidInfo (by omega) with ⟨rfl, hEqSid⟩ | ⟨_, hBr⟩
      · left; intro mr hmr
        dsimp only [Frem] at hmr
        have hsp := ctx_split_legacy_sid ctxPtr ctx sidBs.length (by omega) (by fperm hmr)
        rw [← hEqSid] at hsp; exact ⟨_, by fperm hsp⟩
      · exact bytesReadableDisj_weaken_frame hBr
    · intro m' hm'
      simp only [BitVec.add_zero, BitVec.zero_add] at hm'
      exact ⟨rfl, by fperm hm'⟩
  · cases hrc
    have hFit' : hrrRec.length ≤ outCap := hFit
    have hregOut : (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        region outPtr outCap ⋆ region outLenPtr 8 ⋆ Eq mR) m' := by
      have hspO : region outPtr outCap =
          (region outPtr hrrRec.length ⋆
            region (outPtr + BitVec.ofNat 64 hrrRec.length) (outCap - hrrRec.length)) := by
        rw [← region_split (by omega),
          show hrrRec.length + (outCap - hrrRec.length) = outCap by omega]
      rw [hspO]; dsimp only [Frem] at hm'; framecalc using hm'
    have hdom := same_dom_ctx_tr_out (outPtr := outPtr) (outCap := outCap)
      (mA := m) (mB := m') (cA := ctx) (cB := ctx) (tbA := trBuf) (tbB := trBuf)
      rfl (fun _ => rfl) (by rw [ite_eq_right hOutNN]; framecalc using hm)
      (by rw [ite_eq_right hOutNN]; exact hregOut)
    exact hOkK m' (mem_inter_ro_of_same_dom_srv hdom hDisj) (by dsimp only [Frem] at hm'; fperm hm')

private theorem srv_hrr_fail_call (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFail : Γ.Has "fsm_fail" (fsmFailSpec ro))
    {ctxPtr outPtr outLenPtr : BitVec 64} {outCap : Nat} {alert : BitVec 32}
    {ctx : SSL_SERVER_CTX} {trX : SSL_TRANSCRIPT} {st : SrvPureState}
    {chBs sidBs hsBufBs trBuf trBufX : List UInt8} {R : Mem 64 → Prop} {m mR mX : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hCtxNN : ctxPtr ≠ 0#64) (hStDead : st.dead = false)
    (hMatch : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hVtab : HsAeadVtablesRo ro m ctx.hs) (hmR : R mR)
    (hResEq : srvSendHrrPure st chBs sidBs (decide (outPtr ≠ 0#64)) =
      ⟨-alert, srvFailPure st alert, []⟩)
    (htrB : trX.buffer = ctx.hs.transcript.buffer)
    (htrC : trX.buffer_cap = ctx.hs.transcript.buffer_cap)
    (htrLX : ctx.hs.transcript.buffer ≠ 0#64 → trBufX.length = trBuf.length)
    (hWfX : TrBufWf trX trBufX) (hDisjX : mX.inter ro.mem = ∅)
    (hmX : (Eq (((ctx.set_in_len 0#64).set_hs (ctx.hs.set_transcript trX)).At ctxPtr) ⋆
        TrBufMem ctx.hs.transcript trBufX ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
        cell64 outLenPtr 0#64 ⋆ Eq mR) mX)
    (hQ : let res := srvSendHrrPure st chBs sidBs (decide (outPtr ≠ 0#64))
      ∀ (ctx' : SSL_SERVER_CTX) (trBuf' : List UInt8) m',
        SrvCtxBufPreserved ctx' ctx → ctx'.hs.hs_buf_len = ctx.hs.hs_buf_len →
        ctx'.in_len = 0#64 → m'.inter ro.mem = ∅ → HsAeadVtablesRo ro m' ctx'.hs →
        SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs trBuf' res.st →
        (Eq (ctx'.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (res.rc, ()) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i32]) (bs := [i32]) "fsm_fail"
      (Arg.var ctxPtr, Arg.imm alert, ()) fun r => .ret (Arg.var r.fst, ())) mX := by
  let ctxX := (ctx.set_in_len 0#64).set_hs (ctx.hs.set_transcript trX)
  have htbX : ∀ tb, TrBufMem ctxX.hs.transcript tb = TrBufMem ctx.hs.transcript tb := by
    intro tb; change TrBufMem trX tb = _; unfold TrBufMem; rw [htrB]
  refine fsm_fail_call_fch hFail (ctx := ctxX) (trBuf := trBufX)
    (R := (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
      cell64 outLenPtr 0#64 ⋆ Eq mR) hCtxNN hWfX
    (hsAeadVtablesRo_of_same_aead hVtab rfl rfl hDisjX) hDisjX
    (by
      rw [htbX]
      have hmX' : (Eq (ctxX.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBufX ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
        cell64 outLenPtr 0#64 ⋆ Eq mR) mX := hmX
      fperm hmX')
    fun trBuf' m' hDisj' htrL' hm' => ?_
  rw [htbX] at hm'
  have htrLTot : ctx.hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBuf.length := fun hb =>
    (htrL' (by change trX.buffer ≠ 0#64; rw [htrB]; exact hb)).trans (htrLX hb)
  have hBufX : SrvCtxBufPreserved ctxX ctx :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, htrB, htrC, rfl⟩, rfl⟩
  have hBufF := srvCtxBufPreserved_trans (srvCtxFailClosed_bufPreserved ctxX alert).1 hBufX
  have hVtF : HsAeadVtablesRo ro m' (srvCtxFailClosed ctxX alert).hs :=
    ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  have hMatchF := srvCtxMatchesPure_failClosed_hrr alert hStDead hMatch htrB htrC htrLTot
  obtain ⟨ma, mb, hu, hd, hma, rfl⟩ := sep_iff.mp (by fperm hm' :
    ((Eq ((srvCtxFailClosed ctxX alert).At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64) ⋆
      Eq mR) m')
  have hmR' := sep_iff.mpr ⟨ma, mR, hu, hd, hma, hmR⟩
  have hmOut := srvOutSliceMem_empty_hrr (outPtr := outPtr) (outLenPtr := outLenPtr)
    (outCap := outCap)
    (F := Eq ((srvCtxFailClosed ctxX alert).At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆ R)
    (by fperm hmR')
  have hQ' := hQ (srvCtxFailClosed ctxX alert) trBuf' m' hBufF rfl rfl hDisj' hVtF
  rw [hResEq] at hQ'
  exact hQ' hMatchF (by fperm hmOut)

private theorem srv_hrr_finish_ok {ro : RoState} {ctxPtr outPtr outLenPtr : BitVec 64}
    {outCap : Nat} {ctx ctxF : SSL_SERVER_CTX} {tr4 : SSL_TRANSCRIPT}
    {c : Tls13Cipher} {bt4 : BufferedTranscript} {st : SrvPureState}
    {chBs sidBs hsBufBs trBuf trBuf2 hrrRec ccsOpt : List UInt8}
    {R : Mem 64 → Prop} {m mR mF : Mem 64} {Q : Post [i32]}
    (hOut0 : outPtr ≠ 0#64) (hStDead : st.dead = false)
    (hMatch : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hVtab : HsAeadVtablesRo ro m ctx.hs) (hmR : R mR)
    (hCcsOpt : ccsOpt = if st.sendCcs ∧ !st.ccsSent then ccsRecordBytes else [])
    (hResOk : srvSendHrrPure st chBs sidBs (decide (outPtr ≠ 0#64)) =
      ⟨1#32,
        { st with
          srvState := 1#32, hrrReceived := true,
          ccsSent := st.ccsSent || !ccsOpt.isEmpty, bt := bt4, btCid? := some c },
        hrrRec ++ ccsOpt⟩)
    (hCtxF : ctxF = (((ctx.set_in_len 0#64).set_hs
      ((ctx.hs.set_transcript tr4).set_ccs_sent
        (if st.sendCcs ∧ !st.ccsSent then 1#8 else ctx.hs.ccs_sent))).set_hs_hrr_received
      1#8).set_srv_state 1#32)
    (htr4Buf0 : tr4.buffer = ctx.hs.transcript.buffer)
    (htr4Cap0 : tr4.buffer_cap = ctx.hs.transcript.buffer_cap)
    (hWf5 : SrvTrWf ro ctxPtr (ctx.hs.set_transcript tr4) bt4 (some c) trBuf2)
    (hDisjF : mF.inter ro.mem = ∅)
    (hmF : (Eq (ctxF.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf2 ⋆
      Eq ((hrrRec ++ ccsOpt).At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 (hrrRec ++ ccsOpt).length)
        (outCap - (hrrRec ++ ccsOpt).length) ⋆
      cell64 outLenPtr (BitVec.ofNat 64 (hrrRec ++ ccsOpt).length) ⋆ Eq mR) mF)
    (hQ : let res := srvSendHrrPure st chBs sidBs (decide (outPtr ≠ 0#64))
      ∀ (ctx' : SSL_SERVER_CTX) (trBuf' : List UInt8) m',
        SrvCtxBufPreserved ctx' ctx → ctx'.hs.hs_buf_len = ctx.hs.hs_buf_len →
        ctx'.in_len = 0#64 → m'.inter ro.mem = ∅ → HsAeadVtablesRo ro m' ctx'.hs →
        SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs trBuf' res.st →
        (Eq (ctx'.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (res.rc, ()) m') :
    Q (1#32, ()) mF := by
  let ccsB : BitVec 8 := if st.sendCcs ∧ !st.ccsSent then 1#8 else ctx.hs.ccs_sent
  let ctxG : SSL_SERVER_CTX :=
    (((ctx.set_in_len 0#64).set_hs
      ((ctx.hs.set_transcript tr4).set_ccs_sent ccsB)).set_hs_hrr_received 1#8).set_srv_state 1#32
  have hEqG : ctxF = ctxG := hCtxF
  rw [hEqG] at hmF
  have hCcsSent : decide (ctx.hs.ccs_sent ≠ 0#8) = st.ccsSent :=
    hMatch.2.2.2.2.2.2.2.2.2.1
  have hCcsEq : decide (ctxG.hs.ccs_sent ≠ 0#8) = (st.ccsSent || !ccsOpt.isEmpty) := by
    change decide (ccsB ≠ 0#8) = _
    dsimp only [ccsB]
    by_cases h : st.sendCcs ∧ !st.ccsSent
    · simp [h, hCcsOpt, ccsRecordBytes]
    · simp only [h, ↓reduceIte, hCcsOpt, List.isEmpty_nil, Bool.not_true, Bool.or_false, hCcsSent]
  have hBP : SrvCtxBufPreserved ctxG ctx :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, htr4Buf0, htr4Cap0, rfl⟩, rfl⟩
  have hTrF : SrvTrWf ro ctxPtr ctxG.hs bt4 (some c) trBuf2 := hWf5
  have hMatchF := srvCtxMatchesPure_hrr_ok (ctxF := ctxG) hStDead hMatch hCcsOpt rfl rfl rfl rfl
    rfl rfl rfl rfl rfl hCcsEq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hBP rfl rfl rfl hTrF
  have hQ' := hQ ctxG trBuf2 mF hBP rfl rfl hDisjF
    (hsAeadVtablesRo_of_same_aead hVtab rfl rfl hDisjF)
  rw [hResOk] at hQ'
  obtain ⟨ma, mb, hu, hd, hma, rfl⟩ := sep_iff.mp (by fperm hmF :
    ((Eq (ctxG.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf2 ⋆
      Eq ((hrrRec ++ ccsOpt).At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 (hrrRec ++ ccsOpt).length)
        (outCap - (hrrRec ++ ccsOpt).length) ⋆
      cell64 outLenPtr (BitVec.ofNat 64 (hrrRec ++ ccsOpt).length)) ⋆ Eq mR) mF)
  have hmR' := sep_iff.mpr ⟨ma, mR, hu, hd, hma, hmR⟩
  refine hQ' hMatchF ?_
  unfold SrvOutSliceMem; rw [ite_eq_right hOut0]; fperm hmR'

private theorem ctx_set_hs_ccs_self (ctx : SSL_SERVER_CTX) (tr : SSL_TRANSCRIPT) :
    ((ctx.set_in_len 0#64).set_hs (ctx.hs.set_transcript tr)) =
      ((ctx.set_in_len 0#64).set_hs ((ctx.hs.set_transcript tr).set_ccs_sent ctx.hs.ccs_sent)) := by
  cases ctx; rename_i hs _ _ _ _ _ _ _; cases hs; rfl

private theorem ctx_set_tr_nest (ctx : SSL_SERVER_CTX) (t1 t2 : SSL_TRANSCRIPT) :
    ((ctx.set_hs (ctx.hs.set_transcript t1)).set_hs
      ((ctx.set_hs (ctx.hs.set_transcript t1)).hs.set_transcript t2)) =
    ctx.set_hs (ctx.hs.set_transcript t2) := by
  cases ctx; rename_i hs _ _ _ _ _ _ _; cases hs; rfl

private theorem ctx_set_tr_self (ctx : SSL_SERVER_CTX) :
    ctx.set_hs (ctx.hs.set_transcript ctx.hs.transcript) = ctx := by
  cases ctx; rename_i hs _ _ _ _ _ _ _; cases hs; rfl

set_option maxHeartbeats 400000 in
public theorem srv_send_hrr_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFail : Γ.Has "fsm_fail" (fsmFailSpec ro))
    (hTrInitHash : Γ.Has "bssl_transcript_init_hash" (bsslTranscriptInitHashSpec ro))
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro))
    (hTrHrr : Γ.Has "bssl_transcript_update_for_hrr" (bsslTranscriptUpdateForHrrSpec ro))
    (hEmitSh : Γ.Has "bssl_emit_tls13_sh_rec" (bsslEmitTls13ShRecSpec ro)) :
    ∀ xs m Q X, srvSendHrrSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ srv_send_hrr_body xs m Q X := by
  rintro ⟨ctxPtr, chPtr, chTotal, sidPtr, outPtr, outLenPtr, ⟨⟩⟩ m Q X
    ⟨ctx, st, chBs, sidBs, hsBufBs, trBuf, outCap, R, hCtxV, hVtab, hStDead, hMatch, hEvpMd,
      hHrrRo, hChL, hSidL, hInLe, hOutLenNN, hOutCap, hCidRel, hm0, hChTr0, hSidInfo0,
      hDisj, hQ⟩
  let OutReg : Mem 64 → Prop := if outPtr = 0#64 then emp else region outPtr outCap
  have hSrvSt : ctx.srv_state = st.srvState := hMatch.1
  have hSendCcs : decide (ctx.send_ccs ≠ 0#32) = st.sendCcs := hMatch.2.1
  have hHsM := hMatch.2.2
  have hCcsSent : decide (ctx.hs.ccs_sent ≠ 0#8) = st.ccsSent := hHsM.2.2.2.2.2.2.2.1
  have hCidEq : ctx.hs.cipher_id = st.cipherId := hHsM.2.2.2.2.2.2.2.2.1
  have hGrpEq : ctx.hs.selected_group = st.selectedGroup := hHsM.2.2.2.2.2.2.2.2.2.1
  have hPubXEq : c0ArrToByteList ctx.hs.ecdhe_public = st.ecdhePublicX :=
    hHsM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPubPEq : c0ArrToByteList ctx.hs.ecdhe_public_p256 = st.ecdhePublicP :=
    hHsM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTrWf : SrvTrWf ro ctxPtr ctx.hs st.bt st.btCid? trBuf :=
    hHsM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hStDead
  obtain ⟨mCore, mR, hu0, hd0, hmCore, hmR⟩ := sep_iff.mp (by dsimp only [OutReg]; fperm hm0 :
    ((Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      OutReg ⋆ cell64 outLenPtr 0#64) ⋆ R) m)
  have hmEq : (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      OutReg ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) m := by
    have h := sep_iff.mpr ⟨mCore, mR, hu0, hd0, hmCore, rfl⟩; fperm h
  clear hm0 hmCore hu0 hd0
  have hChTrEq : TrFrameBytesReadable ro m (Eq mR) chPtr chBs :=
    trFrame_of_eq_frame_fch hmR hChTr0
  have hSidInfoEq : 0 < sidBs.length →
      (sidPtr = ctxPtr + 2280#64 ∧
        sidBs = (c0ArrToByteList ctx.hs.legacy_session_id).take sidBs.length) ∨
      (sidPtr ≠ 0#64 ∧ BytesReadableDisj ro (Eq mR) m sidPtr sidBs) := fun hpos =>
    (hSidInfo0 hpos).elim Or.inl fun ⟨h1, h2⟩ => Or.inr ⟨h1, bytesReadableDisj_of_eq_frame hmR h2⟩
  let ctx1 := ctx.set_in_len 0#64
  have hSet1 : (ctx.set_in_len 0#64).set_hs (ctx.hs.set_transcript ctx.hs.transcript) =
      ctx1 := ctx_set_tr_self ctx1
  dsimp only [Func.wpRoInd, srv_send_hrr_body]
  by_cases hst1 : ctx.srv_state = 1#32
  · have hRes47 : srvSendHrrPure st chBs sidBs (decide (outPtr ≠ 0#64)) =
        ⟨-47#32, srvFailPure st 47#32, []⟩ := by
      unfold srvSendHrrPure; rw [← hSrvSt, ite_eq_left hst1]
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wpRoInd_with_mem_hrr (P := fun m1 =>
            (Eq (ctx1.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
              OutReg ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) m1)
          (by framecalc) fun m1 hm1 => ?_
        have hDisj1 : m1.inter ro.mem = ∅ :=
          mem_inter_ro_of_same_dom_srv
            (same_dom_ctx_tr_out (outPtr := outPtr) (outCap := outCap) (cA := ctx) (cB := ctx1)
              (tbA := trBuf) (tbB := trBuf) (mA := m) (mB := m1) rfl (fun _ => rfl)
              (by dsimp only [OutReg] at hmEq; framecalc using hmEq)
              (by dsimp only [OutReg] at hm1; framecalc using hm1)) hDisj
        exact srv_hrr_fail_call ro Γ Ψ hFail (trX := ctx.hs.transcript) (alert := 47#32)
          hCtxV.1 hStDead hMatch hVtab hmR hRes47 rfl rfl (fun _ => rfl)
          hTrWf.2.1 hDisj1 (by rw [hSet1]; exact hm1) hQ
  · obtain ⟨hrrPtr, R_hrr, hHrrAddr, hHrrNN, hHrrMem⟩ := hHrrRo
    let hrrRec := emitShRecBytes ctx.hs.selected_group ctx.hs.cipher_id true sidBs
      kHelloRetryRequest (c0ArrToByteList ctx.hs.ecdhe_public)
      (c0ArrToByteList ctx.hs.ecdhe_public_p256)
    have hHrrRecEq : hrrRec = emitShRecBytes st.selectedGroup st.cipherId true sidBs
        kHelloRetryRequest st.ecdhePublicX st.ecdhePublicP := by
      dsimp only [hrrRec]; rw [hGrpEq, hCidEq, hPubXEq, hPubPEq]
    have hhrrLen : hrrRec.length = 61 + sidBs.length :=
      emitShRecBytes_hrr_len _ _ _ _ _ _ (by decide)
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wpRoInd_with_mem_hrr (P := fun m1 =>
            (Eq (ctx1.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
              OutReg ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR) m1)
          (by framecalc) fun m1 hm1 => ?_
        have hDisj1 : m1.inter ro.mem = ∅ :=
          mem_inter_ro_of_same_dom_srv
            (same_dom_ctx_tr_out (outPtr := outPtr) (outCap := outCap) (cA := ctx) (cB := ctx1)
              (tbA := trBuf) (tbB := trBuf) (mA := m) (mB := m1) rfl (fun _ => rfl)
              (by dsimp only [OutReg] at hmEq; framecalc using hmEq)
              (by dsimp only [OutReg] at hm1; framecalc using hm1)) hDisj
        refine srv_hrr_init_hash_step ro Γ Ψ hTrInitHash (ctx1 := ctx1) (chBs := chBs)
          hCtxV hTrWf hEvpMd hDisj1 (fun c hc => hCidRel c (hCidEq ▸ hc)) hm1 ?_ ?_
        · intro hWhy
          have hRes80 : srvSendHrrPure st chBs sidBs (decide (outPtr ≠ 0#64)) =
              ⟨-80#32, srvFailPure st 80#32, []⟩ := by
            unfold srvSendHrrPure; rw [← hSrvSt, ite_eq_right hst1]
            rcases hWhy with herrT | hcidN
            · cases hc : cipherIdToCipher? st.cipherId with
              | none => rfl
              | some _ => simp [herrT]
            · change cipherIdToCipher? ctx.hs.cipher_id = none at hcidN
              rw [hCidEq] at hcidN; rw [hcidN]
          sym =>
            fsteps_nogrp
            ftactic =>
              exact srv_hrr_fail_call ro Γ Ψ hFail (trX := ctx.hs.transcript) (alert := 80#32)
                hCtxV.1 hStDead hMatch hVtab hmR hRes80 rfl rfl (fun _ => rfl)
                hTrWf.2.1 hDisj1 (by rw [hSet1]; exact hm1) hQ
        · intro c tr1 bt1 trBuf1 m2 hcidC hBtErr0 hBt1Def herr1 hmd1 hcap1 hbound1
            htr1Buf htr1Cap htb1L hWf2 hDisj2 hm2
          let ctx2 := ctx1.set_hs (ctx1.hs.set_transcript tr1)
          have hChTr2 : TrFrameBytesReadable ro m2
              (TrBufMem ctx2.hs.transcript trBuf1 ⋆ (OutReg ⋆ cell64 outLenPtr 0#64) ⋆ Eq mR)
              chPtr chBs :=
            trFrame_weaken_frame_fch hChTrEq
          sym =>
            fsteps_nogrp
            ftactic =>
              refine srv_hrr_update_step ro Γ Ψ hTrUpd (ctx := ctx2) (c := c) (bt := bt1)
                (OutMem := OutReg ⋆ cell64 outLenPtr 0#64) hWf2 herr1 hmd1 hChL
                (by omega) hDisj2
                (by
                  have hbufEq : ctx2.hs.transcript.buffer = ctx.hs.transcript.buffer := htr1Buf
                  have htbEq : TrBufMem ctx2.hs.transcript trBuf1 =
                      TrBufMem ctx.hs.transcript trBuf1 := by unfold TrBufMem; rw [hbufEq]
                  rw [htbEq]; fperm hm2)
                hChTr2 fun tr2 m3 htr2Buf htr2Cap hWf3 hDisj3 hm3 => ?_
              let ctx3 := ctx2.set_hs (ctx2.hs.set_transcript tr2)
              let bt2 := (bt1.update chBs).2
              have hbt2Eq : bt2 = { bt1 with hashedMsgs := bt1.hashedMsgs ++ chBs } := by
                simp [bt2, BufferedTranscript.update, herr1, hmd1]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine srv_hrr_update_for_hrr_step ro Γ Ψ hTrHrr (ctx := ctx3) (c := c)
                    (bt := bt2) hCtxV hWf3 (by rw [hbt2Eq]; exact herr1)
                    (by rw [hbt2Eq]; exact hmd1) hDisj3
                    (by
                      have hbuf3 : ctx3.hs.transcript.buffer = ctx2.hs.transcript.buffer := htr2Buf
                      have htb3 : TrBufMem ctx3.hs.transcript trBuf1 =
                          TrBufMem ctx2.hs.transcript trBuf1 := by unfold TrBufMem; rw [hbuf3]
                      rw [htb3]; fperm hm3)
                    fun tr3 trBuf2 m4 htr3Buf htr3Cap htb2L hWf4 hDisj4 hm4 => ?_
                  let ctx4 := ctx3.set_hs (ctx3.hs.set_transcript tr3)
                  let bt3 := bt2.updateForHrr.2
                  have hbt3Eq : bt3 =
                      { bt2 with
                        hashedMsgs := [tls3MtMessageHash, 0x00, 0x00,
                          UInt8.ofNat c.hash.digestLen] ++ c.hash.hash bt2.hashedMsgs
                        buffer := [] } := by
                    simp [bt3, BufferedTranscript.updateForHrr, hbt2Eq, herr1, hmd1]
                  have hbt3Len : bt3.hashedMsgs.length = 4 + c.hash.digestLen := by
                    rw [hbt3Eq, List.length_append, Tls13Hash.hash_length]; rfl
                  have htr2Buf0 : ctx3.hs.transcript.buffer = ctx.hs.transcript.buffer :=
                    htr2Buf.trans htr1Buf
                  have htr3Buf0 : tr3.buffer = ctx.hs.transcript.buffer :=
                    htr3Buf.trans htr2Buf0
                  have htr3Cap0 : tr3.buffer_cap = ctx.hs.transcript.buffer_cap :=
                    htr3Cap.trans (htr2Cap.trans htr1Cap)
                  have htb2L0 : ctx.hs.transcript.buffer ≠ 0#64 → trBuf2.length = trBuf.length :=
                    fun hb => (htb2L (by rw [htr2Buf0]; exact hb)).trans (htb1L hb)
                  by_cases hOut0 : outPtr = 0#64
                  · have hResNull : srvSendHrrPure st chBs sidBs (decide (outPtr ≠ 0#64)) =
                        ⟨-80#32, srvFailPure st 80#32, []⟩ := by
                      unfold srvSendHrrPure; rw [← hSrvSt, ite_eq_right hst1]
                      have hcidS : cipherIdToCipher? st.cipherId = some c := hCidEq ▸ hcidC
                      rw [hcidS]; simp [hOut0]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine ⟨fun r m' => r = (0#32, ()) ∧ m' = m4, X, hEmitSh _ m4 _ X ?_,
                          fun ⟨rc, ⟨⟩⟩ m' ⟨hrc, hm'⟩ => ?_, fun _ _ _ _ hx => hx⟩
                        · dsimp only [bsslEmitTls13ShRecSpec, vals, Arg.val]
                          rw [ite_eq_left (Or.inr (Or.inr (Or.inl hOut0)))]; exact ⟨rfl, rfl⟩
                        · cases hrc; cases hm'
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hCtx4Eq : ctx4 =
                                  (ctx.set_in_len 0#64).set_hs (ctx.hs.set_transcript tr3) := by
                                dsimp only [ctx4, ctx3, ctx2]
                                rw [ctx_set_tr_nest, ctx_set_tr_nest]; rfl
                              have htb30 : TrBufMem ctx3.hs.transcript trBuf2 =
                                  TrBufMem ctx.hs.transcript trBuf2 := by
                                unfold TrBufMem; rw [htr2Buf0]
                              exact srv_hrr_fail_call ro Γ Ψ hFail (trX := tr3) (alert := 80#32)
                                hCtxV.1 hStDead hMatch hVtab hmR hResNull htr3Buf0 htr3Cap0 htb2L0
                                hWf4.2.1 hDisj4 (by rw [← hCtx4Eq, ← htb30]; exact hm4) hQ
                  · obtain ⟨hOutFit6, hOutCapMax⟩ := hOutCap hOut0
                    rw [← hHrrRecEq] at hOutFit6
                    have hSidInfo4 : 0 < sidBs.length →
                        (sidPtr = ctxPtr + 2280#64 ∧
                          sidBs = (c0ArrToByteList ctx4.hs.legacy_session_id).take sidBs.length) ∨
                        (sidPtr ≠ 0#64 ∧ BytesReadableDisj ro (Eq mR) m4 sidPtr sidBs) := by
                      intro hpos
                      rcases hSidInfoEq hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · exact Or.inl ⟨h1, h2⟩
                      · exact Or.inr ⟨h1, bytesReadableDisj_mono_m h2 (fun _ => hDisj4)⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from by decide,
                          BitVec.add_zero]
                        refine srv_hrr_emit_step ro Γ Ψ hEmitSh (ctx := ctx4) (hrrPtr := hrrPtr)
                          (sidLen := ctx.in_len) hCtxV hOut0 hOutLenNN hOutCapMax hSidL hInLe
                          hHrrNN ⟨R_hrr, hHrrMem⟩ hDisj4 hSidInfo4
                          (by change hrrRec.length ≤ outCap; omega)
                          (by
                            have hbuf4 : ctx4.hs.transcript.buffer = ctx3.hs.transcript.buffer :=
                              htr3Buf
                            have htb4 : TrBufMem ctx4.hs.transcript trBuf2 =
                                TrBufMem ctx3.hs.transcript trBuf2 := by unfold TrBufMem; rw [hbuf4]
                            rw [ite_eq_right hOut0] at hm4
                            rw [htb4]; fperm hm4) fun m5 hDisj5 hm5 => ?_
                        have hUlt5F : BitVec.ult (BitVec.ofNat 64 hrrRec.length) 5#64 = false := by
                          rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega : hrrRec.length < 2 ^ 64)]
                          change ¬ hrrRec.length < 5; omega
                        have h5 : (BitVec.ofNat 64 hrrRec.length - 5#64).toNat =
                            hrrRec.length - 5 := by
                          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega : hrrRec.length < 2 ^ 64),
                            Nat.mod_eq_of_lt (by decide : 5 < 2 ^ 64)]
                          omega
                        have hDropLen : (hrrRec.drop 5).length =
                            (BitVec.ofNat 64 hrrRec.length - 5#64).toNat := by
                          rw [List.length_drop, h5]
                        have hHrrMsgTr : TrFrameBytesReadable ro m5
                            (TrBufMem ctx4.hs.transcript trBuf2 ⋆
                              (Eq (hrrRec.At outPtr) ⋆
                                region (outPtr + BitVec.ofNat 64 hrrRec.length)
                                  (outCap - hrrRec.length) ⋆
                                cell64 outLenPtr (BitVec.ofNat 64 hrrRec.length)) ⋆ Eq mR)
                            (outPtr + 5#64) (hrrRec.drop 5) := fun mr hmr => by
                          have hf := sep_slice_focus outPtr hrrRec hrrRec.length 5
                            (hrrRec.length - 5) _ mr rfl (by omega) (by omega) (by fperm hmr)
                          have htk : (hrrRec.drop 5).take (hrrRec.length - 5) = hrrRec.drop 5 :=
                            List.take_of_length_le (by rw [List.length_drop]; omega)
                          rw [htk] at hf; exact ⟨_, by fperm hf⟩
                        have hBound4 : bt3.hashedMsgs.length + (hrrRec.drop 5).length <
                            maxHashMsgBytes c.hash := by
                          rw [hbt3Len, List.length_drop, hhrrLen]
                          cases c <;> simp only [Tls13Cipher.hash, Tls13Hash.digestLen,
                            maxHashMsgBytes, Crypto.HmacHkdf.maxMsgBytes] <;> omega
                        have hm5' : (Eq (ctx4.At ctxPtr) ⋆ TrBufMem ctx4.hs.transcript trBuf2 ⋆
                            Eq (hrrRec.At outPtr) ⋆
                            region (outPtr + BitVec.ofNat 64 hrrRec.length)
                              (outCap - hrrRec.length) ⋆
                            cell64 outLenPtr (BitVec.ofNat 64 hrrRec.length) ⋆ Eq mR) m5 := hm5
                        clear hm5
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rw [show BitVec.signExtend 64 (5 : BitVec 32) = 5#64 from by decide]
                            refine srv_hrr_update_step ro Γ Ψ hTrUpd (ctx := ctx4) (c := c)
                              (bt := bt3) (dataBs := hrrRec.drop 5)
                              (OutMem := Eq (hrrRec.At outPtr) ⋆
                                region (outPtr + BitVec.ofNat 64 hrrRec.length)
                                  (outCap - hrrRec.length) ⋆
                                cell64 outLenPtr (BitVec.ofNat 64 hrrRec.length))
                              hWf4 (by rw [hbt3Eq, hbt2Eq]; exact herr1)
                              (by rw [hbt3Eq, hbt2Eq]; exact hmd1) hDropLen hBound4 hDisj5
                              (by fperm hm5') hHrrMsgTr fun tr4 m6 htr4Buf htr4Cap hWf5 hDisj6
                                hm6 => ?_
                            let ctx5 := ctx4.set_hs (ctx4.hs.set_transcript tr4)
                            let bt4 := (bt3.update (hrrRec.drop 5)).2
                            have hbt4Def :
                                bt4 = srvHrrTranscript st.cipherId st.bt chBs hrrRec := by
                              dsimp only [bt4, bt3, bt2, srvHrrTranscript]
                              have hbt1' : bt1 =
                                  (st.bt.initHash (UInt16.ofBitVec ctx.hs.cipher_id)).2 := hBt1Def
                              rw [← hCidEq, ← hbt1']
                            let ccsOpt := if st.sendCcs ∧ !st.ccsSent then ccsRecordBytes else []
                            let wireOut := hrrRec ++ ccsOpt
                            have hResOk : srvSendHrrPure st chBs sidBs (decide (outPtr ≠ 0#64)) =
                                ⟨1#32,
                                  { st with
                                    srvState := 1#32, hrrReceived := true,
                                    ccsSent := st.ccsSent || !ccsOpt.isEmpty,
                                    bt := bt4, btCid? := some c },
                                  wireOut⟩ := by
                              unfold srvSendHrrPure; rw [← hSrvSt, ite_eq_right hst1]
                              have hcidS : cipherIdToCipher? st.cipherId = some c := hCidEq ▸ hcidC
                              rw [hcidS, ← hHrrRecEq]
                              have hNoErr : ¬ (st.bt.err = true ∨
                                  (st.bt.md?.isSome = true ∧ st.btCid? ≠ some c) ∨
                                  (!decide (outPtr ≠ 0#64)) = true) := by
                                rintro (he | ⟨hmd, hne⟩ | hno)
                                · rw [hBtErr0] at he; cases he
                                · rcases (hCidRel c hcidS).1 with ⟨_, hmn⟩ | ⟨hcs, _⟩
                                  · rw [hmn] at hmd; cases hmd
                                  · exact hne hcs
                                · simp [hOut0] at hno
                              simp only [hNoErr, ↓reduceIte, ← hbt4Def]; rfl
                            have hTrBuf2Eq : TrBufMem ctx.hs.transcript trBuf2 =
                                TrBufMem ctx4.hs.transcript trBuf2 := by
                              have hbuf40 : ctx4.hs.transcript.buffer = ctx.hs.transcript.buffer :=
                                htr3Buf0
                              unfold TrBufMem; rw [hbuf40]
                            have htr4Buf0 : tr4.buffer = ctx.hs.transcript.buffer :=
                              htr4Buf.trans htr3Buf0
                            have htr4Cap0 : tr4.buffer_cap = ctx.hs.transcript.buffer_cap :=
                              htr4Cap.trans htr3Cap0
                            have hCtx5Eq : ctx5 =
                                (ctx.set_in_len 0#64).set_hs (ctx.hs.set_transcript tr4) := by
                              dsimp only [ctx5, ctx4, ctx3, ctx2]
                              rw [ctx_set_tr_nest, ctx_set_tr_nest, ctx_set_tr_nest]; rfl
                            have hCcsIff : (ctx.send_ccs ≠ 0#32 ∧ ctx.hs.ccs_sent = 0#8) ↔
                                (st.sendCcs = true ∧ (!st.ccsSent) = true) := by
                              rw [← hSendCcs, ← hCcsSent]; simp
                            by_cases hccs : ctx.send_ccs ≠ 0#32 ∧ ctx.hs.ccs_sent = 0#8
                            · have hccsP : st.sendCcs = true ∧ (!st.ccsSent) = true :=
                                hCcsIff.mp hccs
                              have hW : wireOut = hrrRec ++ ccsRecordBytes := by
                                dsimp only [wireOut, ccsOpt]; rw [ite_eq_left hccsP]
                              have hWL : wireOut.length = hrrRec.length + 6 := by
                                rw [hW, List.length_append]; rfl
                              have h6le : 6 ≤ outCap - hrrRec.length := by omega
                              have hm6' : (Eq (ctx5.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf2
                                  ⋆ Eq (hrrRec.At outPtr) ⋆
                                  region (outPtr + BitVec.ofNat 64 hrrRec.length) 1 ⋆
                                  region (outPtr + BitVec.ofNat 64 hrrRec.length + 1#64) 1 ⋆
                                  region (outPtr + BitVec.ofNat 64 hrrRec.length + 2#64) 1 ⋆
                                  region (outPtr + BitVec.ofNat 64 hrrRec.length + 3#64) 1 ⋆
                                  region (outPtr + BitVec.ofNat 64 hrrRec.length + 4#64) 1 ⋆
                                  region (outPtr + BitVec.ofNat 64 hrrRec.length + 5#64) 1 ⋆
                                  region (outPtr + BitVec.ofNat 64 hrrRec.length + 6#64)
                                    (outCap - hrrRec.length - 6) ⋆
                                  cell64 outLenPtr (BitVec.ofNat 64 hrrRec.length) ⋆ Eq mR) m6 := by
                                rw [← hTrBuf2Eq] at hm6
                                rw [ccs_region_split6 _ h6le (by omega)] at hm6
                                fperm hm6
                              clear hm6
                              have hSendCcs5 : ctx5.send_ccs ≠ 0#32 := hccs.1
                              have hCcsSent5 : BitVec.setWidth 32 ctx5.hs.ccs_sent = 0#32 := by
                                change BitVec.setWidth 32 ctx.hs.ccs_sent = 0#32; rw [hccs.2]; rfl
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  let ctxF := ((ctx5.set_hs_ccs_sent 1#8).set_hs_hrr_received
                                    1#8).set_srv_state 1#32
                                  refine srv_hrr_finish_ok (ctxF := ctxF) hOut0
                                    hStDead hMatch hVtab hmR rfl hResOk
                                    (by dsimp only [ctxF]; rw [hCtx5Eq, ite_eq_left hccsP]; rfl)
                                    htr4Buf0 htr4Cap0 hWf5 (by assumption) ?_ hQ
                                  have hadd : outPtr + BitVec.ofNat 64 hrrRec.length + 6#64 =
                                      outPtr + BitVec.ofNat 64 wireOut.length := by
                                    rw [hWL, bv64_add_ofNat_srv]
                                  have hsub : outCap - hrrRec.length - 6 =
                                      outCap - wireOut.length := by omega
                                  have hlenAdd : BitVec.ofNat 64 hrrRec.length + 6#64 =
                                      BitVec.ofNat 64 wireOut.length := by
                                    rw [hWL, ← BitVec.ofNat_add]
                                  have hmerge : (Eq (hrrRec.At outPtr) ⋆
                                      Eq (ccsRecordBytes.At
                                        (outPtr + BitVec.ofNat 64 hrrRec.length))) =
                                      Eq (wireOut.At outPtr) := by
                                    rw [hW]; exact bytes_append_eq outPtr hrrRec ccsRecordBytes
                                      (by simp [ccsRecordBytes]; omega)
                                  change (Eq (ctxF.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf2 ⋆
                                    Eq (wireOut.At outPtr) ⋆
                                    region (outPtr + BitVec.ofNat 64 wireOut.length)
                                      (outCap - wireOut.length) ⋆
                                    cell64 outLenPtr (BitVec.ofNat 64 wireOut.length) ⋆ Eq mR) _
                                  rw [← hmerge, ← hadd, ← hsub, ← hlenAdd]
                                  have hperm : ∀ {mF : Mem 64},
                                      (Eq (ccsRecordBytes.At
                                        (outPtr + BitVec.ofNat 64 hrrRec.length)) ⋆
                                        (Eq (ctxF.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf2 ⋆
                                          Eq (hrrRec.At outPtr) ⋆
                                          region (outPtr + BitVec.ofNat 64 hrrRec.length + 6#64)
                                            (outCap - hrrRec.length - 6) ⋆
                                          cell64 outLenPtr (BitVec.ofNat 64 hrrRec.length + 6#64) ⋆
                                          Eq mR)) mF →
                                      (Eq (ctxF.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf2 ⋆
                                        (Eq (hrrRec.At outPtr) ⋆ Eq (ccsRecordBytes.At
                                          (outPtr + BitVec.ofNat 64 hrrRec.length))) ⋆
                                        region (outPtr + BitVec.ofNat 64 hrrRec.length + 6#64)
                                          (outCap - hrrRec.length - 6) ⋆
                                        cell64 outLenPtr (BitVec.ofNat 64 hrrRec.length + 6#64) ⋆
                                        Eq mR) mF := fun h => by fperm h
                                  exact hperm (pack_ccs6_bytes
                                    (outPtr + BitVec.ofNat 64 hrrRec.length) (by framecalc))
                            · have hccsNP : ¬ (st.sendCcs = true ∧ (!st.ccsSent) = true) :=
                                fun h => hccs (hCcsIff.mpr h)
                              have hW : wireOut = hrrRec := by
                                dsimp only [wireOut, ccsOpt]; rw [ite_eq_right hccsNP]; simp
                              rw [← hTrBuf2Eq] at hm6
                              sym =>
                                fsteps_nogrp
                                all_goals
                                  ftactic =>
                                    let ctxF := (ctx5.set_hs_hrr_received 1#8).set_srv_state 1#32
                                    refine srv_hrr_finish_ok (ctxF := ctxF) hOut0
                                      hStDead hMatch hVtab hmR rfl hResOk
                                      (by
                                        dsimp only [ctxF]
                                        rw [hCtx5Eq, ite_eq_right hccsNP, ← ctx_set_hs_ccs_self])
                                      htr4Buf0 htr4Cap0 hWf5 (by assumption) ?_ hQ
                                    change (Eq (ctxF.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf2
                                      ⋆ Eq (wireOut.At outPtr) ⋆
                                      region (outPtr + BitVec.ofNat 64 wireOut.length)
                                        (outCap - wireOut.length) ⋆
                                      cell64 outLenPtr (BitVec.ofNat 64 wireOut.length) ⋆ Eq mR) _
                                    rw [hW]; framecalc

#assert_std3 srv_send_hrr_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
