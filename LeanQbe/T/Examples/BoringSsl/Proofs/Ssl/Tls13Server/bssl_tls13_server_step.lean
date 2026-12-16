/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.FsmChHelpers
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.FsmFinHelpers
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
# WP Soundness Proof for `bssl_tls13_server_step`
(`Proofs.Ssl.Tls13Server.bssl_tls13_server_step`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Pure & Refinement Helpers -/

private theorem wp_group1_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {e : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop)
    (he : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') → wpRoInd ro Γ Ψ Q X (e (J, ())) m)
    (hb : ∀ xs m', Inv xs m' → wpRoInd ro Γ Ψ Q X (b xs) m') :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) e) m := by
  simp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  exact he J fun xs m' hi => hc.1 xs m' (hb xs m' hi)

private theorem bv8_zext32_add1_trunc8 (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x + 1#32) = x + 1#8 := by
  apply BitVec.eq_of_toNat_eq
  have hlt : x.toNat < 256 := x.isLt
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)]

private theorem step_beU16_eq_decode {inBs : List UInt8} (h5 : 5 ≤ inBs.length) :
    (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0).toNat =
      (decodeU16BE ((inBs.drop 3).take 2)).getD 0 := by
  rw [beU16_toNat_eq_decodeU16BE]; congr 1
  have hlt3 : 3 < inBs.length := by omega
  have hlt4 : 4 < inBs.length := by omega
  rw [List.drop_eq_getElem_cons hlt3, List.take_succ_cons,
    List.drop_eq_getElem_cons hlt4, List.take_succ_cons, List.take_zero]
  simp [List.getD, List.getElem?_eq_getElem hlt3, List.getElem?_eq_getElem hlt4]

private theorem region_split7 (p : BitVec 64) :
    region p 7 = (region p 1 ⋆ region (p + 1#64) 1 ⋆ region (p + 2#64) 1 ⋆
      region (p + 3#64) 1 ⋆ region (p + 4#64) 1 ⋆ region (p + 5#64) 1 ⋆
      region (p + 6#64) 1) := by
  rw [show (7 : Nat) = 1 + 6 by decide, region_split (n1 := 1) (n2 := 6) (by decide),
    show (6 : Nat) = 1 + 5 by decide, region_split (n1 := 1) (n2 := 5) (by decide),
    show (5 : Nat) = 1 + 4 by decide, region_split (n1 := 1) (n2 := 4) (by decide),
    show (4 : Nat) = 1 + 3 by decide, region_split (n1 := 1) (n2 := 3) (by decide),
    show (3 : Nat) = 1 + 2 by decide, region_split (n1 := 1) (n2 := 2) (by decide),
    show (2 : Nat) = 1 + 1 by decide, region_split (n1 := 1) (n2 := 1) (by decide)]
  simp only [BitVec.add_assoc]
  funext m; apply propext; constructor <;> intro h <;> fperm h

private theorem plain_alert_7_bytes (outPtr : BitVec 64) (rc : BitVec 32) :
    (cell (t := i8) outPtr 21#8 ⋆
      cell (t := i8) (outPtr + 1#64) 3#8 ⋆
      cell (t := i8) (outPtr + 2#64) 3#8 ⋆
      cell (t := i8) (outPtr + 3#64) 0#8 ⋆
      cell (t := i8) (outPtr + 4#64) 2#8 ⋆
      cell (t := i8) (outPtr + 5#64) 2#8 ⋆
      cell (t := i8) (outPtr + 6#64) (BitVec.setWidth 8 (-rc &&& 255#32))) =
    Eq ((plainFatalAlertBytes (-rc)).At outPtr) := by
  have hbyte : BitVec.setWidth 8 (-rc &&& 255#32) =
      (UInt8.ofNat ((-rc).toNat % 256)).toBitVec := by
    rw [← alert_byte_eq_ff (-rc)]
  rw [hbyte, plainFatalAlertBytes]
  change _ = bytes outPtr _
  rw [bytes_cons_eq_cell_i8 _ _ _ (by simp), bytes_cons_eq_cell_i8 _ _ _ (by simp),
    bytes_cons_eq_cell_i8 _ _ _ (by simp), bytes_cons_eq_cell_i8 _ _ _ (by simp),
    bytes_cons_eq_cell_i8 _ _ _ (by simp), bytes_cons_eq_cell_i8 _ _ _ (by simp),
    bytes_cons_eq_cell_i8 _ _ _ (by simp), bytes_nil_eq_emp, sep_emp]
  simp only [BitVec.add_assoc]
  funext m; apply propext; constructor <;> intro h <;> fperm h

private theorem srvOutSliceMem_nil {outPtr outLenPtr : BitVec 64} {outCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((if outPtr = 0#64 then emp else region outPtr outCap) ⋆
      cell64 outLenPtr 0#64 ⋆ F) m) :
    (SrvOutSliceMem outPtr outLenPtr outCap [] ⋆ F) m := by
  unfold SrvOutSliceMem
  by_cases ho : outPtr = 0#64
  · simp only [ho, ↓reduceIte, List.length_nil] at hm ⊢; exact hm
  · simp only [ho, ↓reduceIte, List.length_nil, Nat.sub_zero, BitVec.add_zero] at hm ⊢
    rw [show Eq (([] : List UInt8).At outPtr) = emp from bytes_nil_eq_emp outPtr, emp_sep]
    exact hm

private def trBufWiped (tr : SSL_TRANSCRIPT) (trBuf : List UInt8) : List UInt8 :=
  if tr.buffer ≠ 0#64 ∧ tr.buffer_len ≠ 0#64 then
    List.replicate tr.buffer_len.toNat 0 ++ trBuf.drop tr.buffer_len.toNat
  else trBuf

private theorem trBufWiped_len {tr : SSL_TRANSCRIPT} {trBuf : List UInt8}
    (hWf : TrBufWf tr trBuf) (hnn : tr.buffer ≠ 0#64) :
    (trBufWiped tr trBuf).length = trBuf.length := by
  unfold trBufWiped; split
  · rcases hWf with h0 | ⟨_, hle, _⟩
    · exact absurd h0 hnn
    · rw [List.length_append, List.length_replicate, List.length_drop]; omega
  · rfl

private theorem trBufWf_of_failClosed {hs : SSL_HANDSHAKE} {al : BitVec 32}
    {trBuf trBuf' : List UInt8} (hWf : TrBufWf hs.transcript trBuf)
    (hlen : hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBuf.length) :
    TrBufWf (hsFailClosed hs al).transcript trBuf' := by
  rcases hWf with h0 | ⟨hcap, _, hlt⟩
  · exact Or.inl h0
  · by_cases h0 : hs.transcript.buffer = 0#64
    · exact Or.inl h0
    · right
      have hl := hlen h0
      exact ⟨by change hs.transcript.buffer_cap = _; rw [hl]; exact hcap,
        Nat.zero_le _, by omega⟩

private theorem srvHsMatchesPure_failClosed {ro : RoState} {hsPtr : BitVec 64}
    {hs : SSL_HANDSHAKE} {hsBufBs trBuf trBuf' : List UInt8} {st : SrvPureState}
    (al : BitVec 32) (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st)
    (hWf' : TrBufWf (hsFailClosed hs al).transcript trBuf') :
    SrvHsMatchesPure ro hsPtr (hsFailClosed hs al) hsBufBs trBuf' (srvFailPure st al) := by
  rcases hM with ⟨_, _, _, hInHs, hIsSrv, hHrr, hFinV, hCcs, hCid, hGrp, hHl, hKl, hSidL,
    hSid, hRand, _, _, _, _, _, _, _, _, hEmp, hWarn, hConsec, hPeerAl, _, hUnp, hHbEn, hHb,
    hWcap, hWlim, _, _, _, _, _, _, _⟩
  refine ⟨rfl, rfl, by rfl, hInHs, hIsSrv, hHrr, hFinV, hCcs, hCid, hGrp, hHl, hKl, hSidL,
    hSid, hRand, c0ArrToByteList_zero 32, c0ArrToByteList_zero 32, c0ArrToByteList_zero 65,
    c0ArrToByteList_zero 32, c0ArrToByteList_zero 65, c0ArrToByteList_zero 32,
    (fun _ h => by cases h), (fun _ h => by cases h), hEmp, hWarn, hConsec, hPeerAl, rfl, hUnp,
    hHbEn, hHb, hWcap, hWlim, rfl, (fun _ _ _ h => by cases h), rfl, (fun _ _ _ h => by cases h),
    (fun h => by cases h), (fun _ => ⟨hWf', rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩),
    (fun h => by cases h.2)⟩

private theorem srvHsMatchesPure_set_ccs_sent {ro : RoState} {hsPtr : BitVec 64}
    {hs : SSL_HANDSHAKE} {hsBufBs trBuf : List UInt8} {st : SrvPureState}
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st) :
    SrvHsMatchesPure ro hsPtr (hs.set_ccs_sent 1#8) hsBufBs trBuf { st with ccsSent := true } := by
  rcases hM with ⟨h1, h2, h3, h4, h5, h6, h7, _, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, rfl, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40⟩

private theorem srvHsMatchesPure_failEmit {ro : RoState} {hsPtr outPtr outLenPtr : BitVec 64}
    {hs : SSL_HANDSHAKE} {hsBufBs trBuf trBuf' : List UInt8} {st : SrvPureState}
    (al : BitVec 32) (hLenNN : outLenPtr ≠ 0#64) (hDead : st.dead = false)
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st)
    (hlen : hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBuf.length) :
    SrvHsMatchesPure ro hsPtr (hsAfterSrvFailEmit hs al outPtr outLenPtr) hsBufBs trBuf'
      (srvFailEmitPure st al (decide (outPtr ≠ 0#64))) := by
  have hTrWf : TrBufWf hs.transcript trBuf :=
    (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hDead).2.1
  have hInHs := hM.2.2.2.1
  have hIsSrv := hM.2.2.2.2.1
  have hCcs := hM.2.2.2.2.2.2.2.1
  have hWrSt := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWrIff : hs.write_aead.ctx.aead ≠ 0#64 ↔ st.wrAead?.isSome = true := by
    cases hwr : st.wrAead? with
    | none => rw [hwr] at hWrSt; dsimp only [Option.map, SrvAeadState] at hWrSt; simp [hWrSt]
    | some p => rw [hwr] at hWrSt; simp [hWrSt.1.2.2.2.1]
  have hCondIff : (outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 ∧
      hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8) ↔
      (decide (outPtr ≠ 0#64) = true ∧ st.wrAead?.isSome = true ∧
       (!st.isServer) = true ∧ (!st.ccsSent) = true ∧ st.inHandshake = true) := by
    rw [hWrIff, ← hIsSrv, ← hCcs, ← hInHs]; simp [hLenNN]
  unfold hsAfterSrvFailEmit srvFailEmitPure
  by_cases hc : outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 ∧
      hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8
  · rw [ite_eq_left hc, ite_eq_left (hCondIff.mp hc)]
    exact srvHsMatchesPure_failClosed al (srvHsMatchesPure_set_ccs_sent hM)
      (trBufWf_of_failClosed hTrWf hlen)
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hCondIff.mpr h))]
    exact srvHsMatchesPure_failClosed al hM (trBufWf_of_failClosed hTrWf hlen)

private theorem srvHsMatchesPure_set_warn {ro : RoState} {hsPtr : BitVec 64}
    {hs : SSL_HANDSHAKE} {hsBufBs trBuf : List UInt8} {st : SrvPureState} (nw : BitVec 8)
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st) :
    SrvHsMatchesPure ro hsPtr (hs.set_warning_alert_count nw) hsBufBs trBuf
      { st with warnAlertCount := nw } := by
  rcases hM with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, _, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, rfl, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40⟩

private theorem srvHsMatchesPure_set_peer_alert {ro : RoState} {hsPtr : BitVec 64}
    {hs : SSL_HANDSHAKE} {hsBufBs trBuf : List UInt8} {st : SrvPureState} (pr : BitVec 8)
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st) :
    SrvHsMatchesPure ro hsPtr (hs.set_peer_alert_received pr) hsBufBs trBuf
      { st with peerAlertReceived := pr } := by
  rcases hM with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, _, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, rfl, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40⟩

private theorem srvHsMatchesPure_set_ccs_counts {ro : RoState} {hsPtr : BitVec 64}
    {hs : SSL_HANDSHAKE} {hsBufBs trBuf : List UInt8} {st : SrvPureState} (c1 : BitVec 8)
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st) :
    SrvHsMatchesPure ro hsPtr ((hs.set_empty_record_count c1).set_consec_ccs_count c1)
      hsBufBs trBuf { st with emptyRecCount := c1, consecCcsCount := c1 } := by
  rcases hM with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, _, h25, _, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, rfl, h25, rfl, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40⟩

private theorem srvHsMatchesPure_set_wait {ro : RoState} {hsPtr : BitVec 64}
    {hs : SSL_HANDSHAKE} {hsBufBs trBuf : List UInt8} {st : SrvPureState} (w : BitVec 32)
    (hM : SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st) :
    SrvHsMatchesPure ro hsPtr (hs.set_wait w) hsBufBs trBuf { st with wait := w } := by
  rcases hM with ⟨h1, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40⟩
  exact ⟨h1, rfl, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40⟩

private theorem srvCtxMatchesPure_failClosed {ro : RoState} {ctxPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf trBuf' : List UInt8} {st : SrvPureState}
    (al : BitVec 32) (hDead : st.dead = false)
    (hM : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hlen : ctx.hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBuf.length) :
    SrvCtxMatchesPure ro ctxPtr (srvCtxFailClosed ctx al) hsBufBs trBuf' (srvFailPure st al) := by
  have hTrWf : TrBufWf ctx.hs.transcript trBuf :=
    (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hDead).2.1
  exact ⟨rfl, hM.2.1, srvHsMatchesPure_failClosed al hM.2.2 (trBufWf_of_failClosed hTrWf hlen)⟩

private theorem srvCtxMatchesPure_failEmit {ro : RoState} {ctxPtr outPtr outLenPtr : BitVec 64}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf trBuf' : List UInt8} {st : SrvPureState}
    (al : BitVec 32) (hLenNN : outLenPtr ≠ 0#64) (hDead : st.dead = false)
    (hM : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hlen : ctx.hs.transcript.buffer ≠ 0#64 → trBuf'.length = trBuf.length) :
    SrvCtxMatchesPure ro ctxPtr (srvCtxAfterFailEmit ctx al outPtr outLenPtr) hsBufBs trBuf'
      (srvFailEmitPure st al (decide (outPtr ≠ 0#64))) :=
  ⟨by unfold srvFailEmitPure srvFailPure; split <;> rfl,
   by unfold srvFailEmitPure srvFailPure; split <;> exact hM.2.1,
   srvHsMatchesPure_failEmit al hLenNN hDead hM.2.2 hlen⟩

private theorem hsAeadVtablesRo_failClosed {ro : RoState} {m : Mem 64}
    (hs : SSL_HANDSHAKE) (al : BitVec 32) :
    HsAeadVtablesRo ro m (hsFailClosed hs al) :=
  ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩

private theorem hsAeadVtablesRo_failEmit {ro : RoState} {m : Mem 64}
    (hs : SSL_HANDSHAKE) (al : BitVec 32) (outPtr outLenPtr : BitVec 64) :
    HsAeadVtablesRo ro m (hsAfterSrvFailEmit hs al outPtr outLenPtr) :=
  hsAeadVtablesRo_failClosed _ al

private theorem srvCtxBufPreserved_failEmit (ctx : SSL_SERVER_CTX) (al : BitVec 32)
    (outPtr outLenPtr : BitVec 64) :
    SrvCtxBufPreserved (srvCtxAfterFailEmit ctx al outPtr outLenPtr) ctx := by
  unfold srvCtxAfterFailEmit hsAfterSrvFailEmit
  split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem srvStepChPure_rc_cases (st : SrvPureState) (certDer privSeed recBs : List UInt8)
    (hasOut : Bool) :
    let r := (srvStepChPure st certDer privSeed recBs hasOut).rc
    r = 1#32 ∨ r = 2#32 ∨ r.toInt < 0 := by
  have hEcdheErr : ∀ stX al stE, srvComputeEcdheState stX = .err al stE → (-al).toInt < 0 := by
    intro stX al stE h; unfold srvComputeEcdheState at h
    split at h
    · dsimp only at h
      cases hkg1 : srvP256KeygenSec1 stX.ecdhePrivate with
      | some pub =>
        rw [hkg1] at h; dsimp only at h
        split at h
        · cases h; decide
        · cases h
      | none =>
        rw [hkg1] at h; dsimp only at h
        cases hkg2 : srvP256KeygenSec1 (p256ClampBytes stX.ecdhePrivate) with
        | none => rw [hkg2] at h; cases h; decide
        | some pub =>
          rw [hkg2] at h; dsimp only at h
          split at h
          · cases h; decide
          · cases h
    · dsimp only at h; split at h
      · cases h; decide
      · cases h
  have hFlightErr : ∀ stX chBs al posErr stF,
      srvFlightPure stX certDer privSeed chBs 0 16384 = .err al posErr stF → (-al).toInt < 0 := by
    intro stX chBs al posErr stF h; unfold srvFlightPure at h
    cases he : srvComputeEcdheState stX with
    | err alE stE => rw [he] at h; cases h; exact hEcdheErr stX al stE he
    | ok stE =>
      rw [he] at h; dsimp only at h
      split at h; · cases h; decide
      split at h; · cases h; decide
      rename_i c bt0 _
      generalize (if stE.sendCcs = true ∧ (!stE.ccsSent) = true ∧
          0 + (emitShRecBytes stE.selectedGroup stE.cipherId false
            (stE.legacySid.take stE.legacySidLen.toNat) stE.serverRandom
            stE.ecdhePublicX stE.ecdhePublicP).length + 6 ≤ 16384
        then ccsRecordBytes else []) = ccsOpt at h
      split at h; · cases h; decide
      split at h; · cases h; decide
      split at h; · cases h; decide
      split at h; · cases h; decide
      split at h; · cases h; decide
      split at h; · cases h; decide
      cases h
  have hRunFlight : ∀ stX chBs,
      let r := (if !hasOut then (⟨-80#32, stX, []⟩ : SrvStepRes)
        else match srvFlightPure stX certDer privSeed chBs 0 16384 with
          | .ok _ flightBs stF => ⟨1#32, stF, flightBs⟩
          | .err al _ stF => ⟨-al, stF, []⟩).rc
      r = 1#32 ∨ r = 2#32 ∨ r.toInt < 0 := fun stX chBs => by
    dsimp only; split
    · exact Or.inr (Or.inr (show (-80#32 : BitVec 32).toInt < 0 by decide))
    · cases hf : srvFlightPure stX certDer privSeed chBs 0 16384 with
      | ok _ _ _ => exact Or.inl rfl
      | err al posErr stF => exact Or.inr (Or.inr (hFlightErr stX chBs al posErr stF hf))
  have hHrr : ∀ stX chBs sidBs,
      let r := (srvSendHrrPure stX chBs sidBs hasOut).rc
      r = 1#32 ∨ r = 2#32 ∨ r.toInt < 0 := fun stX chBs sidBs => by
    dsimp only; unfold srvSendHrrPure
    split; · exact Or.inr (Or.inr (show (-47#32 : BitVec 32).toInt < 0 by decide))
    dsimp only; split
    · exact Or.inr (Or.inr (show (-80#32 : BitVec 32).toInt < 0 by decide))
    · split; · exact Or.inr (Or.inr (show (-80#32 : BitVec 32).toInt < 0 by decide))
      exact Or.inl rfl
  have hDisp : ∀ stX chBs,
      let r := (srvDispatchChPure stX certDer privSeed chBs hasOut).rc
      r = 1#32 ∨ r = 2#32 ∨ r.toInt < 0 := fun stX chBs => by
    dsimp only; unfold srvDispatchChPure; dsimp only
    split; · exact Or.inr (Or.inr (show (-10#32 : BitVec 32).toInt < 0 by decide))
    split; · exact Or.inr (Or.inr (show (-10#32 : BitVec 32).toInt < 0 by decide))
    split; · exact Or.inr (Or.inr (show (-50#32 : BitVec 32).toInt < 0 by decide))
    have hp := chpParseChCorePure_props (chBs.drop 4)
    cases hch : chpParseChCorePure (chBs.drop 4) with
    | err code => rw [hch] at hp; exact Or.inr (Or.inr hp)
    | ok cipher sid grpBits ox op =>
      dsimp only; split
      · split; · exact Or.inr (Or.inr (show (-47#32 : BitVec 32).toInt < 0 by decide))
        split
        · cases op with
          | some _ => exact hRunFlight _ _
          | none => exact hHrr _ _ _
        · split; · exact hRunFlight _ _
          exact hHrr _ _ _
      · generalize (if (grpBits &&& 2#8) ≠ 0#8 then (0x001d#16 : BitVec 16) else 0x0017#16) = selGrp
        generalize (if cipher == 0x1302#16 then 48 else 32) = hl
        generalize (if cipher == 0x1301#16 then 16 else 32) = kl
        generalize
          (if sid.length > 0 then sid ++ stX.legacySid.drop sid.length else stX.legacySid) = lsid
        split
        · cases op with
          | some _ => exact hRunFlight _ _
          | none => exact hHrr _ _ _
        · split; · exact hRunFlight _ _
          exact hHrr _ _ _
  dsimp only; unfold srvStepChPure
  split; · exact Or.inr (Or.inr (show (-10#32 : BitVec 32).toInt < 0 by decide))
  dsimp only; split
  · split; · exact Or.inr (Or.inr (show (-10#32 : BitVec 32).toInt < 0 by decide))
    exact Or.inr (Or.inl rfl)
  · split
    · split; · exact Or.inr (Or.inr (show (-47#32 : BitVec 32).toInt < 0 by decide))
      split; · exact Or.inr (Or.inl rfl)
      split; · exact Or.inr (Or.inr (show (-10#32 : BitVec 32).toInt < 0 by decide))
      split; · exact Or.inr (Or.inr (show (-47#32 : BitVec 32).toInt < 0 by decide))
      split; · exact Or.inr (Or.inl rfl)
      exact hDisp _ _
    · split; · exact Or.inr (Or.inr (show (-50#32 : BitVec 32).toInt < 0 by decide))
      exact hDisp _ _

private theorem srvFinStepPure_props (st : SrvPureState) (inPtr : BitVec 64)
    (inBs : List UInt8) (hasOut : Bool) :
    let res := srvFinStepPure st inPtr inBs hasOut
    res.st.sendCcs = st.sendCcs ∧
    (¬ res.rc.toInt < 0 → res.st.srvState = st.srvState) := by
  have hFE : ∀ (st0 : SrvPureState) (al : BitVec 32), (-al).toInt < 0 →
      (srvFailEmitPure st0 al hasOut).sendCcs = st0.sendCcs ∧
      (¬ (-al).toInt < 0 → (srvFailEmitPure st0 al hasOut).srvState = st0.srvState) :=
    fun st0 al hneg =>
      ⟨by unfold srvFailEmitPure srvFailPure; split <;> rfl, fun h => absurd hneg h⟩
  have hOpenErr : ∀ (al : UInt8), srvOpenRecordPure st.rdAead? inBs = .err al →
      (-(al.toBitVec.setWidth 32)).toInt < 0 := fun al herr => by
    unfold srvOpenRecordPure at herr
    cases inBs with
    | nil => cases herr; decide
    | cons b0 r1 => cases r1 with
    | nil => cases herr; decide
    | cons b1 r2 => cases r2 with
    | nil => cases herr; decide
    | cons b2 r3 => cases r3 with
    | nil => cases herr; decide
    | cons b3 r4 => cases r4 with
    | nil => cases herr; decide
    | cons b4 rest =>
      dsimp only at herr
      split at herr; · cases herr; decide
      split at herr; · cases herr; decide
      split at herr; · cases herr; decide
      cases hrd : st.rdAead? with
      | none => rw [hrd] at herr; cases herr; decide
      | some p =>
        rcases p with ⟨c, keys, seq⟩
        rw [hrd] at herr; dsimp only at herr
        split at herr; · cases herr; decide
        split at herr; · cases herr; decide
        exact alert_neg_slt_zero al (open_err_pos herr)
  have hVerify : ∀ (stR : SrvPureState) (msgBs : List UInt8),
      (srvFinVerifyPure stR msgBs hasOut).st.sendCcs = stR.sendCcs ∧
      (¬ (srvFinVerifyPure stR msgBs hasOut).rc.toInt < 0 →
        (srvFinVerifyPure stR msgBs hasOut).st.srvState = stR.srvState) := fun stR msgBs => by
    unfold srvFinVerifyPure; dsimp only
    cases cipherIdToCipher? stR.cipherId with
    | none => exact hFE stR 51#32 (by decide)
    | some c =>
      cases stR.bt.getHash with
      | none => exact hFE stR 51#32 (by decide)
      | some th =>
        cases stR.hsSecrets? with
        | none => exact hFE stR 51#32 (by decide)
        | some secs =>
          dsimp only; split
          · exact hFE stR 51#32 (by decide)
          · exact ⟨rfl, fun _ => rfl⟩
  dsimp only; unfold srvFinStepPure; dsimp only
  split; · exact ⟨rfl, fun h => absurd (show (-80#32 : BitVec 32).toInt < 0 by decide) h⟩
  split; · exact ⟨rfl, fun _ => rfl⟩
  split; · exact hFE st 50#32 (by decide)
  split
  · split; · exact hFE st 70#32 (by decide)
    split; · exact ⟨rfl, fun _ => rfl⟩
    exact hFE st 10#32 (by decide)
  · cases ho : srvOpenRecordPure st.rdAead? inBs with
    | err al => exact hFE st (al.toBitVec.setWidth 32) (hOpenErr al ho)
    | ok ptBs ctype =>
      dsimp only; split
      · cases hal : srvAlertOutcomePure st.warnAlertCount ptBs with
        | warningUserCanceled nw => exact ⟨rfl, fun _ => rfl⟩
        | warningOverflow nw =>
          exact hFE { st with rdAead? := _, warnAlertCount := nw } 10#32 (by decide)
        | peerFatal pr pad =>
          have hneg : (-pad).toInt < 0 := by
            unfold srvAlertOutcomePure at hal
            cases ptBs with
            | nil => cases hal | cons a r1 => cases r1 with
            | nil => cases hal | cons b r2 => cases r2 with
            | cons _ _ => cases hal | nil =>
              by_cases ha1 : a = 1
              · simp only [ha1, beq_self_eq_true, ↓reduceIte] at hal
                by_cases hb0 : b = 0
                · simp [hb0] at hal
                · by_cases hb90 : b = 90
                  · simp [hb90] at hal
                    split at hal <;> cases hal
                  · simp [hb0, hb90] at hal
              · by_cases ha2 : a = 2
                · simp only [ha2, beq_self_eq_true, ↓reduceIte] at hal
                  have hne21 : ((2 : UInt8) == 1) = false := rfl
                  rw [hne21] at hal; simp only [Bool.false_eq_true, ↓reduceIte] at hal
                  injection hal with _ hp; subst hp
                  by_cases hb0 : b = 0
                  · simp [hb0]
                  · simp only [hb0, ne_eq, not_false_eq_true, ↓reduceIte]
                    have hbpos : 0 < b.toNat := by
                      by_cases hz : b.toNat = 0
                      · exfalso; exact hb0 (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hz))
                      · omega
                    exact alert_neg_slt_zero b hbpos
                · simp [ha1, ha2] at hal
          exact ⟨rfl, fun h => absurd hneg h⟩
        | closeNotifyReject =>
          exact ⟨rfl, fun h => absurd (show (-10#32 : BitVec 32).toInt < 0 by decide) h⟩
        | failEmit al =>
          have hneg : (-al).toInt < 0 := by
            unfold srvAlertOutcomePure at hal
            cases ptBs with
            | nil => cases hal; decide | cons a r1 => cases r1 with
            | nil => cases hal; decide | cons b r2 => cases r2 with
            | cons _ _ => cases hal; decide | nil =>
              by_cases ha1 : a = 1
              · simp only [ha1, beq_self_eq_true, ↓reduceIte] at hal
                by_cases hb0 : b = 0
                · simp [hb0] at hal
                · by_cases hb90 : b = 90
                  · simp [hb90] at hal
                    split at hal <;> cases hal
                  · simp [hb0, hb90] at hal; subst hal; decide
              · by_cases ha2 : a = 2
                · simp [ha2] at hal
                · simp [ha1, ha2] at hal; subst hal; decide
          exact hFE _ al hneg
      · split; · exact hFE _ 10#32 (by decide)
        split
        · split; · exact hFE _ 47#32 (by decide)
          split; · exact ⟨rfl, fun _ => rfl⟩
          split; · exact hFE _ 10#32 (by decide)
          split; · exact hFE _ 47#32 (by decide)
          split; · exact ⟨rfl, fun _ => rfl⟩
          split; · exact hFE _ 10#32 (by decide)
          split; · exact hFE _ 50#32 (by decide)
          exact hVerify _ _
        · split; · exact hFE _ 50#32 (by decide)
          split; · exact hFE _ 10#32 (by decide)
          split; · exact hFE _ 10#32 (by decide)
          split; · exact hFE _ 50#32 (by decide)
          exact hVerify _ _

/-! ## 2. Transcript-Preserving Fail/Alert & FSM Spec Adapters -/

private theorem step_fsm_fail_spec_wrap {ro : RoState} {ctxPtr : BitVec 64} {al : BitVec 32}
    {ctx : SSL_SERVER_CTX} {trBuf : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hCtxNN : ctxPtr ≠ 0#64) (hTrWf : TrBufWf ctx.hs.transcript trBuf)
    (hVt : HsAeadVtablesRo ro m ctx.hs) (hD : m.inter ro.mem = ∅)
    (hm : (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆ F) m)
    (hQ : ∀ m', m'.inter ro.mem = ∅ →
      (Eq ((srvCtxFailClosed ctx al).At ctxPtr) ⋆
        TrBufMem ctx.hs.transcript (trBufWiped ctx.hs.transcript trBuf) ⋆ F) m' →
      Q (-al, ()) m') :
    fsmFailSpec ro (ctxPtr, al, ()) m Q X := by
  by_cases hbn : ctx.hs.transcript.buffer = 0#64
  · rw [TrBufMem, ite_eq_left hbn, sep_emp] at hm
    obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff hm
    refine ⟨ctx, trBuf, Eq m_rem, hCtxNN, hTrWf, hVt,
      by rw [TrBufMem, ite_eq_left hbn, sep_emp]; exact hmR, fun m' hm' => ?_⟩
    rw [TrBufMem, ite_eq_left hbn, sep_emp] at hm'
    exact hQ m' (sep_replace_ctx_ro_disj hD hmR hm').1
      (by rw [TrBufMem, ite_eq_left hbn, sep_emp]; exact sep_eq_rem_elim_ff hFrem hm')
  · obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
      (by fperm hm : ((Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf) ⋆ F) m)
    refine ⟨ctx, trBuf, Eq m_rem, hCtxNN, hTrWf, hVt, by fperm hmR, fun m' hm' => ?_⟩
    have hD' : m'.inter ro.mem = ∅ := by
      have hdom := sep_same_dom_srv
        (A1 := Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf)
        (A2 := Eq ((srvCtxFailClosed ctx al).At ctxPtr) ⋆
          TrBufMem ctx.hs.transcript (trBufWiped ctx.hs.transcript trBuf))
        (B1 := Eq m_rem) (B2 := Eq m_rem)
        (fun a1 a2 ha1 ha2 => sep_same_dom_srv
          (fun x1 x2 hx1 hx2 => by
            subst hx1 hx2; exact at_same_dom_of_len_srv (by simp [SSL_SERVER_CTX.toBytes_length]))
          (trBufMem_same_dom_srv rfl fun hb => (trBufWiped_len hTrWf hb).symm) ha1 ha2)
        eq_same_dom_srv hmR (by fperm hm')
      exact mem_inter_ro_of_same_dom_srv hdom hD
    have hm'2 := sep_eq_rem_elim_ff hFrem (by fperm hm' :
      ((Eq ((srvCtxFailClosed ctx al).At ctxPtr) ⋆
        TrBufMem ctx.hs.transcript (trBufWiped ctx.hs.transcript trBuf)) ⋆ Eq m_rem) m')
    exact hQ m' hD' (by fperm hm'2)

private theorem step_fail_emit_spec {ro : RoState}
    {ctxPtr outPtr outLenPtr : BitVec 64} {alert : BitVec 32} {allowP : BitVec 8}
    {ctx : SSL_SERVER_CTX} {hsBufBs trBuf : List UInt8} {outCap : Nat}
    {wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hCtxV : CtxPtrValid ctxPtr) (hVtab1 : HsAeadVtablesRo ro m1 ctx.hs)
    (hNullRes1 : tlsBothNullReserved ro m1) (hTrWf : TrBufWf ctx.hs.transcript trBuf)
    (hWrAead : SrvAeadState ro ctx.hs.write_aead wrAead?) (hLenNN : outLenPtr ≠ 0#64)
    (hOutCap : outPtr ≠ 0#64 → 30 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64)
    (hD1 : m1.inter ro.mem = ∅)
    (hm1 : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ R) m1)
    (hQ : let ctxF := srvCtxAfterFailEmit ctx alert outPtr outLenPtr
      ∀ m', m'.inter ro.mem = ∅ →
        (Eq (ctxF.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
          TrBufMem ctx.hs.transcript (trBufWiped ctx.hs.transcript trBuf) ⋆
          SrvFailEmitOutMem ctx.hs alert (decide (allowP ≠ 0#8)) wrAead?
            outPtr outLenPtr outCap 0#64 ⋆ R) m' → Q (-alert, ()) m') :
    fsmFailEmitSpec ro (ctxPtr, alert, outPtr, outLenPtr, allowP, ()) m1 Q X := by
  refine ⟨ctx, trBuf, outCap, 0#64, wrAead?, SrvWorkMem ctx.hs hsBufBs ⋆ R,
    hCtxV, hVtab1, hTrWf, hWrAead,
    fun ⟨ho, _⟩ => ⟨(hOutCap ho).1, by have := (hOutCap ho).2; omega⟩,
    fun ⟨ho, _, _⟩ => ⟨hNullRes1, fun _ =>
      ptr_add_ne_zero ho (hOutCap ho).2 (by have := (hOutCap ho).1; omega)⟩,
    by rw [ite_eq_right hLenNN]; fperm hm1, hD1,
    fun m' hD' hm' => hQ m' hD' (by fperm hm')⟩

private theorem step_fail_closed_hs_tr {ro : RoState} {hsPtr : BitVec 64} {al : BitVec 32}
    {hs : SSL_HANDSHAKE} {trBuf : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost}
    (hHsNN : hsPtr ≠ 0#64) (hVt : HsAeadVtablesRo ro m hs) (hTrWf : TrBufWf hs.transcript trBuf)
    (hD : m.inter ro.mem = ∅) (hm : (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆ F) m)
    (hQ : ∀ m', m'.inter ro.mem = ∅ →
      (Eq ((hsFailClosed hs al).At hsPtr) ⋆
        TrBufMem hs.transcript (trBufWiped hs.transcript trBuf) ⋆ F) m' → Q () m') :
    bsslTls13FailClosedSpec ro (hsPtr, al, ()) m Q X := by
  dsimp only [bsslTls13FailClosedSpec]; rw [ite_eq_right hHsNN]
  have hmW := trBuf_wipe_pre_ff hs trBuf hTrWf (F := Eq (hs.At hsPtr) ⋆ F) (by fperm hm)
  let trRest : Mem 64 → Prop :=
    if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
      Eq ((trBuf.drop hs.transcript.buffer_len.toNat).At
        (hs.transcript.buffer + BitVec.ofNat 64 hs.transcript.buffer_len.toNat))
    else TrBufMem hs.transcript trBuf
  obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
    (by fperm hmW : ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs) ⋆ (trRest ⋆ F)) m)
  refine ⟨hs, Eq m_rem, hVt.1, hVt.2, ?_⟩
  by_cases hb : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
  · rw [ite_eq_left hb]
    have hPre : HsTrWipePre hs = region hs.transcript.buffer hs.transcript.buffer_len.toNat := by
      unfold HsTrWipePre; rw [ite_eq_left hb]
    rw [hPre] at hmR
    refine ⟨by fperm hmR, fun m' hm' => ?_⟩
    have hD' := (sep_dom_eq_ro hD hmR (by fperm hm')
      (dom_eq_sep (dom_eq_bytes_bytes (by simp [SSL_HANDSHAKE.toBytes_length]))
        (dom_eq_reg_bytes List.length_replicate))).1
    have hm'1 := sep_eq_rem_elim_ff hFrem (by fperm hm')
    have hPost := trBuf_wipe_post_ff hs trBuf hTrWf
      (F := Eq ((hsFailClosed hs al).At hsPtr) ⋆ F)
      (by unfold HsTrWipePost; rw [ite_eq_left hb]; dsimp only [trRest] at hm'1; fperm hm'1)
    exact hQ m' hD' (by unfold trBufWiped; fperm hPost)
  · rw [ite_eq_right hb]
    have hPre : HsTrWipePre hs = emp := by unfold HsTrWipePre; rw [ite_eq_right hb]
    rw [hPre, sep_emp] at hmR
    refine ⟨hmR, fun m' hm' => ?_⟩
    have hD' := (sep_replace_hs_ro_disj hD hmR hm').1
    have hm'1 := sep_eq_rem_elim_ff hFrem hm'
    have hPost := trBuf_wipe_post_ff hs trBuf hTrWf
      (F := Eq ((hsFailClosed hs al).At hsPtr) ⋆ F)
      (by unfold HsTrWipePost; rw [ite_eq_right hb, emp_sep]
          dsimp only [trRest] at hm'1; fperm hm'1)
    exact hQ m' hD' (by unfold trBufWiped; fperm hPost)

private theorem step_fail_emit_hs_tr {ro : RoState} {hsPtr outPtr outLenPtr : BitVec 64}
    {al : BitVec 32} {allowP : BitVec 8} {hs : SSL_HANDSHAKE} {trBuf : List UInt8}
    {outCap : Nat} {wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hHsV : HsPtrValid hsPtr) (hVt : HsAeadVtablesRo ro m hs) (hTrWf : TrBufWf hs.transcript trBuf)
    (hWrAead : SrvAeadState ro hs.write_aead wrAead?) (hLenNN : outLenPtr ≠ 0#64)
    (hOutCap : outPtr ≠ 0#64 → 30 ≤ outCap ∧ outCap ≤ 2 ^ 64)
    (hNullRes : outPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 → tlsBothNullReserved ro m ∧
      (hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8 → outPtr + 6#64 ≠ 0#64))
    (hD : m.inter ro.mem = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ F) m)
    (hQ : ∀ m', m'.inter ro.mem = ∅ →
      (Eq ((hsAfterSrvFailEmit hs al outPtr outLenPtr).At hsPtr) ⋆
        TrBufMem hs.transcript (trBufWiped hs.transcript trBuf) ⋆
        SrvFailEmitOutMem hs al (decide (allowP ≠ 0#8)) wrAead? outPtr outLenPtr outCap 0#64 ⋆
        F) m' → Q (-al, ()) m') :
    bsslTls13FailEmitSpec ro (hsPtr, al, outPtr, outLenPtr, allowP, ()) m Q X := by
  dsimp only [bsslTls13FailEmitSpec]
  by_cases ho : outPtr = 0#64
  · rw [ite_eq_left (Or.inl ho)]
    refine step_fail_closed_hs_tr hHsV.1 hVt hTrWf hD
      (F := (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ F)
      (by fperm hm) fun m' hD' hm' => hQ m' hD' ?_
    have hhsEq : hsAfterSrvFailEmit hs al outPtr outLenPtr = hsFailClosed hs al := by
      simp [hsAfterSrvFailEmit, ho]
    rw [hhsEq, SrvFailEmitOutMem, ite_eq_left (Or.inl ho), ite_eq_left ho, ite_eq_right hLenNN]
    rw [ite_eq_left ho] at hm'; fperm hm'
  · have hno : ¬ (outPtr = 0#64 ∨ outLenPtr = 0#64) := by rintro (h | h) <;> contradiction
    rw [ite_eq_right hno]; rw [ite_eq_right ho] at hm
    obtain ⟨hCap30, hCapMax⟩ := hOutCap ho
    let trRest : Mem 64 → Prop :=
      if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
        Eq ((trBuf.drop hs.transcript.buffer_len.toNat).At
          (hs.transcript.buffer + BitVec.ofNat 64 hs.transcript.buffer_len.toNat))
      else TrBufMem hs.transcript trBuf
    have hmTr : (HsTrWipePre hs ⋆ Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆
        cell64 outLenPtr 0#64 ⋆ trRest ⋆ F) m := by
      have h1 := trBuf_wipe_pre_ff hs trBuf hTrWf
        (F := Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ F) (by fperm hm)
      dsimp only [trRest]; fperm h1
    have hDomTr : ∀ mp mq k, HsTrWipePre hs mp → HsTrWipePost hs mq → (k ∈ mp ↔ k ∈ mq) := by
      intro mp mq k hp hq; unfold HsTrWipePre at hp; unfold HsTrWipePost at hq
      split at hp
      · rename_i hb; rw [ite_eq_left hb] at hq
        exact dom_eq_reg_bytes List.length_replicate mp mq k hp hq
      · rename_i hb; rw [ite_eq_right hb] at hq
        rw [emp_iff.mp hp, emp_iff.mp hq]
    have hDomCell : ∀ (v : BitVec 64) mp mq k,
        region outLenPtr 8 mp → cell64 outLenPtr v mq → (k ∈ mp ↔ k ∈ mq) := fun v =>
      dom_eq_reg_bytes (bs := Int.toBytes 8 v.toInt) (Int.toBytes_length 8 v.toInt)
    have hDomHs : ∀ (hs1 : SSL_HANDSHAKE) mp mq k,
        Eq (hs.At hsPtr) mp → Eq (hs1.At hsPtr) mq → (k ∈ mp ↔ k ∈ mq) := fun hs1 =>
      dom_eq_bytes_bytes (a := hs.toBytes) (b := hs1.toBytes)
        (by simp [SSL_HANDSHAKE.toBytes_length])
    have hFinish : ∀ (hs1 : SSL_HANDSHAKE) (outP : Mem 64 → Prop) (m' : Mem 64),
        m'.inter ro.mem = ∅ →
        (Eq ((hsFailClosed hs1 al).At hsPtr) ⋆ HsTrWipePost hs ⋆ outP ⋆ trRest ⋆ F) m' →
        (hsFailClosed hs1 al = hsAfterSrvFailEmit hs al outPtr outLenPtr) →
        (∀ m0, outP m0 →
          SrvFailEmitOutMem hs al (decide (allowP ≠ 0#8)) wrAead? outPtr outLenPtr outCap 0#64 m0) →
        Q (-al, ()) m' := fun hs1 outP m' hD' hm' hEq hOut => by
      have h1 := trBuf_wipe_post_ff hs trBuf hTrWf
        (F := Eq ((hsFailClosed hs1 al).At hsPtr) ⋆ outP ⋆ F)
        (by dsimp only [trRest] at hm'; fperm hm')
      obtain ⟨mo, mr, hu, hd, hmo, hmr⟩ := sep_iff.mp
        (by fperm h1 : (outP ⋆ (Eq ((hsFailClosed hs1 al).At hsPtr) ⋆
          TrBufMem hs.transcript (trBufWiped hs.transcript trBuf) ⋆ F)) m')
      have hcomb := sep_iff.mpr ⟨mo, mr, hu, hd, hOut mo hmo, hmr⟩
      exact hQ m' hD' (by rw [← hEq]; fperm hcomb)
    by_cases ha0 : hs.write_aead.ctx.aead = 0#64
    · by_cases hap : allowP = 0#8
      · obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
          (by framecalc using hmTr : ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outLenPtr 8) ⋆
            (region outPtr outCap ⋆ trRest ⋆ F)) m)
        refine ⟨hs, Eq m_rem, hHsV, hVt, ?_⟩
        rw [ite_eq_left ha0, ite_eq_left hap]
        refine ⟨by fperm hmR, fun m' hm' => ?_⟩
        have hD' := (sep_dom_eq_ro hD hmR
          (by fperm hm' : ((Eq ((hsFailClosed hs al).At hsPtr) ⋆ HsTrWipePost hs ⋆
            cell64 outLenPtr 0#64) ⋆ Eq m_rem) m')
          (dom_eq_sep (dom_eq_sep (hDomHs _) hDomTr) (hDomCell 0#64))).1
        have hm'2 := sep_eq_rem_elim_ff hFrem (by fperm hm')
        refine hFinish hs (region outPtr outCap ⋆ cell64 outLenPtr 0#64) m' hD' (by fperm hm'2)
          (by simp [hsAfterSrvFailEmit, ha0]) fun m0 hm0 => ?_
        rw [SrvFailEmitOutMem, ite_eq_right hno, ite_eq_right (by simp [ha0])]
        have hbs : srvFailEmitBytes hs al (decide (allowP ≠ 0#8)) wrAead? = [] := by
          simp [srvFailEmitBytes, ha0, hap]
        rw [hbs]; simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
        rw [show Eq (([] : List UInt8).At outPtr) = emp from bytes_nil_eq_emp outPtr, emp_sep]
        exact hm0
      · have hsp7 : region outPtr outCap =
            (region outPtr 7 ⋆ region (outPtr + 7#64) (outCap - 7)) := by
          conv => lhs; rw [show outCap = 7 + (outCap - 7) by omega]
          exact region_split (n1 := 7) (n2 := outCap - 7) (by omega)
        rw [hsp7] at hmTr
        obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
          (by framecalc using hmTr : ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outPtr 7 ⋆
            region outLenPtr 8) ⋆ (region (outPtr + 7#64) (outCap - 7) ⋆ trRest ⋆ F)) m)
        refine ⟨hs, Eq m_rem, hHsV, hVt, ?_⟩
        rw [ite_eq_left ha0, ite_eq_right hap]
        refine ⟨by fperm hmR, fun m' hm' => ?_⟩
        have hD' := (sep_dom_eq_ro hD hmR
          (by fperm hm' : ((Eq ((hsFailClosed hs al).At hsPtr) ⋆ HsTrWipePost hs ⋆
            Eq ((plainFatalAlertRecord al).At outPtr) ⋆ cell64 outLenPtr 7#64) ⋆ Eq m_rem) m')
          (dom_eq_sep (dom_eq_sep (dom_eq_sep (hDomHs _) hDomTr)
            (dom_eq_reg_bytes (bs := plainFatalAlertRecord al) rfl)) (hDomCell 7#64))).1
        have hm'2 := sep_eq_rem_elim_ff hFrem (by fperm hm')
        refine hFinish hs (Eq ((plainFatalAlertRecord al).At outPtr) ⋆
            region (outPtr + 7#64) (outCap - 7) ⋆ cell64 outLenPtr 7#64) m' hD' (by fperm hm'2)
          (by simp [hsAfterSrvFailEmit, ha0]) fun m0 hm0 => ?_
        rw [SrvFailEmitOutMem, ite_eq_right hno, ite_eq_right (by simp [ha0])]
        have hbs : srvFailEmitBytes hs al (decide (allowP ≠ 0#8)) wrAead? =
            plainFatalAlertRecord al := by
          simp only [srvFailEmitBytes, ha0, ne_eq, not_true_eq_false, ↓reduceIte, hap,
            not_false_eq_true, decide_true, plainFatalAlertBytes, plainFatalAlertRecord,
            alert_byte_eq_ff]
        rw [hbs]; exact hm0
    · let sendCcs := hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8
      have hhsEq : hsFailClosed (if sendCcs then hs.set_ccs_sent 1#8 else hs) al =
          hsAfterSrvFailEmit hs al outPtr outLenPtr := by
        unfold hsAfterSrvFailEmit; by_cases hsc : sendCcs
        · simp [ho, hLenNN, ha0, hsc, sendCcs]
        · have : ¬ (outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 ∧
              hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8) :=
            fun ⟨_, _, _, a, b, c⟩ => hsc ⟨a, b, c⟩
          simp [this, hsc]
      by_cases hseq : hs.write_aead.seq = 0xffffffffffffffff#64
      · by_cases hsc : sendCcs
        · have hsp6 : region outPtr outCap =
              (region outPtr 6 ⋆ region (outPtr + 6#64) (outCap - 6)) := by
            conv => lhs; rw [show outCap = 6 + (outCap - 6) by omega]
            exact region_split (n1 := 6) (n2 := outCap - 6) (by omega)
          rw [hsp6] at hmTr
          obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
            (by framecalc using hmTr : ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outPtr 6 ⋆
              region outLenPtr 8) ⋆ (region (outPtr + 6#64) (outCap - 6) ⋆ trRest ⋆ F)) m)
          refine ⟨hs, Eq m_rem, hHsV, hVt, ?_⟩
          rw [ite_eq_right ha0, ite_eq_left hseq]; dsimp only [sendCcs] at hsc; rw [ite_eq_left hsc]
          refine ⟨by fperm hmR, fun m' hm' => ?_⟩
          rw [ite_eq_left hsc, ite_eq_left hsc] at hm'
          have hD' := (sep_dom_eq_ro hD hmR
            (by fperm hm' : ((Eq ((hsFailClosed (hs.set_ccs_sent 1#8) al).At hsPtr) ⋆
              HsTrWipePost hs ⋆ Eq (compatCcsRecord.At outPtr) ⋆ cell64 outLenPtr 0#64) ⋆
              Eq m_rem) m')
            (dom_eq_sep (dom_eq_sep (dom_eq_sep (hDomHs _) hDomTr)
              (dom_eq_reg_bytes (bs := compatCcsRecord) rfl)) (hDomCell 0#64))).1
          have hm'2 := sep_eq_rem_elim_ff hFrem (by fperm hm')
          refine hFinish (hs.set_ccs_sent 1#8) (Eq (compatCcsRecord.At outPtr) ⋆
              region (outPtr + 6#64) (outCap - 6) ⋆ cell64 outLenPtr 0#64) m' hD' (by fperm hm'2)
            (by rw [← hhsEq]; simp [sendCcs, hsc]) fun m0 hm0 => ?_
          rw [SrvFailEmitOutMem, ite_eq_right hno, ite_eq_left ⟨ha0, hseq⟩, hsp6]
          have h6 : compatCcsRecord.length = 6 := rfl; framecalc using hm0
        · obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
            (by framecalc using hmTr : ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outLenPtr 8) ⋆
              (region outPtr outCap ⋆ trRest ⋆ F)) m)
          refine ⟨hs, Eq m_rem, hHsV, hVt, ?_⟩
          rw [ite_eq_right ha0, ite_eq_left hseq]
          dsimp only [sendCcs] at hsc; rw [ite_eq_right hsc]
          refine ⟨by fperm hmR, fun m' hm' => ?_⟩
          rw [ite_eq_right hsc, ite_eq_right hsc, sep_emp] at hm'
          have hD' := (sep_dom_eq_ro hD hmR
            (by fperm hm' : ((Eq ((hsFailClosed hs al).At hsPtr) ⋆ HsTrWipePost hs ⋆
              cell64 outLenPtr 0#64) ⋆ Eq m_rem) m')
            (dom_eq_sep (dom_eq_sep (hDomHs _) hDomTr) (hDomCell 0#64))).1
          have hm'2 := sep_eq_rem_elim_ff hFrem (by fperm hm')
          refine hFinish hs (region outPtr outCap ⋆ cell64 outLenPtr 0#64) m' hD' (by fperm hm'2)
            (by rw [← hhsEq]; simp [sendCcs, hsc]) fun m0 hm0 => ?_
          rw [SrvFailEmitOutMem, ite_eq_right hno, ite_eq_left ⟨ha0, hseq⟩]; exact hm0
      · cases hwr : wrAead? with
        | none => rw [hwr] at hWrAead; exact absurd hWrAead ha0
        | some ck =>
          rcases ck with ⟨c, keys⟩; rw [hwr] at hWrAead
          obtain ⟨hInv, _⟩ := hWrAead; obtain ⟨hNR, hOut6⟩ := hNullRes ⟨ho, ha0⟩
          let ccsOff : Nat := if sendCcs then 6 else 0
          have hsp : region outPtr outCap =
              (region outPtr (ccsOff + 24) ⋆
                region (outPtr + BitVec.ofNat 64 (ccsOff + 24)) (outCap - (ccsOff + 24))) := by
            have hle : ccsOff + 24 ≤ outCap := by dsimp only [ccsOff]; split <;> omega
            conv => lhs; rw [show outCap = (ccsOff + 24) + (outCap - (ccsOff + 24)) by omega]
            exact region_split (n1 := ccsOff + 24) (n2 := outCap - (ccsOff + 24)) (by omega)
          rw [hsp] at hmTr
          obtain ⟨sealedAl, hSeal, hSealL⟩ := seal_alert_ok_len_ff c keys
            (UInt64.ofBitVec hs.write_aead.seq) (UInt8.ofNat (al.toNat % 256)) (by simpa using hseq)
          obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
            (by framecalc using hmTr : ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆
              region outPtr (ccsOff + 24) ⋆ region outLenPtr 8) ⋆
              (region (outPtr + BitVec.ofNat 64 (ccsOff + 24)) (outCap - (ccsOff + 24)) ⋆
                trRest ⋆ F)) m)
          refine ⟨hs, Eq m_rem, hHsV, hVt, ?_⟩
          rw [ite_eq_right ha0, ite_eq_right hseq]
          refine ⟨c, keys, hNR, hOut6, hInv, by fperm hmR, ?_⟩
          rw [alert_byte_eq_ff, hSeal]; intro m' hm'
          have hBsL : ((if sendCcs then compatCcsRecord else []) ++ sealedAl).length =
              ccsOff + 24 := by
            rw [List.length_append, hSealL]; dsimp only [ccsOff]; split <;> rfl
          have hD' := (sep_dom_eq_ro hD hmR
            (by fperm hm' : ((Eq ((hsFailClosed (if sendCcs then hs.set_ccs_sent 1#8 else hs) al).At
              hsPtr) ⋆ HsTrWipePost hs ⋆
              Eq (((if sendCcs then compatCcsRecord else []) ++ sealedAl).At outPtr) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 (ccsOff + 24))) ⋆ Eq m_rem) m')
            (dom_eq_sep (dom_eq_sep (dom_eq_sep (hDomHs _) hDomTr)
              (dom_eq_reg_bytes hBsL)) (hDomCell (BitVec.ofNat 64 (ccsOff + 24))))).1
          have hm'2 := sep_eq_rem_elim_ff hFrem (by fperm hm')
          refine hFinish (if sendCcs then hs.set_ccs_sent 1#8 else hs)
            (Eq (((if sendCcs then compatCcsRecord else []) ++ sealedAl).At outPtr) ⋆
              region (outPtr + BitVec.ofNat 64 (ccsOff + 24)) (outCap - (ccsOff + 24)) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 (ccsOff + 24))) m' hD' (by fperm hm'2) hhsEq
            fun m0 hm0 => ?_
          have hBsEq : srvFailEmitBytes hs al (decide (allowP ≠ 0#8)) (some (c, keys)) =
              (if sendCcs then compatCcsRecord else []) ++ sealedAl := by
            unfold srvFailEmitBytes; rw [ite_eq_left ha0]; dsimp only
            have hS' : tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq)
                [2, UInt8.ofNat (al.toNat % 256)] ssl3RtAlert 0 = .ok sealedAl := hSeal
            rw [hS']; rfl
          rw [SrvFailEmitOutMem, ite_eq_right hno, ite_eq_right (fun h => hseq h.2), hwr, hBsEq]
          rw [hBsL]; exact hm0

private theorem step_process_alert_tr {ro : RoState}
    {hsPtr alertPtr alertLen outPtr outLenPtr : BitVec 64} {allowP : BitVec 8}
    {hs : SSL_HANDSHAKE} {alertBs trBuf : List UInt8} {outCap : Nat}
    {wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hHsV : HsPtrValid hsPtr) (hAlNN : alertPtr ≠ 0#64) (hLenNN : outLenPtr ≠ 0#64)
    (hAlLen : alertBs.length = alertLen.toNat) (hVt : HsAeadVtablesRo ro m hs)
    (hTrWf : TrBufWf hs.transcript trBuf) (hWrAead : SrvAeadState ro hs.write_aead wrAead?)
    (hOutCap : outPtr ≠ 0#64 → 30 ≤ outCap ∧ outCap ≤ 2 ^ 64)
    (hNullRes : outPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 → tlsBothNullReserved ro m ∧
      (hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8 → outPtr + 6#64 ≠ 0#64))
    (hD : m.inter ro.mem = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ F) m)
    (hAlBr : alertLen = 2#64 → BytesReadable ro m alertPtr alertBs)
    (hQ : match srvAlertOutcome hs alertBs with
      | .warningUserCanceled nw =>
        ∀ m', m'.inter ro.mem = ∅ →
          (Eq ((hs.set_warning_alert_count nw).At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
            (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
            cell64 outLenPtr 0#64 ⋆ F) m' → Q (2#32, ()) m'
      | .warningOverflow nw =>
        let hs1 := hs.set_warning_alert_count nw
        ∀ m', m'.inter ro.mem = ∅ →
          (Eq ((hsAfterSrvFailEmit hs1 10#32 outPtr outLenPtr).At hsPtr) ⋆
            TrBufMem hs.transcript (trBufWiped hs.transcript trBuf) ⋆
            SrvFailEmitOutMem hs1 10#32 (decide (allowP ≠ 0#8)) wrAead?
              outPtr outLenPtr outCap 0#64 ⋆ F) m' → Q (-10#32, ()) m'
      | .peerFatal pr pad =>
        ∀ m', m'.inter ro.mem = ∅ →
          (Eq ((hsFailClosed (hs.set_peer_alert_received pr) pad).At hsPtr) ⋆
            TrBufMem hs.transcript (trBufWiped hs.transcript trBuf) ⋆
            (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
            cell64 outLenPtr 0#64 ⋆ F) m' → Q (-pad, ()) m'
      | .closeNotifyReject => Q (0#32, ()) m
      | .failEmit al =>
        ∀ m', m'.inter ro.mem = ∅ →
          (Eq ((hsAfterSrvFailEmit hs al outPtr outLenPtr).At hsPtr) ⋆
            TrBufMem hs.transcript (trBufWiped hs.transcript trBuf) ⋆
            SrvFailEmitOutMem hs al (decide (allowP ≠ 0#8)) wrAead?
              outPtr outLenPtr outCap 0#64 ⋆ F) m' → Q (-al, ()) m') :
    bsslTls13ProcessAlertSpec ro
      (hsPtr, alertPtr, alertLen, outPtr, outLenPtr, allowP, ()) m Q X := by
  dsimp only [bsslTls13ProcessAlertSpec, withZeroOutLen]
  rw [ite_eq_right hLenNN]
  obtain ⟨m_rem, hmR, _⟩ := sep_eq_rem_intro_ff
    (by fperm hm : (cell64 outLenPtr 0#64 ⋆ (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ F)) m)
  refine ⟨Eq m_rem, by framecalc using hmR, fun m1 hm1 => ?_⟩
  have hm1Eq : m1 = m := by
    obtain ⟨m1a, _, hu1, _, h1a, rfl⟩ := sep_iff.mp hm1
    obtain ⟨ma, _, hu, _, ha, rfl⟩ := sep_iff.mp hmR
    rw [← hu1, ← hu, ← h1a, ← ha]
  rw [hm1Eq, ite_eq_right (by rintro (h | h); exact hHsV.1 h; exact hAlNN h)]
  by_cases hlen2 : alertLen ≠ 2#64
  · rw [ite_eq_left hlen2]
    have hnot2 : alertBs.length ≠ 2 := fun h2 => hlen2 (BitVec.eq_of_toNat_eq (by
      change alertLen.toNat = 2; omega))
    have hout : srvAlertOutcome hs alertBs = .failEmit 50#32 := by
      cases alertBs with
      | nil => rfl | cons _ r1 => cases r1 with
      | nil => rfl | cons _ r2 => cases r2 with
      | nil => simp at hnot2 | cons _ _ => rfl
    rw [hout] at hQ
    exact step_fail_emit_hs_tr hHsV hVt hTrWf hWrAead hLenNN hOutCap hNullRes hD hm hQ
  · rw [ite_eq_right hlen2]
    have hlenEq : alertLen = 2#64 := Classical.not_not.mp hlen2
    have hlenB : alertBs.length = 2 := by rw [hAlLen, hlenEq]; rfl
    cases hAl : alertBs with
    | nil => simp [hAl] at hlenB
    | cons lvl r1 => cases r1 with
    | nil => simp [hAl] at hlenB
    | cons desc r2 => cases r2 with
    | cons _ _ => simp [hAl] at hlenB
    | nil =>
      rw [hAl] at hQ
      refine ⟨lvl, desc, hAl ▸ hAlBr hlenEq, ?_⟩
      by_cases hl1 : lvl = 1
      · rw [ite_eq_left hl1]
        by_cases hd0 : desc = sslAdCloseNotify
        · rw [ite_eq_left hd0]
          have hout : srvAlertOutcome hs [lvl, desc] = .closeNotifyReject := by
            simp [srvAlertOutcome, srvAlertOutcomePure, hl1, hd0, sslAdCloseNotify]
          rw [hout] at hQ; exact hQ
        · rw [ite_eq_right hd0]
          by_cases hd90 : desc ≠ sslAdUserCanceled
          · rw [ite_eq_left hd90]
            have hout : srvAlertOutcome hs [lvl, desc] = .failEmit 50#32 := by
              have h0 : desc ≠ 0 := hd0
              have h90 : desc ≠ 90 := hd90
              simp [srvAlertOutcome, srvAlertOutcomePure, hl1, h0, h90]
            rw [hout] at hQ
            exact step_fail_emit_hs_tr hHsV hVt hTrWf hWrAead hLenNN hOutCap hNullRes hD hm hQ
          · rw [ite_eq_right hd90]
            have hd90Eq : desc = 90 := Classical.not_not.mp hd90
            obtain ⟨m_r2, hmR2, hFr2⟩ := sep_eq_rem_intro_ff
              (by fperm hm : (Eq (hs.At hsPtr) ⋆ (TrBufMem hs.transcript trBuf ⋆
                (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                cell64 outLenPtr 0#64 ⋆ F)) m)
            refine ⟨hs, Eq m_r2, hmR2, fun m2 hm2 => ?_⟩
            obtain ⟨hD2, hdom2⟩ := sep_replace_hs_ro_disj hD hmR2 hm2
            have hm2' := sep_eq_rem_elim_ff hFr2 hm2
            let cnt' := hs.warning_alert_count + 1#8
            let hs1 := hs.set_warning_alert_count cnt'
            by_cases h4 : 4 < cnt'.toNat
            · rw [ite_eq_left h4]
              have hout : srvAlertOutcome hs [lvl, desc] = .warningOverflow cnt' := by
                have h4' : 4 < (hs.warning_alert_count.toNat + 1) % 256 := by
                  simpa [cnt', BitVec.toNat_add] using h4
                simp [srvAlertOutcome, srvAlertOutcomePure, hl1, hd90Eq, cnt', h4']
              rw [hout] at hQ
              exact step_fail_emit_hs_tr (hs := hs1) hHsV
                (hsAeadVtablesRo_of_same_aead hVt rfl rfl hD2) hTrWf hWrAead hLenNN hOutCap
                (fun h => let ⟨hr, ho⟩ := hNullRes h; ⟨tlsBothNullReserved_of_dom_eq hr hdom2, ho⟩)
                hD2 (by fperm hm2') hQ
            · rw [ite_eq_right h4]
              have hout : srvAlertOutcome hs [lvl, desc] = .warningUserCanceled cnt' := by
                have h4' : ¬ 4 < (hs.warning_alert_count.toNat + 1) % 256 := by
                  simpa [cnt', BitVec.toNat_add] using h4
                simp [srvAlertOutcome, srvAlertOutcomePure, hl1, hd90Eq, cnt', h4']
              rw [hout] at hQ; exact hQ m2 hD2 (by fperm hm2')
      · rw [ite_eq_right hl1]
        by_cases hl2 : lvl = 2
        · rw [ite_eq_left hl2]
          obtain ⟨m_r2, hmR2, hFr2⟩ := sep_eq_rem_intro_ff
            (by fperm hm : (Eq (hs.At hsPtr) ⋆ (TrBufMem hs.transcript trBuf ⋆
              (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
              cell64 outLenPtr 0#64 ⋆ F)) m)
          refine ⟨hs, Eq m_r2, hmR2, fun m2 hm2 => ?_⟩
          obtain ⟨hD2, _⟩ := sep_replace_hs_ro_disj hD hmR2 hm2
          have hm2' := sep_eq_rem_elim_ff hFr2 hm2
          let peerAd : BitVec 8 := if desc ≠ 0 then desc.toBitVec else 1#8
          let pad : BitVec 32 := if desc ≠ 0 then BitVec.ofNat 32 desc.toNat else 10#32
          have hpadEq : pad = (if desc ≠ 0 then desc.toBitVec.setWidth 32 else 10#32) := by
            dsimp only [pad]; split
            · apply BitVec.eq_of_toNat_eq; have hlt : desc.toNat < 256 := desc.toBitVec.isLt
              simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : desc.toNat < 2 ^ 32)]
            · rfl
          have hout : srvAlertOutcome hs [lvl, desc] = .peerFatal peerAd pad := by
            simp [srvAlertOutcome, srvAlertOutcomePure, hl2, peerAd, hpadEq]
          rw [hout] at hQ
          exact step_fail_closed_hs_tr (hs := hs.set_peer_alert_received peerAd) hHsV.1
            (hsAeadVtablesRo_of_same_aead hVt rfl rfl hD2) hTrWf hD2
            (F := (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
              cell64 outLenPtr 0#64 ⋆ F) (by fperm hm2')
            (fun m' hD' hm' => hQ m' hD' (by fperm hm'))
        · rw [ite_eq_right hl2]
          have hout : srvAlertOutcome hs [lvl, desc] = .failEmit 47#32 := by
            simp [srvAlertOutcome, srvAlertOutcomePure, beq_false_of_ne hl1, beq_false_of_ne hl2]
          rw [hout] at hQ
          exact step_fail_emit_hs_tr hHsV hVt hTrWf hWrAead hLenNN hOutCap hNullRes hD hm hQ

/-! ## 3. Branch Lemmas (`dead/done`, `badLen`, `allowPlain`, `srv_state = 4 / unknown`) -/

private theorem step_dead_done_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {ctxPtr inPtr inLen outPtr outLenPtr ol0 : BitVec 64} {ctx : SSL_SERVER_CTX}
    {R0 : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hm0 : (Eq (ctx.At ctxPtr) ⋆ cell64 outLenPtr ol0 ⋆ R0) m)
    (hBranch : (ctx.hs.dead ≠ 0#8 ∨ ctx.srv_state = 255#32) ∨ ctx.srv_state = 5#32)
    (hQ : if ctx.hs.dead ≠ 0#8 ∨ ctx.srv_state = 255#32 then
        ∀ m', (Eq ((ctx.set_hs_wait 0#32).At ctxPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m' →
          Q (-80#32, ()) m'
      else
        ∀ m', (Eq ((ctx.set_hs_wait 1#32).At ctxPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m' →
          Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_step_body
      (ctxPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_step_body]
  by_cases hdead : ctx.hs.dead ≠ 0#8 ∨ ctx.srv_state = 255#32
  · rw [ite_eq_left hdead] at hQ
    by_cases hd : ctx.hs.dead ≠ 0#8
    · sym => fsteps_nogrp; tactic => framecalc
    · have hd0 : ctx.hs.dead = 0#8 := Classical.not_not.mp hd
      have hst : ctx.srv_state = 255#32 := hdead.resolve_left hd
      sym => fsteps_nogrp; tactic => framecalc
  · rw [ite_eq_right hdead] at hQ
    have hd0 : ctx.hs.dead = 0#8 := Classical.not_not.mp (fun h => hdead (Or.inl h))
    have hst : ctx.srv_state = 5#32 := hBranch.resolve_left hdead
    sym => fsteps_nogrp; tactic => framecalc

private abbrev StepPost (ro : RoState) (ctxPtr outPtr outLenPtr : BitVec 64)
    (ctx : SSL_SERVER_CTX) (outCap : Nat) (R : Mem 64 → Prop) (Q : Post [i32])
    (res : SrvStepRes) : Prop :=
  ∀ (ctx' : SSL_SERVER_CTX) (hsBufBs' trBuf' : List UInt8) m',
    SrvCtxBufPreserved ctx' ctx → m'.inter ro.mem = ∅ → HsAeadVtablesRo ro m' ctx'.hs →
    SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs' trBuf' res.st →
    (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
      SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (res.rc, ()) m'

private theorem step_bad_ns_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFailEmit : Γ.Has "fsm_fail_emit" (fsmFailEmitSpec ro))
    {ctxPtr inPtr inLen outPtr outLenPtr ol0 : BitVec 64} {ctx : SSL_SERVER_CTX}
    {st : SrvPureState} {hsBufBs trBuf : List UInt8} {outCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hd0 : ctx.hs.dead = 0#8) (hNe255 : ctx.srv_state ≠ 255#32) (hNe5 : ctx.srv_state ≠ 5#32)
    (hCtxV : CtxPtrValid ctxPtr) (hVtab : HsAeadVtablesRo ro m ctx.hs)
    (hNullRes : tlsBothNullReserved ro m) (hDead : st.dead = false)
    (hMatch : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hLenNN : outLenPtr ≠ 0#64)
    (hOutCap : outPtr ≠ 0#64 → 30 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64)
    (hm : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr ol0 ⋆ R) m)
    (hDisj : m.inter ro.mem = ∅) (hNS : inPtr = 0#64 ∨ inLen.toNat < 5)
    (hSpec : let allowPlain : Bool := decide (st.srvState = 0#32 ∨ st.srvState = 1#32)
      StepPost ro ctxPtr outPtr outLenPtr ctx outCap R Q
        ⟨-50#32, srvFailEmitPure st 50#32 (decide (outPtr ≠ 0#64)),
         if outPtr ≠ 0#64 then srvFailEmitBytesPure st 50#32 allowPlain else []⟩) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_step_body
      (ctxPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_step_body]
  have hTrWf : TrBufWf ctx.hs.transcript trBuf :=
    (hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hDead).2.1
  have hWrAead := hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨m_ol, hm_ol, hol_rem⟩ := sep_eq_rem_intro_ff
    (by fperm hm : (cell64 outLenPtr ol0 ⋆
      (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ R)) m)
  let m1 := storeMem m i64 outLenPtr 0#64
  have hm1_ol : (cell64 outLenPtr 0#64 ⋆ Eq m_ol) m1 := (store_cell64 0#64 hm_ol).2
  obtain ⟨hD1, hdom1⟩ := sep_replace_cell64_ro_disj hDisj hm_ol hm1_ol
  have hNullRes1 : tlsBothNullReserved ro m1 := tlsBothNullReserved_of_dom_eq hNullRes hdom1
  have hm1' : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ R) m1 := by
    have := sep_eq_rem_elim_ff hol_rem hm1_ol; fperm this
  have hVt1 := hsAeadVtablesRo_of_same_aead hVtab rfl rfl hD1
  have hFE : ∀ (ap : BitVec 8),
      decide (ap ≠ 0#8) = decide (st.srvState = 0#32 ∨ st.srvState = 1#32) →
      wpRoInd ro Γ Ψ Q X
        (.call (as := [i64, i32, i64, i64, i8]) (bs := [i32]) "fsm_fail_emit"
          (Arg.var ctxPtr, Arg.imm 50#32, Arg.var outPtr, Arg.var outLenPtr, Arg.var ap, ())
          fun r => .ret (Arg.var r.fst, ())) m1 := fun ap hap =>
    ⟨_, _, hFailEmit _ _ _ _ (by
      dsimp only [vals, Arg.val]
      refine step_fail_emit_spec hCtxV hVt1 hNullRes1 hTrWf hWrAead hLenNN
        hOutCap hD1 hm1' fun m' hD' hm' => ?_
      rw [hap] at hm'
      refine hSpec (srvCtxAfterFailEmit ctx 50#32 outPtr outLenPtr) hsBufBs
        (trBufWiped ctx.hs.transcript trBuf) m' (srvCtxBufPreserved_failEmit ctx 50#32 _ _)
        hD' (hsAeadVtablesRo_failEmit ctx.hs 50#32 _ _)
        (srvCtxMatchesPure_failEmit 50#32 hLenNN hDead hMatch (trBufWiped_len hTrWf)) ?_
      have := srvOutSliceMem_of_failEmitOutMem hLenNN hMatch.2.2 (by fperm hm')
      fperm this), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
  have hStEq : ctx.srv_state = st.srvState := hMatch.1
  by_cases hi : inPtr = 0#64
  · subst hi
    by_cases hP : ctx.srv_state = 0#32 ∨ ctx.srv_state = 1#32
    · rcases hP with hst | hst <;>
        (sym => fsteps_nogrp; ftactic => exact hFE 1#8 (by simp [← hStEq, hst]))
    · have h0 : ctx.srv_state ≠ 0#32 := fun h => hP (Or.inl h)
      have h1 : ctx.srv_state ≠ 1#32 := fun h => hP (Or.inr h)
      sym => fsteps_nogrp; ftactic => exact hFE 0#8 (by simp [← hStEq, h0, h1])
  · have hlt : inLen.toNat < 5 := hNS.resolve_left hi
    by_cases hP : ctx.srv_state = 0#32 ∨ ctx.srv_state = 1#32
    · rcases hP with hst | hst <;>
        (sym => fsteps_nogrp; ftactic => exact hFE 1#8 (by simp [← hStEq, hst]))
    · have h0 : ctx.srv_state ≠ 0#32 := fun h => hP (Or.inl h)
      have h1 : ctx.srv_state ≠ 1#32 := fun h => hP (Or.inr h)
      sym => fsteps_nogrp; ftactic => exact hFE 0#8 (by simp [← hStEq, h0, h1])

private theorem step_bad_ne_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFailEmit : Γ.Has "fsm_fail_emit" (fsmFailEmitSpec ro))
    (hU16 : Γ.Has "fsm_u16" (fsmU16Spec ro))
    {ctxPtr inPtr inLen outPtr outLenPtr ol0 : BitVec 64} {ctx : SSL_SERVER_CTX}
    {st : SrvPureState} {inBs hsBufBs trBuf : List UInt8} {outCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hd0 : ctx.hs.dead = 0#8) (hNe255 : ctx.srv_state ≠ 255#32) (hNe5 : ctx.srv_state ≠ 5#32)
    (hCtxV : CtxPtrValid ctxPtr) (hVtab : HsAeadVtablesRo ro m ctx.hs)
    (hNullRes : tlsBothNullReserved ro m) (hDead : st.dead = false)
    (hMatch : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hInNN : inPtr ≠ 0#64) (hGe5 : 5 ≤ inLen.toNat) (hInL : inBs.length = inLen.toNat)
    (hNe5L : 5 + (decodeU16BE ((inBs.drop 3).take 2)).getD 0 ≠ inLen.toNat)
    (hLenNN : outLenPtr ≠ 0#64)
    (hOutCap : outPtr ≠ 0#64 → 30 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64)
    (hm : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr ol0 ⋆ R) m)
    (hInBr : TrFrameBytesReadable ro m R inPtr inBs) (hDisj : m.inter ro.mem = ∅)
    (hSpec : let allowPlain : Bool := decide (st.srvState = 0#32 ∨ st.srvState = 1#32)
      StepPost ro ctxPtr outPtr outLenPtr ctx outCap R Q
        ⟨-50#32, srvFailEmitPure st 50#32 (decide (outPtr ≠ 0#64)),
         if outPtr ≠ 0#64 then srvFailEmitBytesPure st 50#32 allowPlain else []⟩) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_step_body
      (ctxPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_step_body]
  have hTrWf : TrBufWf ctx.hs.transcript trBuf :=
    (hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hDead).2.1
  have hWrAead := hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨m_ol, hm_ol, hol_rem⟩ := sep_eq_rem_intro_ff
    (by fperm hm : (cell64 outLenPtr ol0 ⋆
      (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ R)) m)
  let m1 := storeMem m i64 outLenPtr 0#64
  have hm1_ol : (cell64 outLenPtr 0#64 ⋆ Eq m_ol) m1 := (store_cell64 0#64 hm_ol).2
  obtain ⟨hD1, hdom1⟩ := sep_replace_cell64_ro_disj hDisj hm_ol hm1_ol
  have hNullRes1 : tlsBothNullReserved ro m1 := tlsBothNullReserved_of_dom_eq hNullRes hdom1
  have hm1' : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ R) m1 := by
    have := sep_eq_rem_elim_ff hol_rem hm1_ol; fperm this
  have hVt1 := hsAeadVtablesRo_of_same_aead hVtab rfl rfl hD1
  have hFE : ∀ (ap : BitVec 8),
      decide (ap ≠ 0#8) = decide (st.srvState = 0#32 ∨ st.srvState = 1#32) →
      wpRoInd ro Γ Ψ Q X
        (.call (as := [i64, i32, i64, i64, i8]) (bs := [i32]) "fsm_fail_emit"
          (Arg.var ctxPtr, Arg.imm 50#32, Arg.var outPtr, Arg.var outLenPtr, Arg.var ap, ())
          fun r => .ret (Arg.var r.fst, ())) m1 := fun ap hap =>
    ⟨_, _, hFailEmit _ _ _ _ (by
      dsimp only [vals, Arg.val]
      refine step_fail_emit_spec hCtxV hVt1 hNullRes1 hTrWf hWrAead hLenNN
        hOutCap hD1 hm1' fun m' hD' hm' => ?_
      rw [hap] at hm'
      refine hSpec (srvCtxAfterFailEmit ctx 50#32 outPtr outLenPtr) hsBufBs
        (trBufWiped ctx.hs.transcript trBuf) m' (srvCtxBufPreserved_failEmit ctx 50#32 _ _)
        hD' (hsAeadVtablesRo_failEmit ctx.hs 50#32 _ _)
        (srvCtxMatchesPure_failEmit 50#32 hLenNN hDead hMatch (trBufWiped_len hTrWf)) ?_
      have := srvOutSliceMem_of_failEmitOutMem hLenNN hMatch.2.2 (by fperm hm')
      fperm this), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
  have hBr1 : BytesReadable ro m1 inPtr inBs :=
    bytesReadable_of_disj (by fperm hm1') (trFrame_to_bytesReadableDisj_fch hInBr)
  have hU16Br : BytesReadable ro m1 (inPtr + 3#64) [inBs.getD 3 0, inBs.getD 4 0] :=
    bytesReadable_of_two (off := 3) (by omega) (by rw [hInL]; exact inLen.isLt) hBr1
  have hRecNe : 5#64 + BitVec.setWidth 64 (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0) ≠ inLen := by
    intro heq; apply hNe5L
    have h1 := congrArg BitVec.toNat heq
    have hlt16 := (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0).isLt
    rw [BitVec.toNat_add, bv_zext_toNat (by decide), show (5#64 : BitVec 64).toNat = 5 from rfl,
      Nat.mod_eq_of_lt (by omega : 5 + (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0).toNat < 2 ^ 64),
      step_beU16_eq_decode (by omega)] at h1
    exact h1
  have hRunU16 : ∀ (k : Tup Val [i16] → Expr Val Cont [i32]),
      wpRoInd ro Γ Ψ Q X (k (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0, ())) m1 →
      wpRoInd ro Γ Ψ Q X
        (.call (as := [i64]) (bs := [i16]) "fsm_u16"
          (Arg.var (inPtr + BitVec.signExtend 64 (3 : BitVec 32)), ()) k) m1 := fun k hk =>
    ⟨_, _, hU16 _ _ _ _ ⟨inBs.getD 3 0, inBs.getD 4 0,
      by rw [show BitVec.signExtend 64 (3 : BitVec 32) = 3#64 by decide]; exact hU16Br, hk⟩,
      fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
  have hStEq : ctx.srv_state = st.srvState := hMatch.1
  by_cases hP : ctx.srv_state = 0#32 ∨ ctx.srv_state = 1#32
  · rcases hP with hst | hst <;>
      (sym => fsteps_nogrp; ftactic =>
        refine hRunU16 _ ?_; sym => fsteps_nogrp; ftactic => exact hFE 1#8 (by simp [← hStEq, hst]))
  · have h0 : ctx.srv_state ≠ 0#32 := fun h => hP (Or.inl h)
    have h1 : ctx.srv_state ≠ 1#32 := fun h => hP (Or.inr h)
    sym => fsteps_nogrp; ftactic =>
      refine hRunU16 _ ?_; sym => fsteps_nogrp; ftactic => exact hFE 0#8 (by simp [← hStEq, h0, h1])

private theorem step_plain_v_alert_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFail : Γ.Has "fsm_fail" (fsmFailSpec ro))
    (hFailEmit : Γ.Has "fsm_fail_emit" (fsmFailEmitSpec ro))
    (hU16 : Γ.Has "fsm_u16" (fsmU16Spec ro))
    (hProcAlert : Γ.Has "bssl_tls13_process_alert" (bsslTls13ProcessAlertSpec ro))
    {ctxPtr inPtr inLen outPtr outLenPtr ol0 : BitVec 64} {ctx : SSL_SERVER_CTX}
    {st : SrvPureState} {inBs hsBufBs trBuf : List UInt8} {outCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hd0 : ctx.hs.dead = 0#8) (_hNe255 : ctx.srv_state ≠ 255#32) (_hdone : ctx.srv_state ≠ 5#32)
    (hAllowP : ctx.srv_state = 0#32 ∨ ctx.srv_state = 1#32)
    (hCtxV : CtxPtrValid ctxPtr) (hDead : st.dead = false)
    (hMatch : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hVt1 : HsAeadVtablesRo ro (storeMem m i64 outLenPtr 0#64) ctx.hs)
    (hNullRes1 : tlsBothNullReserved ro (storeMem m i64 outLenPtr 0#64))
    (hInNN : inPtr ≠ 0#64) (hGe5 : 5 ≤ inLen.toNat) (hInL : inBs.length = inLen.toNat)
    (hInNoWrap : inPtr.toNat + max 6 inLen.toNat < 2 ^ 64)
    (hLenMatch : 5 + (decodeU16BE ((inBs.drop 3).take 2)).getD 0 = inLen.toNat)
    (hRecNat : (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0).toNat =
      (decodeU16BE ((inBs.drop 3).take 2)).getD 0)
    (hRecBv : 5#64 + BitVec.setWidth 64 (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0) = inLen)
    (hLenNN : outLenPtr ≠ 0#64)
    (hOutCap30 : outPtr ≠ 0#64 → 30 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64)
    (hD1 : (storeMem m i64 outLenPtr 0#64).inter ro.mem = ∅)
    (hm : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr ol0 ⋆ R) m)
    (hm1' : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ R)
      (storeMem m i64 outLenPtr 0#64))
    (hBr1 : BytesReadable ro (storeMem m i64 outLenPtr 0#64) inPtr inBs)
    (hU16Br : BytesReadable ro (storeMem m i64 outLenPtr 0#64)
      (inPtr + 3#64) [inBs.getD 3 0, inBs.getD 4 0])
    (hEarly : inBs.getD 1 0 ≠ 0x03 ∨ 16384 < (decodeU16BE ((inBs.drop 3).take 2)).getD 0 ∨
      inBs.getD 0 0 = 21)
    (hSpec :
      let hasOut := decide (outPtr ≠ 0#64)
      let failEmit (al : BitVec 32) (st0 : SrvPureState) : SrvStepRes :=
        ⟨-al, srvFailEmitPure st0 al hasOut,
          if hasOut then srvFailEmitBytesPure st0 al true else []⟩
      let recBody := (decodeU16BE ((inBs.drop 3).take 2)).getD 0
      let res :=
        if inBs.getD 1 0 ≠ 0x03 then failEmit 70#32 st
        else if 16384 < recBody then failEmit 22#32 st
        else match srvAlertOutcomePure st.warnAlertCount (inBs.drop 5) with
          | .warningUserCanceled nw => ⟨2#32, { st with warnAlertCount := nw }, []⟩
          | .warningOverflow nw => failEmit 10#32 { st with warnAlertCount := nw }
          | .peerFatal pr pad => ⟨-pad, srvFailPure { st with peerAlertReceived := pr } pad, []⟩
          | .closeNotifyReject => ⟨-10#32, srvFailPure st 10#32, []⟩
          | .failEmit al => failEmit al st
      StepPost ro ctxPtr outPtr outLenPtr ctx outCap R Q res) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_step_body
      (ctxPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_step_body]
  have hTrWf : TrBufWf ctx.hs.transcript trBuf :=
    (hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hDead).2.1
  have hWrAead := hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let m1 := storeMem m i64 outLenPtr 0#64
  have hLoadIn : ∀ (off : Nat), off < inBs.length →
      loadVal (roLoadMem ro.mem m1) i8 (inPtr + BitVec.ofNat 64 off) =
        some (inBs.getD off 0).toBitVec := fun off hoff => by
    have h1 := load_byte_readable hoff (by rw [hInL]; exact inLen.isLt) hBr1
    simpa [List.getD, List.getElem?_eq_getElem hoff] using h1
  have hL1 : loadVal (roLoadMem ro.mem m1) i8 (inPtr + BitVec.signExtend 64 (1 : BitVec 32)) =
      some (inBs.getD 1 0).toBitVec := by
    rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 by decide]; exact hLoadIn 1 (by omega)
  have hL0 : loadVal (roLoadMem ro.mem m1) i8 (inPtr + BitVec.signExtend 64 (0 : BitVec 32)) =
      some (inBs.getD 0 0).toBitVec := by
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide]; exact hLoadIn 0 (by omega)
  have hCallFE : ∀ (al : BitVec 32),
      StepPost ro ctxPtr outPtr outLenPtr ctx outCap R Q
        ⟨-al, srvFailEmitPure st al (decide (outPtr ≠ 0#64)),
         if outPtr ≠ 0#64 then srvFailEmitBytesPure st al true else []⟩ →
      wpRoInd ro Γ Ψ Q X
        (.call (as := [i64, i32, i64, i64, i8]) (bs := [i32]) "fsm_fail_emit"
          (Arg.var ctxPtr, Arg.imm al, Arg.var outPtr, Arg.var outLenPtr, Arg.imm 1#8, ())
          fun r => .ret (Arg.var r.fst, ())) m1 := fun al hQal =>
    ⟨_, _, hFailEmit _ _ _ _ (by
      dsimp only [vals, Arg.val]
      refine step_fail_emit_spec hCtxV hVt1 hNullRes1 hTrWf hWrAead hLenNN
        hOutCap30 hD1 hm1' fun m' hD' hm' => ?_
      refine hQal (srvCtxAfterFailEmit ctx al outPtr outLenPtr) hsBufBs
        (trBufWiped ctx.hs.transcript trBuf) m' (srvCtxBufPreserved_failEmit ctx al _ _) hD'
        (hsAeadVtablesRo_failEmit ctx.hs al _ _)
        (srvCtxMatchesPure_failEmit al hLenNN hDead hMatch (trBufWiped_len hTrWf)) ?_
      have := srvOutSliceMem_of_failEmitOutMem hLenNN hMatch.2.2 (by fperm hm')
      fperm this), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
  have hAfterU16 : ∀ (k : Tup Val [i16] → Expr Val Cont [i32]),
      wpRoInd ro Γ Ψ Q X (k (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0, ())) m1 →
      wpRoInd ro Γ Ψ Q X
        (.call (as := [i64]) (bs := [i16]) "fsm_u16"
          (Arg.var (inPtr + BitVec.signExtend 64 (3 : BitVec 32)), ()) k) m1 := fun k hk =>
    ⟨_, _, hU16 _ _ _ _ ⟨inBs.getD 3 0, inBs.getD 4 0,
      by rw [show BitVec.signExtend 64 (3 : BitVec 32) = 3#64 by decide]; exact hU16Br, hk⟩,
      fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
  sym =>
    fstep; ftactic =>
      refine wp_group1_step (fun _ _ => False) (fun J _ => ?_) (fun _ _ h => h.elim)
      sym =>
        fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
        ftactic =>
          refine wp_group1_step (fun xs m' => xs = (1#32, ()) ∧ m' = m1) (fun J hJ => ?_) ?_
          · rcases hAllowP with hst | hst <;> (sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩)
          · rintro ⟨x, ⟨⟩⟩ m_cur ⟨hx, rfl⟩
            injection hx with hx; subst hx
            change (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
              TrBufMem ctx.hs.transcript trBuf ⋆
              (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
              cell64 outLenPtr 0#64 ⋆ R) m1 at hm1'
            change m1.inter ro.mem = ∅ at hD1
            sym => fsteps_nogrp; ftactic =>
              refine hAfterU16 _ ?_
              sym => fsteps_nogrp; ftactic =>
                rw [wpRoInd]; refine ⟨(inBs.getD 1 0).toBitVec, hL1, ?_⟩
                by_cases hb1 : inBs.getD 1 0 ≠ 0x03
                · dsimp only at hSpec; rw [ite_eq_left hb1] at hSpec
                  have hb1Bv : (inBs.getD 1 0).toBitVec ≠ 3#8 :=
                    fun h => hb1 (UInt8.toBitVec_inj.mp h)
                  sym => fsteps_nogrp; ftactic => exact hCallFE 70#32 (by simpa using hSpec)
                · dsimp only at hSpec; rw [ite_eq_right hb1] at hSpec
                  rw [show (inBs.getD 1 0).toBitVec = 3#8 by rw [Classical.not_not.mp hb1]; rfl]
                  by_cases hgt16k : 16384 < (decodeU16BE ((inBs.drop 3).take 2)).getD 0
                  · rw [ite_eq_left hgt16k] at hSpec
                    have hgtBv : (BitVec.setWidth 64
                        (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0)).toNat > 16384 := by
                      rw [bv_zext_toNat (by decide), hRecNat]; exact hgt16k
                    sym => fsteps_nogrp; ftactic => exact hCallFE 22#32 (by simpa using hSpec)
                  · rw [ite_eq_right hgt16k] at hSpec
                    have hb21 : inBs.getD 0 0 = 21 :=
                      hEarly.resolve_left hb1 |>.resolve_left hgt16k
                    have hleBv : (BitVec.setWidth 64
                        (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0)).toNat ≤ 16384 := by
                      rw [bv_zext_toNat (by decide), hRecNat]; omega
                    sym => fsteps_nogrp; ftactic =>
                      rw [wpRoInd]; refine ⟨(inBs.getD 0 0).toBitVec, hL0, ?_⟩
                      rw [show (inBs.getD 0 0).toBitVec = 21#8 by rw [hb21]; rfl]
                      sym => fsteps_nogrp; ftactic =>
                        refine ⟨_, _, hProcAlert _ _ _ _ ?_, fun _ _ hr => hr,
                          fun _ _ _ _ hx => hx⟩
                        dsimp only [vals, Arg.val]
                        rw [show BitVec.signExtend 64 (5 : BitVec 32) = 5#64 by decide]
                        have hIn5NN : inPtr + 5#64 ≠ 0#64 :=
                          ptr_add_ne_zero hInNN hInNoWrap (by omega)
                        have hBodyL : (inBs.drop 5).length = (BitVec.setWidth 64
                            (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0)).toNat := by
                          rw [List.length_drop, bv_zext_toNat (by decide), hRecNat]; omega
                        have hBodyBr : BitVec.setWidth 64
                            (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0) = 2#64 →
                            BytesReadable ro m1 (inPtr + 5#64) (inBs.drop 5) := fun _ => by
                          have h1 := bytesReadable_slice (off := 5) (n := (inBs.drop 5).length)
                            (by rw [List.length_drop]; omega) (by rw [hInL]; exact inLen.isLt) hBr1
                          rwa [List.take_of_length_le (Nat.le_refl _)] at h1
                        let tailCtx : Mem 64 → Prop :=
                          Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))
                        rw [ctx_split_hs_ff ctxPtr ctx] at hm1'
                        refine step_process_alert_tr (ctxPtrValid_hsPtrValid hCtxV) hIn5NN hLenNN
                          hBodyL hVt1 hTrWf hWrAead
                          (fun ho => ⟨(hOutCap30 ho).1, by have := (hOutCap30 ho).2; omega⟩)
                          (fun ⟨ho, _⟩ => ⟨hNullRes1, fun _ =>
                            ptr_add_ne_zero ho (hOutCap30 ho).2
                              (by have := (hOutCap30 ho).1; omega)⟩)
                          hD1 (F := tailCtx ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ R)
                          (by fperm hm1') hBodyBr ?_
                        have hWarnEq : ctx.hs.warning_alert_count = st.warnAlertCount :=
                          hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        have hAlEq : srvAlertOutcome ctx.hs (inBs.drop 5) =
                            srvAlertOutcomePure st.warnAlertCount (inBs.drop 5) := by
                          unfold srvAlertOutcome; rw [hWarnEq]
                        rw [← hAlEq] at hSpec
                        cases hAl : srvAlertOutcome ctx.hs (inBs.drop 5) with
                        | warningUserCanceled nw =>
                          rw [hAl] at hSpec; dsimp only at hSpec; intro m2 hD2 hm2
                          have hm2c : (Eq ((ctx.set_hs
                              (ctx.hs.set_warning_alert_count nw)).At ctxPtr) ⋆
                              SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
                              (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                              cell64 outLenPtr 0#64 ⋆ R) m2 := by
                            rw [← ctx_repack_hs_ff]; fperm hm2
                          dsimp only
                          sym => fsteps_nogrp; tactic =>
                            refine hSpec (ctx.set_hs (ctx.hs.set_warning_alert_count nw))
                              hsBufBs trBuf m2
                              ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ hD2
                              (hsAeadVtablesRo_of_same_aead hVt1 rfl rfl hD2)
                              ⟨hMatch.1, hMatch.2.1, srvHsMatchesPure_set_warn nw hMatch.2.2⟩ ?_
                            have := srvOutSliceMem_nil (by fperm hm2c); fperm this
                        | warningOverflow nw =>
                          rw [hAl] at hSpec; dsimp only at hSpec; intro m2 hD2 hm2
                          let hs1 := ctx.hs.set_warning_alert_count nw
                          have hm2c : (Eq ((ctx.set_hs
                              (hsAfterSrvFailEmit hs1 10#32 outPtr outLenPtr)).At ctxPtr) ⋆
                              SrvWorkMem ctx.hs hsBufBs ⋆
                              TrBufMem ctx.hs.transcript (trBufWiped ctx.hs.transcript trBuf) ⋆
                              SrvFailEmitOutMem hs1 10#32 true
                                (st.wrAead?.map fun (c, k, _) => (c, k))
                                outPtr outLenPtr outCap 0#64 ⋆ R) m2 := by
                            rw [← ctx_repack_hs_ff]; fperm hm2
                          dsimp only
                          sym => fsteps_nogrp; tactic =>
                            rename_i m3 hm3 hD3
                            refine hSpec ((ctx.set_hs (hsAfterSrvFailEmit hs1 10#32 outPtr
                                outLenPtr)).set_srv_state 255#32)
                              hsBufBs (trBufWiped ctx.hs.transcript trBuf) m3
                              (by unfold hsAfterSrvFailEmit; split <;>
                                exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)
                              hD3 (hsAeadVtablesRo_failEmit hs1 10#32 _ _)
                              ⟨by unfold srvFailEmitPure srvFailPure; split <;> rfl,
                               by unfold srvFailEmitPure srvFailPure; split <;> exact hMatch.2.1,
                               srvHsMatchesPure_failEmit 10#32 hLenNN hDead
                                 (srvHsMatchesPure_set_warn nw hMatch.2.2) (trBufWiped_len hTrWf)⟩
                              ?_
                            have hO := srvOutSliceMem_of_failEmitOutMem hLenNN
                              (srvHsMatchesPure_set_warn nw hMatch.2.2) (by fperm hm3)
                            simpa using (by fperm hO :
                              (Eq (((ctx.set_hs (hsAfterSrvFailEmit hs1 10#32 outPtr
                                outLenPtr)).set_srv_state 255#32).At ctxPtr) ⋆
                                SrvWorkMem ctx.hs hsBufBs ⋆
                                TrBufMem ctx.hs.transcript (trBufWiped ctx.hs.transcript trBuf) ⋆
                                SrvOutSliceMem outPtr outLenPtr outCap
                                  (if outPtr ≠ 0#64 then
                                    srvFailEmitBytesPure { st with warnAlertCount := nw } 10#32 true
                                   else []) ⋆ R) m3)
                        | peerFatal pr pad =>
                          rw [hAl] at hSpec; dsimp only at hSpec
                          obtain ⟨hNegPad, hPadNe0⟩ := srvAlertOutcome_peerFatal_neg_fs hAl
                          intro m2 hD2 hm2
                          have hm2c : (Eq ((ctx.set_hs (hsFailClosed
                              (ctx.hs.set_peer_alert_received pr) pad)).At ctxPtr) ⋆
                              SrvWorkMem ctx.hs hsBufBs ⋆
                              TrBufMem ctx.hs.transcript (trBufWiped ctx.hs.transcript trBuf) ⋆
                              (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                              cell64 outLenPtr 0#64 ⋆ R) m2 := by
                            rw [← ctx_repack_hs_ff]; fperm hm2
                          dsimp only
                          sym => fsteps_nogrp; tactic =>
                            rename_i m3 hm3 hD3
                            refine hSpec ((ctx.set_hs (hsFailClosed
                                (ctx.hs.set_peer_alert_received pr) pad)).set_srv_state 255#32)
                              hsBufBs (trBufWiped ctx.hs.transcript trBuf) m3
                              ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ hD3
                              (hsAeadVtablesRo_failClosed _ pad)
                              ⟨rfl, hMatch.2.1, srvHsMatchesPure_failClosed pad
                                (srvHsMatchesPure_set_peer_alert pr hMatch.2.2)
                                (trBufWf_of_failClosed hTrWf (trBufWiped_len hTrWf))⟩ ?_
                            have := srvOutSliceMem_nil (by fperm hm3); fperm this
                        | closeNotifyReject =>
                          rw [hAl] at hSpec; dsimp only at hSpec
                          have hm1c : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                              TrBufMem ctx.hs.transcript trBuf ⋆
                              (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                              cell64 outLenPtr 0#64 ⋆ R) m1 := by
                            rw [ctx_split_hs_ff]; exact hm1'
                          dsimp only
                          sym => fsteps_nogrp; ftactic =>
                            refine ⟨_, _, hFail _ _ _ _ ?_, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                            dsimp only [vals, Arg.val]
                            exact step_fsm_fail_spec_wrap hCtxV.1 hTrWf hVt1 hD1
                              (F := SrvWorkMem ctx.hs hsBufBs ⋆
                                (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                                cell64 outLenPtr 0#64 ⋆ R) (by fperm hm1c) fun m2 hD2 hm2 =>
                              hSpec (srvCtxFailClosed ctx 10#32) hsBufBs
                                (trBufWiped ctx.hs.transcript trBuf) m2
                                (srvCtxFailClosed_bufPreserved ctx 10#32).1 hD2
                                (hsAeadVtablesRo_failClosed ctx.hs 10#32)
                                (srvCtxMatchesPure_failClosed 10#32 hDead hMatch
                                  (trBufWiped_len hTrWf))
                                (by have := srvOutSliceMem_nil (by fperm hm2); fperm this)
                        | failEmit al =>
                          rw [hAl] at hSpec; dsimp only at hSpec
                          have halCases := srvAlertOutcome_failEmit_cases_fs hAl
                          intro m2 hD2 hm2
                          have hm2c : (Eq ((ctx.set_hs
                              (hsAfterSrvFailEmit ctx.hs al outPtr outLenPtr)).At ctxPtr) ⋆
                              SrvWorkMem ctx.hs hsBufBs ⋆
                              TrBufMem ctx.hs.transcript (trBufWiped ctx.hs.transcript trBuf) ⋆
                              SrvFailEmitOutMem ctx.hs al true
                                (st.wrAead?.map fun (c, k, _) => (c, k))
                                outPtr outLenPtr outCap 0#64 ⋆ R) m2 := by
                            rw [← ctx_repack_hs_ff]; fperm hm2
                          dsimp only
                          rcases halCases with rfl | rfl <;>
                            (sym => fsteps_nogrp; tactic =>
                              rename_i m3 hm3 hD3
                              refine hSpec (srvCtxAfterFailEmit ctx _ outPtr outLenPtr) hsBufBs
                                (trBufWiped ctx.hs.transcript trBuf) m3
                                (srvCtxBufPreserved_failEmit ctx _ _ _) hD3
                                (hsAeadVtablesRo_failEmit ctx.hs _ _ _)
                                (srvCtxMatchesPure_failEmit _ hLenNN hDead hMatch
                                  (trBufWiped_len hTrWf)) ?_
                              have hO := srvOutSliceMem_of_failEmitOutMem hLenNN hMatch.2.2
                                (by fperm hm3)
                              simpa [srvCtxAfterFailEmit] using (by fperm hO :
                                (Eq (((ctx.set_hs (hsAfterSrvFailEmit ctx.hs _ outPtr
                                  outLenPtr)).set_srv_state 255#32).At ctxPtr) ⋆
                                  SrvWorkMem ctx.hs hsBufBs ⋆
                                  TrBufMem ctx.hs.transcript (trBufWiped ctx.hs.transcript trBuf) ⋆
                                  SrvOutSliceMem outPtr outLenPtr outCap
                                    (if outPtr ≠ 0#64 then srvFailEmitBytesPure st _ true else []) ⋆
                                  R) m3))

private theorem step_plain_ccs_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFailEmit : Γ.Has "fsm_fail_emit" (fsmFailEmitSpec ro))
    (hU16 : Γ.Has "fsm_u16" (fsmU16Spec ro))
    {ctxPtr inPtr inLen outPtr outLenPtr ol0 : BitVec 64} {ctx : SSL_SERVER_CTX}
    {st : SrvPureState} {inBs hsBufBs trBuf : List UInt8} {outCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hd0 : ctx.hs.dead = 0#8) (_hNe255 : ctx.srv_state ≠ 255#32) (_hdone : ctx.srv_state ≠ 5#32)
    (hAllowP : ctx.srv_state = 0#32 ∨ ctx.srv_state = 1#32)
    (hCtxV : CtxPtrValid ctxPtr) (hDead : st.dead = false)
    (hMatch : SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st)
    (hVt1 : HsAeadVtablesRo ro (storeMem m i64 outLenPtr 0#64) ctx.hs)
    (hNullRes1 : tlsBothNullReserved ro (storeMem m i64 outLenPtr 0#64))
    (hInNN : inPtr ≠ 0#64) (hGe5 : 5 ≤ inLen.toNat) (hInL : inBs.length = inLen.toNat)
    (hLenMatch : 5 + (decodeU16BE ((inBs.drop 3).take 2)).getD 0 = inLen.toNat)
    (hRecNat : (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0).toNat =
      (decodeU16BE ((inBs.drop 3).take 2)).getD 0)
    (hRecBv : 5#64 + BitVec.setWidth 64 (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0) = inLen)
    (hb1Eq : inBs.getD 1 0 = 0x03)
    (hRecLe : (decodeU16BE ((inBs.drop 3).take 2)).getD 0 ≤ 16384)
    (hb20 : inBs.getD 0 0 = 20) (hLenNN : outLenPtr ≠ 0#64)
    (hOutCap30 : outPtr ≠ 0#64 → 30 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64)
    (hD1 : (storeMem m i64 outLenPtr 0#64).inter ro.mem = ∅)
    (hm : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr ol0 ⋆ R) m)
    (hm1' : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ R)
      (storeMem m i64 outLenPtr 0#64))
    (hBr1 : BytesReadable ro (storeMem m i64 outLenPtr 0#64) inPtr inBs)
    (hU16Br : BytesReadable ro (storeMem m i64 outLenPtr 0#64)
      (inPtr + 3#64) [inBs.getD 3 0, inBs.getD 4 0])
    (hSpec :
      let recBody := (decodeU16BE ((inBs.drop 3).take 2)).getD 0
      let res :=
        if st.srvState = 1#32 ∧ recBody = 1 ∧ inBs.getD 5 0 = 1 ∧
           st.emptyRecCount.toNat < 32 then
          let c1 := st.emptyRecCount + 1#8
          ⟨2#32, { st with emptyRecCount := c1, consecCcsCount := c1 }, []⟩
        else
          ⟨-10#32, srvFailEmitPure st 10#32 (decide (outPtr ≠ 0#64)),
           if outPtr ≠ 0#64 then srvFailEmitBytesPure st 10#32 true else []⟩
      StepPost ro ctxPtr outPtr outLenPtr ctx outCap R Q res) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_step_body
      (ctxPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_step_body]
  have hTrWf : TrBufWf ctx.hs.transcript trBuf :=
    (hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hDead).2.1
  have hWrAead := hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStEq : ctx.srv_state = st.srvState := hMatch.1
  have hEmpEq : ctx.hs.empty_record_count = st.emptyRecCount :=
    hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let m1 := storeMem m i64 outLenPtr 0#64
  have hLoadIn : ∀ (off : Nat), off < inBs.length →
      loadVal (roLoadMem ro.mem m1) i8 (inPtr + BitVec.ofNat 64 off) =
        some (inBs.getD off 0).toBitVec := fun off hoff => by
    have h1 := load_byte_readable hoff (by rw [hInL]; exact inLen.isLt) hBr1
    simpa [List.getD, List.getElem?_eq_getElem hoff] using h1
  have hL1 : loadVal (roLoadMem ro.mem m1) i8 (inPtr + BitVec.signExtend 64 (1 : BitVec 32)) =
      some 3#8 := by
    rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 by decide]
    have h := hLoadIn 1 (by omega); rw [hb1Eq] at h; exact h
  have hL0 : loadVal (roLoadMem ro.mem m1) i8 (inPtr + BitVec.signExtend 64 (0 : BitVec 32)) =
      some 20#8 := by
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide]
    have h := hLoadIn 0 (by omega); rw [hb20] at h; exact h
  have hleBv : (BitVec.setWidth 64 (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0)).toNat ≤ 16384 := by
    rw [bv_zext_toNat (by decide), hRecNat]; omega
  have hCallFE :
      StepPost ro ctxPtr outPtr outLenPtr ctx outCap R Q
        ⟨-10#32, srvFailEmitPure st 10#32 (decide (outPtr ≠ 0#64)),
         if outPtr ≠ 0#64 then srvFailEmitBytesPure st 10#32 true else []⟩ →
      wpRoInd ro Γ Ψ Q X
        (.call (as := [i64, i32, i64, i64, i8]) (bs := [i32]) "fsm_fail_emit"
          (Arg.var ctxPtr, Arg.imm 10#32, Arg.var outPtr, Arg.var outLenPtr, Arg.imm 1#8, ())
          fun r => .ret (Arg.var r.fst, ())) m1 := fun hQal =>
    ⟨_, _, hFailEmit _ _ _ _ (by
      dsimp only [vals, Arg.val]
      refine step_fail_emit_spec hCtxV hVt1 hNullRes1 hTrWf hWrAead hLenNN
        hOutCap30 hD1 hm1' fun m' hD' hm' => ?_
      refine hQal (srvCtxAfterFailEmit ctx 10#32 outPtr outLenPtr) hsBufBs
        (trBufWiped ctx.hs.transcript trBuf) m' (srvCtxBufPreserved_failEmit ctx 10#32 _ _) hD'
        (hsAeadVtablesRo_failEmit ctx.hs 10#32 _ _)
        (srvCtxMatchesPure_failEmit 10#32 hLenNN hDead hMatch (trBufWiped_len hTrWf)) ?_
      have := srvOutSliceMem_of_failEmitOutMem hLenNN hMatch.2.2 (by fperm hm')
      fperm this), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
  have hAfterU16 : ∀ (k : Tup Val [i16] → Expr Val Cont [i32]),
      wpRoInd ro Γ Ψ Q X (k (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0, ())) m1 →
      wpRoInd ro Γ Ψ Q X
        (.call (as := [i64]) (bs := [i16]) "fsm_u16"
          (Arg.var (inPtr + BitVec.signExtend 64 (3 : BitVec 32)), ()) k) m1 := fun k hk =>
    ⟨_, _, hU16 _ _ _ _ ⟨inBs.getD 3 0, inBs.getD 4 0,
      by rw [show BitVec.signExtend 64 (3 : BitVec 32) = 3#64 by decide]; exact hU16Br, hk⟩,
      fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
  sym =>
    fstep; ftactic =>
      refine wp_group1_step (fun _ _ => False) (fun J _ => ?_) (fun _ _ h => h.elim)
      sym =>
        fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
        ftactic =>
          refine wp_group1_step (fun xs m' => xs = (1#32, ()) ∧ m' = m1) (fun J hJ => ?_) ?_
          · rcases hAllowP with hst | hst <;> (sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩)
          · rintro ⟨x, ⟨⟩⟩ m_cur ⟨hx, rfl⟩
            injection hx with hx; subst hx
            change (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
              TrBufMem ctx.hs.transcript trBuf ⋆
              (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
              cell64 outLenPtr 0#64 ⋆ R) m1 at hm1'
            change m1.inter ro.mem = ∅ at hD1
            sym => fsteps_nogrp; ftactic =>
              refine hAfterU16 _ ?_
              sym => fsteps_nogrp; ftactic =>
                rw [wpRoInd]; refine ⟨3#8, hL1, ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  rw [wpRoInd]; refine ⟨20#8, hL0, ?_⟩
                  sym => fsteps_nogrp; ftactic =>
                    rw [wpRoInd]; refine ⟨20#8, hL0, ?_⟩
                    by_cases hCcsOk : st.srvState = 1#32 ∧
                        (decodeU16BE ((inBs.drop 3).take 2)).getD 0 = 1 ∧
                        inBs.getD 5 0 = 1 ∧ st.emptyRecCount.toNat < 32
                    · dsimp only at hSpec; rw [ite_eq_left hCcsOk] at hSpec
                      obtain ⟨hst1, hrb1, hb51, hcap32⟩ := hCcsOk
                      have hst1C : ctx.srv_state = 1#32 := hStEq.trans hst1
                      have hcap32C : ctx.hs.empty_record_count.toNat < 32 := by
                        rw [hEmpEq]; exact hcap32
                      have hL5 : loadVal (roLoadMem ro.mem m1) i8
                          (inPtr + BitVec.signExtend 64 (5 : BitVec 32)) = some 1#8 := by
                        rw [show BitVec.signExtend 64 (5 : BitVec 32) = 5#64 by decide]
                        have h := hLoadIn 5 (by omega); rw [hb51] at h; exact h
                      have hrbBv : BitVec.setWidth 64
                          (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0) = 1#64 := by
                        apply BitVec.eq_of_toNat_eq
                        rw [bv_zext_toNat (by decide), hRecNat, hrb1]; rfl
                      sym => fsteps_nogrp; ftactic =>
                        rw [wpRoInd]; refine ⟨1#8, hL5, ?_⟩
                        sym => fsteps_nogrp; tactic =>
                          rename_i m2 hm2 hD2
                          rw [bv8_zext32_add1_trunc8] at hm2
                          let c1 := ctx.hs.empty_record_count + 1#8
                          have hc1Eq : c1 = st.emptyRecCount + 1#8 := by rw [← hEmpEq]
                          refine hSpec
                            ((ctx.set_hs_empty_record_count c1).set_hs_consec_ccs_count c1)
                            hsBufBs trBuf m2
                            ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ hD2
                            (hsAeadVtablesRo_of_same_aead hVt1 rfl rfl hD2)
                            ⟨hMatch.1, hMatch.2.1,
                             by rw [← hc1Eq]; exact srvHsMatchesPure_set_ccs_counts c1 hMatch.2.2⟩
                            ?_
                          have := srvOutSliceMem_nil (by fperm hm2); fperm this
                    · dsimp only at hSpec; rw [ite_eq_right hCcsOk] at hSpec
                      by_cases hst1 : ctx.srv_state = 1#32
                      · by_cases hrb1 : (decodeU16BE ((inBs.drop 3).take 2)).getD 0 = 1
                        · have hrbBv : BitVec.setWidth 64
                              (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0) = 1#64 := by
                            apply BitVec.eq_of_toNat_eq
                            rw [bv_zext_toNat (by decide), hRecNat, hrb1]; rfl
                          have hL5 : loadVal (roLoadMem ro.mem m1) i8
                              (inPtr + BitVec.signExtend 64 (5 : BitVec 32)) =
                              some (inBs.getD 5 0).toBitVec := by
                            rw [show BitVec.signExtend 64 (5 : BitVec 32) = 5#64 by decide]
                            exact hLoadIn 5 (by omega)
                          sym => fsteps_nogrp; ftactic =>
                            rw [wpRoInd]; refine ⟨(inBs.getD 5 0).toBitVec, hL5, ?_⟩
                            by_cases hb51 : inBs.getD 5 0 = 1
                            · rw [show (inBs.getD 5 0).toBitVec = 1#8 by rw [hb51]; rfl]
                              have hcapGe : ¬ ctx.hs.empty_record_count.toNat < 32 := fun hc =>
                                hCcsOk ⟨hStEq.symm.trans hst1, hrb1, hb51, hEmpEq ▸ hc⟩
                              sym => fsteps_nogrp; ftactic => exact hCallFE hSpec
                            · have hb5Bv : (inBs.getD 5 0).toBitVec ≠ 1#8 :=
                                fun h => hb51 (UInt8.toBitVec_inj.mp h)
                              sym => fsteps_nogrp; ftactic => exact hCallFE hSpec
                        · have hrbNe : BitVec.setWidth 64
                              (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0) ≠ 1#64 := fun h => by
                            apply hrb1; have := congrArg BitVec.toNat h
                            rw [bv_zext_toNat (by decide), hRecNat] at this; exact this
                          sym => fsteps_nogrp; ftactic => exact hCallFE hSpec
                      · sym => fsteps_nogrp; ftactic => exact hCallFE hSpec

set_option maxHeartbeats 400000 in
private theorem step_plain_ch_branch_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "fsm_u16" (fsmU16Spec ro))
    (hStepCh : Γ.Has "srv_step_ch" (srvStepChSpec ro))
    {ctxPtr inPtr inLen outPtr outLenPtr ol0 : BitVec 64} {ctx : SSL_SERVER_CTX}
    {st : SrvPureState} {inBs certDer hsBufBs trBuf : List UInt8} {outCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hd0 : ctx.hs.dead = 0#8) (_hNe255 : ctx.srv_state ≠ 255#32) (_hdone : ctx.srv_state ≠ 5#32)
    (hAllowP : ctx.srv_state = 0#32 ∨ ctx.srv_state = 1#32)
    (hEnv1 : SrvCtxEnvOk ro ctxPtr ctx st certDer hsBufBs trBuf (storeMem m i64 outLenPtr 0#64))
    (hPlainPre : SrvPlainChPre st (max (min (inLen.toNat - 5) 16384) st.hsBufCap) certDer.length)
    (hInNN : inPtr ≠ 0#64) (hGe5 : 5 ≤ inLen.toNat) (hInL : inBs.length = inLen.toNat)
    (hLenMatch : 5 + (decodeU16BE ((inBs.drop 3).take 2)).getD 0 = inLen.toNat)
    (hRecNat : (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0).toNat =
      (decodeU16BE ((inBs.drop 3).take 2)).getD 0)
    (hRecBv : 5#64 + BitVec.setWidth 64 (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0) = inLen)
    (hb1Eq : inBs.getD 1 0 = 0x03)
    (hRecLe : (decodeU16BE ((inBs.drop 3).take 2)).getD 0 ≤ 16384)
    (hb21 : inBs.getD 0 0 ≠ 21) (hb20 : inBs.getD 0 0 ≠ 20)
    (hLenNN : outLenPtr ≠ 0#64)
    (hOutCap16 : outPtr ≠ 0#64 → 16384 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64)
    (hD1 : (storeMem m i64 outLenPtr 0#64).inter ro.mem = ∅)
    (hm : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr ol0 ⋆ R) m)
    (hm1' : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ R)
      (storeMem m i64 outLenPtr 0#64))
    (hInBr1 : TrFrameBytesReadable ro (storeMem m i64 outLenPtr 0#64) R inPtr inBs)
    (hBr1 : BytesReadable ro (storeMem m i64 outLenPtr 0#64) inPtr inBs)
    (hU16Br : BytesReadable ro (storeMem m i64 outLenPtr 0#64)
      (inPtr + 3#64) [inBs.getD 3 0, inBs.getD 4 0])
    (hCertBr1 : BytesReadableDisj ro R (storeMem m i64 outLenPtr 0#64) ctx.cred.cert_der certDer)
    (hSpec :
      let res := srvStepChPure st certDer (c0ArrToByteList ctx.cred.priv_seed) inBs
        (decide (outPtr ≠ 0#64))
      let res' :=
        if res.rc.toInt < 0 then
          ⟨res.rc, res.st, if outPtr ≠ 0#64 then plainFatalAlertBytes (-res.rc) else []⟩
        else res
      StepPost ro ctxPtr outPtr outLenPtr ctx outCap R Q res') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_step_body
      (ctxPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_step_body]
  let m1 := storeMem m i64 outLenPtr 0#64
  have hLoadIn : ∀ (off : Nat), off < inBs.length →
      loadVal (roLoadMem ro.mem m1) i8 (inPtr + BitVec.ofNat 64 off) =
        some (inBs.getD off 0).toBitVec := fun off hoff => by
    have h1 := load_byte_readable hoff (by rw [hInL]; exact inLen.isLt) hBr1
    simpa [List.getD, List.getElem?_eq_getElem hoff] using h1
  have hL1 : loadVal (roLoadMem ro.mem m1) i8 (inPtr + BitVec.signExtend 64 (1 : BitVec 32)) =
      some 3#8 := by
    rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 by decide]
    have h := hLoadIn 1 (by omega); rw [hb1Eq] at h; exact h
  have hL0 : loadVal (roLoadMem ro.mem m1) i8 (inPtr + BitVec.signExtend 64 (0 : BitVec 32)) =
      some (inBs.getD 0 0).toBitVec := by
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide]; exact hLoadIn 0 (by omega)
  let recBv : BitVec 64 := BitVec.setWidth 64 (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0)
  have hRecBvNat : recBv.toNat = (decodeU16BE ((inBs.drop 3).take 2)).getD 0 := by
    rw [bv_zext_toNat (by decide), hRecNat]
  have hleBv : recBv.toNat ≤ 16384 := by rw [hRecBvNat]; exact hRecLe
  have hb21Bv : (inBs.getD 0 0).toBitVec ≠ 21#8 := fun h => hb21 (UInt8.toBitVec_inj.mp h)
  have hb20Bv : (inBs.getD 0 0).toBitVec ≠ 20#8 := fun h => hb20 (UInt8.toBitVec_inj.mp h)
  have hAfterU16 : ∀ (k : Tup Val [i16] → Expr Val Cont [i32]),
      wpRoInd ro Γ Ψ Q X (k (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0, ())) m1 →
      wpRoInd ro Γ Ψ Q X
        (.call (as := [i64]) (bs := [i16]) "fsm_u16"
          (Arg.var (inPtr + BitVec.signExtend 64 (3 : BitVec 32)), ()) k) m1 := fun k hk =>
    ⟨_, _, hU16 _ _ _ _ ⟨inBs.getD 3 0, inBs.getD 4 0,
      by rw [show BitVec.signExtend 64 (3 : BitVec 32) = 3#64 by decide]; exact hU16Br, hk⟩,
      fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
  sym =>
    fstep; ftactic =>
      refine wp_group1_step (fun _ _ => False) (fun J _ => ?_) (fun _ _ h => h.elim)
      sym =>
        fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
        ftactic =>
          refine wp_group1_step (fun xs m' => xs = (1#32, ()) ∧ m' = m1) (fun J hJ => ?_) ?_
          · rcases hAllowP with hst | hst <;> (sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩)
          · rintro ⟨x, ⟨⟩⟩ m_cur ⟨hx, rfl⟩
            injection hx with hx; subst hx
            change (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
              TrBufMem ctx.hs.transcript trBuf ⋆
              (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
              cell64 outLenPtr 0#64 ⋆ R) m1 at hm1'
            change m1.inter ro.mem = ∅ at hD1
            sym => fsteps_nogrp; ftactic =>
              refine hAfterU16 _ ?_
              sym => fsteps_nogrp; ftactic =>
                rw [wpRoInd]; refine ⟨3#8, hL1, ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  rw [wpRoInd]; refine ⟨(inBs.getD 0 0).toBitVec, hL0, ?_⟩
                  sym => fsteps_nogrp; ftactic =>
                    rw [wpRoInd]; refine ⟨(inBs.getD 0 0).toBitVec, hL0, ?_⟩
                    sym => fsteps_nogrp; ftactic =>
                      rw [wpRoInd]; dsimp only [vals, Arg.val]
                      refine ⟨_, _, hStepCh _ _ _ _ ?_, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
                      dsimp only [srvStepChSpec]
                      refine ⟨ctx, st, inBs, certDer, hsBufBs, trBuf, outCap, R, hEnv1,
                        by change inBs.length = 5 + recBv.toNat; omega,
                        by change recBv.toNat + 32 < 2 ^ 64; omega,
                        by change SrvPlainChPre st (max recBv.toNat st.hsBufCap) certDer.length
                           rwa [show recBv.toNat = min (inLen.toNat - 5) 16384 by omega],
                        hLenNN, hOutCap16, hm1', hInBr1, hCertBr1, hD1,
                        fun ctx' hsBufBs' trBuf' outLen' m2 hPres hD2 hVt2 hM2 => ?_⟩
                      let res := srvStepChPure st certDer (c0ArrToByteList ctx.cred.priv_seed)
                        inBs (decide (outPtr ≠ 0#64))
                      have hRcCases := srvStepChPure_rc_cases st certDer
                        (c0ArrToByteList ctx.cred.priv_seed) inBs (decide (outPtr ≠ 0#64))
                      constructor
                      · intro h12 hm2
                        have hNotNeg : ¬ res.rc.toInt < 0 := by
                          rcases h12 with h | h <;> rw [h] <;> decide
                        dsimp only at hSpec; rw [ite_eq_right hNotNeg] at hSpec
                        sym => fsteps_nogrp; tactic =>
                          exact hSpec ctx' hsBufBs' trBuf' m2 hPres hD2 hVt2 hM2 hm2
                      · intro hlt _ hOut0 hm2
                        dsimp only at hSpec; rw [ite_eq_left hlt] at hSpec
                        by_cases ho : outPtr = 0#64
                        · rw [ite_eq_left ho, hOut0 ho] at hm2
                          rw [ite_eq_right (fun h => h ho)] at hSpec
                          sym => fsteps_nogrp; tactic =>
                            refine hSpec ctx' hsBufBs' trBuf' m2 hPres hD2 hVt2 hM2 ?_
                            have hO := srvOutSliceMem_nil (outCap := outCap)
                              (by rw [ite_eq_left ho]; fperm hm2)
                            fperm hO
                        · rw [ite_eq_right ho] at hm2; rw [ite_eq_left ho] at hSpec
                          obtain ⟨hCap16, hOutMax⟩ := hOutCap16 ho
                          have hsp7 : region outPtr outCap =
                              (region outPtr 7 ⋆ region (outPtr + 7#64) (outCap - 7)) := by
                            conv => lhs; rw [show outCap = 7 + (outCap - 7) by omega]
                            exact region_split (n1 := 7) (n2 := outCap - 7) (by omega)
                          rw [hsp7, region_split7] at hm2
                          clear hU16 hStepCh hEnv1 hPlainPre hInL hLenMatch hRecNat hRecBv
                            hb1Eq hRecLe hb21 hb20 hInBr1 hBr1 hU16Br hCertBr1 hLoadIn hL1 hL0
                            hleBv hb21Bv hb20Bv hAfterU16 hm hm1' hD1 hRcCases
                          sym => fsteps_nogrp; tactic =>
                            rename_i m3 hm3 hD3
                            refine hSpec ctx' hsBufBs' trBuf' m3 hPres hD3
                              (hsAeadVtablesRo_of_same_aead hVt2 rfl rfl hD3) hM2 ?_
                            have hpl7 : (plainFatalAlertBytes (-res.rc)).length = 7 := rfl
                            unfold SrvOutSliceMem
                            rw [ite_eq_right ho, hpl7, ← plain_alert_7_bytes outPtr res.rc]
                            framecalc using hm3

set_option maxHeartbeats 400000 in
private theorem step_enc_branch_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFail : Γ.Has "fsm_fail" (fsmFailSpec ro))
    (hU16 : Γ.Has "fsm_u16" (fsmU16Spec ro))
    (hDoHs : ∀ fp, ro.codeAddr "bssl_tls13_server_fin_step" = some fp →
      ∀ xs m Q X, bsslTls13ServerFinStepSpec ro xs m Q X →
        Ψ fp [i64, i64, i64, i64, i64] [i32] xs m Q X)
    {ctxPtr inPtr inLen outPtr outLenPtr ol0 : BitVec 64} {ctx : SSL_SERVER_CTX}
    {st : SrvPureState} {inBs certDer hsBufBs trBuf : List UInt8} {outCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hd0 : ctx.hs.dead = 0#8) (hNe255 : ctx.srv_state ≠ 255#32) (hdone : ctx.srv_state ≠ 5#32)
    (hNe0 : ctx.srv_state ≠ 0#32) (hNe1 : ctx.srv_state ≠ 1#32)
    (hEnv1 : SrvCtxEnvOk ro ctxPtr ctx st certDer hsBufBs trBuf (storeMem m i64 outLenPtr 0#64))
    (hInNN : inPtr ≠ 0#64) (hGe5 : 5 ≤ inLen.toNat) (hInL : inBs.length = inLen.toNat)
    (hRecBv : 5#64 + BitVec.setWidth 64 (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0) = inLen)
    (hFinPre : st.srvState = 4#32 → st.hsState ≠ 14#32 → outPtr ≠ 0#64 → inPtr ≠ 0#64 →
      5 ≤ inLen.toNat → inBs.getD 0 0 ≠ 20 →
      (ctx.hs.work_buf = 0#64 → min inLen.toNat 16384 ≤ outCap) ∧
      (ctx.hs.work_buf ≠ 0#64 → min inLen.toNat 16384 ≤ st.wlim) ∧ SrvReadFinPre st)
    (hLenNN : outLenPtr ≠ 0#64)
    (hOutCap30 : outPtr ≠ 0#64 → 30 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64)
    (hD1 : (storeMem m i64 outLenPtr 0#64).inter ro.mem = ∅)
    (hm : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr ol0 ⋆ R) m)
    (hm1' : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ R)
      (storeMem m i64 outLenPtr 0#64))
    (hInBr1 : TrFrameBytesReadable ro (storeMem m i64 outLenPtr 0#64) R inPtr inBs)
    (hU16Br : BytesReadable ro (storeMem m i64 outLenPtr 0#64)
      (inPtr + 3#64) [inBs.getD 3 0, inBs.getD 4 0])
    (hSpec :
      let res :=
        if st.srvState = 4#32 then
          let resF := srvFinStepPure st inPtr inBs (decide (outPtr ≠ 0#64))
          let nextSrvSt :=
            if resF.rc = 1#32 ∧ resF.st.hsState = 14#32 then 5#32
            else if resF.rc.toInt < 0 then 255#32 else resF.st.srvState
          { resF with st := { resF.st with srvState := nextSrvSt } }
        else ⟨-80#32, srvFailPure st 80#32, []⟩
      StepPost ro ctxPtr outPtr outLenPtr ctx outCap R Q res) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_step_body
      (ctxPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_step_body]
  rcases hEnv1 with
    ⟨hCtxV, hVt1, hNullRes1, hDead, hMatch, hMethRo, _, hEvpAead, _, _, _, _, hHbCap⟩
  have hTrWf : TrBufWf ctx.hs.transcript trBuf :=
    (hMatch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hDead).2.1
  let m1 := storeMem m i64 outLenPtr 0#64
  change (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
    (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ R) m1 at hm1'
  change m1.inter ro.mem = ∅ at hD1
  have hAfterU16 : ∀ (k : Tup Val [i16] → Expr Val Cont [i32]),
      wpRoInd ro Γ Ψ Q X (k (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0, ())) m1 →
      wpRoInd ro Γ Ψ Q X
        (.call (as := [i64]) (bs := [i16]) "fsm_u16"
          (Arg.var (inPtr + BitVec.signExtend 64 (3 : BitVec 32)), ()) k) m1 := fun k hk =>
    ⟨_, _, hU16 _ _ _ _ ⟨inBs.getD 3 0, inBs.getD 4 0,
      by rw [show BitVec.signExtend 64 (3 : BitVec 32) = 3#64 by decide]; exact hU16Br, hk⟩,
      fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
  by_cases hst4 : ctx.srv_state = 4#32
  · have hst4P : st.srvState = 4#32 := hMatch.1.symm.trans hst4
    dsimp only at hSpec; rw [ite_eq_left hst4P] at hSpec
    obtain ⟨meth, _, _, hDhCode, _, _, hLoadDh⟩ :=
      srvProtocolMethodRo_loads ro ctx.hs.method m1 hD1 hMethRo
    have hLoadDh' : loadVal (roLoadMem ro.mem m1) i64 (ctx.hs.method + 32#64) =
        some meth.do_handshake := by simpa using hLoadDh
    sym => fsteps_nogrp; ftactic =>
      refine hAfterU16 _ ?_
      sym => fsteps_nogrp; ftactic =>
        rw [wpRoInd]; refine ⟨meth.do_handshake, hLoadDh', ?_⟩
        sym => fsteps_nogrp; ftactic =>
          refine ⟨_, _, hDoHs _ hDhCode _ _ _ _ ?_, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
          dsimp only [bsslTls13ServerFinStepSpec, vals, Arg.val]
          let tailCtx : Mem 64 → Prop := Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))
          rw [ctx_split_hs_ff ctxPtr ctx] at hm1'
          obtain ⟨m_r0, hm_r0, hr0⟩ := sep_eq_rem_intro_ff
            (by fperm hm1' : ((Eq (ctx.hs.At ctxPtr) ⋆ cell64 outLenPtr 0#64) ⋆
              (tailCtx ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
                (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ R)) m1)
          refine ⟨ctx.hs, 0#64, Eq m_r0, by fperm hm_r0, ?_⟩
          have hEmptyOut : ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
              (Eq (hs'.At ctxPtr) ⋆ cell64 outLenPtr 0#64 ⋆ Eq m_r0) m' →
              m'.inter ro.mem = ∅ ∧
              (Eq ((ctx.set_hs hs').At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                TrBufMem ctx.hs.transcript trBuf ⋆
                SrvOutSliceMem outPtr outLenPtr outCap [] ⋆ R) m' := fun hs' m' hm' => by
            have hDomC : ∀ mp mq k, cell64 outLenPtr 0#64 mp → cell64 outLenPtr 0#64 mq →
                (k ∈ mp ↔ k ∈ mq) := fun _ _ _ h1 h2 => by subst h1 h2; rfl
            have hD' := (sep_dom_eq_ro hD1 hm_r0
              (by fperm hm' : ((Eq (hs'.At ctxPtr) ⋆ cell64 outLenPtr 0#64) ⋆ Eq m_r0) m')
              (dom_eq_sep (dom_eq_bytes_bytes (a := ctx.hs.toBytes) (b := hs'.toBytes)
                (by simp [SSL_HANDSHAKE.toBytes_length])) hDomC)).1
            have hm'1 := sep_eq_rem_elim_ff hr0 (by fperm hm')
            refine ⟨hD', ?_⟩
            rw [← ctx_repack_hs_ff]
            have := srvOutSliceMem_nil (by fperm hm'1); fperm this
          by_cases hst255 : ctx.hs.dead ≠ 0#8 ∨ ctx.hs.state = 255#32
          · rw [ite_eq_left hst255]; intro m2 hm2
            obtain ⟨hD2, hm2'⟩ := hEmptyOut (ctx.hs.set_wait 0#32) m2 hm2
            have hFinEq : srvFinStepPure st inPtr inBs (decide (outPtr ≠ 0#64)) =
                ⟨-80#32, { st with wait := 0#32 }, []⟩ := by
              unfold srvFinStepPure
              rw [ite_eq_left
                (Or.inr (hMatch.2.2.1.symm.trans (hst255.resolve_left (by simp [hd0]))))]
            rw [hFinEq] at hSpec; dsimp only at hSpec
            sym => fsteps_nogrp; tactic =>
              rename_i m3 hm3 hD3
              exact hSpec ((ctx.set_hs (ctx.hs.set_wait 0#32)).set_srv_state 255#32)
                hsBufBs trBuf m3
                ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ hD3
                (hsAeadVtablesRo_of_same_aead hVt1 rfl rfl hD3)
                ⟨rfl, hMatch.2.1, srvHsMatchesPure_set_wait 0#32 hMatch.2.2⟩
                (by framecalc using hm3)
          rw [ite_eq_right hst255]
          by_cases hst14 : ctx.hs.state = 14#32
          · rw [ite_eq_left hst14]; intro m2 hm2
            obtain ⟨hD2, hm2'⟩ := hEmptyOut (ctx.hs.set_wait 1#32) m2 hm2
            clear hm2
            have hst14_ctx : (ctx.set_hs (ctx.hs.set_wait 1#32)).hs.state = 14#32 := hst14
            have hFinEq : srvFinStepPure st inPtr inBs (decide (outPtr ≠ 0#64)) =
                ⟨1#32, { st with wait := 1#32 }, []⟩ := by
              unfold srvFinStepPure
              rw [ite_eq_right (by
                    rintro (h | h)
                    · rw [hDead] at h; cases h
                    · exact hst255 (Or.inr (hMatch.2.2.1.trans h))),
                ite_eq_left (hMatch.2.2.1.symm.trans hst14)]
            rw [hFinEq] at hSpec; dsimp only at hSpec
            rw [ite_eq_left ⟨rfl, hMatch.2.2.1.symm.trans hst14⟩] at hSpec
            sym => fsteps_nogrp; tactic =>
              exact hSpec ((ctx.set_hs (ctx.hs.set_wait 1#32)).set_srv_state 5#32)
                hsBufBs trBuf _
                ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ (by assumption)
                (hsAeadVtablesRo_of_same_aead hVt1 rfl rfl (by assumption))
                ⟨rfl, hMatch.2.1, srvHsMatchesPure_set_wait 1#32 hMatch.2.2⟩ (by framecalc)
          rw [ite_eq_right hst14]
          refine ⟨st, inBs, hsBufBs, trBuf, outCap, tailCtx ⋆ R,
            ctxPtrValid_hsPtrValid hCtxV, hVt1, hNullRes1, hDead, hMatch.2.2, hMethRo, hEvpAead,
            fun _ => hInL, hHbCap, hLenNN,
            fun ho => ⟨(hOutCap30 ho).1, by have := (hOutCap30 ho).2; omega⟩,
            fun ⟨ho, _, _, _, _⟩ =>
              ptr_add_ne_zero ho (hOutCap30 ho).2 (by have := (hOutCap30 ho).1; omega),
            fun _ ho _ hb0 =>
              hFinPre hst4P (fun h => hst14 (hMatch.2.2.1.trans h)) ho hInNN hGe5 hb0,
            by fperm hm1', fun _ _ => trFrame_weaken_frame_fch hInBr1, hD1,
            fun hs' hsBufBs' trBuf' m2 hD2 hInst hVt2 hM2 hm2 => ?_⟩
          have hm2c : (Eq ((ctx.set_hs hs').At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆
              TrBufMem ctx.hs.transcript trBuf' ⋆
              SrvOutSliceMem outPtr outLenPtr outCap
                (srvFinStepPure st inPtr inBs (decide (outPtr ≠ 0#64))).outBs ⋆ R) m2 := by
            rw [← ctx_repack_hs_ff]; fperm hm2
          clear hm2
          let resF := srvFinStepPure st inPtr inBs (decide (outPtr ≠ 0#64))
          obtain ⟨hSendEq, hSrvStEq⟩ := srvFinStepPure_props st inPtr inBs (decide (outPtr ≠ 0#64))
          have hHsStEq : hs'.state = resF.st.hsState := hM2.1
          by_cases hrc1 : resF.rc = 1#32
          · by_cases h14' : resF.st.hsState = 14#32
            · have h14C : (ctx.set_hs hs').hs.state = 14#32 := hHsStEq.trans h14'
              rw [ite_eq_left ⟨hrc1, h14'⟩] at hSpec
              sym => fsteps_nogrp; tactic =>
                exact hSpec ((ctx.set_hs hs').set_srv_state 5#32) hsBufBs' trBuf' _ ⟨hInst, rfl⟩
                  (by assumption) (hsAeadVtablesRo_of_same_aead hVt2 rfl rfl (by assumption))
                  ⟨rfl, hMatch.2.1.trans hSendEq.symm, hM2⟩ (by framecalc)
            · have h14C : (ctx.set_hs hs').hs.state ≠ 14#32 := fun h => h14' (hHsStEq.symm.trans h)
              have hNotNeg : ¬ resF.rc.toInt < 0 := by rw [hrc1]; decide
              have hSltF : BitVec.slt resF.rc 0#32 = false := by
                rw [BitVec.slt, decide_eq_false_iff_not]; exact hNotNeg
              rw [ite_eq_right (fun h => h14' h.2), ite_eq_right hNotNeg] at hSpec
              sym => fsteps_nogrp; tactic =>
                exact hSpec (ctx.set_hs hs') hsBufBs' trBuf' m2 ⟨hInst, rfl⟩ hD2 hVt2
                  ⟨hMatch.1.trans (hSrvStEq hNotNeg).symm, hMatch.2.1.trans hSendEq.symm, hM2⟩ hm2c
          · by_cases hlt : resF.rc.toInt < 0
            · have hSltT : BitVec.slt resF.rc 0#32 = true := by
                rw [BitVec.slt, decide_eq_true_eq]; exact hlt
              rw [ite_eq_right (fun h => hrc1 h.1), ite_eq_left hlt] at hSpec
              sym => fsteps_nogrp; tactic =>
                rename_i m3 hm3 hD3
                exact hSpec ((ctx.set_hs hs').set_srv_state 255#32) hsBufBs' trBuf' m3
                  ⟨hInst, rfl⟩ hD3
                  (hsAeadVtablesRo_of_same_aead hVt2 rfl rfl hD3)
                  ⟨rfl, hMatch.2.1.trans hSendEq.symm, hM2⟩ (by framecalc using hm3)
            · have hSltF : BitVec.slt resF.rc 0#32 = false := by
                rw [BitVec.slt, decide_eq_false_iff_not]; exact hlt
              rw [ite_eq_right (fun h => hrc1 h.1), ite_eq_right hlt] at hSpec
              sym => fsteps_nogrp; tactic =>
                exact hSpec (ctx.set_hs hs') hsBufBs' trBuf' m2 ⟨hInst, rfl⟩ hD2 hVt2
                  ⟨hMatch.1.trans (hSrvStEq hlt).symm, hMatch.2.1.trans hSendEq.symm, hM2⟩ hm2c
  · have hst4P : st.srvState ≠ 4#32 := fun h => hst4 (hMatch.1.trans h)
    dsimp only at hSpec; rw [ite_eq_right hst4P] at hSpec
    sym => fsteps_nogrp; ftactic =>
      refine hAfterU16 _ ?_
      sym => fsteps_nogrp; ftactic =>
        refine ⟨_, _, hFail _ _ _ _ ?_, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
        dsimp only [vals, Arg.val]
        exact step_fsm_fail_spec_wrap hCtxV.1 hTrWf hVt1 hD1
          (F := SrvWorkMem ctx.hs hsBufBs ⋆
            (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ R)
          (by fperm hm1') fun m2 hD2 hm2 =>
          hSpec _ hsBufBs (trBufWiped ctx.hs.transcript trBuf) m2
            (srvCtxFailClosed_bufPreserved ctx 80#32).1 hD2
            (hsAeadVtablesRo_failClosed ctx.hs 80#32)
            (srvCtxMatchesPure_failClosed 80#32 hDead hMatch (trBufWiped_len hTrWf))
            (by have := srvOutSliceMem_nil (by fperm hm2); fperm this)

/-! ## 4. Main Soundness Theorem (`bssl_tls13_server_step_wp`) -/

public theorem bssl_tls13_server_step_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFail : Γ.Has "fsm_fail" (fsmFailSpec ro))
    (hFailEmit : Γ.Has "fsm_fail_emit" (fsmFailEmitSpec ro))
    (hU16 : Γ.Has "fsm_u16" (fsmU16Spec ro))
    (hProcAlert : Γ.Has "bssl_tls13_process_alert" (bsslTls13ProcessAlertSpec ro))
    (hStepCh : Γ.Has "srv_step_ch" (srvStepChSpec ro))
    (hDoHs : ∀ fp, ro.codeAddr "bssl_tls13_server_fin_step" = some fp →
      ∀ xs m Q X, bsslTls13ServerFinStepSpec ro xs m Q X →
        Ψ fp [i64, i64, i64, i64, i64] [i32] xs m Q X) :
    ∀ xs m Q X, bsslTls13ServerStepSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_server_step_body xs m Q X := by
  rintro ⟨ctxPtr, inPtr, inLen, outPtr, outLenPtr, ⟨⟩⟩ m Q X ⟨ctx, ol0, R0, hm0, hRest⟩
  by_cases hdead : ctx.hs.dead ≠ 0#8 ∨ ctx.srv_state = 255#32
  · rw [ite_eq_left hdead] at hRest
    exact step_dead_done_wp ro Γ Ψ hm0 (Or.inl hdead) (by rw [ite_eq_left hdead]; exact hRest)
  rw [ite_eq_right hdead] at hRest
  have hd0 : ctx.hs.dead = 0#8 := Classical.not_not.mp (fun h => hdead (Or.inl h))
  have hNe255 : ctx.srv_state ≠ 255#32 := fun h => hdead (Or.inr h)
  by_cases hdone : ctx.srv_state = 5#32
  · rw [ite_eq_left hdone] at hRest
    exact step_dead_done_wp ro Γ Ψ hm0 (Or.inr hdone) (by rw [ite_eq_right hdead]; exact hRest)
  rw [ite_eq_right hdone] at hRest
  rcases hRest with ⟨st, inBs, certDer, hsBufBs, trBuf, outCap, R,
    hEnv, hInLen, hPlainPre, hFinPre, hLenNN, hOutCap, hm, hInBr, hCertBr, hDisj, hSpec⟩
  have hCtxV := hEnv.1
  have hVtab := hEnv.2.1
  have hNullRes := hEnv.2.2.1
  have hDead := hEnv.2.2.2.1
  have hMatch := hEnv.2.2.2.2.1
  have hStEq : ctx.srv_state = st.srvState := hMatch.1
  have hOutCap30 : outPtr ≠ 0#64 → 30 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64 := fun ho => by
    obtain ⟨h1, h2⟩ := hOutCap ho
    exact ⟨by split at h1 <;> omega, h2⟩
  have hNotDeadP : ¬ (st.dead = true ∨ st.srvState = 255#32) := by
    rintro (h | h); rw [hDead] at h; cases h; exact hNe255 (hStEq.trans h)
  have hNotDoneP : st.srvState ≠ 5#32 := fun h => hdone (hStEq.trans h)
  have hUnfold : ∀ res, res = srvStepPure st certDer (c0ArrToByteList ctx.cred.priv_seed)
      inPtr inBs (decide (outPtr ≠ 0#64)) →
      StepPost ro ctxPtr outPtr outLenPtr ctx outCap R Q res := fun res heq => heq ▸ hSpec
  by_cases hBad : inPtr = 0#64 ∨ inLen.toNat < 5 ∨
      5 + (decodeU16BE ((inBs.drop 3).take 2)).getD 0 ≠ inLen.toNat
  · have hBadP : inPtr = 0#64 ∨ inBs.length < 5 ∨
        5 + (decodeU16BE ((inBs.drop 3).take 2)).getD 0 ≠ inBs.length := by
      rcases hBad with h | h | h
      · exact Or.inl h
      · by_cases hi : inPtr = 0#64
        · exact Or.inl hi
        · rw [← (hInLen hi).1] at h; exact Or.inr (Or.inl h)
      · by_cases hi : inPtr = 0#64
        · exact Or.inl hi
        · rw [← (hInLen hi).1] at h; exact Or.inr (Or.inr h)
    have hSpecBad := hUnfold _ (by
      unfold srvStepPure; rw [ite_eq_right hNotDeadP, ite_eq_right hNotDoneP, ite_eq_left hBadP])
    by_cases hNS : inPtr = 0#64 ∨ inLen.toNat < 5
    · exact step_bad_ns_wp ro Γ Ψ hFailEmit hd0 hNe255 hdone hCtxV hVtab hNullRes hDead hMatch
        hLenNN hOutCap30 hm hDisj hNS (by simpa using hSpecBad)
    · have hInNN : inPtr ≠ 0#64 := fun h => hNS (Or.inl h)
      have hGe5 : 5 ≤ inLen.toNat := Nat.le_of_not_lt (fun h => hNS (Or.inr h))
      have hInNe0 : inLen ≠ 0#64 := fun h => by subst h; simp at hGe5
      have hNe5L : 5 + (decodeU16BE ((inBs.drop 3).take 2)).getD 0 ≠ inLen.toNat :=
        hBad.resolve_left hInNN |>.resolve_left (by omega)
      exact step_bad_ne_wp ro Γ Ψ hFailEmit hU16 hd0 hNe255 hdone hCtxV hVtab hNullRes hDead hMatch
        hInNN hGe5 (hInLen hInNN).1 hNe5L hLenNN hOutCap30 hm (hInBr hInNN hInNe0) hDisj
        (by simpa using hSpecBad)
  have hInNN : inPtr ≠ 0#64 := fun h => hBad (Or.inl h)
  have hGe5 : 5 ≤ inLen.toNat := Nat.le_of_not_lt (fun h => hBad (Or.inr (Or.inl h)))
  have hLenMatch : 5 + (decodeU16BE ((inBs.drop 3).take 2)).getD 0 = inLen.toNat :=
    Classical.not_not.mp (fun h => hBad (Or.inr (Or.inr h)))
  have hInNe0 : inLen ≠ 0#64 := fun h => by subst h; simp at hGe5
  obtain ⟨hInL, hInNoWrap⟩ := hInLen hInNN
  have hNotBadP : ¬ (inPtr = 0#64 ∨ inBs.length < 5 ∨
      5 + (decodeU16BE ((inBs.drop 3).take 2)).getD 0 ≠ inBs.length) := by
    rintro (h | h | h); exact hInNN h; omega; omega
  obtain ⟨m_ol, hm_ol, hol_rem⟩ := sep_eq_rem_intro_ff
    (by fperm hm : (cell64 outLenPtr ol0 ⋆
      (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ R)) m)
  let m1 := storeMem m i64 outLenPtr 0#64
  have hm1_ol : (cell64 outLenPtr 0#64 ⋆ Eq m_ol) m1 := (store_cell64 0#64 hm_ol).2
  obtain ⟨hD1, hdom1⟩ := sep_replace_cell64_ro_disj hDisj hm_ol hm1_ol
  have hNullRes1 : tlsBothNullReserved ro m1 := tlsBothNullReserved_of_dom_eq hNullRes hdom1
  have hm1' : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ cell64 outLenPtr 0#64 ⋆ R) m1 := by
    have := sep_eq_rem_elim_ff hol_rem hm1_ol; fperm this
  have hVt1 := hsAeadVtablesRo_of_same_aead hVtab rfl rfl hD1
  have hEnv1 : SrvCtxEnvOk ro ctxPtr ctx st certDer hsBufBs trBuf m1 :=
    ⟨hCtxV, hVt1, hNullRes1, hDead, hMatch, hEnv.2.2.2.2.2⟩
  have hInBr1 : TrFrameBytesReadable ro m1 R inPtr inBs := hInBr hInNN hInNe0
  have hBr1 : BytesReadable ro m1 inPtr inBs :=
    bytesReadable_of_disj (by fperm hm1') (trFrame_to_bytesReadableDisj_fch hInBr1)
  have hU16Br : BytesReadable ro m1 (inPtr + 3#64) [inBs.getD 3 0, inBs.getD 4 0] :=
    bytesReadable_of_two (off := 3) (by omega) (by rw [hInL]; exact inLen.isLt) hBr1
  have hRecNat : (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0).toNat =
      (decodeU16BE ((inBs.drop 3).take 2)).getD 0 := step_beU16_eq_decode (by omega)
  have hRecBv : 5#64 + BitVec.setWidth 64 (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0) = inLen := by
    apply BitVec.eq_of_toNat_eq
    have hlt16 := (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0).isLt
    rw [BitVec.toNat_add, bv_zext_toNat (by decide), show (5#64 : BitVec 64).toNat = 5 from rfl,
      Nat.mod_eq_of_lt (by omega : 5 + (beU16 [inBs.getD 3 0, inBs.getD 4 0] 0).toNat < 2 ^ 64)]
    omega
  by_cases hAllowP : ctx.srv_state = 0#32 ∨ ctx.srv_state = 1#32
  · have hApTrue : decide (ctx.srv_state = 0#32 ∨ ctx.srv_state = 1#32) = true :=
      decide_eq_true hAllowP
    have hApP : decide (st.srvState = 0#32 ∨ st.srvState = 1#32) = true := by
      rw [← hStEq]; exact hApTrue
    have hOutCap16 : outPtr ≠ 0#64 → 16384 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64 := fun ho => by
      have h := hOutCap ho; rwa [ite_eq_left hApTrue] at h
    have hCertBr1 : BytesReadableDisj ro R m1 ctx.cred.cert_der certDer :=
      bytesReadableDisj_mono_m (hCertBr hApTrue) (fun _ => hD1)
    by_cases hEarly : inBs.getD 1 0 ≠ 0x03 ∨
        16384 < (decodeU16BE ((inBs.drop 3).take 2)).getD 0 ∨ inBs.getD 0 0 = 21
    · have hEqE :
          (let hasOut := decide (outPtr ≠ 0#64)
           let failEmit (al : BitVec 32) (st0 : SrvPureState) : SrvStepRes :=
             ⟨-al, srvFailEmitPure st0 al hasOut,
              if hasOut then srvFailEmitBytesPure st0 al true else []⟩
           let recBody := (decodeU16BE ((inBs.drop 3).take 2)).getD 0
           if inBs.getD 1 0 ≠ 0x03 then failEmit 70#32 st
           else if 16384 < recBody then failEmit 22#32 st
           else match srvAlertOutcomePure st.warnAlertCount (inBs.drop 5) with
             | .warningUserCanceled nw => ⟨2#32, { st with warnAlertCount := nw }, []⟩
             | .warningOverflow nw => failEmit 10#32 { st with warnAlertCount := nw }
             | .peerFatal pr pad => ⟨-pad, srvFailPure { st with peerAlertReceived := pr } pad, []⟩
             | .closeNotifyReject => ⟨-10#32, srvFailPure st 10#32, []⟩
             | .failEmit al => failEmit al st) =
          srvStepPure st certDer (c0ArrToByteList ctx.cred.priv_seed) inPtr inBs
            (decide (outPtr ≠ 0#64)) := by
        conv => rhs; unfold srvStepPure
        rw [ite_eq_right hNotDeadP, ite_eq_right hNotDoneP, ite_eq_right hNotBadP,
          ite_eq_left hApP]
        dsimp only
        by_cases h1 : inBs.getD 1 0 ≠ 0x03
        · rw [ite_eq_left h1, ite_eq_left h1]
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : 16384 < (decodeU16BE ((inBs.drop 3).take 2)).getD 0
          · rw [ite_eq_left h2, ite_eq_left h2]
          · rw [ite_eq_right h2, ite_eq_right h2,
              ite_eq_left (hEarly.resolve_left h1 |>.resolve_left h2)]
            cases srvAlertOutcomePure st.warnAlertCount (inBs.drop 5) <;> rfl
      exact step_plain_v_alert_wp ro Γ Ψ hFail hFailEmit hU16 hProcAlert hd0 hNe255 hdone
        hAllowP hCtxV hDead hMatch hVt1 hNullRes1 hInNN hGe5 hInL hInNoWrap hLenMatch hRecNat
        hRecBv hLenNN hOutCap30 hD1 hm hm1' hBr1 hU16Br hEarly (hUnfold _ hEqE)
    · have hb1Eq : inBs.getD 1 0 = 0x03 := Classical.not_not.mp (fun h => hEarly (Or.inl h))
      have hRecLe : (decodeU16BE ((inBs.drop 3).take 2)).getD 0 ≤ 16384 :=
        Nat.le_of_not_lt (fun h => hEarly (Or.inr (Or.inl h)))
      have hb21 : inBs.getD 0 0 ≠ 21 := fun h => hEarly (Or.inr (Or.inr h))
      by_cases hb20 : inBs.getD 0 0 = 20
      · have hEqC :
            (let recBody := (decodeU16BE ((inBs.drop 3).take 2)).getD 0
             if st.srvState = 1#32 ∧ recBody = 1 ∧ inBs.getD 5 0 = 1 ∧
                st.emptyRecCount.toNat < 32 then
               let c1 := st.emptyRecCount + 1#8
               ⟨2#32, { st with emptyRecCount := c1, consecCcsCount := c1 }, []⟩
             else
               ⟨-10#32, srvFailEmitPure st 10#32 (decide (outPtr ≠ 0#64)),
                if outPtr ≠ 0#64 then srvFailEmitBytesPure st 10#32 true else []⟩) =
            srvStepPure st certDer (c0ArrToByteList ctx.cred.priv_seed) inPtr inBs
              (decide (outPtr ≠ 0#64)) := by
          conv =>
            rhs; unfold srvStepPure
            rw [ite_eq_right hNotDeadP, ite_eq_right hNotDoneP, ite_eq_right hNotBadP,
              ite_eq_left hApP]
            dsimp only
            rw [ite_eq_right (fun h => h hb1Eq),
              ite_eq_right (by omega : ¬ 16384 < (decodeU16BE ((inBs.drop 3).take 2)).getD 0),
              ite_eq_right hb21, ite_eq_left hb20]
          dsimp only; simp
        exact step_plain_ccs_wp ro Γ Ψ hFailEmit hU16 hd0 hNe255 hdone hAllowP hCtxV hDead hMatch
          hVt1 hNullRes1 hInNN hGe5 hInL hLenMatch hRecNat hRecBv hb1Eq hRecLe hb20 hLenNN
          hOutCap30 hD1 hm hm1' hBr1 hU16Br (hUnfold _ hEqC)
      · have hEqCh :
            (let res := srvStepChPure st certDer (c0ArrToByteList ctx.cred.priv_seed) inBs
               (decide (outPtr ≠ 0#64))
             if res.rc.toInt < 0 then
               ⟨res.rc, res.st, if outPtr ≠ 0#64 then plainFatalAlertBytes (-res.rc) else []⟩
             else res) =
            srvStepPure st certDer (c0ArrToByteList ctx.cred.priv_seed) inPtr inBs
              (decide (outPtr ≠ 0#64)) := by
          conv =>
            rhs; unfold srvStepPure
            rw [ite_eq_right hNotDeadP, ite_eq_right hNotDoneP, ite_eq_right hNotBadP,
              ite_eq_left hApP]
            dsimp only
            rw [ite_eq_right (fun h => h hb1Eq),
              ite_eq_right (by omega : ¬ 16384 < (decodeU16BE ((inBs.drop 3).take 2)).getD 0),
              ite_eq_right hb21, ite_eq_right hb20]
          dsimp only; simp
        exact step_plain_ch_branch_wp ro Γ Ψ hU16 hStepCh hd0 hNe255 hdone hAllowP hEnv1
          (hPlainPre hApTrue) hInNN hGe5 hInL hLenMatch hRecNat hRecBv hb1Eq hRecLe hb21 hb20
          hLenNN hOutCap16 hD1 hm hm1' hInBr1 hBr1 hU16Br hCertBr1 (hUnfold _ hEqCh)
  · have hNe0 : ctx.srv_state ≠ 0#32 := fun h => hAllowP (Or.inl h)
    have hNe1 : ctx.srv_state ≠ 1#32 := fun h => hAllowP (Or.inr h)
    have hApP : ¬ decide (st.srvState = 0#32 ∨ st.srvState = 1#32) = true := by
      rw [← hStEq]; simp [hNe0, hNe1]
    have hSpecEnc := hUnfold _ (by
      unfold srvStepPure
      rw [ite_eq_right hNotDeadP, ite_eq_right hNotDoneP, ite_eq_right hNotBadP,
        ite_eq_right hApP])
    exact step_enc_branch_wp ro Γ Ψ hFail hU16 hDoHs hd0 hNe255 hdone hNe0 hNe1 hEnv1 hInNN hGe5
      hInL hRecBv hFinPre hLenNN hOutCap30 hD1 hm hm1' hInBr1 hU16Br hSpecEnc

#assert_std3 bssl_tls13_server_step_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
