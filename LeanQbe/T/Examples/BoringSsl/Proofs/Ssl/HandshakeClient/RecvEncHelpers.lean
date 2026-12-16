/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.WireHelpers
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.RecvHelpers
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Encrypted-Path Record Receiver Proofs (`Proofs.Ssl.HandshakeClient.RecvEncHelpers`)

Proves the complete encrypted path (`allowPlain = 0#8`, RFC 8446 §5.2–§5.3 & §6) of
`bssl_tls13_client_recv_record` against `bsslTls13ClientRecvRecordSpec ro`, decomposed cleanly
into `<= 350`-LOC declarations:
1. `recv_record_enc_err_wp`: `pt_buf` capacity, record header/overflow, explicit
   `read_aead = null / seq = 2^64-1 → -80` (ZERO vacuity), `recBody < 16 → -20`, and
   `bsslOpenOutcome = .err al → -al`.
2. `recv_record_enc_ctrl_wp`: decrypted Alert (`ctype = 21`) + `pt_buf` zeroization +
   `close_notify → cw_fail 10`, and unexpected inner `ctype ≠ 22` + `pt_buf` zeroization +
   `fail_emit 10`.
3. `recv_record_enc_hs_wp`: decrypted Handshake (`ctype = 22`) → `cw_run_hs_msgs` →
   `clientRecvPostHsSpec` (HRR CH2 or `cw_seal_client_fin` emitting exact
   `CCS? || Seal(EmptyCert? || ClientFinished)`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

local macro "ro_nogrp" : grind =>
  `(grind| repeat ((ftactic => fail_if_success (with_reducible apply is_wpRoInd_group)); fstep))

local macro "ro_nostack" : grind =>
  `(grind| repeat (
    (ftactic => fail_if_success (with_reducible apply is_wpRoInd_group));
    (ftactic => fail_if_success (with_reducible apply is_wpRoInd_stackalloc)); fstep))

/-! ## 1. Reusable Frame-Packing, HRR CH2, & Open-Error Helpers -/

private theorem recv_eq_frame2 {pA pB vA vB : BitVec 64} {m1 m2 : Mem 64}
    (h1 : (cell64 pA vA ⋆ cell64 pB vB) m1) (h2 : (cell64 pA vA ⋆ cell64 pB vB) m2) :
    m1 = m2 := by
  obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp h1
  obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp h2
  rw [← hu1, ← hu2]

private theorem recv_eq_sep2 {a b : Mem 64} {m1 m2 : Mem 64}
    (h1 : (Eq a ⋆ Eq b) m1) (h2 : (Eq a ⋆ Eq b) m2) : m1 = m2 := by
  obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp h1
  obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp h2
  rw [← hu1, ← hu2]

private theorem recv_eq_frame4 {mF : Mem 64} {pT pD vD : BitVec 64} {vT : BitVec 8}
    {m1 m2 : Mem 64}
    (h1 : (Eq mF ⋆ cell (t := i8) pT vT ⋆ cell64 pD vD) m1)
    (h2 : (Eq mF ⋆ cell (t := i8) pT vT ⋆ cell64 pD vD) m2) : m1 = m2 := by
  obtain ⟨mA1, _, hu1, _, hA1, rfl⟩ := sep_iff.mp h1
  obtain ⟨mA2, _, hu2, _, hA2, rfl⟩ := sep_iff.mp h2
  obtain ⟨_, _, huA1, _, rfl, rfl⟩ := sep_iff.mp hA1
  obtain ⟨_, _, huA2, _, rfl, rfl⟩ := sep_iff.mp hA2
  rw [← hu1, ← hu2, ← huA1, ← huA2]

private def RecvCh2Kont (ro : RoState) (hsPtr outPtr outLenPtr ccsOff capVal : BitVec 64)
    (hsC : SSL_HANDSHAKE) (mC : Mem 64) (Q : Post [i32]) (X : XPost) : Prop :=
  ∀ (pCh2Len : BitVec 64) (mS : Mem 64),
    (Eq mC ⋆ cell64 pCh2Len 0#64) mS →
    (mC.inter ro.mem = ∅ → mS.inter ro.mem = ∅) →
    (tlsBothNullReserved ro mC → tlsBothNullReserved ro mS ∧ pCh2Len ≠ 0#64) →
    SpecFrameBind ro (bsslTls13BuildClientHelloRecSpec ro)
      (hsPtr, hsPtr + 2280#64, hsC.legacy_session_id_len.setWidth 64,
        outPtr + ccsOff, pCh2Len, capVal - ccsOff, ()) mS
      (fun (ok, ()) m1 =>
        ∃ (ch2Len : BitVec 64) (m1' : Mem 64),
          (Eq m1' ⋆ cell64 pCh2Len ch2Len) m1 ∧
          if ok = 0#32 then
            SpecFrameBind ro (bsslTls13FailEmitSpec ro)
              (hsPtr, 80#32, outPtr, outLenPtr, 1#8, ()) m1' Q X
          else
            ∃ R1 : Mem 64 → Prop, (region outLenPtr 8 ⋆ R1) m1' ∧
              ∀ m2, (cell64 outLenPtr (ccsOff + ch2Len) ⋆ R1) m2 → Q (1#32, ()) m2) X

public theorem recv_frame4_pack {ro : RoState} {m mF mAll : Mem 64} {pT pD vD : BitVec 64}
    {vT : BitVec 8} {bsT bsD : List UInt8} (hLT : bsT.length = 1) (hLD : bsD.length = 8)
    (hRoF : mF.inter ro.mem = ∅) (hRoT : (bsT.At pT).inter ro.mem = ∅)
    (hRoD : (bsD.At pD).inter ro.mem = ∅)
    (hmAll : (Eq m ⋆ Eq mF ⋆ cell (t := i8) pT vT ⋆ cell64 pD vD) mAll) :
    ∃ mF4 : Mem 64, mF4.inter ro.mem = ∅ ∧ (Eq m ⋆ Eq mF4) mAll ∧
      (Eq mF ⋆ cell (t := i8) pT vT ⋆ cell64 pD vD) mF4 := by
  obtain ⟨_, mF4, hu, hd, rfl, hF4⟩ := sep_iff.mp (by fperm hmAll :
    (Eq m ⋆ (Eq mF ⋆ cell (t := i8) pT vT ⋆ cell64 pD vD)) mAll)
  obtain ⟨mFT, _, hu1, _, hFT, rfl⟩ := sep_iff.mp (by fperm hF4 :
    ((Eq mF ⋆ cell (t := i8) pT vT) ⋆ cell64 pD vD) mF4)
  obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp hFT
  have hRoT' : ((Int.toBytes 1 vT.toInt).At pT).inter ro.mem = ∅ :=
    wire_mem_At_inter_empty_of_same_len (by rw [hLT, Int.toBytes_length]) hRoT
  have hRoD' : ((Int.toBytes 8 vD.toInt).At pD).inter ro.mem = ∅ :=
    wire_mem_At_inter_empty_of_same_len (by rw [hLD, Int.toBytes_length]) hRoD
  refine ⟨_, ?_, sep_iff.mpr ⟨m, _, hu, hd, rfl, rfl⟩, hF4⟩
  rw [← hu1, wire_union_inter_empty_iff, ← hu2, wire_union_inter_empty_iff]
  exact ⟨⟨hRoF, hRoT'⟩, hRoD'⟩

public theorem recv_ch2_call_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost}
    {hsPtr outPtr outLenPtr pBuf pCap ptBuf ptCap pCh2 ccsOff capVal : BitVec 64}
    {hsC : SSL_HANDSHAKE} {mS mF mSAll : Mem 64}
    {a_hs a_sid a_sidL a_out a_pch a_cap : Arg Val i64}
    {k : Tup Val [i32] → Expr Val Cont [i32]}
    (hBuildCh : Γ.Has "bssl_tls13_build_client_hello_rec" (bsslTls13BuildClientHelloRecSpec ro))
    (hF : (cell64 pBuf ptBuf ⋆ cell64 pCap ptCap) mF) (hRoF : mF.inter ro.mem = ∅)
    (hmSAll : (Eq mS ⋆ Eq mF) mSAll)
    (hAhs : Arg.val a_hs = hsPtr) (hAsid : Arg.val a_sid = hsPtr + 2280#64)
    (hAsidL : Arg.val a_sidL = hsC.legacy_session_id_len.setWidth 64)
    (hAout : Arg.val a_out = outPtr + ccsOff) (hApch : Arg.val a_pch = pCh2)
    (hAcap : Arg.val a_cap = capVal - ccsOff)
    (hSpec : SpecFrameBind ro (bsslTls13BuildClientHelloRecSpec ro)
      (hsPtr, hsPtr + 2280#64, hsC.legacy_session_id_len.setWidth 64,
        outPtr + ccsOff, pCh2, capVal - ccsOff, ()) mS
      (fun (ok, ()) m1 =>
        ∃ (ch2Len : BitVec 64) (m1' : Mem 64),
          (Eq m1' ⋆ cell64 pCh2 ch2Len) m1 ∧
          if ok = 0#32 then
            SpecFrameBind ro (bsslTls13FailEmitSpec ro)
              (hsPtr, 80#32, outPtr, outLenPtr, 1#8, ()) m1' Q X
          else
            ∃ R1 : Mem 64 → Prop, (region outLenPtr 8 ⋆ R1) m1' ∧
              ∀ m2, (cell64 outLenPtr (ccsOff + ch2Len) ⋆ R1) m2 → Q (1#32, ()) m2) X)
    (hk0 : ∀ (m1All : Mem 64) (ch2Len : BitVec 64) (m1' : Mem 64),
      (Eq m1' ⋆ Eq mF ⋆ cell64 pCh2 ch2Len) m1All →
      SpecFrameBind ro (bsslTls13FailEmitSpec ro)
        (hsPtr, 80#32, outPtr, outLenPtr, 1#8, ()) m1' Q X →
      wpRoInd ro Γ Ψ
        (fun r mo => ∃ m1, (Eq m1 ⋆ region pCh2 8) mo ∧
          ∃ m2, (Eq m2 ⋆ region pCap 8) m1 ∧ ∃ m0, (Eq m0 ⋆ region pBuf 8) m2 ∧ Q r m0)
        (fun f cs xs => ((X f cs xs ⋆ region pBuf 8) ⋆ region pCap 8) ⋆ region pCh2 8)
        (k (0#32, ())) m1All)
    (hkOk : ∀ (ok : BitVec 32) (m1All : Mem 64) (ch2Len : BitVec 64) (m1' : Mem 64)
      (R1 : Mem 64 → Prop), ok ≠ 0#32 →
      (Eq m1' ⋆ Eq mF ⋆ cell64 pCh2 ch2Len) m1All →
      (region outLenPtr 8 ⋆ R1) m1' →
      (∀ m2, (cell64 outLenPtr (ccsOff + ch2Len) ⋆ R1) m2 → Q (1#32, ()) m2) →
      wpRoInd ro Γ Ψ
        (fun r mo => ∃ m1, (Eq m1 ⋆ region pCh2 8) mo ∧
          ∃ m2, (Eq m2 ⋆ region pCap 8) m1 ∧ ∃ m0, (Eq m0 ⋆ region pBuf 8) m2 ∧ Q r m0)
        (fun f cs xs => ((X f cs xs ⋆ region pBuf 8) ⋆ region pCap 8) ⋆ region pCh2 8)
        (k (ok, ())) m1All) :
    wpRoInd ro Γ Ψ
      (fun r mo => ∃ m1, (Eq m1 ⋆ region pCh2 8) mo ∧
        ∃ m2, (Eq m2 ⋆ region pCap 8) m1 ∧ ∃ m0, (Eq m0 ⋆ region pBuf 8) m2 ∧ Q r m0)
      (fun f cs xs => ((X f cs xs ⋆ region pBuf 8) ⋆ region pCap 8) ⋆ region pCh2 8)
      (.call "bssl_tls13_build_client_hello_rec" (as := [i64, i64, i64, i64, i64, i64])
        (bs := [i32]) (a_hs, a_sid, a_sidL, a_out, a_pch, a_cap, PUnit.unit) k) mSAll := by
  have _ := hF
  refine FC.Head.head_wpRoInd_call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i32])
    (vs := (hsPtr, hsPtr + 2280#64, hsC.legacy_session_id_len.setWidth 64,
      outPtr + ccsOff, pCh2, capVal - ccsOff, ()))
    (by simp [vals, hAhs, hAsid, hAsidL, hAout, hApch, hAcap])
    (hBuildCh _ mSAll _ _ ?_)
  refine hSpec mF mSAll _ _ hRoF hmSAll ?_
  rintro ⟨ok, ⟨⟩⟩ m1 m1All hm1All ⟨ch2Len, m1', hm1', hAfter⟩
  have hm1'All : (Eq m1' ⋆ Eq mF ⋆ cell64 pCh2 ch2Len) m1All := by
    obtain ⟨_, _, hu, hd, rfl, rfl⟩ := sep_iff.mp hm1All
    fperm (sep_iff.mpr ⟨m1, mF, hu, hd, hm1', rfl⟩)
  by_cases hOk0 : ok = 0#32
  · subst hOk0; rw [ite_eq_left rfl] at hAfter
    exact hk0 m1All ch2Len m1' hm1'All hAfter
  · rw [ite_eq_right hOk0] at hAfter
    rcases hAfter with ⟨R1, hmR1, hQ1⟩
    exact hkOk ok m1All ch2Len m1' R1 hOk0 hm1'All hmR1 hQ1

private theorem recv_enc_err_emit_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost}
    {hsPtr outPtr outLenPtr pBuf pCap ptBuf ptCap pT pD : BitVec 64} {al : BitVec 32}
    {bsT bsD : List UInt8} {m2 mF m2All : Mem 64}
    {a_hs a_out a_olen : Arg Val i64} {a_al : Arg Val i32} {a_ap : Arg Val i8}
    {k : Tup Val [i32] → Expr Val Cont [i32]}
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hLT : bsT.length = 1) (hLD : bsD.length = 8)
    (hF : (cell64 pBuf ptBuf ⋆ cell64 pCap ptCap) mF) (hRoF : mF.inter ro.mem = ∅)
    (hRoT : (bsT.At pT).inter ro.mem = ∅) (hRoD : (bsD.At pD).inter ro.mem = ∅)
    (hm2All : (Eq m2 ⋆ Eq mF ⋆ cell (t := i8) pT 0#8 ⋆ cell64 pD 0#64) m2All)
    (hAhs : Arg.val a_hs = hsPtr) (hAal : Arg.val a_al = al)
    (hAout : Arg.val a_out = outPtr) (hAolen : Arg.val a_olen = outLenPtr)
    (hAap : Arg.val a_ap = 0#8)
    (hFe : SpecFrameBind ro (bsslTls13FailEmitSpec ro)
      (hsPtr, al, outPtr, outLenPtr, 0#8, ()) m2 Q X)
    (hkRet : ∀ (rv : BitVec 32) (m' mX : Mem 64),
      (Eq m' ⋆ Eq mF ⋆ cell (t := i8) pT 0#8 ⋆ cell64 pD 0#64) mX → Q (rv, ()) m' →
      wpRoInd ro Γ Ψ
        (fun r mo => ∃ m1, (Eq m1 ⋆ region pD 8) mo ∧ ∃ m2, (Eq m2 ⋆ region pT 1) m1 ∧
          ∃ m3, (Eq m3 ⋆ region pCap 8) m2 ∧ ∃ m0, (Eq m0 ⋆ region pBuf 8) m3 ∧ Q r m0)
        (fun f cs xs => (((X f cs xs ⋆ region pBuf 8) ⋆ region pCap 8) ⋆ region pT 1) ⋆ region pD 8)
        (k (rv, ())) mX) :
    wpRoInd ro Γ Ψ
      (fun r mo => ∃ m1, (Eq m1 ⋆ region pD 8) mo ∧ ∃ m2, (Eq m2 ⋆ region pT 1) m1 ∧
        ∃ m3, (Eq m3 ⋆ region pCap 8) m2 ∧ ∃ m0, (Eq m0 ⋆ region pBuf 8) m3 ∧ Q r m0)
      (fun f cs xs => (((X f cs xs ⋆ region pBuf 8) ⋆ region pCap 8) ⋆ region pT 1) ⋆ region pD 8)
      (.call "bssl_tls13_fail_emit" (as := [i64, i32, i64, i64, i8]) (bs := [i32])
        (a_hs, a_al, a_out, a_olen, a_ap, PUnit.unit) k) m2All := by
  have _ := hF
  obtain ⟨mF4, hRoF4, hmF4, hF4⟩ := recv_frame4_pack hLT hLD hRoF hRoT hRoD hm2All
  refine FC.Head.head_wpRoInd_call (as := [i64, i32, i64, i64, i8]) (bs := [i32])
    (vs := (hsPtr, al, outPtr, outLenPtr, 0#8, ()))
    (by simp [vals, hAhs, hAal, hAout, hAolen, hAap])
    (hFailEmit _ m2All _ _ ?_)
  refine hFe mF4 m2All _ _ hRoF4 hmF4 ?_
  rintro ⟨rv, ⟨⟩⟩ m' mX hmX hq
  have hmX4 : (Eq m' ⋆ Eq mF ⋆ cell (t := i8) pT 0#8 ⋆ cell64 pD 0#64) mX := by
    obtain ⟨_, _, hu, hd, rfl, rfl⟩ := sep_iff.mp hmX
    fperm (sep_iff.mpr ⟨m', mF4, hu, hd, rfl, hF4⟩)
  exact hkRet rv m' mX hmX4 hq

/-! ## 2. Encrypted Open-Error & Capacity Branches (`recv_record_enc_err_wp`) -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
public theorem recv_record_enc_err_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hRead16 : Γ.Has "cw_read_u16" (cwReadU16Spec ro))
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hEnsure : Γ.Has "cw_ensure_hs_buf" cwEnsureHsBufSpec)
    {hsPtr recPtr recLen outPtr outLenPtr : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {hs : SSL_HANDSHAKE} {R0 : Mem 64 → Prop}
    {b0 b1 b2 b3 b4 : UInt8} {rest : List UInt8}
    (hm0 : (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m)
    (hDead0 : hs.dead = 0#8) (hStNe255 : hs.state ≠ 255#32)
    (hNotAllow : ¬ (hs.state = 0#32 ∨ hs.state = 2#32))
    (hRecNN : recPtr ≠ 0#64) (hGe5 : 5 ≤ recLen.toNat)
    (hRecL : (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length = recLen.toNat)
    (hBodyEq : 5 + (b3.toNat * 256 + b4.toNat) = recLen.toNat)
    (hb0Ne20 : b0 ≠ ssl3RtChangeCipherSpec)
    (hSpec : ∀ m1, (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 →
      BytesReadableDisj ro R0 m1 recPtr (b0 :: b1 :: b2 :: b3 :: b4 :: rest) ∧
      let recBody := b3.toNat * 256 + b4.toNat
      let (ptBuf, ptCap, hs1) := ensureHsBufPure hs
      ∀ m2, (Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m2 →
        if ptBuf = 0#64 ∨ ptCap.toNat < recBody + 8 then
          SpecFrameBind ro (bsslTls13FailEmitSpec ro)
            (hsPtr, 22#32, outPtr, outLenPtr, 0#8, ()) m2 Q X
        else if b1 ≠ 0x03 ∨ b2 ≠ 0x03 then
          SpecFrameBind ro (bsslTls13FailEmitSpec ro)
            (hsPtr, 70#32, outPtr, outLenPtr, 0#8, ()) m2 Q X
        else if bsslMaxEncryptedLen < recBody then
          SpecFrameBind ro (bsslTls13FailEmitSpec ro)
            (hsPtr, 22#32, outPtr, outLenPtr, 0#8, ()) m2 Q X
        else if hsPtr + 296#64 = 0#64 ∨ hs1.read_aead.ctx.aead = 0#64 ∨
                hs1.read_aead.seq + 1#64 = 0#64 then
          SpecFrameBind ro (bsslTls13FailEmitSpec ro)
            (hsPtr, 80#32, outPtr, outLenPtr, 0#8, ()) m2 Q X
        else
          tlsBothNullReserved ro m2 ∧
          if recBody < 16 then
            SpecFrameBind ro (bsslTls13FailEmitSpec ro)
              (hsPtr, 20#32, outPtr, outLenPtr, 0#8, ()) m2 Q X
          else
            ∃ (c : Tls13Cipher) (rdKeys : Tls13TrafficKeys) (R_open : Mem 64 → Prop) (al : UInt8),
              SslAeadCtxInv ro hs1.read_aead c rdKeys (UInt64.ofBitVec hs1.read_aead.seq) ∧
              m2.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro hs1.read_aead.ctx.aead ∧
              (Eq (hs1.At hsPtr) ⋆
                Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆ R_open) m2 ∧
              bsslOpenOutcome c rdKeys (UInt64.ofBitVec hs1.read_aead.seq)
                (b0 :: b1 :: b2 :: b3 :: b4 :: rest) = .err al ∧
              SpecFrameBind ro (bsslTls13FailEmitSpec ro)
                (hsPtr, BitVec.ofNat 32 al.toNat, outPtr, outLenPtr, 0#8, ()) m2 Q X) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_recv_record_body
      (hsPtr, recPtr, recLen, outPtr, outLenPtr, ()) m Q X := by
  have hNotLt5 : ¬ (recLen < 5#64) := by rw [BitVec.lt_def, BitVec.toNat_ofNat]; omega
  unfold Func.wpRoInd bssl_tls13_client_recv_record_body; sym => ro_nogrp; ftactic =>
  rename_i m1 hm1
  have hm1' : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 := by framecalc
  clear hm1
  refine wpRoInd_join (ts := []) (fun () _ => False) ?_ (fun _ _ h => False.elim h)
  intro _ _; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i32]) (fun (vAp, ()) m_ => vAp = 0#32 ∧ m1 = m_)
    (fun _ _ => by
      simp only [not_or] at hNotAllow; rcases hNotAllow with ⟨h0, h2⟩
      sym => fsteps; tactic => exact ⟨rfl, rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  rcases hSpec m1 hm1' with ⟨hRecRdDisj, hAfterEns⟩
  let recBs := b0 :: b1 :: b2 :: b3 :: b4 :: rest
  let recBody := b3.toNat * 256 + b4.toNat
  have hRecRd1 : BytesReadable ro m1 recPtr recBs :=
    bytesReadableDisj_to_bytesReadable ro (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64) R0 m1
      recPtr recBs (by fperm hm1') hRecRdDisj
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := []) (fun () _ => False) ?_ (fun _ _ h => False.elim h)
  intro _ _; sym => ro_nogrp; ftactic =>
  refine wpRoInd_cw_read_u16_rec3 hRead16 hRecRd1 (by rw [hRecL]; omega)
    (by rw [hRecL]; exact recLen.isLt) (by simp [Arg.val]) fun vBody hBodyNat => ?_
  have hBodyEqV : vBody.toNat = recBody := by rw [hBodyNat]; rfl
  have hBodyLt : vBody.toNat < 65536 := vBody.isLt
  have h5Body : 5#64 + vBody.setWidth 64 = recLen := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, bv_zext_toNat (by decide : 16 ≤ 64),
      Nat.mod_eq_of_lt (by decide : 5 < 2 ^ 64), Nat.mod_eq_of_lt (by omega), hBodyEqV]
    exact hBodyEq)
  have hLd0 := bytesReadable_load_byte0 ro m1 recPtr recBs (by simp [recBs])
    (by rw [hRecL]; exact recLen.isLt) hRecRd1
  dsimp only [recBs, List.getElem_cons_zero] at hLd0
  have hb0Ne20' : BitVec.setWidth 32 b0.toBitVec ≠ 20#32 := uint8_ne_zext32 hb0Ne20 (by decide)
  obtain ⟨mRest1, hRest1, hm1Pin⟩ : ∃ mRest1 : Mem 64,
      (cell64 outLenPtr 0#64 ⋆ R0) mRest1 ∧ (Eq (hs.At hsPtr) ⋆ Eq mRest1) m1 := by
    obtain ⟨mH, mR, hu, hd, hH, hR⟩ := sep_iff.mp (by fperm hm1' :
      (Eq (hs.At hsPtr) ⋆ (cell64 outLenPtr 0#64 ⋆ R0)) m1)
    exact ⟨mR, hR, sep_iff.mpr ⟨mH, mR, hu, hd, hH, rfl⟩⟩
  sym => ro_nostack; ftactic =>
  refine FC.Head.head_wpRoInd_load (by simp [Arg.val, BitVec.add_zero]) hLd0 ?_
  sym => ro_nostack; ftactic =>
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, ⟨2, rfl⟩, by decide⟩
    fun pBuf bsBuf _ hBsBufL hRoBuf mB hAllBuf doneB hDoneB => ?_
  have hmB : (Eq (hs.At hsPtr) ⋆ Eq mRest1 ⋆ bytes pBuf bsBuf) mB := by
    obtain ⟨_, mS, hu, hd, rfl, hS⟩ := sep_iff.mp hAllBuf
    fperm (sep_iff.mpr ⟨m1, mS, hu, hd, hm1Pin, hS⟩)
  clear hm1'; sym => ro_nostack; ftactic =>
  rename_i mB0 _ hmB0
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, ⟨2, rfl⟩, by decide⟩
    fun pCap bsCap _ hBsCapL hRoCap mC hAllCap doneC hDoneC => ?_
  have hmC : (Eq (hs.At hsPtr) ⋆ Eq mRest1 ⋆ cell64 pBuf 0#64 ⋆ bytes pCap bsCap) mC := by
    obtain ⟨_, mS, hu, hd, rfl, hS⟩ := sep_iff.mp hAllCap
    fperm [cell64, cell, bytes] (sep_iff.mpr ⟨mB0, mS, hu, hd, hmB0, hS⟩)
  clear hmB hmB0; sym => ro_nostack; ftactic =>
  rename_i mC0 _ hmC0
  obtain ⟨ptBuf, ptCap, hs1, hEnsEq⟩ : ∃ a b c, ensureHsBufPure hs = (a, b, c) := ⟨_, _, _, rfl⟩
  rw [hEnsEq] at hAfterEns; dsimp only at hAfterEns
  refine wpRoInd_cw_ensure_hs_buf_call hEnsure hEnsEq rfl rfl rfl
    (by fperm [cell64, cell, bytes] hmC0) fun mE hmE => ?_
  clear hmC hmC0
  obtain ⟨m2, mF, hu2, hd2, hm2Pin, hF⟩ := sep_iff.mp (by fperm hmE :
    ((Eq (hs1.At hsPtr) ⋆ Eq mRest1) ⋆ (cell64 pBuf ptBuf ⋆ cell64 pCap ptCap)) mE)
  have hm2 : (Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m2 := by
    obtain ⟨mH, _, huH, hdH, hH, rfl⟩ := sep_iff.mp hm2Pin
    fperm (sep_iff.mpr ⟨mH, mRest1, huH, hdH, hH, hRest1⟩)
  obtain ⟨mF', hRoF, hmEAll', hF'⟩ := recv_frame2_pack hBsBufL hBsCapL hRoBuf hRoCap
    (by fperm (sep_iff.mpr ⟨m2, mF, hu2, hd2, rfl, hF⟩) :
      (Eq m2 ⋆ cell64 pBuf ptBuf ⋆ cell64 pCap ptCap) mE)
  have hExit2 : ∀ (rv : BitVec 32) (m' mX : Mem 64), (Eq m' ⋆ Eq mF') mX → Q (rv, ()) m' →
      doneC (rv, ()) mX := fun rv m' mX hmX hq => by
    obtain ⟨mA, hRC, hRB⟩ := recv_exit_frame2 hF' hmX
    refine hDoneC (rv, ()) mX ⟨mA, hRC, ?_⟩
    sym => fsteps; tactic => exact ⟨m', hRB, hq⟩
  have hEncSpec := hAfterEns m2 hm2
  have hBody8Nat : (vBody.setWidth 64 + 8#64).toNat = recBody + 8 := by
    rw [BitVec.toNat_add, bv_zext_toNat (by decide : 16 ≤ 64), BitVec.toNat_ofNat, hBodyEqV,
      Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64, i64]) (fun _ _ => False) ?_ (fun _ _ h => False.elim h)
  intro _ _; sym => ro_nogrp; ftactic =>
  by_cases hCapBad : ptBuf = 0#64 ∨ ptCap.toNat < recBody + 8
  · rw [ite_eq_left hCapBad] at hEncSpec
    refine wpRoInd_join (ts := []) (fun () m_ => mE = m_) ?_ ?_
    · intro _ _
      rcases hCapBad with rfl | hLtCap
      · sym => fsteps; tactic => rfl
      · have hLtBv : ptCap < vBody.setWidth 64 + 8#64 := by
          rw [BitVec.lt_def, hBody8Nat]; exact hLtCap
        by_cases hPt0 : ptBuf = 0#64
        · subst hPt0; sym => fsteps; tactic => rfl
        · sym => fsteps; tactic => rfl
    · rintro ⟨⟩ _ rfl
      sym => fsteps; ftactic =>
      refine FC.Head.head_wpRoInd_call (as := [i64, i32, i64, i64, i8]) (bs := [i32])
        (vs := (hsPtr, 22#32, outPtr, outLenPtr, 0#8, ())) (by simp [vals, Arg.val])
        (hFailEmit _ mE _ _ ?_)
      refine hEncSpec mF' mE _ _ hRoF hmEAll' ?_
      rintro ⟨rv, ⟨⟩⟩ m' mX hmX hq
      exact FC.Head.head_wpRoInd_jump rfl (by simp [vals, Arg.val]) (hExit2 rv m' mX hmX hq)
  · rw [ite_eq_right hCapBad] at hEncSpec
    simp only [not_or, Nat.not_lt] at hCapBad; rcases hCapBad with ⟨hPtNN, hCapGe⟩
    have hNotLtCap : ¬ (ptCap < vBody.setWidth 64 + 8#64) := by
      rw [BitVec.lt_def, hBody8Nat]; omega
    refine wpRoInd_join (ts := []) (fun () _ => False) ?_ (fun _ _ h => False.elim h)
    intro _ _; sym => ro_nostack; ftactic =>
    refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
      fun pT bsT _ hBsTL hRoT mT hAllT doneT hDoneT => ?_
    have hmT : (Eq m2 ⋆ cell64 pBuf ptBuf ⋆ cell64 pCap ptCap ⋆ bytes pT bsT) mT := by
      obtain ⟨_, mS, hu, hd, rfl, hS⟩ := sep_iff.mp hAllT
      have hmE2 : (Eq m2 ⋆ cell64 pBuf ptBuf ⋆ cell64 pCap ptCap) mE := by
        obtain ⟨_, _, hu', hd', rfl, rfl⟩ := sep_iff.mp hmEAll'
        fperm (sep_iff.mpr ⟨m2, mF', hu', hd', rfl, hF'⟩)
      fperm (sep_iff.mpr ⟨mE, mS, hu, hd, hmE2, hS⟩)
    clear hmE; sym => ro_nostack; ftactic =>
    rename_i mT0 _ hmT0
    have hmT0m2 : (Eq m2 ⋆ cell64 pBuf ptBuf ⋆ cell64 pCap ptCap ⋆ cell (t := i8) pT 0#8) mT0 := by
      fperm [cell64, cell, bytes] hmT0
    refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, ⟨2, rfl⟩, by decide⟩
      fun pD bsD _ hBsDL hRoD mD hAllD doneD hDoneD => ?_
    have hmD : (Eq m2 ⋆ cell64 pBuf ptBuf ⋆ cell64 pCap ptCap ⋆
        cell (t := i8) pT 0#8 ⋆ bytes pD bsD) mD := by
      obtain ⟨_, mS, hu, hd, rfl, hS⟩ := sep_iff.mp hAllD
      fperm [cell64, cell, bytes] (sep_iff.mpr ⟨mT0, mS, hu, hd, hmT0, hS⟩)
    clear hmT hmT0; sym => ro_nostack; ftactic =>
    rename_i mD0 _ hmD0
    have hmD0' : (Eq m2 ⋆ Eq mF' ⋆ cell (t := i8) pT 0#8 ⋆ cell64 pD 0#64) mD0 := by
      obtain ⟨mRest, mF1, hu, hd, hRest, hF1⟩ := sep_iff.mp (by fperm [cell64, cell, bytes] hmD0 :
        ((Eq m2 ⋆ cell (t := i8) pT 0#8 ⋆ cell64 pD 0#64) ⋆
          (cell64 pBuf ptBuf ⋆ cell64 pCap ptCap)) mD0)
      have hEqF : mF1 = mF' := recv_eq_frame2 hF1 hF'
      subst hEqF
      fperm (sep_iff.mpr ⟨mRest, mF1, hu, hd, hRest, rfl⟩)
    have hExit4 : ∀ (rv : BitVec 32) (m' mX : Mem 64),
        (Eq m' ⋆ Eq mF' ⋆ cell (t := i8) pT 0#8 ⋆ cell64 pD 0#64) mX → Q (rv, ()) m' →
        doneD (1000#32, 0#64, 0#64, rv, ()) mX := fun rv m' mX hmX hq => by
      obtain ⟨m1a, hRD, m2a, hRT, m3a, hRC, hRB⟩ := recv_exit_frame4_u8_cell64 hF' hmX
      refine hDoneD (1000#32, 0#64, 0#64, rv, ()) mX ⟨m1a, hRD, ?_⟩
      sym => fsteps; tactic =>
        refine ⟨m2a, hRT, ?_⟩
        sym => fsteps; tactic =>
          refine ⟨m3a, hRC, ?_⟩
          sym => fsteps; tactic => exact ⟨m', hRB, hq⟩
    obtain ⟨mF4, hRoF4, hmD0F4, hF4⟩ := recv_frame4_pack hBsTL hBsDL hRoF hRoT hRoD hmD0'
    have hRecRdD0 : BytesReadable ro mD0 recPtr recBs :=
      recv_rec_rd_lift hm1Pin hm2Pin hmD0F4 hRoF4
        ⟨Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mF4, by
          obtain ⟨_, _, hu', hd', rfl, rfl⟩ := sep_iff.mp hmD0F4
          fperm (sep_iff.mpr ⟨m2, mF4, hu', hd', hm2, rfl⟩)⟩ hRecRdDisj
    have hHs2D0 : (Eq (hs1.At hsPtr) ⋆ (cell64 outLenPtr 0#64 ⋆ R0 ⋆ Eq mF4)) mD0 := by
      obtain ⟨_, _, hu', hd', rfl, rfl⟩ := sep_iff.mp hmD0F4
      fperm (sep_iff.mpr ⟨m2, mF4, hu', hd', hm2, rfl⟩)
    refine FC.Head.head_wpRoInd_call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (vs := (hsPtr + 296#64, recPtr, recLen, ptBuf, pD, pT, ()))
      (by simp [vals, Arg.val, BitVec.add_zero, bv64_signExtend_zero])
      (hOpen _ mD0 _ _ ?_)
    unfold bsslTlsOpenRecordSpec; dsimp only
    rw [ite_eq_right (by intro h; exact h.elim (by omega) hRecNN)]
    refine ⟨recBs, hRecL, hRecRdD0, ?_⟩
    dsimp only [recBs]; rw [ite_eq_right (by intro h; exact h hBodyEq)]
    by_cases hBadVer : b1 ≠ 0x03 ∨ b2 ≠ 0x03
    · rw [ite_eq_left hBadVer] at hEncSpec ⊢
      sym => fsteps; ftactic =>
      exact recv_enc_err_emit_wp hFailEmit hBsTL hBsDL hF' hRoF hRoT hRoD hmD0'
        rfl (by decide) rfl rfl rfl hEncSpec
        (fun rv m' mX hmX hq =>
          FC.Head.head_wpRoInd_jump rfl (by simp [vals, Arg.val]) (hExit4 rv m' mX hmX hq))
    · rw [ite_eq_right hBadVer] at hEncSpec ⊢
      by_cases hOverEnc : bsslMaxEncryptedLen < recBody
      · rw [ite_eq_left hOverEnc] at hEncSpec ⊢
        sym => fsteps; ftactic =>
        exact recv_enc_err_emit_wp hFailEmit hBsTL hBsDL hF' hRoF hRoT hRoD hmD0'
          rfl (by decide) rfl rfl rfl hEncSpec
          (fun rv m' mX hmX hq =>
            FC.Head.head_wpRoInd_jump rfl (by simp [vals, Arg.val]) (hExit4 rv m' mX hmX hq))
      · rw [ite_eq_right hOverEnc] at hEncSpec ⊢
        by_cases hNullOpen : hsPtr + 296#64 = 0#64 ∨ ptBuf = 0#64 ∨ pD = 0#64 ∨ pT = 0#64
        · rw [ite_eq_left hNullOpen]
          have hMust80 : hsPtr + 296#64 = 0#64 ∨ hs1.read_aead.ctx.aead = 0#64 ∨
              hs1.read_aead.seq + 1#64 = 0#64 := by
            by_cases h80 : hsPtr + 296#64 = 0#64 ∨ hs1.read_aead.ctx.aead = 0#64 ∨
                hs1.read_aead.seq + 1#64 = 0#64
            · exact h80
            · rw [ite_eq_right h80] at hEncSpec
              have hNRB : tlsBothNullReserved ro mE :=
                wire_nullReserved_of_sep_eq_l hEncSpec.1 hmEAll'
              have hPTNN : pT ≠ 0#64 := wire_stackalloc_ptr_ne_zero (by omega) hNRB hRoT hAllT
              have hNRT0 : tlsBothNullReserved ro mT0 :=
                wire_nullReserved_of_sep_eq_l hEncSpec.1 (by fperm hmT0m2 : (Eq m2 ⋆ _) mT0)
              have hPDNN : pD ≠ 0#64 := wire_stackalloc_ptr_ne_zero (by omega) hNRT0 hRoD hAllD
              rcases hNullOpen with h | h | h | h
              · exact Or.inl h
              · exact absurd h hPtNN
              · exact absurd h hPDNN
              · exact absurd h hPTNN
          rw [ite_eq_left hMust80] at hEncSpec
          sym => fsteps; ftactic =>
          exact recv_enc_err_emit_wp hFailEmit hBsTL hBsDL hF' hRoF hRoT hRoD hmD0'
            rfl (by decide) rfl rfl rfl hEncSpec
            (fun rv m' mX hmX hq =>
              FC.Head.head_wpRoInd_jump rfl (by simp [vals, Arg.val]) (hExit4 rv m' mX hmX hq))
        · rw [ite_eq_right hNullOpen]
          have hRdFocus := hs_sub_focus hsPtr hs1 296 608 hs1.read_aead.toBytes
            (cell64 outLenPtr 0#64 ⋆ R0 ⋆ Eq mF4) mD0 (by decide)
            (SSL_HANDSHAKE.slice_read_aead hs1) hHs2D0
          refine ⟨hs1.read_aead, _, hRdFocus, ?_⟩
          by_cases hAeadBad : hs1.read_aead.ctx.aead = 0#64 ∨ hs1.read_aead.seq + 1#64 = 0#64
          · rw [ite_eq_left hAeadBad]
            rw [ite_eq_left (Or.inr hAeadBad)] at hEncSpec
            sym => fsteps; ftactic =>
            exact recv_enc_err_emit_wp hFailEmit hBsTL hBsDL hF' hRoF hRoT hRoD hmD0'
              rfl (by decide) rfl rfl rfl hEncSpec
              (fun rv m' mX hmX hq =>
                FC.Head.head_wpRoInd_jump rfl (by simp [vals, Arg.val]) (hExit4 rv m' mX hmX hq))
          · rw [ite_eq_right hAeadBad]
            rw [ite_eq_right (by intro h; rcases h with h | h
                                 · exact hNullOpen (Or.inl h)
                                 · exact hAeadBad h)] at hEncSpec
            rcases hEncSpec with ⟨_, hEncSpec⟩
            by_cases hLt16 : recBody < 16
            · rw [ite_eq_left hLt16] at hEncSpec ⊢
              sym => fsteps; ftactic =>
              exact recv_enc_err_emit_wp hFailEmit hBsTL hBsDL hF' hRoF hRoT hRoD hmD0'
                rfl (by decide) rfl rfl rfl hEncSpec
                (fun rv m' mX hmX hq =>
                  FC.Head.head_wpRoInd_jump rfl (by simp [vals, Arg.val]) (hExit4 rv m' mX hmX hq))
            · rw [ite_eq_right hLt16] at hEncSpec ⊢
              rcases hEncSpec with ⟨c, rdKeys, R_open, al, hAeadInv, hD2, hVt, hmOpen, hOut, hFe⟩
              have hDD0 : mD0.inter ro.mem = ∅ := by
                obtain ⟨_, _, hu', _, rfl, rfl⟩ := sep_iff.mp hmD0F4
                rw [← hu', wire_union_inter_empty_iff]; exact ⟨hD2, hRoF4⟩
              have hmOpenD0 : (Eq (hs1.read_aead.At (hsPtr + 296#64)) ⋆
                  Eq (recBs.At recPtr) ⋆
                  (Eq ((hs1.toBytes.drop 904).At (hsPtr + 296#64 + 608#64)) ⋆
                    Eq ((hs1.toBytes.take 296).At hsPtr) ⋆ R_open ⋆ Eq mF4)) mD0 := by
                obtain ⟨_, _, hu', hd', rfl, rfl⟩ := sep_iff.mp hmD0F4
                have h1 : (Eq (hs1.At hsPtr) ⋆ (Eq (recBs.At recPtr) ⋆ R_open ⋆ Eq mF4)) mD0 := by
                  fperm (sep_iff.mpr ⟨m2, mF4, hu', hd', hmOpen, rfl⟩)
                have h2 := hs_sub_focus hsPtr hs1 296 608 hs1.read_aead.toBytes
                  (Eq (recBs.At recPtr) ⋆ R_open ⋆ Eq mF4) mD0 (by decide)
                  (SSL_HANDSHAKE.slice_read_aead hs1) h1
                fperm h2
              refine ⟨c, rdKeys, _, hAeadInv, hDD0, hVt, hmOpenD0, ?_⟩
              rw [hOut]; dsimp only
              have hNegToInt : (-BitVec.setWidth 64 (BitVec.ofNat 32 al.toNat)).toInt < 0 :=
                bv64_neg_u8_toInt_neg (bsslOpenOutcome_err_pos hOut)
              have hNegSlt0 : (-BitVec.setWidth 64 (BitVec.ofNat 32 al.toNat)).slt 0#64 = true := by
                rw [BitVec.slt, BitVec.toInt_zero, decide_eq_true_eq]; exact hNegToInt
              sym => fsteps; ftactic =>
              refine FC.Head.head_wpRoInd_call (as := [i64, i32, i64, i64, i8]) (bs := [i32])
                (vs := (hsPtr, BitVec.ofNat 32 al.toNat, outPtr, outLenPtr, 0#8, ()))
                ?_ (hFailEmit _ mD0 _ _ ?_)
              · simp [vals, Arg.val]
              · refine hFe mF4 mD0 _ _ hRoF4 hmD0F4 ?_
                rintro ⟨rv, ⟨⟩⟩ m' mX hmX hq
                have hmX4 : (Eq m' ⋆ Eq mF' ⋆ cell (t := i8) pT 0#8 ⋆ cell64 pD 0#64) mX := by
                  obtain ⟨_, _, hu, hd, rfl, rfl⟩ := sep_iff.mp hmX
                  fperm (sep_iff.mpr ⟨m', mF4, hu, hd, rfl, hF4⟩)
                exact FC.Head.head_wpRoInd_jump rfl (by simp [vals, Arg.val])
                  (hExit4 rv m' mX hmX4 hq)

/-! ## 3. Encrypted Alert & Unexpected-Ctype Branches (`recv_record_enc_ctrl_wp`) -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
public theorem recv_record_enc_ctrl_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hRead16 : Γ.Has "cw_read_u16" (cwReadU16Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hCwFail : Γ.Has "cw_fail" (cwFailSpec ro))
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hProcAlert : Γ.Has "bssl_tls13_process_alert" (bsslTls13ProcessAlertSpec ro))
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hEnsure : Γ.Has "cw_ensure_hs_buf" cwEnsureHsBufSpec)
    {hsPtr recPtr recLen outPtr outLenPtr : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {hs : SSL_HANDSHAKE} {R0 : Mem 64 → Prop}
    {b0 b1 b2 b3 b4 : UInt8} {rest : List UInt8}
    (hm0 : (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m)
    (hDead0 : hs.dead = 0#8) (hStNe255 : hs.state ≠ 255#32)
    (hNotAllow : ¬ (hs.state = 0#32 ∨ hs.state = 2#32))
    (hRecNN : recPtr ≠ 0#64) (hGe5 : 5 ≤ recLen.toNat)
    (hRecL : (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length = recLen.toNat)
    (hBodyEq : 5 + (b3.toNat * 256 + b4.toNat) = recLen.toNat)
    (hb0Ne20 : b0 ≠ ssl3RtChangeCipherSpec)
    (hb1Eq : b1 = 0x03) (hb2Eq : b2 = 0x03)
    (hNotOver : ¬ (bsslMaxEncryptedLen < b3.toNat * 256 + b4.toNat))
    (hGe16 : 16 ≤ b3.toNat * 256 + b4.toNat)
    (hSpec : ∀ m1, (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 →
      BytesReadableDisj ro R0 m1 recPtr (b0 :: b1 :: b2 :: b3 :: b4 :: rest) ∧
      let recBody := b3.toNat * 256 + b4.toNat
      let (ptBuf, ptCap, hs1) := ensureHsBufPure hs
      ptBuf ≠ 0#64 ∧ recBody + 8 ≤ ptCap.toNat ∧
      hsPtr + 296#64 ≠ 0#64 ∧ hs1.read_aead.ctx.aead ≠ 0#64 ∧ hs1.read_aead.seq + 1#64 ≠ 0#64 ∧
      ∀ m2, (Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m2 →
        tlsBothNullReserved ro m2 ∧
        ∃ (c : Tls13Cipher) (rdKeys : Tls13TrafficKeys) (R_open R_pt : Mem 64 → Prop)
          (content : List UInt8) (ctype : UInt8),
          SslAeadCtxInv ro hs1.read_aead c rdKeys (UInt64.ofBitVec hs1.read_aead.seq) ∧
          m2.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro hs1.read_aead.ctx.aead ∧
          (Eq (hs1.At hsPtr) ⋆
            Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆ R_open) m2 ∧
          bsslOpenOutcome c rdKeys (UInt64.ofBitVec hs1.read_aead.seq)
            (b0 :: b1 :: b2 :: b3 :: b4 :: rest) = .ok content ctype ∧
          ctype ≠ ssl3RtHandshake ∧
          (Eq (hs1.At hsPtr) ⋆ region ptBuf content.length ⋆ cell64 outLenPtr 0#64 ⋆ R_pt) m2 ∧
          let hsSeq := hs1.set_read_aead (hs1.read_aead.set_seq (hs1.read_aead.seq + 1#64))
          if ctype = ssl3RtAlert then
            ∀ m3,
              (Eq (hsSeq.At hsPtr) ⋆ Eq (content.At ptBuf) ⋆ cell64 outLenPtr 0#64 ⋆ R_pt) m3 →
              SpecFrameBind ro (bsslTls13ProcessAlertSpec ro)
                (hsPtr, ptBuf, BitVec.ofNat 64 content.length, outPtr, outLenPtr, 0#8, ()) m3
                (fun (arc, ()) m4 =>
                  ∃ Rz : Mem 64 → Prop, (region ptBuf content.length ⋆ Rz) m4 ∧
                    ∀ m5, (Eq ((List.replicate content.length 0).At ptBuf) ⋆ Rz) m5 →
                      if arc = 0#32 then SpecFrameBind ro (cwFailSpec ro) (hsPtr, 10#32, ()) m5 Q X
                      else Q (arc, ()) m5) X
          else
            ∀ m3,
              (Eq (hsSeq.At hsPtr) ⋆ Eq ((List.replicate content.length 0).At ptBuf) ⋆
                cell64 outLenPtr 0#64 ⋆ R_pt) m3 →
              SpecFrameBind ro (bsslTls13FailEmitSpec ro)
                (hsPtr, 10#32, outPtr, outLenPtr, 0#8, ()) m3 Q X) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_recv_record_body
      (hsPtr, recPtr, recLen, outPtr, outLenPtr, ()) m Q X := by
  have hNotLt5 : ¬ (recLen < 5#64) := by rw [BitVec.lt_def, BitVec.toNat_ofNat]; omega
  unfold Func.wpRoInd bssl_tls13_client_recv_record_body; sym => ro_nogrp; ftactic =>
  rename_i m1 hm1
  have hm1' : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 := by framecalc
  clear hm1
  refine wpRoInd_join (ts := []) (fun () _ => False) ?_ (fun _ _ h => False.elim h)
  intro _ _; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i32]) (fun (vAp, ()) m_ => vAp = 0#32 ∧ m1 = m_)
    (fun _ _ => by
      simp only [not_or] at hNotAllow; rcases hNotAllow with ⟨h0, h2⟩
      sym => fsteps; tactic => exact ⟨rfl, rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  rcases hSpec m1 hm1' with ⟨hRecRdDisj, hAfterEns⟩
  let recBs := b0 :: b1 :: b2 :: b3 :: b4 :: rest
  let recBody := b3.toNat * 256 + b4.toNat
  have hRecRd1 : BytesReadable ro m1 recPtr recBs :=
    bytesReadableDisj_to_bytesReadable ro (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64) R0 m1
      recPtr recBs (by fperm hm1') hRecRdDisj
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := []) (fun () _ => False) ?_ (fun _ _ h => False.elim h)
  intro _ _; sym => ro_nogrp; ftactic =>
  refine wpRoInd_cw_read_u16_rec3 hRead16 hRecRd1 (by rw [hRecL]; omega)
    (by rw [hRecL]; exact recLen.isLt) (by simp [Arg.val]) fun vBody hBodyNat => ?_
  have hBodyEqV : vBody.toNat = recBody := by rw [hBodyNat]; rfl
  have hBodyLt : vBody.toNat < 65536 := vBody.isLt
  have h5Body : 5#64 + vBody.setWidth 64 = recLen := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, bv_zext_toNat (by decide : 16 ≤ 64),
      Nat.mod_eq_of_lt (by decide : 5 < 2 ^ 64), Nat.mod_eq_of_lt (by omega), hBodyEqV]
    exact hBodyEq)
  have hLd0 := bytesReadable_load_byte0 ro m1 recPtr recBs (by simp [recBs])
    (by rw [hRecL]; exact recLen.isLt) hRecRd1
  dsimp only [recBs, List.getElem_cons_zero] at hLd0
  have hb0Ne20' : BitVec.setWidth 32 b0.toBitVec ≠ 20#32 := uint8_ne_zext32 hb0Ne20 (by decide)
  obtain ⟨mRest1, hRest1, hm1Pin⟩ : ∃ mRest1 : Mem 64,
      (cell64 outLenPtr 0#64 ⋆ R0) mRest1 ∧ (Eq (hs.At hsPtr) ⋆ Eq mRest1) m1 := by
    obtain ⟨mH, mR, hu, hd, hH, hR⟩ := sep_iff.mp (by fperm hm1' :
      (Eq (hs.At hsPtr) ⋆ (cell64 outLenPtr 0#64 ⋆ R0)) m1)
    exact ⟨mR, hR, sep_iff.mpr ⟨mH, mR, hu, hd, hH, rfl⟩⟩
  sym => ro_nostack; ftactic =>
  refine FC.Head.head_wpRoInd_load (by simp [Arg.val, BitVec.add_zero]) hLd0 ?_
  sym => ro_nostack; ftactic =>
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, ⟨2, rfl⟩, by decide⟩
    fun pBuf bsBuf _ hBsBufL hRoBuf mB hAllBuf doneB hDoneB => ?_
  have hmB : (Eq (hs.At hsPtr) ⋆ Eq mRest1 ⋆ bytes pBuf bsBuf) mB := by
    obtain ⟨_, mS, hu, hd, rfl, hS⟩ := sep_iff.mp hAllBuf
    fperm (sep_iff.mpr ⟨m1, mS, hu, hd, hm1Pin, hS⟩)
  clear hm1'; sym => ro_nostack; ftactic =>
  rename_i mB0 _ hmB0
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, ⟨2, rfl⟩, by decide⟩
    fun pCap bsCap _ hBsCapL hRoCap mC hAllCap doneC hDoneC => ?_
  have hmC : (Eq (hs.At hsPtr) ⋆ Eq mRest1 ⋆ cell64 pBuf 0#64 ⋆ bytes pCap bsCap) mC := by
    obtain ⟨_, mS, hu, hd, rfl, hS⟩ := sep_iff.mp hAllCap
    fperm [cell64, cell, bytes] (sep_iff.mpr ⟨mB0, mS, hu, hd, hmB0, hS⟩)
  clear hmB hmB0; sym => ro_nostack; ftactic =>
  rename_i mC0 _ hmC0
  obtain ⟨ptBuf, ptCap, hs1, hEnsEq⟩ : ∃ a b c, ensureHsBufPure hs = (a, b, c) := ⟨_, _, _, rfl⟩
  rw [hEnsEq] at hAfterEns; dsimp only at hAfterEns
  rcases hAfterEns with ⟨hPtNN, hCapGe, hRd296NN, hAeadNN, hSeqOk, hAfterEns⟩
  refine wpRoInd_cw_ensure_hs_buf_call hEnsure hEnsEq rfl rfl rfl
    (by fperm [cell64, cell, bytes] hmC0) fun mE hmE => ?_
  clear hmC hmC0
  obtain ⟨m2, mF, hu2, hd2, hm2Pin, hF⟩ := sep_iff.mp (by fperm hmE :
    ((Eq (hs1.At hsPtr) ⋆ Eq mRest1) ⋆ (cell64 pBuf ptBuf ⋆ cell64 pCap ptCap)) mE)
  have hm2 : (Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m2 := by
    obtain ⟨mH, _, huH, hdH, hH, rfl⟩ := sep_iff.mp hm2Pin
    fperm (sep_iff.mpr ⟨mH, mRest1, huH, hdH, hH, hRest1⟩)
  obtain ⟨mF', hRoF, hmEAll', hF'⟩ := recv_frame2_pack hBsBufL hBsCapL hRoBuf hRoCap
    (by fperm (sep_iff.mpr ⟨m2, mF, hu2, hd2, rfl, hF⟩) :
      (Eq m2 ⋆ cell64 pBuf ptBuf ⋆ cell64 pCap ptCap) mE)
  rcases hAfterEns m2 hm2 with ⟨hNR2, c, rdKeys, R_open, R_pt, content, ctype,
    hAeadInv, hD2, hVt, hmOpen, hOut, hCtNe22, hmPt2, hCtype⟩
  have hNotLtCap : ¬ (ptCap < vBody.setWidth 64 + 8#64) := by
    rw [BitVec.lt_def, BitVec.toNat_add, bv_zext_toNat (by decide : 16 ≤ 64), BitVec.toNat_ofNat,
      hBodyEqV, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64, i64]) (fun _ _ => False) ?_ (fun _ _ h => False.elim h)
  intro _ _; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := []) (fun () _ => False) ?_ (fun _ _ h => False.elim h)
  intro _ _; sym => ro_nostack; ftactic =>
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
    fun pT bsT _ hBsTL hRoT mT hAllT doneT hDoneT => ?_
  have hmT : (Eq m2 ⋆ cell64 pBuf ptBuf ⋆ cell64 pCap ptCap ⋆ bytes pT bsT) mT := by
    obtain ⟨_, mS, hu, hd, rfl, hS⟩ := sep_iff.mp hAllT
    have hmE2 : (Eq m2 ⋆ cell64 pBuf ptBuf ⋆ cell64 pCap ptCap) mE := by
      obtain ⟨_, _, hu', hd', rfl, rfl⟩ := sep_iff.mp hmEAll'
      fperm (sep_iff.mpr ⟨m2, mF', hu', hd', rfl, hF'⟩)
    fperm (sep_iff.mpr ⟨mE, mS, hu, hd, hmE2, hS⟩)
  clear hmE; sym => ro_nostack; ftactic =>
  rename_i mT0 _ hmT0
  have hNRT0 : tlsBothNullReserved ro mT0 :=
    wire_nullReserved_of_sep_eq_l hNR2 (by fperm hmT0 : (Eq m2 ⋆ _) mT0)
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, ⟨2, rfl⟩, by decide⟩
    fun pD bsD _ hBsDL hRoD mD hAllD doneD hDoneD => ?_
  have hmD : (Eq m2 ⋆ cell64 pBuf ptBuf ⋆ cell64 pCap ptCap ⋆
      cell (t := i8) pT 0#8 ⋆ bytes pD bsD) mD := by
    obtain ⟨_, mS, hu, hd, rfl, hS⟩ := sep_iff.mp hAllD
    fperm [cell64, cell, bytes] (sep_iff.mpr ⟨mT0, mS, hu, hd, hmT0, hS⟩)
  clear hmT hmT0; sym => ro_nostack; ftactic =>
  rename_i mD0 _ hmD0
  have hmD0' : (Eq m2 ⋆ Eq mF' ⋆ cell (t := i8) pT 0#8 ⋆ cell64 pD 0#64) mD0 := by
    obtain ⟨mRest, mF1, hu, hd, hRest, hF1⟩ := sep_iff.mp (by fperm [cell64, cell, bytes] hmD0 :
      ((Eq m2 ⋆ cell (t := i8) pT 0#8 ⋆ cell64 pD 0#64) ⋆
        (cell64 pBuf ptBuf ⋆ cell64 pCap ptCap)) mD0)
    have hEqF : mF1 = mF' := recv_eq_frame2 hF1 hF'
    subst hEqF
    fperm (sep_iff.mpr ⟨mRest, mF1, hu, hd, hRest, rfl⟩)
  obtain ⟨mF4, hRoF4, hmD0F4, hF4⟩ := recv_frame4_pack hBsTL hBsDL hRoF hRoT hRoD hmD0'
  have hNRB : tlsBothNullReserved ro mE := wire_nullReserved_of_sep_eq_l hNR2 hmEAll'
  have hPTNN : pT ≠ 0#64 := wire_stackalloc_ptr_ne_zero (by omega) hNRB hRoT hAllT
  have hPDNN : pD ≠ 0#64 := wire_stackalloc_ptr_ne_zero (by omega) hNRT0 hRoD hAllD
  have hRecRdD0 : BytesReadable ro mD0 recPtr recBs :=
    recv_rec_rd_lift hm1Pin hm2Pin hmD0F4 hRoF4
      ⟨Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mF4, by
        obtain ⟨_, _, hu', hd', rfl, rfl⟩ := sep_iff.mp hmD0F4
        fperm (sep_iff.mpr ⟨m2, mF4, hu', hd', hm2, rfl⟩)⟩ hRecRdDisj
  have hDD0 : mD0.inter ro.mem = ∅ := by
    obtain ⟨_, _, hu', _, rfl, rfl⟩ := sep_iff.mp hmD0F4
    rw [← hu', wire_union_inter_empty_iff]; exact ⟨hD2, hRoF4⟩
  have hmOpenD0 : (Eq (hs1.read_aead.At (hsPtr + 296#64)) ⋆ Eq (recBs.At recPtr) ⋆
      (Eq ((hs1.toBytes.drop 904).At (hsPtr + 296#64 + 608#64)) ⋆
        Eq ((hs1.toBytes.take 296).At hsPtr) ⋆ R_open ⋆ Eq mF4)) mD0 := by
    obtain ⟨_, _, hu', hd', rfl, rfl⟩ := sep_iff.mp hmD0F4
    have h1 : (Eq (hs1.At hsPtr) ⋆ (Eq (recBs.At recPtr) ⋆ R_open ⋆ Eq mF4)) mD0 := by
      fperm (sep_iff.mpr ⟨m2, mF4, hu', hd', hmOpen, rfl⟩)
    fperm (hs_sub_focus hsPtr hs1 296 608 hs1.read_aead.toBytes _ mD0 (by decide)
      (SSL_HANDSHAKE.slice_read_aead hs1) h1)
  have hmPtD0 : (Eq (hs1.read_aead.At (hsPtr + 296#64)) ⋆
      region ptBuf content.length ⋆ region pD 8 ⋆ region pT 1 ⋆
      (Eq ((hs1.toBytes.drop 904).At (hsPtr + 296#64 + 608#64)) ⋆
        Eq ((hs1.toBytes.take 296).At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R_pt ⋆ Eq mF')) mD0 := by
    obtain ⟨_, _, hu', hd', rfl, rfl⟩ := sep_iff.mp hmD0F4
    have h1 : (Eq (hs1.At hsPtr) ⋆ (region ptBuf content.length ⋆ cell64 outLenPtr 0#64 ⋆ R_pt ⋆
        Eq mF' ⋆ cell (t := i8) pT 0#8 ⋆ cell64 pD 0#64)) mD0 := by
      fperm (sep_iff.mpr ⟨m2, mF4, hu', hd', hmPt2, hF4⟩)
    have h2 := hs_sub_focus hsPtr hs1 296 608 hs1.read_aead.toBytes _ mD0 (by decide)
      (SSL_HANDSHAKE.slice_read_aead hs1) h1
    have h3 := sep_mono (P := cell (t := i8) pT 0#8) (P' := region pT 1)
      (fun _ hx => ⟨Int.toBytes 1 (0#8 : BitVec 8).toInt, Int.toBytes_length _ _, hx.symm⟩)
      (by fperm h2 : (cell (t := i8) pT 0#8 ⋆ _) mD0)
    have h4 := sep_mono (P := cell64 pD 0#64) (P' := region pD 8)
      (fun _ hx => ⟨Int.toBytes 8 (0#64 : BitVec 64).toInt, Int.toBytes_length _ _, hx.symm⟩)
      (by fperm h3 : (cell64 pD 0#64 ⋆ _) mD0)
    fperm h4
  refine FC.Head.head_wpRoInd_call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
    (vs := (hsPtr + 296#64, recPtr, recLen, ptBuf, pD, pT, ()))
    (by simp [vals, Arg.val, BitVec.add_zero, bv64_signExtend_zero]) (hOpen _ mD0 _ _ ?_)
  unfold bsslTlsOpenRecordSpec; dsimp only
  rw [ite_eq_right (by intro h; exact h.elim (by omega) hRecNN)]
  refine ⟨recBs, hRecL, hRecRdD0, ?_⟩
  dsimp only [recBs]
  rw [ite_eq_right (by intro h; exact h hBodyEq), ite_eq_right (by simp [hb1Eq, hb2Eq]),
    ite_eq_right hNotOver, ite_eq_right (by simp [hRd296NN, hPtNN, hPDNN, hPTNN])]
  refine ⟨hs1.read_aead, _, by fperm hmOpenD0, ?_⟩
  rw [ite_eq_right (by simp [hAeadNN, hSeqOk]), ite_eq_right (by omega)]
  refine ⟨c, rdKeys, _, hAeadInv, hDD0, hVt, hmOpenD0, ?_⟩
  rw [hOut]; refine ⟨_, hmPtD0, fun mO hmO => ?_⟩
  let hsSeq := hs1.set_read_aead (hs1.read_aead.set_seq (hs1.read_aead.seq + 1#64))
  have hmOUnf : (Eq (hsSeq.At hsPtr) ⋆ Eq (content.At ptBuf) ⋆ cell64 outLenPtr 0#64 ⋆ R_pt ⋆
      Eq mF' ⋆ cell (t := i8) pT ctype.toBitVec ⋆
      cell64 pD (BitVec.ofNat 64 content.length)) mO := by
    fperm (hs_sub_unfocus hsPtr hs1 hsSeq 296 608
      (hs1.read_aead.set_seq (hs1.read_aead.seq + 1#64)).toBytes _ mO (by decide)
      (SSL_AEAD_CTX.toBytes_length _) (SSL_HANDSHAKE.set_read_aead_toBytes hs1 _) (by fperm hmO))
  obtain ⟨m3, mF4', hu3, hd3, hm3, hF4'⟩ := sep_iff.mp (by fperm hmOUnf :
    ((Eq (hsSeq.At hsPtr) ⋆ Eq (content.At ptBuf) ⋆ cell64 outLenPtr 0#64 ⋆ R_pt) ⋆
      (Eq mF' ⋆ cell (t := i8) pT ctype.toBitVec ⋆ cell64 pD (BitVec.ofNat 64 content.length))) mO)
  obtain ⟨mF4'', hRoF4', hmOF4, hF4''⟩ := recv_frame4_pack hBsTL hBsDL hRoF hRoT hRoD
    (by fperm (sep_iff.mpr ⟨m3, mF4', hu3, hd3, rfl, hF4'⟩))
  have hExit4 : ∀ (rv : BitVec 32) (m' mX : Mem 64), (Eq m' ⋆ Eq mF4'') mX → Q (rv, ()) m' →
      doneD (1000#32, 0#64, 0#64, rv, ()) mX := fun rv m' mX hmX hq => by
    obtain ⟨_, _, huX, hdX, rfl, rfl⟩ := sep_iff.mp hmX
    obtain ⟨m1a, hRD, m2a, hRT, m3a, hRC, hRB⟩ := recv_exit_frame4_u8_cell64 hF'
      (by fperm (sep_iff.mpr ⟨m', mF4'', huX, hdX, rfl, hF4''⟩))
    refine hDoneD (1000#32, 0#64, 0#64, rv, ()) mX ⟨m1a, hRD, ?_⟩
    sym => fsteps; tactic =>
      refine ⟨m2a, hRT, ?_⟩
      sym => fsteps; tactic =>
        refine ⟨m3a, hRC, ?_⟩
        sym => fsteps; tactic => exact ⟨m', hRB, hq⟩
  have hmOVis : (Eq (hsSeq.At hsPtr) ⋆ Eq (content.At ptBuf) ⋆ cell64 outLenPtr 0#64 ⋆ R_pt ⋆
      cell64 pBuf ptBuf ⋆ cell64 pCap ptCap ⋆ cell (t := i8) pT ctype.toBitVec ⋆
      cell64 pD (BitVec.ofNat 64 content.length)) mO := by
    obtain ⟨mL, _, huL, hdL, hL, rfl⟩ := sep_iff.mp (by fperm hmOUnf :
      ((Eq (hsSeq.At hsPtr) ⋆ Eq (content.At ptBuf) ⋆ cell64 outLenPtr 0#64 ⋆ R_pt ⋆
        cell (t := i8) pT ctype.toBitVec ⋆ cell64 pD (BitVec.ofNat 64 content.length)) ⋆
        Eq mF') mO)
    fperm (sep_iff.mpr ⟨mL, mF', huL, hdL, hL, hF'⟩)
  have hEq4 : mF4' = mF4'' := recv_eq_frame4 hF4' hF4''
  clear hmOUnf hmOF4 hmO hmD0 hmD0' hmD0F4 hm2 hm2Pin hmEAll'
  have hOnePos : (1#64 : BitVec 64).slt (BitVec.signExtend 64 0#32) = false := by decide
  have hContentLt : content.length < 2 ^ 64 := by
    have := wire_bsslOpenOutcome_ok_bounds hOut; omega
  have hLenNat : (BitVec.ofNat 64 content.length).toNat = content.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hContentLt]
  by_cases hCt21 : ctype = ssl3RtAlert
  · subst hCt21; rw [ite_eq_left rfl] at hCtype
    sym => fsteps; ftactic =>
    refine FC.Head.head_wpRoInd_call (as := [i64, i64, i64, i64, i64, i8]) (bs := [i32])
      (vs := (hsPtr, ptBuf, BitVec.ofNat 64 content.length, outPtr, outLenPtr, 0#8, ()))
      (by simp [vals, Arg.val]) (hProcAlert _ mO _ _ ?_)
    have hmOF4_1 : (Eq m3 ⋆ Eq mF4'') mO := by
      rw [← hEq4]; exact sep_iff.mpr ⟨m3, mF4', hu3, hd3, rfl, rfl⟩
    refine (hCtype m3 hm3) mF4'' mO _ _ hRoF4' hmOF4_1 ?_
    rintro ⟨arc, ⟨⟩⟩ m4 m4All hm4All ⟨Rz, hmRz, hAfterZ⟩
    have hm4Vis : (Eq m4 ⋆ cell64 pBuf ptBuf ⋆ cell64 pCap ptCap ⋆
        cell (t := i8) pT ssl3RtAlert.toBitVec ⋆
        cell64 pD (BitVec.ofNat 64 content.length)) m4All := by
      obtain ⟨_, _, hu4, hd4, rfl, rfl⟩ := sep_iff.mp hm4All
      obtain ⟨_, mTD, huF, hdF, rfl, hTD⟩ := sep_iff.mp (by fperm hF4'' :
        (Eq mF' ⋆ (cell (t := i8) pT ssl3RtAlert.toBitVec ⋆
          cell64 pD (BitVec.ofNat 64 content.length))) mF4'')
      have hF4Exp : (cell64 pBuf ptBuf ⋆ cell64 pCap ptCap ⋆
          cell (t := i8) pT ssl3RtAlert.toBitVec ⋆
          cell64 pD (BitVec.ofNat 64 content.length)) mF4'' := by
        fperm (sep_iff.mpr ⟨mF', mTD, huF, hdF, hF', hTD⟩)
      fperm (sep_iff.mpr ⟨m4, mF4'', hu4, hd4, rfl, hF4Exp⟩)
    have hm4Reg : (region ptBuf (BitVec.ofNat 64 content.length).toNat ⋆
        (Rz ⋆ Eq mF4'')) m4All := by
      rw [hLenNat]; obtain ⟨_, _, hu4, hd4, rfl, rfl⟩ := sep_iff.mp hm4All
      fperm (sep_iff.mpr ⟨m4, mF4'', hu4, hd4, hmRz, rfl⟩)
    clear hm4All; sym => fsteps; ftactic =>
    refine FC.Head.head_wpRoInd_call (as := [i64, i64]) (bs := [])
      (vs := (ptBuf, BitVec.ofNat 64 content.length, ())) (by simp [vals, Arg.val])
      (hMemzero _ m4All _ _ ⟨Rz ⋆ Eq mF4'', hm4Reg, fun m5All hm5All => ?_⟩)
    rw [hLenNat] at hm5All
    obtain ⟨m5, _, hu5, hd5, hm5, rfl⟩ := sep_iff.mp (by fperm hm5All :
      ((Eq ((List.replicate content.length 0).At ptBuf) ⋆ Rz) ⋆ Eq mF4'') m5All)
    have hm5F4 : (Eq m5 ⋆ Eq mF4'') m5All := sep_iff.mpr ⟨m5, mF4'', hu5, hd5, rfl, rfl⟩
    have hArc := hAfterZ m5 hm5
    by_cases hArc0 : arc = 0#32
    · subst hArc0; rw [ite_eq_left rfl] at hArc
      sym => fsteps; ftactic =>
      refine FC.Head.head_wpRoInd_call (as := [i64, i32]) (bs := [i32])
        (vs := (hsPtr, 10#32, ())) (by simp [vals, Arg.val]) (hCwFail _ m5All _ _ ?_)
      refine hArc mF4'' m5All _ _ hRoF4' hm5F4 ?_
      rintro ⟨rv, ⟨⟩⟩ m6 m6All hm6All hq
      exact FC.Head.head_wpRoInd_jump rfl (by simp [vals, Arg.val]) (hExit4 rv m6 m6All hm6All hq)
    · rw [ite_eq_right hArc0] at hArc
      sym => fsteps; tactic =>
        obtain ⟨_, _, huX, hdX, rfl, rfl⟩ := sep_iff.mp hm5F4
        obtain ⟨m1a, hRD, m2a, hRT, m3a, hRC, hRB⟩ := recv_exit_frame4_u8_cell64 hF'
          (by fperm (sep_iff.mpr ⟨m5, mF4'', huX, hdX, rfl, hF4''⟩))
        refine ⟨m1a, hRD, ?_⟩
        sym => fsteps; tactic =>
          refine ⟨m2a, hRT, ?_⟩
          sym => fsteps; tactic =>
            refine ⟨m3a, hRC, ?_⟩
            sym => fsteps; tactic => exact ⟨m5, hRB, hArc⟩
  · rw [ite_eq_right hCt21] at hCtype
    have hCtNe21 : BitVec.setWidth 32 ctype.toBitVec ≠ 21#32 := uint8_ne_zext32 hCt21 (by decide)
    have hCtNe22' : BitVec.setWidth 32 ctype.toBitVec ≠ 22#32 := uint8_ne_zext32 hCtNe22 (by decide)
    have hmOReg : (region ptBuf (BitVec.ofNat 64 content.length).toNat ⋆
        (Eq (hsSeq.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R_pt ⋆ Eq mF4'')) mO := by
      rw [hLenNat]
      have hmOF4_2 : (Eq m3 ⋆ Eq mF4'') mO := by
        rw [← hEq4]; exact sep_iff.mpr ⟨m3, mF4', hu3, hd3, rfl, rfl⟩
      obtain ⟨_, _, hu3', hd3', rfl, rfl⟩ := sep_iff.mp hmOF4_2
      have h1 : (Eq (content.At ptBuf) ⋆
          (Eq (hsSeq.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R_pt ⋆ Eq mF4'')) mO := by
        fperm (sep_iff.mpr ⟨m3, mF4'', hu3', hd3', hm3, rfl⟩)
      exact sep_mono (P := Eq (content.At ptBuf)) (P' := region ptBuf content.length)
        (fun _ hx => ⟨content, rfl, hx.symm⟩) h1
    sym => fsteps; ftactic =>
    refine FC.Head.head_wpRoInd_call (as := [i64, i64]) (bs := [])
      (vs := (ptBuf, BitVec.ofNat 64 content.length, ())) (by simp [vals, Arg.val])
      (hMemzero _ mO _ _ ⟨_, hmOReg, fun mZAll hmZAll => ?_⟩)
    rw [hLenNat] at hmZAll
    obtain ⟨m3Z, _, huZ, hdZ, hm3Z, rfl⟩ := sep_iff.mp (by fperm hmZAll :
      ((Eq (hsSeq.At hsPtr) ⋆ Eq ((List.replicate content.length 0).At ptBuf) ⋆
        cell64 outLenPtr 0#64 ⋆ R_pt) ⋆ Eq mF4'') mZAll)
    have hmZF4 : (Eq m3Z ⋆ Eq mF4'') mZAll := sep_iff.mpr ⟨m3Z, mF4'', huZ, hdZ, rfl, rfl⟩
    sym => fsteps; ftactic =>
    refine FC.Head.head_wpRoInd_call (as := [i64, i32, i64, i64, i8]) (bs := [i32])
      (vs := (hsPtr, 10#32, outPtr, outLenPtr, 0#8, ())) (by simp [vals, Arg.val])
      (hFailEmit _ mZAll _ _ ?_)
    refine (hCtype m3Z hm3Z) mF4'' mZAll _ _ hRoF4' hmZF4 ?_
    rintro ⟨rv, ⟨⟩⟩ m' mX hmX hq
    exact FC.Head.head_wpRoInd_jump rfl (by simp [vals, Arg.val]) (hExit4 rv m' mX hmX hq)

/-! ## 4. Encrypted Handshake Branch (`ctype = 22`, `recv_record_enc_hs_wp`) -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
public theorem recv_record_enc_hs_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hRead16 : Γ.Has "cw_read_u16" (cwReadU16Spec ro))
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hEnsure : Γ.Has "cw_ensure_hs_buf" cwEnsureHsBufSpec)
    (hRunMsgs : Γ.Has "cw_run_hs_msgs" (cwRunHsMsgsSpec ro))
    (hBuildCh : Γ.Has "bssl_tls13_build_client_hello_rec" (bsslTls13BuildClientHelloRecSpec ro))
    (hSealFin : Γ.Has "cw_seal_client_fin" (cwSealClientFinSpec ro))
    {hsPtr recPtr recLen outPtr outLenPtr : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {hs : SSL_HANDSHAKE} {R0 : Mem 64 → Prop}
    {b0 b1 b2 b3 b4 : UInt8} {rest : List UInt8}
    (hm0 : (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m)
    (hDead0 : hs.dead = 0#8) (hStNe255 : hs.state ≠ 255#32)
    (hNotAllow : ¬ (hs.state = 0#32 ∨ hs.state = 2#32))
    (hRecNN : recPtr ≠ 0#64) (hGe5 : 5 ≤ recLen.toNat)
    (hRecL : (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length = recLen.toNat)
    (hBodyEq : 5 + (b3.toNat * 256 + b4.toNat) = recLen.toNat)
    (hb0Ne20 : b0 ≠ ssl3RtChangeCipherSpec)
    (hb1Eq : b1 = 0x03) (hb2Eq : b2 = 0x03)
    (hNotOver : ¬ (bsslMaxEncryptedLen < b3.toNat * 256 + b4.toNat))
    (hGe16 : 16 ≤ b3.toNat * 256 + b4.toNat)
    (hSpec : ∀ m1, (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 →
      BytesReadableDisj ro R0 m1 recPtr (b0 :: b1 :: b2 :: b3 :: b4 :: rest) ∧
      let recBody := b3.toNat * 256 + b4.toNat
      let (ptBuf, ptCap, hs1) := ensureHsBufPure hs
      ptBuf ≠ 0#64 ∧ recBody + 8 ≤ ptCap.toNat ∧
      hsPtr + 296#64 ≠ 0#64 ∧ hs1.read_aead.ctx.aead ≠ 0#64 ∧ hs1.read_aead.seq + 1#64 ≠ 0#64 ∧
      ∀ m2, (Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m2 →
        tlsBothNullReserved ro m2 ∧
        ∃ (c : Tls13Cipher) (rdKeys : Tls13TrafficKeys) (R_open R_pt : Mem 64 → Prop)
          (content : List UInt8),
          SslAeadCtxInv ro hs1.read_aead c rdKeys (UInt64.ofBitVec hs1.read_aead.seq) ∧
          m2.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro hs1.read_aead.ctx.aead ∧
          (Eq (hs1.At hsPtr) ⋆
            Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆ R_open) m2 ∧
          bsslOpenOutcome c rdKeys (UInt64.ofBitVec hs1.read_aead.seq)
            (b0 :: b1 :: b2 :: b3 :: b4 :: rest) = .ok content ssl3RtHandshake ∧
          (Eq (hs1.At hsPtr) ⋆ region ptBuf content.length ⋆ cell64 outLenPtr 0#64 ⋆ R_pt) m2 ∧
          let hsSeq := hs1.set_read_aead (hs1.read_aead.set_seq (hs1.read_aead.seq + 1#64))
          let hsClr :=
            ((hsSeq.set_empty_record_count 0#8).set_warning_alert_count 0#8).set_consec_ccs_count
              0#8
          ∀ m3,
            (Eq (hsClr.At hsPtr) ⋆ Eq (content.At ptBuf) ⋆ cell64 outLenPtr 0#64 ⋆ R_pt) m3 →
            SpecFrameBind ro (cwRunHsMsgsSpec ro)
              (hsPtr, ptBuf, BitVec.ofNat 64 content.length, outPtr, outLenPtr, ()) m3
              (fun (mrc, ()) m4 =>
                if mrc ≠ 1#32 then Q (mrc, ()) m4
                else clientRecvPostHsSpec ro hsPtr ptBuf outPtr outLenPtr
                  hs.hrr_received m4 Q X) X) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_recv_record_body
      (hsPtr, recPtr, recLen, outPtr, outLenPtr, ()) m Q X := by
  have hNotLt5 : ¬ (recLen < 5#64) := by rw [BitVec.lt_def, BitVec.toNat_ofNat]; omega
  unfold Func.wpRoInd bssl_tls13_client_recv_record_body; sym => ro_nogrp; ftactic =>
  rename_i m1 hm1
  have hm1' : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 := by framecalc
  clear hm1
  refine wpRoInd_join (ts := []) (fun () _ => False) ?_ (fun _ _ h => False.elim h)
  intro _ _; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i32]) (fun (vAp, ()) m_ => vAp = 0#32 ∧ m1 = m_)
    (fun _ _ => by
      simp only [not_or] at hNotAllow; rcases hNotAllow with ⟨h0, h2⟩
      sym => fsteps; tactic => exact ⟨rfl, rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  rcases hSpec m1 hm1' with ⟨hRecRdDisj, hAfterEns⟩
  let recBs := b0 :: b1 :: b2 :: b3 :: b4 :: rest
  let recBody := b3.toNat * 256 + b4.toNat
  have hRecRd1 : BytesReadable ro m1 recPtr recBs :=
    bytesReadableDisj_to_bytesReadable ro (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64) R0 m1
      recPtr recBs (by fperm hm1') hRecRdDisj
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := []) (fun () _ => False) ?_ (fun _ _ h => False.elim h)
  intro _ _; sym => ro_nogrp; ftactic =>
  refine wpRoInd_cw_read_u16_rec3 hRead16 hRecRd1 (by rw [hRecL]; omega)
    (by rw [hRecL]; exact recLen.isLt) (by simp [Arg.val]) fun vBody hBodyNat => ?_
  have hBodyEqV : vBody.toNat = recBody := by rw [hBodyNat]; rfl
  have hBodyLt : vBody.toNat < 65536 := vBody.isLt
  have h5Body : 5#64 + vBody.setWidth 64 = recLen := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, bv_zext_toNat (by decide : 16 ≤ 64),
      Nat.mod_eq_of_lt (by decide : 5 < 2 ^ 64), Nat.mod_eq_of_lt (by omega), hBodyEqV]
    exact hBodyEq)
  have hLd0 := bytesReadable_load_byte0 ro m1 recPtr recBs (by simp [recBs])
    (by rw [hRecL]; exact recLen.isLt) hRecRd1
  dsimp only [recBs, List.getElem_cons_zero] at hLd0
  have hb0Ne20' : BitVec.setWidth 32 b0.toBitVec ≠ 20#32 := uint8_ne_zext32 hb0Ne20 (by decide)
  obtain ⟨mRest1, hRest1, hm1Pin⟩ : ∃ mRest1 : Mem 64,
      (cell64 outLenPtr 0#64 ⋆ R0) mRest1 ∧ (Eq (hs.At hsPtr) ⋆ Eq mRest1) m1 := by
    obtain ⟨mH, mR, hu, hd, hH, hR⟩ := sep_iff.mp (by fperm hm1' :
      (Eq (hs.At hsPtr) ⋆ (cell64 outLenPtr 0#64 ⋆ R0)) m1)
    exact ⟨mR, hR, sep_iff.mpr ⟨mH, mR, hu, hd, hH, rfl⟩⟩
  sym => ro_nostack; ftactic =>
  refine FC.Head.head_wpRoInd_load (by simp [Arg.val, BitVec.add_zero]) hLd0 ?_
  sym => ro_nostack; ftactic =>
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, ⟨2, rfl⟩, by decide⟩
    fun pBuf bsBuf _ hBsBufL hRoBuf mB hAllBuf doneB hDoneB => ?_
  have hmB : (Eq (hs.At hsPtr) ⋆ Eq mRest1 ⋆ bytes pBuf bsBuf) mB := by
    obtain ⟨_, mS, hu, hd, rfl, hS⟩ := sep_iff.mp hAllBuf
    fperm (sep_iff.mpr ⟨m1, mS, hu, hd, hm1Pin, hS⟩)
  clear hm1'; sym => ro_nostack; ftactic =>
  rename_i mB0 _ hmB0
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, ⟨2, rfl⟩, by decide⟩
    fun pCap bsCap _ hBsCapL hRoCap mC hAllCap doneC hDoneC => ?_
  have hmC : (Eq (hs.At hsPtr) ⋆ Eq mRest1 ⋆ cell64 pBuf 0#64 ⋆ bytes pCap bsCap) mC := by
    obtain ⟨_, mS, hu, hd, rfl, hS⟩ := sep_iff.mp hAllCap
    fperm [cell64, cell, bytes] (sep_iff.mpr ⟨mB0, mS, hu, hd, hmB0, hS⟩)
  clear hmB hmB0; sym => ro_nostack; ftactic =>
  rename_i mC0 _ hmC0
  obtain ⟨ptBuf, ptCap, hs1, hEnsEq⟩ : ∃ a b c, ensureHsBufPure hs = (a, b, c) := ⟨_, _, _, rfl⟩
  rw [hEnsEq] at hAfterEns; dsimp only at hAfterEns
  rcases hAfterEns with ⟨hPtNN, hCapGe, hRd296NN, hAeadNN, hSeqOk, hAfterEns⟩
  refine wpRoInd_cw_ensure_hs_buf_call hEnsure hEnsEq rfl rfl rfl
    (by fperm [cell64, cell, bytes] hmC0) fun mE hmE => ?_
  clear hmC hmC0
  obtain ⟨m2, mF, hu2, hd2, hm2Pin, hF⟩ := sep_iff.mp (by fperm hmE :
    ((Eq (hs1.At hsPtr) ⋆ Eq mRest1) ⋆ (cell64 pBuf ptBuf ⋆ cell64 pCap ptCap)) mE)
  have hm2 : (Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m2 := by
    obtain ⟨mH, _, huH, hdH, hH, rfl⟩ := sep_iff.mp hm2Pin
    fperm (sep_iff.mpr ⟨mH, mRest1, huH, hdH, hH, hRest1⟩)
  obtain ⟨mF', hRoF, hmEAll', hF'⟩ := recv_frame2_pack hBsBufL hBsCapL hRoBuf hRoCap
    (by fperm (sep_iff.mpr ⟨m2, mF, hu2, hd2, rfl, hF⟩) :
      (Eq m2 ⋆ cell64 pBuf ptBuf ⋆ cell64 pCap ptCap) mE)
  have hExit2 : ∀ (rv : BitVec 32) (m' mX : Mem 64), (Eq m' ⋆ Eq mF') mX → Q (rv, ()) m' →
      doneC (rv, ()) mX := fun rv m' mX hmX hq => by
    obtain ⟨mA, hRC, hRB⟩ := recv_exit_frame2 hF' hmX
    refine hDoneC (rv, ()) mX ⟨mA, hRC, ?_⟩
    sym => fsteps; tactic => exact ⟨m', hRB, hq⟩
  rcases hAfterEns m2 hm2 with ⟨hNR2, c, rdKeys, R_open, R_pt, content,
    hAeadInv, hD2, hVt, hmOpen, hOut, hmPt2, hRunAfter⟩
  have hNotLtCap : ¬ (ptCap < vBody.setWidth 64 + 8#64) := by
    rw [BitVec.lt_def, BitVec.toNat_add, bv_zext_toNat (by decide : 16 ≤ 64), BitVec.toNat_ofNat,
      hBodyEqV, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64, i64])
    (fun (vBs, vLen, ()) mJ =>
      vBs = ptBuf ∧ vLen = BitVec.ofNat 64 content.length ∧
      ∃ m3 : Mem 64, (Eq m3 ⋆ Eq mF') mJ ∧
        SpecFrameBind ro (cwRunHsMsgsSpec ro)
          (hsPtr, ptBuf, BitVec.ofNat 64 content.length, outPtr, outLenPtr, ()) m3
          (fun (mrc, ()) m4 =>
            if mrc ≠ 1#32 then Q (mrc, ()) m4
            else clientRecvPostHsSpec ro hsPtr ptBuf outPtr outLenPtr hs.hrr_received m4 Q X) X)
    ?_ ?_
  · intro Jhs hJhs
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := []) (fun () _ => False) ?_ (fun _ _ h => False.elim h)
    intro _ _; sym => ro_nostack; ftactic =>
    refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
      fun pT bsT _ hBsTL hRoT mT hAllT doneT hDoneT => ?_
    have hmT : (Eq m2 ⋆ cell64 pBuf ptBuf ⋆ cell64 pCap ptCap ⋆ bytes pT bsT) mT := by
      obtain ⟨_, mS, hu, hd, rfl, hS⟩ := sep_iff.mp hAllT
      have hmE2 : (Eq m2 ⋆ cell64 pBuf ptBuf ⋆ cell64 pCap ptCap) mE := by
        obtain ⟨_, _, hu', hd', rfl, rfl⟩ := sep_iff.mp hmEAll'
        fperm (sep_iff.mpr ⟨m2, mF', hu', hd', rfl, hF'⟩)
      fperm (sep_iff.mpr ⟨mE, mS, hu, hd, hmE2, hS⟩)
    clear hmE; sym => ro_nostack; ftactic =>
    rename_i mT0 _ hmT0
    have hNRT0 : tlsBothNullReserved ro mT0 :=
      wire_nullReserved_of_sep_eq_l hNR2 (by fperm hmT0 : (Eq m2 ⋆ _) mT0)
    refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, ⟨2, rfl⟩, by decide⟩
      fun pD bsD _ hBsDL hRoD mD hAllD doneD hDoneD => ?_
    have hmD : (Eq m2 ⋆ cell64 pBuf ptBuf ⋆ cell64 pCap ptCap ⋆
        cell (t := i8) pT 0#8 ⋆ bytes pD bsD) mD := by
      obtain ⟨_, mS, hu, hd, rfl, hS⟩ := sep_iff.mp hAllD
      fperm [cell64, cell, bytes] (sep_iff.mpr ⟨mT0, mS, hu, hd, hmT0, hS⟩)
    clear hmT hmT0; sym => ro_nostack; ftactic =>
    rename_i mD0 _ hmD0
    have hmD0' : (Eq m2 ⋆ Eq mF' ⋆ cell (t := i8) pT 0#8 ⋆ cell64 pD 0#64) mD0 := by
      obtain ⟨mRest, mF1, hu, hd, hRest, hF1⟩ := sep_iff.mp (by fperm [cell64, cell, bytes] hmD0 :
        ((Eq m2 ⋆ cell (t := i8) pT 0#8 ⋆ cell64 pD 0#64) ⋆
          (cell64 pBuf ptBuf ⋆ cell64 pCap ptCap)) mD0)
      have hEqF : mF1 = mF' := recv_eq_frame2 hF1 hF'
      subst hEqF; fperm (sep_iff.mpr ⟨mRest, mF1, hu, hd, hRest, rfl⟩)
    obtain ⟨mF4, hRoF4, hmD0F4, hF4⟩ := recv_frame4_pack hBsTL hBsDL hRoF hRoT hRoD hmD0'
    have hNRB : tlsBothNullReserved ro mE := wire_nullReserved_of_sep_eq_l hNR2 hmEAll'
    have hPTNN : pT ≠ 0#64 := wire_stackalloc_ptr_ne_zero (by omega) hNRB hRoT hAllT
    have hPDNN : pD ≠ 0#64 := wire_stackalloc_ptr_ne_zero (by omega) hNRT0 hRoD hAllD
    have hRecRdD0 : BytesReadable ro mD0 recPtr recBs :=
      recv_rec_rd_lift hm1Pin hm2Pin hmD0F4 hRoF4
        ⟨Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mF4, by
          obtain ⟨_, _, hu', hd', rfl, rfl⟩ := sep_iff.mp hmD0F4
          fperm (sep_iff.mpr ⟨m2, mF4, hu', hd', hm2, rfl⟩)⟩ hRecRdDisj
    have hDD0 : mD0.inter ro.mem = ∅ := by
      obtain ⟨_, _, hu', _, rfl, rfl⟩ := sep_iff.mp hmD0F4
      rw [← hu', wire_union_inter_empty_iff]; exact ⟨hD2, hRoF4⟩
    have hmOpenD0 : (Eq (hs1.read_aead.At (hsPtr + 296#64)) ⋆ Eq (recBs.At recPtr) ⋆
        (Eq ((hs1.toBytes.drop 904).At (hsPtr + 296#64 + 608#64)) ⋆
          Eq ((hs1.toBytes.take 296).At hsPtr) ⋆ R_open ⋆ Eq mF4)) mD0 := by
      obtain ⟨_, _, hu', hd', rfl, rfl⟩ := sep_iff.mp hmD0F4
      have h1 : (Eq (hs1.At hsPtr) ⋆ (Eq (recBs.At recPtr) ⋆ R_open ⋆ Eq mF4)) mD0 := by
        fperm (sep_iff.mpr ⟨m2, mF4, hu', hd', hmOpen, rfl⟩)
      fperm (hs_sub_focus hsPtr hs1 296 608 hs1.read_aead.toBytes _ mD0 (by decide)
        (SSL_HANDSHAKE.slice_read_aead hs1) h1)
    have hmPtD0 : (Eq (hs1.read_aead.At (hsPtr + 296#64)) ⋆
        region ptBuf content.length ⋆ region pD 8 ⋆ region pT 1 ⋆
        (Eq ((hs1.toBytes.drop 904).At (hsPtr + 296#64 + 608#64)) ⋆
          Eq ((hs1.toBytes.take 296).At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R_pt ⋆ Eq mF')) mD0 := by
      obtain ⟨_, _, hu', hd', rfl, rfl⟩ := sep_iff.mp hmD0F4
      have h1 : (Eq (hs1.At hsPtr) ⋆ (region ptBuf content.length ⋆ cell64 outLenPtr 0#64 ⋆ R_pt ⋆
          Eq mF' ⋆ cell (t := i8) pT 0#8 ⋆ cell64 pD 0#64)) mD0 := by
        fperm (sep_iff.mpr ⟨m2, mF4, hu', hd', hmPt2, hF4⟩)
      have h2 := hs_sub_focus hsPtr hs1 296 608 hs1.read_aead.toBytes _ mD0 (by decide)
        (SSL_HANDSHAKE.slice_read_aead hs1) h1
      have h3 := sep_mono (P := cell (t := i8) pT 0#8) (P' := region pT 1)
        (fun _ hx => ⟨Int.toBytes 1 (0#8 : BitVec 8).toInt, Int.toBytes_length _ _, hx.symm⟩)
        (by fperm h2 : (cell (t := i8) pT 0#8 ⋆ _) mD0)
      have h4 := sep_mono (P := cell64 pD 0#64) (P' := region pD 8)
        (fun _ hx => ⟨Int.toBytes 8 (0#64 : BitVec 64).toInt, Int.toBytes_length _ _, hx.symm⟩)
        (by fperm h3 : (cell64 pD 0#64 ⋆ _) mD0)
      fperm h4
    refine FC.Head.head_wpRoInd_call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (vs := (hsPtr + 296#64, recPtr, recLen, ptBuf, pD, pT, ()))
      (by simp [vals, Arg.val, BitVec.add_zero, bv64_signExtend_zero]) (hOpen _ mD0 _ _ ?_)
    unfold bsslTlsOpenRecordSpec; dsimp only
    rw [ite_eq_right (by intro h; exact h.elim (by omega) hRecNN)]
    refine ⟨recBs, hRecL, hRecRdD0, ?_⟩
    dsimp only [recBs]
    rw [ite_eq_right (by intro h; exact h hBodyEq), ite_eq_right (by simp [hb1Eq, hb2Eq]),
      ite_eq_right hNotOver, ite_eq_right (by simp [hRd296NN, hPtNN, hPDNN, hPTNN])]
    refine ⟨hs1.read_aead, _, by fperm hmOpenD0, ?_⟩
    rw [ite_eq_right (by simp [hAeadNN, hSeqOk]), ite_eq_right (by omega)]
    refine ⟨c, rdKeys, _, hAeadInv, hDD0, hVt, hmOpenD0, ?_⟩
    rw [hOut]; refine ⟨_, hmPtD0, fun mO hmO => ?_⟩
    let hsSeq := hs1.set_read_aead (hs1.read_aead.set_seq (hs1.read_aead.seq + 1#64))
    have hmOUnf : (Eq (hsSeq.At hsPtr) ⋆ Eq (content.At ptBuf) ⋆ cell64 outLenPtr 0#64 ⋆ R_pt ⋆
        Eq mF' ⋆ cell (t := i8) pT ssl3RtHandshake.toBitVec ⋆
        cell64 pD (BitVec.ofNat 64 content.length)) mO := by
      fperm (hs_sub_unfocus hsPtr hs1 hsSeq 296 608
        (hs1.read_aead.set_seq (hs1.read_aead.seq + 1#64)).toBytes _ mO (by decide)
        (SSL_AEAD_CTX.toBytes_length _) (SSL_HANDSHAKE.set_read_aead_toBytes hs1 _) (by fperm hmO))
    have hmOVis : (Eq (hsSeq.At hsPtr) ⋆ Eq (content.At ptBuf) ⋆ cell64 outLenPtr 0#64 ⋆ R_pt ⋆
        cell64 pBuf ptBuf ⋆ cell64 pCap ptCap ⋆ cell (t := i8) pT ssl3RtHandshake.toBitVec ⋆
        cell64 pD (BitVec.ofNat 64 content.length)) mO := by
      obtain ⟨mL, _, huL, hdL, hL, rfl⟩ := sep_iff.mp (by fperm hmOUnf :
        ((Eq (hsSeq.At hsPtr) ⋆ Eq (content.At ptBuf) ⋆ cell64 outLenPtr 0#64 ⋆ R_pt ⋆
          cell (t := i8) pT ssl3RtHandshake.toBitVec ⋆
          cell64 pD (BitVec.ofNat 64 content.length)) ⋆ Eq mF') mO)
      fperm (sep_iff.mpr ⟨mL, mF', huL, hdL, hL, hF'⟩)
    have hOnePos : (1#64 : BitVec 64).slt (BitVec.signExtend 64 0#32) = false := by decide
    have : BitVec.setWidth 32 ssl3RtHandshake.toBitVec ≠ 21#32 := by decide
    clear hmOUnf hmO hmD0 hmD0' hmD0F4 hm2 hm2Pin hmEAll'
    sym => fsteps; tactic =>
      rename_i mClrAll hmClrAll
      obtain ⟨m1a, hRD, hm1a⟩ := stackalloc_exit_cell64 (p := pD)
        (v := BitVec.ofNat 64 content.length) (by fperm hmClrAll)
      refine ⟨m1a, hRD, ?_⟩
      sym => fsteps; tactic =>
        obtain ⟨m2a, hRT, hm2a⟩ := stackalloc_exit_u8 (p := pT)
          (v := ssl3RtHandshake.toBitVec) (by fperm hm1a)
        refine ⟨m2a, hRT, ?_⟩
        sym => fsteps; tactic =>
          obtain ⟨mClr, mF1, huC, hdC, hmClr, hF1⟩ := sep_iff.mp (by fperm hm2a :
            ((Eq ((((hsSeq.set_empty_record_count 0#8).set_warning_alert_count
              0#8).set_consec_ccs_count 0#8).At hsPtr) ⋆ Eq (content.At ptBuf) ⋆
              cell64 outLenPtr 0#64 ⋆ R_pt) ⋆ (cell64 pBuf ptBuf ⋆ cell64 pCap ptCap)) m2a)
          have hEqF := recv_eq_frame2 hF1 hF'; subst hEqF
          exact ⟨rfl, rfl, mClr, sep_iff.mpr ⟨mClr, mF1, huC, hdC, rfl, rfl⟩, hRunAfter mClr hmClr⟩
  · rintro ⟨vBs, vLen, ⟨⟩⟩ mJ ⟨hvBs, hvLen, m3, hmJAll, hRunSpec⟩
    subst vBs; subst vLen
    refine FC.Head.head_wpRoInd_call (as := [i64, i64, i64, i64, i64]) (bs := [i32])
      (vs := (hsPtr, ptBuf, BitVec.ofNat 64 content.length, outPtr, outLenPtr, ()))
      (by simp [vals, Arg.val]) (hRunMsgs _ mJ _ _ ?_)
    refine hRunSpec mF' mJ _ _ hRoF hmJAll ?_
    rintro ⟨mrc, ⟨⟩⟩ m4 m4All hm4All hPost4
    dsimp only at hPost4
    by_cases hMrc1 : mrc = 1#32
    · subst hMrc1; rw [ite_eq_right (by decide)] at hPost4
      rcases hPost4 with ⟨hs2, outLen2, R2, hm4, hPostTail⟩
      have hm4AllExp : (Eq (hs2.At hsPtr) ⋆ cell64 outLenPtr outLen2 ⋆ R2 ⋆ Eq mF') m4All := by
        obtain ⟨_, _, hu4, hd4, rfl, rfl⟩ := sep_iff.mp hm4All
        fperm (sep_iff.mpr ⟨m4, mF', hu4, hd4, hm4, rfl⟩)
      by_cases hDoCh2 : hs.hrr_received = 0#8 ∧ hs2.hrr_received ≠ 0#8 ∧
          hs2.state = 2#32 ∧ outLen2 = 0#64
      · rw [ite_eq_left hDoCh2] at hPostTail
        rcases hDoCh2 with ⟨hWas0, hHrr2, hSt2, hOL0⟩; subst hOL0
        have := (bv8_zext32_ne_zero _).mpr hHrr2
        sym => ro_nogrp; ftactic =>
        refine wpRoInd_join (ts := []) (fun () _ => False) ?_ (fun _ _ h => False.elim h)
        intro _ _; sym => ro_nogrp; ftactic =>
        let capVal : BitVec 64 := if 512#64 < hs2.work_cap then hs2.work_cap else 512#64
        refine wpRoInd_join (ts := [i64]) (fun (vCap, ()) m_ => vCap = capVal ∧ m4All = m_)
          (fun _ _ => by
            by_cases hW : 512#64 < hs2.work_cap <;>
              (sym => fsteps; tactic => exact ⟨by simp [capVal, hW], rfl⟩)) ?_
        rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
        let hsC := if hs2.ccs_sent = 0#8 then hs2.set_ccs_sent 1#8 else hs2
        let ccsOff : BitVec 64 := if hs2.ccs_sent = 0#8 then 6#64 else 0#64
        sym => ro_nogrp; ftactic =>
        refine wpRoInd_join (ts := [i64]) (fun (vOff, ()) mCAll =>
          vOff = ccsOff ∧ ∃ mC : Mem 64, (Eq mC ⋆ Eq mF') mCAll ∧
            RecvCh2Kont ro hsPtr outPtr outLenPtr ccsOff capVal hsC mC Q X ∧
            ∃ mCRest : Mem 64, (Eq (hsC.At hsPtr) ⋆ Eq mCRest) mC)
          (fun _ _ => by
            by_cases hCcs0 : hs2.ccs_sent = 0#8
            · rw [ite_eq_left hCcs0] at hPostTail
              rcases hPostTail with ⟨R2', hm4', hRunCh2⟩
              obtain ⟨ccs0Bs, hccs0L, hmSplit⟩ := region_sep_elim
                (by obtain ⟨_, _, hu4, hd4, rfl, rfl⟩ := sep_iff.mp hm4All
                    fperm (sep_iff.mpr ⟨m4, mF', hu4, hd4, hm4', rfl⟩) :
                  (region outPtr 6 ⋆ (Eq (hs2.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R2' ⋆
                    Eq mF')) m4All)
              clear hm4All hm4AllExp hm4 hm4'
              sym => fsteps; tactic =>
                rename_i mCAll hmCAll
                fold_pk at hmCAll; fold_pk at hmCAll; fold_pk at hmCAll
                fold_pk at hmCAll; fold_pk at hmCAll; fold_pk at hmCAll
                have h6 := ccs6_write_eq_recv ccs0Bs hccs0L; dsimp only at h6
                rw [h6] at hmCAll
                obtain ⟨mC, _, huC, hdC, hmC, rfl⟩ := sep_iff.mp (by fperm hmCAll :
                  ((Eq ((hs2.set_ccs_sent 1#8).At hsPtr) ⋆ Eq (ccsRecordBytes.At outPtr) ⋆
                    cell64 outLenPtr 0#64 ⋆ R2') ⋆ Eq mF') mCAll)
                obtain ⟨mH, mR, huR, hdR, hH, _⟩ := sep_iff.mp (by fperm hmC :
                  (Eq ((hs2.set_ccs_sent 1#8).At hsPtr) ⋆
                    (Eq (ccsRecordBytes.At outPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R2')) mC)
                refine ⟨by simp [ccsOff, hCcs0], mC, sep_iff.mpr ⟨mC, mF', huC, hdC, rfl, rfl⟩,
                  by simp only [RecvCh2Kont, hsC, ccsOff, hCcs0, ↓reduceIte]; exact hRunCh2 mC hmC,
                  mR, by simp only [hsC, hCcs0, ↓reduceIte]
                         exact sep_iff.mpr ⟨mH, mR, huR, hdR, hH, rfl⟩⟩
            · rw [ite_eq_right hCcs0] at hPostTail
              have := (bv8_zext32_ne_zero _).mpr hCcs0
              obtain ⟨mH, mR, huR, hdR, hH, _⟩ := sep_iff.mp (by fperm hm4 :
                (Eq (hs2.At hsPtr) ⋆ (cell64 outLenPtr 0#64 ⋆ R2)) m4)
              sym => fsteps; tactic =>
                refine ⟨by simp [ccsOff, hCcs0], m4, hm4All,
                  by simp only [RecvCh2Kont, hsC, ccsOff, hCcs0, ↓reduceIte]; exact hPostTail,
                  mR, by simp only [hsC, hCcs0, ↓reduceIte]
                         exact sep_iff.mpr ⟨mH, mR, huR, hdR, hH, rfl⟩⟩) ?_
        rintro ⟨_, ⟨⟩⟩ mCAll ⟨rfl, mC, hmCAll, hRunCh2, mCRest, hmCSplit⟩
        clear hm4All hm4AllExp
        sym => ro_nostack; ftactic =>
        refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, ⟨2, rfl⟩, by decide⟩
          fun pCh2 bsCh2 _ hBsCh2L hRoCh2 mCh hAllCh2 doneCh hDoneCh => ?_
        have hmCh : (Eq (hsC.At hsPtr) ⋆ Eq mCRest ⋆ Eq mF' ⋆ bytes pCh2 bsCh2) mCh := by
          obtain ⟨_, mS, hu, hd, rfl, hS⟩ := sep_iff.mp hAllCh2
          obtain ⟨_, _, hu', hd', rfl, rfl⟩ := sep_iff.mp hmCAll
          fperm (sep_iff.mpr ⟨mCAll, mS, hu, hd,
            sep_iff.mpr ⟨mC, mF', hu', hd', hmCSplit, rfl⟩, hS⟩)
        clear hmCAll hAllCh2; sym => ro_nostack; ftactic =>
        rename_i mCh0 hmCh0
        obtain ⟨mS, _, huS, hdS, hmS', rfl⟩ := sep_iff.mp (by fperm [cell64, cell, bytes] hmCh0 :
          (((Eq (hsC.At hsPtr) ⋆ Eq mCRest) ⋆ cell64 pCh2 0#64) ⋆ Eq mF') mCh0)
        have hmS : (Eq mC ⋆ cell64 pCh2 0#64) mS := by
          obtain ⟨mC1, mP, hu1, hd1, hmC1, hP⟩ := sep_iff.mp hmS'
          have hEqC := recv_eq_sep2 hmC1 hmCSplit; subst hEqC
          exact sep_iff.mpr ⟨mC1, mP, hu1, hd1, rfl, hP⟩
        obtain ⟨mChC, hmChC⟩ : ∃ mChC : Mem 64, (Eq mC ⋆ bytes pCh2 bsCh2) mChC := by
          obtain ⟨mChC, _, huChC, hdChC, hmChC', rfl⟩ := sep_iff.mp (by fperm hmCh :
            (((Eq (hsC.At hsPtr) ⋆ Eq mCRest) ⋆ bytes pCh2 bsCh2) ⋆ Eq mF') mCh)
          obtain ⟨mC1, mP, hu1, hd1, hmC1, hP⟩ := sep_iff.mp hmChC'
          have hEqC := recv_eq_sep2 hmC1 hmCSplit; subst hEqC
          exact ⟨mChC, sep_iff.mpr ⟨mC1, mP, hu1, hd1, rfl, hP⟩⟩
        have ⟨hDisjCh, hNRCh⟩ := recv_stackalloc_cell64_disj_nr hBsCh2L hRoCh2 hmChC hmS
        refine recv_ch2_call_wp hBuildCh hF' hRoF (sep_iff.mpr ⟨mS, mF', huS, hdS, rfl, rfl⟩)
          rfl (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero]) rfl rfl
          (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero]) rfl
          (hRunCh2 pCh2 mS hmS hDisjCh hNRCh)
          (fun m1All ch2Len m1' hm1'All hFe80 => by
            have hRoCh2' : ((Int.toBytes 8 ch2Len.toInt).At pCh2).inter ro.mem = ∅ :=
              wire_mem_At_inter_empty_of_same_len (by rw [hBsCh2L, Int.toBytes_length]) hRoCh2
            obtain ⟨mF3, hRoF3, hm1'F3, hF3⟩ := recv_frame2_extend hRoF hRoCh2' hm1'All
            sym => fsteps; ftactic =>
            refine FC.Head.head_wpRoInd_call (as := [i64, i32, i64, i64, i8]) (bs := [i32])
              (vs := (hsPtr, 80#32, outPtr, outLenPtr, 1#8, ())) (by simp [vals, Arg.val])
              (hFailEmit _ m1All _ _ ?_)
            refine hFe80 mF3 m1All _ _ hRoF3 hm1'F3 ?_
            rintro ⟨rv, ⟨⟩⟩ m' mX hmX hq
            sym => fsteps; tactic =>
              obtain ⟨_, _, huX, hdX, rfl, rfl⟩ := sep_iff.mp hmX
              obtain ⟨m1a, hRCh, m2a, hRC, hRB⟩ := recv_exit_frame3_cell64 hF'
                (by fperm [cell64, cell, bytes] (sep_iff.mpr ⟨m', mF3, huX, hdX, rfl, hF3⟩))
              refine ⟨m1a, hRCh, ?_⟩
              sym => fsteps; tactic =>
                refine ⟨m2a, hRC, ?_⟩
                sym => fsteps; tactic => exact ⟨m', hRB, hq⟩)
          (fun ok m1All ch2Len m1' R1 hOkNe0 hm1'All hmR1 hQ1 => by
            have hm1Exp : (region outLenPtr 8 ⋆ R1 ⋆ Eq mF' ⋆ cell64 pCh2 ch2Len) m1All := by
              obtain ⟨_, mRest, hu1, hd1, rfl, hRest⟩ := sep_iff.mp (by fperm hm1'All :
                (Eq m1' ⋆ (Eq mF' ⋆ cell64 pCh2 ch2Len)) m1All)
              fperm (sep_iff.mpr ⟨m1', mRest, hu1, hd1, hmR1, hRest⟩)
            clear hm1'All; sym => fsteps; tactic =>
              rename_i m2All hm2All
              obtain ⟨m2', _, hu2', hd2', hm2', hRest2⟩ := sep_iff.mp
                (by fperm [cell64, cell, bytes] hm2All :
                  ((cell64 outLenPtr (ccsOff + ch2Len) ⋆ R1) ⋆
                    (Eq mF' ⋆ cell64 pCh2 ch2Len)) m2All)
              obtain ⟨m1a, hRCh, m2a, hRC, hRB⟩ := recv_exit_frame3_cell64 hF'
                (by fperm (sep_iff.mpr ⟨m2', _, hu2', hd2', rfl, hRest2⟩))
              refine ⟨m1a, hRCh, ?_⟩
              sym => fsteps; tactic =>
                refine ⟨m2a, hRC, ?_⟩
                sym => fsteps; tactic => exact ⟨m2', hRB, hQ1 m2' hm2'⟩)
      · rw [ite_eq_right hDoCh2] at hPostTail
        sym => ro_nogrp; ftactic =>
        refine wpRoInd_join (ts := []) (fun () m_ => m4All = m_)
          (fun _ _ => by
            by_cases hw : hs.hrr_received = 0#8
            · by_cases hh : hs2.hrr_received = 0#8
              · sym => fsteps; tactic => rfl
              · have := (bv8_zext32_ne_zero _).mpr hh
                by_cases hs2e : hs2.state = 2#32
                · have hOLNe0 : outLen2 ≠ 0#64 := fun h => hDoCh2 ⟨hw, hh, hs2e, h⟩
                  sym => fsteps; tactic => rfl
                · sym => fsteps; tactic => rfl
            · have := (bv8_zext32_ne_zero _).mpr hw
              sym => fsteps; tactic => rfl) ?_
        rintro ⟨⟩ _ rfl
        by_cases hDoFin : hs2.state = 14#32 ∧ 0 < outLen2.toNat ∧ outLen2.toNat ≤ 64
        · rw [ite_eq_left hDoFin] at hPostTail
          rcases hDoFin with ⟨hSt14, hPos, hLe64⟩
          have hPosBv : 0#64 < outLen2 := by rw [BitVec.lt_def, BitVec.toNat_ofNat]; exact hPos
          have hLeBv : outLen2 ≤ 64#64 := by rw [BitVec.le_def, BitVec.toNat_ofNat]; exact hLe64
          have hm4F : (Eq (hs2.At hsPtr) ⋆ cell64 outLenPtr outLen2 ⋆ R2 ⋆
              cell64 pBuf ptBuf ⋆ cell64 pCap ptCap) m4All := by
            obtain ⟨_, _, hu4, hd4, rfl, rfl⟩ := sep_iff.mp hm4All
            fperm (sep_iff.mpr ⟨m4, mF', hu4, hd4, hm4, hF'⟩)
          clear hm4All hm4AllExp; sym => fsteps; ftactic =>
          rename_i m3All hm3All
          obtain ⟨m3', mF3, hu3', hd3', hm3', hF3'⟩ := sep_iff.mp (by fperm hm3All :
            ((Eq (hs2.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R2) ⋆
              (cell64 pBuf ptBuf ⋆ cell64 pCap ptCap)) m3All)
          have hEqF : mF3 = mF' := recv_eq_frame2 hF3' hF'; subst mF3
          have hm3AllF : (Eq m3' ⋆ Eq mF') m3All := sep_iff.mpr ⟨m3', mF', hu3', hd3', rfl, rfl⟩
          refine FC.Head.head_wpRoInd_call (as := [i64, i64, i64, i64, i64]) (bs := [i32])
            (vs := (hsPtr, ptBuf, outPtr, outLenPtr, outLen2, ())) (by simp [vals, Arg.val])
            (hSealFin _ m3All _ _ ?_)
          refine (hPostTail m3' hm3') mF' m3All _ _ hRoF hm3AllF ?_
          rintro ⟨rv, ⟨⟩⟩ m' mX hmX hq
          exact FC.Head.head_wpRoInd_jump rfl (by simp [vals, Arg.val]) (hExit2 rv m' mX hmX hq)
        · rw [ite_eq_right hDoFin] at hPostTail
          have hRet1 : ∀ mX, mX = m4All →
              ∃ mA, (Eq mA ⋆ region pCap 8) mX ∧
                wpRoInd ro Γ Ψ
                  (fun r m_out => ∃ m1, (Eq m1 ⋆ region pBuf 8) m_out ∧ Q r m1)
                  (fun f cs xs => X f cs xs ⋆ region pBuf 8)
                  (@Expr.jump Val Cont [i32] [i32] doneB (Arg.var 1#32, PUnit.unit)) mA := by
            rintro _ rfl
            obtain ⟨mA, hRC, hRB⟩ := recv_exit_frame2 hF' hm4All
            exact ⟨mA, hRC, by sym => fsteps; tactic => exact ⟨m4, hRB, hPostTail⟩⟩
          by_cases h14 : hs2.state = 14#32
          · by_cases hp : 0 < outLen2.toNat
            · have : 0#64 < outLen2 := by rw [BitVec.lt_def, BitVec.toNat_ofNat]; exact hp
              have : ¬ (outLen2 ≤ 64#64) := by
                rw [BitVec.le_def, BitVec.toNat_ofNat]; exact fun h => hDoFin ⟨h14, hp, h⟩
              sym => fsteps; tactic => exact hRet1 m4All rfl
            · have : outLen2 = 0#64 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
              sym => fsteps; tactic => exact hRet1 m4All rfl
          · sym => fsteps; tactic => exact hRet1 m4All rfl
    · rw [ite_eq_left hMrc1] at hPost4
      sym => fsteps; tactic =>
        obtain ⟨mA, hRC, hRB⟩ := recv_exit_frame2 hF' hm4All
        exact ⟨mA, hRC, by sym => fsteps; tactic => exact ⟨m4, hRB, hPost4⟩⟩

#assert_std3 recv_frame4_pack
#assert_std3 recv_ch2_call_wp
#assert_std3 recv_record_enc_err_wp
#assert_std3 recv_record_enc_ctrl_wp
#assert_std3 recv_record_enc_hs_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient
