/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.WireHelpers
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.RecvHelpers
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.RecvEncHelpers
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
# Unified WP Proof for `bssl_tls13_client_recv_record` (`#123`)

Proves `public theorem bssl_tls13_client_recv_record_wp` against the unified, non-vacuous,
byte-exact `Spec.Ssl.HandshakeClient.bsslTls13ClientRecvRecordSpec ro` across ALL paths
(dead, framing/null, CCS policy, plaintext alerts/empty/handshake + HRR CH2, and encrypted
open/alerts/handshake + ClientFinished sealing), eliminating every legacy vacuous shortcut.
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

/-! ## 1. Plaintext Non-HS Path (`b1 ≠ 3`, `> 16384`, Alert, Unexpected, Empty) -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
private theorem recv_record_plain_pre_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hRead16 : Γ.Has "cw_read_u16" (cwReadU16Spec ro))
    (hCwFail : Γ.Has "cw_fail" (cwFailSpec ro))
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hProcAlert : Γ.Has "bssl_tls13_process_alert" (bsslTls13ProcessAlertSpec ro))
    (hEnsure : Γ.Has "cw_ensure_hs_buf" cwEnsureHsBufSpec)
    {hsPtr recPtr recLen outPtr outLenPtr : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {hs : SSL_HANDSHAKE} {R0 : Mem 64 → Prop}
    {b0 b1 b2 b3 b4 : UInt8} {rest : List UInt8}
    (hm0 : (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m)
    (hDead0 : hs.dead = 0#8) (_hStNe255 : hs.state ≠ 255#32)
    (hAllow : hs.state = 0#32 ∨ hs.state = 2#32)
    (hRecNN : recPtr ≠ 0#64) (hGe5 : 5 ≤ recLen.toNat)
    (hRecL : (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length = recLen.toNat)
    (hBodyEq : 5 + (b3.toNat * 256 + b4.toNat) = recLen.toNat)
    (hb0Ne20 : b0 ≠ ssl3RtChangeCipherSpec)
    (hNotHs : b1 ≠ 0x03 ∨ 16384 < b3.toNat * 256 + b4.toNat ∨ b0 ≠ ssl3RtHandshake ∨
      b3.toNat * 256 + b4.toNat = 0)
    (hSpec : ∀ m1, (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 →
      BytesReadableDisj ro R0 m1 recPtr (b0 :: b1 :: b2 :: b3 :: b4 :: rest) ∧
      let recBody := b3.toNat * 256 + b4.toNat
      let (_, _, hs1) := ensureHsBufPure hs
      ∀ m2, (Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m2 →
        if b1 ≠ 0x03 then
          SpecFrameBind ro (bsslTls13FailEmitSpec ro)
            (hsPtr, 70#32, outPtr, outLenPtr, 1#8, ()) m2 Q X
        else if 16384 < recBody then
          SpecFrameBind ro (bsslTls13FailEmitSpec ro)
            (hsPtr, 22#32, outPtr, outLenPtr, 1#8, ()) m2 Q X
        else if b0 = ssl3RtAlert then
          SpecFrameBind ro (bsslTls13ProcessAlertSpec ro)
            (hsPtr, recPtr + 5#64, BitVec.ofNat 64 recBody, outPtr, outLenPtr, 1#8, ()) m2
            (fun (arc, ()) m3 =>
              if arc = 0#32 then SpecFrameBind ro (cwFailSpec ro) (hsPtr, 10#32, ()) m3 Q X
              else Q (arc, ()) m3) X
        else if b0 ≠ ssl3RtHandshake then
          SpecFrameBind ro (bsslTls13FailEmitSpec ro)
            (hsPtr, 10#32, outPtr, outLenPtr, 1#8, ()) m2 Q X
        else
          let c1 := hs1.empty_record_count + 1#8
          let hsE := hs1.set_empty_record_count c1
          ∀ m3, (Eq (hsE.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m3 →
            if 32 < c1.toNat then
              SpecFrameBind ro (bsslTls13FailEmitSpec ro)
                (hsPtr, 10#32, outPtr, outLenPtr, 1#8, ()) m3 Q X
            else Q (2#32, ()) m3) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_recv_record_body
      (hsPtr, recPtr, recLen, outPtr, outLenPtr, ()) m Q X := by
  have hNotLt5 : ¬ (recLen < 5#64) := by rw [BitVec.lt_def, BitVec.toNat_ofNat]; omega
  unfold Func.wpRoInd bssl_tls13_client_recv_record_body; sym => ro_nogrp; ftactic =>
  rename_i m1 hm1
  have hm1' : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 := by framecalc
  clear hm1
  refine wpRoInd_join (ts := []) (fun () _ => False) ?_ (fun _ _ h => False.elim h)
  intro _ _; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i32]) (fun (vAp, ()) m_ => vAp = 1#32 ∧ m1 = m_)
    (fun _ _ => by rcases hAllow with h0 | h2 <;> (sym => fsteps; tactic => exact ⟨rfl, rfl⟩)) ?_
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
  have hBodyZext : vBody.setWidth 64 = BitVec.ofNat 64 recBody := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_zext_toNat (by decide : 16 ≤ 64), BitVec.toNat_ofNat, hBodyEqV,
      Nat.mod_eq_of_lt (by omega)]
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
  have hPlSpec := hAfterEns m2 hm2
  have hRecRdE : BytesReadable ro mE recPtr recBs :=
    recv_rec_rd_lift hm1Pin hm2Pin hmEAll' hRoF
      ⟨Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mF', by
        obtain ⟨_, _, hu', hd', rfl, rfl⟩ := sep_iff.mp hmEAll'
        fperm (sep_iff.mpr ⟨m2, mF', hu', hd', hm2, rfl⟩)⟩ hRecRdDisj
  have hLd1E := bytesReadable_load_byte ro mE recPtr recBs 1 (by simp [recBs])
    (by rw [hRecL]; exact recLen.isLt) hRecRdE
  have hLd0E := bytesReadable_load_byte0 ro mE recPtr recBs (by simp [recBs])
    (by rw [hRecL]; exact recLen.isLt) hRecRdE
  dsimp only [recBs, List.getElem_cons_succ, List.getElem_cons_zero] at hLd1E hLd0E
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64, i64]) (fun _ _ => False) ?_ (fun _ _ h => False.elim h)
  intro _ _; sym => ro_nogrp; ftactic =>
  refine FC.Head.head_wpRoInd_load (by simp [Arg.val]) hLd1E ?_
  by_cases hb1 : b1 ≠ 0x03
  · rw [ite_eq_left hb1] at hPlSpec
    have := uint8_ne_zext32 hb1 (by decide)
    sym => fsteps; ftactic =>
    refine FC.Head.head_wpRoInd_call (as := [i64, i32, i64, i64, i8]) (bs := [i32])
      (vs := (hsPtr, 70#32, outPtr, outLenPtr, 1#8, ())) (by simp [vals, Arg.val])
      (hFailEmit _ mE _ _ ?_)
    refine hPlSpec mF' mE _ _ hRoF hmEAll' ?_
    rintro ⟨rv, ⟨⟩⟩ m' mX hmX hq
    exact FC.Head.head_wpRoInd_jump rfl (by simp [vals, Arg.val]) (hExit2 rv m' mX hmX hq)
  · rw [ite_eq_right hb1] at hPlSpec
    have hb1Eq : b1 = 0x03 := Classical.not_not.mp hb1; subst hb1Eq
    by_cases hGt16k : 16384 < recBody
    · rw [ite_eq_left hGt16k] at hPlSpec
      have hGtBv : 16384#64 < vBody.setWidth 64 := by
        rw [BitVec.lt_def, bv_zext_toNat (by decide : 16 ≤ 64), BitVec.toNat_ofNat, hBodyEqV]
        exact hGt16k
      sym => fsteps; ftactic =>
      refine FC.Head.head_wpRoInd_call (as := [i64, i32, i64, i64, i8]) (bs := [i32])
        (vs := (hsPtr, 22#32, outPtr, outLenPtr, 1#8, ())) (by simp [vals, Arg.val])
        (hFailEmit _ mE _ _ ?_)
      refine hPlSpec mF' mE _ _ hRoF hmEAll' ?_
      rintro ⟨rv, ⟨⟩⟩ m' mX hmX hq
      exact FC.Head.head_wpRoInd_jump rfl (by simp [vals, Arg.val]) (hExit2 rv m' mX hmX hq)
    · rw [ite_eq_right hGt16k] at hPlSpec
      have hLeBv : ¬ (16384#64 < vBody.setWidth 64) := by
        rw [BitVec.lt_def, bv_zext_toNat (by decide : 16 ≤ 64), BitVec.toNat_ofNat, hBodyEqV]
        exact hGt16k
      sym => ro_nogrp; ftactic =>
      refine FC.Head.head_wpRoInd_load (by simp [Arg.val, BitVec.add_zero]) hLd0E ?_
      by_cases hb021 : b0 = ssl3RtAlert
      · subst hb021; rw [ite_eq_left rfl] at hPlSpec
        sym => fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call (as := [i64, i64, i64, i64, i64, i8]) (bs := [i32])
          (vs := (hsPtr, recPtr + 5#64, BitVec.ofNat 64 recBody, outPtr, outLenPtr, 1#8, ()))
          (by simp [vals, Arg.val, hBodyZext]) (hProcAlert _ mE _ _ ?_)
        refine hPlSpec mF' mE _ _ hRoF hmEAll' ?_
        rintro ⟨arc, ⟨⟩⟩ m3 m3All hm3All hArc
        by_cases hArc0 : arc = 0#32
        · subst hArc0; rw [ite_eq_left rfl] at hArc
          sym => fsteps; ftactic =>
          refine FC.Head.head_wpRoInd_call (as := [i64, i32]) (bs := [i32])
            (vs := (hsPtr, 10#32, ())) (by simp [vals, Arg.val]) (hCwFail _ m3All _ _ ?_)
          refine hArc mF' m3All _ _ hRoF hm3All ?_
          rintro ⟨rv, ⟨⟩⟩ m4 m4All hm4All hq
          exact FC.Head.head_wpRoInd_jump rfl (by simp [vals, Arg.val])
            (hExit2 rv m4 m4All hm4All hq)
        · rw [ite_eq_right hArc0] at hArc
          sym => fsteps; tactic =>
            obtain ⟨mA, hRC, hRB⟩ := recv_exit_frame2 hF' hm3All
            exact ⟨mA, hRC, by sym => fsteps; tactic => exact ⟨m3, hRB, hArc⟩⟩
      · rw [ite_eq_right hb021] at hPlSpec
        have hb0Ne21 : BitVec.setWidth 32 b0.toBitVec ≠ 21#32 := uint8_ne_zext32 hb021 (by decide)
        sym => ro_nogrp; ftactic =>
        refine FC.Head.head_wpRoInd_load (by simp [Arg.val, BitVec.add_zero]) hLd0E ?_
        by_cases hb022 : b0 ≠ ssl3RtHandshake
        · rw [ite_eq_left hb022] at hPlSpec
          have hb0Ne22 := uint8_ne_zext32 hb022 (by decide)
          sym => fsteps; ftactic =>
          refine FC.Head.head_wpRoInd_call (as := [i64, i32, i64, i64, i8]) (bs := [i32])
            (vs := (hsPtr, 10#32, outPtr, outLenPtr, 1#8, ())) (by simp [vals, Arg.val])
            (hFailEmit _ mE _ _ ?_)
          refine hPlSpec mF' mE _ _ hRoF hmEAll' ?_
          rintro ⟨rv, ⟨⟩⟩ m' mX hmX hq
          exact FC.Head.head_wpRoInd_jump rfl (by simp [vals, Arg.val]) (hExit2 rv m' mX hmX hq)
        · have hb0Eq22 : b0 = ssl3RtHandshake := Classical.not_not.mp hb022
          subst hb0Eq22; rw [ite_eq_right (fun h => h rfl)] at hPlSpec
          have hBody0 : recBody = 0 := by
            rcases hNotHs with h | h | h | h
            · exact absurd rfl h
            · exact absurd h hGt16k
            · exact absurd rfl h
            · exact h
          have hBodyZ : vBody.setWidth 64 = 0#64 := by rw [hBodyZext, hBody0]
          have hAdd1 := bv_u8_add1_eq hs1.empty_record_count
          clear hmEAll' hm2 hm2Pin
          by_cases hGt32 : 32 < (hs1.empty_record_count + 1#8).toNat
          · have hGt32Bv : 32#32 < (hs1.empty_record_count + 1#8).setWidth 32 := by
              rw [BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32), BitVec.toNat_ofNat]
              exact hGt32
            have hGt32Bv' : 32#32 < (BitVec.setWidth 8
                (BitVec.setWidth 32 hs1.empty_record_count + 1#32)).setWidth 32 := by
              rwa [hAdd1]
            sym => fsteps; ftactic =>
            rename_i mE3 hmE3
            let hsE3 := hs1.set_empty_record_count (hs1.empty_record_count + 1#8)
            obtain ⟨m3, mF3, hu3, hd3, hm3Pin, hF3⟩ := sep_iff.mp
              (by rw [hAdd1] at hmE3; fperm hmE3 :
                ((Eq (hsE3.At hsPtr) ⋆ Eq mRest1) ⋆ (cell64 pBuf ptBuf ⋆ cell64 pCap ptCap)) mE3)
            have hm3 : (Eq (hsE3.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m3 := by
              obtain ⟨mH, _, huH, hdH, hH, rfl⟩ := sep_iff.mp hm3Pin
              fperm (sep_iff.mpr ⟨mH, mRest1, huH, hdH, hH, hRest1⟩)
            have hEqF : mF3 = mF' := by
              obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp hF3
              obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp hF'
              rw [← hu1, ← hu2]
            subst mF3
            have hm3All : (Eq m3 ⋆ Eq mF') mE3 := sep_iff.mpr ⟨m3, mF', hu3, hd3, rfl, rfl⟩
            have hSpec3 := hPlSpec m3 hm3; rw [ite_eq_left hGt32] at hSpec3
            refine FC.Head.head_wpRoInd_call (as := [i64, i32, i64, i64, i8]) (bs := [i32])
              (vs := (hsPtr, 10#32, outPtr, outLenPtr, 1#8, ())) (by simp [vals, Arg.val])
              (hFailEmit _ mE3 _ _ ?_)
            refine hSpec3 mF' mE3 _ _ hRoF hm3All ?_
            rintro ⟨rv, ⟨⟩⟩ m' mX hmX hq
            exact FC.Head.head_wpRoInd_jump rfl (by simp [vals, Arg.val]) (hExit2 rv m' mX hmX hq)
          · have hLe32Bv : ¬ (32#32 < (hs1.empty_record_count + 1#8).setWidth 32) := by
              rw [BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32), BitVec.toNat_ofNat]
              exact hGt32
            have hLe32Bv' : ¬ (32#32 < (BitVec.setWidth 8
                (BitVec.setWidth 32 hs1.empty_record_count + 1#32)).setWidth 32) := by
              rwa [hAdd1]
            sym => fsteps; tactic =>
              rename_i mE3 hmE3
              let hsE3 := hs1.set_empty_record_count (hs1.empty_record_count + 1#8)
              obtain ⟨m3, mF3, hu3, hd3, hm3Pin, hF3⟩ := sep_iff.mp
                (by rw [hAdd1] at hmE3; fperm hmE3 :
                  ((Eq (hsE3.At hsPtr) ⋆ Eq mRest1) ⋆ (cell64 pBuf ptBuf ⋆ cell64 pCap ptCap)) mE3)
              have hm3 : (Eq (hsE3.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m3 := by
                obtain ⟨mH, _, huH, hdH, hH, rfl⟩ := sep_iff.mp hm3Pin
                fperm (sep_iff.mpr ⟨mH, mRest1, huH, hdH, hH, hRest1⟩)
              have hEqF : mF3 = mF' := by
                obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp hF3
                obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp hF'
                rw [← hu1, ← hu2]
              subst mF3
              have hm3All : (Eq m3 ⋆ Eq mF') mE3 := sep_iff.mpr ⟨m3, mF', hu3, hd3, rfl, rfl⟩
              have hSpec3 := hPlSpec m3 hm3; rw [ite_eq_right hGt32] at hSpec3
              obtain ⟨mA, hRC, hRB⟩ := recv_exit_frame2 hF' hm3All
              exact ⟨mA, hRC, by sym => fsteps; tactic => exact ⟨m3, hRB, hSpec3⟩⟩

/-! ## 2. Plaintext Handshake Path (`b0 = 22`, `0 < recBody ≤ 16384`) -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem recv_record_plain_hs_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hRead16 : Γ.Has "cw_read_u16" (cwReadU16Spec ro))
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hEnsure : Γ.Has "cw_ensure_hs_buf" cwEnsureHsBufSpec)
    (hRunMsgs : Γ.Has "cw_run_hs_msgs" (cwRunHsMsgsSpec ro))
    (hBuildCh : Γ.Has "bssl_tls13_build_client_hello_rec" (bsslTls13BuildClientHelloRecSpec ro))
    (hSealFin : Γ.Has "cw_seal_client_fin" (cwSealClientFinSpec ro))
    {hsPtr recPtr recLen outPtr outLenPtr : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {hs : SSL_HANDSHAKE} {R0 : Mem 64 → Prop}
    {b2 b3 b4 : UInt8} {rest : List UInt8}
    (hm0 : (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m)
    (hDead0 : hs.dead = 0#8) (_hStNe255 : hs.state ≠ 255#32)
    (hAllow : hs.state = 0#32 ∨ hs.state = 2#32)
    (hRecNN : recPtr ≠ 0#64) (hGe5 : 5 ≤ recLen.toNat)
    (hRecL : (ssl3RtHandshake :: 0x03 :: b2 :: b3 :: b4 :: rest).length = recLen.toNat)
    (hBodyEq : 5 + (b3.toNat * 256 + b4.toNat) = recLen.toNat)
    (hBodyLe : b3.toNat * 256 + b4.toNat ≤ 16384)
    (hBodyNz : b3.toNat * 256 + b4.toNat ≠ 0)
    (hSpec : ∀ m1, (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 →
      BytesReadableDisj ro R0 m1 recPtr (ssl3RtHandshake :: 0x03 :: b2 :: b3 :: b4 :: rest) ∧
      let recBody := b3.toNat * 256 + b4.toNat
      let (ptBuf, _, hs1) := ensureHsBufPure hs
      let hsClr :=
        ((hs1.set_empty_record_count 0#8).set_warning_alert_count 0#8).set_consec_ccs_count 0#8
      ∀ m3, (Eq (hsClr.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m3 →
        SpecFrameBind ro (cwRunHsMsgsSpec ro)
          (hsPtr, recPtr + 5#64, BitVec.ofNat 64 recBody, outPtr, outLenPtr, ()) m3
          (fun (mrc, ()) m4 =>
            if mrc ≠ 1#32 then Q (mrc, ()) m4
            else clientRecvPostHsSpec ro hsPtr ptBuf outPtr outLenPtr hs.hrr_received m4 Q X) X) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_recv_record_body
      (hsPtr, recPtr, recLen, outPtr, outLenPtr, ()) m Q X := by
  have hNotLt5 : ¬ (recLen < 5#64) := by rw [BitVec.lt_def, BitVec.toNat_ofNat]; omega
  unfold Func.wpRoInd bssl_tls13_client_recv_record_body; sym => ro_nogrp; ftactic =>
  rename_i m1 hm1
  have hm1' : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 := by framecalc
  clear hm1
  refine wpRoInd_join (ts := []) (fun () _ => False) ?_ (fun _ _ h => False.elim h)
  intro _ _; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i32]) (fun (vAp, ()) m_ => vAp = 1#32 ∧ m1 = m_)
    (fun _ _ => by rcases hAllow with h0 | h2 <;> (sym => fsteps; tactic => exact ⟨rfl, rfl⟩)) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  rcases hSpec m1 hm1' with ⟨hRecRdDisj, hRunAfter⟩
  let recBs := ssl3RtHandshake :: 0x03 :: b2 :: b3 :: b4 :: rest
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
  have hBodyZext : vBody.setWidth 64 = BitVec.ofNat 64 recBody := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_zext_toNat (by decide : 16 ≤ 64), BitVec.toNat_ofNat, hBodyEqV,
      Nat.mod_eq_of_lt (by omega)]
  have h5Body : 5#64 + vBody.setWidth 64 = recLen := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, bv_zext_toNat (by decide : 16 ≤ 64),
      Nat.mod_eq_of_lt (by decide : 5 < 2 ^ 64), Nat.mod_eq_of_lt (by omega), hBodyEqV]
    exact hBodyEq)
  have hLd0 := bytesReadable_load_byte0 ro m1 recPtr recBs (by simp [recBs])
    (by rw [hRecL]; exact recLen.isLt) hRecRd1
  dsimp only [recBs, List.getElem_cons_zero] at hLd0
  have : BitVec.setWidth 32 ssl3RtHandshake.toBitVec ≠ 20#32 := by decide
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
  rw [hEnsEq] at hRunAfter; dsimp only at hRunAfter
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
  have hRecRdE : BytesReadable ro mE recPtr recBs :=
    recv_rec_rd_lift hm1Pin hm2Pin hmEAll' hRoF
      ⟨Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mF', by
        obtain ⟨_, _, hu', hd', rfl, rfl⟩ := sep_iff.mp hmEAll'
        fperm (sep_iff.mpr ⟨m2, mF', hu', hd', hm2, rfl⟩)⟩ hRecRdDisj
  have hLd1E := bytesReadable_load_byte ro mE recPtr recBs 1 (by simp [recBs])
    (by rw [hRecL]; exact recLen.isLt) hRecRdE
  have hLd0E := bytesReadable_load_byte0 ro mE recPtr recBs (by simp [recBs])
    (by rw [hRecL]; exact recLen.isLt) hRecRdE
  dsimp only [recBs, List.getElem_cons_succ, List.getElem_cons_zero] at hLd1E hLd0E
  have hLeBv : ¬ (16384#64 < vBody.setWidth 64) := by
    rw [BitVec.lt_def, bv_zext_toNat (by decide : 16 ≤ 64), BitVec.toNat_ofNat, hBodyEqV]; omega
  have hBodyNzBv : vBody.setWidth 64 ≠ 0#64 := fun h => hBodyNz (by
    have := congrArg BitVec.toNat h
    rw [bv_zext_toNat (by decide : 16 ≤ 64), hBodyEqV] at this; exact this)
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64, i64])
    (fun (vBs, vLen, ()) mJ =>
      vBs = recPtr + 5#64 ∧ vLen = BitVec.ofNat 64 recBody ∧
      ∃ m3 : Mem 64, (Eq m3 ⋆ Eq mF') mJ ∧
        SpecFrameBind ro (cwRunHsMsgsSpec ro)
          (hsPtr, recPtr + 5#64, BitVec.ofNat 64 recBody, outPtr, outLenPtr, ()) m3
          (fun (mrc, ()) m4 =>
            if mrc ≠ 1#32 then Q (mrc, ()) m4
            else clientRecvPostHsSpec ro hsPtr ptBuf outPtr outLenPtr hs.hrr_received m4 Q X) X)
    (fun _ _ => by
      have : BitVec.setWidth 32 ssl3RtHandshake.toBitVec ≠ 21#32 := by decide
      clear hmEAll' hm2 hm2Pin
      sym => ro_nogrp; ftactic =>
      refine FC.Head.head_wpRoInd_load (by simp [Arg.val]) hLd1E ?_
      sym => ro_nogrp; ftactic =>
      refine FC.Head.head_wpRoInd_load (by simp [Arg.val, BitVec.add_zero]) hLd0E ?_
      sym => ro_nogrp; ftactic =>
      refine FC.Head.head_wpRoInd_load (by simp [Arg.val, BitVec.add_zero]) hLd0E ?_
      sym => fsteps; tactic =>
        rename_i mClrAll hmClrAll
        obtain ⟨mClr, mF3, huC, hdC, hmClrPin, hF3⟩ := sep_iff.mp (by fperm hmClrAll :
          ((Eq ((((hs1.set_empty_record_count 0#8).set_warning_alert_count
            0#8).set_consec_ccs_count 0#8).At hsPtr) ⋆ Eq mRest1) ⋆
            (cell64 pBuf ptBuf ⋆ cell64 pCap ptCap)) mClrAll)
        have hmClr : (Eq ((((hs1.set_empty_record_count 0#8).set_warning_alert_count
            0#8).set_consec_ccs_count 0#8).At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) mClr := by
          obtain ⟨mH, _, huH, hdH, hH, rfl⟩ := sep_iff.mp hmClrPin
          fperm (sep_iff.mpr ⟨mH, mRest1, huH, hdH, hH, hRest1⟩)
        have hEqF : mF3 = mF' := by
          obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp hF3
          obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp hF'
          rw [← hu1, ← hu2]
        subst mF3
        exact ⟨rfl, hBodyZext, mClr, sep_iff.mpr ⟨mClr, mF', huC, hdC, rfl, rfl⟩,
          hRunAfter mClr hmClr⟩) ?_
  rintro ⟨vBs, vLen, ⟨⟩⟩ mJ ⟨hvBs, hvLen, m3, hmJAll, hRunSpec⟩
  subst vBs; subst vLen
  refine FC.Head.head_wpRoInd_call (as := [i64, i64, i64, i64, i64]) (bs := [i32])
    (vs := (hsPtr, recPtr + 5#64, BitVec.ofNat 64 recBody, outPtr, outLenPtr, ()))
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
          (∀ (pCh2Len : BitVec 64) (mS : Mem 64),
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
                      ∀ m2, (cell64 outLenPtr (ccsOff + ch2Len) ⋆ R1) m2 → Q (1#32, ()) m2) X) ∧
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
                by simp only [hsC, ccsOff, hCcs0, ↓reduceIte]; exact hRunCh2 mC hmC,
                mR, by simp only [hsC, hCcs0, ↓reduceIte]
                       exact sep_iff.mpr ⟨mH, mR, huR, hdR, hH, rfl⟩⟩
          · rw [ite_eq_right hCcs0] at hPostTail
            have := (bv8_zext32_ne_zero _).mpr hCcs0
            obtain ⟨mH, mR, huR, hdR, hH, _⟩ := sep_iff.mp (by fperm hm4 :
              (Eq (hs2.At hsPtr) ⋆ (cell64 outLenPtr 0#64 ⋆ R2)) m4)
            sym => fsteps; tactic =>
              refine ⟨by simp [ccsOff, hCcs0], m4, hm4All,
                by simp only [hsC, ccsOff, hCcs0, ↓reduceIte]; exact hPostTail,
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
        have hEqC : mC1 = mC := by
          obtain ⟨_, _, huA, _, rfl, rfl⟩ := sep_iff.mp hmC1
          obtain ⟨_, _, huB, _, rfl, rfl⟩ := sep_iff.mp hmCSplit
          rw [← huA, ← huB]
        subst hEqC; exact sep_iff.mpr ⟨mC1, mP, hu1, hd1, rfl, hP⟩
      obtain ⟨mChC, hmChC⟩ : ∃ mChC : Mem 64, (Eq mC ⋆ bytes pCh2 bsCh2) mChC := by
        obtain ⟨mChC, _, huChC, hdChC, hmChC', rfl⟩ := sep_iff.mp (by fperm hmCh :
          (((Eq (hsC.At hsPtr) ⋆ Eq mCRest) ⋆ bytes pCh2 bsCh2) ⋆ Eq mF') mCh)
        obtain ⟨mC1, mP, hu1, hd1, hmC1, hP⟩ := sep_iff.mp hmChC'
        have hEqC : mC1 = mC := by
          obtain ⟨_, _, huA, _, rfl, rfl⟩ := sep_iff.mp hmC1
          obtain ⟨_, _, huB, _, rfl, rfl⟩ := sep_iff.mp hmCSplit
          rw [← huA, ← huB]
        subst hEqC; exact ⟨mChC, sep_iff.mpr ⟨mC1, mP, hu1, hd1, rfl, hP⟩⟩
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
        have hEqF : mF3 = mF' := by
          obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp hF3'
          obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp hF'
          rw [← hu1, ← hu2]
        subst mF3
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

/-! ## 3. Main Exported Theorem `bssl_tls13_client_recv_record_wp` -/

/-- Canonical unified, non-vacuous, byte-exact WP proof for `bssl_tls13_client_recv_record`
against `bsslTls13ClientRecvRecordSpec ro` (Audit `#123`). -/
public theorem bssl_tls13_client_recv_record_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRead16 : Γ.Has "cw_read_u16" (cwReadU16Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hCwFail : Γ.Has "cw_fail" (cwFailSpec ro))
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hProcAlert : Γ.Has "bssl_tls13_process_alert" (bsslTls13ProcessAlertSpec ro))
    (hOpen : Γ.Has "bssl_tls_open_record" (bsslTlsOpenRecordSpec ro))
    (hEnsure : Γ.Has "cw_ensure_hs_buf" cwEnsureHsBufSpec)
    (hRunMsgs : Γ.Has "cw_run_hs_msgs" (cwRunHsMsgsSpec ro))
    (hBuildCh : Γ.Has "bssl_tls13_build_client_hello_rec" (bsslTls13BuildClientHelloRecSpec ro))
    (hSealFin : Γ.Has "cw_seal_client_fin" (cwSealClientFinSpec ro)) :
    ∀ a m Q X, bsslTls13ClientRecvRecordSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_client_recv_record_body a m Q X := by
  rintro ⟨hsPtr, recPtr, recLen, outPtr, outLenPtr, ⟨⟩⟩ m Q X ⟨hs, R0, hm0, hSpec⟩
  by_cases hDead : hs.dead ≠ 0#8 ∨ hs.state = 255#32
  · exact recv_record_dead_wp hm0 hDead (fun m1 hm1 => by
      have h := hSpec m1 hm1; rw [ite_eq_left hDead] at h; exact h)
  · simp only [not_or, Classical.not_not] at hDead; rcases hDead with ⟨hDead0, hStNe255⟩
    have hAlive : ¬ (hs.dead ≠ 0#8 ∨ hs.state = 255#32) := by simp [hDead0, hStNe255]
    by_cases hShort : recPtr = 0#64 ∨ recLen.toNat < 5
    · exact recv_record_framing_ccs_wp hRead16 hFailEmit hm0 hAlive (fun m1 hm1 => by
        have h := hSpec m1 hm1; rw [ite_eq_right hAlive, ite_eq_left hShort] at h
        rw [ite_eq_left hShort]; exact h)
    · simp only [not_or, Nat.not_lt] at hShort; rcases hShort with ⟨hRecNN, hGe5⟩
      have hNotShort : ¬ (recPtr = 0#64 ∨ recLen.toNat < 5) := by simp [hRecNN]; omega
      obtain ⟨mHO, mR0, hu0, hd0, hHO, hR0⟩ := sep_iff.mp (by fperm hm0 :
        ((Eq (hs.At hsPtr) ⋆ region outLenPtr 8) ⋆ R0) m)
      have hm0Pin : (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ Eq mR0) m :=
        by fperm (sep_iff.mpr ⟨mHO, mR0, hu0, hd0, hHO, rfl⟩)
      obtain ⟨mH, mOL, huHO, hdHO, rfl, ⟨olBs, hOlL, hOlEq⟩⟩ := sep_iff.mp hHO
      let c0Mem := (Int.toBytes 8 (0#64 : BitVec 64).toInt).At outLenPtr
      have hdHO' : (hs.At hsPtr).inter c0Mem = ∅ := by
        rw [wire_mem_inter_empty_iff] at hdHO ⊢
        intro k hk1 hk2
        exact hdHO k hk1 (by
          rw [hOlEq]
          exact wire_mem_At_mem_of_same_len (by rw [Int.toBytes_length, hOlL]) hk2)
      let mHO1 := (hs.At hsPtr).union c0Mem
      have hd0' : mHO1.inter mR0 = ∅ := by
        rw [← huHO, wire_union_inter_empty_iff] at hd0
        rw [wire_union_inter_empty_iff]
        refine ⟨hd0.1, ?_⟩
        rw [wire_mem_inter_empty_iff]
        intro k hk1 hk2
        exact (wire_mem_inter_empty_iff.mp hd0.2) k (by
          rw [hOlEq]; exact wire_mem_At_mem_of_same_len (by rw [Int.toBytes_length, hOlL]) hk1) hk2
      let m1 := mHO1.union mR0
      have hm1 : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 := by
        have h1 : ((Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64) ⋆ R0) m1 :=
          sep_iff.mpr ⟨mHO1, mR0, rfl, hd0', sep_iff.mpr ⟨hs.At hsPtr, c0Mem, rfl, hdHO', rfl, rfl⟩,
            hR0⟩
        fperm h1
      have hm1Uniq : ∀ m1', (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR0) m1' → m1' = m1 := by
        intro m1' hm1'
        obtain ⟨mA, _, huA, _, hA, rfl⟩ := sep_iff.mp (by fperm hm1' :
          ((Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64) ⋆ Eq mR0) m1')
        obtain ⟨_, _, huB, _, rfl, rfl⟩ := sep_iff.mp hA
        rw [← huA, ← huB]
      have hLiftRd : ∀ bs, BytesReadableDisj ro R0 m1 recPtr bs →
          BytesReadableDisj ro (Eq mR0) m1 recPtr bs := fun bs hRd =>
        hRd.elim (fun hRam => Or.inl (fun mr hmr => hmr ▸ hRam mR0 hR0)) Or.inr
      have hLiftM2 : ∀ (hs1 : SSL_HANDSHAKE) (m2 : Mem 64),
          (Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR0) m2 →
          (Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m2 := fun hs1 m2 hm2 => by
        obtain ⟨mA, _, huA, hdA, hA, rfl⟩ := sep_iff.mp (by fperm hm2 :
          ((Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64) ⋆ Eq mR0) m2)
        fperm (sep_iff.mpr ⟨mA, mR0, huA, hdA, hA, hR0⟩)
      have h1 := hSpec m1 hm1; rw [ite_eq_right hAlive, ite_eq_right hNotShort] at h1
      rcases h1 with ⟨recBs, hRecL, hRecRd, hMatch⟩
      rcases recBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩ <;>
        try (simp at hRecL; omega)
      dsimp only at hMatch
      by_cases hEarly : 5 + (b3.toNat * 256 + b4.toNat) ≠ recLen.toNat ∨
          b0 = ssl3RtChangeCipherSpec
      · exact recv_record_framing_ccs_wp hRead16 hFailEmit hm0Pin hAlive (fun m1' hm1' => by
          have heq := hm1Uniq m1' hm1'; subst heq
          rw [ite_eq_right hNotShort]
          refine ⟨b0 :: b1 :: b2 :: b3 :: b4 :: rest, hRecL, hLiftRd _ hRecRd, hEarly, ?_⟩
          by_cases hMis : 5 + (b3.toNat * 256 + b4.toNat) ≠ recLen.toNat
          · rw [ite_eq_left hMis] at hMatch ⊢; exact hMatch
          · rw [ite_eq_right hMis] at hMatch ⊢
            have hb0 : b0 = ssl3RtChangeCipherSpec := hEarly.resolve_left hMis
            rw [ite_eq_left hb0] at hMatch
            by_cases hb1 : b1 ≠ 0x03
            · rw [ite_eq_left hb1] at hMatch ⊢; exact hMatch
            · rw [ite_eq_right hb1] at hMatch ⊢
              by_cases hOk : hs.state ≠ 14#32 ∧ ¬(hs.state = 0#32 ∧ hs.hrr_received = 0#8) ∧
                  b3.toNat * 256 + b4.toNat = 1 ∧ rest.getD 0 0 = 1 ∧
                  hs.empty_record_count.toNat < 32
              · rw [ite_eq_left hOk] at hMatch ⊢
                exact fun m2 hm2 => hMatch m2 (hLiftM2 _ m2 hm2)
              · rw [ite_eq_right hOk] at hMatch ⊢; exact hMatch)
      · simp only [not_or, Classical.not_not] at hEarly; rcases hEarly with ⟨hEq5, hb0Ne20⟩
        rw [ite_eq_right (by intro h; exact h hEq5), ite_eq_right hb0Ne20] at hMatch
        obtain ⟨ptBuf, ptCap, hs1, hEnsEq⟩ :
            ∃ a b c, ensureHsBufPure hs = (a, b, c) := ⟨_, _, _, rfl⟩
        rw [hEnsEq] at hMatch; dsimp only at hMatch
        -- Pin unique post-`cw_ensure_hs_buf` heap `m2`:
        have hdHO1 : (hs1.At hsPtr).inter c0Mem = ∅ := by
          rw [wire_mem_inter_empty_iff] at hdHO' ⊢
          intro k hk1 hk2; exact hdHO' k
            (wire_mem_At_mem_of_same_len (by simp [SSL_HANDSHAKE.toBytes_length]) hk1) hk2
        let mHO2 := (hs1.At hsPtr).union c0Mem
        have hd0'' : mHO2.inter mR0 = ∅ := by
          rw [wire_union_inter_empty_iff] at hd0' ⊢
          refine ⟨?_, hd0'.2⟩
          rw [wire_mem_inter_empty_iff]
          intro k hk1 hk2; exact (wire_mem_inter_empty_iff.mp hd0'.1) k
            (wire_mem_At_mem_of_same_len (by simp [SSL_HANDSHAKE.toBytes_length]) hk1) hk2
        let m2 := mHO2.union mR0
        have hm2 : (Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m2 := by
          have h1 : ((Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64) ⋆ R0) m2 :=
            sep_iff.mpr ⟨mHO2, mR0, rfl, hd0'',
              sep_iff.mpr ⟨hs1.At hsPtr, c0Mem, rfl, hdHO1, rfl, rfl⟩,
              hR0⟩
          fperm h1
        have hm2Uniq : ∀ m2', (Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mR0) m2' →
            m2' = m2 := by
          intro m2' hm2'
          obtain ⟨mA, _, huA, _, hA, rfl⟩ := sep_iff.mp (by fperm hm2' :
            ((Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64) ⋆ Eq mR0) m2')
          obtain ⟨_, _, huB, _, rfl, rfl⟩ := sep_iff.mp hA
          rw [← huA, ← huB]
        by_cases hAllow : hs.state = 0#32 ∨ hs.state = 2#32
        · by_cases hNotHs : b1 ≠ 0x03 ∨ 16384 < b3.toNat * 256 + b4.toNat ∨
              b0 ≠ ssl3RtHandshake ∨ b3.toNat * 256 + b4.toNat = 0
          · exact recv_record_plain_pre_wp hRead16 hCwFail hFailEmit hProcAlert hEnsure
              hm0Pin hDead0 hStNe255 hAllow hRecNN hGe5 hRecL hEq5 hb0Ne20 hNotHs
              (fun m1' hm1' => by
                have heq := hm1Uniq m1' hm1'; subst heq
                refine ⟨hLiftRd _ hRecRd, ?_⟩
                rw [hEnsEq]; dsimp only; intro m2' hm2'
                have h := hMatch m2' (hLiftM2 _ m2' hm2')
                rw [ite_eq_left hAllow, ite_eq_left (by decide)] at h
                by_cases hb1 : b1 ≠ 0x03
                · rw [ite_eq_left hb1] at h ⊢; exact h
                · rw [ite_eq_right hb1] at h ⊢
                  by_cases hGt : 16384 < b3.toNat * 256 + b4.toNat
                  · rw [ite_eq_left hGt] at h ⊢; exact h
                  · rw [ite_eq_right hGt] at h ⊢
                    by_cases hb21 : b0 = ssl3RtAlert
                    · rw [ite_eq_left hb21] at h ⊢; exact h
                    · rw [ite_eq_right hb21] at h ⊢
                      by_cases hb22 : b0 ≠ ssl3RtHandshake
                      · rw [ite_eq_left hb22] at h ⊢; exact h
                      · rw [ite_eq_right hb22] at h ⊢
                        have hB0 : b3.toNat * 256 + b4.toNat = 0 := by
                          rcases hNotHs with h1 | h1 | h1 | h1
                          · exact absurd h1 hb1
                          · exact absurd h1 hGt
                          · exact absurd h1 hb22
                          · exact h1
                        rw [ite_eq_left hB0] at h
                        exact fun m3 hm3 => h m3 (hLiftM2 _ m3 hm3))
          · simp only [not_or, Classical.not_not, Nat.not_lt] at hNotHs
            rcases hNotHs with ⟨hb1Eq, hLe16k, hb0Eq, hBodyNz⟩
            subst hb1Eq; subst hb0Eq
            exact recv_record_plain_hs_wp hRead16 hFailEmit hEnsure hRunMsgs hBuildCh hSealFin
              hm0Pin hDead0 hStNe255 hAllow hRecNN hGe5 hRecL hEq5 hLe16k hBodyNz
              (fun m1' hm1' => by
                have heq := hm1Uniq m1' hm1'; subst heq
                refine ⟨hLiftRd _ hRecRd, ?_⟩
                rw [hEnsEq]; dsimp only
                have h := hMatch m2 hm2
                rw [ite_eq_left hAllow, ite_eq_left (by decide), ite_eq_right (fun h => h rfl),
                  ite_eq_right (by omega), ite_eq_right (by decide),
                  ite_eq_right (fun h => h rfl), ite_eq_right hBodyNz] at h
                exact fun m3 hm3 => h m3 (hLiftM2 _ m3 hm3))
        · have hM2 := hMatch m2 hm2
          rw [ite_eq_right hAllow, ite_eq_right (by decide)] at hM2
          by_cases hPreErr : ptBuf = 0#64 ∨ ptCap.toNat < b3.toNat * 256 + b4.toNat + 8 ∨
              b1 ≠ 0x03 ∨ b2 ≠ 0x03 ∨ bsslMaxEncryptedLen < b3.toNat * 256 + b4.toNat ∨
              hsPtr + 296#64 = 0#64 ∨ hs1.read_aead.ctx.aead = 0#64 ∨
              hs1.read_aead.seq + 1#64 = 0#64 ∨ b3.toNat * 256 + b4.toNat < 16
          · exact recv_record_enc_err_wp hRead16 hFailEmit hOpen hEnsure
              hm0Pin hDead0 hStNe255 hAllow hRecNN hGe5 hRecL hEq5 hb0Ne20 (fun m1' hm1' => by
                have heq := hm1Uniq m1' hm1'; subst heq
                refine ⟨hLiftRd _ hRecRd, ?_⟩
                rw [hEnsEq]; dsimp only; intro m2' hm2'
                have heq2 := hm2Uniq m2' hm2'; subst heq2
                by_cases h1 : ptBuf = 0#64 ∨ ptCap.toNat < b3.toNat * 256 + b4.toNat + 8
                · rw [ite_eq_left h1] at hM2 ⊢; exact hM2
                · rw [ite_eq_right h1] at hM2 ⊢
                  by_cases h2 : b1 ≠ 0x03 ∨ b2 ≠ 0x03
                  · rw [ite_eq_left h2] at hM2 ⊢; exact hM2
                  · rw [ite_eq_right h2] at hM2 ⊢
                    by_cases h3 : bsslMaxEncryptedLen < b3.toNat * 256 + b4.toNat
                    · rw [ite_eq_left h3] at hM2 ⊢; exact hM2
                    · rw [ite_eq_right h3] at hM2 ⊢
                      by_cases h4 : hsPtr + 296#64 = 0#64 ∨ hs1.read_aead.ctx.aead = 0#64 ∨
                          hs1.read_aead.seq + 1#64 = 0#64
                      · rw [ite_eq_left h4] at hM2 ⊢; exact hM2
                      · rw [ite_eq_right h4] at hM2 ⊢
                        have h5 : b3.toNat * 256 + b4.toNat < 16 := by
                          rcases hPreErr with h | h | h | h | h | h | h | h | h
                          · exact absurd (Or.inl h) h1
                          · exact absurd (Or.inr h) h1
                          · exact absurd (Or.inl h) h2
                          · exact absurd (Or.inr h) h2
                          · exact absurd h h3
                          · exact absurd (Or.inl h) h4
                          · exact absurd (Or.inr (Or.inl h)) h4
                          · exact absurd (Or.inr (Or.inr h)) h4
                          · exact h
                        rw [ite_eq_left h5] at hM2 ⊢; exact hM2)
          · simp only [not_or, Classical.not_not, Nat.not_lt] at hPreErr
            rcases hPreErr with ⟨hPtNN, hCapGe, hb1Eq, hb2Eq, hNotOver, hRd296NN, hAeadNN,
              hSeqOk, hGe16⟩
            rw [ite_eq_right (by intro h; exact h.elim hPtNN (by omega)),
              ite_eq_right (by simp [hb1Eq, hb2Eq]),
              ite_eq_right (by omega), ite_eq_right (by simp [hRd296NN, hAeadNN, hSeqOk])] at hM2
            rcases hM2 with ⟨hNR2, hM2⟩
            rw [ite_eq_right (by omega)] at hM2
            rcases hM2 with ⟨c, rdKeys, R_open, hAeadInv, hD2, hVt, hmOpen, hOutcome⟩
            cases hOut : bsslOpenOutcome c rdKeys (UInt64.ofBitVec hs1.read_aead.seq)
                (b0 :: b1 :: b2 :: b3 :: b4 :: rest) with
            | err al =>
              rw [hOut] at hOutcome
              exact recv_record_enc_err_wp hRead16 hFailEmit hOpen hEnsure
                hm0Pin hDead0 hStNe255 hAllow hRecNN hGe5 hRecL hEq5 hb0Ne20 (fun m1' hm1' => by
                  have heq := hm1Uniq m1' hm1'; subst heq
                  refine ⟨hLiftRd _ hRecRd, ?_⟩
                  rw [hEnsEq]; dsimp only; intro m2' hm2'
                  have heq2 := hm2Uniq m2' hm2'; subst heq2
                  rw [ite_eq_right (by intro h; exact h.elim hPtNN (by omega)),
                    ite_eq_right (by simp [hb1Eq, hb2Eq]),
                    ite_eq_right (by omega), ite_eq_right (by simp [hRd296NN, hAeadNN, hSeqOk])]
                  refine ⟨hNR2, ?_⟩
                  rw [ite_eq_right (by omega)]
                  exact ⟨c, rdKeys, R_open, al, hAeadInv, hD2, hVt, hmOpen, hOut, hOutcome⟩)
            | ok content ctype =>
              rw [hOut] at hOutcome
              rcases hOutcome with ⟨R_pt, hmPt2, hCtype⟩
              by_cases hCt22 : ctype = ssl3RtHandshake
              · subst hCt22
                rw [ite_eq_right (by decide), ite_eq_right (fun h => h rfl)] at hCtype
                exact recv_record_enc_hs_wp hRead16 hFailEmit hOpen hEnsure hRunMsgs hBuildCh
                  hSealFin hm0Pin hDead0 hStNe255 hAllow hRecNN hGe5 hRecL hEq5 hb0Ne20
                  hb1Eq hb2Eq (by omega) hGe16 (fun m1' hm1' => by
                    have heq := hm1Uniq m1' hm1'; subst heq
                    refine ⟨hLiftRd _ hRecRd, ?_⟩
                    rw [hEnsEq]; dsimp only
                    refine ⟨hPtNN, hCapGe, hRd296NN, hAeadNN, hSeqOk, fun m2' hm2' => ?_⟩
                    have heq2 := hm2Uniq m2' hm2'; subst heq2
                    exact ⟨hNR2, c, rdKeys, R_open, R_pt, content, hAeadInv, hD2, hVt, hmOpen,
                      hOut, hmPt2, hCtype⟩)
              · exact recv_record_enc_ctrl_wp hRead16 hMemzero hCwFail hFailEmit hProcAlert hOpen
                  hEnsure hm0Pin hDead0 hStNe255 hAllow hRecNN hGe5 hRecL hEq5 hb0Ne20
                  hb1Eq hb2Eq (by omega) hGe16 (fun m1' hm1' => by
                    have heq := hm1Uniq m1' hm1'; subst heq
                    refine ⟨hLiftRd _ hRecRd, ?_⟩
                    rw [hEnsEq]; dsimp only
                    refine ⟨hPtNN, hCapGe, hRd296NN, hAeadNN, hSeqOk, fun m2' hm2' => ?_⟩
                    have heq2 := hm2Uniq m2' hm2'; subst heq2
                    refine ⟨hNR2, c, rdKeys, R_open, R_pt, content, ctype, hAeadInv, hD2, hVt,
                      hmOpen, hOut, hCt22, hmPt2, ?_⟩
                    by_cases h21 : ctype = ssl3RtAlert
                    · rw [ite_eq_left h21] at hCtype ⊢; exact hCtype
                    · rw [ite_eq_right h21, ite_eq_left hCt22] at hCtype
                      rw [ite_eq_right h21]; exact hCtype)

#assert_std3 bssl_tls13_client_recv_record_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient
