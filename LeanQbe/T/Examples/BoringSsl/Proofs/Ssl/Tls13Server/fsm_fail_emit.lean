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
# WP Soundness Proof for `fsm_fail_emit` (`Proofs.Ssl.Tls13Server.fsm_fail_emit`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem ctx_split_hs_fe (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX) :
    Eq (ctx.At ctxPtr) =
      (Eq (ctx.hs.At ctxPtr) ⋆ Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))) := by
  change bytes ctxPtr ctx.toBytes = _
  rw [bytes_split_n ctxPtr ctx.toBytes 2752 (by simp [SSL_SERVER_CTX.toBytes_length])
    (by simp [SSL_SERVER_CTX.toBytes_length])]
  have hhs : ctx.toBytes.take 2752 = ctx.hs.toBytes := by simpa using SSL_SERVER_CTX.slice_hs ctx
  rw [hhs]; rfl

private theorem ctx_repack_hs_fe (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX) (hs' : SSL_HANDSHAKE) :
    (Eq (hs'.At ctxPtr) ⋆ Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))) =
      Eq ((ctx.set_hs hs').At ctxPtr) := by
  rw [ctx_split_hs_fe ctxPtr (ctx.set_hs hs')]
  have h1 : (ctx.set_hs hs').hs = hs' := rfl
  have h2 : (ctx.set_hs hs').toBytes.drop 2752 = ctx.toBytes.drop 2752 := by
    rw [← SSL_SERVER_CTX.set_hs_toBytes]; simp [SSL_HANDSHAKE.toBytes_length]
  rw [h1, h2]

private theorem alert_byte_eq (alert : BitVec 32) :
    UInt8.ofBitVec (BitVec.setWidth 8 (alert &&& 0xff#32)) =
      UInt8.ofNat (alert.toNat % 256) := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and,
    show (0xff#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod, UInt8.toNat_toBitVec, UInt8.toNat_ofNat']

private theorem trBuf_wipe_pre (hs : SSL_HANDSHAKE) (trBuf : List UInt8)
    (hTrWf : TrBufWf hs.transcript trBuf) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (TrBufMem hs.transcript trBuf ⋆ F) m) :
    (HsTrWipePre hs ⋆
      (if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
        Eq ((trBuf.drop hs.transcript.buffer_len.toNat).At
          (hs.transcript.buffer + BitVec.ofNat 64 hs.transcript.buffer_len.toNat))
       else TrBufMem hs.transcript trBuf) ⋆ F) m := by
  by_cases hb : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
  · rcases hTrWf with h0 | ⟨_, hle, hmax⟩
    · exact absurd h0 hb.1
    rw [HsTrWipePre, ite_eq_left hb, ite_eq_left hb]
    rw [TrBufMem, ite_eq_right hb.1] at hm
    change (bytes hs.transcript.buffer trBuf ⋆ F) m at hm
    rw [bytes_split_n hs.transcript.buffer trBuf hs.transcript.buffer_len.toNat hle
      (by omega)] at hm
    have htkL : (trBuf.take hs.transcript.buffer_len.toNat).length =
        hs.transcript.buffer_len.toNat := List.length_take_of_le hle
    framecalc using hm
  · rw [HsTrWipePre, ite_eq_right hb, ite_eq_right hb, emp_sep]; exact hm

private theorem trBuf_wipe_post (hs : SSL_HANDSHAKE) (trBuf : List UInt8)
    (hTrWf : TrBufWf hs.transcript trBuf) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (HsTrWipePost hs ⋆
      (if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
        Eq ((trBuf.drop hs.transcript.buffer_len.toNat).At
          (hs.transcript.buffer + BitVec.ofNat 64 hs.transcript.buffer_len.toNat))
       else TrBufMem hs.transcript trBuf) ⋆ F) m) :
    (TrBufMem hs.transcript
      (if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
        List.replicate hs.transcript.buffer_len.toNat 0 ++
          trBuf.drop hs.transcript.buffer_len.toNat
       else trBuf) ⋆ F) m := by
  by_cases hb : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
  · rcases hTrWf with h0 | ⟨_, hle, hmax⟩
    · exact absurd h0 hb.1
    rw [HsTrWipePost, ite_eq_left hb, ite_eq_left hb] at hm
    rw [ite_eq_left hb, TrBufMem, ite_eq_right hb.1]
    change (bytes hs.transcript.buffer _ ⋆ F) m
    rw [← bytes_append_eq _ _ _ (by simp [List.length_drop]; omega), List.length_replicate]
    framecalc using hm
  · rw [HsTrWipePost, ite_eq_right hb, ite_eq_right hb, emp_sep] at hm
    rw [ite_eq_right hb]; exact hm

private theorem seal_alert_ok_len (c : Tls13Cipher) (keys : Tls13TrafficKeys) (seq : UInt64)
    (al : UInt8) (hseq : seq.toBitVec ≠ 0xffffffffffffffff#64) :
    ∃ sealed, tlsRecordSealBssl c keys seq [2, al] 21 0 = .ok sealed ∧ sealed.length = 24 := by
  have hlt : seq.toNat < 2 ^ 64 - 1 := by
    have hlt2 := seq.toBitVec.isLt
    have hne : seq.toNat ≠ 2 ^ 64 - 1 := by
      intro h; apply hseq; apply BitVec.eq_of_toNat_eq; exact h
    have : seq.toBitVec.toNat = seq.toNat := rfl
    omega
  refine ⟨tls13RecordSeal c keys seq [2, al] 21 0, ?_, ?_⟩
  · unfold tlsRecordSealBssl
    have hseqNe : (seq == UInt64.ofNat (2 ^ 64 - 1)) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have := congrArg UInt64.toNat h
      have hof : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 := by decide
      omega
    have hseqNe' : ¬ seq = 18446744073709551615 := fun h => by
      have : (seq == UInt64.ofNat (2 ^ 64 - 1)) = true := by rw [h]; decide
      rw [hseqNe] at this; exact Bool.false_ne_true this
    simp [hseqNe', tls13MaxInnerPlainLen]
  · dsimp only [tls13RecordSeal]
    rw [List.length_append, tls13RecordAad_length, tls13AeadSeal_length,
      tls13PackInnerPlaintext_length]
    rfl

private theorem empty_inter_ro (r : Mem 64) : (∅ : Mem 64).inter r = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k; simp

public theorem fsm_fail_emit_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFE : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro)) :
    ∀ xs m Q X, fsmFailEmitSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ fsm_fail_emit_body xs m Q X := by
  rintro ⟨ctxPtr, alert, outPtr, outLenPtr, allowP, ⟨⟩⟩ m Q X
    ⟨ctx, trBuf, outCap, oldOutLen, wrAead?, R, hCtxV, hVtab, hTrWf, hAead, hOutCap, hNullRes,
      hm, hDisj, hQ⟩
  dsimp only at hQ
  have hHsV := ctxPtrValid_hsPtrValid hCtxV
  obtain ⟨mP, mR, huPR, hdPR, hP, hR⟩ := sep_iff.mp
    (show ((Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
        (if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen)) ⋆ R) m by fperm hm)
  have hmRD : mR.inter ro.mem = ∅ := inter_of_union_right (huPR ▸ hDisj)
  have hm0 : (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
      (if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen) ⋆ Eq mR) m := by
    have h := sep_iff.mpr ⟨mP, mR, huPR, hdPR, hP, rfl⟩; fperm h
  have hmSplit : (Eq (ctx.hs.At ctxPtr) ⋆ Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64)) ⋆
      TrBufMem ctx.hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
      (if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen) ⋆ Eq mR) m := by
    rw [ctx_split_hs_fe ctxPtr ctx] at hm0; exact hm0
  let tailCtx : Mem 64 → Prop := Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))
  let trRest : Mem 64 → Prop :=
    if ctx.hs.transcript.buffer ≠ 0#64 ∧ ctx.hs.transcript.buffer_len ≠ 0#64 then
      Eq ((trBuf.drop ctx.hs.transcript.buffer_len.toNat).At
        (ctx.hs.transcript.buffer + BitVec.ofNat 64 ctx.hs.transcript.buffer_len.toNat))
    else TrBufMem ctx.hs.transcript trBuf
  have hmTr : (HsTrWipePre ctx.hs ⋆ trRest ⋆ Eq (ctx.hs.At ctxPtr) ⋆ tailCtx ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
      (if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen) ⋆ Eq mR) m := by
    have h := trBuf_wipe_pre ctx.hs trBuf hTrWf (F := Eq (ctx.hs.At ctxPtr) ⋆ tailCtx ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
      (if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen) ⋆ Eq mR) (by fperm hmSplit)
    dsimp only [trRest]; fperm h
  let trBuf' :=
    if ctx.hs.transcript.buffer ≠ 0#64 ∧ ctx.hs.transcript.buffer_len ≠ 0#64 then
      List.replicate ctx.hs.transcript.buffer_len.toNat 0 ++
        trBuf.drop ctx.hs.transcript.buffer_len.toNat
    else trBuf
  have htrLenEq : trBuf'.length = trBuf.length := by
    dsimp only [trBuf']; split
    · rename_i hb
      rcases hTrWf with h0 | ⟨_, hle, _⟩
      · exact absurd h0 hb.1
      rw [List.length_append, List.length_replicate, List.length_drop]; omega
    · rfl
  have hOutDisj : ∀ mo, SrvFailEmitOutMem ctx.hs alert (decide (allowP ≠ 0#8)) wrAead?
      outPtr outLenPtr outCap oldOutLen mo → mo.inter ro.mem = ∅ := by
    intro mo hmo
    have hOutRegD : outPtr ≠ 0#64 → ∀ (bs : List UInt8), bs.length = outCap →
        (bs.At outPtr).inter ro.mem = ∅ := fun hnn => by
      have hreg : (region outPtr outCap ⋆ (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
          (if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen) ⋆ Eq mR)) m := by
        rw [ite_eq_right hnn] at hm0; framecalc using hm0
      exact region_inter_empty_of_sep hreg hDisj
    have hLenRegD : outLenPtr ≠ 0#64 → ∀ (v : BitVec 64) (ml : Mem 64),
        cell64 outLenPtr v ml → ml.inter ro.mem = ∅ := fun hnn v ml hml => by
      have hreg : (region outLenPtr 8 ⋆ (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
          (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ Eq mR)) m := by
        rw [ite_eq_right hnn] at hm0; framecalc using hm0
      have hregL : region outLenPtr 8 ml := by framecalc using hml
      rcases hregL with ⟨bs, hbs, rfl⟩
      exact region_inter_empty_of_sep hreg hDisj bs hbs
    dsimp only [SrvFailEmitOutMem] at hmo
    by_cases hnull : outPtr = 0#64 ∨ outLenPtr = 0#64
    · rw [ite_eq_left hnull] at hmo
      obtain ⟨m1, m2, hu, _, hm1, hm2⟩ := sep_iff.mp hmo
      rw [← hu]; apply inter_union_empty
      · by_cases h0 : outPtr = 0#64
        · rw [ite_eq_left h0, ← eq_empty_eq_emp] at hm1; cases hm1; exact empty_inter_ro ro.mem
        · rw [ite_eq_right h0] at hm1; rcases hm1 with ⟨bs, hbs, rfl⟩; exact hOutRegD h0 bs hbs
      · by_cases h0 : outLenPtr = 0#64
        · rw [ite_eq_left h0, ← eq_empty_eq_emp] at hm2; cases hm2; exact empty_inter_ro ro.mem
        · rw [ite_eq_right h0] at hm2; exact hLenRegD h0 oldOutLen m2 hm2
    · rw [ite_eq_right hnull] at hmo
      have hOutNN : outPtr ≠ 0#64 := fun h => hnull (Or.inl h)
      have hLenNN : outLenPtr ≠ 0#64 := fun h => hnull (Or.inr h)
      obtain ⟨hCap30, hCapMax⟩ := hOutCap ⟨hOutNN, hLenNN⟩
      by_cases hsq : ctx.hs.write_aead.ctx.aead ≠ 0#64 ∧
          ctx.hs.write_aead.seq = 0xffffffffffffffff#64
      · rw [ite_eq_left hsq] at hmo
        obtain ⟨m1, m2, hu, _, ⟨bs, hbs, rfl⟩, hm2⟩ := sep_iff.mp hmo
        rw [← hu]; exact inter_union_empty (hOutRegD hOutNN bs hbs) (hLenRegD hLenNN 0#64 m2 hm2)
      · rw [ite_eq_right hsq] at hmo
        let bs := srvFailEmitBytes ctx.hs alert (decide (allowP ≠ 0#8)) wrAead?
        have hlen30 : bs.length ≤ outCap := by
          have : bs.length ≤ 30 := by
            dsimp only [bs, srvFailEmitBytes]
            by_cases hne : ctx.hs.write_aead.ctx.aead ≠ 0#64
            · rw [ite_eq_left hne]
              cases wrAead? with
              | none => simp
              | some ck =>
                dsimp only
                cases hse : tlsRecordSealBssl ck.1 ck.2 (UInt64.ofBitVec ctx.hs.write_aead.seq)
                    [2, UInt8.ofNat (alert.toNat % 256)] ssl3RtAlert 0 with
                | error _ => simp
                | ok s =>
                  have hsne : (UInt64.ofBitVec ctx.hs.write_aead.seq).toBitVec ≠
                      0xffffffffffffffff#64 := fun h => hsq ⟨hne, by simpa using h⟩
                  obtain ⟨s', hse', hsl'⟩ := seal_alert_ok_len ck.1 ck.2
                    (UInt64.ofBitVec ctx.hs.write_aead.seq)
                    (UInt8.ofNat (alert.toNat % 256)) hsne
                  have hse'' : tlsRecordSealBssl ck.1 ck.2 (UInt64.ofBitVec ctx.hs.write_aead.seq)
                      [2, UInt8.ofNat (alert.toNat % 256)] 21 0 = .ok s := hse
                  rw [hse'] at hse''; injection hse'' with hsEq; subst hsEq
                  rw [List.length_append, hsl']; split <;> simp [ccsRecordBytes]
            · rw [ite_eq_right hne]; split <;> simp [plainFatalAlertBytes]
          omega
        obtain ⟨m12, m3, hu, _, hm12, hm3⟩ := sep_iff.mp
          (show ((Eq (bs.At outPtr) ⋆ region (outPtr + BitVec.ofNat 64 bs.length)
              (outCap - bs.length)) ⋆
            cell64 outLenPtr (BitVec.ofNat 64 bs.length)) mo by fperm hmo)
        rw [← hu]; apply inter_union_empty
        · obtain ⟨m1, m2, hu12, _, rfl, ⟨tl, htlL, rfl⟩⟩ := sep_iff.mp hm12
          have hreg1 : (region outPtr outCap ⋆ (Eq (ctx.At ctxPtr) ⋆
              TrBufMem ctx.hs.transcript trBuf ⋆
              (if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen) ⋆ Eq mR)) m := by
            rw [ite_eq_right hOutNN] at hm0; framecalc using hm0
          have hsp : region outPtr outCap =
              (region outPtr bs.length ⋆ region (outPtr + BitVec.ofNat 64 bs.length)
                (outCap - bs.length)) := by
            conv => lhs; rw [show outCap = bs.length + (outCap - bs.length) by omega]
            exact region_split (n1 := bs.length) (n2 := outCap - bs.length) (by omega)
          rw [hsp] at hreg1
          rw [← hu12]; exact inter_union_empty
            (region_inter_empty_of_sep (by framecalc using hreg1) hDisj bs rfl)
            (region_inter_empty_of_sep (by framecalc using hreg1) hDisj tl htlL)
        · exact hLenRegD hLenNN (BitVec.ofNat 64 bs.length) m3 hm3
  have finish : ∀ (m1 : Mem 64),
      (Eq ((hsAfterSrvFailEmit ctx.hs alert outPtr outLenPtr).At ctxPtr) ⋆ tailCtx ⋆
        HsTrWipePost ctx.hs ⋆ trRest ⋆
        SrvFailEmitOutMem ctx.hs alert (decide (allowP ≠ 0#8)) wrAead?
          outPtr outLenPtr outCap oldOutLen ⋆ Eq mR) m1 →
      wpRoInd ro Γ Ψ Q X
        (.store (t := i32) (Arg.imm 255#32)
          (Arg.var (ctxPtr + BitVec.signExtend 64 2848#32))
          (.ret (Arg.var (-alert), ()))) m1 := by
    intro m1 hm1
    have hm1' : (Eq ((ctx.set_hs (hsAfterSrvFailEmit ctx.hs alert outPtr outLenPtr)).At ctxPtr) ⋆
        TrBufMem ctx.hs.transcript trBuf' ⋆
        SrvFailEmitOutMem ctx.hs alert (decide (allowP ≠ 0#8)) wrAead?
          outPtr outLenPtr outCap oldOutLen ⋆ Eq mR) m1 := by
      have h1 := trBuf_wipe_post ctx.hs trBuf hTrWf
        (F := Eq ((ctx.set_hs (hsAfterSrvFailEmit ctx.hs alert outPtr outLenPtr)).At ctxPtr) ⋆
          SrvFailEmitOutMem ctx.hs alert (decide (allowP ≠ 0#8)) wrAead?
            outPtr outLenPtr outCap oldOutLen ⋆ Eq mR)
        (m := m1)
        (by
          dsimp only [tailCtx, trRest] at hm1
          rw [← ctx_repack_hs_fe]; framecalc using hm1)
      fperm h1
    sym =>
      fsteps_nogrp
      tactic =>
        rename_i m2 hm2
        obtain ⟨mc, mrest, hu1, _, rfl, hmrest⟩ := sep_iff.mp
          (show (Eq ((srvCtxAfterFailEmit ctx alert outPtr outLenPtr).At ctxPtr) ⋆
            (TrBufMem ctx.hs.transcript trBuf' ⋆
             (SrvFailEmitOutMem ctx.hs alert (decide (allowP ≠ 0#8)) wrAead?
                outPtr outLenPtr outCap oldOutLen ⋆ Eq mR))) m2 by
            dsimp only [srvCtxAfterFailEmit]; framecalc using hm2)
        obtain ⟨mt, mrest2, hu2, _, hmt, hmrest2⟩ := sep_iff.mp hmrest
        obtain ⟨mo, mr, hu3, _, hmo, rfl⟩ := sep_iff.mp hmrest2
        have hcD : ((srvCtxAfterFailEmit ctx alert outPtr outLenPtr).At ctxPtr).inter ro.mem =
            ∅ := by
          have hctxReg : (region ctxPtr 2880 ⋆ (TrBufMem ctx.hs.transcript trBuf ⋆
              (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
              (if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen) ⋆ Eq mR)) m := by
            framecalc using hm0
          exact region_inter_empty_of_sep hctxReg hDisj _ (by simp [SSL_SERVER_CTX.toBytes_length])
        have htD : mt.inter ro.mem = ∅ := by
          by_cases hb0 : ctx.hs.transcript.buffer = 0#64
          · rw [TrBufMem, ite_eq_left hb0, ← eq_empty_eq_emp] at hmt
            cases hmt; exact empty_inter_ro ro.mem
          · rw [TrBufMem, ite_eq_right hb0] at hmt; cases hmt
            have htReg : (region ctx.hs.transcript.buffer trBuf.length ⋆
                (Eq (ctx.At ctxPtr) ⋆
                 (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                 (if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen) ⋆ Eq mR)) m := by
              rw [TrBufMem, ite_eq_right hb0] at hm0; framecalc using hm0
            exact region_inter_empty_of_sep htReg hDisj trBuf' htrLenEq
        rw [← hu1, ← hu2, ← hu3]
        exact inter_union_empty hcD
          (inter_union_empty htD (inter_union_empty (hOutDisj mo hmo) hmRD))
      tactic =>
        rename_i m2 hm2
        obtain ⟨mP2, mr, hu, hd, hP2, rfl⟩ := sep_iff.mp
          (show ((Eq ((srvCtxAfterFailEmit ctx alert outPtr outLenPtr).At ctxPtr) ⋆
              TrBufMem ctx.hs.transcript trBuf' ⋆
              SrvFailEmitOutMem ctx.hs alert (decide (allowP ≠ 0#8)) wrAead?
                outPtr outLenPtr outCap oldOutLen) ⋆ Eq mR) m2 by
            dsimp only [srvCtxAfterFailEmit]; framecalc using hm2)
        have h := sep_iff.mpr ⟨mP2, mR, hu, hd, hP2, hR⟩
        fperm h
  dsimp only [Func.wpRoInd, fsm_fail_emit_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨fun r m1 => r = (-alert, ()) ∧
          (Eq ((hsAfterSrvFailEmit ctx.hs alert outPtr outLenPtr).At ctxPtr) ⋆ tailCtx ⋆
            HsTrWipePost ctx.hs ⋆ trRest ⋆
            SrvFailEmitOutMem ctx.hs alert (decide (allowP ≠ 0#8)) wrAead?
              outPtr outLenPtr outCap oldOutLen ⋆ Eq mR) m1,
        X, hFE _ m _ X ?_, fun ⟨rc, ⟨⟩⟩ m1 ⟨hrc, hm1⟩ => ?_, fun _ _ _ _ h => h⟩
      · dsimp only [vals, Arg.val, bsslTls13FailEmitSpec]
        by_cases hnull : outPtr = 0#64 ∨ outLenPtr = 0#64
        · rw [ite_eq_left hnull]
          dsimp only [bsslTls13FailClosedSpec]
          rw [ite_eq_right hCtxV.1]
          refine ⟨ctx.hs, tailCtx ⋆ trRest ⋆
            (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
            (if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen) ⋆ Eq mR,
            hVtab.1, hVtab.2, ?_⟩
          by_cases hb : ctx.hs.transcript.buffer ≠ 0#64 ∧ ctx.hs.transcript.buffer_len ≠ 0#64
          · rw [ite_eq_left hb]; rw [HsTrWipePre, ite_eq_left hb] at hmTr
            refine ⟨by fperm hmTr, fun m' hm' => ⟨rfl, ?_⟩⟩
            have hhsEq : hsAfterSrvFailEmit ctx.hs alert outPtr outLenPtr =
                hsFailClosed ctx.hs alert := by
              unfold hsAfterSrvFailEmit
              have hnot : ¬ (outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
                  ctx.hs.write_aead.ctx.aead ≠ 0#64 ∧ ctx.hs.is_server = 0#8 ∧
                  ctx.hs.ccs_sent = 0#8 ∧ ctx.hs.in_handshake ≠ 0#8) := by
                rcases hnull with rfl | rfl <;> simp
              rw [ite_eq_right hnot]
            rw [hhsEq, HsTrWipePost, ite_eq_left hb, SrvFailEmitOutMem, ite_eq_left hnull]
            framecalc using hm'
          · rw [ite_eq_right hb]; rw [HsTrWipePre, ite_eq_right hb, emp_sep] at hmTr
            refine ⟨by fperm hmTr, fun m' hm' => ⟨rfl, ?_⟩⟩
            have hhsEq : hsAfterSrvFailEmit ctx.hs alert outPtr outLenPtr =
                hsFailClosed ctx.hs alert := by
              unfold hsAfterSrvFailEmit
              have hnot : ¬ (outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
                  ctx.hs.write_aead.ctx.aead ≠ 0#64 ∧ ctx.hs.is_server = 0#8 ∧
                  ctx.hs.ccs_sent = 0#8 ∧ ctx.hs.in_handshake ≠ 0#8) := by
                rcases hnull with rfl | rfl <;> simp
              rw [ite_eq_right hnot]
            rw [hhsEq, HsTrWipePost, ite_eq_right hb, SrvFailEmitOutMem, ite_eq_left hnull]
            framecalc using hm'
        · rw [ite_eq_right hnull]
          have hOutNN : outPtr ≠ 0#64 := fun h => hnull (Or.inl h)
          have hLenNN : outLenPtr ≠ 0#64 := fun h => hnull (Or.inr h)
          obtain ⟨hCap30, hCapMax⟩ := hOutCap ⟨hOutNN, hLenNN⟩
          rw [ite_eq_right hOutNN, ite_eq_right hLenNN] at hmTr
          by_cases ha0 : ctx.hs.write_aead.ctx.aead = 0#64
          · by_cases hap : allowP = 0#8
            · refine ⟨ctx.hs, tailCtx ⋆ trRest ⋆ region outPtr outCap ⋆ Eq mR, hHsV, hVtab, ?_⟩
              rw [ite_eq_left ha0, ite_eq_left hap]
              refine ⟨by framecalc using hmTr, fun m' hm' => ⟨rfl, ?_⟩⟩
              have hhsEq : hsAfterSrvFailEmit ctx.hs alert outPtr outLenPtr =
                  hsFailClosed ctx.hs alert := by
                simp [hsAfterSrvFailEmit, ha0]
              have hBsEq : srvFailEmitBytes ctx.hs alert (decide (allowP ≠ 0#8)) wrAead? = [] := by
                simp [srvFailEmitBytes, ha0, hap]
              rw [hhsEq, SrvFailEmitOutMem, ite_eq_right hnull,
                ite_eq_right (by simp [ha0]), hBsEq]
              simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
              framecalc using hm'
            · refine ⟨ctx.hs, tailCtx ⋆ trRest ⋆ region (outPtr + 7#64) (outCap - 7) ⋆ Eq mR,
                hHsV, hVtab, ?_⟩
              rw [ite_eq_left ha0, ite_eq_right hap]
              have hsp7 : region outPtr outCap =
                  (region outPtr 7 ⋆ region (outPtr + 7#64) (outCap - 7)) := by
                conv => lhs; rw [show outCap = 7 + (outCap - 7) by omega]
                exact region_split (n1 := 7) (n2 := outCap - 7) (by omega)
              rw [hsp7] at hmTr
              refine ⟨by framecalc using hmTr, fun m' hm' => ⟨rfl, ?_⟩⟩
              have hhsEq : hsAfterSrvFailEmit ctx.hs alert outPtr outLenPtr =
                  hsFailClosed ctx.hs alert := by
                simp [hsAfterSrvFailEmit, ha0]
              have hBsEq : srvFailEmitBytes ctx.hs alert (decide (allowP ≠ 0#8)) wrAead? =
                  plainFatalAlertRecord alert := by
                unfold srvFailEmitBytes plainFatalAlertBytes plainFatalAlertRecord
                simp only [ha0, hap, ne_eq, not_false_eq_true, not_true_eq_false, decide_true,
                  ↓reduceIte, alert_byte_eq]
              have hpl : (plainFatalAlertRecord alert).length = 7 := rfl
              rw [hhsEq, SrvFailEmitOutMem, ite_eq_right hnull,
                ite_eq_right (by simp [ha0]), hBsEq]
              dsimp only; rw [hpl]
              framecalc using hm'
          · by_cases hseq : ctx.hs.write_aead.seq = 0xffffffffffffffff#64
            · let sendCcs := ctx.hs.is_server = 0#8 ∧ ctx.hs.ccs_sent = 0#8 ∧
                ctx.hs.in_handshake ≠ 0#8
              have hhsEq : hsAfterSrvFailEmit ctx.hs alert outPtr outLenPtr =
                  hsFailClosed (if sendCcs then ctx.hs.set_ccs_sent 1#8 else ctx.hs)
                    alert := by
                unfold hsAfterSrvFailEmit
                by_cases hsc : sendCcs
                · simp [hOutNN, hLenNN, ha0, hsc, sendCcs]
                · have : ¬ (outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
                      ctx.hs.write_aead.ctx.aead ≠ 0#64 ∧ ctx.hs.is_server = 0#8 ∧
                      ctx.hs.ccs_sent = 0#8 ∧ ctx.hs.in_handshake ≠ 0#8) := by
                    intro ⟨_, _, _, a, b, c⟩; exact hsc ⟨a, b, c⟩
                  simp [this, hsc]
              by_cases hsc : sendCcs
              · have hsp6 : region outPtr outCap =
                    (region outPtr 6 ⋆ region (outPtr + 6#64) (outCap - 6)) := by
                  conv => lhs; rw [show outCap = 6 + (outCap - 6) by omega]
                  exact region_split (n1 := 6) (n2 := outCap - 6) (by omega)
                rw [hsp6] at hmTr
                refine ⟨ctx.hs, tailCtx ⋆ trRest ⋆ region (outPtr + 6#64) (outCap - 6) ⋆ Eq mR,
                  hHsV, hVtab, ?_⟩
                rw [ite_eq_right ha0, ite_eq_left hseq]
                refine ⟨by
                  dsimp only [sendCcs] at hsc; rw [ite_eq_left hsc]; framecalc using hmTr,
                  fun m' hm' => ⟨rfl, ?_⟩⟩
                have hsc' : (ctx.hs.is_server = 0#8 ∧ ctx.hs.ccs_sent = 0#8 ∧
                    ctx.hs.in_handshake ≠ 0#8) = True := propext ⟨fun _ => trivial, fun _ => hsc⟩
                simp only [ne_eq] at hsc'
                simp only [hsc', ↓reduceIte] at hm'
                dsimp only [sendCcs] at hsc; rw [ite_eq_left hsc] at hhsEq
                rw [hhsEq, SrvFailEmitOutMem, ite_eq_right hnull, ite_eq_left ⟨ha0, hseq⟩, hsp6]
                have hccsL : compatCcsRecord.length = 6 := rfl
                framecalc using hm'
              · refine ⟨ctx.hs, tailCtx ⋆ trRest ⋆ region outPtr outCap ⋆ Eq mR, hHsV, hVtab, ?_⟩
                rw [ite_eq_right ha0, ite_eq_left hseq]
                refine ⟨by
                  dsimp only [sendCcs] at hsc; rw [ite_eq_right hsc]; framecalc using hmTr,
                  fun m' hm' => ⟨rfl, ?_⟩⟩
                have hsc' : (ctx.hs.is_server = 0#8 ∧ ctx.hs.ccs_sent = 0#8 ∧
                    ctx.hs.in_handshake ≠ 0#8) = False := propext ⟨hsc, False.elim⟩
                simp only [ne_eq] at hsc'
                simp only [hsc', ↓reduceIte] at hm'
                dsimp only [sendCcs] at hsc; rw [ite_eq_right hsc] at hhsEq
                rw [hhsEq, SrvFailEmitOutMem, ite_eq_right hnull, ite_eq_left ⟨ha0, hseq⟩]
                framecalc using hm'
            · cases hwr : wrAead? with
              | none =>
                rw [hwr] at hAead; exact absurd hAead ha0
              | some ck =>
                rcases ck with ⟨c, keys⟩
                rw [hwr] at hAead
                obtain ⟨hInv, _⟩ := hAead
                let sendCcs := ctx.hs.is_server = 0#8 ∧ ctx.hs.ccs_sent = 0#8 ∧
                  ctx.hs.in_handshake ≠ 0#8
                let ccsOff : Nat := if sendCcs then 6 else 0
                have hOffLe : ccsOff + 24 ≤ outCap := by
                  dsimp only [ccsOff]; split <;> omega
                have hsp : region outPtr outCap =
                    (region outPtr (ccsOff + 24) ⋆
                      region (outPtr + BitVec.ofNat 64 (ccsOff + 24))
                        (outCap - (ccsOff + 24))) := by
                  conv => lhs; rw [show outCap = (ccsOff + 24) + (outCap - (ccsOff + 24)) by omega]
                  exact region_split (n1 := ccsOff + 24) (n2 := outCap - (ccsOff + 24)) (by omega)
                rw [hsp] at hmTr
                obtain ⟨sealedAl, hSeal, hSealLen⟩ :=
                  seal_alert_ok_len c keys (UInt64.ofBitVec ctx.hs.write_aead.seq)
                    (UInt8.ofNat (alert.toNat % 256)) (by simpa using hseq)
                refine ⟨ctx.hs, tailCtx ⋆ trRest ⋆
                  region (outPtr + BitVec.ofNat 64 (ccsOff + 24)) (outCap - (ccsOff + 24)) ⋆ Eq mR,
                  hHsV, hVtab, ?_⟩
                rw [ite_eq_right ha0, ite_eq_right hseq]
                obtain ⟨hNR, hCcs6⟩ := hNullRes ⟨hOutNN, hLenNN, ha0⟩
                refine ⟨c, keys, hNR, hCcs6, hInv, by framecalc using hmTr, ?_⟩
                rw [alert_byte_eq, hSeal]
                intro m' hm'
                refine ⟨rfl, ?_⟩
                have hhsEq : hsAfterSrvFailEmit ctx.hs alert outPtr outLenPtr =
                    hsFailClosed (if sendCcs then ctx.hs.set_ccs_sent 1#8 else ctx.hs)
                      alert := by
                  unfold hsAfterSrvFailEmit
                  by_cases hsc : sendCcs
                  · simp [hOutNN, hLenNN, ha0, hsc, sendCcs]
                  · have : ¬ (outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
                        ctx.hs.write_aead.ctx.aead ≠ 0#64 ∧ ctx.hs.is_server = 0#8 ∧
                        ctx.hs.ccs_sent = 0#8 ∧ ctx.hs.in_handshake ≠ 0#8) := by
                      intro ⟨_, _, _, a, b, d⟩; exact hsc ⟨a, b, d⟩
                    simp [this, hsc]
                have hBsEq : srvFailEmitBytes ctx.hs alert (decide (allowP ≠ 0#8))
                    (some (c, keys)) = (if sendCcs then compatCcsRecord else []) ++ sealedAl := by
                  unfold srvFailEmitBytes
                  rw [ite_eq_left ha0]
                  dsimp only
                  have hSeal' : tlsRecordSealBssl c keys (UInt64.ofBitVec ctx.hs.write_aead.seq)
                      [2, UInt8.ofNat (alert.toNat % 256)] ssl3RtAlert 0 = .ok sealedAl := hSeal
                  rw [hSeal']; rfl
                have hBsLen : ((if sendCcs then compatCcsRecord else []) ++ sealedAl).length =
                    ccsOff + 24 := by
                  rw [List.length_append, hSealLen]; dsimp only [ccsOff]
                  split <;> rfl
                have hNotMax : ¬ (ctx.hs.write_aead.ctx.aead ≠ 0#64 ∧
                    ctx.hs.write_aead.seq = 0xffffffffffffffff#64) := fun h => hseq h.2
                have hOutEq : SrvFailEmitOutMem ctx.hs alert (decide (allowP ≠ 0#8))
                    (some (c, keys)) outPtr outLenPtr outCap oldOutLen =
                    (Eq (((if sendCcs then compatCcsRecord else []) ++ sealedAl).At outPtr) ⋆
                      region (outPtr + BitVec.ofNat 64 (ccsOff + 24)) (outCap - (ccsOff + 24)) ⋆
                      cell64 outLenPtr (BitVec.ofNat 64 (ccsOff + 24))) := by
                  unfold SrvFailEmitOutMem
                  rw [ite_eq_right hnull, ite_eq_right hNotMax, hBsEq]
                  dsimp only; rw [hBsLen]
                rw [hhsEq, hOutEq]
                fperm hm'
      · cases hrc
        sym =>
          fsteps_nogrp
          ftactic => exact finish m1 hm1

#assert_std3 fsm_fail_emit_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
