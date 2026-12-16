/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.FlightHelpers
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
# WP Soundness Proof for `srv_append_sealed`
(`Proofs.Ssl.Tls13Server.srv_append_sealed`)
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

private theorem mem_empty_inter (r : Mem 64) : (∅ : Mem 64).inter r = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  change ((∅ : Mem 64) ∩ r)[k]? = (∅ : Mem 64)[k]?
  simp

private theorem sep_eq_to_R {P R : Mem 64 → Prop} {mR m : Mem 64} (hR : R mR)
    (hm : (P ⋆ Eq mR) m) : (P ⋆ R) m :=
  sep_mono_r (fun _ (heq : mR = _) => heq ▸ hR) hm

private theorem msg_trFrameBytesReadable {ro : RoState} {m mR : Mem 64} {P : Mem 64 → Prop}
    {msgPtr mlen : BitVec 64} {msgBs : List UInt8}
    (hL : msgBs.length = mlen.toNat)
    (hMsg : mlen ≠ 0#64 → ∃ R', (Eq (msgBs.At msgPtr) ⋆ R') mR) :
    TrFrameBytesReadable ro m (P ⋆ Eq mR) msgPtr msgBs := by
  intro mr hmr
  by_cases hz : mlen = 0#64
  · have hnil : msgBs = [] := List.eq_nil_of_length_eq_zero (by rw [hL, hz]; rfl)
    exact ⟨Eq mr, by rw [hnil, list_At_nil_eq_empty, eq_empty_eq_emp, emp_sep]⟩
  · obtain ⟨R', hR'⟩ := hMsg hz
    obtain ⟨m1, m2, hu, hd, h1, rfl⟩ := sep_iff.mp hmr
    have hcomb : (P ⋆ (Eq (msgBs.At msgPtr) ⋆ R')) mr := sep_iff.mpr ⟨m1, mR, hu, hd, h1, hR'⟩
    exact ⟨P ⋆ R', by fperm hcomb⟩

private theorem msg_frameBytesReadable {ro : RoState} {m mR : Mem 64} {P : Mem 64 → Prop}
    {msgPtr mlen : BitVec 64} {msgBs : List UInt8}
    (hL : msgBs.length = mlen.toNat)
    (hMsg : mlen ≠ 0#64 → ∃ R', (Eq (msgBs.At msgPtr) ⋆ R') mR) :
    FrameBytesReadable ro m (P ⋆ Eq mR) msgPtr msgBs :=
  Or.inl (msg_trFrameBytesReadable (ro := ro) (m := m) hL hMsg)

private theorem msg_no_alias_out {m mR : Mem 64} {P : Mem 64 → Prop}
    {msgPtr mlen outPtr : BitVec 64} {msgBs : List UInt8} {totLen : Nat}
    (hL : msgBs.length = mlen.toNat) (hTot : totLen < 2 ^ 64)
    (hm : (region outPtr totLen ⋆ P ⋆ Eq mR) m)
    (hMsg : mlen ≠ 0#64 → ∃ R', (Eq (msgBs.At msgPtr) ⋆ R') mR) :
    recBuffersAlias msgPtr mlen outPtr (BitVec.ofNat 64 totLen) = false := by
  by_cases hz : mlen = 0#64
  · simp [recBuffersAlias, hz]
  · have htotN : (BitVec.ofNat 64 totLen).toNat = totLen := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTot]
    obtain ⟨R', hR'⟩ := hMsg hz
    have hmA : ((region outPtr totLen ⋆ P) ⋆ Eq mR) m := by fperm hm
    have h1 : ((region outPtr totLen ⋆ P) ⋆ (Eq (msgBs.At msgPtr) ⋆ R')) m :=
      sep_mono_r (fun _ (heq : mR = _) => heq ▸ hR') hmA
    have hreg : ((region outPtr totLen ⋆ P) ⋆ (region msgPtr mlen.toNat ⋆ R')) m :=
      sep_mono_r (fun _ h => sep_mono (fun m1 (heq : msgBs.At msgPtr = m1) =>
        ⟨msgBs, hL, heq.symm⟩) h) h1
    have hm' : (region msgPtr mlen.toNat ⋆ region outPtr (BitVec.ofNat 64 totLen).toNat ⋆
        (P ⋆ R')) m := by rw [htotN]; fperm hreg
    exact recBuffersAlias_false_of_sep hm'

private theorem sep_disj_after_tr_upd {hsPtr outWire savedLen outLenPtr : BitVec 64}
    {hs hs1 : SSL_HANDSHAKE} {trBuf trBuf1 : List UInt8} {outRem : Nat} {mR m m1 roMem : Mem 64}
    (hLenEq : hs.transcript.buffer ≠ 0#64 → trBuf1.length = trBuf.length)
    (hDisj : m.inter roMem = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
      region (outWire + savedLen) outRem ⋆ cell64 outLenPtr savedLen ⋆ Eq mR) m)
    (hm1 : (Eq (hs1.At hsPtr) ⋆ TrBufMem hs.transcript trBuf1 ⋆
      region (outWire + savedLen) outRem ⋆ cell64 outLenPtr savedLen ⋆ Eq mR) m1) :
    m1.inter roMem = ∅ := by
  have hmA : (Eq (hs.At hsPtr) ⋆ (TrBufMem hs.transcript trBuf ⋆
      (region (outWire + savedLen) outRem ⋆ (cell64 outLenPtr savedLen ⋆ Eq mR)))) m := by fperm hm
  have hm1A : (Eq (hs1.At hsPtr) ⋆ (TrBufMem hs.transcript trBuf1 ⋆
      (region (outWire + savedLen) outRem ⋆ (cell64 outLenPtr savedLen ⋆ Eq mR)))) m1 := by
    fperm hm1
  obtain ⟨_, m2345, hu1, _, rfl, hm2345⟩ := sep_iff.mp hmA
  obtain ⟨mT, m345, hu2, _, hT, hm345⟩ := sep_iff.mp hm2345
  obtain ⟨mO, m45, hu3, _, hO, hm45⟩ := sep_iff.mp hm345
  obtain ⟨mL, _, hu4, _, hL, rfl⟩ := sep_iff.mp hm45
  rw [← hu1] at hDisj
  have hdH := inter_of_union_left hDisj
  have hd2345 := inter_of_union_right hDisj; rw [← hu2] at hd2345
  have hdT := inter_of_union_left hd2345
  have hd345 := inter_of_union_right hd2345; rw [← hu3] at hd345
  have hdO := inter_of_union_left hd345
  have hd45 := inter_of_union_right hd345; rw [← hu4] at hd45
  have hdL := inter_of_union_left hd45; have hdR := inter_of_union_right hd45
  obtain ⟨_, m2345', hu1', _, rfl, hm2345'⟩ := sep_iff.mp hm1A
  obtain ⟨mT1, m345', hu2', _, hT1, hm345'⟩ := sep_iff.mp hm2345'
  obtain ⟨mO1, m45', hu3', _, hO1, hm45'⟩ := sep_iff.mp hm345'
  obtain ⟨mL1, _, hu4', _, hL1, rfl⟩ := sep_iff.mp hm45'
  rw [← hu1', ← hu2', ← hu3', ← hu4']
  have hdH1 : (hs1.At hsPtr).inter roMem = ∅ :=
    at_inter_empty_of_len_eq
      ((SSL_HANDSHAKE.toBytes_length hs).trans (SSL_HANDSHAKE.toBytes_length hs1).symm) hdH
  have hdT1 : mT1.inter roMem = ∅ := by
    by_cases hb0 : hs.transcript.buffer = 0#64
    · rw [TrBufMem, ite_eq_left hb0] at hT1; rw [emp_iff.mp hT1]; exact mem_empty_inter roMem
    · rw [TrBufMem, ite_eq_right hb0] at hT hT1; rw [← hT] at hdT; rw [← hT1]
      exact at_inter_empty_of_len_eq (hLenEq hb0).symm hdT
  have hdO1 : mO1.inter roMem = ∅ := by
    obtain ⟨b0, hl0, rfl⟩ := hO; obtain ⟨b1, hl1, rfl⟩ := hO1
    exact at_inter_empty_of_len_eq (hl0.trans hl1.symm) hdO
  have hdL1 : mL1.inter roMem = ∅ := by
    rw [← hL] at hdL; rw [← hL1]; exact at_inter_empty_of_len_eq rfl hdL
  exact inter_union_empty hdH1
    (inter_union_empty hdT1 (inter_union_empty hdO1 (inter_union_empty hdL1 hdR)))

private theorem sep_disj_after_cell64_store {p v1 v2 : BitVec 64} {P : Mem 64 → Prop}
    {m1 m2 roMem : Mem 64} (hDisj1 : m1.inter roMem = ∅)
    (hm1 : (cell64 p v1 ⋆ P) m1) (hm2 : m2 = storeMem m1 i64 p v2) :
    m2.inter roMem = ∅ := by
  obtain ⟨mL, mRest, hu, hd, hL, _⟩ := sep_iff.mp hm1
  have h1 : (cell64 p v1 ⋆ Eq mRest) m1 := sep_iff.mpr ⟨mL, mRest, hu, hd, hL, rfl⟩
  have hst := store_cell64 v2 h1
  obtain ⟨mL', _, hu', _, hL', rfl⟩ := sep_iff.mp (hm2 ▸ hst.2)
  rw [← hu] at hDisj1; rw [← hu']
  have h1d : (Int.toBytes 8 v1.toInt).At p = mL := hL
  have h2d : (Int.toBytes 8 v2.toInt).At p = mL' := hL'
  rw [← h1d] at hDisj1; rw [← h2d]
  exact inter_union_empty
    (at_inter_empty_of_len_eq ((Int.toBytes_length 8 _).trans (Int.toBytes_length 8 _).symm)
      (inter_of_union_left hDisj1))
    (inter_of_union_right hDisj1)

private theorem sep_disj_after_seal {hsPtr outWire savedLen outLenPtr outLen' outCap : BitVec 64}
    {hs1 hs2 : SSL_HANDSHAKE} {trBuf1 recBs : List UInt8} {mR m1 m2 roMem : Mem 64}
    (hOut' : outLen' = savedLen + BitVec.ofNat 64 recBs.length)
    (hNoOv : savedLen.toNat + recBs.length ≤ outCap.toNat)
    (hDisj1 : m1.inter roMem = ∅)
    (hm1 : (Eq (hs1.At hsPtr) ⋆ TrBufMem hs1.transcript trBuf1 ⋆
      region (outWire + savedLen) (outCap.toNat - savedLen.toNat) ⋆
      cell64 outLenPtr savedLen ⋆ Eq mR) m1)
    (hm2 : (Eq (hs2.At hsPtr) ⋆ TrBufMem hs1.transcript trBuf1 ⋆
      Eq (recBs.At (outWire + savedLen)) ⋆
      region (outWire + outLen') (outCap.toNat - outLen'.toNat) ⋆
      cell64 outLenPtr outLen' ⋆ Eq mR) m2) :
    m2.inter roMem = ∅ := by
  have hOut'Nat : outLen'.toNat = savedLen.toNat + recBs.length := by
    rw [hOut', BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := outCap.isLt; omega),
      Nat.mod_eq_of_lt (by have := outCap.isLt; omega)]
  have hOutReg : (Eq (hs2.At hsPtr) ⋆ TrBufMem hs1.transcript trBuf1 ⋆
      region (outWire + savedLen) (outCap.toNat - savedLen.toNat) ⋆
      cell64 outLenPtr outLen' ⋆ Eq mR) m2 := by
    have hsp : outCap.toNat - savedLen.toNat = recBs.length + (outCap.toNat - outLen'.toNat) := by
      omega
    have haddr : outWire + savedLen + BitVec.ofNat 64 recBs.length = outWire + outLen' := by
      rw [hOut', BitVec.add_assoc]
    have h1 := srv_region_merge_eq (p := outWire + savedLen) (bs := recBs)
      (rem := outCap.toNat - outLen'.toNat) (by have := outCap.isLt; omega)
      (by rw [haddr]; fperm hm2)
    rw [← hsp] at h1; fperm h1
  have hm1A : (Eq (hs1.At hsPtr) ⋆ (TrBufMem hs1.transcript trBuf1 ⋆
      (region (outWire + savedLen) (outCap.toNat - savedLen.toNat) ⋆
        (cell64 outLenPtr savedLen ⋆ Eq mR)))) m1 := by fperm hm1
  have hm2A : (Eq (hs2.At hsPtr) ⋆ (TrBufMem hs1.transcript trBuf1 ⋆
      (region (outWire + savedLen) (outCap.toNat - savedLen.toNat) ⋆
        (cell64 outLenPtr outLen' ⋆ Eq mR)))) m2 := by fperm hOutReg
  obtain ⟨_, m2345, hu1, _, rfl, hm2345⟩ := sep_iff.mp hm1A
  obtain ⟨mT, m345, hu2, _, hT, hm345⟩ := sep_iff.mp hm2345
  obtain ⟨mO, m45, hu3, _, hO, hm45⟩ := sep_iff.mp hm345
  obtain ⟨mL, _, hu4, _, hL, rfl⟩ := sep_iff.mp hm45
  rw [← hu1] at hDisj1
  have hdH := inter_of_union_left hDisj1
  have hd2345 := inter_of_union_right hDisj1; rw [← hu2] at hd2345
  have hdT := inter_of_union_left hd2345
  have hd345 := inter_of_union_right hd2345; rw [← hu3] at hd345
  have hdO := inter_of_union_left hd345
  have hd45 := inter_of_union_right hd345; rw [← hu4] at hd45
  have hdL := inter_of_union_left hd45; have hdR := inter_of_union_right hd45
  obtain ⟨_, m2345', hu1', _, rfl, hm2345'⟩ := sep_iff.mp hm2A
  obtain ⟨mT1, m345', hu2', _, hT1, hm345'⟩ := sep_iff.mp hm2345'
  obtain ⟨mO1, m45', hu3', _, hO1, hm45'⟩ := sep_iff.mp hm345'
  obtain ⟨mL1, _, hu4', _, hL1, rfl⟩ := sep_iff.mp hm45'
  rw [← hu1', ← hu2', ← hu3', ← hu4']
  have hdH1 : (hs2.At hsPtr).inter roMem = ∅ :=
    at_inter_empty_of_len_eq
      ((SSL_HANDSHAKE.toBytes_length hs1).trans (SSL_HANDSHAKE.toBytes_length hs2).symm) hdH
  have hdT1 : mT1.inter roMem = ∅ := by
    by_cases hb0 : hs1.transcript.buffer = 0#64
    · rw [TrBufMem, ite_eq_left hb0] at hT1; rw [emp_iff.mp hT1]; exact mem_empty_inter roMem
    · rw [TrBufMem, ite_eq_right hb0] at hT hT1; rw [← hT] at hdT; rwa [← hT1]
  have hdO1 : mO1.inter roMem = ∅ := by
    obtain ⟨b0, hl0, rfl⟩ := hO; obtain ⟨b1, hl1, rfl⟩ := hO1
    exact at_inter_empty_of_len_eq (hl0.trans hl1.symm) hdO
  have hdL1 : mL1.inter roMem = ∅ := by
    rw [← hL] at hdL; rw [← hL1]
    exact at_inter_empty_of_len_eq
      ((Int.toBytes_length 8 _).trans (Int.toBytes_length 8 _).symm) hdL
  exact inter_union_empty hdH1
    (inter_union_empty hdT1 (inter_union_empty hdO1 (inter_union_empty hdL1 hdR)))

public theorem srv_append_sealed_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro))
    (hSeal : Γ.Has "bssl_tls_seal_record" (bsslTlsSealRecordSpec ro)) :
    ∀ xs m Q X, srvAppendSealedSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ srv_append_sealed_body xs m Q X := by
  rintro ⟨hsPtr, msgPtr, mlen, outWire, outLenPtr, outCap, ⟨⟩⟩ m Q X
    ⟨hs, bt, cid?, msgBs, trBuf, savedLen, c, keys, R,
     hHsV, hVtab, hMsgL, hSavedLe, hNoOv, hOutLenNN, hOutNN, hMsgNN,
     hTr, hErrF, hMdEq, hMaxHash, hAead, hm, hMsgDisj, hDisj, hSpec⟩
  dsimp only [Func.wpRoInd, srv_append_sealed_body]
  have hSumNat : (savedLen + mlen + 32#64).toNat = savedLen.toNat + mlen.toNat + 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega : savedLen.toNat + mlen.toNat < 2 ^ 64), Nat.mod_eq_of_lt hNoOv]
  by_cases hTooBig : outCap.toNat < savedLen.toNat + mlen.toNat + 32
  · rw [ite_eq_left hTooBig] at hSpec
    have hUlt : BitVec.ult outCap (savedLen + mlen + 32#64) = true := by
      rw [BitVec.ult, decide_eq_true_eq, hSumNat]; exact hTooBig
    sym =>
      fstep using hm
      fsteps_nogrp
  · rw [ite_eq_right hTooBig] at hSpec
    have hFit : savedLen.toNat + mlen.toNat + 32 ≤ outCap.toNat := Nat.le_of_not_lt hTooBig
    have hUlt : BitVec.ult outCap (savedLen + mlen + 32#64) = false := by
      rw [BitVec.ult, decide_eq_false_iff_not, hSumNat]; exact hTooBig
    have hmA : ((Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
        region (outWire + savedLen) (outCap.toNat - savedLen.toNat) ⋆
        cell64 outLenPtr savedLen) ⋆ R) m := by fperm hm
    obtain ⟨mA, mR, huR, hdR, hmA', hR⟩ := sep_iff.mp hmA
    have hm0 : (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
        region (outWire + savedLen) (outCap.toNat - savedLen.toNat) ⋆
        cell64 outLenPtr savedLen ⋆ Eq mR) m := by
      have h1 : ((Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
          region (outWire + savedLen) (outCap.toNat - savedLen.toNat) ⋆
          cell64 outLenPtr savedLen) ⋆ Eq mR) m := sep_iff.mpr ⟨mA, mR, huR, hdR, hmA', rfl⟩
      fperm h1
    have hMsg : mlen ≠ 0#64 → ∃ R', (Eq (msgBs.At msgPtr) ⋆ R') mR :=
      fun hnz => hMsgDisj hnz mR hR
    have hTrCapEq : hs.transcript.buffer_cap = BitVec.ofNat 64 bt.bufferCap :=
      (hs_transcript_fields_of_srvTrWf hTr).1
    have hHsSp := hs_split_transcript hsPtr hs (by fperm hm0 : (Eq (hs.At hsPtr) ⋆ _) m)
    let R_tr : Mem 64 → Prop :=
      Eq ((hs.toBytes.drop 296).At (hsPtr + 296#64)) ⋆
      Eq ((hs.toBytes.take 48).At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
      region (outWire + savedLen) (outCap.toNat - savedLen.toNat) ⋆
      cell64 outLenPtr savedLen ⋆ Eq mR
    have hTrMem : (TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer ⋆ R_tr) m :=
      sep_mono (fun m_ (heq : hs.transcript.At (hsPtr + 48#64) = m_) => heq ▸ hTr.1)
        (by fperm hHsSp)
    sym =>
      fstep using hm0
      fsteps_nogrp
      ftactic =>
        refine ⟨_, X, hTrUpd _ m _ X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
        dsimp only [bsslTranscriptUpdateSpec, vals, Arg.val]
        rw [show (48 : BitVec 64) = 48#64 from rfl]
        refine ⟨bt, cid?, hs.transcript.buffer, R_tr, ?_⟩
        rw [hErrF, ite_eq_right (by decide), hMdEq]
        refine ⟨msgBs, hMsgL, hMaxHash, hDisj, hTrMem,
          msg_trFrameBytesReadable hMsgL hMsg, fun m1 hm1 => ?_⟩
        obtain ⟨tr1, hbp1, hbc1, _, hTr1, hm1'⟩ := srvTrWf_repack_transcript
          (bt' := (bt.update msgBs).2) (cid?' := cid?) (trBuf' := trBuf)
          (fun h0 => by
            have hc : (bt.update msgBs).2.bufferCap = bt.bufferCap := by
              simp [BufferedTranscript.update, hErrF, hMdEq]
            rw [hc]; exact hTr.2.2.1 h0)
          (fun hnn => by
            have hc : (bt.update msgBs).2.bufferCap = bt.bufferCap := by
              simp [BufferedTranscript.update, hErrF, hMdEq]
            rw [hc]; exact trBuf_len_eq_cap hTr hnn)
          (fun hnn => by
            have hbEq : (bt.update msgBs).2.buffer = bt.buffer := by
              simp [BufferedTranscript.update, hErrF, hMdEq]
            rw [hbEq]; exact hTr.2.2.2 hnn)
          (by fperm hm1)
        let hs1 := hs.set_transcript tr1
        have hCapSame : hs1.transcript.buffer_cap = hs.transcript.buffer_cap := by
          change tr1.buffer_cap = hs.transcript.buffer_cap
          have hc : (bt.update msgBs).2.bufferCap = bt.bufferCap := by
            simp [BufferedTranscript.update, hErrF, hMdEq]
          rw [hbc1, hc, hTrCapEq]
        have hCore1 : SrvHsCorePreserved hs1 hs :=
          ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hbp1, hCapSame, rfl⟩,
           srvHsMetaPreserved_refl hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hDisj1 : m1.inter ro.mem = ∅ :=
          sep_disj_after_tr_upd (fun _ => rfl) hDisj hm0 (by fperm hm1')
        have hVtab1 : HsAeadVtablesRo ro m1 hs1 := hsAeadVtablesRo_of_disj hVtab hDisj1
        have hWaEq : hs1.write_aead = hs.write_aead := rfl
        have hWaNN : hsPtr + 904#64 ≠ 0#64 := ptr_add_ne_zero hHsV.1 hHsV.2 (by decide)
        have hNoNull : ¬ (hsPtr + 904#64 = 0#64 ∨ outWire + savedLen = 0#64 ∨
            outLenPtr = 0#64 ∨ (msgPtr = 0#64 ∧ mlen ≠ 0#64)) := by
          intro h; rcases h with h | h | h | ⟨h1, h2⟩
          · exact hWaNN h
          · exact hOutNN h
          · exact hOutLenNN h
          · exact hMsgNN h2 h1
        have hm1F : (Eq (hs1.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
            region (outWire + savedLen) (outCap.toNat - savedLen.toNat) ⋆
            cell64 outLenPtr savedLen ⋆ Eq mR) m1 := by fperm hm1'
        clear hm1 hm1' hHsSp hTrMem
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m2 hm2 hDisj2
            have hWaSp := hs_split_write_aead hsPtr hs1
              (by fperm hm2 : (Eq (hs1.At hsPtr) ⋆ _) m2)
            refine ⟨_, X, hSeal _ m2 _ X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
            dsimp only [bsslTlsSealRecordSpec, vals, Arg.val]
            rw [show (904 : BitVec 64) = 904#64 from rfl,
              show (22 : BitVec 64) = 22#64 from rfl, ite_eq_right hNoNull]
            refine ⟨hs1.write_aead, _, by fperm hWaSp, ?_⟩
            obtain ⟨hInv, hEvpV⟩ := hAead
            have hAeadNN : hs1.write_aead.ctx.aead ≠ 0#64 := hWaEq ▸ hInv.2.2.2.1
            by_cases hseqMax : hs1.write_aead.seq = 0xffffffffffffffff#64
            · rw [ite_eq_left (Or.inl hseqMax)]
              clear hWaSp
              sym =>
                fsteps_nogrp
                tactic =>
                  rename_i m3 hm3 hDisj3
                  have hm3R : (Eq (hs1.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
                      region (outWire + savedLen) (outCap.toNat - savedLen.toNat) ⋆
                      cell64 outLenPtr savedLen ⋆ R) m3 := by
                    have h1 := sep_eq_to_R hR (by framecalc using hm3 :
                      ((Eq (hs1.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
                        region (outWire + savedLen) (outCap.toNat - savedLen.toNat) ⋆
                        cell64 outLenPtr savedLen) ⋆ Eq mR) m3)
                    fperm h1
                  have hSeqErr : tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq)
                      msgBs ssl3RtHandshake 0 = .error sslAdInternalError := by
                    unfold tlsRecordSealBssl
                    have hEq : UInt64.ofBitVec hs.write_aead.seq = UInt64.ofNat (2 ^ 64 - 1) := by
                      apply UInt64.toBitVec_inj.mp; rw [← hWaEq, hseqMax]; decide
                    simp [hEq]
                  rw [hSeqErr] at hSpec; dsimp only at hSpec
                  have hAl80 : -(sslAdInternalError.toBitVec.setWidth 32) = -80#32 := by decide
                  rw [hAl80] at hSpec
                  exact hSpec hs1 trBuf m3 hCore1 hDisj3 hTr1
                    (hsAeadVtablesRo_of_disj hVtab1 hDisj3) hm3R
            · have hNot1 : ¬ (hs1.write_aead.seq = 0xffffffffffffffff#64 ∨
                  BitVec.setWidth 8 (22#64 &&& 0xff#64) = 0#8 ∨
                  hs1.write_aead.ctx.aead = 0#64) := by
                intro h; rcases h with h | h | h
                · exact hseqMax h
                · revert h; decide
                · exact hAeadNN h
              rw [ite_eq_right hNot1, show (22#64 : BitVec 64) >>> 8 = 0#64 from by decide]
              by_cases hOv : 16384 < mlen.toNat
              · rw [ite_eq_left (Or.inl hOv)]
                clear hWaSp
                sym =>
                  fsteps_nogrp
                  tactic =>
                    rename_i m3 hm3 hDisj3
                    have hm3R : (Eq (hs1.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
                        region (outWire + savedLen) (outCap.toNat - savedLen.toNat) ⋆
                        cell64 outLenPtr savedLen ⋆ R) m3 := by
                      have h1 := sep_eq_to_R hR (by framecalc using hm3 :
                        ((Eq (hs1.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
                          region (outWire + savedLen) (outCap.toNat - savedLen.toNat) ⋆
                          cell64 outLenPtr savedLen) ⋆ Eq mR) m3)
                      fperm h1
                    have hOvErr : tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq)
                        msgBs ssl3RtHandshake 0 = .error sslAdRecordOverflow := by
                      unfold tlsRecordSealBssl
                      have hSeqNe : ¬ UInt64.ofBitVec hs.write_aead.seq =
                          UInt64.ofNat (2 ^ 64 - 1) := by
                        intro h; apply hseqMax; rw [hWaEq]
                        have := congrArg UInt64.toBitVec h; exact this.trans (by decide)
                      have hgt : msgBs.length + 1 + 0 > tls13MaxInnerPlainLen := by
                        dsimp only [tls13MaxInnerPlainLen]; omega
                      simp [show ¬ UInt64.ofBitVec hs.write_aead.seq = 18446744073709551615 from
                        hSeqNe, ssl3RtHandshake, hgt]
                    rw [hOvErr] at hSpec; dsimp only at hSpec
                    have hAl22 : -(sslAdRecordOverflow.toBitVec.setWidth 32) = -22#32 := by decide
                    rw [hAl22] at hSpec
                    exact hSpec hs1 trBuf m3 hCore1 hDisj3 hTr1
                      (hsAeadVtablesRo_of_disj hVtab1 hDisj3) hm3R
              · have hNotOv : ¬ (16384 < mlen.toNat ∨
                    16384 - mlen.toNat < (0#64 : BitVec 64).toNat) := by simp; omega
                rw [ite_eq_right hNotOv]
                let totalLen : Nat := 5 + (mlen.toNat + 1 + (0#64 : BitVec 64).toNat) + 16
                have hTotEq : totalLen = mlen.toNat + 22 := by dsimp only [totalLen]; simp; omega
                have hRemSp : region (outWire + savedLen) (outCap.toNat - savedLen.toNat) =
                    (region (outWire + savedLen) totalLen ⋆
                     region (outWire + savedLen + BitVec.ofNat 64 totalLen)
                       (outCap.toNat - savedLen.toNat - totalLen)) := by
                  conv =>
                    lhs
                    rw [show outCap.toNat - savedLen.toNat =
                      totalLen + (outCap.toNat - savedLen.toNat - totalLen) by omega]
                  exact region_split (by have := outCap.isLt; omega)
                have hm2Sp : (Eq (hs1.write_aead.At (hsPtr + 904#64)) ⋆
                    region (outWire + savedLen) totalLen ⋆ region outLenPtr 8 ⋆
                    ((Eq ((hs1.toBytes.drop 1512).At (hsPtr + 1512#64)) ⋆
                      Eq ((hs1.toBytes.take 904).At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
                      region (outWire + savedLen + BitVec.ofNat 64 totalLen)
                        (outCap.toNat - savedLen.toNat - totalLen)) ⋆ Eq mR)) m2 := by
                  rw [hRemSp] at hWaSp; framecalc using hWaSp
                have hNoAlias : recBuffersAlias msgPtr mlen (outWire + savedLen)
                    (BitVec.ofNat 64 totalLen) = false :=
                  msg_no_alias_out hMsgL (by omega) (by fperm hm2Sp) hMsg
                rw [hNoAlias, ite_eq_right (by decide)]
                have hSealOk : tlsRecordSealBssl c keys (UInt64.ofBitVec hs1.write_aead.seq)
                    msgBs (UInt8.ofBitVec (BitVec.setWidth 8 (22#64 &&& 0xff#64)))
                    (0#64 : BitVec 64).toNat =
                    .ok (tls13RecordSeal c keys (UInt64.ofBitVec hs1.write_aead.seq)
                      msgBs ssl3RtHandshake 0) := by
                  unfold tlsRecordSealBssl
                  have hSeqNe : ¬ UInt64.ofBitVec hs1.write_aead.seq =
                      UInt64.ofNat (2 ^ 64 - 1) := by
                    intro h; apply hseqMax
                    have := congrArg UInt64.toBitVec h; exact this.trans (by decide)
                  have hLe : ¬ (msgBs.length + 1 + 0 > tls13MaxInnerPlainLen) := by
                    dsimp only [tls13MaxInnerPlainLen]; omega
                  have hct : UInt8.ofBitVec (BitVec.setWidth 8 (22#64 &&& 0xff#64)) =
                      ssl3RtHandshake := by decide
                  rw [hct]; simp [show ¬ UInt64.ofBitVec hs1.write_aead.seq =
                    18446744073709551615 from hSeqNe, ssl3RtHandshake, hLe]
                refine ⟨c, keys, msgBs, _, hWaEq ▸ hInv, hDisj2, hWaEq ▸ hEvpV, hMsgL, hm2Sp,
                  msg_frameBytesReadable hMsgL hMsg, ?_⟩
                rw [hSealOk]
                intro m3 hm3
                let sealed := tls13RecordSeal c keys (UInt64.ofBitVec hs1.write_aead.seq)
                  msgBs ssl3RtHandshake 0
                have hSealedL : sealed.length = mlen.toNat + 22 := by
                  rw [tls13RecordSeal_length, hMsgL]
                let wa2 := hs1.write_aead.set_seq (hs1.write_aead.seq + 1#64)
                let hs2 := hs1.set_write_aead wa2
                have hm3' : (Eq (hs2.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
                    Eq (sealed.At (outWire + savedLen)) ⋆
                    region (outWire + savedLen + BitVec.ofNat 64 totalLen)
                      (outCap.toNat - savedLen.toNat - totalLen) ⋆
                    cell64 outLenPtr (BitVec.ofNat 64 totalLen) ⋆ Eq mR) m3 := by
                  have h1 := hs_repack_write_aead hsPtr hs1 wa2 (by fperm hm3)
                  fperm h1
                have hCore2 : SrvHsCorePreserved hs2 hs :=
                  srvHsCorePreserved_trans (srvHsCorePreserved_refl hs1) hCore1
                have hTr2 : SrvTrWf ro hsPtr hs2 (bt.update msgBs).2 cid? trBuf := hTr1
                have hAead2 : SrvAeadState ro hs2.write_aead (some (c, keys)) :=
                  srvAeadState_set_seq (hs1.write_aead.seq + 1#64) (hWaEq ▸ ⟨hInv, hEvpV⟩)
                let outLen2 := savedLen + BitVec.ofNat 64 totalLen
                have hOut2Nat : outLen2.toNat = savedLen.toNat + totalLen := by
                  dsimp only [outLen2]
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega)]
                have hOut2Addr : outWire + savedLen + BitVec.ofNat 64 totalLen =
                    outWire + outLen2 := by dsimp only [outLen2]; rw [BitVec.add_assoc]
                have hOut2Rem : outCap.toNat - savedLen.toNat - totalLen =
                    outCap.toNat - outLen2.toNat := by omega
                clear hm3
                sym =>
                  fsteps_nogrp
                  tactic =>
                    rename_i m4 hm4
                    have hBufEq1 : hs1.transcript.buffer = hs.transcript.buffer := hbp1
                    have hm4Eq : (Eq (hs2.At hsPtr) ⋆ TrBufMem hs1.transcript trBuf ⋆
                        Eq (sealed.At (outWire + savedLen)) ⋆
                        region (outWire + outLen2) (outCap.toNat - outLen2.toNat) ⋆
                        cell64 outLenPtr outLen2 ⋆ Eq mR) m4 := by
                      rw [TrBufMem, hBufEq1, ← TrBufMem, ← hOut2Addr, ← hOut2Rem]
                      framecalc using hm4
                    have hDisj4 : m4.inter ro.mem = ∅ :=
                      sep_disj_after_seal (by rw [hSealedL, ← hTotEq]) (by omega) hDisj1
                        (by rw [TrBufMem, hBufEq1, ← TrBufMem]; exact hm1F) hm4Eq
                    have hVtab4 : HsAeadVtablesRo ro m4 hs2 :=
                      ⟨fun hr => ⟨hDisj4, (hVtab1.1 hr).2⟩, fun _ => ⟨hDisj4, hAead2.2⟩⟩
                    have hm4R : (Eq (hs2.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
                        Eq (sealed.At (outWire + savedLen)) ⋆
                        region (outWire + outLen2) (outCap.toNat - outLen2.toNat) ⋆
                        cell64 outLenPtr outLen2 ⋆ R) m4 := by
                      have h1 := sep_eq_to_R hR (by
                        rw [TrBufMem, hBufEq1, ← TrBufMem] at hm4Eq; fperm hm4Eq :
                        ((Eq (hs2.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
                          Eq (sealed.At (outWire + savedLen)) ⋆
                          region (outWire + outLen2) (outCap.toNat - outLen2.toNat) ⋆
                          cell64 outLenPtr outLen2) ⋆ Eq mR) m4)
                      fperm h1
                    have hSealOk0 : tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq)
                        msgBs ssl3RtHandshake 0 = .ok sealed := by
                      rw [← hWaEq]; exact hSealOk
                    rw [hSealOk0] at hSpec
                    have hOut2Eq : outLen2 = savedLen + BitVec.ofNat 64 sealed.length := by
                      dsimp only [outLen2]; rw [hSealedL, ← hTotEq]
                    rw [hOut2Eq] at hm4R
                    exact hSpec hs2 trBuf m4 hCore2 hDisj4 hTr2 rfl hAead2 hVtab4 hm4R

#assert_std3 srv_append_sealed_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
