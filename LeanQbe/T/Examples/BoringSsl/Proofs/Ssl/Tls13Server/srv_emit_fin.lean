/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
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
# WP Soundness Proof for `srv_emit_fin`
(`Proofs.Ssl.Tls13Server.srv_emit_fin`)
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
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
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

private theorem out_add_ne_zero_fin {outWire pos outCap : BitVec 64}
    (hNN : outWire ≠ 0#64) (hMax : outWire.toNat + outCap.toNat < 2 ^ 64)
    (hLe : pos.toNat ≤ outCap.toNat) : outWire + pos ≠ 0#64 := by
  intro h0
  have h1 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : outWire.toNat + pos.toNat < 2 ^ 64)] at h1
  have hwn : outWire.toNat ≠ 0 := fun hz => hNN (BitVec.eq_of_toNat_eq hz)
  have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
  omega

private theorem srvWlim_lt_pow64_fin (hs : SSL_HANDSHAKE) : srvWlim hs < 2 ^ 64 := by
  unfold srvWlim; split
  · exact (hs.hs_buf - hs.work_buf).isLt
  · exact hs.work_cap.isLt

private theorem region1_to_cell_fin (p : BitVec 64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 1 ⋆ F) m) : ∃ b : UInt8, (cell (t := i8) p b.toBitVec ⋆ F) m := by
  obtain ⟨bs, hbs, hm1⟩ := region_sep_elim hm
  match bs, hbs with
  | [b], _ => exact ⟨b, by rw [byte_At_eq_cell_i8] at hm1; exact hm1⟩

private theorem region_fin_split (p : BitVec 64) (wlim : Nat) (hle : 52 ≤ wlim)
    (hmax : wlim ≤ 2 ^ 64) :
    region p wlim =
      (region p 1 ⋆ region (p + 1#64) 3 ⋆ region (p + 4#64) 48 ⋆
       region (p + 52#64) (wlim - 52)) := by
  have hsum : ([1, 3, 48, wlim - 52] : List Nat).sum = wlim := by
    simp only [List.sum_cons, List.sum_nil]; omega
  conv => lhs; rw [← hsum, ← regionList_eq p _ (by omega)]
  dsimp only [regionList]
  simp only [sep_emp, BitVec.add_assoc, sep_assoc,
    show (1#64 : BitVec 64) + 3#64 = 4#64 from rfl,
    show (4#64 : BitVec 64) + 48#64 = 52#64 from rfl]

private theorem fin_msg_pack (p : BitVec 64) (sfin : List UInt8) (hmax : sfin.length ≤ 48) :
    (cell (t := i8) p 20#8 ⋆ Eq ((u24BeBytes (BitVec.ofNat 64 sfin.length)).At (p + 1#64)) ⋆
     Eq (sfin.At (p + 4#64))) = Eq ((srvFinMsgBytes sfin).At p) := by
  have hb : u24BeBytes (BitVec.ofNat 64 sfin.length) = encodeU24BE sfin.length := by
    simp [u24BeBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sfin.length < 2 ^ 64)]
  have hfl : ([[20], encodeU24BE sfin.length, sfin] : List (List UInt8)).flatten =
      srvFinMsgBytes sfin := by
    simp [srvFinMsgBytes]
  have hL : (srvFinMsgBytes sfin).length = 4 + sfin.length := by
    simp [srvFinMsgBytes, encodeU24BE]; omega
  rw [hb]
  change _ = bytes p (srvFinMsgBytes sfin)
  rw [← hfl, ← bytesList_eq p _ (by rw [hfl, hL]; omega)]
  dsimp only [bytesList]
  have hl24 : (encodeU24BE sfin.length).length = 3 := rfl
  simp only [cell_i8_eq_bytes, hl24, sep_emp, BitVec.add_assoc, sep_assoc]
  rfl

public theorem srv_emit_fin_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFinMac : Γ.Has "bssl_tls13_finished_mac" (bsslTls13FinishedMacSpec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hPut24 : Γ.Has "flt_put_u24" fltPutU24Spec)
    (hAppend : Γ.Has "srv_append_sealed" (srvAppendSealedSpec ro)) :
    ∀ xs m Q X, srvEmitFinSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ srv_emit_fin_body xs m Q X := by
  rintro ⟨ctxPtr, outWire, outLenPtr, outCap, ⟨⟩⟩ m Q X
    ⟨ctx, bt, cid?, hsBufBs, trBuf, th, pos0, c, keys, R,
     ⟨hCtxV, hVtab, hPos0Le, hOutLenNN, hOutNN, hOutNoOv, hWbNN, hTr, hErrF, hMdEq, hAead,
      hm, hDisj⟩, hCapNoOv, hWlim52, hCiphEq, hHlenC, hgh, hMaxHash, hSpec⟩
  let _ := hMemzero
  have hHsV := ctxPtrValid_hsPtrValid hCtxV
  have hWlimLt := srvWlim_lt_pow64_fin ctx.hs
  let wmsg := ctx.hs.work_buf
  let wlim := srvWlim ctx.hs
  let tailCtx : Mem 64 → Prop := Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))
  have hSwEq : SrvWorkMem ctx.hs hsBufBs = (region wmsg wlim ⋆ HsBufMem ctx.hs hsBufBs) := by
    rw [SrvWorkMem, ite_eq_right hWbNN]
  have hmA : ((region wmsg wlim ⋆ cell64 outLenPtr pos0) ⋆ (Eq (ctx.At ctxPtr) ⋆
      (HsBufMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
       region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆ R))) m := by
    rw [hSwEq] at hm; fperm hm
  obtain ⟨mWL, mFix, huWL, hdWL, hWL, hFix⟩ := sep_iff.mp hmA
  obtain ⟨_, mRest, huC, hdC, rfl, hRest⟩ := sep_iff.mp hFix
  have hdFix : mFix.inter ro.mem = ∅ := inter_of_union_right (huWL ▸ hDisj)
  have hmDisjOf : ∀ m' : Mem 64,
      (region wmsg wlim ⋆ region outLenPtr 8 ⋆ Eq (ctx.At ctxPtr) ⋆ Eq mRest) m' →
      m'.inter ro.mem = ∅ := fun m' hm' => by
    have hm1' : ((region wmsg wlim ⋆ region outLenPtr 8) ⋆
        (Eq (ctx.At ctxPtr) ⋆ Eq mRest)) m' := by fperm hm'
    obtain ⟨m1, m2, hu', _, h1, h2⟩ := sep_iff.mp hm1'
    obtain ⟨mW0, mL0, hu0, _, hW0, hL0⟩ := sep_iff.mp hWL
    have hdWL0 := inter_of_union_left (huWL ▸ hDisj); rw [← hu0] at hdWL0
    obtain ⟨mW1, mL1, hu1, _, hW1, hL1⟩ := sep_iff.mp h1
    obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp h2
    rw [← hu', ← hu1, ← hu2]
    have hdW1 : mW1.inter ro.mem = ∅ := by
      obtain ⟨a0, ha0, rfl⟩ := hW0; obtain ⟨a1, ha1, rfl⟩ := hW1
      exact at_inter_empty_of_len_eq (ha0.trans ha1.symm) (inter_of_union_left hdWL0)
    have hdL1 : mL1.inter ro.mem = ∅ := by
      obtain ⟨b1, hb1, rfl⟩ := hL1
      have h0 : (Int.toBytes 8 pos0.toInt).At outLenPtr = mL0 := hL0
      rw [← h0] at hdWL0
      exact at_inter_empty_of_len_eq ((Int.toBytes_length 8 _).trans hb1.symm)
        (inter_of_union_right hdWL0)
    have hdC2 : (ctx.At ctxPtr).inter ro.mem = ∅ := inter_of_union_left (huC ▸ hdFix)
    have hdR2 : mRest.inter ro.mem = ∅ := inter_of_union_right (huC ▸ hdFix)
    exact inter_union_empty (inter_union_empty hdW1 hdL1) (inter_union_empty hdC2 hdR2)
  have hUnpackRest : ∀ (P : Mem 64 → Prop) m',
      (P ⋆ Eq mRest) m' →
      (P ⋆ (HsBufMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆ R)) m' :=
    fun _ _ h => sep_mono_r (fun _ (heq : mRest = _) => heq ▸ hRest) h
  have hWsp := region_fin_split wmsg wlim hWlim52 (by omega)
  have hmWork : (Eq (ctx.At ctxPtr) ⋆ region wmsg 1 ⋆ region (wmsg + 1#64) 3 ⋆
      region (wmsg + 4#64) 48 ⋆ region (wmsg + 52#64) (wlim - 52) ⋆
      cell64 outLenPtr pos0 ⋆ Eq mRest) m := by
    have h0 : ((region wmsg wlim ⋆ cell64 outLenPtr pos0) ⋆
        (Eq (ctx.At ctxPtr) ⋆ Eq mRest)) m :=
      sep_iff.mpr ⟨mWL, mFix, huWL, hdWL, hWL,
        sep_iff.mpr ⟨ctx.At ctxPtr, mRest, huC, hdC, rfl, rfl⟩⟩
    rw [hWsp] at h0; fperm h0
  obtain ⟨c0, hmC⟩ := region1_to_cell_fin wmsg (by fperm hmWork)
  clear hmWork hmA hm
  have hdl48 : c.hash.digestLen ≤ 48 := by cases c <;> decide
  have hHlenEq : BitVec.ofNat 64 c.hash.digestLen = BitVec.setWidth 64 ctx.hs.hash_len := by
    apply BitVec.eq_of_toNat_eq
    rw [hHlenC, bv_zext_toNat (by decide : 8 ≤ 64), BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h48Sp : region (wmsg + 4#64) 48 =
      (region (wmsg + 4#64) c.hash.digestLen ⋆
       region (wmsg + 4#64 + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen)) := by
    conv => lhs; rw [show (48 : Nat) = c.hash.digestLen + (48 - c.hash.digestLen) by omega]
    exact region_split (by omega)
  let sfin := Spec.ksFinishedMac (hsToKsState c ctx.hs) true th
  have hsfinL : sfin.length = c.hash.digestLen := tls13FinishedVerifyData_length _ _ _
  have hfinMsgL : (srvFinMsgBytes sfin).length = 4 + c.hash.digestLen := by
    simp [srvFinMsgBytes, encodeU24BE, hsfinL]; omega
  have h4AddNat : (4#64 + BitVec.ofNat 64 c.hash.digestLen).toNat = 4 + c.hash.digestLen := by
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wpRoInd, srv_emit_fin_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1 hDisj1
      refine ⟨_, X, hFinMac _ m1 _ X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
      dsimp only [bsslTls13FinishedMacSpec, vals, Arg.val]
      rw [show BitVec.signExtend 64 (4 : BitVec 32) = 4#64 from by decide]
      have hm1Hs : (Eq (ctx.hs.At ctxPtr) ⋆
          (tailCtx ⋆ cell (t := i8) wmsg c0.toBitVec ⋆ region (wmsg + 1#64) 3 ⋆
           region (wmsg + 4#64) 48 ⋆ region (wmsg + 52#64) (wlim - 52) ⋆
           cell64 outLenPtr 0#64 ⋆ Eq mRest)) m1 := by
        rw [flt_ctx_split_hs] at hm1; fperm hm1
      refine ⟨ctx.hs, bt, cid?, _, hHsV, hDisj1, hm1Hs, hTr.1, ?_⟩
      rw [hCiphEq]; dsimp only
      refine ⟨hHlenC, ?_⟩
      rw [hgh]; dsimp only
      let R_mac : Mem 64 → Prop :=
        tailCtx ⋆ cell (t := i8) wmsg c0.toBitVec ⋆ region (wmsg + 1#64) 3 ⋆
        region (wmsg + 4#64 + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen) ⋆
        region (wmsg + 52#64) (wlim - 52) ⋆ Eq mRest
      refine ⟨hMdEq, R_mac, ?_, fun m2 hm2 => ?_⟩
      · dsimp only [R_mac, tailCtx]
        rw [flt_ctx_split_hs, h48Sp] at hm1; framecalc using hm1
      · have ht1 : decide ((1 : BitVec 32) ≠ 0#32) = true := by decide
        rw [ht1] at hm2
        have hm2' : (Eq (ctx.At ctxPtr) ⋆ cell (t := i8) wmsg c0.toBitVec ⋆
            region (wmsg + 1#64) 3 ⋆ Eq (sfin.At (wmsg + 4#64)) ⋆
            region (wmsg + 4#64 + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen) ⋆
            region (wmsg + 52#64) (wlim - 52) ⋆
            cell64 outLenPtr (BitVec.ofNat 64 c.hash.digestLen) ⋆ Eq mRest) m2 := by
          rw [flt_ctx_split_hs]; dsimp only [R_mac] at hm2; fperm hm2
        clear hm2 hm1Hs hm1
        sym =>
          fstep using hm2'
          fsteps
          ftactic =>
            rename_i m3 hm3
            refine ⟨_, X, hPut24 _ m3 _ X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
            dsimp only [fltPutU24Spec, chpPutU24Spec, vals, Arg.val]
            rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 from by decide]
            refine ⟨_, by fperm hm3, fun m4 hm4 => ?_⟩
            have hDisj4 : m4.inter ro.mem = ∅ := by
              refine hmDisjOf m4 ?_
              rw [hWsp, h48Sp]
              have hl24 : (u24BeBytes (BitVec.ofNat 64 c.hash.digestLen)).length = 3 :=
                u24BeBytes_length _
              framecalc using hm4
            have hWfinSp : region wmsg wlim =
                (region wmsg (4 + c.hash.digestLen) ⋆
                 region (wmsg + BitVec.ofNat 64 (4 + c.hash.digestLen))
                   (wlim - (4 + c.hash.digestLen))) := by
              conv => lhs; rw [show wlim = (4 + c.hash.digestLen) +
                (wlim - (4 + c.hash.digestLen)) by omega]
              exact region_split (by omega)
            have hTailFin : region (wmsg + BitVec.ofNat 64 (4 + c.hash.digestLen))
                (wlim - (4 + c.hash.digestLen)) =
                (region (wmsg + 4#64 + BitVec.ofNat 64 c.hash.digestLen)
                   (48 - c.hash.digestLen) ⋆
                 region (wmsg + 52#64) (wlim - 52)) := by
              have hsum : ([48 - c.hash.digestLen, wlim - 52] : List Nat).sum =
                  wlim - (4 + c.hash.digestLen) := by
                simp only [List.sum_cons, List.sum_nil]; omega
              rw [← hsum, ← regionList_eq (wmsg + BitVec.ofNat 64 (4 + c.hash.digestLen)) _
                (by omega)]
              dsimp only [regionList]
              rw [sep_emp,
                show wmsg + BitVec.ofNat 64 (4 + c.hash.digestLen) =
                  wmsg + 4#64 + BitVec.ofNat 64 c.hash.digestLen by rw [← bv64_add_ofNat],
                show wmsg + 4#64 + BitVec.ofNat 64 c.hash.digestLen +
                  BitVec.ofNat 64 (48 - c.hash.digestLen) = wmsg + 52#64 by
                  rw [bv64_add_ofNat, show c.hash.digestLen + (48 - c.hash.digestLen) = 48 by
                    omega, BitVec.add_assoc]; rfl]
            have hm4Fin : (Eq (ctx.hs.At ctxPtr) ⋆ tailCtx ⋆
                Eq ((srvFinMsgBytes sfin).At wmsg) ⋆
                region (wmsg + BitVec.ofNat 64 (4 + c.hash.digestLen))
                  (wlim - (4 + c.hash.digestLen)) ⋆
                HsBufMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
                region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆
                cell64 outLenPtr pos0 ⋆ R) m4 := by
              have h1 : ((Eq (ctx.At ctxPtr) ⋆ Eq ((srvFinMsgBytes sfin).At wmsg) ⋆
                  region (wmsg + BitVec.ofNat 64 (4 + c.hash.digestLen))
                    (wlim - (4 + c.hash.digestLen)) ⋆ cell64 outLenPtr pos0) ⋆ Eq mRest) m4 := by
                rw [← fin_msg_pack wmsg sfin (by omega), hTailFin, hsfinL]
                framecalc using hm4
              have h2 := hUnpackRest _ m4 h1
              rw [flt_ctx_split_hs] at h2; fperm h2
            let F_fin : Mem 64 → Prop :=
              tailCtx ⋆ Eq ((srvFinMsgBytes sfin).At wmsg) ⋆
              region (wmsg + BitVec.ofNat 64 (4 + c.hash.digestLen))
                (wlim - (4 + c.hash.digestLen)) ⋆ HsBufMem ctx.hs hsBufBs ⋆ R
            have hFinRead : TrFrameBytesReadable ro m4 F_fin wmsg (srvFinMsgBytes sfin) := by
              intro mr hmr; exact ⟨_, by fperm hmr⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                refine ⟨_, X, hAppend _ m4 _ X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
                dsimp only [srvAppendSealedSpec, vals, Arg.val]
                rw [show (4 : BitVec 64) = 4#64 from rfl]
                refine ⟨ctx.hs, bt, cid?, srvFinMsgBytes sfin, trBuf, pos0, c, keys, F_fin,
                  hHsV, hsAeadVtablesRo_of_disj hVtab hDisj4,
                  by rw [hfinMsgL, h4AddNat], hPos0Le, by rw [h4AddNat]; omega,
                  hOutLenNN, out_add_ne_zero_fin hOutNN hOutNoOv hPos0Le, fun _ => hWbNN, hTr,
                  hErrF, hMdEq, by rw [hfinMsgL]; omega, hAead, by fperm hm4Fin,
                  fun _ => hFinRead, hDisj4, ?_⟩
                have hsfinDef : sfin = tls13FinishedVerifyData c.hash
                    (hkdfExpandLabel c.hash
                      ((c0ArrToByteList ctx.hs.server_handshake_secret).take c.hash.digestLen)
                      labelFinished [] c.hash.digestLen) th := rfl
                dsimp only at hSpec
                rw [← hsfinDef] at hSpec
                rw [h4AddNat, ← hfinMsgL]
                by_cases hCap1 : outCap.toNat < pos0.toNat + (srvFinMsgBytes sfin).length + 32
                · rw [ite_eq_left hCap1]
                  rw [ite_eq_left hCap1] at hSpec
                  have hm4Rec : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                      TrBufMem ctx.hs.transcript trBuf ⋆
                      region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆
                      cell64 outLenPtr pos0 ⋆ R) m4 := by
                    rw [flt_ctx_split_hs, hSwEq, hWfinSp]
                    dsimp only [tailCtx] at hm4Fin
                    framecalc using hm4Fin
                  exact hSpec ctx trBuf m4 (srvHsCorePreserved_refl ctx.hs) rfl rfl rfl hDisj4
                    (hsAeadVtablesRo_of_disj hVtab hDisj4) hTr.2.1 hm4Rec
                · rw [ite_eq_right hCap1]
                  rw [ite_eq_right hCap1] at hSpec
                  cases hSeal : tlsRecordSealBssl c keys (UInt64.ofBitVec ctx.hs.write_aead.seq)
                      (srvFinMsgBytes sfin) ssl3RtHandshake 0 with
                  | error al =>
                    rw [hSeal] at hSpec; dsimp only at hSpec ⊢
                    intro hs1 trBuf1 m5 hCore1 hDisj5 hTr1 hVtab5 hm5
                    let ctx1 := ctx.set_hs hs1
                    have hm5Rec : (Eq (ctx1.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                        TrBufMem ctx.hs.transcript trBuf1 ⋆
                        region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆
                        cell64 outLenPtr pos0 ⋆ R) m5 := by
                      rw [← flt_ctx_repack_hs, hSwEq, hWfinSp]
                      dsimp only [F_fin, tailCtx] at hm5
                      framecalc using hm5
                    exact hSpec ctx1 trBuf1 m5 hCore1 rfl rfl rfl hDisj5 hVtab5 hTr1.2.1 hm5Rec
                  | ok finRec =>
                    rw [hSeal] at hSpec; dsimp only at hSpec ⊢
                    intro hs1 trBuf1 m5 hCore1 hDisj5 hTr1 hSeq1 hAead1 hVtab5 hm5
                    let ctx1 := ctx.set_hs hs1
                    have hm5Rec : (Eq (ctx1.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                        TrBufMem ctx.hs.transcript trBuf1 ⋆ Eq (finRec.At (outWire + pos0)) ⋆
                        region (outWire + (pos0 + BitVec.ofNat 64 finRec.length))
                          (outCap.toNat - (pos0 + BitVec.ofNat 64 finRec.length).toNat) ⋆
                        cell64 outLenPtr (pos0 + BitVec.ofNat 64 finRec.length) ⋆ R) m5 := by
                      rw [← flt_ctx_repack_hs, hSwEq, hWfinSp]
                      dsimp only [F_fin, tailCtx] at hm5
                      framecalc using hm5
                    exact hSpec ctx1 trBuf1 m5 hCore1 rfl rfl rfl hDisj5 hTr1 hSeq1 hAead1 hVtab5
                      hm5Rec

#assert_std3 srv_emit_fin_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
