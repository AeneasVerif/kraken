/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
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
# WP Soundness Proof for `srv_emit_cv`
(`Proofs.Ssl.Tls13Server.srv_emit_cv`)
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
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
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

private theorem sep_eq_to_R_cv {P R : Mem 64 → Prop} {mR m : Mem 64} (hR : R mR)
    (hm : (P ⋆ Eq mR) m) : (P ⋆ R) m :=
  sep_mono_r (fun _ (heq : mR = _) => heq ▸ hR) hm

private theorem out_add_ne_zero_cv {outWire pos outCap : BitVec 64}
    (hNN : outWire ≠ 0#64) (hMax : outWire.toNat + outCap.toNat < 2 ^ 64)
    (hLe : pos.toNat ≤ outCap.toNat) : outWire + pos ≠ 0#64 := by
  intro h0
  have h1 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : outWire.toNat + pos.toNat < 2 ^ 64)] at h1
  have hwn : outWire.toNat ≠ 0 := fun hz => hNN (BitVec.eq_of_toNat_eq hz)
  have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
  omega

private theorem srvWlim_lt_pow64_cv (hs : SSL_HANDSHAKE) : srvWlim hs < 2 ^ 64 := by
  unfold srvWlim; split
  · exact (hs.hs_buf - hs.work_buf).isLt
  · exact hs.work_cap.isLt

private theorem region_cv_split (p : BitVec 64) (wlim : Nat) (hle : 274 ≤ wlim)
    (hmax : wlim ≤ 2 ^ 64) :
    region p wlim =
      (region p 4 ⋆ region (p + 4#64) 2 ⋆ region (p + 6#64) 2 ⋆
       region (p + 8#64) 64 ⋆ region (p + 72#64) 56 ⋆
       region (p + 128#64) 146 ⋆ region (p + 274#64) (wlim - 274)) := by
  have hsum : ([4, 2, 2, 64, 56, 146, wlim - 274] : List Nat).sum = wlim := by
    simp only [List.sum_cons, List.sum_nil]; omega
  conv => lhs; rw [← hsum, ← regionList_eq p _ (by omega)]
  dsimp only [regionList]
  simp only [sep_emp, BitVec.add_assoc, sep_assoc,
    show (4#64 : BitVec 64) + 2#64 = 6#64 from rfl,
    show (6#64 : BitVec 64) + 2#64 = 8#64 from rfl,
    show (8#64 : BitVec 64) + 64#64 = 72#64 from rfl,
    show (72#64 : BitVec 64) + 56#64 = 128#64 from rfl,
    show (128#64 : BitVec 64) + 146#64 = 274#64 from rfl]

private theorem region4_to_cells (p : BitVec 64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 4 ⋆ F) m) :
    ∃ b0 b1 b2 b3 : UInt8,
      (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec ⋆
       cell (t := i8) (p + 2#64) b2.toBitVec ⋆ cell (t := i8) (p + 3#64) b3.toBitVec ⋆ F) m := by
  obtain ⟨bs, hbs, hm1⟩ := region_sep_elim hm
  match bs, hbs with
  | [b0, b1, b2, b3], _ =>
    refine ⟨b0, b1, b2, b3, ?_⟩
    change (bytes p [b0, b1, b2, b3] ⋆ F) m at hm1
    rw [bytes_cons_eq_cell_i8 p b0 [b1, b2, b3] (by simp),
      bytes_cons_eq_cell_i8 (p + 1#64) b1 [b2, b3] (by simp),
      bytes_cons_eq_cell_i8 (p + 1#64 + 1#64) b2 [b3] (by simp),
      bytes_cons_eq_cell_i8 (p + 1#64 + 1#64 + 1#64) b3 [] (by simp),
      bytes_nil_eq_emp, sep_emp] at hm1
    simp only [BitVec.add_assoc] at hm1; fperm hm1

private theorem cv_msg_pack (p : BitVec 64) (sig64 : List UInt8) (hL : sig64.length = 64) :
    (cell (t := i8) p 15#8 ⋆ cell (t := i8) (p + 1#64) 0#8 ⋆
     cell (t := i8) (p + 2#64) 0#8 ⋆ cell (t := i8) (p + 3#64) 68#8 ⋆
     Eq ((u16BeBytes 0x0807#16).At (p + 4#64)) ⋆
     Eq ((u16BeBytes 64#16).At (p + 6#64)) ⋆
     Eq (sig64.At (p + 8#64))) =
    Eq ((srvCvMsgBytes sig64).At p) := by
  have hfl : ([[15], [0], [0], [68], encodeU16BE 0x0807, encodeU16BE 64, sig64] :
      List (List UInt8)).flatten = srvCvMsgBytes sig64 := by
    simp [srvCvMsgBytes, List.append_assoc]
  have hcvL : (srvCvMsgBytes sig64).length = 72 := by
    simp [srvCvMsgBytes, encodeU16BE, hL]
  change _ = bytes p (srvCvMsgBytes sig64)
  rw [← hfl, ← bytesList_eq p _ (by rw [hfl, hcvL]; decide)]
  dsimp only [bytesList, u16BeBytes]
  have hl16 : ∀ n, (encodeU16BE n).length = 2 := fun _ => rfl
  simp only [cell_i8_eq_bytes, List.length_singleton, hl16, sep_emp, BitVec.add_assoc, sep_assoc,
    show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl,
    show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl,
    show (3#64 : BitVec 64) + 1#64 = 4#64 from rfl,
    show (4#64 : BitVec 64) + 2#64 = 6#64 from rfl,
    show (6#64 : BitVec 64) + 2#64 = 8#64 from rfl]
  rfl

private theorem certVerifySigInput_length (isSrv : Bool) (th : List UInt8) :
    (certVerifySigInput isSrv th).length = 98 + th.length := by
  have hS : (Crypto.CbsCbb.asciiBytes "TLS 1.3, server CertificateVerify").length = 33 := by decide
  have hC : (Crypto.CbsCbb.asciiBytes "TLS 1.3, client CertificateVerify").length = 33 := by decide
  unfold certVerifySigInput
  cases isSrv <;> simp [hS, hC] <;> omega

private theorem bt_getHash_length {bt : BufferedTranscript} {h : Tls13Hash} {th : List UInt8}
    (hmd : bt.md? = some h) (hgh : bt.getHash = some th) : th.length = h.digestLen := by
  unfold BufferedTranscript.getHash at hgh
  split at hgh; · cases hgh
  rw [hmd] at hgh; simp at hgh; rw [← hgh]; exact h.hash_length _

public theorem srv_emit_cv_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSigIn : Γ.Has "bssl_tls13_cert_verify_sig_input" (bsslTls13CertVerifySigInputSpec ro))
    (hEdSign : Γ.Has "bssl_ed25519_sign" (bsslEd25519SignSpec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hPut16 : Γ.Has "flt_put_u16" fltPutU16Spec)
    (hAppend : Γ.Has "srv_append_sealed" (srvAppendSealedSpec ro)) :
    ∀ xs m Q X, srvEmitCvSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ srv_emit_cv_body xs m Q X := by
  rintro ⟨ctxPtr, outWire, outLenPtr, outCap, ⟨⟩⟩ m Q X
    ⟨ctx, bt, cid?, hsBufBs, trBuf, th, pos0, c, keys, R,
     ⟨hCtxV, hVtab, hPos0Le, hOutLenNN, hOutNN, hOutNoOv, hWbNN, hTr, hErrF, hMdEq, hAead,
      hm, hDisj⟩, hCapNoOv, hWlim274, hWbNoOv, hgh, hMaxHash, hSpec⟩
  have hHsV := ctxPtrValid_hsPtrValid hCtxV
  have hWlimLt := srvWlim_lt_pow64_cv ctx.hs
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
  have hWsp := region_cv_split wmsg wlim hWlim274 (by omega)
  have hmWork : (Eq (ctx.At ctxPtr) ⋆ region wmsg 4 ⋆ region (wmsg + 4#64) 2 ⋆
      region (wmsg + 6#64) 2 ⋆ region (wmsg + 8#64) 64 ⋆ region (wmsg + 72#64) 56 ⋆
      region (wmsg + 128#64) 146 ⋆ region (wmsg + 274#64) (wlim - 274) ⋆
      cell64 outLenPtr pos0 ⋆ Eq mRest) m := by
    have h0 : ((region wmsg wlim ⋆ cell64 outLenPtr pos0) ⋆
        (Eq (ctx.At ctxPtr) ⋆ Eq mRest)) m :=
      sep_iff.mpr ⟨mWL, mFix, huWL, hdWL, hWL,
        sep_iff.mpr ⟨ctx.At ctxPtr, mRest, huC, hdC, rfl, rfl⟩⟩
    rw [hWsp] at h0; fperm h0
  obtain ⟨c0, c1, c2, c3, hmC⟩ := region4_to_cells wmsg (by fperm hmWork)
  clear hmWork hmA hm
  have hthL : th.length = c.hash.digestLen := bt_getHash_length hMdEq hgh
  have hDigLe : c.hash.digestLen ≤ 48 := by cases c <;> decide
  have h146Sp : region (wmsg + 128#64) 146 =
      (region (wmsg + 128#64) (98 + c.hash.digestLen) ⋆
       region (wmsg + 128#64 + BitVec.ofNat 64 (98 + c.hash.digestLen))
         (146 - (98 + c.hash.digestLen))) := by
    conv => lhs; rw [show (146 : Nat) = (98 + c.hash.digestLen) + (146 - (98 + c.hash.digestLen))
      by omega]
    exact region_split (by omega)
  dsimp only [Func.wpRoInd, srv_emit_cv_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1 hDisj1
      refine ⟨_, X, hSigIn _ m1 _ X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
      dsimp only [bsslTls13CertVerifySigInputSpec, vals, Arg.val]
      rw [show BitVec.signExtend 64 (128 : BitVec 32) = 128#64 from by decide]
      have hm1Hs : (Eq (ctx.hs.At ctxPtr) ⋆
          (tailCtx ⋆ cell (t := i8) wmsg c0.toBitVec ⋆ cell (t := i8) (wmsg + 1#64) c1.toBitVec ⋆
           cell (t := i8) (wmsg + 2#64) c2.toBitVec ⋆ cell (t := i8) (wmsg + 3#64) c3.toBitVec ⋆
           region (wmsg + 4#64) 2 ⋆ region (wmsg + 6#64) 2 ⋆ region (wmsg + 8#64) 64 ⋆
           region (wmsg + 72#64) 56 ⋆ region (wmsg + 128#64) 146 ⋆
           region (wmsg + 274#64) (wlim - 274) ⋆ cell64 outLenPtr 0#64 ⋆ Eq mRest)) m1 := by
        rw [flt_ctx_split_hs] at hm1; fperm hm1
      refine ⟨ctx.hs, bt, cid?, _, hHsV, hm1Hs, hTr.1, ?_⟩
      rw [hgh]; dsimp only
      have hm1Sig : (Eq (ctx.hs.At ctxPtr) ⋆ region (wmsg + 128#64) (98 + c.hash.digestLen) ⋆
          region outLenPtr 8 ⋆
          (tailCtx ⋆ cell (t := i8) wmsg c0.toBitVec ⋆
           cell (t := i8) (wmsg + 1#64) c1.toBitVec ⋆
           cell (t := i8) (wmsg + 2#64) c2.toBitVec ⋆
           cell (t := i8) (wmsg + 3#64) c3.toBitVec ⋆
           region (wmsg + 4#64) 2 ⋆ region (wmsg + 6#64) 2 ⋆
           region (wmsg + 8#64) 64 ⋆ region (wmsg + 72#64) 56 ⋆
           region (wmsg + 128#64 + BitVec.ofNat 64 (98 + c.hash.digestLen))
             (146 - (98 + c.hash.digestLen)) ⋆
           region (wmsg + 274#64) (wlim - 274) ⋆ Eq mRest)) m1 := by
        dsimp only [tailCtx]
        rw [flt_ctx_split_hs, h146Sp] at hm1; framecalc using hm1
      refine ⟨c.hash, _, hMdEq, hDisj1, hm1Sig, fun m2 hm2 => ?_⟩
      have hm2Ctx : (Eq (ctx.At ctxPtr) ⋆
          Eq ((certVerifySigInput true th).At (wmsg + 128#64)) ⋆
          region (wmsg + 128#64 + BitVec.ofNat 64 (98 + c.hash.digestLen))
            (146 - (98 + c.hash.digestLen)) ⋆
          cell (t := i8) wmsg c0.toBitVec ⋆ cell (t := i8) (wmsg + 1#64) c1.toBitVec ⋆
          cell (t := i8) (wmsg + 2#64) c2.toBitVec ⋆ cell (t := i8) (wmsg + 3#64) c3.toBitVec ⋆
          region (wmsg + 4#64) 2 ⋆ region (wmsg + 6#64) 2 ⋆
          region (wmsg + 8#64) 64 ⋆ region (wmsg + 72#64) 56 ⋆
          region (wmsg + 274#64) (wlim - 274) ⋆
          cell64 outLenPtr (BitVec.ofNat 64 (98 + c.hash.digestLen)) ⋆ Eq mRest) m2 := by
        rw [flt_ctx_split_hs]; fperm hm2
      clear hm2 hm1Sig hm1Hs hm1
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m3 hm3
          have hSeedNN : ctxPtr + 2768#64 ≠ 0#64 := ptr_add_ne_zero hCtxV.1 hCtxV.2 (by decide)
          have hW8NN : wmsg + 8#64 ≠ 0#64 := ptr_add_ne_zero hWbNN hWbNoOv (by decide)
          have hW128NN : wmsg + 128#64 ≠ 0#64 := ptr_add_ne_zero hWbNN hWbNoOv (by decide)
          have hEdNoNull : ¬ (ctxPtr + 2768#64 = 0#64 ∨ wmsg + 8#64 = 0#64 ∨
              (BitVec.ofNat 64 (98 + c.hash.digestLen) ≠ 0#64 ∧ wmsg + 128#64 = 0#64)) := by
            intro h; rcases h with h | h | ⟨_, h⟩
            · exact hSeedNN h
            · exact hW8NN h
            · exact hW128NN h
          obtain ⟨sig64, hSignEq, hSig64L⟩ :=
            ed25519SignSpec_some (seed := c0ArrToByteList ctx.cred.priv_seed)
              (msg := certVerifySigInput true th) (c0ArrToByteList_length _)
          have hSrvSig : srvEd25519Sign (c0ArrToByteList ctx.cred.priv_seed)
              (certVerifySigInput true th) = sig64 := srvEd25519Sign_eq hSignEq
          dsimp only at hSpec
          rw [hSrvSig] at hSpec
          refine ⟨_, X, hEdSign _ m3 _ X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
          dsimp only [bsslEd25519SignSpec, vals, Arg.val]
          rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from by decide, BitVec.add_zero,
            show BitVec.signExtend 64 (8 : BitVec 32) = 8#64 from by decide,
            show (2768 : BitVec 64) = 2768#64 from rfl,
            ite_eq_right hEdNoNull]
          let R_ed : Mem 64 → Prop :=
            Eq (ctx.At ctxPtr) ⋆ Eq ((certVerifySigInput true th).At (wmsg + 128#64)) ⋆
            region (wmsg + 128#64 + BitVec.ofNat 64 (98 + c.hash.digestLen))
              (146 - (98 + c.hash.digestLen)) ⋆
            cell (t := i8) wmsg c0.toBitVec ⋆ cell (t := i8) (wmsg + 1#64) c1.toBitVec ⋆
            cell (t := i8) (wmsg + 2#64) c2.toBitVec ⋆ cell (t := i8) (wmsg + 3#64) c3.toBitVec ⋆
            region (wmsg + 4#64) 2 ⋆ region (wmsg + 6#64) 2 ⋆ region (wmsg + 72#64) 56 ⋆
            region (wmsg + 274#64) (wlim - 274) ⋆ cell64 outLenPtr pos0 ⋆ Eq mRest
          refine ⟨c0ArrToByteList ctx.cred.priv_seed, certVerifySigInput true th, sig64, R_ed,
            c0ArrToByteList_length _,
            by rw [certVerifySigInput_length, hthL, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)],
            hSignEq, by dsimp only [R_ed]; fperm hm3,
            ctx_priv_seed_memReadable (by fperm hm3 :
              (Eq (ctx.At ctxPtr) ⋆ (Eq ((certVerifySigInput true th).At (wmsg + 128#64)) ⋆
                region (wmsg + 128#64 + BitVec.ofNat 64 (98 + c.hash.digestLen))
                  (146 - (98 + c.hash.digestLen)) ⋆
                cell (t := i8) wmsg c0.toBitVec ⋆ cell (t := i8) (wmsg + 1#64) c1.toBitVec ⋆
                cell (t := i8) (wmsg + 2#64) c2.toBitVec ⋆
                cell (t := i8) (wmsg + 3#64) c3.toBitVec ⋆
                region (wmsg + 4#64) 2 ⋆ region (wmsg + 6#64) 2 ⋆ region (wmsg + 8#64) 64 ⋆
                region (wmsg + 72#64) 56 ⋆ region (wmsg + 274#64) (wlim - 274) ⋆
                cell64 outLenPtr pos0 ⋆ Eq mRest)) m3),
            fun _ => ⟨Eq (ctx.At ctxPtr) ⋆
              region (wmsg + 128#64 + BitVec.ofNat 64 (98 + c.hash.digestLen))
                (146 - (98 + c.hash.digestLen)) ⋆
              cell (t := i8) wmsg c0.toBitVec ⋆ cell (t := i8) (wmsg + 1#64) c1.toBitVec ⋆
              cell (t := i8) (wmsg + 2#64) c2.toBitVec ⋆
              cell (t := i8) (wmsg + 3#64) c3.toBitVec ⋆
              region (wmsg + 4#64) 2 ⋆ region (wmsg + 6#64) 2 ⋆ region (wmsg + 8#64) 64 ⋆
              region (wmsg + 72#64) 56 ⋆ region (wmsg + 274#64) (wlim - 274) ⋆
              cell64 outLenPtr pos0 ⋆ Eq mRest, by fperm hm3⟩,
            fun m4 hm4 => ?_⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              refine ⟨_, X, hMemzero _ m4 _ X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
              dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
              rw [show (146 : BitVec 64) = 146#64 from rfl]
              have hm4SigReg : (region (wmsg + 128#64) 146 ⋆
                  (Eq (ctx.At ctxPtr) ⋆ Eq (sig64.At (wmsg + 8#64)) ⋆
                   cell (t := i8) wmsg c0.toBitVec ⋆ cell (t := i8) (wmsg + 1#64) c1.toBitVec ⋆
                   cell (t := i8) (wmsg + 2#64) c2.toBitVec ⋆
                   cell (t := i8) (wmsg + 3#64) c3.toBitVec ⋆
                   region (wmsg + 4#64) 2 ⋆ region (wmsg + 6#64) 2 ⋆
                   region (wmsg + 72#64) 56 ⋆ region (wmsg + 274#64) (wlim - 274) ⋆
                   cell64 outLenPtr pos0 ⋆ Eq mRest)) m4 := by
                rw [h146Sp]
                dsimp only [R_ed] at hm4
                have hSiL : (certVerifySigInput true th).length = 98 + c.hash.digestLen := by
                  rw [certVerifySigInput_length, hthL]
                framecalc using hm4
              refine ⟨_, hm4SigReg, fun m5 hm5 => ?_⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i m6 hm6
                  refine ⟨_, X, hPut16 _ m6 _ X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
                  dsimp only [fltPutU16Spec, chpPutU16Spec, vals, Arg.val]
                  rw [show BitVec.signExtend 64 (4 : BitVec 32) = 4#64 from by decide]
                  refine ⟨_, by fperm hm6, fun m7 hm7 => ?_⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ⟨_, X, hPut16 _ m7 _ X ?_, fun _ _ h => h, fun _ _ _ _ hx => hx⟩
                      dsimp only [fltPutU16Spec, chpPutU16Spec, vals, Arg.val]
                      rw [show BitVec.signExtend 64 (6 : BitVec 32) = 6#64 from by decide]
                      refine ⟨_, by fperm hm7, fun m8 hm8 => ?_⟩
                      rw [show BitVec.setWidth 16 (2055 : BitVec 32) = 0x0807#16 from by decide,
                        show BitVec.setWidth 16 (64 : BitVec 32) = 64#16 from by decide] at hm8
                      have hDisj8 : m8.inter ro.mem = ∅ := by
                        refine hmDisjOf m8 ?_
                        rw [hWsp]
                        have h16a : (u16BeBytes 0x0807#16).length = 2 := rfl
                        have h16b : (u16BeBytes 64#16).length = 2 := rfl
                        have h146 : (List.replicate (146#64).toNat (0 : UInt8)).length = 146 :=
                          List.length_replicate
                        framecalc using hm8
                      have hm8Cv : (Eq (ctx.hs.At ctxPtr) ⋆ tailCtx ⋆
                          Eq ((srvCvMsgBytes sig64).At wmsg) ⋆
                          region (wmsg + 72#64) (wlim - 72) ⋆
                          HsBufMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
                          region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆
                          cell64 outLenPtr pos0 ⋆ R) m8 := by
                        have hTailSp : region (wmsg + 72#64) (wlim - 72) =
                            (region (wmsg + 72#64) 56 ⋆ region (wmsg + 128#64) 146 ⋆
                             region (wmsg + 274#64) (wlim - 274)) := by
                          have hsum : ([56, 146, wlim - 274] : List Nat).sum = wlim - 72 := by
                            simp only [List.sum_cons, List.sum_nil]; omega
                          conv => lhs; rw [← hsum, ← regionList_eq (wmsg + 72#64) _ (by omega)]
                          dsimp only [regionList]
                          simp only [sep_emp, BitVec.add_assoc, sep_assoc,
                            show (72#64 : BitVec 64) + 56#64 = 128#64 from rfl,
                            show (128#64 : BitVec 64) + 146#64 = 274#64 from rfl]
                        have h1 : ((Eq (ctx.At ctxPtr) ⋆ Eq ((srvCvMsgBytes sig64).At wmsg) ⋆
                            region (wmsg + 72#64) (wlim - 72) ⋆ cell64 outLenPtr pos0) ⋆
                            Eq mRest) m8 := by
                          rw [← cv_msg_pack wmsg sig64 hSig64L, hTailSp]
                          have h146 : (List.replicate (146#64).toNat (0 : UInt8)).length = 146 :=
                            List.length_replicate
                          framecalc using hm8
                        have h2 := hUnpackRest _ m8 h1
                        rw [flt_ctx_split_hs] at h2; fperm h2
                      have hCvL : (srvCvMsgBytes sig64).length = 72 := by
                        simp [srvCvMsgBytes, encodeU16BE, hSig64L]
                      let F_cv : Mem 64 → Prop :=
                        tailCtx ⋆ Eq ((srvCvMsgBytes sig64).At wmsg) ⋆
                        region (wmsg + 72#64) (wlim - 72) ⋆ HsBufMem ctx.hs hsBufBs ⋆ R
                      have hCvRead : TrFrameBytesReadable ro m8 F_cv wmsg (srvCvMsgBytes sig64) :=
                        by intro mr hmr; exact ⟨_, by fperm hmr⟩
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine ⟨_, X, hAppend _ m8 _ X ?_, fun _ _ h => h,
                            fun _ _ _ _ hx => hx⟩
                          dsimp only [srvAppendSealedSpec, vals, Arg.val]
                          rw [show (72 : BitVec 64) = 72#64 from rfl,
                            show (72#64 : BitVec 64).toNat = 72 from rfl]
                          refine ⟨ctx.hs, bt, cid?, srvCvMsgBytes sig64, trBuf, pos0, c, keys,
                            F_cv, hHsV, hsAeadVtablesRo_of_disj hVtab hDisj8, hCvL, hPos0Le,
                            by omega, hOutLenNN, out_add_ne_zero_cv hOutNN hOutNoOv hPos0Le,
                            fun _ => hWbNN, hTr, hErrF, hMdEq, by rw [hCvL]; exact hMaxHash,
                            hAead, by fperm hm8Cv, fun _ => hCvRead, hDisj8, ?_⟩
                          have hW72Merge : region wmsg wlim =
                              (region wmsg 72 ⋆ region (wmsg + 72#64) (wlim - 72)) := by
                            conv => lhs; rw [show wlim = 72 + (wlim - 72) by omega]
                            exact region_split (by omega)
                          rw [show pos0.toNat + 72 + 32 = pos0.toNat + 104 by omega]
                          by_cases hCap1 : outCap.toNat < pos0.toNat + 104
                          · rw [ite_eq_left hCap1]
                            rw [ite_eq_left hCap1] at hSpec
                            have hm8Rec : (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                                TrBufMem ctx.hs.transcript trBuf ⋆
                                region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆
                                cell64 outLenPtr pos0 ⋆ R) m8 := by
                              rw [flt_ctx_split_hs, hSwEq, hW72Merge]
                              dsimp only [tailCtx] at hm8Cv
                              framecalc using hm8Cv
                            exact hSpec ctx trBuf m8 (srvHsCorePreserved_refl ctx.hs) rfl rfl rfl
                              hDisj8 (hsAeadVtablesRo_of_disj hVtab hDisj8) hTr.2.1 hm8Rec
                          · rw [ite_eq_right hCap1]
                            rw [ite_eq_right hCap1] at hSpec
                            cases hSeal : tlsRecordSealBssl c keys
                                (UInt64.ofBitVec ctx.hs.write_aead.seq) (srvCvMsgBytes sig64)
                                ssl3RtHandshake 0 with
                            | error al =>
                              rw [hSeal] at hSpec; dsimp only at hSpec ⊢
                              intro hs1 trBuf1 m9 hCore1 hDisj9 hTr1 hVtab9 hm9
                              let ctx1 := ctx.set_hs hs1
                              have hm9Rec : (Eq (ctx1.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                                  TrBufMem ctx.hs.transcript trBuf1 ⋆
                                  region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆
                                  cell64 outLenPtr pos0 ⋆ R) m9 := by
                                rw [← flt_ctx_repack_hs, hSwEq, hW72Merge]
                                dsimp only [F_cv, tailCtx] at hm9
                                framecalc using hm9
                              exact hSpec ctx1 trBuf1 m9 hCore1 rfl rfl rfl hDisj9 hVtab9 hTr1.2.1
                                hm9Rec
                            | ok cvRec =>
                              rw [hSeal] at hSpec; dsimp only at hSpec ⊢
                              intro hs1 trBuf1 m9 hCore1 hDisj9 hTr1 hSeq1 hAead1 hVtab9 hm9
                              let ctx1 := ctx.set_hs hs1
                              have hm9Rec : (Eq (ctx1.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                                  TrBufMem ctx.hs.transcript trBuf1 ⋆
                                  Eq (cvRec.At (outWire + pos0)) ⋆
                                  region (outWire + (pos0 + BitVec.ofNat 64 cvRec.length))
                                    (outCap.toNat - (pos0 + BitVec.ofNat 64 cvRec.length).toNat) ⋆
                                  cell64 outLenPtr (pos0 + BitVec.ofNat 64 cvRec.length) ⋆ R) m9 :=
                                by
                                  rw [← flt_ctx_repack_hs, hSwEq, hW72Merge]
                                  dsimp only [F_cv, tailCtx] at hm9
                                  framecalc using hm9
                              exact hSpec ctx1 trBuf1 m9 hCore1 rfl rfl rfl hDisj9 hTr1 hSeq1 hAead1
                                hVtab9 hm9Rec

#assert_std3 srv_emit_cv_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
