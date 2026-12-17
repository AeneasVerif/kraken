/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Helpers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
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
# FrameCalc V2.9 WP Proof of `bssl_tls13_srv_read_client_cert`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
open scoped LeanQbe.T.FC

private theorem rfcCert_empty_wire :
    RfcCertificate.empty.encodeMessage = [11, 0, 0, 4, 0, 0, 0, 0] := by
  decide

private theorem srv_cc_tr_to_struct {ro : RoState} {p : BitVec 64} {bt : BufferedTranscript}
    {cid? : Option Tls13Cipher} {bufPtr : BitVec 64} {h : Tls13Hash} {m : Mem 64}
    (hmd : bt.md? = some h) (herr : bt.err = false)
    (hm : TranscriptStructMem ro p bt cid? bufPtr m) :
    ∃ tr : SSL_TRANSCRIPT, tr.buffer = bufPtr ∧ m = tr.At p ∧
      TranscriptStructMem ro p bt cid? tr.buffer (tr.At p) := by
  dsimp only [TranscriptStructMem] at hm
  rw [hmd, herr] at hm
  rcases hm with ⟨hcap, hbl, c, mdPtr, hcid, hch, haddr, hmdNz, hmax, hmSep⟩
  rcases sep_iff.mp hmSep with ⟨mHdr, mHash, hu, hd, hHdr, hHash⟩
  obtain ⟨bs, hbsL, rfl⟩ := hashCtxMem_to_bytes h bt.hashedMsgs (p + 40#64) mHash hHash
  let tr : SSL_TRANSCRIPT :=
    { md := mdPtr
      active_hash_type := BitVec.ofNat 32 (cipherToId c).toNat
      error := 0#32
      buffer_len := BitVec.ofNat 64 bt.buffer.length
      buffer_cap := BitVec.ofNat 64 bt.bufferCap
      buffer := bufPtr
      hash := { _bytes := BitVec.ofInt 1664 (Int.ofBytes bs) } }
  have htrDrop : tr.toBytes.drop 40 = bs := by
    have hlen := SSL_TRANSCRIPT.toBytes_length tr
    have hsl := SSL_TRANSCRIPT.slice_hash tr
    have htk : (tr.toBytes.drop 40).take 208 = tr.toBytes.drop 40 :=
      List.take_of_length_le (by rw [List.length_drop, hlen]; omega)
    rw [← htk, hsl]
    change Int.toBytes 208 (BitVec.ofInt 1664 (Int.ofBytes bs)).toInt = bs
    exact toBytes_ofInt_ofBytes_eq 208 bs hbsL
  have hEqAt : m = tr.At p := by
    have h1 : (Eq (tr.At p)) m := by
      rw [transcript_At_eq_hdr tr p, htrDrop]
      exact sep_iff.mpr ⟨mHdr, bs.At (p + 40#64), hu, hd, hHdr, rfl⟩
    exact h1.symm
  refine ⟨tr, rfl, hEqAt, ?_⟩
  dsimp only [TranscriptStructMem]; rw [hmd, herr]
  refine ⟨hcap, hbl, c, mdPtr, hcid, hch, haddr, hmdNz, hmax, ?_⟩
  rw [← hEqAt]; exact hmSep

private theorem srv_cc_tr_update_finish_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro))
    {hsPtr msgPtr msgLen outHasCertPtr : BitVec 64} {hasCertVal : BitVec 8}
    {hs1 : SSL_HANDSHAKE} {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    {msgBs : List UInt8} {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i32]} {X : XPost}
    (hdisj1 : m1.inter ro.mem = ∅)
    (hml : msgBs.length = msgLen.toNat)
    (hbtOk : bt.err = true ∨
      ∃ h, bt.md? = some h ∧ bt.hashedMsgs.length + msgBs.length < maxHashMsgBytes h)
    (htr1 : TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs1.transcript.buffer
      (hs1.transcript.At (hsPtr + 48#64)))
    (hm1 : (Eq (hs1.At hsPtr) ⋆ cell (t := i8) outHasCertPtr 0#8 ⋆ R) m1)
    (hfb : TrFrameBytesReadable ro m1 R msgPtr msgBs)
    (hvalOk : hasCertVal = 0#8 ∨ hasCertVal = 1#8)
    (hQ : ∀ (rc : BitVec 32) (hasCert : BitVec 8) (hs' : SSL_HANDSHAKE) (m' : Mem 64),
      (rc = 1#32 → hasCert = 0#8 ∨ hasCert = 1#8) →
      (Eq (hs'.At hsPtr) ⋆ cell (t := i8) outHasCertPtr hasCert ⋆ R) m' →
      Q (rc, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_transcript_update" (as := [i64, i64, i64]) (bs := [i32])
         (Arg.var (hsPtr + 48#64), Arg.var msgPtr, Arg.var msgLen, ()) fun uOk =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var uOk.fst, Arg.imm (0 : Val i32), ()) } fun uB =>
       .jnz (Arg.var uB.fst)
         (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                  args := (Arg.imm (hasCertVal.setWidth 32), ()) } fun hc8 =>
          .store (t := i8) (Arg.var hc8.fst) (Arg.var outHasCertPtr)
            (.ret (Arg.imm (1 : Val i32), ())))
         (.let_ { sig := [i32], code := OpCode.neg i32,
                  args := (Arg.imm (80 : Val i32), ()) } fun n80 =>
          .ret (Arg.var n80.fst, ()))) m1 := by
  have hfoc := hs_focus_field (off := 48) (n := 248) (by decide)
    (SSL_HANDSHAKE.slice_transcript hs1) (by fperm hm1 : (Eq (hs1.At hsPtr) ⋆ _) m1)
  have htrF : (TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs1.transcript.buffer ⋆
      hsFieldFrame hs1 hsPtr 48 248 (cell (t := i8) outHasCertPtr 0#8 ⋆ R)) m1 :=
    sep_mono (fun _ heq => heq ▸ htr1) hfoc
  have hfb1 : TrFrameBytesReadable ro m1
      (hsFieldFrame hs1 hsPtr 48 248 (cell (t := i8) outHasCertPtr 0#8 ⋆ R)) msgPtr msgBs := by
    intro mr hmr
    unfold hsFieldFrame at hmr
    obtain ⟨mRest, mR, hu, hd, _, hR⟩ := sep_iff.mp
      (by fperm hmr : ((Eq ((hs1.toBytes.take 48).At hsPtr) ⋆
        Eq ((hs1.toBytes.drop (48 + 248)).At (hsPtr + 48#64 + 248#64)) ⋆
        cell (t := i8) outHasCertPtr 0#8) ⋆ R) mr)
    obtain ⟨R', hR'⟩ := hfb mR hR
    exact ⟨Eq mRest ⋆ R', by
      have h1 : (Eq mRest ⋆ (Eq (msgBs.At msgPtr) ⋆ R')) mr :=
        sep_iff.mpr ⟨mRest, mR, hu, hd, rfl, hR'⟩
      fperm h1⟩
  refine FC.Head.head_wpRoInd_call rfl (hTrUpd _ _ _ _ ?_)
  dsimp only [bsslTranscriptUpdateSpec, vals, Arg.val]
  refine ⟨bt, cid?, hs1.transcript.buffer,
    hsFieldFrame hs1 hsPtr 48 248 (cell (t := i8) outHasCertPtr 0#8 ⋆ R), ?_⟩
  rcases hbtOk with herr | ⟨h, hmd, hmaxUpd⟩
  · rw [ite_eq_left herr]
    refine ⟨htrF, ?_⟩
    sym => fsteps; tactic =>
      exact hQ (-80#32) 0#8 hs1 m1 (fun hc => by cases hc) hm1
  · by_cases herr : bt.err = true
    · rw [ite_eq_left herr]
      refine ⟨htrF, ?_⟩
      sym => fsteps; tactic =>
        exact hQ (-80#32) 0#8 hs1 m1 (fun hc => by cases hc) hm1
    · have herrF : bt.err = false := Bool.eq_false_iff.mpr herr
      rw [ite_eq_right herr, hmd]
      refine ⟨msgBs, hml, hmaxUpd, hdisj1, htrF, hfb1, fun m2 hm2 => ?_⟩
      have hmdUpd : (bt.update msgBs).2.md? = some h := by
        unfold BufferedTranscript.update; rw [ite_eq_right herr, hmd]
      have herrUpd : (bt.update msgBs).2.err = false := by
        unfold BufferedTranscript.update; rw [ite_eq_right herr, hmd]; exact herrF
      rcases sep_iff.mp hm2 with ⟨mTr2, mFr2, hu2, hd2, hTr2, hFr2⟩
      obtain ⟨tr2, _, rfl, _⟩ := srv_cc_tr_to_struct hmdUpd herrUpd hTr2
      let hs2 := hs1.set_transcript tr2
      have hm2_eq : (Eq (tr2.At (hsPtr + 48#64)) ⋆
          hsFieldFrame hs1 hsPtr 48 248 (cell (t := i8) outHasCertPtr 0#8 ⋆ R)) m2 :=
        sep_iff.mpr ⟨tr2.At (hsPtr + 48#64), mFr2, hu2, hd2, rfl, hFr2⟩
      have hm2_hs2 : (Eq (hs2.At hsPtr) ⋆ (cell (t := i8) outHasCertPtr 0#8 ⋆ R)) m2 :=
        hs_repack_field (hs' := hs2) (SSL_TRANSCRIPT.toBytes_length tr2)
          (by decide) (SSL_HANDSHAKE.set_transcript_toBytes hs1 tr2) hm2_eq
      have htrun : BitVec.setWidth 8 (hasCertVal.setWidth 32) = hasCertVal := by
        rw [BitVec.setWidth_setWidth_of_le hasCertVal (by decide : 8 ≤ 32), BitVec.setWidth_eq]
      sym => fsteps; tactic =>
        rename_i m3 hm3
        rw [htrun] at hm3
        exact hQ 1#32 hasCertVal hs2 m3 (fun _ => hvalOk) (by fperm hm3)

private theorem srv_cc_nonempty_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hX509 : PmX509VerifyPeerCertOk ro Ψ)
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro))
    {hsPtr msgPtr msgLen blenBv outHasCertPtr : BitVec 64}
    {hs : SSL_HANDSHAKE} {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    {xm : SSL_X509_METHOD} {R_ro : Mem 64 → Prop}
    {msgBs : List UInt8} {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i32]} {X : XPost}
    (hhsNz : hsPtr ≠ 0#64) (hmsgNz : msgPtr ≠ 0#64)
    (hdisj1 : m1.inter ro.mem = ∅)
    (hml : msgBs.length = msgLen.toNat)
    (hmsgNoWrap : msgPtr.toNat + msgBs.length < 2 ^ 64)
    (hblenEq : 4 + blenBv.toNat = msgLen.toNat)
    (hxmNz : hs.x509_method ≠ 0#64) (hxmRo : (Eq (xm.At hs.x509_method) ⋆ R_ro) ro.mem)
    (hbtOk : bt.err = true ∨
      ∃ h, bt.md? = some h ∧ bt.hashedMsgs.length + msgBs.length < maxHashMsgBytes h)
    (htr : TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
      (hs.transcript.At (hsPtr + 48#64)))
    (hm1 : (Eq ((hs.set_last_alert 50#32).At hsPtr) ⋆
      cell (t := i8) outHasCertPtr 0#8 ⋆ R) m1)
    (hfb : TrFrameBytesReadable ro m1 R msgPtr msgBs)
    (hQ : ∀ (rc : BitVec 32) (hasCert : BitVec 8) (hs' : SSL_HANDSHAKE) (m' : Mem 64),
      (rc = 1#32 → hasCert = 0#8 ∨ hasCert = 1#8) →
      (Eq (hs'.At hsPtr) ⋆ cell (t := i8) outHasCertPtr hasCert ⋆ R) m' →
      Q (rc, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.callInd (as := [i64, i64, i64]) (bs := [i32]) (Arg.var xm.verify_peer_cert)
        (Arg.var hsPtr, Arg.var (msgPtr + 4#64), Arg.var blenBv, ()) fun vOk =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var vOk.fst, Arg.imm (0 : Val i32), ()) } fun vB =>
       .jnz (Arg.var vB.fst)
         (.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var hsPtr, Arg.imm (48 : Val i64), ()) } fun trp =>
          .call "bssl_transcript_update" (as := [i64, i64, i64]) (bs := [i32])
            (Arg.var trp.fst, Arg.var msgPtr, Arg.var msgLen, ()) fun uOk =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                  args := (Arg.var uOk.fst, Arg.imm (0 : Val i32), ()) } fun uB =>
          .jnz (Arg.var uB.fst)
            (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                     args := (Arg.imm (1 : Val i32), ()) } fun hc8 =>
             .store (t := i8) (Arg.var hc8.fst) (Arg.var outHasCertPtr)
               (.ret (Arg.imm (1 : Val i32), ())))
            (.let_ { sig := [i32], code := OpCode.neg i32,
                     args := (Arg.imm (80 : Val i32), ()) } fun n80 =>
             .ret (Arg.var n80.fst, ())))
         (.group (sig := [[i32]]) (fun _ => Blocks.cons (fun adArg =>
            .let_ { sig := [i32], code := OpCode.neg i32,
                    args := (Arg.var adArg.fst, ()) } fun nAd =>
            .ret (Arg.var nAd.fst, ())) Blocks.nil)
          fun Js =>
            .let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var hsPtr, Arg.imm (28 : Val i64), ()) } fun laP2 =>
            .load i32 (Arg.var laP2.fst) fun laLd =>
            .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var laLd, Arg.imm (0 : Val i32), ()) } fun laNz =>
            .jnz (Arg.var laNz.fst)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var hsPtr, Arg.imm (28 : Val i64), ()) } fun laP3 =>
               .load i32 (Arg.var laP3.fst) fun laLd3 =>
               .jump Js.fst (Arg.var laLd3, ()))
              (.jump Js.fst (Arg.imm (50 : Val i32), ())))) m1 := by
  let hsPre := hs.set_last_alert 50#32
  obtain ⟨m_rem, hm1_eq, hRm⟩ := sep_eq_rem_intro
    (by fperm hm1 : (Eq (hsPre.At hsPtr) ⋆ (cell (t := i8) outHasCertPtr 0#8 ⋆ R)) m1)
  have hm1_full : (Eq (hsPre.At hsPtr) ⋆ (cell (t := i8) outHasCertPtr 0#8 ⋆ R)) m1 :=
    sep_eq_rem_elim hm1_eq hRm
  have hfnOk := hX509 hs.x509_method xm R_ro hxmNz hxmRo
  have hfailReturn : ∀ (hsF : SSL_HANDSHAKE) (mF : Mem 64),
      (Eq (hsF.At hsPtr) ⋆ cell (t := i8) outHasCertPtr 0#8 ⋆ R) mF →
      wpRoInd ro Γ Ψ Q X
        (.group (rs := [i32]) (sig := [[i32]]) (fun _ => Blocks.cons (fun adArg =>
           .let_ { sig := [i32], code := OpCode.neg i32,
                   args := (Arg.var adArg.fst, ()) } fun nAd =>
           .ret (Arg.var nAd.fst, ())) Blocks.nil)
         fun Js =>
           .let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var hsPtr, Arg.imm (28 : Val i64), ()) } fun laP2 =>
           .load i32 (Arg.var laP2.fst) fun laLd =>
           .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                   args := (Arg.var laLd, Arg.imm (0 : Val i32), ()) } fun laNz =>
           .jnz (Arg.var laNz.fst)
             (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var hsPtr, Arg.imm (28 : Val i64), ()) } fun laP3 =>
              .load i32 (Arg.var laP3.fst) fun laLd3 =>
              .jump Js.fst (Arg.var laLd3, ()))
             (.jump Js.fst (Arg.imm (50 : Val i32), ()))) mF := by
    intro hsF mF hmF
    refine FC.Head.wpRoInd_join_group
      (fun (xs : Tup Val [i32]) m_in => xs.fst ≠ 0#32 ∧ m_in = mF) ?_ ?_
    · rintro _ ⟨adV, ⟨⟩⟩ m_in ⟨_, hmEq⟩; rw [hmEq]
      sym => fsteps; tactic =>
        exact hQ (-adV) 0#8 hsF mF (fun _ => Or.inl rfl) hmF
    · intro Jf hJf
      by_cases h0 : hsF.last_alert = 0#32
      · sym => fsteps_nogrp; all_goals tactic =>
          first | exact ⟨by decide, rfl⟩ | (exfalso; rw [h0] at *; bv_omega)
      · sym => fsteps_nogrp; all_goals tactic =>
          first | exact ⟨h0, rfl⟩ | (exfalso; apply h0; bv_omega)
  refine wpRoInd_callInd_pm (hfnOk _ _ _ _ ?_) (fun r m2 h => h)
  dsimp only [bsslX509VerifyPeerCertSpec, vals, Arg.val]
  have hmsg4Nz : msgPtr + 4#64 ≠ 0#64 := by
    intro h
    have hpos : 0 < msgPtr.toNat :=
      Nat.pos_of_ne_zero fun hz => hmsgNz (BitVec.eq_of_toNat_eq (by simpa using hz))
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_zero,
      Nat.mod_eq_of_lt (by omega)] at h1
    omega
  by_cases hlt10 : blenBv.toNat < 10
  · rw [ite_eq_left (Or.inr (Or.inl hlt10))]
    sym => fstep; fstep; ftactic => exact hfailReturn hsPre m1 (by fperm hm1_full)
  · rw [ite_eq_right (by intro h; rcases h with h1 | h1 | h1
                         · exact hhsNz h1
                         · exact hlt10 h1
                         · exact hmsg4Nz h1)]
    have hdropL : (msgBs.drop 4).length = blenBv.toNat := by
      rw [List.length_drop, hml]; omega
    have hfbDropEq : ∀ mr, Eq m_rem mr →
        ∃ R', (Eq ((msgBs.drop 4).At (msgPtr + 4#64)) ⋆ R') mr := by
      intro mr hmr; subst hmr
      have h1 := trFrameBytesReadable_add_l (m' := m1)
        (A := cell (t := i8) outHasCertPtr 0#8) hfb m_rem hRm
      obtain ⟨R', hR'⟩ := h1
      have hf := bytes_slice_focus (p := msgPtr) (bs := msgBs) (len := msgBs.length)
        (off := 4) (n := blenBv.toNat) rfl (by omega) (by omega) hR'
      rw [List.take_of_length_le (by rw [List.length_drop, hml]; omega)] at hf
      exact ⟨_, hf⟩
    refine ⟨hsPre, msgBs.drop 4, Eq m_rem, hdropL, hm1_eq, Or.inl hfbDropEq, ?_⟩
    cases hpm : parseCertMsgBody (msgBs.drop 4) with
    | error al =>
      dsimp only; intro m2 hm2
      have hm2_f := sep_eq_rem_elim hm2 hRm
      sym => fstep; fstep; ftactic => exact hfailReturn _ m2 (by fperm hm2_f)
    | ok entries =>
      dsimp only
      by_cases hroot : hsPre.has_trusted_root = 0#8
      · rw [ite_eq_left hroot]
        intro m2 hm2
        have hm2_f := sep_eq_rem_elim hm2 hRm
        sym => fstep; fstep; ftactic => exact hfailReturn _ m2 (by fperm hm2_f)
      · rw [ite_eq_right hroot]
        have hmsg4Wrap : (msgPtr + 4#64).toNat + (msgBs.drop 4).length < 2 ^ 64 := by
          rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega), hdropL]
          omega
        refine ⟨Or.inr hNullRo, hmsg4Wrap, hfbDropEq, ?_⟩
        cases hch : verifyPeerCertChainFull entries
            (c0ArrToByteList hsPre.trusted_root_pubkey) with
        | error al =>
          dsimp only; intro m2 hm2
          have hm2_f := sep_eq_rem_elim hm2 hRm
          sym => fstep; fstep; ftactic => exact hfailReturn _ m2 (by fperm hm2_f)
        | ok leafPk =>
          dsimp only; intro m2 hm2
          let hsV := ((hsPre.set_peer_pubkey
            (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 leafPk)).set_last_alert
              0#32).set_cert_verified 1#8
          have hdisj2 : m2.inter ro.mem = ∅ := hs_replace_disj_ro hdisj1 hm1_eq hm2
          have hm2_f : (Eq (hsV.At hsPtr) ⋆ cell (t := i8) outHasCertPtr 0#8 ⋆ R) m2 := by
            have := sep_eq_rem_elim hm2 hRm; fperm this
          have htrV : TranscriptStructMem ro (hsPtr + 48#64) bt cid? hsV.transcript.buffer
              (hsV.transcript.At (hsPtr + 48#64)) := htr
          sym => fsteps_nogrp; ftactic =>
            exact srv_cc_tr_update_finish_wp hTrUpd hdisj2 hml hbtOk htrV hm2_f hfb
              (Or.inr rfl) hQ

set_option maxHeartbeats 500000 in
/-- WP soundness proof for `bssl_tls13_srv_read_client_cert`. -/
public theorem bssl_tls13_srv_read_client_cert_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hU24 : Γ.Has "pm_read_u24" (pmReadU24Spec ro))
    (hX509 : PmX509VerifyPeerCertOk ro Ψ)
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro)) :
    ∀ a m Q X, bsslTls13SrvReadClientCertSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_srv_read_client_cert_body a m Q X := by
  rintro ⟨hsPtr, msgPtr, msgLen, reqCert, outHasCertPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13SrvReadClientCertSpec] at hPre
  unfold Func.wpRoInd bssl_tls13_srv_read_client_cert_body
  by_cases hEarly : outHasCertPtr ≠ 0#64 ∧ (hsPtr = 0#64 ∨ msgPtr = 0#64)
  · rw [ite_eq_left hEarly] at hPre
    rcases hEarly with ⟨houtNz, hbadPtr⟩
    rcases hPre with ⟨R_o, hm_o, hKo⟩
    obtain ⟨oldB, hmCell⟩ := region_to_cell_bits (w := 8) rfl rfl hm_o
    clear hm_o
    sym =>
      fstep; fstep; fstep; fstep; fstep; ftactic =>
        rename_i m0_st hm0_st
        apply hJ
        have hPost := hKo m0_st hm0_st
        rcases hbadPtr with rfl | rfl
        · sym => fsteps; all_goals tactic => first | exact hPost | (exfalso; bv_omega)
        · by_cases h1 : hsPtr = 0#64 <;> (try subst h1) <;>
            (sym => fsteps; all_goals tactic =>
              first | exact hPost | exact absurd ‹_› h1 | (exfalso; bv_omega))
  · rw [ite_eq_right hEarly] at hPre
    by_cases hnull : hsPtr = 0#64 ∨ msgPtr = 0#64 ∨ outHasCertPtr = 0#64
    · rw [ite_eq_left hnull] at hPre
      have hout0 : outHasCertPtr = 0#64 := by
        rcases hnull with h1 | h1 | h1
        · exact Classical.byContradiction fun hnz => hEarly ⟨hnz, Or.inl h1⟩
        · exact Classical.byContradiction fun hnz => hEarly ⟨hnz, Or.inr h1⟩
        · exact h1
      subst hout0
      by_cases h1 : hsPtr = 0#64 <;> (try subst h1) <;>
      by_cases h2 : msgPtr = 0#64 <;> (try subst h2) <;> sym => fsteps
    · rw [ite_eq_right hnull] at hPre
      rcases not_or.mp hnull with ⟨hhsNz, hr1⟩
      rcases not_or.mp hr1 with ⟨hmsgNz, houtNz⟩
      rcases hPre with ⟨hs, bt, cid?, msgBs, R, hv, hdisj, hml, hmsgNoWrap, hXmPre, hbtOk,
        htr, hm0, hfb0, hQ⟩
      have hmax : msgBs.length < 2 ^ 64 := hml ▸ msgLen.isLt
      obtain ⟨m_rest_o, hm_eq_o, hR_o⟩ := sep_eq_rem_intro
        (by fperm hm0 : (region outHasCertPtr 1 ⋆ (Eq (hs.At hsPtr) ⋆ R)) m)
      obtain ⟨oldB, hmCell⟩ := region_to_cell_bits (w := 8) rfl rfl hm_eq_o
      clear hm_eq_o hm0
      sym =>
        fstep; fstep; fstep; fstep; fstep; ftactic =>
          rename_i m1 hm1_cell hdisj1
          apply hJ
          have hm1 : (Eq (hs.At hsPtr) ⋆ cell (t := i8) outHasCertPtr 0#8 ⋆ R) m1 := by
            have := sep_eq_rem_elim (by fperm hm1_cell : (_ ⋆ Eq m_rest_o) m1) hR_o
            fperm this
          have hfb1 : TrFrameBytesReadable ro m1 R msgPtr msgBs := hfb0
          have hbr1 : BytesReadable ro m1 msgPtr msgBs :=
            bytesReadable_of_frame (by fperm hm1 : ((Eq (hs.At hsPtr) ⋆ cell (t := i8)
              outHasCertPtr 0#8) ⋆ R) m1) (trFrameBytesReadable_to_frame hfb1)
          have hldXmPtr : loadVal (roLoadMem ro.mem m1) i64 (hsPtr + 40#64) =
              some hs.x509_method := by
            have h := loadVal_bits_mem_off ro hsPtr hs.toBytes 2752 40 64 hs.x509_method
              (cell (t := i8) outHasCertPtr 0#8 ⋆ R) m1 (SSL_HANDSHAKE.toBytes_length hs)
              (by decide) (by decide) (SSL_HANDSHAKE.slice_x509_method hs) (by fperm hm1)
            simpa using h
          by_cases hxm0 : hs.x509_method = 0#64
          · sym =>
              fsteps_nogrp
              all_goals tactic =>
                first
                | exact absurd ‹_› hhsNz
                | exact absurd ‹_› hmsgNz
                | exact absurd ‹_› houtNz
                | (exfalso; rw [hxm0] at *; bv_omega)
                | exact hQ (-80#32) 0#8 hs m1 (fun ⟨_, _, hne⟩ => absurd hxm0 hne)
                    (fun h => by cases h) hm1
          · obtain ⟨xm, R_ro, hxmRo⟩ := hXmPre hxm0
            have hQnotEmpty : msgBs ≠ RfcCertificate.empty.encodeMessage →
                ∀ (rc : BitVec 32) (hasCert : BitVec 8) (hs' : SSL_HANDSHAKE) (m' : Mem 64),
                  (rc = 1#32 → hasCert = 0#8 ∨ hasCert = 1#8) →
                  (Eq (hs'.At hsPtr) ⋆ cell (t := i8) outHasCertPtr hasCert ⋆ R) m' →
                  Q (rc, ()) m' := fun hne rc hc hs' m' h1 hm' =>
              hQ rc hc hs' m' (fun ⟨heq, _, _⟩ => absurd heq hne) h1 hm'
            by_cases hlt4 : msgLen.toNat < 4
            · have hne : msgBs ≠ RfcCertificate.empty.encodeMessage := fun heq => by
                have := congrArg List.length heq; rw [rfcCert_empty_wire, hml] at this
                simp at this; omega
              sym =>
                fsteps_nogrp
                all_goals tactic =>
                  first
                  | exact absurd ‹_› hhsNz
                  | exact absurd ‹_› hmsgNz
                  | exact absurd ‹_› houtNz
                  | exact absurd ‹_› hxm0
                  | exact hQnotEmpty hne (-50#32) 0#8 hs m1 (fun h => by cases h) hm1
                  | (exfalso; omega)
            · have hld0 : loadVal (roLoadMem ro.mem m1) i8
                  (msgPtr + BitVec.signExtend 64 (0 : Val i32)) =
                  some (msgBs.getD 0 0).toBitVec := by
                rw [add_sext0]
                simpa using load_byte_getD_of_bytesReadable hbr1 (off := 0) (by omega) hmax
              sym =>
                fsteps_nogrp
                all_goals (try (tactic =>
                  first
                  | exact absurd ‹_› hhsNz
                  | exact absurd ‹_› hmsgNz
                  | exact absurd ‹_› houtNz
                  | exact absurd ‹_› hxm0
                  | (exfalso; omega)))
                ftactic =>
                  refine FC.Head.head_wpRoInd_load rfl hld0 ?_
                  by_cases hmt11 : msgBs.getD 0 0 ≠ 11
                  · have hne : msgBs ≠ RfcCertificate.empty.encodeMessage := fun heq => by
                      rw [heq, rfcCert_empty_wire] at hmt11; exact hmt11 rfl
                    have hmtBv : (msgBs.getD 0 0).toBitVec ≠ 11#8 := fun h =>
                      hmt11 (UInt8.eq_of_toBitVec_eq h)
                    sym => fsteps_nogrp; all_goals tactic =>
                      first
                      | exact hQnotEmpty hne (-10#32) 0#8 hs m1 (fun h => by cases h) hm1
                      | (exfalso; apply hmtBv; bv_omega)
                  have hmtEq : (msgBs.getD 0 0).toBitVec = 11#8 := by
                    rw [Classical.not_not.mp hmt11]; rfl
                  sym =>
                    fsteps_nogrp
                    all_goals (try (tactic => (exfalso; rw [hmtEq] at *; bv_omega)))
                    ftactic =>
                      refine call_pm_read_u24 hU24 hbr1 (off := 1) (by omega) hmax
                        (by dsimp only [Arg.val]; rfl) ?_
                      obtain ⟨hblenZ, hblenLt⟩ := bv64_zext32_pmU24_lt msgBs 1
                      let blen := cwReadU24Nat msgBs 1
                      by_cases hblenBad : 4 + blen ≠ msgLen.toNat ∨ blen < 4
                      · have hne : msgBs ≠ RfcCertificate.empty.encodeMessage := fun heq => by
                          subst heq; dsimp only [blen] at hblenBad
                          rw [rfcCert_empty_wire] at hml hblenBad
                          simp [cwReadU24Nat] at hml hblenBad; omega
                        sym => fsteps_nogrp; all_goals tactic =>
                          first
                          | exact hQnotEmpty hne (-50#32) 0#8 hs m1 (fun h => by cases h) hm1
                          | (exfalso; rcases hblenBad with h1 | h1 <;>
                              simp only [hblenZ, BitVec.toNat_add,
                                show (4 : BitVec 64).toNat = 4 from rfl] at * <;> omega)
                      rcases not_or.mp hblenBad with ⟨hblenEq, hblenGe4⟩
                      have hblenEq' : 4 + blen = msgLen.toNat := Classical.not_not.mp hblenEq
                      have hld4 : loadVal (roLoadMem ro.mem m1) i8
                          (msgPtr + BitVec.signExtend 64 (4 : Val i32)) =
                          some (msgBs.getD 4 0).toBitVec := by
                        rw [show BitVec.signExtend 64 (4 : Val i32) = 4#64 by decide]
                        simpa using load_byte_getD_of_bytesReadable hbr1 (off := 4)
                          (by omega) hmax
                      sym =>
                        fsteps_nogrp
                        all_goals (try (tactic =>
                          (exfalso; simp only [hblenZ,
                            show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)))
                        ftactic =>
                          refine FC.Head.head_wpRoInd_load rfl hld4 ?_
                          by_cases hctx0 : msgBs.getD 4 0 ≠ 0
                          · have hne : msgBs ≠ RfcCertificate.empty.encodeMessage :=
                              fun heq => by
                                rw [heq, rfcCert_empty_wire] at hctx0; exact hctx0 rfl
                            have hctxBv : (msgBs.getD 4 0).toBitVec ≠ 0#8 := fun h =>
                              hctx0 (UInt8.eq_of_toBitVec_eq h)
                            sym => fsteps_nogrp; all_goals tactic =>
                              first
                              | exact hQnotEmpty hne (-50#32) 0#8 hs m1
                                  (fun h => by cases h) hm1
                              | (exfalso; apply hctxBv; bv_omega)
                          have hctxEq : (msgBs.getD 4 0).toBitVec = 0#8 := by
                            rw [Classical.not_not.mp hctx0]; rfl
                          sym =>
                            fsteps_nogrp
                            all_goals (try (tactic =>
                              (exfalso; rw [hctxEq] at *; bv_omega)))
                            ftactic =>
                              refine call_pm_read_u24 hU24 hbr1 (off := 5) (by omega) hmax
                                (by dsimp only [Arg.val]; rfl) ?_
                              obtain ⟨hentZ, hentLt⟩ := bv64_zext32_pmU24_lt msgBs 5
                              let elen := cwReadU24Nat msgBs 5
                              by_cases hentBad : 4 + elen ≠ blen
                              · have hne : msgBs ≠ RfcCertificate.empty.encodeMessage :=
                                  fun heq => by
                                    subst heq; dsimp only [elen, blen] at hentBad
                                    rw [rfcCert_empty_wire] at hentBad
                                    simp [cwReadU24Nat] at hentBad
                                sym => fsteps_nogrp; all_goals tactic =>
                                  first
                                  | exact hQnotEmpty hne (-50#32) 0#8 hs m1
                                      (fun h => by cases h) hm1
                                  | (exfalso; simp only [hblenZ, hentZ, BitVec.toNat_add,
                                      show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)
                              have hentEq : 4 + elen = blen := Classical.not_not.mp hentBad
                              by_cases helen0 : elen = 0
                              · by_cases hreq : reqCert ≠ 0#8
                                · sym => fsteps_nogrp; all_goals tactic =>
                                    first
                                    | exact hQ (-116#32) 0#8 hs m1
                                        (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h) hm1
                                    | (exfalso; apply hreq; bv_omega)
                                    | (exfalso; simp only [hblenZ, hentZ, helen0,
                                        BitVec.toNat_add,
                                        show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)
                                have hreq0 : reqCert = 0#8 := Classical.not_not.mp hreq
                                subst hreq0
                                let hsC0 := hs.set_cert_verified 0#8
                                clear hm1_cell
                                sym =>
                                  fsteps_nogrp
                                  all_goals (try (tactic =>
                                    (exfalso; simp only [hblenZ, hentZ, helen0,
                                      show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)))
                                  ftactic =>
                                    rename_i m2 hm2_c hdisj2
                                    have htrC0 : TranscriptStructMem ro (hsPtr + 48#64)
                                        bt cid? hsC0.transcript.buffer
                                        (hsC0.transcript.At (hsPtr + 48#64)) := htr
                                    exact srv_cc_tr_update_finish_wp hTrUpd hdisj2
                                      hml hbtOk htrC0 (by fperm hm2_c) hfb1 (Or.inl rfl)
                                      (fun rc hc hs' m' h1 hm' =>
                                        hQ rc hc hs' m'
                                          (fun ⟨_, hr, _⟩ => absurd rfl hr) h1 hm')
                              have hne : msgBs ≠ RfcCertificate.empty.encodeMessage :=
                                fun heq => by
                                  subst heq; dsimp only [elen] at helen0
                                  rw [rfcCert_empty_wire] at helen0
                                  simp [cwReadU24Nat] at helen0
                              clear hm1_cell
                              sym =>
                                fsteps_nogrp
                                all_goals (try (tactic =>
                                  (exfalso; simp only [hblenZ, hentZ,
                                    show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)))
                                ftactic =>
                                  rename_i m2 hm2_s hdisj2
                                  exact srv_cc_nonempty_wp hNullRo hX509 hTrUpd
                                    hhsNz hmsgNz hdisj2 hml hmsgNoWrap
                                    (by rw [hblenZ]; exact hblenEq')
                                    hxm0 hxmRo hbtOk htr (by fperm hm2_s) hfb1 (hQnotEmpty hne)

#assert_std3 bssl_tls13_srv_read_client_cert_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
