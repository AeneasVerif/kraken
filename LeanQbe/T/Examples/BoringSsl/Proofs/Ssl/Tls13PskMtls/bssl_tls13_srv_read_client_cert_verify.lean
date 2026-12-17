/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.PskMtls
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
# FrameCalc V2.9 WP Proof of `bssl_tls13_srv_read_client_cert_verify`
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
open LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
open scoped LeanQbe.T.FC

private theorem srv_cv_bt_getHash_some {bt : BufferedTranscript} {th : List UInt8}
    (hg : bt.getHash = some th) :
    ∃ h : Tls13Hash, bt.md? = some h ∧ bt.err = false ∧
      th = h.hash bt.hashedMsgs ∧ th.length = h.digestLen :=
  bufferedTranscript_getHash_some hg

private theorem srv_cv_tr_to_struct {ro : RoState} {p : BitVec 64} {bt : BufferedTranscript}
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
  dsimp only [TranscriptStructMem]
  rw [hmd, herr]
  refine ⟨hcap, hbl, c, mdPtr, hcid, hch, haddr, hmdNz, hmax, ?_⟩
  rw [← hEqAt]; exact hmSep

private theorem srv_cv_load_cell64 {ro : RoState} {a v : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (cell64 a v ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i64 a = some v := by
  unfold cell64 at h
  have hld := loadVal_toBytes_bits (n := 64) (a := a) (x := v.toInt) (by decide) h
  rw [BitVec.ofInt_toInt] at hld
  exact loadVal_roLoadMem_of_mem hld

private theorem srv_cv_m2_repack {hsPtr pIn pLen : BitVec 64} {hs : SSL_HANDSHAKE}
    {h : Tls13Hash} {sigIn : List UInt8} {m m_rem m2 : Mem 64}
    (hsigL : sigIn.length = 98 + h.digestLen)
    (hsp : region pIn 146 = (region pIn (98 + h.digestLen) ⋆
      region (pIn + BitVec.ofNat 64 (98 + h.digestLen)) (146 - (98 + h.digestLen))))
    (hm_eq : (Eq (hs.At hsPtr) ⋆ Eq m_rem) m)
    (hm2 : (Eq (hs.At hsPtr) ⋆ Eq (sigIn.At pIn) ⋆
      cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)) ⋆
      region (pIn + BitVec.ofNat 64 (98 + h.digestLen)) (146 - (98 + h.digestLen)) ⋆
      Eq m_rem) m2) :
    (region pIn 146 ⋆ cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)) ⋆ Eq m) m2 := by
  have h0 : ((Eq (hs.At hsPtr) ⋆ Eq m_rem) ⋆
      ((Eq (sigIn.At pIn) ⋆
        region (pIn + BitVec.ofNat 64 (98 + h.digestLen)) (146 - (98 + h.digestLen))) ⋆
        cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)))) m2 := by fperm hm2
  have h1 : (Eq m ⋆
      ((Eq (sigIn.At pIn) ⋆
        region (pIn + BitVec.ofNat 64 (98 + h.digestLen)) (146 - (98 + h.digestLen))) ⋆
        cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)))) m2 :=
    sep_mono (fun _ he => (sep_eq_eq_unique he hm_eq).symm) h0
  have h2 := bytes_At_to_region hsigL
    (by fperm h1 : (Eq (sigIn.At pIn) ⋆ _) m2)
  rw [hsp]; fperm h2

private theorem srv_cv_sig64_readable {ro : RoState} {hsPtr msgPtr pIn pLen : BitVec 64}
    {hs : SSL_HANDSHAKE} {msgBs : List UInt8} {R : Mem 64 → Prop} {m m2 : Mem 64}
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem) (hdisj2 : m2.inter ro.mem = ∅)
    (hml : msgBs.length = 72)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hfb : TrFrameBytesReadable ro m R msgPtr msgBs)
    (hm2_m : (region pIn 146 ⋆ region pLen 8 ⋆ Eq m) m2) :
    msgPtr + 8#64 ≠ 0#64 ∧
    MemBytesReadable m2 (msgPtr + 8#64) ((msgBs.drop 8).take 64) := by
  rcases sep_iff.mp hm with ⟨mHs, mR, hu, hd, rfl, hRm⟩
  obtain ⟨R', hR'⟩ := hfb mR hRm
  have hmsgM : (Eq (msgBs.At msgPtr) ⋆ (R' ⋆ Eq (hs.At hsPtr))) m := by
    have h1 : (Eq (hs.At hsPtr) ⋆ (Eq (msgBs.At msgPtr) ⋆ R')) m :=
      sep_iff.mpr ⟨hs.At hsPtr, mR, hu, hd, rfl, hR'⟩
    fperm h1
  have hmsg2 : (Eq (msgBs.At msgPtr) ⋆ (R' ⋆ Eq (hs.At hsPtr) ⋆
      region pIn 146 ⋆ region pLen 8)) m2 := by
    have h1 := sep_mono (fun _ heq => heq ▸ hmsgM) (by fperm hm2_m : (Eq m ⋆ _) m2)
    fperm h1
  have hfoc := bytes_slice_focus (p := msgPtr) (bs := msgBs) (len := 72) (off := 8) (n := 64)
    hml (by decide) (by decide) hmsg2
  have hsigL : ((msgBs.drop 8).take 64).length = 64 :=
    List.length_take_of_le (by rw [List.length_drop, hml]; decide)
  have hreg64 := bytes_At_to_region hsigL hfoc
  have hne0 := region_ne_null_of_nullRo (n := 64) hNullRo (by decide) hdisj2
    (sep_mono_r (fun _ _ => trivial) hreg64)
  exact ⟨hne0, ⟨_, hfoc⟩⟩

private theorem srv_cv_body_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hSigIn : Γ.Has "bssl_tls13_cert_verify_sig_input" (bsslTls13CertVerifySigInputSpec ro))
    (hEd : Γ.Has "bssl_ed25519_verify" (bsslEd25519VerifySpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro))
    {hsPtr msgPtr pIn pLen : BitVec 64} {hs : SSL_HANDSHAKE} {bt : BufferedTranscript}
    {cid? : Option Tls13Cipher} {msgBs : List UInt8} {R : Mem 64 → Prop} {m m_s : Mem 64}
    {Q : Post [i32]} {X : XPost} {dIn dLen : Cont [i32]}
    (hv : Spec.Ssl.Tls13Enc.HsPtrValid hsPtr) (hInNz : pIn ≠ 0#64)
    (hdisj : m.inter ro.mem = ∅) (hdisj_s : m_s.inter ro.mem = ∅)
    (hml : msgBs.length = 72)
    (htr : TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
      (hs.transcript.At (hsPtr + 48#64)))
    (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hregAll_m : (region pIn 146 ⋆ cell64 pLen 0#64 ⋆ Eq m) m_s)
    (hstkRo : ∀ ma, (region pIn 146 ⋆ region pLen 8) ma → ma.inter ro.mem = ∅)
    (hdIn : ∀ res m_out,
      (∃ m', (Eq m' ⋆ region pIn 146) m_out ∧
        wpRoInd ro Γ Ψ Q X (.ret (Arg.var res.fst, ())) m') →
      dIn res m_out)
    (hdLen : ∀ res m_out,
      (∃ m', (Eq m' ⋆ region pLen 8) m_out ∧
        wpRoInd ro Γ Ψ
          (fun r m_out => ∃ m', (Eq m' ⋆ region pIn 146) m_out ∧ Q r m')
          (fun f cs xs => X f cs xs ⋆ region pIn 146)
          (.jump dIn (Arg.var res.fst, ())) m') →
      dLen res m_out)
    (hfb : TrFrameBytesReadable ro m R msgPtr msgBs)
    (hRest : match bt.getHash with
      | none => Q (-80#32, ()) m
      | some th =>
        let sigIn := clientCertVerifyContent th
        let sig := (msgBs.drop 8).take 64
        if Spec.ed25519VerifySpec (c0ArrToByteList hs.peer_pubkey) sigIn sig then
          (∀ h, bt.md? = some h → bt.hashedMsgs.length + msgBs.length < maxHashMsgBytes h) ∧
          ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
            hs'.negotiated_sig_alg = 0x0807#16 →
            TranscriptStructMem ro (hsPtr + 48#64) (bt.update msgBs).2 cid?
              hs'.transcript.buffer (hs'.transcript.At (hsPtr + 48#64)) →
            (Eq (hs'.At hsPtr) ⋆ R) m' →
            Q (1#32, ()) m'
        else Q (-51#32, ()) m) :
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region pLen 8) m_out ∧
        (fun r m_out => ∃ m', (Eq m' ⋆ region pIn 146) m_out ∧ Q r m') r m')
      (fun f cs xs => (fun f cs xs => X f cs xs ⋆ region pIn 146) f cs xs ⋆ region pLen 8)
      (.call "bssl_tls13_cert_verify_sig_input" (as := [i64, i32, i64, i64]) (bs := [i32])
        (Arg.var hsPtr, Arg.imm 0#32, Arg.var (pIn + BitVec.signExtend 64 0#32),
         Arg.var pLen, ()) fun okIn =>
      .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
              args := (Arg.var okIn.fst, Arg.imm 0#32, ()) } fun okInB =>
      .jnz (Arg.var okInB.fst)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var hsPtr, Arg.imm 2200#64, ()) } fun pb0 =>
        .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun pb1 =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pb0.fst, Arg.var pb1.fst, ()) } fun pb =>
        .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun si0 =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pIn, Arg.var si0.fst, ()) } fun si =>
        .load i64 (Arg.var pLen) fun ldL =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var msgPtr, Arg.imm 8#64, ()) } fun ms =>
        .call "bssl_ed25519_verify" (as := [i64, i64, i64, i64]) (bs := [i32])
          (Arg.var pb.fst, Arg.var si.fst, Arg.var ldL, Arg.var ms.fst, ()) fun sigOk =>
        .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun z0 =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pIn, Arg.var z0.fst, ()) } fun z1 =>
        .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
          (Arg.var z1.fst, Arg.imm 146#64, ()) fun _ =>
        .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                args := (Arg.var sigOk.fst, Arg.imm 1#32, ()) } fun badSig =>
        .jnz (Arg.var badSig.fst)
          (.let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 51#32, ()) } fun n51 =>
           .jump dLen (Arg.var n51.fst, ()))
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var hsPtr, Arg.imm 2458#64, ()) } fun sa =>
           .store (t := i16) (Arg.var 0x0807#16) (Arg.var sa.fst)
           (.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var hsPtr, Arg.imm 48#64, ()) } fun trp =>
            .call "bssl_transcript_update" (as := [i64, i64, i64]) (bs := [i32])
              (Arg.var trp.fst, Arg.var msgPtr, Arg.var 72#64, ()) fun uOk =>
            .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var uOk.fst, Arg.imm 0#32, ()) } fun uOkB =>
            .jnz (Arg.var uOkB.fst)
              (.jump dLen (Arg.imm 1#32, ()))
              (.let_ { sig := [i32], code := OpCode.neg i32,
                       args := (Arg.imm 80#32, ()) } fun n80 =>
               .jump dLen (Arg.var n80.fst, ())))))
        (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun z0 =>
         .let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var pIn, Arg.var z0.fst, ()) } fun z1 =>
         .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
           (Arg.var z1.fst, Arg.imm 146#64, ()) fun _ =>
         .let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 80#32, ()) } fun n80 =>
         .jump dLen (Arg.var n80.fst, ()))) m_s := by
  have hregAll_hs : (Eq (hs.At hsPtr) ⋆ R ⋆ region pIn 146 ⋆ cell64 pLen 0#64) m_s := by
    have h1 := sep_mono (fun _ heq => heq ▸ hm) (by fperm hregAll_m : (Eq m ⋆ _) m_s)
    fperm h1
  refine FC.Head.head_wpRoInd_call rfl (hSigIn _ _ _ _ ?_)
  dsimp only [bsslTls13CertVerifySigInputSpec, vals, Arg.val]
  rw [bv64_signExtend_zero, BitVec.add_zero]
  cases hget : bt.getHash with
  | none =>
    rw [hget] at hRest; dsimp only at hRest
    refine ⟨hs, bt, cid?, R ⋆ region pIn 146 ⋆ cell64 pLen 0#64, hv,
      by fperm hregAll_hs, htr, ?_⟩
    rw [hget]; dsimp only
    sym => fsteps_nogrp; ftactic =>
      refine FC.Head.head_wpRoInd_call rfl (hZero _ _ _ _ ?_)
      dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
      rw [bv64_signExtend_zero, BitVec.add_zero]
      refine ⟨cell64 pLen 0#64 ⋆ Eq m, by fperm hregAll_m, fun mz hmz => ?_⟩
      have hrz := bytes_At_to_region (n := 146) List.length_replicate hmz
      have hrL := cell64_eq_region_8
        (by fperm hrz : (cell64 pLen 0#64 ⋆ _) mz)
      obtain ⟨mfL, hmfL, hRL⟩ := pop_stack_1
        (by fperm hrL : (region pLen 8 ⋆ (region pIn 146 ⋆ Eq m)) mz)
      obtain ⟨mfI, hmfI, hRI⟩ := pop_stack_1 hRL
      sym => fsteps; tactic =>
        exact ⟨mfL, hmfL, by
          dsimp only [wpRoInd, vals, Arg.val]
          exact hdIn (-80#32, ()) mfL ⟨mfI, hmfI, hRI ▸ hRest⟩⟩
  | some th =>
    rw [hget] at hRest; dsimp only at hRest
    obtain ⟨h, hmd, herrF, _, hthL⟩ := srv_cv_bt_getHash_some hget
    have h146Sp : region pIn 146 = (region pIn (98 + h.digestLen) ⋆
        region (pIn + BitVec.ofNat 64 (98 + h.digestLen)) (146 - (98 + h.digestLen))) := by
      cases h <;> exact RegionBytes.region_split_eq (by decide) (by decide)
    obtain ⟨m_rem, hm_eq, hm_R⟩ := sep_eq_rem_intro hm
    have hLenReg : (Eq (hs.At hsPtr) ⋆ region pIn (98 + h.digestLen) ⋆
        region pLen 8 ⋆
        (region (pIn + BitVec.ofNat 64 (98 + h.digestLen)) (146 - (98 + h.digestLen)) ⋆
          Eq m_rem)) m_s := by
      have h1 := cell64_eq_region_8 (by fperm hregAll_m : (cell64 pLen 0#64 ⋆ _) m_s)
      rw [h146Sp] at h1
      have h2 := sep_mono (fun _ heq => heq ▸ hm_eq) (by fperm h1 : (Eq m ⋆ _) m_s)
      fperm h2
    refine ⟨hs, bt, cid?, R ⋆ region pIn 146 ⋆ cell64 pLen 0#64, hv,
      by fperm hregAll_hs, htr, ?_⟩
    rw [hget]; dsimp only
    refine ⟨h, region (pIn + BitVec.ofNat 64 (98 + h.digestLen))
        (146 - (98 + h.digestLen)) ⋆ Eq m_rem,
      hmd, hdisj_s, hLenReg, fun m2 hm2 => ?_⟩
    have hcvEq : certVerifySigInput (decide (0#32 ≠ 0#32)) th =
        clientCertVerifyContent th := by
      have hne : (0#32 ≠ 0#32) ↔ False := by decide
      simp only [hne, decide_false]
      exact (Proofs.Ref.PskMtls.clientCertVerifyContent_eq_spec th).symm
    rw [hcvEq] at hm2
    let sigIn := clientCertVerifyContent th
    have hsigInL : sigIn.length = 98 + h.digestLen := by
      have hstr : (asciiBytes "TLS 1.3, client CertificateVerify").length = 33 := by decide
      simp only [sigIn, clientCertVerifyContent, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil, hstr, hthL]
    have hsigLenTo : (BitVec.ofNat 64 (98 + h.digestLen)).toNat = 98 + h.digestLen := by
      cases h <;> decide
    have hm2_m := srv_cv_m2_repack hsigInL h146Sp hm_eq (by fperm hm2)
    have hm2_reg : (region pIn 146 ⋆ region pLen 8 ⋆ Eq m) m2 := by
      have h1 := cell64_eq_region_8
        (by fperm hm2_m : (cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)) ⋆ _) m2)
      fperm h1
    have hdisj2 : m2.inter ro.mem = ∅ :=
      inter_ro_empty_of_sep hdisj (by fperm hm2_reg) hstkRo
    have hldLen2 := srv_cv_load_cell64 (ro := ro)
      (by fperm hm2 : (cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)) ⋆ _) m2)
    obtain ⟨hmsg8Nz, hbrSig64⟩ := srv_cv_sig64_readable hNullRo hdisj2 hml hm hfb hm2_reg
    have hpubNz : hsPtr + 2200#64 ≠ 0#64 := hsPtrValid_add_ne_null hv (by decide)
    have hbrPub2 : MemBytesReadable m2 (hsPtr + 2200#64) (c0ArrToByteList hs.peer_pubkey) :=
      ⟨_, hs_focus_field (off := 2200) (n := 32) (by decide)
        (SSL_HANDSHAKE.slice_peer_pubkey hs) (by fperm hm2 : (Eq (hs.At hsPtr) ⋆ _) m2)⟩
    have hbrSigIn2 : MemBytesReadable m2 pIn sigIn := ⟨_, by fperm hm2⟩
    sym =>
      fsteps_nogrp; ftactic =>
        refine FC.Head.head_wpRoInd_load rfl hldLen2 ?_
        refine FC.Head.head_wpRoInd_let_of (res := (msgPtr + 8#64, ())) (fun _ h => h) ?_
        refine FC.Head.head_wpRoInd_call rfl (hEd _ _ _ _ ?_)
        dsimp only [bsslEd25519VerifySpec, vals, Arg.val]
        rw [bv64_signExtend_zero, BitVec.add_zero, BitVec.add_zero]
        rw [ite_eq_right (by intro ho; rcases ho with h1 | h1 | ⟨_, h1⟩
                             · exact hpubNz h1
                             · exact hmsg8Nz h1
                             · exact hInNz h1)]
        refine ⟨c0ArrToByteList hs.peer_pubkey, sigIn, (msgBs.drop 8).take 64,
          c0ArrToByteList_length _,
          List.length_take_of_le (by rw [List.length_drop, hml]; decide),
          by rw [hsigInL, hsigLenTo], hbrPub2, hbrSig64, fun _ => hbrSigIn2, ?_⟩
        sym =>
          fsteps_nogrp; ftactic =>
            refine FC.Head.head_wpRoInd_call rfl (hZero _ _ _ _ ?_)
            dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
            rw [bv64_signExtend_zero, BitVec.add_zero]
            refine ⟨cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)) ⋆ Eq m,
              by fperm hm2_m, fun m3 hm3 => ?_⟩
            have hm3_reg : (region pIn 146 ⋆ region pLen 8 ⋆ Eq m) m3 := by
              have h1 := bytes_At_to_region (n := 146) List.length_replicate hm3
              have h2 := cell64_eq_region_8
                (by fperm h1 : (cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)) ⋆ _) m3)
              fperm h2
            cases hok : Spec.ed25519VerifySpec (c0ArrToByteList hs.peer_pubkey) sigIn
                ((msgBs.drop 8).take 64) with
            | false =>
              rw [hok] at hRest; simp only [Bool.false_eq_true, ↓reduceIte] at hRest ⊢
              obtain ⟨mfL, hmfL, hRL⟩ := pop_stack_1
                (by fperm hm3_reg : (region pLen 8 ⋆ (region pIn 146 ⋆ Eq m)) m3)
              obtain ⟨mfI, hmfI, hRI⟩ := pop_stack_1 hRL
              sym => fsteps; tactic =>
                exact ⟨mfL, hmfL, by
                  dsimp only [wpRoInd, vals, Arg.val]
                  exact hdIn (-51#32, ()) mfL ⟨mfI, hmfI, hRI ▸ hRest⟩⟩
            | true =>
              rw [hok] at hRest; simp only [↓reduceIte] at hRest ⊢
              rcases hRest with ⟨hmaxUpd, hQok⟩
              have hdisj3 : m3.inter ro.mem = ∅ :=
                inter_ro_empty_of_sep hdisj (by fperm hm3_reg) hstkRo
              have hm3_hs : (Eq (hs.At hsPtr) ⋆ (region pIn 146 ⋆ region pLen 8 ⋆ R)) m3 := by
                have h1 := sep_mono (fun _ heq => heq ▸ hm)
                  (by fperm hm3_reg : (Eq m ⋆ _) m3)
                fperm h1
              let hs1 := hs.set_negotiated_sig_alg 0x0807#16
              obtain ⟨m3_rem, hm3_eq, hm3_R⟩ := sep_eq_rem_intro hm3_hs
              clear hm3_hs hm3_reg hm3 hm2_m hm2_reg hm2 hbrPub2 hbrSigIn2 hbrSig64
                hldLen2 hLenReg hregAll_m hregAll_hs
              sym =>
                fsteps_nogrp; ftactic =>
                  rename_i m4 hm4_hs1 hdisj4
                  have hm4_full : (Eq (hs1.At hsPtr) ⋆
                      (region pIn 146 ⋆ region pLen 8 ⋆ R)) m4 :=
                    sep_eq_rem_elim (by dsimp only [hs1]; exact hm4_hs1) hm3_R
                  have htr1 : TranscriptStructMem ro (hsPtr + 48#64) bt cid?
                      hs1.transcript.buffer (hs1.transcript.At (hsPtr + 48#64)) := htr
                  have hfoc4 := hs_focus_field (off := 48) (n := 248) (by decide)
                    (SSL_HANDSHAKE.slice_transcript hs1) hm4_full
                  have htr4 : (TranscriptStructMem ro (hsPtr + 48#64) bt cid?
                      hs1.transcript.buffer ⋆
                      hsFieldFrame hs1 hsPtr 48 248
                        (region pIn 146 ⋆ region pLen 8 ⋆ R)) m4 :=
                    sep_mono (fun _ heq => heq ▸ htr1) hfoc4
                  have hfb4 : TrFrameBytesReadable ro m4
                      (hsFieldFrame hs1 hsPtr 48 248
                        (region pIn 146 ⋆ region pLen 8 ⋆ R)) msgPtr msgBs := by
                    intro mr hmr
                    unfold hsFieldFrame at hmr
                    obtain ⟨mRest, mR, hu, hd, _, hR⟩ := sep_iff.mp
                      (by fperm hmr : ((Eq ((hs1.toBytes.take 48).At hsPtr) ⋆
                        Eq ((hs1.toBytes.drop (48 + 248)).At (hsPtr + 48#64 + 248#64)) ⋆
                        region pIn 146 ⋆ region pLen 8) ⋆ R) mr)
                    obtain ⟨R', hR'⟩ := hfb mR hR
                    exact ⟨Eq mRest ⋆ R', by
                      have h1 : (Eq mRest ⋆ (Eq (msgBs.At msgPtr) ⋆ R')) mr :=
                        sep_iff.mpr ⟨mRest, mR, hu, hd, rfl, hR'⟩
                      fperm h1⟩
                  refine FC.Head.head_wpRoInd_call rfl (hTrUpd _ _ _ _ ?_)
                  dsimp only [bsslTranscriptUpdateSpec, vals, Arg.val]
                  refine ⟨bt, cid?, hs1.transcript.buffer,
                    hsFieldFrame hs1 hsPtr 48 248
                      (region pIn 146 ⋆ region pLen 8 ⋆ R), ?_⟩
                  rw [ite_eq_right (by simp [herrF]), hmd]
                  refine ⟨msgBs, hml, hmaxUpd h hmd, hdisj4, htr4, hfb4, fun m5 hm5 => ?_⟩
                  have hmdUpd : (bt.update msgBs).2.md? = some h := by
                    unfold BufferedTranscript.update
                    rw [ite_eq_right (by simp [herrF]), hmd]
                  have herrUpd : (bt.update msgBs).2.err = false := by
                    unfold BufferedTranscript.update
                    rw [ite_eq_right (by simp [herrF]), hmd]; exact herrF
                  rcases sep_iff.mp hm5 with ⟨mTr5, mFr5, hu5, hd5, hTr5, hFr5⟩
                  obtain ⟨tr5, hbuf5, rfl, htrStruct5⟩ :=
                    srv_cv_tr_to_struct hmdUpd herrUpd hTr5
                  let hs5 := hs1.set_transcript tr5
                  have hm5_eq_tr : (Eq (tr5.At (hsPtr + 48#64)) ⋆
                      hsFieldFrame hs1 hsPtr 48 248
                        (region pIn 146 ⋆ region pLen 8 ⋆ R)) m5 :=
                    sep_iff.mpr ⟨tr5.At (hsPtr + 48#64), mFr5, hu5, hd5, rfl, hFr5⟩
                  have hm5_hs5 : (Eq (hs5.At hsPtr) ⋆
                      (region pIn 146 ⋆ region pLen 8 ⋆ R)) m5 :=
                    hs_repack_field (hs' := hs5) (SSL_TRANSCRIPT.toBytes_length tr5)
                      (by decide) (SSL_HANDSHAKE.set_transcript_toBytes hs1 tr5) hm5_eq_tr
                  obtain ⟨mfL, hmfL, hRL⟩ := pop_stack_1
                    (by fperm hm5_hs5 : (region pLen 8 ⋆ (region pIn 146 ⋆
                      (Eq (hs5.At hsPtr) ⋆ R))) m5)
                  obtain ⟨mfI, hmfI, hRI⟩ := pop_stack_1 hRL
                  sym => fsteps; tactic =>
                    exact ⟨mfL, hmfL, by
                      dsimp only [wpRoInd, vals, Arg.val]
                      exact hdIn (1#32, ()) mfL ⟨mfI, hmfI,
                        hQok hs5 mfI rfl htrStruct5 hRI⟩⟩

set_option maxHeartbeats 500000 in
/-- WP soundness proof for `bssl_tls13_srv_read_client_cert_verify`. -/
public theorem bssl_tls13_srv_read_client_cert_verify_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hU16 : Γ.Has "pm_read_u16" (pmReadU16Spec ro))
    (hU24 : Γ.Has "pm_read_u24" (pmReadU24Spec ro))
    (hSigIn : Γ.Has "bssl_tls13_cert_verify_sig_input" (bsslTls13CertVerifySigInputSpec ro))
    (hEd : Γ.Has "bssl_ed25519_verify" (bsslEd25519VerifySpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro)) :
    ∀ a m Q X, bsslTls13SrvReadClientCertVerifySpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_srv_read_client_cert_verify_body a m Q X := by
  rintro ⟨hsPtr, msgPtr, msgLen, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13SrvReadClientCertVerifySpec] at hPre
  unfold Func.wpRoInd bssl_tls13_srv_read_client_cert_verify_body
  by_cases hnull : hsPtr = 0#64 ∨ msgPtr = 0#64
  · rw [ite_eq_left hnull] at hPre
    rcases hnull with rfl | rfl
    · sym => fsteps
    · by_cases h1 : hsPtr = 0#64 <;> (try subst h1) <;> sym => fsteps
  · rw [ite_eq_right hnull] at hPre
    rcases not_or.mp hnull with ⟨hhsNz, hmsgNz⟩
    rcases hPre with ⟨hs, bt, cid?, msgBs, R, hv, hdisj, hml, htr, hm, hfb, hBody⟩
    have hmax : msgBs.length < 2 ^ 64 := hml ▸ msgLen.isLt
    have hbr : BytesReadable ro m msgPtr msgBs :=
      bytesReadable_of_frame hm (trFrameBytesReadable_to_frame hfb)
    have hldCv : loadVal (roLoadMem ro.mem m) i8 (hsPtr + 19#64) = some hs.cert_verified := by
      have h := loadVal_bits_mem_off ro hsPtr hs.toBytes 2752 19 8 hs.cert_verified R m
        (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
        (SSL_HANDSHAKE.slice_cert_verified hs) hm
      simpa using h
    by_cases hcv0 : hs.cert_verified = 0#8
    · rw [ite_eq_left hcv0] at hBody
      sym =>
        fsteps_nogrp
        all_goals tactic =>
          first
          | exact hBody
          | exact absurd ‹_› hhsNz
          | exact absurd ‹_› hmsgNz
          | (exfalso; rw [hcv0] at *; bv_omega)
    · rw [ite_eq_right hcv0] at hBody
      by_cases hlt4 : msgLen.toNat < 4
      · rw [ite_eq_left hlt4] at hBody
        sym =>
          fsteps_nogrp
          all_goals tactic =>
            first
            | exact hBody
            | exact absurd ‹_› hhsNz
            | exact absurd ‹_› hmsgNz
            | (exfalso; apply hcv0; bv_omega)
            | (exfalso; omega)
      · rw [ite_eq_right hlt4] at hBody
        have hld0 : loadVal (roLoadMem ro.mem m) i8
            (msgPtr + BitVec.signExtend 64 (0 : Val i32)) = some (msgBs.getD 0 0).toBitVec := by
          rw [add_sext0]
          simpa using load_byte_getD_of_bytesReadable hbr (off := 0) (by omega) hmax
        by_cases hmt15 : msgBs.getD 0 0 ≠ 15
        · rw [ite_eq_left hmt15] at hBody
          have hmtBv : (msgBs.getD 0 0).toBitVec ≠ 15#8 := fun h =>
            hmt15 (UInt8.eq_of_toBitVec_eq h)
          sym =>
            fsteps_nogrp
            all_goals (try (tactic =>
              first
              | exact absurd ‹_› hhsNz
              | exact absurd ‹_› hmsgNz
              | (exfalso; apply hcv0; bv_omega)
              | (exfalso; omega)))
            ftactic =>
              refine FC.Head.head_wpRoInd_load rfl hld0 ?_
              sym =>
                fsteps_nogrp
                all_goals tactic =>
                  first
                  | exact hBody
                  | (exfalso; apply hmtBv; bv_omega)
        · rw [ite_eq_right hmt15] at hBody
          have hmtEq : (msgBs.getD 0 0).toBitVec = 15#8 := by
            rw [Classical.not_not.mp hmt15]; rfl
          sym =>
            fsteps_nogrp
            all_goals (try (tactic =>
              first
              | exact absurd ‹_› hhsNz
              | exact absurd ‹_› hmsgNz
              | (exfalso; apply hcv0; bv_omega)
              | (exfalso; omega)))
            ftactic =>
              refine FC.Head.head_wpRoInd_load rfl hld0 ?_
              sym =>
                fsteps_nogrp
                all_goals (try (tactic => (exfalso; rw [hmtEq] at *; bv_omega)))
                ftactic =>
                  refine call_pm_read_u24 hU24 hbr (off := 1) (by omega) hmax
                    (by dsimp only [Arg.val]; rfl) ?_
                  obtain ⟨hblenZ, hblenLt⟩ := bv64_zext32_pmU24_lt msgBs 1
                  let blen := cwReadU24Nat msgBs 1
                  by_cases hblenBad : 4 + blen ≠ msgLen.toNat ∨ blen < 4
                  · rw [ite_eq_left hblenBad] at hBody
                    sym =>
                      fsteps_nogrp
                      all_goals tactic =>
                        first
                        | exact hBody
                        | (exfalso; rcases hblenBad with hne | hlt <;>
                            simp only [hblenZ, BitVec.toNat_add,
                              show (4 : BitVec 64).toNat = 4 from rfl] at * <;> omega)
                  rw [ite_eq_right hblenBad] at hBody
                  rcases not_or.mp hblenBad with ⟨hblenEq, hblenGe4⟩
                  have hblenEq' : 4 + blen = msgLen.toNat := Classical.not_not.mp hblenEq
                  sym =>
                    fsteps_nogrp
                    all_goals (try (tactic =>
                      (exfalso; simp only [hblenZ,
                        show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)))
                    ftactic =>
                      refine call_pm_read_u16 hU16 hbr (off := 4) (by omega) hmax
                        (by dsimp only [Arg.val]; rfl) ?_
                      sym => fsteps_nogrp; ftactic =>
                        refine call_pm_read_u16 hU16 hbr (off := 6) (by omega) hmax
                          (by dsimp only [Arg.val]; rfl) ?_
                        let sigAlgBv := pmReadU16Bv (msgBs.getD 4 0) (msgBs.getD (4 + 1) 0)
                        have hsalgNat : sigAlgBv.toNat = cwReadU16Nat msgBs 4 :=
                          pmReadU16Bv_toNat _ _
                        obtain ⟨hsigLenZ, hsigLenLt⟩ := bv64_zext16_pmU16_lt msgBs 6
                        let sigLen := cwReadU16Nat msgBs 6
                        by_cases hslBad : 4 + sigLen ≠ blen
                        · rw [ite_eq_left hslBad] at hBody
                          sym => fsteps_nogrp; all_goals tactic =>
                            first
                            | exact hBody
                            | (exfalso; simp only [hblenZ, hsigLenZ, BitVec.toNat_add,
                                show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)
                        rw [ite_eq_right hslBad] at hBody
                        have hslEq : 4 + sigLen = blen := Classical.not_not.mp hslBad
                        by_cases halg : cwReadU16Nat msgBs 4 ≠ 0x0807
                        · rw [ite_eq_left halg] at hBody
                          have halg32 : BitVec.setWidth 32 sigAlgBv ≠ 0x0807#32 := fun h =>
                            halg (by
                              have h1 := congrArg BitVec.toNat h
                              rw [bv_zext_toNat (by decide : 16 ≤ 32), hsalgNat] at h1
                              exact h1)
                          sym => fsteps_nogrp; all_goals tactic =>
                            first
                            | exact hBody
                            | exact absurd ‹_› halg32
                            | (exfalso; simp only [hblenZ, hsigLenZ, BitVec.toNat_add,
                                show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)
                        rw [ite_eq_right halg] at hBody
                        have halgEq : sigAlgBv = 0x0807#16 :=
                          BitVec.eq_of_toNat_eq (by
                            rw [hsalgNat, Classical.not_not.mp halg]; rfl)
                        by_cases hsl64 : sigLen ≠ 64
                        · rw [ite_eq_left hsl64] at hBody
                          have hslNe64 : BitVec.setWidth 64
                              (pmReadU16Bv (msgBs.getD 6 0) (msgBs.getD 7 0)) ≠ 64#64 :=
                            fun h => hsl64 (by dsimp only [sigLen]; rw [← hsigLenZ, h]; rfl)
                          sym => fsteps_nogrp; all_goals tactic =>
                            first
                            | exact hBody
                            | exact absurd ‹_› hslNe64
                            | (exfalso; rw [halgEq] at *; bv_omega)
                            | (exfalso; simp only [hblenZ, hsigLenZ, BitVec.toNat_add,
                                show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)
                        rw [ite_eq_right hsl64] at hBody
                        have hsl64' : sigLen = 64 := Classical.not_not.mp hsl64
                        have hml72 : msgBs.length = 72 := by omega
                        have hmsgLen72 : msgLen = 72#64 :=
                          BitVec.eq_of_toNat_eq (by rw [← hml, hml72]; rfl)
                        subst hmsgLen72
                        sym =>
                          fsteps_nogrp
                          all_goals (try (tactic =>
                            first
                            | (exfalso; rw [halgEq] at *; bv_omega)
                            | (exfalso; simp only [hblenZ, hsigLenZ,
                                show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)))
                          ftactic =>
                            rename_i pIn bsIn _ hbsIn hInRo _ _ dIn hdIn _
                              _ _ _ h0 _ _ _ _ _ h1 _ _ _ _ _ h2 _ _ _ _ _ h3 _ _
                              _ _ _ h4 _ _ _ _ _ h5 _ _ _ _ _ h6 _ _ _ _ _ h7 _ _
                              _ _ _ h8 _ _ _ _ _ h9 _ _ _ _ _ h10 _ _ _ _ _ h11 _ _
                              _ _ _ h12 _ _ _ _ _ h13 _ _ _ _ _ h14 _ _ _ _ _ h15 _ _
                              _ _ _ h16 _ _ _ _ _ h17 _ _
                              m18 pk18 _ h18 hm18 hdisj18
                              pLen bsLen _ hbsLen hLenRo _ _ dLen hdLen
                              m_s hm_s hdisj_s
                            have hInNz : pIn ≠ 0#64 :=
                              stackalloc_ne_null_of_nullRo hNullRo (by omega) hInRo
                            have hregIn18 : (region pIn 146 ⋆ Eq m) m18 := by
                              dsimp only [bytes] at hm18
                              have h1 := bytes_At_to_region (by omega : pk18.length = 146)
                                (by fperm hm18 : (Eq (pk18.At pIn) ⋆ _) m18)
                              fperm h1
                            have hroIn := region_inter_ro_of_mem_disj hdisj18 hregIn18
                            have hroLen : ∀ ma, region pLen 8 ma → ma.inter ro.mem = ∅ := by
                              rintro ma ⟨b, hb, rfl⟩
                              exact bytes_inter_ro_same_len hLenRo (by omega)
                            have hstkRo : ∀ ma, (region pIn 146 ⋆ region pLen 8) ma →
                                ma.inter ro.mem = ∅ := by
                              intro ma hma
                              rcases sep_iff.mp hma with ⟨ma1, ma2, rfl, _, h1, h2⟩
                              refine Tls13Enc.mem_inter_empty_iff.mpr fun k hk => ?_
                              rcases mem_union_iff.mp hk with ha | hb
                              · exact Tls13Enc.mem_inter_empty_iff.mp (hroIn ma1 h1) k ha
                              · exact Tls13Enc.mem_inter_empty_iff.mp (hroLen ma2 h2) k hb
                            have hregAll_m : (region pIn 146 ⋆ cell64 pLen 0#64 ⋆ Eq m) m_s := by
                              dsimp only [bytes] at hm_s
                              change (Eq m18 ⋆ cell64 pLen 0#64) m_s at hm_s
                              have h1 := sep_mono (fun _ heq => heq ▸ hregIn18) hm_s
                              fperm h1
                            dsimp only [sigAlgBv] at halgEq
                            rw [halgEq]
                            exact srv_cv_body_wp hNullRo hSigIn hEd hZero hTrUpd
                              hv hInNz hdisj hdisj_s hml72 htr hm hregAll_m hstkRo
                              hdIn hdLen hfb hBody

#assert_std3 bssl_tls13_srv_read_client_cert_verify_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
