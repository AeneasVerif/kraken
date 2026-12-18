/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Rfc8446Record
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecordM7b
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecordM7b
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecordM7b.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.WnfSyntax
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfSyntax
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for Zero-Stack `bssl_tls_open_record_m7b`
(`Proofs.Ssl.TlsRecordM7b.bssl_tls_open_record_m7b`)

Proves `bssl_tls_open_record_m7b` against `bsslTlsOpenRecordM7bSpec ro` across ALL error branches
and BOTH disjoint (`out_pt ≠ rec + 5`, Case 3) AND exact in-place (`out_pt = rec + 5`, Case 4)
AEAD decryption modes, with zero `inner_buf[16688]` stack array (`57` B stackalloc), explicit
`*out_len_cap` enforcement, complete zeroization on every error & trailing-pad scrub on success,
and exact RFC 8446 `TLSCiphertext.{open,openWire}` refinement!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecordM7b

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecordM7b
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecordM7b
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord
open scoped LeanQbe.T.FC

private theorem m7b_open_unpack_base {ro : RoState} {actx : SSL_AEAD_CTX}
    {actxPtr recPtr outCapPtr outTypePtr : BitVec 64} {outCap : BitVec 64}
    {b0 b3 b4 : UInt8} {rest : List UInt8} {R_in : Mem 64 → Prop} {m : Mem 64}
    (hdisj : m.inter ro.mem = ∅) (hrestLt : rest.length + 5 ≤ 2 ^ 64)
    (hmIn : (Eq (actx.At actxPtr) ⋆
      Eq ((b0 :: 0x03 :: 0x03 :: b3 :: b4 :: rest).At recPtr) ⋆
      cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆ R_in) m) :
    let hdrBs : List UInt8 := [b0, 0x03, 0x03, b3, b4]
    ∃ otOld : List UInt8, otOld.length = 1 ∧
      (actx.toBytes.At actxPtr).inter ro.mem = ∅ ∧
      (hdrBs.At recPtr).inter ro.mem = ∅ ∧
      (rest.At (recPtr + 5#64)).inter ro.mem = ∅ ∧
      ((Int.toBytes 8 outCap.toInt).At outCapPtr).inter ro.mem = ∅ ∧
      (otOld.At outTypePtr).inter ro.mem = ∅ ∧
      (Eq (actx.At actxPtr) ⋆ bytes recPtr hdrBs ⋆ bytes (recPtr + 5#64) rest ⋆
        cell64 outCapPtr outCap ⋆ bytes outTypePtr otOld ⋆ withRoDisj R_in ro.mem) m := by
  intro hdrBs
  have hRS := bytes_append_eq recPtr hdrBs rest (by simp [hdrBs]; omega)
  have hmS : (Eq (actx.At actxPtr) ⋆ bytes recPtr hdrBs ⋆ bytes (recPtr + 5#64) rest ⋆
      cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆ withRoDisj R_in ro.mem) m := by
    have h1 := sep_carry_ro_disj_w hdisj hmIn
    dsimp only [bytes] at hRS ⊢
    rw [show (b0 :: 0x03 :: 0x03 :: b3 :: b4 :: rest : List UInt8) = hdrBs ++ rest from rfl,
      ← hRS] at h1
    fperm h1
  obtain ⟨m1, m2, hu, hd, ⟨otOld, hotL, rfl⟩, h2, hdOt, _⟩ := inter_ro_sep_elim hdisj
    (by fperm hmS : (region outTypePtr 1 ⋆ _) m)
  have hmS2 : (Eq (actx.At actxPtr) ⋆ bytes recPtr hdrBs ⋆ bytes (recPtr + 5#64) rest ⋆
      cell64 outCapPtr outCap ⋆ bytes outTypePtr otOld ⋆ withRoDisj R_in ro.mem) m := by
    have h := sep_iff.mpr ⟨otOld.At outTypePtr, m2, hu, hd, rfl, h2⟩
    dsimp only [bytes] at h ⊢; fperm h
  refine ⟨otOld, hotL, ?_, ?_, ?_, ?_, hdOt, hmS2⟩
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
      (by fperm hmS2 : (Eq (actx.At actxPtr) ⋆ _) m)
    dsimp only [SSL_AEAD_CTX.At] at hmp; exact hmp ▸ hdp
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
      (by fperm hmS2 : (bytes recPtr hdrBs ⋆ _) m)
    exact hmp ▸ hdp
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
      (by fperm hmS2 : (bytes (recPtr + 5#64) rest ⋆ _) m)
    exact hmp ▸ hdp
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
      (by fperm hmS2 : (cell64 outCapPtr outCap ⋆ _) m)
    rw [cell64_eq_bytes] at hmp; exact hmp ▸ hdp

private theorem m7b_open_hdM5 {roMem m5 : Mem 64} {actx : SSL_AEAD_CTX} {iovV : CRYPTO_IOVEC}
    {adPtr iovPtr noncePtr hdrPtr actxPtr recPtr outCapPtr outTypePtr : BitVec 64}
    {segAd segIov segN segHdr nonceBs hdrBs rest otOld : List UInt8}
    {outCap : BitVec 64} {R_in : Mem 64 → Prop}
    (hIovL : segIov.length = 24) (hNL : segN.length = 12) (hnonceL : nonceBs.length = 12)
    (hHdrL : segHdr.length = 5) (hhdrL : hdrBs.length = 5)
    (hdAd : (segAd.At adPtr).inter roMem = ∅) (hdIov : (segIov.At iovPtr).inter roMem = ∅)
    (hdN : (segN.At noncePtr).inter roMem = ∅) (hdHdr : (segHdr.At hdrPtr).inter roMem = ∅)
    (hdActx : (actx.toBytes.At actxPtr).inter roMem = ∅)
    (hdRecH : (hdrBs.At recPtr).inter roMem = ∅)
    (hdRest : (rest.At (recPtr + 5#64)).inter roMem = ∅)
    (hdCap : ((Int.toBytes 8 outCap.toInt).At outCapPtr).inter roMem = ∅)
    (hdOt : (otOld.At outTypePtr).inter roMem = ∅)
    (hm5 : (Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆ bytes hdrPtr hdrBs ⋆
      (Eq (actx.At actxPtr) ⋆ bytes recPtr hdrBs ⋆ bytes (recPtr + 5#64) rest ⋆
        cell64 outCapPtr outCap ⋆ bytes outTypePtr otOld ⋆ withRoDisj R_in roMem) ⋆
      bytes adPtr segAd) m5) : m5.inter roMem = ∅ := by
  have hm5R : (bytes adPtr segAd ⋆ (Eq (iovV.At iovPtr) ⋆ (bytes noncePtr nonceBs ⋆
      (bytes hdrPtr hdrBs ⋆ (Eq (actx.At actxPtr) ⋆ (bytes recPtr hdrBs ⋆
       (bytes (recPtr + 5#64) rest ⋆ (cell64 outCapPtr outCap ⋆
        (bytes outTypePtr otOld ⋆ withRoDisj R_in roMem))))))))) m5 := by fperm hm5
  exact inter_ro_sep_of hm5R (fun _ h => h ▸ hdAd) fun _ h => inter_ro_sep_of h
    (fun _ h => by dsimp only [CRYPTO_IOVEC.At] at h; exact h ▸
      inter_ro_bytes_same_len (by rw [hIovL, CRYPTO_IOVEC.toBytes_length]) hdIov)
    fun _ h => inter_ro_sep_of h
      (fun _ h => h ▸ inter_ro_bytes_same_len (by rw [hNL, hnonceL]) hdN)
      fun _ h => inter_ro_sep_of h
        (fun _ h => h ▸ inter_ro_bytes_same_len (by rw [hHdrL, hhdrL]) hdHdr)
        fun _ h => inter_ro_sep_of h
          (fun _ h => by dsimp only [SSL_AEAD_CTX.At] at h; exact h ▸ hdActx)
          fun _ h => inter_ro_sep_of h (fun _ h => h ▸ hdRecH)
            fun _ h => inter_ro_sep_of h (fun _ h => h ▸ hdRest)
              fun _ h => inter_ro_sep_of h
                (fun _ h => by rw [cell64_eq_bytes] at h; exact h ▸ hdCap)
                fun _ h => inter_ro_sep_of h (fun _ h => h ▸ hdOt) (fun _ h => h.2)

private theorem m7b_open_outcome_content_le {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    {seq : UInt64} {b0 b3 b4 : UInt8} {rest content : List UInt8} {ctype : UInt8}
    (hrestL : rest.length = b3.toNat * 256 + b4.toNat)
    (h16 : 16 ≤ b3.toNat * 256 + b4.toNat) (hmaxW : b3.toNat * 256 + b4.toNat ≤ 16704)
    (hseqNe : seq ≠ UInt64.ofNat (2 ^ 64 - 1))
    (hok : bsslOpenOutcome c keys seq (b0 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) =
      .ok content ctype) :
    content.length ≤ b3.toNat * 256 + b4.toNat - 16 := by
  dsimp only [bsslOpenOutcome] at hok
  have hseqB : (seq == UInt64.ofNat (2 ^ 64 - 1)) = false := beq_false_of_ne hseqNe
  simp only [show (rest.length != b3.toNat * 256 + b4.toNat) = false by simp [hrestL],
    show ¬ (b3.toNat * 256 + b4.toNat > bsslMaxEncryptedLen) by
      dsimp only [bsslMaxEncryptedLen]; omega,
    hseqB, show ¬ (b3.toNat * 256 + b4.toNat < 16) by omega,
    bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hok
  cases hopen : Tls13.tls13AeadOpen c keys.key (Tls13.tls13RecordNonce keys.iv seq)
      [b0, 0x03, 0x03, b3, b4] rest with
  | none => rw [hopen] at hok; cases hok
  | some inner =>
    rw [hopen] at hok; dsimp only at hok
    have hinL : inner.length = b3.toNat * 256 + b4.toNat - 16 := by
      rw [tls13AeadOpen_length c _ _ _ _ _ hopen, hrestL]
    by_cases h1 : b3.toNat * 256 + b4.toNat - 16 > tls13MaxInnerPlainLen
    · rw [ite_eq_left h1] at hok; cases hok
    rw [ite_eq_right h1] at hok
    by_cases h2 : (b0 != ssl3RtApplicationData) = true
    · rw [ite_eq_left h2] at hok; cases hok
    rw [ite_eq_right h2] at hok
    cases hsc : Spec.tls13UnpadScanBssl inner with
    | none => rw [hsc] at hok; cases hok
    | some pair =>
      rcases pair with ⟨cont', ct'⟩
      rw [hsc] at hok; dsimp only at hok
      have hpos := unpad_final_disj inner (by omega)
      rcases hpos with ⟨_, hNone⟩ | ⟨_, hlt, hSome⟩
      · rw [hNone] at hsc; cases hsc
      · rw [hSome, Option.some.injEq, Prod.mk.injEq] at hsc
        rcases hsc with ⟨rfl, rfl⟩
        split at hok
        · cases hok
        · split at hok
          · cases hok
          · cases hok; simp only [List.length_take, hinL]; omega

private theorem m7b_open_aead_and_post_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hAead : EvpAeadDispatch ro Ψ)
    {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    {actxPtr recPtr outPtPtr outCapPtr outTypePtr hdrPtr noncePtr iovPtr adPtr : BitVec 64}
    {actx : SSL_AEAD_CTX} {outCap : BitVec 64} {b0 b3 b4 : UInt8}
    {rest nonceBs otOld : List UInt8} {R R_in : Mem 64 → Prop} {m5' : Mem 64}
    {Q_ad : Post [i64]} {X_ad : XPost} {doneAd : Cont [i64]}
    (hInv : SslAeadCtxInv ro actx c keys (UInt64.ofBitVec actx.seq))
    (hseqNe : actx.seq ≠ 0xffffffffffffffff#64)
    (hrestL : rest.length = b3.toNat * 256 + b4.toNat)
    (h16 : 16 ≤ b3.toNat * 256 + b4.toNat) (hmaxW : b3.toNat * 256 + b4.toNat ≤ 16704)
    (hnonceL : nonceBs.length = 12) (hnonceEq : nonceBs =
      Tls13.tls13RecordNonce keys.iv (UInt64.ofBitVec actx.seq))
    (hotL : otOld.length = 1)
    (hm5' :
      let iovV : CRYPTO_IOVEC :=
        ⟨outPtPtr, recPtr + 5#64, BitVec.ofNat 64 (b3.toNat * 256 + b4.toNat)⟩
      let adV : CRYPTO_IVEC := { «in» := hdrPtr, len := 5#64 }
      (Eq (adV.At adPtr) ⋆ Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
        bytes hdrPtr [b0, 0x03, 0x03, b3, b4] ⋆
        (Eq (actx.At actxPtr) ⋆ bytes recPtr [b0, 0x03, 0x03, b3, b4] ⋆
          bytes (recPtr + 5#64) rest ⋆ cell64 outCapPtr outCap ⋆
          bytes outTypePtr otOld ⋆ withRoDisj R_in ro.mem)) m5')
    (hMode :
      let wireLen := b3.toNat * 256 + b4.toNat
      let innerLen := wireLen - 16
      let recBs5 := b0 :: 0x03 :: 0x03 :: b3 :: b4 :: rest
      (R_in = (region outPtPtr innerLen ⋆ R) ∧
       match bsslOpenOutcome c keys (UInt64.ofBitVec actx.seq) recBs5 with
       | .err alert =>
         ∀ mO, (Eq (actx.At actxPtr) ⋆ Eq (recBs5.At recPtr) ⋆
           Eq ((List.replicate innerLen 0).At outPtPtr) ⋆ cell64 outCapPtr outCap ⋆
           region outTypePtr 1 ⋆ R ⋆ region hdrPtr 5 ⋆ region noncePtr 12 ⋆
           region iovPtr 24 ⋆ region adPtr 16) mO →
           doneAd (-BitVec.setWidth 64 (BitVec.ofNat 32 alert.toNat), ()) mO
       | .ok content ctype =>
         ∀ mO, (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆ Eq (recBs5.At recPtr) ⋆
           Eq ((content ++ List.replicate (innerLen - content.length) 0).At outPtPtr) ⋆
           cell64 outCapPtr (BitVec.ofNat 64 content.length) ⋆
           cell (t := i8) outTypePtr ctype.toBitVec ⋆ R ⋆ region hdrPtr 5 ⋆
           region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16) mO →
           doneAd (1#64, ()) mO) ∨
      (outPtPtr = recPtr + 5#64 ∧ R_in = R ∧
       match bsslOpenOutcome c keys (UInt64.ofBitVec actx.seq) recBs5 with
       | .err alert =>
         ∀ mO, (Eq (actx.At actxPtr) ⋆
           Eq (([b0, 0x03, 0x03, b3, b4] ++ List.replicate innerLen 0 ++
             rest.drop innerLen).At recPtr) ⋆ cell64 outCapPtr outCap ⋆
           region outTypePtr 1 ⋆ R ⋆ region hdrPtr 5 ⋆ region noncePtr 12 ⋆
           region iovPtr 24 ⋆ region adPtr 16) mO →
           doneAd (-BitVec.setWidth 64 (BitVec.ofNat 32 alert.toNat), ()) mO
       | .ok content ctype =>
         ∀ mO, (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆
           Eq (([b0, 0x03, 0x03, b3, b4] ++ content ++
             List.replicate (innerLen - content.length) 0 ++ rest.drop innerLen).At recPtr) ⋆
           cell64 outCapPtr (BitVec.ofNat 64 content.length) ⋆
           cell (t := i8) outTypePtr ctype.toBitVec ⋆ R ⋆ region hdrPtr 5 ⋆
           region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16) mO →
           doneAd (1#64, ()) mO)) :
    let wireLen := b3.toNat * 256 + b4.toNat
    let innerLen := wireLen - 16
    ∃ (pAead : BitVec 64) (aeadV : EVP_AEAD) (R_ro : Mem 64 → Prop),
      ro.addr (evpAeadSym c) = some pAead ∧ actx.ctx.aead = pAead ∧
      (Eq (aeadV.At actx.ctx.aead) ⋆ R_ro) ro.mem ∧
      wpRoInd ro Γ Ψ Q_ad X_ad
        (.callInd (as := [i64, i64, i64, i64, i64, i64]) (bs := [i32]) (.var aeadV.openv)
          (.var (actxPtr + 24#64), .var iovPtr, .imm 1, .var noncePtr, .var adPtr, .imm 1, ())
          fun rc =>
          .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0, ()) } fun p27 =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var noncePtr, .var p27.1, ()) } fun p28 =>
          .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
            (.var p28.1, .imm 12, ()) fun _ =>
          m7bOpenPostOpenvExpr actxPtr outPtPtr outCapPtr outTypePtr hdrPtr
            (BitVec.ofNat 64 innerLen) rc.1 doneAd) m5' := by
  let wireLen := b3.toNat * 256 + b4.toNat; let innerLen := wireLen - 16
  let hIov : CRYPTO_IOVEC := ⟨outPtPtr, recPtr + 5#64, BitVec.ofNat 64 wireLen⟩
  let hAd : CRYPTO_IVEC := { «in» := hdrPtr, len := 5#64 }
  let hdrBs : List UInt8 := [b0, 0x03, 0x03, b3, b4]
  let recBs5 : List UInt8 := b0 :: 0x03 :: 0x03 :: b3 :: b4 :: rest
  have hwireBvNat : (BitVec.ofNat 64 wireLen).toNat = wireLen := by wnf; omega
  have hRS := bytes_append_eq recPtr hdrBs rest (by simp [hdrBs, hrestL]; omega)
  let op := Tls13.tls13AeadOpen c keys.key nonceBs hdrBs rest
  let outBs := match op with
    | some pt => pt
    | none => List.replicate ((BitVec.ofNat 64 wireLen).toNat - 16) 0
  have houtBsL : outBs.length = innerLen := by
    dsimp only [outBs, op, innerLen]
    cases hop : Tls13.tls13AeadOpen c keys.key nonceBs hdrBs rest with
    | none => rw [List.length_replicate, hwireBvNat]
    | some pt => rw [tls13AeadOpen_length c _ _ _ _ _ hop, hrestL]
  have hOpenRes :
      ((if op.isSome then 1#32 else 0#32) = 0#32 ∧
        Tls13.tls13AeadOpen c keys.key (Tls13.tls13RecordNonce keys.iv (UInt64.ofBitVec actx.seq))
          hdrBs rest = none) ∨
      ((if op.isSome then 1#32 else 0#32) = 1#32 ∧
        Tls13.tls13AeadOpen c keys.key (Tls13.tls13RecordNonce keys.iv (UInt64.ofBitVec actx.seq))
          hdrBs rest = some outBs) := by
    dsimp only [outBs, op]; rw [← hnonceEq]
    have hcases : ∀ x : Option (List UInt8),
        ((if x.isSome then 1#32 else 0#32) = 0#32 ∧ x = none) ∨
        ((if x.isSome then 1#32 else 0#32) = 1#32 ∧ x = some (match x with
          | some pt => pt
          | none => List.replicate ((BitVec.ofNat 64 wireLen).toNat - 16) 0)) := by
      rintro (_ | pt)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    exact hcases _
  rcases hMode with ⟨hRin, hOutcome⟩ | ⟨hEqIn, hRin, hOutcome⟩
  · -- Case A: disjoint `outPtPtr` (EAes / EChaCha Case 3)
    dsimp only at hm5'
    rw [hRin] at hm5'
    obtain ⟨pAead, aeadV, R_ro, hpAddr, _, hroV, _, _, hOpenvInd⟩ :=
      evpAeadDispatch_lookup hAead c
    have haeadEq : actx.ctx.aead = pAead := Option.some.inj (hInv.2.2.1.symm.trans hpAddr)
    refine ⟨pAead, aeadV, R_ro, hpAddr, haeadEq, haeadEq ▸ hroV, ?_⟩
    obtain ⟨outOld, houtOldL, hm5Out⟩ : ∃ outOld : List UInt8, outOld.length = innerLen ∧
        (Eq (hAd.At adPtr) ⋆ Eq (hIov.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆ bytes hdrPtr hdrBs ⋆
          Eq (actx.At actxPtr) ⋆ bytes recPtr hdrBs ⋆ bytes (recPtr + 5#64) rest ⋆
          cell64 outCapPtr outCap ⋆ bytes outTypePtr otOld ⋆ bytes outPtPtr outOld ⋆
          withRoDisj R ro.mem) m5' := by
      rcases sep_iff.mp (by
          dsimp only [hAd, hIov, hdrBs] at hm5' ⊢; fperm hm5' :
          (withRoDisj (region outPtPtr innerLen ⋆ R) ro.mem ⋆
            (Eq (hAd.At adPtr) ⋆ Eq (hIov.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
              bytes hdrPtr hdrBs ⋆ Eq (actx.At actxPtr) ⋆ bytes recPtr hdrBs ⋆
              bytes (recPtr + 5#64) rest ⋆ cell64 outCapPtr outCap ⋆
              bytes outTypePtr otOld)) m5')
        with ⟨mr, mrest, hu, hd, ⟨hmr, hmrD⟩, hrest'⟩
      rcases sep_iff.mp hmr with ⟨mOut, mR, hu2, hd2, ⟨bs, hl, rfl⟩, hR⟩
      obtain ⟨_, _, _, _, _, rfl, _, hmRD⟩ := inter_ro_sep_elim hmrD
        (sep_iff.mpr ⟨bs.At outPtPtr, mR, hu2, hd2, rfl, rfl⟩ :
          (Eq (bs.At outPtPtr) ⋆ Eq mR) mr)
      have hcomb : ((bytes outPtPtr bs ⋆ withRoDisj R ro.mem) ⋆
          (Eq (hAd.At adPtr) ⋆ Eq (hIov.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
            bytes hdrPtr hdrBs ⋆ Eq (actx.At actxPtr) ⋆ bytes recPtr hdrBs ⋆
            bytes (recPtr + 5#64) rest ⋆ cell64 outCapPtr outCap ⋆
            bytes outTypePtr otOld)) m5' :=
        sep_iff.mpr ⟨mr, mrest, hu, hd,
          sep_iff.mpr ⟨bs.At outPtPtr, mR, hu2, hd2, rfl, ⟨hR, hmRD⟩⟩, hrest'⟩
      exact ⟨bs, hl, by fperm hcomb⟩
    let Ropen : Mem 64 → Prop :=
      Eq (hIov.At iovPtr) ⋆ Eq (hAd.At adPtr) ⋆ bytes noncePtr nonceBs ⋆
      Eq (actx.At actxPtr) ⋆ bytes recPtr hdrBs ⋆ cell64 outCapPtr outCap ⋆
      bytes outTypePtr otOld ⋆ withRoDisj R ro.mem
    have hm5Open : (region outPtPtr ((BitVec.ofNat 64 wireLen).toNat - 16) ⋆
        Eq (hdrBs.At hdrPtr) ⋆ Eq (rest.At (recPtr + 5#64)) ⋆ Ropen) m5' := by
      rw [hwireBvNat]
      have h1 : (bytes outPtPtr outOld ⋆
          (Eq (hdrBs.At hdrPtr) ⋆ Eq (rest.At (recPtr + 5#64)) ⋆ Ropen)) m5' := by
        dsimp only [Ropen, bytes] at hm5Out ⊢; fperm hm5Out
      have h2 : (region outPtPtr innerLen ⋆
          (Eq (hdrBs.At hdrPtr) ⋆ Eq (rest.At (recPtr + 5#64)) ⋆ Ropen)) m5' :=
        sep_mono (fun _ (hx : _ = _) => ⟨outOld, houtOldL, hx.symm⟩) h1
      fperm h2
    have hAliasOk : aeadCheckAliasB (recPtr + 5#64) (BitVec.ofNat 64 wireLen)
        outPtPtr (BitVec.ofNat 64 wireLen - 16#64) = true :=
      aeadCheckAliasB_true_of_sep (inBs := rest) (outBs := outOld)
        (by rw [hrestL, hwireBvNat])
        (by rw [houtOldL]; dsimp only [innerLen]; wnf; omega)
        (by fperm hm5Out)
    refine FC.Head.head_wpRoInd_callInd (as := [i64, i64, i64, i64, i64, i64]) rfl
      (vs := (actxPtr + 24#64, iovPtr, 1#64, noncePtr, adPtr, 1#64, ())) rfl ?_
    refine hOpenvInd (actxPtr + 24#64) iovPtr noncePtr adPtr
      outPtPtr (recPtr + 5#64) (BitVec.ofNat 64 wireLen) hdrPtr 5#64
      keys.key nonceBs hdrBs rest Ropen _ _ _
      hInv.1 hnonceL (by rw [hwireBvNat]; exact h16) rfl (by rw [hrestL, hwireBvNat])
      (by change 5 ≤ AesGcm.gcmMaxAadBytes; decide) (by rw [hwireBvNat]; omega)
      hAliasOk hm5Open
      (fun mr hmr => ⟨Eq (hAd.At adPtr) ⋆ bytes noncePtr nonceBs ⋆ Eq (actx.At actxPtr) ⋆
          bytes recPtr hdrBs ⋆ cell64 outCapPtr outCap ⋆ bytes outTypePtr otOld ⋆
          withRoDisj R ro.mem,
        by rw [← m7b_iovec_mem (iov := hIov)]; dsimp only [Ropen] at hmr; fperm hmr⟩)
      (fun mr hmr => ⟨Eq (hIov.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆ Eq (actx.At actxPtr) ⋆
          bytes recPtr hdrBs ⋆ cell64 outCapPtr outCap ⋆ bytes outTypePtr otOld ⋆
          withRoDisj R ro.mem,
        by rw [← m7b_ivec_mem (ad := hAd)]; dsimp only [Ropen] at hmr; fperm hmr⟩)
      (Or.inl fun mr hmr => m7b_actx_key_readable hInv
        (F := Eq (hIov.At iovPtr) ⋆ Eq (hAd.At adPtr) ⋆ bytes noncePtr nonceBs ⋆
          bytes recPtr hdrBs ⋆ cell64 outCapPtr outCap ⋆ bytes outTypePtr otOld ⋆
          withRoDisj R ro.mem)
        (by dsimp only [Ropen] at hmr; fperm hmr))
      (Or.inl fun mr hmr => ⟨Eq (hIov.At iovPtr) ⋆ Eq (hAd.At adPtr) ⋆ Eq (actx.At actxPtr) ⋆
          bytes recPtr hdrBs ⋆ cell64 outCapPtr outCap ⋆ bytes outTypePtr otOld ⋆
          withRoDisj R ro.mem,
        by dsimp only [Ropen, bytes] at hmr ⊢; fperm hmr⟩)
      fun m9 hm9 => ?_
    have hm9Post : (region noncePtr 12 ⋆
        (bytes outPtPtr outBs ⋆ Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆
          region outTypePtr 1 ⋆ bytes hdrPtr hdrBs ⋆
          (Eq (recBs5.At recPtr) ⋆ R) ⋆ region iovPtr 24 ⋆ region adPtr 16)) m9 := by
      have h1 : ((region noncePtr 12 ⋆ bytes outPtPtr outBs ⋆ Eq (actx.At actxPtr) ⋆
          cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆ bytes hdrPtr hdrBs ⋆
          Eq (recBs5.At recPtr) ⋆ region iovPtr 24 ⋆ region adPtr 16) ⋆
          withRoDisj R ro.mem) m9 := by
        have h2 : (bytes recPtr recBs5 ⋆ bytes outPtPtr outBs ⋆ bytes hdrPtr hdrBs ⋆
            Eq (hIov.At iovPtr) ⋆ Eq (hAd.At adPtr) ⋆ bytes noncePtr nonceBs ⋆
            Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆ bytes outTypePtr otOld ⋆
            withRoDisj R ro.mem) m9 := by
          rw [show recBs5 = hdrBs ++ rest from rfl, ← hRS]
          dsimp only [Ropen, outBs, op, bytes] at hm9 ⊢; fperm hm9
        framecalc using h2
      exact sep_drop_ro_perm h1 fun h => by fperm h
    refine FC.Head.head_wpRoInd_let_of (fun _ h => h) ?_
    refine FC.Head.head_wpRoInd_let_of (fun _ h => h) ?_
    dsimp only [vals, Arg.val, lift1, lift2, i32, i64]
    refine FC.Head.head_wpRoInd_call (vs := (noncePtr, 12#64, ()))
      (by simp [vals, Arg.val, bv64_signExtend_zero])
      (hMemzero (noncePtr, 12#64, ()) m9 _ _
        ⟨_, by rw [show (12#64 : BitVec 64).toNat = 12 from rfl]; exact hm9Post,
         fun m10 hm10 => ?_⟩)
    rw [show (12#64 : BitVec 64).toNat = 12 from rfl] at hm10
    have hm10' : (bytes outPtPtr outBs ⋆ Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆
        region outTypePtr 1 ⋆ bytes hdrPtr [b0, 0x03, 0x03, b3, b4] ⋆
        (Eq (recBs5.At recPtr) ⋆ R) ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆
        region adPtr 16) m10 := by dsimp only [hdrBs] at hm10; framecalc using hm10
    refine bssl_tls_open_record_m7b_post_openv_wp hMemzero hrestL h16 hmaxW hseqNe
      houtBsL hOpenRes hm10' ?_
    cases hRes : bsslOpenOutcome c keys (UInt64.ofBitVec actx.seq) recBs5 with
    | err alert => rw [hRes] at hOutcome; exact fun mO hmO => hOutcome mO (by fperm hmO)
    | ok content ctype => rw [hRes] at hOutcome; exact fun mO hmO => hOutcome mO (by fperm hmO)
  · -- Case B: exact in-place `outPtPtr = recPtr + 5#64` (EAes / EChaCha Case 4)
    dsimp only at hm5'
    rw [hRin] at hm5'
    obtain ⟨pAead, aeadV, R_ro, hpAddr, _, hroV, hOpenvInplace⟩ :=
      evpAeadDispatch_lookup_inplace_openv hAead c
    have haeadEq : actx.ctx.aead = pAead := Option.some.inj (hInv.2.2.1.symm.trans hpAddr)
    refine ⟨pAead, aeadV, R_ro, hpAddr, haeadEq, haeadEq ▸ hroV, ?_⟩
    subst hEqIn
    let hIovIn : CRYPTO_IOVEC := ⟨recPtr + 5#64, recPtr + 5#64, BitVec.ofNat 64 wireLen⟩
    let Ropen : Mem 64 → Prop :=
      Eq (hIovIn.At iovPtr) ⋆ Eq (hAd.At adPtr) ⋆ bytes noncePtr nonceBs ⋆
      Eq (actx.At actxPtr) ⋆ bytes recPtr hdrBs ⋆ cell64 outCapPtr outCap ⋆
      bytes outTypePtr otOld ⋆ withRoDisj R ro.mem
    have hm5Open : (Eq (rest.At (recPtr + 5#64)) ⋆ Eq (hdrBs.At hdrPtr) ⋆ Ropen) m5' := by
      dsimp only [Ropen, hIovIn, hIov, bytes] at hm5' ⊢; fperm hm5'
    refine FC.Head.head_wpRoInd_callInd (as := [i64, i64, i64, i64, i64, i64]) rfl
      (vs := (actxPtr + 24#64, iovPtr, 1#64, noncePtr, adPtr, 1#64, ())) rfl ?_
    refine hOpenvInplace (actxPtr + 24#64) iovPtr noncePtr adPtr
      (recPtr + 5#64) (BitVec.ofNat 64 wireLen) hdrPtr 5#64
      keys.key nonceBs hdrBs rest Ropen _ _ _
      hInv.1 hnonceL (by rw [hwireBvNat]; exact h16) rfl (by rw [hrestL, hwireBvNat])
      (by change 5 ≤ AesGcm.gcmMaxAadBytes; decide) (by rw [hwireBvNat]; omega) hm5Open
      (fun mr hmr => ⟨Eq (hAd.At adPtr) ⋆ bytes noncePtr nonceBs ⋆ Eq (actx.At actxPtr) ⋆
          bytes recPtr hdrBs ⋆ cell64 outCapPtr outCap ⋆ bytes outTypePtr otOld ⋆
          withRoDisj R ro.mem,
        by rw [← m7b_iovec_mem (iov := hIovIn)]; dsimp only [Ropen] at hmr; fperm hmr⟩)
      (fun mr hmr => ⟨Eq (hIovIn.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆ Eq (actx.At actxPtr) ⋆
          bytes recPtr hdrBs ⋆ cell64 outCapPtr outCap ⋆ bytes outTypePtr otOld ⋆
          withRoDisj R ro.mem,
        by rw [← m7b_ivec_mem (ad := hAd)]; dsimp only [Ropen] at hmr; fperm hmr⟩)
      (Or.inl fun mr hmr => m7b_actx_key_readable hInv
        (F := Eq (hIovIn.At iovPtr) ⋆ Eq (hAd.At adPtr) ⋆ bytes noncePtr nonceBs ⋆
          bytes recPtr hdrBs ⋆ cell64 outCapPtr outCap ⋆ bytes outTypePtr otOld ⋆
          withRoDisj R ro.mem)
        (by dsimp only [Ropen] at hmr; fperm hmr))
      (Or.inl fun mr hmr => ⟨Eq (hIovIn.At iovPtr) ⋆ Eq (hAd.At adPtr) ⋆ Eq (actx.At actxPtr) ⋆
          bytes recPtr hdrBs ⋆ cell64 outCapPtr outCap ⋆ bytes outTypePtr otOld ⋆
          withRoDisj R ro.mem,
        by dsimp only [Ropen, bytes] at hmr ⊢; fperm hmr⟩)
      fun m9 hm9 => ?_
    have hTagSp := bytes_append_eq (recPtr + 5#64) outBs (rest.drop innerLen)
      (by rw [houtBsL, List.length_drop, hrestL]; omega)
    rw [houtBsL] at hTagSp
    let R_post : Mem 64 → Prop :=
      Eq (hdrBs.At recPtr) ⋆
      Eq ((rest.drop innerLen).At (recPtr + 5#64 + BitVec.ofNat 64 innerLen)) ⋆ R
    have hm9Post : (region noncePtr 12 ⋆
        (bytes (recPtr + 5#64) outBs ⋆ Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆
          region outTypePtr 1 ⋆ bytes hdrPtr hdrBs ⋆ R_post ⋆
          region iovPtr 24 ⋆ region adPtr 16)) m9 := by
      have h1 : ((region noncePtr 12 ⋆ bytes (recPtr + 5#64) outBs ⋆ Eq (actx.At actxPtr) ⋆
          cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆ bytes hdrPtr hdrBs ⋆
          Eq (hdrBs.At recPtr) ⋆
          Eq ((rest.drop innerLen).At (recPtr + 5#64 + BitVec.ofNat 64 innerLen)) ⋆
          region iovPtr 24 ⋆ region adPtr 16) ⋆ withRoDisj R ro.mem) m9 := by
        have h2 : (bytes (recPtr + 5#64) outBs ⋆
            bytes (recPtr + 5#64 + BitVec.ofNat 64 innerLen) (rest.drop innerLen) ⋆
            bytes hdrPtr hdrBs ⋆ Eq (hIovIn.At iovPtr) ⋆ Eq (hAd.At adPtr) ⋆
            bytes noncePtr nonceBs ⋆ Eq (actx.At actxPtr) ⋆ bytes recPtr hdrBs ⋆
            cell64 outCapPtr outCap ⋆ bytes outTypePtr otOld ⋆ withRoDisj R ro.mem) m9 := by
          have hm9' : (bytes (recPtr + 5#64) (outBs ++ rest.drop innerLen) ⋆
              Eq (hdrBs.At hdrPtr) ⋆ Ropen) m9 := by
            dsimp only [bytes, outBs, op, innerLen]
            rw [hwireBvNat] at hm9 ⊢; exact hm9
          rw [← hTagSp] at hm9'
          dsimp only [Ropen, bytes] at hm9' ⊢; fperm hm9'
        framecalc using h2
      exact sep_drop_ro_perm h1 fun h => by dsimp only [R_post]; fperm h
    refine FC.Head.head_wpRoInd_let_of (fun _ h => h) ?_
    refine FC.Head.head_wpRoInd_let_of (fun _ h => h) ?_
    dsimp only [vals, Arg.val, lift1, lift2, i32, i64]
    refine FC.Head.head_wpRoInd_call (vs := (noncePtr, 12#64, ()))
      (by simp [vals, Arg.val, bv64_signExtend_zero])
      (hMemzero (noncePtr, 12#64, ()) m9 _ _
        ⟨_, by rw [show (12#64 : BitVec 64).toNat = 12 from rfl]; exact hm9Post,
         fun m10 hm10 => ?_⟩)
    rw [show (12#64 : BitVec 64).toNat = 12 from rfl] at hm10
    have hm10' : (bytes (recPtr + 5#64) outBs ⋆ Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆
        region outTypePtr 1 ⋆ bytes hdrPtr [b0, 0x03, 0x03, b3, b4] ⋆
        R_post ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16) m10 := by
      dsimp only [hdrBs] at hm10; framecalc using hm10
    refine bssl_tls_open_record_m7b_post_openv_wp hMemzero hrestL h16 hmaxW hseqNe
      houtBsL hOpenRes hm10' ?_
    cases hRes : bsslOpenOutcome c keys (UInt64.ofBitVec actx.seq) recBs5 with
    | err alert =>
      rw [hRes] at hOutcome
      refine fun mO hmO => hOutcome mO ?_
      have hC1 := bytes_append_eq (recPtr + 5#64) (List.replicate innerLen 0)
        (rest.drop innerLen) (by simp [List.length_drop, hrestL]; omega)
      rw [List.length_replicate] at hC1
      have hC2 := bytes_append_eq recPtr hdrBs (List.replicate innerLen 0 ++ rest.drop innerLen)
        (by simp [hdrBs, List.length_drop, hrestL]; omega)
      rw [show hdrBs.length = 5 from rfl] at hC2
      rw [List.append_assoc]
      dsimp only [R_post, bytes] at hmO hC1 hC2 ⊢
      rw [← hC2, ← hC1]; fperm hmO
    | ok content ctype =>
      rw [hRes] at hOutcome
      have hcontLe := m7b_open_outcome_content_le hrestL h16 hmaxW
        (fun h => hseqNe (congrArg UInt64.toBitVec h)) hRes
      refine fun mO hmO => hOutcome mO ?_
      let padBody := content ++ List.replicate (innerLen - content.length) 0
      have hpadL : padBody.length = innerLen := by
        dsimp only [padBody]; simp [List.length_append, List.length_replicate]; omega
      have hC1 := bytes_append_eq (recPtr + 5#64) padBody (rest.drop innerLen)
        (by rw [hpadL, List.length_drop, hrestL]; omega)
      rw [hpadL] at hC1
      have hC2 := bytes_append_eq recPtr hdrBs (padBody ++ rest.drop innerLen)
        (by simp [hdrBs, hpadL, List.length_drop, hrestL]; omega)
      rw [show hdrBs.length = 5 from rfl] at hC2
      have heqL : hdrBs ++ content ++ List.replicate (innerLen - content.length) 0 ++
          rest.drop innerLen = hdrBs ++ (padBody ++ rest.drop innerLen) := by
        dsimp only [padBody]; simp [List.append_assoc]
      rw [heqL]; dsimp only [R_post, bytes] at hmO hC1 hC2 ⊢
      rw [← hC2, ← hC1]; fperm hmO

private theorem m7b_open_aead_openv_eq (ro : RoState) (p : BitVec 64)
    (a0 a1 : EVP_AEAD) (R0 R1 : Mem 64 → Prop)
    (h0 : (Eq (a0.At p) ⋆ R0) ro.mem) (h1 : (Eq (a1.At p) ⋆ R1) ro.mem) :
    a0.openv = a1.openv := by
  have hEmptyD : (∅ : Mem 64).inter ro.mem = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro k hk
    rw [inter_eq, mem_inter_iff] at hk; exact absurd hk.1 (by simp)
  have hL0 := loadVal_bits_ro_off ro p a0.toBytes 72 32 64 a0.openv R0 ∅
    hEmptyD (EVP_AEAD.toBytes_length _) (by decide) (by decide) (EVP_AEAD.slice_openv _) h0
  have hL1 := loadVal_bits_ro_off ro p a1.toBytes 72 32 64 a1.openv R1 ∅
    hEmptyD (EVP_AEAD.toBytes_length _) (by decide) (by decide) (EVP_AEAD.slice_openv _) h1
  exact Option.some.inj (hL0.symm.trans hL1)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
/-- **Complete FrameCalc V2.9 WP Proof for Zero-Stack `bssl_tls_open_record_m7b`:**
Covers every upstream `ssl/tls_record.cc:115-260` error branch, explicit `*out_len_cap` guard,
partial-overlap guard, AND BOTH disjoint (`out_pt ≠ rec + 5`, Case 3) AND exact in-place
(`out_pt = rec + 5`, Case 4) AEAD decryption with zero 16 KB stack arrays (`57` B stackalloc). -/
public theorem bssl_tls_open_record_m7b_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hAlias : Γ.Has "rec_buffers_alias" recBuffersAliasSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hNonce : Γ.Has "rec_build_nonce" (recBuildNonceSpec ro))
    (hAead : EvpAeadDispatch ro Ψ) :
    ∀ xs m Q X, bsslTlsOpenRecordM7bSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls_open_record_m7b_body xs m Q X := by
  rintro ⟨actxPtr, recPtr, recLen, outPtPtr, outCapPtr, outTypePtr, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_tls_open_record_m7b_body, bsslTlsOpenRecordM7bSpec] at hspec ⊢
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_)
  · intro hlt5
    have hlt5N : recLen.toNat < 5 := by
      dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits] at hlt5; simpa [BitVec.ult] using hlt5
    rw [ite_eq_left (Or.inl hlt5N)] at hspec; sym => fsteps_nogrp
  intro hge5
  have hge5N : 5 ≤ recLen.toNat := by
    dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits] at hge5
    simp only [BitVec.ult, decide_eq_false_iff_not] at hge5
    have : (5 : BitVec 64).toNat = 5 := rfl; omega
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_)
  · intro hnull
    have hrec0 : recPtr = 0#64 := eq_of_cmp_eq_true hnull
    rw [ite_eq_left (Or.inr hrec0)] at hspec; sym => fsteps_nogrp
  intro hnonNull
  have hrecNe : recPtr ≠ 0#64 := ne_of_cmp_eq_false hnonNull
  rw [ite_eq_right (by intro h; rcases h with h | h; omega; exact hrecNe h)] at hspec
  rcases hspec with ⟨recBs, hrecL, hRdRec, hspec⟩
  obtain ⟨b0, b1, b2, b3, b4, rest, rfl⟩ := open_recBs_cons5 (recBs := recBs) (by omega)
  have hmaxRec : (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length < 2 ^ 64 := hrecL ▸ recLen.isLt
  have hld3 : loadVal (roLoadMem ro.mem m) i8 (recPtr + BitVec.signExtend 64 (3 : BitVec 32)) =
      some b3.toBitVec := by
    rw [bv64_sext_3]; exact load_byte_off_bytesReadable (off := 3) (by simp) hmaxRec hRdRec
  have hld4 : loadVal (roLoadMem ro.mem m) i8 (recPtr + BitVec.signExtend 64 (4 : BitVec 32)) =
      some b4.toBitVec := by
    rw [bv64_sext_4]; exact load_byte_off_bytesReadable (off := 4) (by simp) hmaxRec hRdRec
  sym =>
    fstep; fstep; ftactic => refine FC.Head.head_wpRoInd_load rfl hld3 ?_
    fstep; fstep; fstep; fstep; fstep
    ftactic => refine FC.Head.head_wpRoInd_load rfl hld4 ?_
    fstep; fstep; fstep; fstep
    ftactic =>
      let wireLen : Nat := b3.toNat * 256 + b4.toNat
      have hwMax : wireLen < 65536 := by
        have h3 := b3.toBitVec.isLt; have h4 := b4.toBitVec.isLt
        dsimp only [wireLen, UInt8.toNat]; omega
      refine FC.Head.head_wpRoInd_jnz rfl ?_ ?_
      · intro hlenNe
        have hne5 : 5 + wireLen ≠ recLen.toNat := by
          dsimp only [vals, Arg.val, lift2, liftCmp, CmpOp.evalBits] at hlenNe
          rw [bv64_sext_8_mod64, bv64_u16be_eq] at hlenNe
          intro heq; apply absurd hlenNe
          have h5eq : (5 : BitVec 64) +
              BitVec.ofNat 64 (b3.toBitVec.toNat * 256 + b4.toBitVec.toNat) = recLen :=
            BitVec.eq_of_toNat_eq (by dsimp only [wireLen, UInt8.toNat] at heq hwMax; wnf; omega)
          rw [h5eq]; simp
        dsimp only at hspec; rw [ite_eq_left hne5] at hspec; sym => fsteps_nogrp
      intro hlenEq
      have h5eqN : 5 + wireLen = recLen.toNat := by
        have heq := eq_of_cmp_ne_false hlenEq
        rw [bv64_sext_8_mod64, bv64_u16be_eq] at heq
        have ht := congrArg BitVec.toNat heq
        dsimp only [wireLen, UInt8.toNat] at hwMax ⊢; wnf at ht; omega
      have hrestL : rest.length = wireLen := by simp only [List.length_cons] at hrecL; omega
      dsimp only at hspec; rw [ite_eq_right (by omega)] at hspec
      have hld1 : loadVal (roLoadMem ro.mem m) i8
          (recPtr + BitVec.signExtend 64 (1 : BitVec 32)) = some b1.toBitVec := by
        rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 from rfl]
        exact load_byte_off_bytesReadable (off := 1) (by simp) hmaxRec hRdRec
      have hld2 : loadVal (roLoadMem ro.mem m) i8
          (recPtr + BitVec.signExtend 64 (2 : BitVec 32)) = some b2.toBitVec := by
        rw [bv64_sext_2]; exact load_byte_off_bytesReadable (off := 2) (by simp) hmaxRec hRdRec
      sym =>
        fstep; fstep; ftactic => refine FC.Head.head_wpRoInd_load rfl hld1 ?_
        fstep; fstep; fstep; fstep; fstep
        ftactic => refine FC.Head.head_wpRoInd_load rfl hld2 ?_
        fstep; fstep; fstep; fstep; fstep; fstep
        ftactic =>
          refine FC.Head.head_wpRoInd_jnz rfl ?_ ?_
          · intro hbadVer
            have hneVer : b1 ≠ 0x03 ∨ b2 ≠ 0x03 := by
              dsimp only [vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits] at hbadVer
              rw [show (8 : BitVec 32).toNat % 32 = 8 from rfl, bv32_u16be_eq] at hbadVer
              have hne771 : BitVec.ofNat 32 (b1.toBitVec.toNat * 256 + b2.toBitVec.toNat) ≠
                  771#32 :=
                fun heq => by rw [heq] at hbadVer; exact absurd hbadVer (by decide)
              by_cases h1 : b1 = 0x03
              · right; intro h2; exact hne771 ((rec_ver_eq_771_iff b1 b2).mpr ⟨h1, h2⟩)
              · exact Or.inl h1
            rw [ite_eq_left hneVer] at hspec; sym => fsteps_nogrp
          intro hokVer
          have hverEq : b1 = 0x03 ∧ b2 = 0x03 := by
            have heq := eq_of_cmp_ne_false hokVer
            rw [show (8 : BitVec 32).toNat % 32 = 8 from rfl, bv32_u16be_eq] at heq
            exact (rec_ver_eq_771_iff b1 b2).mp heq
          rcases hverEq with ⟨rfl, rfl⟩
          rw [ite_eq_right (by intro h; rcases h with h | h <;> exact h rfl)] at hspec
          refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_)
          · intro hovf
            have hovfN : wireLen > bsslMaxEncryptedLen := by
              dsimp only [vals, Arg.val, lift2, liftCmp, CmpOp.evalBits,
                bsslMaxEncryptedLen] at hovf ⊢
              rw [bv64_sext_8_mod64, bv64_u16be_eq] at hovf
              simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hovf
              rw [Nat.mod_eq_of_lt (Nat.lt_trans hwMax (by decide) :
                b3.toBitVec.toNat * 256 + b4.toBitVec.toNat < 2 ^ 64)] at hovf
              exact hovf
            rw [ite_eq_left hovfN] at hspec; sym => fsteps_nogrp
          intro hnotOvf
          have hmaxW : wireLen ≤ 16704 := by
            dsimp only [vals, Arg.val, lift2, liftCmp, CmpOp.evalBits] at hnotOvf
            rw [bv64_sext_8_mod64, bv64_u16be_eq] at hnotOvf
            simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hnotOvf
            rw [Nat.mod_eq_of_lt (Nat.lt_trans hwMax (by decide) :
              b3.toBitVec.toNat * 256 + b4.toBitVec.toNat < 2 ^ 64)] at hnotOvf
            exact Nat.le_of_not_lt hnotOvf
          rw [ite_eq_right (by dsimp only [bsslMaxEncryptedLen]; omega)] at hspec
          refine FC.Head.wpRoInd_join_group (ts := []) (fun () ml => m = ml ∧ Q (-80#64, ()) m)
            (by rintro _ ⟨⟩ ml ⟨rfl, hQ80⟩; sym => fsteps_nogrp) (fun J80 hJ80 => ?_)
          by_cases hPtrNull :
              actxPtr = 0#64 ∨ outPtPtr = 0#64 ∨ outCapPtr = 0#64 ∨ outTypePtr = 0#64
          · rw [ite_eq_left hPtrNull] at hspec
            refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
              (fun _ => hJ80 () m ⟨rfl, hspec⟩) fun h1 => ?_)
            refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
              (fun _ => hJ80 () m ⟨rfl, hspec⟩) fun h2 => ?_)
            refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
              (fun _ => hJ80 () m ⟨rfl, hspec⟩) fun h3 => ?_)
            refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
              (fun _ => hJ80 () m ⟨rfl, hspec⟩) fun h4 => ?_)
            exfalso; rcases hPtrNull with h | h | h | h
            · exact ne_of_cmp_eq_false h1 h
            · exact ne_of_cmp_eq_false h2 h
            · exact ne_of_cmp_eq_false h3 h
            · exact ne_of_cmp_eq_false h4 h
          rw [ite_eq_right hPtrNull] at hspec
          have haNe : actxPtr ≠ 0#64 := fun h => hPtrNull (Or.inl h)
          have hopNe : outPtPtr ≠ 0#64 := fun h => hPtrNull (Or.inr (Or.inl h))
          have hocNe : outCapPtr ≠ 0#64 := fun h => hPtrNull (Or.inr (Or.inr (Or.inl h)))
          have hotNe : outTypePtr ≠ 0#64 := fun h => hPtrNull (Or.inr (Or.inr (Or.inr h)))
          rcases hspec with ⟨actx, R_actx, hmActx, hspec⟩
          by_cases hCtxBad : actx.ctx.aead = 0#64 ∨ actx.seq + 1#64 = 0#64
          · rw [ite_eq_left hCtxBad] at hspec
            sym =>
              fsteps_nogrp
              all_goals ftactic =>
                first | exact ⟨rfl, hspec⟩
                      | (exfalso; rcases hCtxBad with h | h <;> contradiction)
          rw [ite_eq_right hCtxBad] at hspec
          have haeadNe : actx.ctx.aead ≠ 0#64 := fun h => hCtxBad (Or.inl h)
          have hseqAddNe : actx.seq + 1#64 ≠ 0#64 := fun h => hCtxBad (Or.inr h)
          have hseqNe : actx.seq ≠ 0xffffffffffffffff#64 := fun h =>
            hseqAddNe ((bv64_add_one_eq_zero_iff actx.seq).mpr h)
          sym =>
            fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
            fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
            · fsteps_nogrp
              ftactic =>
                have hlt16 : wireLen < 16 := by dsimp only [wireLen, UInt8.toNat]; wnf at *; omega
                rw [ite_eq_left hlt16] at hspec; rw [neg_zext_20]; exact hspec
            · fstep
              ftactic =>
                have hge16 : 16 ≤ wireLen := by dsimp only [wireLen, UInt8.toNat]; wnf at *; omega
                rw [ite_eq_right (by omega)] at hspec
                rcases hspec with ⟨outCap, R_cap, hmCap, hspec⟩
                let innerLen := wireLen - 16
                have hInnerBv : ((BitVec.setWidth 64 b3.toBitVec <<<
                      ((BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64) |||
                    BitVec.setWidth 64 b4.toBitVec) - 16#64) = BitVec.ofNat 64 innerLen := by
                  rw [bv64_sext_8_mod64, bv64_u16be_eq]
                  apply BitVec.eq_of_toNat_eq
                  dsimp only [innerLen, wireLen, UInt8.toNat]; wnf
                  have : (16 : BitVec 64).toNat = 16 := rfl; omega
                clear hmActx
                sym =>
                  fstep; fstep; fstep
                  · fsteps_nogrp; ftactic =>
                      have hltCap : outCap.toNat < innerLen := by
                        dsimp only [innerLen, wireLen, UInt8.toNat]; wnf at *; omega
                      rw [ite_eq_left hltCap] at hspec; rw [neg_zext_80]; exact hspec
                  · ftactic =>
                      have hgeCap : innerLen ≤ outCap.toNat := by
                        dsimp only [innerLen, wireLen, UInt8.toNat]; wnf at *; omega
                      rw [ite_eq_right (by omega)] at hspec
                      refine FC.Head.wpRoInd_join_group (ts := []) (fun () ml => m = ml ∧
                          ¬ (outPtPtr ≠ recPtr + 5#64 ∧
                            recBuffersAlias recPtr recLen outPtPtr
                              (BitVec.ofNat 64 innerLen) = true)) ?_ (fun J_body hJ_body => ?_)
                      · rintro _ ⟨⟩ ml ⟨rfl, hOk⟩
                        rw [ite_eq_right hOk] at hspec
                        rcases hspec with ⟨c, keys, R, hInv, hdisj, _, hCases⟩
                        let hdrBs : List UInt8 := [b0, 0x03, 0x03, b3, b4]
                        let recBs5 : List UInt8 := b0 :: 0x03 :: 0x03 :: b3 :: b4 :: rest
                        have hFixedEq : c0ArrToByteList actx.fixed_nonce = keys.iv :=
                          hInv.2.2.2.2.2.2.2.2.2.2.2.2.2
                        obtain ⟨R_in, hmBase, hModePrep⟩ :
                            ∃ R_in : Mem 64 → Prop,
                              (Eq (actx.At actxPtr) ⋆ Eq (recBs5.At recPtr) ⋆
                                cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆ R_in) m ∧
                              ((R_in = (region outPtPtr innerLen ⋆ R) ∧
                                match bsslOpenOutcome c keys (UInt64.ofBitVec actx.seq) recBs5 with
                                | .err alert =>
                                  ∀ m', (Eq (actx.At actxPtr) ⋆ Eq (recBs5.At recPtr) ⋆
                                    Eq ((List.replicate innerLen 0).At outPtPtr) ⋆
                                    cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆ R) m' →
                                    Q (-BitVec.setWidth 64 (BitVec.ofNat 32 alert.toNat), ()) m'
                                | .ok content ctype =>
                                  ∀ m', (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆
                                    Eq (recBs5.At recPtr) ⋆
                                    Eq ((content ++ List.replicate (innerLen - content.length) 0).At
                                      outPtPtr) ⋆
                                    cell64 outCapPtr (BitVec.ofNat 64 content.length) ⋆
                                    cell (t := i8) outTypePtr ctype.toBitVec ⋆ R) m' →
                                    Q (1#64, ()) m') ∨
                               (outPtPtr = recPtr + 5#64 ∧ R_in = R ∧
                                match bsslOpenOutcome c keys (UInt64.ofBitVec actx.seq) recBs5 with
                                | .err alert =>
                                  ∀ m', (Eq (actx.At actxPtr) ⋆
                                    Eq ((hdrBs ++ List.replicate innerLen 0 ++
                                      rest.drop innerLen).At recPtr) ⋆
                                    cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆ R) m' →
                                    Q (-BitVec.setWidth 64 (BitVec.ofNat 32 alert.toNat), ()) m'
                                | .ok content ctype =>
                                  ∀ m', (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆
                                    Eq ((hdrBs ++ content ++
                                      List.replicate (innerLen - content.length) 0 ++
                                      rest.drop innerLen).At recPtr) ⋆
                                    cell64 outCapPtr (BitVec.ofNat 64 content.length) ⋆
                                    cell (t := i8) outTypePtr ctype.toBitVec ⋆ R) m' →
                                    Q (1#64, ()) m')) := by
                          rcases hCases with ⟨_, hmD, hOD⟩ | ⟨hEq, hmI, hOI⟩
                          · exact ⟨region outPtPtr innerLen ⋆ R, by fperm hmD, Or.inl ⟨rfl, hOD⟩⟩
                          · exact ⟨R, by fperm hmI, Or.inr ⟨hEq, rfl, hOI⟩⟩
                        obtain ⟨otOld, hotL, hdActx, hdRecH, hdRest, hdCap, hdOt, hmBaseS⟩ :=
                          m7b_open_unpack_base hdisj (by omega) hmBase
                        clear hmCap hmBase hRdRec hCases
                        refine FC.Head.head_wpRoInd_stackalloc hmBaseS
                          ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
                        intro hdrPtr segHdr _ hHdrL hdHdr m1 hm1 doneHdr hdoneHdr
                        let R_hdr : Mem 64 → Prop :=
                          Eq (actx.At actxPtr) ⋆ bytes recPtr hdrBs ⋆ bytes (recPtr + 5#64) rest ⋆
                          cell64 outCapPtr outCap ⋆ bytes outTypePtr otOld ⋆ withRoDisj R_in ro.mem
                        sym =>
                          fsteps_nogrp; ftactic =>
                            refine aead_wpRoInd_call_m hMemcpy (Or.inr (Or.inr ⟨hdrBs, R_hdr, rfl,
                              by dsimp only [Arg.val, R_hdr]
                                 rw [show (5 : BitVec 64).toNat = 5 from rfl,
                                   show hdrPtr + BitVec.signExtend 64 (0 : BitVec 32) = hdrPtr
                                     from by simp]
                                 framecalc,
                              Or.inl fun mr hmr => ⟨Eq (actx.At actxPtr) ⋆
                                bytes (recPtr + 5#64) rest ⋆ cell64 outCapPtr outCap ⋆
                                bytes outTypePtr otOld ⋆ withRoDisj R_in ro.mem,
                                by dsimp only [R_hdr, bytes] at hmr ⊢; fperm hmr⟩,
                              fun m1b hm1b => ?_⟩))
                            dsimp only [Arg.val] at hm1b
                            rw [show hdrPtr + BitVec.signExtend 64 (0 : BitVec 32) = hdrPtr
                              from by simp] at hm1b
                            have hm1bC : (bytes hdrPtr hdrBs ⋆ R_hdr) m1b := by
                              dsimp only [bytes]; exact hm1b
                            clear hm1 hm1b
                            refine FC.Head.head_wpRoInd_stackalloc hm1bC
                              ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
                            intro noncePtr segN _ hNL hdN m2 hm2 doneN hdoneN
                            have hm2Open : (bytes noncePtr segN ⋆ bytes hdrPtr hdrBs ⋆
                                Eq (actx.At actxPtr) ⋆ bytes recPtr hdrBs ⋆
                                bytes (recPtr + 5#64) rest ⋆ cell64 outCapPtr outCap ⋆
                                bytes outTypePtr otOld ⋆ withRoDisj R_in ro.mem) m2 := by
                              dsimp only [R_hdr] at hm2; fperm hm2
                            clear hm2
                            let nonceBs := Tls13.tls13RecordNonce keys.iv (UInt64.ofBitVec actx.seq)
                            have hnonceL : nonceBs.length = 12 :=
                              Tls13.tls13RecordNonce_length _ _ hInv.2.1
                            sym =>
                              fsteps_nogrp; ftactic =>
                                let R_n : Mem 64 → Prop := bytes hdrPtr hdrBs ⋆ R_hdr
                                have hRdFixed : ∀ m0, FrameBytesReadable ro m0 R_n
                                    (actxPtr + 592#64) keys.iv := fun _ =>
                                  Or.inl fun mr hmr => m7b_fixed_nonce_readable hFixedEq
                                    (F := bytes hdrPtr hdrBs ⋆ bytes recPtr hdrBs ⋆
                                      bytes (recPtr + 5#64) rest ⋆ cell64 outCapPtr outCap ⋆
                                      bytes outTypePtr otOld ⋆ withRoDisj R_in ro.mem)
                                    (by dsimp only [R_n, R_hdr] at hmr; fperm hmr)
                                refine aead_wpRoInd_call_m (f := "rec_build_nonce")
                                  (S := recBuildNonceSpec ro) hNonce ⟨keys.iv, R_n, hInv.2.1,
                                  Or.inr ⟨by dsimp only [Arg.val, R_n, R_hdr]
                                             rw [show noncePtr +
                                               BitVec.signExtend 64 (0 : BitVec 32) = noncePtr
                                               from by simp]
                                             framecalc,
                                          by dsimp only [Arg.val]
                                             rw [show actxPtr + 592 +
                                               BitVec.signExtend 64 (0 : BitVec 32) =
                                               actxPtr + 592#64 from by simp]
                                             exact hRdFixed _⟩,
                                  fun m3 hm3 => ?_⟩
                                dsimp only [Arg.val, R_n] at hm3
                                rw [show noncePtr + BitVec.signExtend 64 (0 : BitVec 32) = noncePtr
                                  from by simp] at hm3
                                have hm3C : (bytes noncePtr nonceBs ⋆ bytes hdrPtr hdrBs ⋆
                                    R_hdr) m3 := by dsimp only [bytes] at hm3 ⊢; fperm hm3
                                clear hm2Open hm3
                                refine FC.Head.head_wpRoInd_stackalloc hm3C
                                  ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                                intro iovPtr segIov _ hIovL hdIov m4 hm4 doneIov hdoneIov
                                have hm4Rec : (Eq ((CRYPTO_IOVEC.fromBytes segIov).At iovPtr) ⋆
                                    bytes noncePtr nonceBs ⋆ bytes hdrPtr hdrBs ⋆ R_hdr) m4 := by
                                  dsimp only [CRYPTO_IOVEC.At]
                                  rw [CRYPTO_IOVEC.toBytes_fromBytes segIov hIovL]; framecalc
                                clear hm4
                                sym =>
                                  fstep; fstep; fstep; fstep; fstep; fstep
                                  fstep; fstep; fstep; fstep; fstep; fstep
                                  ftactic =>
                                    let iovV : CRYPTO_IOVEC :=
                                      ⟨outPtPtr, recPtr + 5#64, BitVec.ofNat 64 wireLen⟩
                                    refine FC.Head.head_wpRoInd_stackalloc
                                      (H := Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
                                        bytes hdrPtr hdrBs ⋆ R_hdr)
                                      ?_ ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                                    · simp only [bv64_sext_8_mod64, bv64_u16be_eq] at *
                                      framecalc
                                    intro adPtr segAd _ hAdL hdAd m5 hm5 doneAd hdoneAd
                                    obtain ⟨pAead0, aeadV0, R_ro0, hpAddr0, _, hroV0, _, _, _⟩ :=
                                      evpAeadDispatch_lookup hAead c
                                    have hroAead0 : (Eq (aeadV0.At actx.ctx.aead) ⋆ R_ro0) ro.mem :=
                                      Option.some.inj (hInv.2.2.1.symm.trans hpAddr0) ▸ hroV0
                                    have hm5Rec : (Eq ((CRYPTO_IVEC.fromBytes segAd).At adPtr) ⋆
                                        Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
                                        bytes hdrPtr hdrBs ⋆ Eq (actx.At actxPtr) ⋆
                                        bytes recPtr hdrBs ⋆ bytes (recPtr + 5#64) rest ⋆
                                        cell64 outCapPtr outCap ⋆ bytes outTypePtr otOld ⋆
                                        withRoDisj R_in ro.mem) m5 := by
                                      dsimp only [CRYPTO_IVEC.At, R_hdr] at hm5 ⊢
                                      rw [CRYPTO_IVEC.toBytes_fromBytes segAd hAdL]; framecalc
                                    have hdM5 := m7b_open_hdM5 hIovL hNL hnonceL hHdrL rfl hdAd
                                      hdIov hdN hdHdr hdActx hdRecH hdRest hdCap hdOt hm5
                                    clear hm5 hm1bC hm3C hm4Rec
                                    have hUnwind : ∀ (rv : BitVec 64) (P : Mem 64 → Prop)
                                        (hQP : ∀ mf, P mf → Q (rv, ()) mf) (mOut : Mem 64),
                                        (P ⋆ region hdrPtr 5 ⋆ region noncePtr 12 ⋆
                                          region iovPtr 24 ⋆ region adPtr 16) mOut →
                                        doneAd (rv, ()) mOut := fun rv P hQP mOut hmOut =>
                                      m7b_unwind4_apply (fun mA mI mN mH hmA hmI hmN hmH hPH =>
                                        hdoneAd _ _ ⟨mA, hmA, hdoneIov _ _ ⟨mI, hmI, hdoneN _ _
                                          ⟨mN, hmN, hdoneHdr _ _ ⟨mH, hmH, hQP mH hPH⟩⟩⟩⟩) hmOut
                                    sym =>
                                      fsteps_nogrp; ftactic =>
                                        rename_i m5' hm5' _
                                        let adV : CRYPTO_IVEC := { «in» := hdrPtr, len := 5#64 }
                                        have hm5Ad : (Eq (adV.At adPtr) ⋆ Eq (iovV.At iovPtr) ⋆
                                            bytes noncePtr nonceBs ⋆ bytes hdrPtr hdrBs ⋆
                                            (Eq (actx.At actxPtr) ⋆ bytes recPtr hdrBs ⋆
                                              bytes (recPtr + 5#64) rest ⋆
                                              cell64 outCapPtr outCap ⋆ bytes outTypePtr otOld ⋆
                                              withRoDisj R_in ro.mem)) m5' := by
                                          dsimp only [adV]; simp only [BitVec.add_zero] at *
                                          framecalc
                                        obtain ⟨pAead, aeadV, R_ro, _, _, hroAead, hCall⟩ :=
                                          m7b_open_aead_and_post_wp ro Γ Ψ hMemzero hAead
                                            (doneAd := doneAd) hInv
                                            hseqNe hrestL hge16 hmaxW hnonceL rfl hotL hm5Ad
                                            (by
                                              rcases hModePrep with
                                                ⟨hRinEq, hOD⟩ | ⟨hEq, hRinEq, hOI⟩
                                              · left; refine ⟨hRinEq, ?_⟩
                                                cases hRes : bsslOpenOutcome c keys
                                                    (UInt64.ofBitVec actx.seq) recBs5 with
                                                | err alert =>
                                                  rw [hRes] at hOD
                                                  exact fun mO hmO =>
                                                    hUnwind _ _ hOD mO (by fperm hmO)
                                                | ok content ctype =>
                                                  rw [hRes] at hOD
                                                  exact fun mO hmO =>
                                                    hUnwind _ _ hOD mO (by fperm hmO)
                                              · right; refine ⟨hEq, hRinEq, ?_⟩
                                                cases hRes : bsslOpenOutcome c keys
                                                    (UInt64.ofBitVec actx.seq) recBs5 with
                                                | err alert =>
                                                  rw [hRes] at hOI
                                                  exact fun mO hmO =>
                                                    hUnwind _ _ hOI mO (by fperm hmO)
                                                | ok content ctype =>
                                                  rw [hRes] at hOI
                                                  exact fun mO hmO =>
                                                    hUnwind _ _ hOI mO (by fperm hmO))
                                        rw [m7b_open_aead_openv_eq ro actx.ctx.aead aeadV0 aeadV
                                          R_ro0 R_ro hroAead0 hroAead]
                                        rw [bv64_sext_8_mod64, bv64_u16be_eq,
                                          show BitVec.ofNat 64 (b3.toBitVec.toNat * 256 +
                                            b4.toBitVec.toNat) - (16 : BitVec 64) =
                                            BitVec.ofNat 64 innerLen from
                                          BitVec.eq_of_toNat_eq (by
                                            dsimp only [innerLen, wireLen, UInt8.toNat]; wnf
                                            have : (16 : BitVec 64).toNat = 16 := rfl; omega)]
                                        rw [show actxPtr + 24 +
                                              BitVec.signExtend 64 (0 : BitVec 32) * 8 =
                                            actxPtr + 24#64 by simp [bv64_signExtend_zero],
                                          show noncePtr + BitVec.signExtend 64 (0 : BitVec 32) =
                                            noncePtr by simp [bv64_signExtend_zero]]
                                        exact hCall
                      · sym =>
                          fstep; fstep; fstep; fstep
                          · fcall! hAlias; fstep; fstep
                            · fsteps_nogrp; ftactic =>
                                have hne5 : outPtPtr ≠ recPtr + 5#64 := by
                                  rw [← bv64_sext_5]; assumption
                                have hAlT : recBuffersAlias recPtr recLen outPtPtr
                                    (BitVec.ofNat 64 innerLen) = true := by
                                  rw [← hInnerBv]
                                  cases ha : recBuffersAlias recPtr recLen outPtPtr _ with
                                  | true => rfl
                                  | false =>
                                    rw [bv64_sext_8_mod64] at ha hc
                                    rw [show (16 : BitVec 64) = 16#64 from rfl] at hc
                                    rw [ha] at hc; simp at hc
                                rw [ite_eq_left ⟨hne5, hAlT⟩] at hspec
                                rw [neg_zext_80]; exact hspec
                            · ftactic =>
                                have hAlF : recBuffersAlias recPtr recLen outPtPtr
                                    (BitVec.ofNat 64 innerLen) = false := by
                                  rw [← hInnerBv]
                                  cases ha : recBuffersAlias recPtr recLen outPtPtr _ with
                                  | false => rfl
                                  | true =>
                                    rw [bv64_sext_8_mod64] at ha hc
                                    rw [show (16 : BitVec 64) = 16#64 from rfl] at hc
                                    rw [ha] at hc; simp at hc
                                exact hJ_body () m ⟨rfl, fun h => by rw [hAlF] at h; cases h.2⟩
                          · ftactic =>
                              have heq5 : outPtPtr = recPtr + 5#64 := by
                                rw [bv64_sext_5] at hc; exact Classical.byContradiction hc
                              exact hJ_body () m ⟨rfl, fun h => h.1 heq5⟩

/-- RFC 8446 `TLSCiphertext.{open,openWire}` refinement corollary + non-vacuous concrete witnesses
for `bssl_tls_open_record_m7b` (short record `-50`, null record `-50`, exact `bsslOpenOutcome`
agreement with `TLSCiphertext.open`). -/
public theorem bssl_tls_open_record_m7b_rfc8446_and_witness :
    (∀ cipher keys seq wire,
      TLSCiphertext.open cipher keys seq wire = Spec.tlsRecordOpenBssl cipher keys seq wire) ∧
    (∀ cipher keys seq wire,
      TLSCiphertext.openWire cipher keys seq wire =
        Spec.tlsRecordOpenBsslWire cipher keys seq wire) ∧
    (∀ c keys seq b3 b4 rest,
      rest.length = b3.toNat * 256 + b4.toNat →
      17 ≤ b3.toNat * 256 + b4.toNat → b3.toNat * 256 + b4.toNat ≤ 16640 →
      bsslOpenOutcome c keys seq (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) =
        TLSCiphertext.open c keys seq (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest)) ∧
    (∀ ro Γ Ψ,
      Γ.Has "rec_buffers_alias" recBuffersAliasSpec →
      Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro) →
      Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec →
      Γ.Has "rec_build_nonce" (recBuildNonceSpec ro) →
      EvpAeadDispatch ro Ψ →
      Func.wpRoInd ro Γ Ψ bssl_tls_open_record_m7b_body
        (0x1000#64, 0x2000#64, 4#64, 0x3000#64, 0x4000#64, 0x5000#64, ()) ∅
        (fun r m' => r = (-50#64, ()) ∧ m' = ∅) (fun _ _ _ _ => False)) := by
  refine ⟨TLSCiphertext.open_eq_tlsRecordOpenBssl,
    TLSCiphertext.openWire_eq_tlsRecordOpenBsslWire,
    fun c keys seq b3 b4 rest hl hge hle => by
      rw [bsslOpenOutcome_eq_tlsRecordOpenBssl c keys seq b3 b4 rest hl hge hle,
        TLSCiphertext.open_eq_tlsRecordOpenBssl],
    fun ro Γ Ψ hAl hMc hMz hN hAe =>
      bssl_tls_open_record_m7b_wp ro Γ Ψ hAl hMc hMz hN hAe _ _ _ _
        (by dsimp only [bsslTlsOpenRecordM7bSpec]; rw [ite_eq_left (Or.inl (by decide))]
            exact ⟨rfl, rfl⟩)⟩

#assert_std3 bssl_tls_open_record_m7b_wp
#assert_std3 bssl_tls_open_record_m7b_rfc8446_and_witness

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecordM7b
