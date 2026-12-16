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
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord.Basic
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
# WP Soundness Proof & Refinement Corollaries for `bssl_tls_open_record`
(`Proofs.Ssl.TlsRecord.bssl_tls_open_record`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
open scoped LeanQbe.T.FC

private theorem open_iovec_mem {iov : CRYPTO_IOVEC} {p : BitVec 64} :
    Eq (iov.At p) = IovecMem p iov.out iov.in iov.len := by
  have hlen := CRYPTO_IOVEC.toBytes_length iov
  have hsp : iov.toBytes = iov.toBytes.take 8 ++ (iov.toBytes.drop 8).take 8 ++
      iov.toBytes.drop 16 := by
    have h1 := (List.take_append_drop 8 iov.toBytes).symm
    have h2 : iov.toBytes.drop 8 = (iov.toBytes.drop 8).take 8 ++ iov.toBytes.drop 16 := by
      simpa [List.drop_drop] using (List.take_append_drop 8 (iov.toBytes.drop 8)).symm
    rw [h2] at h1; simpa [List.append_assoc] using h1
  have h3 : iov.toBytes.drop 16 = (iov.toBytes.drop 16).take 8 :=
    (List.take_of_length_le (by simp [List.length_drop, hlen])).symm
  rw [h3, CRYPTO_IOVEC.slice_out, CRYPTO_IOVEC.slice_in, CRYPTO_IOVEC.slice_len] at hsp
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
  change Eq (iov.toBytes.At p) = _; conv => lhs; rw [hsp]
  rw [Mem.At_append_sep _ _ p (by simp [List.length_append, h8]),
    Mem.At_append_sep _ _ p (by simp [h8])]
  simp only [List.length_append, h8]; rfl

private theorem open_ivec_mem {ad : CRYPTO_IVEC} {p : BitVec 64} :
    Eq (ad.At p) = IvecMem p ad.in ad.len := by
  have hlen := CRYPTO_IVEC.toBytes_length ad
  have hsp : ad.toBytes = ad.toBytes.take 8 ++ ad.toBytes.drop 8 :=
    (List.take_append_drop 8 ad.toBytes).symm
  have h2 : ad.toBytes.drop 8 = (ad.toBytes.drop 8).take 8 :=
    (List.take_of_length_le (by simp [List.length_drop, hlen])).symm
  rw [h2, CRYPTO_IVEC.slice_in, CRYPTO_IVEC.slice_len] at hsp
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
  change Eq (ad.toBytes.At p) = _; conv => lhs; rw [hsp]
  rw [Mem.At_append_sep _ _ p (by simp [h8]), h8]; rfl

private theorem open_actx_key_readable {ro : RoState} {actx : SSL_AEAD_CTX} {actxPtr : BitVec 64}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} {seq : UInt64}
    (hInv : SslAeadCtxInv ro actx c keys seq) :
    ∀ {F : Mem 64 → Prop} {mr : Mem 64}, (Eq (actx.At actxPtr) ⋆ F) mr →
      ∃ R', (Eq (keys.key.At (actxPtr + 24#64)) ⋆ R') mr := by
  intro F mr hmr
  rcases hInv with ⟨hkL, _, _, _, _, _, _, _, _, _, _, _, hStEq, _⟩
  have hkLe : keys.key.length ≤ 32 := by rw [hkL]; cases c <;> decide
  rw [ssl_aead_ctx_split_state actx actxPtr, hStEq] at hmr
  have hkeySp : bytes (actxPtr + 24#64) (aeadStateBytes keys.key) =
      (Eq (keys.key.At (actxPtr + 24#64)) ⋆
        Eq ((List.replicate (32 - keys.key.length) 0 ++
          Int.toBytes 8 (BitVec.ofNat 64 keys.key.length).toInt ++
          Int.toBytes 8 (16#64 : BitVec 64).toInt ++ List.replicate 512 0).At
          (actxPtr + 24#64 + BitVec.ofNat 64 keys.key.length))) := by
    have hEq : aeadStateBytes keys.key = keys.key ++ (List.replicate (32 - keys.key.length) 0 ++
        Int.toBytes 8 (BitVec.ofNat 64 keys.key.length).toInt ++
        Int.toBytes 8 (16#64 : BitVec 64).toInt ++ List.replicate 512 0) := by
      dsimp only [aeadStateBytes]; simp only [List.append_assoc]
    dsimp only [bytes]; rw [hEq]
    exact Mem.At_append_sep _ _ (actxPtr + 24#64)
      (by simp only [List.length_append, List.length_replicate, Int.toBytes_length]; omega)
  rw [hkeySp] at hmr; exact ⟨_, by fperm hmr⟩

private theorem open_fixed_nonce_readable {actx : SSL_AEAD_CTX} {actxPtr : BitVec 64}
    {iv : List UInt8} (hFixed : c0ArrToByteList actx.fixed_nonce = iv) :
    ∀ {F : Mem 64 → Prop} {mr : Mem 64}, (Eq (actx.At actxPtr) ⋆ F) mr →
      ∃ R', (Eq (iv.At (actxPtr + 592#64)) ⋆ R') mr := by
  intro F mr hmr
  have hsp := sep_slice_focus actxPtr actx.toBytes 608 592 12 F mr
    (SSL_AEAD_CTX.toBytes_length actx) (by decide) (by decide) hmr
  rw [SSL_AEAD_CTX.slice_fixed_nonce,
    show c0ArrToBytes (c0ScalarToBytes 1 8) actx.fixed_nonce = iv from hFixed] at hsp
  exact ⟨_, by fperm hsp⟩

private theorem open_pin_rem {roMem m : Mem 64} {actx : SSL_AEAD_CTX}
    {actxPtr recPtr : BitVec 64} {recBs : List UInt8} {R_open : Mem 64 → Prop}
    (hdisj : m.inter roMem = ∅)
    (hmOpen : (Eq (actx.At actxPtr) ⋆ Eq (recBs.At recPtr) ⋆ R_open) m) :
    ∃ mRem : Mem 64,
      (Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆ Eq mRem) m ∧
      (∀ m', (Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆ Eq mRem) m' → m' = m) ∧
      (actx.toBytes.At actxPtr).inter roMem = ∅ ∧
      (recBs.At recPtr).inter roMem = ∅ ∧
      mRem.inter roMem = ∅ := by
  obtain ⟨mActx, mRecRem, hu0, hd0, rfl, hRecRem⟩ := sep_iff.mp
    (by fperm hmOpen : (Eq (actx.At actxPtr) ⋆ (Eq (recBs.At recPtr) ⋆ R_open)) m)
  obtain ⟨mRec, mRem, hu1, hd1, rfl, _⟩ := sep_iff.mp hRecRem
  have hmPinned : (Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆ Eq mRem) m := by
    have h1 : (Eq (actx.At actxPtr) ⋆ (bytes recPtr recBs ⋆ Eq mRem)) m :=
      sep_iff.mpr ⟨actx.At actxPtr, mRecRem, hu0, hd0, rfl,
        sep_iff.mpr ⟨recBs.At recPtr, mRem, hu1, hd1, rfl, rfl⟩⟩
    fperm h1
  refine ⟨mRem, hmPinned, ?_, ?_, ?_, ?_⟩
  · intro m' hm'
    obtain ⟨m1, m2, hu1', _, hm1', hm2'⟩ := sep_iff.mp
      (by fperm hm' : (Eq (actx.At actxPtr) ⋆ (bytes recPtr recBs ⋆ Eq mRem)) m')
    obtain ⟨m2a, m2b, hu2', _, hm2a', hm2b'⟩ := sep_iff.mp hm2'
    dsimp only [bytes] at hm2a'
    rw [← hu1', ← hu2', ← hm1', ← hm2a', ← hm2b', hu1, hu0]
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
      (by fperm hmPinned : (Eq (actx.At actxPtr) ⋆ (bytes recPtr recBs ⋆ Eq mRem)) m)
    dsimp only [SSL_AEAD_CTX.At] at hmp; exact hmp ▸ hdp
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
      (by fperm hmPinned : (bytes recPtr recBs ⋆ (Eq (actx.At actxPtr) ⋆ Eq mRem)) m)
    exact hmp ▸ hdp
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
      (by fperm hmPinned : (Eq mRem ⋆ (Eq (actx.At actxPtr) ⋆ bytes recPtr recBs)) m)
    exact hmp ▸ hdp

private theorem open_post_openv_pack {m m9 mRem : Mem 64} {actx : SSL_AEAD_CTX}
    {iovV : CRYPTO_IOVEC} {adV : CRYPTO_IVEC}
    {actxPtr recPtr innerBuf noncePtr iovPtr adPtr : BitVec 64}
    {b0 b3 b4 : UInt8} {rest nonceBs : List UInt8}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} {wireLen : Nat}
    (hrestL : rest.length = wireLen) (h16 : 16 ≤ wireLen) (hmaxW : wireLen ≤ 16704)
    (hnonceL : nonceBs.length = 12)
    (hmRecover : ∀ m', (Eq (actx.At actxPtr) ⋆
      bytes recPtr (b0 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) ⋆ Eq mRem) m' → m' = m)
    (hm9 :
      let op := Tls13.tls13AeadOpen c keys.key nonceBs [b0, 0x03, 0x03, b3, b4] rest
      let outBs := match op with
        | some pt => pt
        | none => List.replicate ((BitVec.ofNat 64 wireLen).toNat - 16) 0
      (Eq (outBs.At innerBuf) ⋆ Eq ([b0, 0x03, 0x03, b3, b4].At recPtr) ⋆
        Eq (rest.At (recPtr + 5#64)) ⋆
        (Eq (iovV.At iovPtr) ⋆ Eq (adV.At adPtr) ⋆ bytes noncePtr nonceBs ⋆
          Eq (actx.At actxPtr) ⋆
          bytes (innerBuf + BitVec.ofNat 64 (wireLen - 16))
            (List.replicate (16688 - (wireLen - 16)) 0) ⋆ Eq mRem)) m9) :
    let op := Tls13.tls13AeadOpen c keys.key nonceBs [b0, 0x03, 0x03, b3, b4] rest
    let outBs := match op with
      | some pt => pt
      | none => List.replicate ((BitVec.ofNat 64 wireLen).toNat - 16) 0
    let rc : BitVec 32 := if op.isSome then 1#32 else 0#32
    outBs.length = wireLen - 16 ∧
    ((rc = 0#32 ∧ op = none) ∨ (rc = 1#32 ∧ op = some outBs)) ∧
    (region noncePtr 12 ⋆
      (bytes innerBuf outBs ⋆
        bytes (innerBuf + BitVec.ofNat 64 (wireLen - 16))
          (List.replicate (16688 - (wireLen - 16)) 0) ⋆
        Eq m ⋆ region iovPtr 24 ⋆ region adPtr 16)) m9 := by
  intro op outBs rc
  have hwireBvNat : (BitVec.ofNat 64 wireLen).toNat = wireLen := by wnf; omega
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [outBs, op]
    cases hop : Tls13.tls13AeadOpen c keys.key nonceBs [b0, 0x03, 0x03, b3, b4] rest with
    | none => rw [List.length_replicate, hwireBvNat]
    | some pt => rw [tls13AeadOpen_length c _ _ _ _ _ hop, hrestL]
  · dsimp only [rc, outBs, op]
    have hcases : ∀ x : Option (List UInt8),
        ((if x.isSome then 1#32 else 0#32) = 0#32 ∧ x = none) ∨
        ((if x.isSome then 1#32 else 0#32) = 1#32 ∧ x = some (match x with
          | some pt => pt
          | none => List.replicate ((BitVec.ofNat 64 wireLen).toNat - 16) 0)) := by
      rintro (_ | pt)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    exact hcases _
  · have hRS := bytes_append_eq recPtr [b0, 0x03, 0x03, b3, b4] rest (by simp [hrestL]; omega)
    dsimp only at hm9
    have hm9a : ((Eq (actx.At actxPtr) ⋆
        bytes recPtr (b0 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) ⋆ Eq mRem) ⋆
        (region noncePtr 12 ⋆ bytes innerBuf outBs ⋆
          bytes (innerBuf + BitVec.ofNat 64 (wireLen - 16))
            (List.replicate (16688 - (wireLen - 16)) 0) ⋆
          region iovPtr 24 ⋆ region adPtr 16)) m9 := by
      rw [show (b0 :: 0x03 :: 0x03 :: b3 :: b4 :: rest : List UInt8) =
        [b0, 0x03, 0x03, b3, b4] ++ rest from rfl, ← hRS]
      dsimp only [outBs, op]
      framecalc using hm9
    have hm9b := sep_mono (fun _ hx => (hmRecover _ hx).symm) hm9a
    fperm hm9b

private theorem open_hdM8 {roMem m8 : Mem 64} {actx : SSL_AEAD_CTX} {iov : CRYPTO_IOVEC}
    {adPtr iovPtr noncePtr innerBuf actxPtr recPtr : BitVec 64}
    {segAd segIov segN segIn nonceBs recBs : List UInt8}
    {mRem : Mem 64}
    (hIovL : segIov.length = 24) (hNL : segN.length = 12)
    (hnonceL : nonceBs.length = 12) (hInL : segIn.length = 16688)
    (hdAd : (segAd.At adPtr).inter roMem = ∅) (hdIov : (segIov.At iovPtr).inter roMem = ∅)
    (hdN : (segN.At noncePtr).inter roMem = ∅) (hdIn : (segIn.At innerBuf).inter roMem = ∅)
    (hdActx : (actx.toBytes.At actxPtr).inter roMem = ∅)
    (hdRec : (recBs.At recPtr).inter roMem = ∅)
    (hdRem : mRem.inter roMem = ∅)
    (hm8 : (Eq (iov.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
      bytes innerBuf (List.replicate 16688 0) ⋆ Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆
      Eq mRem ⋆ bytes adPtr segAd) m8) : m8.inter roMem = ∅ := by
  have hm8R : (bytes adPtr segAd ⋆ (Eq (iov.At iovPtr) ⋆ (bytes noncePtr nonceBs ⋆
      (bytes innerBuf (List.replicate 16688 0) ⋆ (Eq (actx.At actxPtr) ⋆ (bytes recPtr recBs ⋆
      Eq mRem)))))) m8 := by framecalc using hm8
  exact inter_ro_sep_of hm8R (fun _ h => h ▸ hdAd) fun _ h => inter_ro_sep_of h
    (fun _ h => by dsimp only [CRYPTO_IOVEC.At] at h; exact h ▸
      inter_ro_bytes_same_len (by rw [hIovL, CRYPTO_IOVEC.toBytes_length]) hdIov)
    fun _ h => inter_ro_sep_of h
      (fun _ h => h ▸ inter_ro_bytes_same_len (by rw [hNL, hnonceL]) hdN)
    fun _ h => inter_ro_sep_of h
      (fun _ h => h ▸ inter_ro_bytes_same_len (by rw [hInL, List.length_replicate]) hdIn)
    fun _ h => inter_ro_sep_of h
      (fun _ h => by dsimp only [SSL_AEAD_CTX.At] at h; exact h ▸ hdActx)
    fun _ h => inter_ro_sep_of h (fun _ h => h ▸ hdRec) (fun _ h => h ▸ hdRem)

/-- Full `Func.wpRoInd` verification of `bssl_tls_open_record` against `bsslTlsOpenRecordSpec ro`
across every upstream `ssl/tls_record.cc:115-260` error alert and valid decryption path, supporting
both disjoint and in-place (`out_pt = rec`) output buffers. -/
public theorem bssl_tls_open_record_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hNonce : Γ.Has "rec_build_nonce" (recBuildNonceSpec ro))
    (hAead : EvpAeadDispatch ro Ψ) :
    ∀ xs m Q X, bsslTlsOpenRecordSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls_open_record_body xs m Q X := by
  rintro ⟨actxPtr, recPtr, recLen, outPtPtr, outLenPtr, outTypePtr, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_tls_open_record_body, bsslTlsOpenRecordSpec] at hspec ⊢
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
    rw [bv64_sext_3]
    exact load_byte_off_bytesReadable (off := 3) (by simp) hmaxRec hRdRec
  have hld4 : loadVal (roLoadMem ro.mem m) i8 (recPtr + BitVec.signExtend 64 (4 : BitVec 32)) =
      some b4.toBitVec := by
    rw [bv64_sext_4]
    exact load_byte_off_bytesReadable (off := 4) (by simp) hmaxRec hRdRec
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
      have hWireBv : ((BitVec.setWidth 64 b3.toBitVec <<<
            (BitVec.signExtend 64 (8 : BitVec 32)).toNat) |||
          BitVec.setWidth 64 b4.toBitVec) = BitVec.ofNat 64 wireLen := by
        rw [show (BitVec.signExtend 64 (8 : BitVec 32)).toNat = 8 from rfl]
        exact bv64_u16be_eq b3.toBitVec b4.toBitVec
      refine FC.Head.head_wpRoInd_jnz rfl ?_ ?_
      · intro hlenNe
        have hne5 : 5 + wireLen ≠ recLen.toNat := by
          dsimp only [vals, Arg.val, lift2, liftCmp, CmpOp.evalBits] at hlenNe
          rw [bv64_sext_8_mod64, bv64_u16be_eq] at hlenNe
          intro heq; apply absurd hlenNe
          have h5eq : (5 : BitVec 64) +
              BitVec.ofNat 64 (b3.toBitVec.toNat * 256 + b4.toBitVec.toNat) = recLen :=
            BitVec.eq_of_toNat_eq (by
              dsimp only [wireLen, UInt8.toNat] at heq hwMax; wnf; omega)
          rw [h5eq]; simp
        dsimp only at hspec; rw [ite_eq_left hne5] at hspec; sym => fsteps_nogrp
      intro hlenEq
      have h5eqN : 5 + wireLen = recLen.toNat := by
        have heq := eq_of_cmp_ne_false hlenEq
        rw [bv64_sext_8_mod64, bv64_u16be_eq] at heq
        have ht := congrArg BitVec.toNat heq
        dsimp only [wireLen, UInt8.toNat] at hwMax ⊢
        wnf at ht; omega
      have hrestL : rest.length = wireLen := by simp only [List.length_cons] at hrecL; omega
      dsimp only at hspec; rw [ite_eq_right (by omega)] at hspec
      have hld1 : loadVal (roLoadMem ro.mem m) i8
          (recPtr + BitVec.signExtend 64 (1 : BitVec 32)) = some b1.toBitVec := by
        rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 from rfl]
        exact load_byte_off_bytesReadable (off := 1) (by simp) hmaxRec hRdRec
      have hld2 : loadVal (roLoadMem ro.mem m) i8
          (recPtr + BitVec.signExtend 64 (2 : BitVec 32)) = some b2.toBitVec := by
        rw [bv64_sext_2]
        exact load_byte_off_bytesReadable (off := 2) (by simp) hmaxRec hRdRec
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
              actxPtr = 0#64 ∨ outPtPtr = 0#64 ∨ outLenPtr = 0#64 ∨ outTypePtr = 0#64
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
          have holNe : outLenPtr ≠ 0#64 := fun h => hPtrNull (Or.inr (Or.inr (Or.inl h)))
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
                rcases hspec with ⟨c, keys, R_open, hInv, hdisj, _, hmOpen, hOutcome⟩
                obtain ⟨pAead, aeadV, R_ro, hpAddr, _, hroV, _, _, hOpenvInd⟩ :=
                  evpAeadDispatch_lookup hAead c
                have haeadPtrEq : actx.ctx.aead = pAead :=
                  Option.some.inj (hInv.2.2.1.symm.trans hpAddr)
                rw [← haeadPtrEq] at hroV
                have hFixedEq : c0ArrToByteList actx.fixed_nonce = keys.iv :=
                  hInv.2.2.2.2.2.2.2.2.2.2.2.2.2
                let recBs5 : List UInt8 := b0 :: 0x03 :: 0x03 :: b3 :: b4 :: rest
                obtain ⟨mRem, hmPinned, hmRecover, hdActx, hdRec, hdRem⟩ :=
                  open_pin_rem hdisj hmOpen
                clear hmActx hmOpen hRdRec
                refine FC.Head.head_wpRoInd_stackalloc hmPinned
                  ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
                intro innerBuf segIn _ hInL hdIn m2 hm2 doneIn hdoneIn
                refine wpRoInd_zero_init_loop (by decide) hInL (by framecalc) ?_
                intro m3 hm3
                have hm3Clean : (bytes innerBuf (List.replicate 16688 0) ⋆
                    Eq (actx.At actxPtr) ⋆ bytes recPtr recBs5 ⋆ Eq mRem) m3 := by framecalc
                clear hm3 hm2
                refine FC.Head.head_wpRoInd_stackalloc hm3Clean
                  ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
                intro noncePtr segN _ hNL hdN m6 hm6 doneN hdoneN
                let nonceBs := Tls13.tls13RecordNonce keys.iv (UInt64.ofBitVec actx.seq)
                have hnonceL : nonceBs.length = 12 :=
                  Tls13.tls13RecordNonce_length _ _ hInv.2.1
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    let R_n : Mem 64 → Prop :=
                      bytes innerBuf (List.replicate 16688 0) ⋆ Eq (actx.At actxPtr) ⋆
                      bytes recPtr recBs5 ⋆ Eq mRem
                    have hRdFixed : ∀ m0, FrameBytesReadable ro m0 R_n (actxPtr + 592#64)
                        keys.iv := fun _ =>
                      Or.inl fun mr hmr => open_fixed_nonce_readable hFixedEq
                        (F := bytes innerBuf (List.replicate 16688 0) ⋆
                          bytes recPtr recBs5 ⋆ Eq mRem)
                        (by dsimp only [R_n] at hmr; fperm hmr)
                    refine aead_wpRoInd_call_m hNonce ⟨keys.iv, R_n, hInv.2.1,
                      Or.inr ⟨by dsimp only [Arg.val, R_n]
                                 rw [show noncePtr + BitVec.signExtend 64 (0 : BitVec 32) =
                                   noncePtr from by simp]
                                 framecalc,
                              by dsimp only [Arg.val]
                                 rw [show actxPtr + 592 + BitVec.signExtend 64 (0 : BitVec 32) =
                                   actxPtr + 592#64 from by simp]
                                 exact hRdFixed _⟩,
                      fun m6' hm6' => ?_⟩
                    dsimp only [Arg.val, R_n] at hm6'
                    rw [show noncePtr + BitVec.signExtend 64 (0 : BitVec 32) = noncePtr
                      from by simp] at hm6'
                    have hm6Clean : (bytes noncePtr nonceBs ⋆
                        bytes innerBuf (List.replicate 16688 0) ⋆ Eq (actx.At actxPtr) ⋆
                        bytes recPtr recBs5 ⋆ Eq mRem) m6' := by
                      dsimp only [bytes] at hm6' ⊢; fperm hm6'
                    clear hm6 hm6'
                    refine FC.Head.head_wpRoInd_stackalloc hm6Clean
                      ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                    intro iovPtr segIov _ hIovL hdIov m7 hm7 doneIov hdoneIov
                    have hm7Rec : (Eq ((CRYPTO_IOVEC.fromBytes segIov).At iovPtr) ⋆
                        bytes noncePtr nonceBs ⋆ bytes innerBuf (List.replicate 16688 0) ⋆
                        Eq (actx.At actxPtr) ⋆ bytes recPtr recBs5 ⋆ Eq mRem) m7 := by
                      dsimp only [CRYPTO_IOVEC.At]
                      rw [CRYPTO_IOVEC.toBytes_fromBytes segIov hIovL]; framecalc
                    clear hm7
                    sym =>
                      fstep; fstep; fstep; fstep; fstep; fstep; fstep
                      fstep; fstep; fstep; fstep; fstep; fstep; fstep
                      ftactic =>
                        let iovV : CRYPTO_IOVEC :=
                          ⟨innerBuf, recPtr + 5#64, BitVec.ofNat 64 wireLen⟩
                        refine FC.Head.head_wpRoInd_stackalloc
                          (H := Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
                            bytes innerBuf (List.replicate 16688 0) ⋆ Eq (actx.At actxPtr) ⋆
                            bytes recPtr recBs5 ⋆ Eq mRem)
                          ?_ ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                        · simp only [bv64_sext_8_mod64, bv64_u16be_eq, BitVec.add_zero] at *
                          framecalc
                        intro adPtr segAd _ hAdL hdAd m8 hm8 doneAd hdoneAd
                        let innerLen := wireLen - 16
                        have hm8Rec : (Eq ((CRYPTO_IVEC.fromBytes segAd).At adPtr) ⋆
                            Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
                            bytes innerBuf (List.replicate innerLen 0) ⋆
                            bytes (innerBuf + BitVec.ofNat 64 innerLen)
                              (List.replicate (16688 - innerLen) 0) ⋆
                            Eq (actx.At actxPtr) ⋆ bytes recPtr [b0, 0x03, 0x03, b3, b4] ⋆
                            bytes (recPtr + 5#64) rest ⋆ Eq mRem) m8 := by
                          have hIS := bytes_append_eq innerBuf (List.replicate innerLen 0)
                            (List.replicate (16688 - innerLen) 0)
                            (by rw [List.length_replicate, List.length_replicate]; omega)
                          rw [List.length_replicate, ← replicate_add_eq,
                            show innerLen + (16688 - innerLen) = 16688 by omega] at hIS
                          have hRS := bytes_append_eq recPtr [b0, 0x03, 0x03, b3, b4] rest
                            (by simp [hrestL]; omega)
                          dsimp only [CRYPTO_IVEC.At]
                          rw [CRYPTO_IVEC.toBytes_fromBytes segAd hAdL]
                          rw [← hIS, show recBs5 = [b0, 0x03, 0x03, b3, b4] ++ rest from rfl,
                            ← hRS] at hm8
                          framecalc
                        have hdM8 : m8.inter ro.mem = ∅ :=
                          open_hdM8 hIovL hNL hnonceL hInL hdAd hdIov hdN hdIn
                            hdActx hdRec hdRem hm8
                        clear hm8 hm3Clean hm6Clean hm7Rec
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i m8' hm8' _
                            let adV : CRYPTO_IVEC := { «in» := recPtr, len := 5#64 }
                            have hm8Ad : (Eq (adV.At adPtr) ⋆ Eq (iovV.At iovPtr) ⋆
                                bytes noncePtr nonceBs ⋆
                                bytes innerBuf (List.replicate innerLen 0) ⋆
                                bytes (innerBuf + BitVec.ofNat 64 innerLen)
                                  (List.replicate (16688 - innerLen) 0) ⋆
                                Eq (actx.At actxPtr) ⋆ bytes recPtr [b0, 0x03, 0x03, b3, b4] ⋆
                                bytes (recPtr + 5#64) rest ⋆ Eq mRem) m8' := by
                              dsimp only [adV]; simp only [BitVec.add_zero] at *; framecalc
                            let Ropen : Mem 64 → Prop :=
                              Eq (iovV.At iovPtr) ⋆ Eq (adV.At adPtr) ⋆
                              bytes noncePtr nonceBs ⋆ Eq (actx.At actxPtr) ⋆
                              bytes (innerBuf + BitVec.ofNat 64 innerLen)
                                (List.replicate (16688 - innerLen) 0) ⋆ Eq mRem
                            have hwireBvNat : (BitVec.ofNat 64 wireLen).toNat = wireLen := by
                              wnf; omega
                            have hm8Open : (region innerBuf
                                ((BitVec.ofNat 64 wireLen).toNat - 16) ⋆
                                Eq ([b0, 0x03, 0x03, b3, b4].At recPtr) ⋆
                                Eq (rest.At (recPtr + 5#64)) ⋆ Ropen) m8' := by
                              rw [hwireBvNat]
                              have h1 : (bytes innerBuf (List.replicate innerLen 0) ⋆
                                  (Eq ([b0, 0x03, 0x03, b3, b4].At recPtr) ⋆
                                    Eq (rest.At (recPtr + 5#64)) ⋆ Ropen)) m8' := by
                                dsimp only [Ropen, bytes] at hm8Ad ⊢; fperm hm8Ad
                              have h2 : (region innerBuf innerLen ⋆
                                  (Eq ([b0, 0x03, 0x03, b3, b4].At recPtr) ⋆
                                    Eq (rest.At (recPtr + 5#64)) ⋆ Ropen)) m8' :=
                                sep_mono (fun _ (hx : _ = _) =>
                                  ⟨List.replicate innerLen 0, List.length_replicate, hx.symm⟩) h1
                              fperm h2
                            have hAliasOk : aeadCheckAliasB (recPtr + 5#64)
                                (BitVec.ofNat 64 wireLen) innerBuf
                                (BitVec.ofNat 64 wireLen - 16#64) = true :=
                              aeadCheckAliasB_true_of_sep (inBs := rest)
                                (outBs := List.replicate innerLen 0)
                                (by rw [hrestL, hwireBvNat])
                                (by rw [List.length_replicate]; dsimp only [innerLen]; wnf; omega)
                                (by fperm hm8Ad)
                            refine FC.Head.head_wpRoInd_callInd
                              (as := [i64, i64, i64, i64, i64, i64]) rfl
                              (vs := (actxPtr + 24#64, iovPtr, 1#64, noncePtr, adPtr, 1#64,
                                PUnit.unit)) ?_ ?_
                            · simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero]
                            refine hOpenvInd (actxPtr + 24#64) iovPtr noncePtr adPtr
                              innerBuf (recPtr + 5#64) (BitVec.ofNat 64 wireLen) recPtr 5#64
                              keys.key nonceBs [b0, 0x03, 0x03, b3, b4] rest Ropen _ _ _
                              hInv.1 hnonceL (by rw [hwireBvNat]; exact hge16) rfl
                              (by rw [hrestL, hwireBvNat])
                              (by change 5 ≤ AesGcm.gcmMaxAadBytes; decide)
                              (by rw [hwireBvNat]; omega) hAliasOk hm8Open
                              (fun mr hmr => ⟨Eq (adV.At adPtr) ⋆ bytes noncePtr nonceBs ⋆
                                  Eq (actx.At actxPtr) ⋆
                                  bytes (innerBuf + BitVec.ofNat 64 innerLen)
                                    (List.replicate (16688 - innerLen) 0) ⋆ Eq mRem, by
                                rw [← open_iovec_mem (iov := iovV)]
                                dsimp only [Ropen] at hmr; fperm hmr⟩)
                              (fun mr hmr => ⟨Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
                                  Eq (actx.At actxPtr) ⋆
                                  bytes (innerBuf + BitVec.ofNat 64 innerLen)
                                    (List.replicate (16688 - innerLen) 0) ⋆ Eq mRem, by
                                rw [← open_ivec_mem (ad := adV)]
                                dsimp only [Ropen] at hmr; fperm hmr⟩)
                              (Or.inl fun mr hmr => open_actx_key_readable hInv
                                (F := Eq (iovV.At iovPtr) ⋆ Eq (adV.At adPtr) ⋆
                                  bytes noncePtr nonceBs ⋆
                                  bytes (innerBuf + BitVec.ofNat 64 innerLen)
                                    (List.replicate (16688 - innerLen) 0) ⋆ Eq mRem)
                                (by dsimp only [Ropen] at hmr; fperm hmr))
                              (Or.inl fun mr hmr => ⟨Eq (iovV.At iovPtr) ⋆ Eq (adV.At adPtr) ⋆
                                  Eq (actx.At actxPtr) ⋆
                                  bytes (innerBuf + BitVec.ofNat 64 innerLen)
                                    (List.replicate (16688 - innerLen) 0) ⋆ Eq mRem, by
                                dsimp only [Ropen, bytes] at hmr ⊢; fperm hmr⟩)
                              fun m9 hm9 => ?_
                            have ⟨houtBsL, hOpenRes, hm9Post⟩ := open_post_openv_pack
                              hrestL hge16 hmaxW hnonceL hmRecover hm9
                            clear hm9 hm8Ad hm8Open hm8Rec
                            refine FC.Head.head_wpRoInd_let ?_
                            dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, i32, i64]
                            refine FC.Head.head_wpRoInd_let ?_
                            dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
                            refine FC.Head.head_wpRoInd_call (vs := (noncePtr, 12#64, ()))
                              (by simp [vals, Arg.val, bv64_signExtend_zero])
                              (hMemzero (noncePtr, 12#64, ()) m9 _ _
                                ⟨_, by rw [show (12#64 : BitVec 64).toNat = 12 from rfl]
                                       exact hm9Post,
                                 fun m10 hm10 => ?_⟩)
                            let outBs := match Tls13.tls13AeadOpen c keys.key nonceBs
                                [b0, 0x03, 0x03, b3, b4] rest with
                              | some pt => pt
                              | none => List.replicate ((BitVec.ofNat 64 wireLen).toNat - 16) 0
                            have hm10' : (bytes innerBuf outBs ⋆
                                bytes (innerBuf + BitVec.ofNat 64 innerLen)
                                  (List.replicate (16688 - innerLen) 0) ⋆
                                Eq m ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆
                                region adPtr 16) m10 := by
                              rw [show (12#64 : BitVec 64).toNat = 12 from rfl] at hm10
                              framecalc using hm10
                            clear hm10 hm9Post
                            have hUnwind : ∀ (rv : BitVec 64) (P : Mem 64 → Prop)
                                (hQP : ∀ mf, P mf → Q (rv, ()) mf) (mOut : Mem 64),
                                (P ⋆ region innerBuf 16688 ⋆ region noncePtr 12 ⋆
                                  region iovPtr 24 ⋆ region adPtr 16) mOut →
                                doneAd (rv, ()) mOut := fun rv P hQP mOut hmOut => by
                              obtain ⟨mA, hmA, hPA⟩ := unwind_stack
                                (P := P ⋆ region innerBuf 16688 ⋆ region noncePtr 12 ⋆
                                  region iovPtr 24) (by fperm hmOut)
                              obtain ⟨mI, hmI, hPI⟩ := unwind_stack hPA
                              obtain ⟨mN, hmN, hPN⟩ := unwind_stack hPI
                              obtain ⟨mIn, hmIn, hPIn⟩ := unwind_stack hPN
                              exact hdoneAd _ _ ⟨mA, hmA, hdoneIov _ _ ⟨mI, hmI,
                                hdoneN _ _ ⟨mN, hmN, hdoneIn _ _ ⟨mIn, hmIn, hQP mIn hPIn⟩⟩⟩⟩
                            rw [bv64_sext_8_mod64, bv64_u16be_eq,
                              show BitVec.ofNat 64 (b3.toBitVec.toNat * 256 +
                                b4.toBitVec.toNat) - (16 : BitVec 64) =
                                BitVec.ofNat 64 innerLen from
                              BitVec.eq_of_toNat_eq (by
                                dsimp only [innerLen, wireLen, UInt8.toNat]; wnf
                                have : (16 : BitVec 64).toNat = 16 := rfl; omega)]
                            have hRecM : (Eq (recBs5.At recPtr) ⋆
                                (Eq (actx.At actxPtr) ⋆ Eq mRem)) m := by
                              dsimp only [bytes] at hmPinned; fperm hmPinned
                            refine bssl_tls_open_record_post_openv_wp hMemzero hMemcpy hrestL
                              hge16 hmaxW hseqNe houtBsL hRecM hOpenRes hm10' ?_
                            cases hRes : bsslOpenOutcome c keys (UInt64.ofBitVec actx.seq)
                                recBs5 with
                            | err alert =>
                              rw [hRes] at hOutcome
                              exact fun mO hmO => hUnwind _ (Eq m)
                                (fun _ hmEq => hmEq ▸ hOutcome) mO (by fperm hmO)
                            | ok content ctype =>
                              rw [hRes] at hOutcome
                              rcases hOutcome with ⟨R, hmOk, hQOk⟩
                              exact ⟨R, hmOk, fun mO hmO => hUnwind _ _ hQOk mO (by fperm hmO)⟩

private def openRecordPost (actx : SSL_AEAD_CTX)
    (actxPtr outPtPtr outLenPtr outTypePtr : BitVec 64) (m : Mem 64) (Q : Post [i64]) :
    RecordOpenResult → Prop
  | .err alert => Q (-BitVec.setWidth 64 (BitVec.ofNat 32 alert.toNat), ()) m
  | .ok content ctype =>
    ∃ (R : Mem 64 → Prop),
      (Eq (actx.At actxPtr) ⋆ region outPtPtr content.length ⋆
        region outLenPtr 8 ⋆ region outTypePtr 1 ⋆ R) m ∧
      ∀ m',
        (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆ Eq (content.At outPtPtr) ⋆
          cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆
          cell (t := i8) outTypePtr ctype.toBitVec ⋆ R) m' →
        Q (1#64, ()) m'

private theorem bssl_tls_open_record_valid_hdr_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hNonce : Γ.Has "rec_build_nonce" (recBuildNonceSpec ro))
    (hAead : EvpAeadDispatch ro Ψ)
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} {res : RecordOpenResult}
    {actxPtr recPtr outPtPtr outLenPtr outTypePtr : BitVec 64}
    {actx : SSL_AEAD_CTX} {b3 b4 : UInt8} {rest : List UInt8}
    {R_open : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hptrs : actxPtr ≠ 0#64 ∧ recPtr ≠ 0#64 ∧ outPtPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
      outTypePtr ≠ 0#64 ∧ actx.seq ≠ 0xffffffffffffffff#64)
    (hInv : SslAeadCtxInv ro actx c keys (UInt64.ofBitVec actx.seq))
    (hrestL : rest.length = b3.toNat * 256 + b4.toNat)
    (h16 : 16 ≤ b3.toNat * 256 + b4.toNat) (hle : b3.toNat * 256 + b4.toNat ≤ 16704)
    (hm : (Eq (actx.At actxPtr) ⋆ Eq ((0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest).At recPtr) ⋆
      R_open) m)
    (hdisj : m.inter ro.mem = ∅)
    (hres : bsslOpenOutcome c keys (UInt64.ofBitVec actx.seq)
      (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) = res)
    (hQ : openRecordPost actx actxPtr outPtPtr outLenPtr outTypePtr m Q res) :
    Func.wpRoInd ro Γ Ψ bssl_tls_open_record_body
      (actxPtr, recPtr, BitVec.ofNat 64 (5 + (b3.toNat * 256 + b4.toNat)),
        outPtPtr, outLenPtr, outTypePtr, ()) m Q X := by
  apply bssl_tls_open_record_wp ro Γ Ψ hMemzero hMemcpy hNonce hAead
  dsimp only [bsslTlsOpenRecordSpec]
  have hlenNat : (BitVec.ofNat 64 (5 + (b3.toNat * 256 + b4.toNat))).toNat =
      5 + (b3.toNat * 256 + b4.toNat) := by wnf; omega
  rcases hptrs with ⟨ha, hr, hop, hol, hot, hseq⟩
  rw [ite_eq_right (by intro h; rcases h with h | h; omega; exact hr h)]
  refine ⟨0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest, by simp [hrestL, hlenNat]; omega,
    Or.inl ⟨_, by fperm hm⟩, ?_⟩
  have haead : actx.ctx.aead ≠ 0#64 := hInv.2.2.2.1
  have hseq1 : actx.seq + 1#64 ≠ 0#64 := fun h => hseq ((bv64_add_one_eq_zero_iff actx.seq).mp h)
  obtain ⟨p, v, R_ro, hpAddr, _, hroV, _⟩ := evpAeadDispatch_lookup hAead c
  have hpEq : actx.ctx.aead = p := Option.some.inj (hInv.2.2.1.symm.trans hpAddr)
  have hVtable : EvpAeadVtableRo ro actx.ctx.aead := ⟨v, R_ro, hpEq ▸ hroV⟩
  dsimp only
  rw [ite_eq_right (by omega),
    ite_eq_right (by intro h; rcases h with h | h <;> exact h rfl),
    ite_eq_right (by dsimp only [bsslMaxEncryptedLen]; omega),
    ite_eq_right (by intro h; rcases h with h | h | h | h <;> contradiction)]
  refine ⟨actx, _, by fperm hm, ?_⟩
  rw [ite_eq_right (by intro h; rcases h with h | h <;> contradiction), ite_eq_right (by omega)]
  refine ⟨c, keys, R_open, hInv, hdisj, hVtable, hm, ?_⟩
  rw [hres]; exact hQ

/-- Refinement corollary connecting `bssl_tls_open_record` directly to `Spec.tlsRecordOpenBssl`
on outer-`0x17`, version-`0x0303` records (`17 ≤ wireLen ≤ 16640`). -/
public theorem bssl_tls_open_record_refines_spec (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hNonce : Γ.Has "rec_build_nonce" (recBuildNonceSpec ro))
    (hAead : EvpAeadDispatch ro Ψ)
    {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    {actxPtr recPtr outPtPtr outLenPtr outTypePtr : BitVec 64}
    {actx : SSL_AEAD_CTX} {b3 b4 : UInt8} {rest : List UInt8}
    {R_open : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hptrs : actxPtr ≠ 0#64 ∧ recPtr ≠ 0#64 ∧ outPtPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
      outTypePtr ≠ 0#64 ∧ actx.seq ≠ 0xffffffffffffffff#64)
    (hInv : SslAeadCtxInv ro actx c keys (UInt64.ofBitVec actx.seq))
    (hrestL : rest.length = b3.toNat * 256 + b4.toNat)
    (h17 : 17 ≤ b3.toNat * 256 + b4.toNat) (hle : b3.toNat * 256 + b4.toNat ≤ 16640)
    (hm : (Eq (actx.At actxPtr) ⋆ Eq ((0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest).At recPtr) ⋆
      R_open) m)
    (hdisj : m.inter ro.mem = ∅)
    (hQ : match Spec.tlsRecordOpenBssl c keys (UInt64.ofBitVec actx.seq)
        (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) with
      | .err alert => Q (-BitVec.setWidth 64 (BitVec.ofNat 32 alert.toNat), ()) m
      | .ok content ctype =>
        ∃ (R : Mem 64 → Prop),
          (Eq (actx.At actxPtr) ⋆ region outPtPtr content.length ⋆
            region outLenPtr 8 ⋆ region outTypePtr 1 ⋆ R) m ∧
          ∀ m',
            (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆ Eq (content.At outPtPtr) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆
              cell (t := i8) outTypePtr ctype.toBitVec ⋆ R) m' →
            Q (1#64, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls_open_record_body
      (actxPtr, recPtr, BitVec.ofNat 64 (5 + (b3.toNat * 256 + b4.toNat)),
        outPtPtr, outLenPtr, outTypePtr, ()) m Q X :=
  bssl_tls_open_record_valid_hdr_wp ro Γ Ψ hMemzero hMemcpy hNonce hAead hptrs hInv
    hrestL (by omega) (by omega) hm hdisj
    (bsslOpenOutcome_eq_tlsRecordOpenBssl c keys _ b3 b4 rest hrestL h17 hle) hQ

/-- Refinement corollary connecting `bssl_tls_open_record` directly to `Spec.tlsRecordOpenBsslWire`
on outer-`0x17`, version-`0x0303` records (`16 ≤ wireLen ≤ 16401`). -/
public theorem bssl_tls_open_record_refines_wire (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hNonce : Γ.Has "rec_build_nonce" (recBuildNonceSpec ro))
    (hAead : EvpAeadDispatch ro Ψ)
    {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    {actxPtr recPtr outPtPtr outLenPtr outTypePtr : BitVec 64}
    {actx : SSL_AEAD_CTX} {b3 b4 : UInt8} {rest : List UInt8}
    {R_open : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hptrs : actxPtr ≠ 0#64 ∧ recPtr ≠ 0#64 ∧ outPtPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
      outTypePtr ≠ 0#64 ∧ actx.seq ≠ 0xffffffffffffffff#64)
    (hInv : SslAeadCtxInv ro actx c keys (UInt64.ofBitVec actx.seq))
    (hrestL : rest.length = b3.toNat * 256 + b4.toNat)
    (h16 : 16 ≤ b3.toNat * 256 + b4.toNat) (hle : b3.toNat * 256 + b4.toNat ≤ 16401)
    (hm : (Eq (actx.At actxPtr) ⋆ Eq ((0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest).At recPtr) ⋆
      R_open) m)
    (hdisj : m.inter ro.mem = ∅)
    (hQ : match Spec.tlsRecordOpenBsslWire c keys (UInt64.ofBitVec actx.seq)
        (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) with
      | .err alert => Q (-BitVec.setWidth 64 (BitVec.ofNat 32 alert.toNat), ()) m
      | .ok content ctype =>
        ∃ (R : Mem 64 → Prop),
          (Eq (actx.At actxPtr) ⋆ region outPtPtr content.length ⋆
            region outLenPtr 8 ⋆ region outTypePtr 1 ⋆ R) m ∧
          ∀ m',
            (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆ Eq (content.At outPtPtr) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆
              cell (t := i8) outTypePtr ctype.toBitVec ⋆ R) m' →
            Q (1#64, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls_open_record_body
      (actxPtr, recPtr, BitVec.ofNat 64 (5 + (b3.toNat * 256 + b4.toNat)),
        outPtPtr, outLenPtr, outTypePtr, ()) m Q X :=
  bssl_tls_open_record_valid_hdr_wp ro Γ Ψ hMemzero hMemcpy hNonce hAead hptrs hInv
    hrestL h16 (by omega) hm hdisj
    (bsslOpenOutcome_eq_tlsRecordOpenBsslWire c keys _ b3 b4 rest hrestL h16 hle) hQ

#assert_std3 bssl_tls_open_record_wp
#assert_std3 bssl_tls_open_record_refines_spec
#assert_std3 bssl_tls_open_record_refines_wire

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord
