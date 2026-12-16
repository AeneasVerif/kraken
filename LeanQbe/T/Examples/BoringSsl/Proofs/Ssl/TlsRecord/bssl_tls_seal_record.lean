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
# WP Soundness Proof & Witnesses for `bssl_tls_seal_record`
(`Proofs.Ssl.TlsRecord.bssl_tls_seal_record`)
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

private theorem seal_max_inner_m1 : (2 ^ 64 - BitVec.toNat (1 : BitVec 64) +
    BitVec.toNat (16385 : BitVec 64)) % 2 ^ 64 = 16384 := by decide

private theorem seal_max_inner_m1_sub (ptLen : BitVec 64) (hle : ptLen.toNat ≤ 16384) :
    (2 ^ 64 - ptLen.toNat + (2 ^ 64 - BitVec.toNat (1 : BitVec 64) +
      BitVec.toNat (16385 : BitVec 64))) % 2 ^ 64 = 16384 - ptLen.toNat := by
  have : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have : BitVec.toNat (16385 : BitVec 64) = 16385 := rfl
  omega

private theorem seal_zext8_32_eq_zero (x : BitVec 8) :
    (BitVec.setWidth 32 x = 0#32) ↔ (x = 0#8) := by revert x; decide

private theorem seal_sext3_toNat : (BitVec.signExtend 64 (3 : BitVec 32)).toNat = 3 := rfl

private theorem seal_hdr5_stores_eq (b0 b1 b2 b3 b4 : UInt8) :
    let s1 := Int.toBytes 4 (0#32).toInt ++ List.drop 4 [b0, b1, b2, b3, b4]
    let s2 := List.take 4 s1 ++ Int.toBytes 1 (0#8).toInt ++ List.drop (4 + 1) s1
    let s3 := Int.toBytes 1 (23#8).toInt ++ List.drop 1 s2
    let s4 := List.take 1 s3 ++ Int.toBytes 1 (3#8).toInt ++ List.drop (1 + 1) s3
    let s5 := List.take 2 s4 ++ Int.toBytes 1 (3#8).toInt ++ List.drop (2 + 1) s4
    List.take 3 s5 = [23, 3, 3] ∧ List.drop (3 + 2) s5 = [] := ⟨rfl, rfl⟩

private theorem seal_list_len5_eq {α : Type} {xs : List α} (h : xs.length = 5) :
    ∃ a b c d e, xs = [a, b, c, d, e] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, c, d, e, rfl⟩

private theorem seal_ult_zero_false {x : BitVec 64} (h : BitVec.ult (0 : BitVec 64) x = false) :
    x.toNat = 0 := by
  simp only [BitVec.ult, decide_eq_false_iff_not] at h
  have : (0 : BitVec 64).toNat = 0 := rfl; omega

private theorem seal_encodeU16BE_eq (n : Nat) : encodeU16BE n = CbsCbb.encodeU16BE n := by
  simp [encodeU16BE, CbsCbb.encodeU16BE]

private theorem seal_hSealOk (c : Tls13Cipher) (keys : Tls13TrafficKeys) (actx : SSL_AEAD_CTX)
    (ptBs : List UInt8) (ctypeAndPad ptLen : BitVec 64)
    (hseqNe : actx.seq ≠ 0xffffffffffffffff#64)
    (hctNe : BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64) ≠ 0#8)
    (hptL : ptBs.length = ptLen.toNat) (hptLe : ptLen.toNat ≤ 16384)
    (hpadLe : (ctypeAndPad >>> 8).toNat ≤ 16384 - ptLen.toNat) :
    tlsRecordSealBssl c keys (UInt64.ofBitVec actx.seq) ptBs
      (UInt8.ofBitVec (BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64))) (ctypeAndPad >>> 8).toNat =
      .ok (Tls13.tls13RecordSeal c keys (UInt64.ofBitVec actx.seq) ptBs
        (UInt8.ofBitVec (BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)))
        (ctypeAndPad >>> 8).toNat) := by
  dsimp only [tlsRecordSealBssl]
  have hseqB : (UInt64.ofBitVec actx.seq == UInt64.ofNat (2 ^ 64 - 1)) = false :=
    beq_false_of_ne (fun h => hseqNe (congrArg UInt64.toBitVec h))
  have hctB : (UInt8.ofBitVec (BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)) == 0) = false :=
    beq_false_of_ne (fun h => hctNe (congrArg UInt8.toBitVec h))
  have hlenB : ¬ (ptBs.length + 1 + (ctypeAndPad >>> 8).toNat > tls13MaxInnerPlainLen) := by
    dsimp only [tls13MaxInnerPlainLen]; omega
  rw [ite_eq_right (by rw [hseqB]; decide), ite_eq_right (by rw [hctB]; decide),
    ite_eq_right hlenB]

private theorem seal_ct_byte_eq {ptBs : List UInt8} {ptLen : BitVec 64} {ctype : BitVec 8}
    (hptL : ptBs.length = ptLen.toNat) (_hptLe : ptLen.toNat ≤ 16384) :
    (ptBs ++ List.replicate (16385 - ptLen.toNat) 0).take ptLen.toNat ++
      [UInt8.ofBitVec ctype] ++
      (ptBs ++ List.replicate (16385 - ptLen.toNat) 0).drop (ptLen.toNat + 1) =
    ptBs ++ [UInt8.ofBitVec ctype] ++ List.replicate (16385 - (ptLen.toNat + 1)) 0 := by
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append, hptL, List.drop_of_length_le (by omega), List.nil_append,
    show ptLen.toNat + 1 - ptLen.toNat = 1 by omega, List.drop_replicate, Nat.sub_sub]

private theorem seal_unpack_out_regions {actx : SSL_AEAD_CTX}
    {actxPtr outRecPtr outLenPtr : BitVec 64} {totalLen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hmReg : (Eq (actx.At actxPtr) ⋆ region outRecPtr totalLen ⋆ region outLenPtr 8 ⋆ R) m) :
    ∃ (outOld : List UInt8) (oldLen : BitVec 64), outOld.length = totalLen ∧
      (Eq (actx.At actxPtr) ⋆ bytes outRecPtr outOld ⋆ cell64 outLenPtr oldLen ⋆ R) m := by
  obtain ⟨outOld, houtL, hm1r⟩ : ∃ outOld : List UInt8, outOld.length = totalLen ∧
      (bytes outRecPtr outOld ⋆ (Eq (actx.At actxPtr) ⋆ region outLenPtr 8 ⋆ R)) m := by
    rcases sep_iff.mp (by fperm hmReg : (region outRecPtr totalLen ⋆ _) m) with
      ⟨_, m2, hu, hd, ⟨bs, hl, rfl⟩, h2⟩
    exact ⟨bs, hl, sep_iff.mpr ⟨bs.At outRecPtr, m2, hu, hd, rfl, by fperm h2⟩⟩
  obtain ⟨olBs, holL, hm2r⟩ : ∃ olBs : List UInt8, olBs.length = 8 ∧
      (Eq (olBs.At outLenPtr) ⋆ (Eq (actx.At actxPtr) ⋆ bytes outRecPtr outOld ⋆ R)) m := by
    rcases sep_iff.mp (by fperm hm1r : (region outLenPtr 8 ⋆ _) m) with
      ⟨_, m2, hu, hd, ⟨bs, hl, rfl⟩, h2⟩
    exact ⟨bs, hl, sep_iff.mpr ⟨bs.At outLenPtr, m2, hu, hd, rfl, by fperm h2⟩⟩
  let oldLen : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes olBs)
  have holCell : Eq (olBs.At outLenPtr) = cell64 outLenPtr oldLen := by
    change Eq (olBs.At outLenPtr) = Eq ((Int.toBytes 8 oldLen.toInt).At outLenPtr)
    rw [FC.toBytes_ofInt_ofBytes 64 8 rfl holL]
  exact ⟨outOld, oldLen, houtL, by rw [holCell] at hm2r; fperm hm2r⟩

private theorem seal_hdBase {actx : SSL_AEAD_CTX} {actxPtr outRecPtr outLenPtr : BitVec 64}
    {outOld : List UInt8} {oldLen : BitVec 64} {R : Mem 64 → Prop} {m roMem : Mem 64}
    (hdisj : m.inter roMem = ∅)
    (hm : (Eq (actx.At actxPtr) ⋆ bytes outRecPtr outOld ⋆ cell64 outLenPtr oldLen ⋆ R) m) :
    (actx.toBytes.At actxPtr).inter roMem = ∅ ∧
    (outOld.At outRecPtr).inter roMem = ∅ ∧
    ((Int.toBytes 8 oldLen.toInt).At outLenPtr).inter roMem = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
      (by framecalc : (Eq (actx.At actxPtr) ⋆ (bytes outRecPtr outOld ⋆
        cell64 outLenPtr oldLen ⋆ R)) m)
    dsimp only [SSL_AEAD_CTX.At] at hmp; exact hmp ▸ hdp
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
      (by framecalc : (bytes outRecPtr outOld ⋆ (Eq (actx.At actxPtr) ⋆
        cell64 outLenPtr oldLen ⋆ R)) m)
    exact hmp ▸ hdp
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
      (by framecalc : (cell64 outLenPtr oldLen ⋆ (Eq (actx.At actxPtr) ⋆
        bytes outRecPtr outOld ⋆ R)) m)
    rw [cell64_eq_bytes] at hmp; exact hmp ▸ hdp

private theorem seal_hdM3 {roMem m3 : Mem 64} {actx : SSL_AEAD_CTX}
    {innerBuf actxPtr outRecPtr outLenPtr hdrPtr : BitVec 64}
    {segIn outOld outPostHdr aadBs : List UInt8} {oldLen : BitVec 64} {R : Mem 64 → Prop}
    (hInL : segIn.length = 16385) (houtEq : outOld.length = outPostHdr.length)
    (hdIn : (segIn.At innerBuf).inter roMem = ∅)
    (hdHdr : (aadBs.At hdrPtr).inter roMem = ∅)
    (hdBase : (actx.toBytes.At actxPtr).inter roMem = ∅ ∧
      (outOld.At outRecPtr).inter roMem = ∅ ∧
      ((Int.toBytes 8 oldLen.toInt).At outLenPtr).inter roMem = ∅)
    (hm3 : (bytes innerBuf (List.replicate 16385 0) ⋆ Eq (actx.At actxPtr) ⋆
      bytes outRecPtr outPostHdr ⋆ cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆
      withRoDisj R roMem) m3) : m3.inter roMem = ∅ := by
  have hm3R : (bytes innerBuf (List.replicate 16385 0) ⋆
      (Eq (actx.At actxPtr) ⋆ (bytes outRecPtr outPostHdr ⋆
       (cell64 outLenPtr oldLen ⋆ (bytes hdrPtr aadBs ⋆ withRoDisj R roMem))))) m3 := by
    fperm hm3
  exact inter_ro_sep_of hm3R
    (fun _ h => h ▸ inter_ro_bytes_same_len (by rw [hInL, List.length_replicate]) hdIn)
    fun _ h => inter_ro_sep_of h
      (fun _ h => by dsimp only [SSL_AEAD_CTX.At] at h; exact h ▸ hdBase.1)
      fun _ h => inter_ro_sep_of h
        (fun _ h => h ▸ inter_ro_bytes_same_len houtEq hdBase.2.1)
        fun _ h => inter_ro_sep_of h
          (fun _ h => by rw [cell64_eq_bytes] at h; exact h ▸ hdBase.2.2)
          fun _ h => inter_ro_sep_of h (fun _ h => h ▸ hdHdr) (fun _ h => h.2)

private theorem seal_hdM8 {roMem m8 : Mem 64} {actx : SSL_AEAD_CTX} {iov : CRYPTO_IOVEC}
    {adPtr iovPtr noncePtr innerBuf actxPtr outRecPtr outLenPtr hdrPtr : BitVec 64}
    {segAd segIov segN segIn nonceBs innerPacked outOld outPostHdr aadBs : List UInt8}
    {oldLen : BitVec 64} {innerLen : Nat} {R : Mem 64 → Prop}
    (hAdL : segAd.length = 16) (hIovL : segIov.length = 24) (hNL : segN.length = 12)
    (hnonceL : nonceBs.length = 12) (hInL : segIn.length = 16385)
    (hpackL : innerPacked.length = innerLen) (h16385 : innerLen ≤ 16385)
    (houtEq : outOld.length = outPostHdr.length)
    (hdAd : (segAd.At adPtr).inter roMem = ∅) (hdIov : (segIov.At iovPtr).inter roMem = ∅)
    (hdN : (segN.At noncePtr).inter roMem = ∅) (hdIn : (segIn.At innerBuf).inter roMem = ∅)
    (hdHdr : (aadBs.At hdrPtr).inter roMem = ∅)
    (hdBase : (actx.toBytes.At actxPtr).inter roMem = ∅ ∧
      (outOld.At outRecPtr).inter roMem = ∅ ∧
      ((Int.toBytes 8 oldLen.toInt).At outLenPtr).inter roMem = ∅)
    (hm8 : (Eq (iov.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
      bytes innerBuf (innerPacked ++ List.replicate (16385 - innerLen) 0) ⋆
      Eq (actx.At actxPtr) ⋆ bytes outRecPtr outPostHdr ⋆
      cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ withRoDisj R roMem ⋆
      bytes adPtr segAd) m8) : m8.inter roMem = ∅ := by
  have hm8R : (Eq ((CRYPTO_IVEC.fromBytes segAd).At adPtr) ⋆
      (Eq (iov.At iovPtr) ⋆ (bytes noncePtr nonceBs ⋆
       (bytes innerBuf (innerPacked ++ List.replicate (16385 - innerLen) 0) ⋆
        (Eq (actx.At actxPtr) ⋆ (bytes outRecPtr outPostHdr ⋆
         (cell64 outLenPtr oldLen ⋆ (bytes hdrPtr aadBs ⋆ withRoDisj R roMem)))))))) m8 := by
    dsimp only [CRYPTO_IVEC.At]; rw [CRYPTO_IVEC.toBytes_fromBytes segAd hAdL]; framecalc using hm8
  exact inter_ro_sep_of hm8R
    (fun _ h => by
      dsimp only [CRYPTO_IVEC.At] at h
      rw [CRYPTO_IVEC.toBytes_fromBytes segAd hAdL] at h; exact h ▸ hdAd)
    fun _ h => inter_ro_sep_of h
      (fun _ h => by
        dsimp only [CRYPTO_IOVEC.At] at h
        exact h ▸ inter_ro_bytes_same_len (by rw [hIovL, CRYPTO_IOVEC.toBytes_length]) hdIov)
      fun _ h => inter_ro_sep_of h
        (fun _ h => h ▸ inter_ro_bytes_same_len (by rw [hNL, hnonceL]) hdN)
        fun _ h => inter_ro_sep_of h
          (fun _ h => h ▸ inter_ro_bytes_same_len (by simp [hInL, hpackL]; omega) hdIn)
          fun _ h => inter_ro_sep_of h
            (fun _ h => by dsimp only [SSL_AEAD_CTX.At] at h; exact h ▸ hdBase.1)
            fun _ h => inter_ro_sep_of h
              (fun _ h => h ▸ inter_ro_bytes_same_len houtEq hdBase.2.1)
              fun _ h => inter_ro_sep_of h
                (fun _ h => by rw [cell64_eq_bytes] at h; exact h ▸ hdBase.2.2)
                fun _ h => inter_ro_sep_of h (fun _ h => h ▸ hdHdr) (fun _ h => h.2)

private theorem seal_actx_key_readable {ro : RoState} {actx : SSL_AEAD_CTX} {actxPtr : BitVec 64}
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

private theorem seal_fixed_nonce_readable {actx : SSL_AEAD_CTX} {actxPtr : BitVec 64}
    {iv : List UInt8} (hFixed : c0ArrToByteList actx.fixed_nonce = iv) :
    ∀ {F : Mem 64 → Prop} {mr : Mem 64}, (Eq (actx.At actxPtr) ⋆ F) mr →
      ∃ R', (Eq (iv.At (actxPtr + 592#64)) ⋆ R') mr := by
  intro F mr hmr
  have hsp := sep_slice_focus actxPtr actx.toBytes 608 592 12 F mr
    (SSL_AEAD_CTX.toBytes_length actx) (by decide) (by decide) hmr
  rw [SSL_AEAD_CTX.slice_fixed_nonce,
    show c0ArrToBytes (c0ScalarToBytes 1 8) actx.fixed_nonce = iv from hFixed] at hsp
  exact ⟨_, by fperm hsp⟩

private theorem seal_iovec_mem {iov : CRYPTO_IOVEC} {p : BitVec 64} :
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

private theorem seal_ivec_mem {ad : CRYPTO_IVEC} {p : BitVec 64} :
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

private theorem seal_jp_pack {innerBuf : BitVec 64} {ptBs : List UInt8} {ptLen padZeros : BitVec 64}
    {ctype : BitVec 8} {F : Mem 64 → Prop} {m : Mem 64}
    (hptL : ptBs.length = ptLen.toNat) (hptLe : ptLen.toNat ≤ 16384)
    (hpadLe : padZeros.toNat ≤ 16384 - ptLen.toNat)
    (hm : (bytes innerBuf (ptBs ++ [UInt8.ofBitVec ctype] ++
        List.replicate (16385 - (ptLen.toNat + 1)) 0) ⋆ F) m) :
    let innerLen := ptLen.toNat + 1 + padZeros.toNat
    let innerPacked := Tls13.tls13PackInnerPlaintext ptBs (UInt8.ofBitVec ctype) padZeros.toNat
    let Rpad := bytes innerBuf (ptBs ++ [UInt8.ofBitVec ctype]) ⋆
      bytes (innerBuf + BitVec.ofNat 64 (ptLen.toNat + 1) + BitVec.ofNat 64 padZeros.toNat)
        (List.replicate (16385 - innerLen) 0) ⋆ F
    (region (innerBuf + BitVec.ofNat 64 (ptLen.toNat + 1)) padZeros.toNat ⋆ Rpad) m ∧
    ∀ m', (Eq ((List.replicate padZeros.toNat 0).At
        (innerBuf + BitVec.ofNat 64 (ptLen.toNat + 1))) ⋆ Rpad) m' →
      (bytes innerBuf (innerPacked ++ List.replicate (16385 - innerLen) 0) ⋆ F) m' := by
  intro innerLen innerPacked Rpad
  have hrep : List.replicate (16385 - (ptLen.toNat + 1)) (0 : UInt8) =
      List.replicate padZeros.toNat 0 ++ List.replicate (16385 - innerLen) 0 := by
    rw [← replicate_add_eq]; congr 1; dsimp only [innerLen]; omega
  have hsp1 := bytes_append_eq innerBuf (ptBs ++ [UInt8.ofBitVec ctype])
    (List.replicate (16385 - (ptLen.toNat + 1)) 0) (by simp [hptL]; omega)
  have hsp2 := bytes_append_eq (innerBuf + BitVec.ofNat 64 (ptLen.toNat + 1))
    (List.replicate padZeros.toNat 0) (List.replicate (16385 - innerLen) 0)
    (by simp [innerLen]; omega)
  rw [show (ptBs ++ [UInt8.ofBitVec ctype]).length = ptLen.toNat + 1 by simp [hptL]] at hsp1
  refine ⟨?_, fun m' hm' => ?_⟩
  · rw [← hsp1, hrep, ← hsp2, List.length_replicate] at hm
    have h1 : (bytes (innerBuf + BitVec.ofNat 64 (ptLen.toNat + 1))
        (List.replicate padZeros.toNat 0) ⋆ Rpad) m := by dsimp only [Rpad]; fperm hm
    exact sep_mono (fun _ (hx : _ = _) => ⟨List.replicate padZeros.toNat 0,
      List.length_replicate, hx.symm⟩) h1
  · have hpackEq : ptBs ++ [UInt8.ofBitVec ctype] ++
        (List.replicate padZeros.toNat 0 ++ List.replicate (16385 - innerLen) 0) =
        innerPacked ++ List.replicate (16385 - innerLen) 0 := by
      dsimp only [innerPacked, Tls13.tls13PackInnerPlaintext]; simp [List.append_assoc]
    rw [← hpackEq, ← hrep, ← hsp1, hrep, ← hsp2, List.length_replicate]
    dsimp only [Rpad, bytes] at hm' ⊢; fperm hm'

private theorem seal_jc_pack {innerBuf : BitVec 64} {ptBs : List UInt8} {ptLen : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64} (hptL : ptBs.length = ptLen.toNat)
    (hptLe : ptLen.toNat ≤ 16384)
    (hm : (bytes innerBuf (List.replicate 16385 0) ⋆ F) m) :
    let Rcp := bytes (innerBuf + BitVec.ofNat 64 ptLen.toNat)
      (List.replicate (16385 - ptLen.toNat) 0) ⋆ F
    (region innerBuf ptLen.toNat ⋆ Rcp) m ∧
    ∀ m', (Eq (ptBs.At innerBuf) ⋆ Rcp) m' →
      (bytes innerBuf (ptBs ++ List.replicate (16385 - ptLen.toNat) 0) ⋆ F) m' := by
  intro Rcp
  have hrep : List.replicate 16385 (0 : UInt8) =
      List.replicate ptLen.toNat 0 ++ List.replicate (16385 - ptLen.toNat) 0 := by
    rw [← replicate_add_eq]; congr 1; omega
  have hsp0 := bytes_append_eq innerBuf (List.replicate ptLen.toNat 0)
    (List.replicate (16385 - ptLen.toNat) 0) (by simp; omega)
  have hsp1 := bytes_append_eq innerBuf ptBs
    (List.replicate (16385 - ptLen.toNat) 0) (by simp [hptL]; omega)
  rw [List.length_replicate] at hsp0; rw [hptL] at hsp1
  refine ⟨?_, fun m' hm' => ?_⟩
  · rw [hrep, ← hsp0] at hm
    have h1 : (bytes innerBuf (List.replicate ptLen.toNat 0) ⋆ Rcp) m := by
      dsimp only [Rcp]; fperm hm
    exact sep_mono (fun _ (hx : _ = _) => ⟨List.replicate ptLen.toNat 0,
      List.length_replicate, hx.symm⟩) h1
  · rw [← hsp1]; dsimp only [Rcp, bytes] at hm' ⊢; fperm hm'

private theorem seal_pt_readable_lift {ro : RoState} {m m3 : Mem 64} {P R : Mem 64 → Prop}
    {ptPtr : BitVec 64} {ptBs : List UInt8} (hdM3 : m3.inter ro.mem = ∅)
    (hRdPt : FrameBytesReadable ro m R ptPtr ptBs) :
    (∀ mr, (P ⋆ withRoDisj R ro.mem) mr → ∃ R', (Eq (ptBs.At ptPtr) ⋆ R') mr) ∨
    (m3.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (ptBs.At ptPtr) ⋆ R_ro) ro.mem) := by
  rcases hRdPt with hR | ⟨_, hRo⟩
  · left; intro mr hmr
    rcases sep_iff.mp (by fperm hmr : (withRoDisj R ro.mem ⋆ P) mr) with ⟨a, b, hu, hd, ha, hb⟩
    obtain ⟨R', hpt⟩ := hR a ha.1
    have hcomb : ((Eq (ptBs.At ptPtr) ⋆ R') ⋆ P) mr := sep_iff.mpr ⟨a, b, hu, hd, hpt, hb⟩
    exact ⟨_, by fperm hcomb⟩
  · exact Or.inr ⟨hdM3, hRo⟩

private theorem seal_post_aead_pack {roMem m9 : Mem 64} {actx : SSL_AEAD_CTX}
    {iovV : CRYPTO_IOVEC} {adV : CRYPTO_IVEC}
    {actxPtr iovPtr adPtr innerBuf outRecPtr noncePtr hdrPtr outLenPtr : BitVec 64}
    {innerPacked ctTag nonceBs aadBs : List UInt8} {oldLen : BitVec 64} {innerLen : Nat}
    {R : Mem 64 → Prop}
    (haadL : aadBs.length = 5) (hctTagL : ctTag.length = innerLen + 16)
    (hpackL : innerPacked.length = innerLen) (hnonceL : nonceBs.length = 12)
    (h16385 : innerLen ≤ 16385)
    (hm9 : (Eq (ctTag.At (outRecPtr + 5#64)) ⋆ Eq (aadBs.At hdrPtr) ⋆
      Eq (innerPacked.At innerBuf) ⋆
      (Eq (iovV.At iovPtr) ⋆ Eq (adV.At adPtr) ⋆ bytes noncePtr nonceBs ⋆
        Eq (actx.At actxPtr) ⋆
        bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16385 - innerLen) 0) ⋆
        bytes outRecPtr aadBs ⋆ cell64 outLenPtr oldLen ⋆ withRoDisj R roMem)) m9) :
    (region innerBuf innerLen ⋆ (region noncePtr 12 ⋆ (Eq (actx.At actxPtr) ⋆
      bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16385 - innerLen) 0) ⋆
      Eq ((aadBs ++ ctTag).At outRecPtr) ⋆ cell64 outLenPtr oldLen ⋆
      region hdrPtr 5 ⋆ region iovPtr 24 ⋆ region adPtr 16 ⋆ R))) m9 := by
  have hOutEq := bytes_append_eq outRecPtr aadBs ctTag (by rw [haadL, hctTagL]; omega)
  rw [haadL] at hOutEq
  have hm9a : ((region innerBuf innerLen ⋆ region noncePtr 12 ⋆ Eq (actx.At actxPtr) ⋆
      bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16385 - innerLen) 0) ⋆
      Eq ((aadBs ++ ctTag).At outRecPtr) ⋆ cell64 outLenPtr oldLen ⋆
      region hdrPtr 5 ⋆ region iovPtr 24 ⋆ region adPtr 16) ⋆ withRoDisj R roMem) m9 := by
    have h1 : (bytes outRecPtr (aadBs ++ ctTag) ⋆ Eq (aadBs.At hdrPtr) ⋆
        Eq (innerPacked.At innerBuf) ⋆ Eq (iovV.At iovPtr) ⋆ Eq (adV.At adPtr) ⋆
        bytes noncePtr nonceBs ⋆ Eq (actx.At actxPtr) ⋆
        bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16385 - innerLen) 0) ⋆
        cell64 outLenPtr oldLen ⋆ withRoDisj R roMem) m9 := by
      rw [← hOutEq]; dsimp only [bytes] at hm9 ⊢; fperm hm9
    framecalc using h1
  exact sep_drop_ro_perm hm9a fun h => by fperm h

private theorem seal_hdr_copy_pack {ro : RoState} {actx : SSL_AEAD_CTX}
    {actxPtr outRecPtr outLenPtr hdrPtr : BitVec 64}
    {outOld aadBs : List UInt8} {oldLen : BitVec 64} {Rro : Mem 64 → Prop} {m : Mem 64}
    (haadL : aadBs.length = 5) (h5le : 5 ≤ outOld.length) (houtLt : outOld.length < 2 ^ 64)
    (hmHdr : (Eq (actx.At actxPtr) ⋆ bytes outRecPtr outOld ⋆
      cell64 outLenPtr oldLen ⋆ Rro ⋆ bytes hdrPtr aadBs) m) :
    let R_hcp := bytes (outRecPtr + 5#64) (outOld.drop 5) ⋆ Eq (actx.At actxPtr) ⋆
      cell64 outLenPtr oldLen ⋆ Rro ⋆ bytes hdrPtr aadBs
    (region outRecPtr 5 ⋆ R_hcp) m ∧
    FrameBytesReadable ro m R_hcp hdrPtr aadBs ∧
    ∀ m1b, (Eq (aadBs.At outRecPtr) ⋆ R_hcp) m1b →
      (Eq (actx.At actxPtr) ⋆ bytes outRecPtr (aadBs ++ outOld.drop 5) ⋆
        cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro) m1b := by
  intro R_hcp
  have hOutSp := bytes_append_eq outRecPtr (outOld.take 5) (outOld.drop 5) (by simp; omega)
  rw [List.length_take_of_le h5le, List.take_append_drop] at hOutSp
  refine ⟨?_, ?_, ?_⟩
  · rw [← hOutSp] at hmHdr
    have h1 : (bytes outRecPtr (outOld.take 5) ⋆ R_hcp) m := by dsimp only [R_hcp]; fperm hmHdr
    exact sep_mono (fun _ (hx : _ = _) => ⟨outOld.take 5, List.length_take_of_le h5le, hx.symm⟩) h1
  · exact Or.inl fun mr hmr => ⟨bytes (outRecPtr + 5#64) (outOld.drop 5) ⋆
      Eq (actx.At actxPtr) ⋆ cell64 outLenPtr oldLen ⋆ Rro, by
        dsimp only [R_hcp, bytes] at hmr ⊢; fperm hmr⟩
  · intro m1b hm1b
    have hOutPost := bytes_append_eq outRecPtr aadBs (outOld.drop 5) (by simp [haadL]; omega)
    rw [haadL] at hOutPost; rw [← hOutPost]
    dsimp only [R_hcp, bytes] at hm1b ⊢; fperm hm1b

private theorem seal_pre_aead_pack {ro : RoState} {actx : SSL_AEAD_CTX}
    {iovV : CRYPTO_IOVEC} {adV : CRYPTO_IVEC} {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    {seq : UInt64} {adPtr iovPtr noncePtr innerBuf actxPtr outRecPtr outLenPtr hdrPtr : BitVec 64}
    {ptLen padZeros : BitVec 64} {nonceBs innerPacked outOld aadBs : List UInt8}
    {oldLen : BitVec 64} {Rro : Mem 64 → Prop} {m : Mem 64}
    (hInv : SslAeadCtxInv ro actx c keys seq)
    (hpackL : innerPacked.length = ptLen.toNat + 1 + padZeros.toNat)
    (houtL : outOld.length = 5 + (ptLen.toNat + 1 + padZeros.toNat + 16))
    (h16385 : ptLen.toNat + 1 + padZeros.toNat ≤ 16385)
    (hm8Ad : (Eq (adV.At adPtr) ⋆ Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
      bytes innerBuf innerPacked ⋆
      bytes (innerBuf + BitVec.ofNat 64 (ptLen.toNat + 1 + padZeros.toNat))
        (List.replicate (16385 - (ptLen.toNat + 1 + padZeros.toNat)) 0) ⋆
      Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆ bytes (outRecPtr + 5#64) (outOld.drop 5) ⋆
      cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro) m) :
    let innerLen := ptLen.toNat + 1 + padZeros.toNat
    let Rseal := Eq (iovV.At iovPtr) ⋆ Eq (adV.At adPtr) ⋆ bytes noncePtr nonceBs ⋆
      Eq (actx.At actxPtr) ⋆
      bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16385 - innerLen) 0) ⋆
      bytes outRecPtr aadBs ⋆ cell64 outLenPtr oldLen ⋆ Rro
    (region (outRecPtr + 5#64) (innerPacked.length + 16) ⋆ Eq (aadBs.At hdrPtr) ⋆
      Eq (innerPacked.At innerBuf) ⋆ Rseal) m ∧
    aeadCheckAliasB innerBuf (ptLen + 1#64 + padZeros) (outRecPtr + 5#64)
      (ptLen + 1#64 + padZeros + 16#64) = true ∧
    (∀ mr, Rseal mr → ∃ R', (IovecMem iovPtr iovV.out iovV.in iovV.len ⋆ R') mr) ∧
    (∀ mr, Rseal mr → ∃ R', (IvecMem adPtr adV.in adV.len ⋆ R') mr) ∧
    FrameBytesReadable ro m Rseal (actxPtr + 24#64) keys.key ∧
    FrameBytesReadable ro m Rseal noncePtr nonceBs := by
  intro innerLen Rseal
  have hinBvLen : (ptLen + 1#64 + padZeros).toNat = innerLen := by
    dsimp only [innerLen]; wnf; omega
  have hOutDropL : (outOld.drop 5).length = innerPacked.length + 16 := by
    simp [houtL, hpackL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (bytes (outRecPtr + 5#64) (outOld.drop 5) ⋆
        (Eq (aadBs.At hdrPtr) ⋆ Eq (innerPacked.At innerBuf) ⋆ Rseal)) m := by
      dsimp only [Rseal, innerLen, bytes] at hm8Ad ⊢; fperm hm8Ad
    have h2 : (region (outRecPtr + 5#64) (innerPacked.length + 16) ⋆
        (Eq (aadBs.At hdrPtr) ⋆ Eq (innerPacked.At innerBuf) ⋆ Rseal)) m :=
      sep_mono (fun _ (hx : _ = _) => ⟨outOld.drop 5, hOutDropL, hx.symm⟩) h1
    fperm h2
  · exact aeadCheckAliasB_true_of_sep (inBs := innerPacked) (outBs := outOld.drop 5)
      (by rw [hpackL, hinBvLen])
      (by rw [hOutDropL, hpackL]; wnf; omega)
      (by fperm hm8Ad)
  · exact fun mr hmr => ⟨Eq (adV.At adPtr) ⋆ bytes noncePtr nonceBs ⋆ Eq (actx.At actxPtr) ⋆
        bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16385 - innerLen) 0) ⋆
        bytes outRecPtr aadBs ⋆ cell64 outLenPtr oldLen ⋆ Rro, by
      rw [← seal_iovec_mem]; dsimp only [Rseal] at hmr; fperm hmr⟩
  · exact fun mr hmr => ⟨Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆ Eq (actx.At actxPtr) ⋆
        bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16385 - innerLen) 0) ⋆
        bytes outRecPtr aadBs ⋆ cell64 outLenPtr oldLen ⋆ Rro, by
      rw [← seal_ivec_mem]; dsimp only [Rseal] at hmr; fperm hmr⟩
  · exact Or.inl fun mr hmr => seal_actx_key_readable hInv
      (F := Eq (iovV.At iovPtr) ⋆ Eq (adV.At adPtr) ⋆ bytes noncePtr nonceBs ⋆
        bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16385 - innerLen) 0) ⋆
        bytes outRecPtr aadBs ⋆ cell64 outLenPtr oldLen ⋆ Rro)
      (by dsimp only [Rseal] at hmr; fperm hmr)
  · exact Or.inl fun mr hmr => ⟨Eq (iovV.At iovPtr) ⋆ Eq (adV.At adPtr) ⋆ Eq (actx.At actxPtr) ⋆
        bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16385 - innerLen) 0) ⋆
        bytes outRecPtr aadBs ⋆ cell64 outLenPtr oldLen ⋆ Rro, by
      dsimp only [Rseal, bytes] at hmr ⊢; fperm hmr⟩

private theorem seal_unwind5_apply {hdrPtr innerBuf noncePtr iovPtr adPtr : BitVec 64}
    {P : Mem 64 → Prop} {m : Mem 64} {G : Prop}
    (hstep : ∀ mA mI mN mIn mH,
      (Eq mA ⋆ region adPtr 16) m → (Eq mI ⋆ region iovPtr 24) mA →
      (Eq mN ⋆ region noncePtr 12) mI → (Eq mIn ⋆ region innerBuf 16385) mN →
      (Eq mH ⋆ region hdrPtr 5) mIn → P mH → G)
    (hmEnd : (P ⋆ region hdrPtr 5 ⋆ region innerBuf 16385 ⋆ region noncePtr 12 ⋆
      region iovPtr 24 ⋆ region adPtr 16) m) : G := by
  obtain ⟨mA, hmA, hPA⟩ := unwind_stack
    (P := P ⋆ region hdrPtr 5 ⋆ region innerBuf 16385 ⋆ region noncePtr 12 ⋆ region iovPtr 24)
    (by fperm hmEnd)
  obtain ⟨mI, hmI, hPI⟩ := unwind_stack
    (P := P ⋆ region hdrPtr 5 ⋆ region innerBuf 16385 ⋆ region noncePtr 12) hPA
  obtain ⟨mN, hmN, hPN⟩ := unwind_stack (P := P ⋆ region hdrPtr 5 ⋆ region innerBuf 16385) hPI
  obtain ⟨mIn, hmIn, hPIn⟩ := unwind_stack (P := P ⋆ region hdrPtr 5) hPN
  obtain ⟨mH, hmH, hPH⟩ := unwind_stack (P := P) hPIn
  exact hstep mA mI mN mIn mH hmA hmI hmN hmIn hmH hPH

private theorem seal_m11_pack {innerBuf noncePtr actxPtr outRecPtr outLenPtr hdrPtr iovPtr
    adPtr : BitVec 64} {innerLen : Nat} {actx : SSL_AEAD_CTX} {outFull : List UInt8}
    {oldLen : BitVec 64} {R : Mem 64 → Prop} {m11 : Mem 64} (h16385 : innerLen ≤ 16385)
    (hm11 : (Eq ((List.replicate (12#64).toNat 0).At noncePtr) ⋆
      (Eq ((List.replicate (BitVec.ofNat 64 innerLen).toNat 0).At innerBuf) ⋆
       (Eq (actx.At actxPtr) ⋆
        (bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16385 - innerLen) 0) ⋆
         (Eq (outFull.At outRecPtr) ⋆ (cell64 outLenPtr oldLen ⋆
          (region hdrPtr 5 ⋆ (region iovPtr 24 ⋆ (region adPtr 16 ⋆ R))))))))) m11) :
    (Eq (actx.At actxPtr) ⋆ Eq (outFull.At outRecPtr) ⋆ cell64 outLenPtr oldLen ⋆ R ⋆
      region hdrPtr 5 ⋆ region innerBuf 16385 ⋆ region noncePtr 12 ⋆
      region iovPtr 24 ⋆ region adPtr 16) m11 := by
  have h1 : (BitVec.ofNat 64 innerLen).toNat = innerLen := by wnf; omega
  have h2 := bytes_append_eq innerBuf (List.replicate innerLen 0)
    (List.replicate (16385 - innerLen) 0) (by simp; omega)
  rw [List.length_replicate, ← replicate_add_eq,
    show innerLen + (16385 - innerLen) = 16385 by omega] at h2
  rw [h1, show (12#64 : BitVec 64).toNat = 12 from rfl] at hm11
  have h3 : (bytes innerBuf (List.replicate 16385 0) ⋆ bytes noncePtr (List.replicate 12 0) ⋆
      Eq (actx.At actxPtr) ⋆ Eq (outFull.At outRecPtr) ⋆ cell64 outLenPtr oldLen ⋆
      region hdrPtr 5 ⋆ region iovPtr 24 ⋆ region adPtr 16 ⋆ R) m11 := by
    rw [← h2]; dsimp only [bytes] at hm11 ⊢; fperm hm11
  framecalc using h3

private theorem seal_err_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {actxPtr ctypeAndPad ptPtr ptLen outRecPtr outLenPtr : BitVec 64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (herr :
      let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
      let padZeros : BitVec 64 := ctypeAndPad >>> 8
      ((actxPtr = 0#64 ∨ outRecPtr = 0#64 ∨ outLenPtr = 0#64 ∨ (ptPtr = 0#64 ∧ ptLen ≠ 0#64)) ∧
        Q (-80#64, ()) m) ∨
      (¬(actxPtr = 0#64 ∨ outRecPtr = 0#64 ∨ outLenPtr = 0#64 ∨ (ptPtr = 0#64 ∧ ptLen ≠ 0#64)) ∧
        ∃ (actx : SSL_AEAD_CTX) (R_actx : Mem 64 → Prop), (Eq (actx.At actxPtr) ⋆ R_actx) m ∧
        (((actx.seq = 0xffffffffffffffff#64 ∨ ctype = 0#8 ∨ actx.ctx.aead = 0#64) ∧
          Q (-80#64, ()) m) ∨
         (¬(actx.seq = 0xffffffffffffffff#64 ∨ ctype = 0#8 ∨ actx.ctx.aead = 0#64) ∧
          (16384 < ptLen.toNat ∨ 16384 - ptLen.toNat < padZeros.toNat) ∧
          Q (-22#64, ()) m)))) :
    Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_body
      (actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls_seal_record_body]
  let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
  rcases herr with ⟨h0, hQ⟩ | ⟨h0, actx, R_actx, hmActx, h1⟩
  · sym =>
      fsteps_nogrp
      all_goals ftactic =>
        first
        | (rw [neg_zext_80]; exact hQ)
        | (exfalso; rcases h0 with h | h | h | ⟨h1, h2⟩
           · exact ‹¬actxPtr = 0#64› h
           · exact ‹¬outRecPtr = 0#64› h
           · exact ‹¬outLenPtr = 0#64› h
           · have hpos : 0 < ptLen.toNat := by
               have : ptLen.toNat ≠ 0 := fun hz => h2 (BitVec.eq_of_toNat_eq hz); omega
             wnf at *; omega)
  · have hactxNe : actxPtr ≠ 0#64 := fun h => h0 (Or.inl h)
    have horNe : outRecPtr ≠ 0#64 := fun h => h0 (Or.inr (Or.inl h))
    have holNe : outLenPtr ≠ 0#64 := fun h => h0 (Or.inr (Or.inr (Or.inl h)))
    have hptOk : ¬ (ptPtr = 0#64 ∧ 0 < ptLen.toNat) := fun ⟨hp, hpos⟩ =>
      h0 (Or.inr (Or.inr (Or.inr ⟨hp, fun hz => by rw [hz] at hpos; exact Nat.lt_irrefl 0 hpos⟩)))
    rcases h1 with ⟨hseqOr, hQ⟩ | ⟨hseqOk, hovf, hQ⟩
    · sym =>
        fsteps_nogrp
        all_goals ftactic =>
          first
          | (rw [neg_zext_80]; exact hQ)
          | (exfalso; wnf at *; omega)
          | (exfalso; rcases hseqOr with h | h | h
             · exact ‹¬actx.seq = 0xffffffffffffffff#64› h
             · exact ‹¬BitVec.setWidth 32 ctype = 0#32› ((seal_zext8_32_eq_zero ctype).mpr h)
             · exact ‹¬actx.ctx.aead = 0#64› h)
    · have hseqNe : actx.seq ≠ 0xffffffffffffffff#64 := fun h => hseqOk (Or.inl h)
      have hct32Ne : BitVec.setWidth 32 (BitVec.setWidth 8 (ctypeAndPad &&& 255#64)) ≠ 0#32 :=
        fun h => hseqOk (Or.inr (Or.inl ((seal_zext8_32_eq_zero ctype).mp h)))
      have haeadNe : actx.ctx.aead ≠ 0#64 := fun h => hseqOk (Or.inr (Or.inr h))
      sym =>
        fsteps_nogrp
        all_goals ftactic =>
          first
          | (rw [neg_zext_22]; exact hQ)
          | (exfalso; wnf at *; omega)
          | (exfalso
             have h3' : 16384 < ptLen.toNat ∨
                 16384 - ptLen.toNat < (ctypeAndPad >>> 8).toNat := hovf
             simp only [bv64_sext_8_mod64, seal_max_inner_m1] at *
             have hle16 : ptLen.toNat ≤ 16384 := by omega
             simp only [seal_max_inner_m1_sub ptLen hle16] at *
             rcases h3' with h | h <;> omega)

private theorem seal_valid_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hAlias : Γ.Has "rec_buffers_alias" recBuffersAliasSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hStoreU16 : Γ.Has "bssl_store_u16_be" bsslStoreU16BeSpec)
    (hNonce : Γ.Has "rec_build_nonce" (recBuildNonceSpec ro))
    (hAead : EvpAeadDispatch ro Ψ)
    {actxPtr ctypeAndPad ptPtr ptLen outRecPtr outLenPtr : BitVec 64}
    {actx : SSL_AEAD_CTX} {R_actx : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hmActx : (Eq (actx.At actxPtr) ⋆ R_actx) m)
    (hactxNe : actxPtr ≠ 0#64) (horNe : outRecPtr ≠ 0#64) (holNe : outLenPtr ≠ 0#64)
    (hptOk : ¬ (ptPtr = 0#64 ∧ ptLen ≠ 0#64))
    (hseqNe : actx.seq ≠ 0xffffffffffffffff#64)
    (hctNe : BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64) ≠ 0#8)
    (haeadNe : actx.ctx.aead ≠ 0#64)
    (hptLe : ptLen.toNat ≤ 16384) (hpadLe : (ctypeAndPad >>> 8).toNat ≤ 16384 - ptLen.toNat)
    (hpost :
      let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
      let padZeros : BitVec 64 := ctypeAndPad >>> 8
      let totalLen := 5 + (ptLen.toNat + 1 + padZeros.toNat) + 16
      if recBuffersAlias ptPtr ptLen outRecPtr (BitVec.ofNat 64 totalLen) then Q (-80#64, ()) m
      else
        ∃ (c : Tls13Cipher) (keys : Tls13TrafficKeys) (ptBs : List UInt8) (R : Mem 64 → Prop),
          SslAeadCtxInv ro actx c keys (UInt64.ofBitVec actx.seq) ∧
          m.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro actx.ctx.aead ∧
          ptBs.length = ptLen.toNat ∧
          (Eq (actx.At actxPtr) ⋆ region outRecPtr totalLen ⋆ region outLenPtr 8 ⋆ R) m ∧
          FrameBytesReadable ro m R ptPtr ptBs ∧
          match tlsRecordSealBssl c keys (UInt64.ofBitVec actx.seq) ptBs
              (UInt8.ofBitVec ctype) padZeros.toNat with
          | .error _ => False
          | .ok sealedRec =>
            ∀ m',
              (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆ Eq (sealedRec.At outRecPtr) ⋆
                cell64 outLenPtr (BitVec.ofNat 64 totalLen) ⋆ R) m' →
              Q (1#64, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_body
      (actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls_seal_record_body]
  let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
  let padZeros : BitVec 64 := ctypeAndPad >>> 8
  have hct32Ne : BitVec.setWidth 32 (BitVec.setWidth 8 (ctypeAndPad &&& 255#64)) ≠ 0#32 :=
    fun h => hctNe ((seal_zext8_32_eq_zero ctype).mp h)
  let innerLen := ptLen.toNat + 1 + padZeros.toNat
  let cipherLen := innerLen + 16; let totalLen := 5 + cipherLen
  have hCipherBv : ptLen + 1#64 + padZeros + 16#64 = BitVec.ofNat 64 cipherLen :=
    BitVec.eq_of_toNat_eq (by wnf; omega)
  have hTotalBv : 5#64 + (ptLen + 1#64 + padZeros + 16#64) = BitVec.ofNat 64 totalLen :=
    BitVec.eq_of_toNat_eq (by wnf; omega)
  have hNotOvf2 : ¬ ((2 ^ 64 - ptLen.toNat + (2 ^ 64 - BitVec.toNat (1 : BitVec 64) +
      BitVec.toNat (16385 : BitVec 64))) % 2 ^ 64 <
      (ctypeAndPad >>> ((BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64)).toNat) := by
    rw [seal_max_inner_m1_sub ptLen hptLe, bv64_sext_8_mod64]; exact Nat.not_lt.mpr hpadLe
  have htotA : 5 + (ptLen.toNat + 1 + (ctypeAndPad >>> 8).toNat) + 16 = totalLen := by
    dsimp only [totalLen, cipherLen, innerLen, padZeros]; omega
  sym =>
    fstep; fstep; fstep; fstep
    ftactic =>
      refine FC.Head.wpRoInd_join_group (ts := []) (fun () _ => False)
        (by rintro _ ⟨⟩ _ hf; exact False.elim hf) (fun J0 _ => ?_)
      sym =>
        fstep; fstep; fstep; fstep; fstep; fstep
        ftactic =>
          refine FC.Head.wpRoInd_join_group (ts := []) (fun () ml => m = ml) ?_
            (fun J0b hJ0b => by
              sym => fsteps_nogrp; all_goals ftactic =>
                first | exact rfl | (exfalso; exact hptOk ⟨by assumption, fun hz => by
                  rw [hz] at hc; exact absurd hc (by decide)⟩))
          rintro _ ⟨⟩ ml rfl
          sym =>
            fsteps_nogrp; fcall! hAlias; fstep; fstep
            · fsteps_nogrp; ftactic =>
                have hAlT : recBuffersAlias ptPtr ptLen outRecPtr
                    (BitVec.ofNat 64 (5 + (ptLen.toNat + 1 + (ctypeAndPad >>> 8).toNat) + 16)) =
                    true := by
                  rw [htotA, ← hTotalBv]; simp only [bv64_sext_8_mod64] at hc
                  cases ha : recBuffersAlias ptPtr ptLen outRecPtr
                      (5#64 + (ptLen + 1#64 + padZeros + 16#64)) <;>
                    first | rfl | (dsimp only [padZeros] at ha; simp [ha] at hc)
                dsimp only at hpost; rw [ite_eq_left hAlT] at hpost
                rw [neg_zext_80]; exact hpost
            · ftactic =>
                have hAlF : recBuffersAlias ptPtr ptLen outRecPtr
                    (BitVec.ofNat 64 (5 + (ptLen.toNat + 1 + (ctypeAndPad >>> 8).toNat) + 16)) =
                    false := by
                  rw [htotA, ← hTotalBv]; simp only [bv64_sext_8_mod64] at hc
                  cases ha : recBuffersAlias ptPtr ptLen outRecPtr
                      (5#64 + (ptLen + 1#64 + padZeros + 16#64)) <;>
                    first | rfl | (dsimp only [padZeros] at ha; simp [ha] at hc)
                dsimp only at hpost; rw [ite_eq_right (by rw [hAlF]; decide)] at hpost
                rcases hpost with ⟨c, keys, ptBs, R, hInv, hdisj, _, hptL, hmReg, hRdPt, hSealSpec⟩
                rw [seal_hSealOk c keys actx ptBs ctypeAndPad ptLen hseqNe hctNe hptL hptLe hpadLe]
                  at hSealSpec
                obtain ⟨pAead, aeadV, R_ro, hpAddr, _, hroV, _, hSealvInd, _⟩ :=
                  evpAeadDispatch_lookup hAead c
                have hroAead : (Eq (aeadV.At actx.ctx.aead) ⋆ R_ro) ro.mem :=
                  Option.some.inj (hInv.2.2.1.symm.trans hpAddr) ▸ hroV
                have hFixedEq : c0ArrToByteList actx.fixed_nonce = keys.iv :=
                  hInv.2.2.2.2.2.2.2.2.2.2.2.2.2
                obtain ⟨outOld, oldLen, houtL, hmFull⟩ := seal_unpack_out_regions hmReg
                let Rro : Mem 64 → Prop := withRoDisj R ro.mem
                have hmFullR := sep_carry_ro_disj_w hdisj hmFull
                have hdBase := seal_hdBase hdisj hmFull; clear hmActx hmReg hmFull
                refine FC.Head.head_wpRoInd_stackalloc hmFullR
                  ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
                intro hdrPtr segHdr _ hHdrL hdHdr m1 hm1 doneHdr hdoneHdr
                obtain ⟨b0, b1, b2, b3, b4, rfl⟩ := seal_list_len5_eq hHdrL
                let aadBs := Tls13.tls13RecordAad cipherLen
                have haadL : aadBs.length = 5 := Tls13.tls13RecordAad_length cipherLen
                have hCl16 : (BitVec.setWidth 16 (ptLen + (1 : BitVec 64) +
                    (ctypeAndPad >>> 8) + (16 : BitVec 64))).toNat = cipherLen := by
                  change (BitVec.setWidth 16 (ptLen + 1#64 + padZeros + 16#64)).toNat = cipherLen
                  rw [hCipherBv]; wnf; omega
                have h5le : 5 ≤ outOld.length := by omega
                sym =>
                  fsteps_nogrp; fcall! hStoreU16
                  ftactic =>
                    have ⟨hhdr3, hdrop5⟩ := seal_hdr5_stores_eq b0 b1 b2 b3 b4
                    have hEnc : encodeU16BE (BitVec.setWidth 16
                        (ptLen + (1 : BitVec 64) + ctypeAndPad >>>
                          ((BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64) +
                          (16 : BitVec 64))).toNat = CbsCbb.encodeU16BE cipherLen := by
                      rw [bv64_sext_8_mod64, hCl16, ← seal_encodeU16BE_eq]
                    fold_pk at hm; fold_pk at hm; fold_pk at hm; fold_pk at hm; fold_pk at hm
                    rw [seal_sext3_toNat, hEnc, hhdr3, hdrop5, bytes_nil_eq_emp] at hm
                    have hcomb := bytes_append_eq hdrPtr [23, 3, 3] (CbsCbb.encodeU16BE cipherLen)
                      (by simp [CbsCbb.encodeU16BE])
                    have hmHdr := repack_mem (Eq (actx.At actxPtr) ⋆ bytes outRecPtr outOld ⋆
                        cell64 outLenPtr oldLen ⋆ Rro ⋆ bytes hdrPtr aadBs) hm
                      fun hm => by
                        dsimp only [aadBs, Tls13.tls13RecordAad, Rro]; rw [← hcomb]; framecalc
                    clear hm hhdr3 hdrop5 hEnc hcomb
                  fsteps_nogrp; ftactic =>
                    have ⟨hmHdrReg, hRdHdr, hPostHdr⟩ := seal_hdr_copy_pack (ro := ro) haadL h5le
                      (by omega) hmHdr
                    refine aead_wpRoInd_call_m hMemcpy (Or.inr (Or.inr ⟨aadBs, _, haadL,
                      (by dsimp only [Arg.val]; rw [show (5 : BitVec 64).toNat = 5 from rfl]
                          exact hmHdrReg),
                      (by dsimp only [Arg.val]
                          rw [show hdrPtr + BitVec.signExtend 64 (0 : BitVec 32) = hdrPtr
                            from by simp]
                          exact hRdHdr),
                      fun m1b hm1b => ?_⟩))
                    let outPostHdr := aadBs ++ outOld.drop 5
                    have houtPostHdrL : outPostHdr.length = totalLen := by
                      dsimp only [outPostHdr, totalLen, cipherLen, innerLen, padZeros]
                      simp [haadL, houtL]; omega
                    have hmPostHdr := hPostHdr m1b hm1b
                    clear hm1b hmHdr hmHdrReg hRdHdr hPostHdr
                    refine FC.Head.head_wpRoInd_stackalloc hmPostHdr
                      ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
                    intro innerBuf segIn _ hInL hdIn m2 hm2 doneIn hdoneIn
                    refine wpRoInd_zero_init_loop (by decide) hInL (by framecalc) ?_
                    intro m3 hm3
                    let innerPacked := Tls13.tls13PackInnerPlaintext ptBs
                      (UInt8.ofBitVec ctype) padZeros.toNat
                    have hpackL : innerPacked.length = innerLen := by
                      dsimp only [innerPacked, innerLen]
                      rw [Tls13.tls13PackInnerPlaintext_length, hptL]
                    have h16385 : innerLen ≤ 16385 := by dsimp only [innerLen, padZeros]; omega
                    have hm3Clean : (bytes innerBuf (List.replicate 16385 0) ⋆
                        Eq (actx.At actxPtr) ⋆ bytes outRecPtr outPostHdr ⋆
                        cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro) m3 := by
                      dsimp only [Rro] at hm3 ⊢; framecalc
                    have hdM3 := seal_hdM3 hInL (by rw [houtL, houtPostHdrL]; exact htotA) hdIn
                      (inter_ro_bytes_same_len (by simp [haadL]) hdHdr) hdBase hm3Clean
                    clear hm3 hmFullR hm1 hmPostHdr hm2
                    refine FC.Head.wpRoInd_join_group (ts := []) (fun () m4 =>
                        (bytes innerBuf (ptBs ++ List.replicate (16385 - ptLen.toNat) 0) ⋆
                          Eq (actx.At actxPtr) ⋆ bytes outRecPtr outPostHdr ⋆
                          cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro) m4) ?_ ?_
                    · rintro _ ⟨⟩ m4 hm4
                      have hstCt := bytes_store_u8 (p := innerBuf) (addr := innerBuf + ptLen)
                        (k := ptLen.toNat) ctype (by simp [hptL]; omega) (by simp [hptL]; omega)
                        (by simp [BitVec.ofNat_toNat])
                        (by fperm hm4 :
                          (bytes innerBuf (ptBs ++ List.replicate (16385 - ptLen.toNat) 0) ⋆
                           (Eq (actx.At actxPtr) ⋆ bytes outRecPtr outPostHdr ⋆
                            cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro)) m4)
                      have hm4' : (bytes innerBuf (ptBs ++ [UInt8.ofBitVec ctype] ++
                          List.replicate (16385 - (ptLen.toNat + 1)) 0) ⋆ Eq (actx.At actxPtr) ⋆
                          bytes outRecPtr outPostHdr ⋆ cell64 outLenPtr oldLen ⋆
                          bytes hdrPtr aadBs ⋆ Rro) (storeMem m4 i8 (innerBuf + ptLen) ctype) := by
                        have h2 := hstCt.2; rw [seal_ct_byte_eq hptL hptLe] at h2; fperm h2
                      refine FC.Head.head_wpRoInd_let ?_
                      dsimp only [Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, i64]
                      refine FC.Head.head_wpRoInd_store_of _ _ _ _ _ _ _ _ _ _ hstCt.1 ?_
                      clear hm4 hstCt
                      refine FC.Head.wpRoInd_join_group (ts := []) (fun () m5 =>
                          (bytes innerBuf (innerPacked ++ List.replicate (16385 - innerLen) 0) ⋆
                            Eq (actx.At actxPtr) ⋆ bytes outRecPtr outPostHdr ⋆
                            cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro) m5) ?_ ?_
                      · rintro _ ⟨⟩ m5 hm5
                        refine FC.Head.head_wpRoInd_stackalloc hm5
                          ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
                        intro noncePtr segN _ hNL hdN m6 hm6 doneN hdoneN
                        let nonceBs := Tls13.tls13RecordNonce keys.iv (UInt64.ofBitVec actx.seq)
                        have hnonceL : nonceBs.length = 12 :=
                          Tls13.tls13RecordNonce_length _ _ hInv.2.1
                        sym =>
                          fsteps_nogrp; ftactic =>
                            let R_n : Mem 64 → Prop :=
                              bytes innerBuf (innerPacked ++ List.replicate (16385 - innerLen) 0) ⋆
                              Eq (actx.At actxPtr) ⋆ bytes outRecPtr outPostHdr ⋆
                              cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro
                            have hRdFixed : ∀ m0, FrameBytesReadable ro m0 R_n (actxPtr + 592#64)
                                keys.iv := fun _ =>
                              Or.inl fun mr hmr => seal_fixed_nonce_readable hFixedEq
                                (F := bytes innerBuf
                                    (innerPacked ++ List.replicate (16385 - innerLen) 0) ⋆
                                  bytes outRecPtr outPostHdr ⋆ cell64 outLenPtr oldLen ⋆
                                  bytes hdrPtr aadBs ⋆ Rro)
                                (by dsimp only [R_n] at hmr; fperm hmr)
                            refine aead_wpRoInd_call_m hNonce ⟨keys.iv, R_n, hInv.2.1,
                              Or.inr ⟨by dsimp only [Arg.val, R_n]
                                         rw [show noncePtr + BitVec.signExtend 64 (0 : BitVec 32) =
                                           noncePtr from by simp]
                                         framecalc,
                                      by dsimp only [Arg.val]
                                         rw [show actxPtr + 592 +
                                           BitVec.signExtend 64 (0 : BitVec 32) =
                                           actxPtr + 592#64 from by simp]
                                         exact hRdFixed _⟩,
                              fun m6' hm6' => ?_⟩
                            dsimp only [Arg.val, R_n] at hm6'
                            rw [show noncePtr + BitVec.signExtend 64 (0 : BitVec 32) = noncePtr
                              from by simp] at hm6'
                            have hm6Clean : (bytes noncePtr nonceBs ⋆
                                bytes innerBuf
                                  (innerPacked ++ List.replicate (16385 - innerLen) 0) ⋆
                                Eq (actx.At actxPtr) ⋆ bytes outRecPtr outPostHdr ⋆
                                cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro) m6' := by
                              dsimp only [bytes] at hm6' ⊢; fperm hm6'
                            clear hm6 hm6'
                            refine FC.Head.head_wpRoInd_stackalloc hm6Clean
                              ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                            intro iovPtr segIov _ hIovL hdIov m7 hm7 doneIov hdoneIov
                            have hm7Rec : (Eq ((CRYPTO_IOVEC.fromBytes segIov).At iovPtr) ⋆
                                bytes noncePtr nonceBs ⋆
                                bytes innerBuf
                                  (innerPacked ++ List.replicate (16385 - innerLen) 0) ⋆
                                Eq (actx.At actxPtr) ⋆ bytes outRecPtr outPostHdr ⋆
                                cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro) m7 := by
                              dsimp only [CRYPTO_IOVEC.At]
                              rw [CRYPTO_IOVEC.toBytes_fromBytes segIov hIovL]; framecalc
                            clear hm7
                            sym =>
                              fstep; fstep; fstep; fstep; fstep; fstep; fstep
                              fstep; fstep; fstep; fstep; fstep; fstep; fstep
                              ftactic =>
                                let iovV : CRYPTO_IOVEC :=
                                  ⟨outRecPtr + 5#64, innerBuf, ptLen + 1#64 + padZeros⟩
                                refine FC.Head.head_wpRoInd_stackalloc
                                  (H := Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
                                    bytes innerBuf (innerPacked ++
                                      List.replicate (16385 - innerLen) 0) ⋆
                                    Eq (actx.At actxPtr) ⋆ bytes outRecPtr outPostHdr ⋆
                                    cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro)
                                  ?_ ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                                · simp only [bv64_sext_8_mod64, BitVec.add_zero] at *; framecalc
                                intro adPtr segAd _ hAdL hdAd m8 hm8 doneAd hdoneAd
                                have hm8Rec : (Eq ((CRYPTO_IVEC.fromBytes segAd).At adPtr) ⋆
                                    Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
                                    bytes innerBuf innerPacked ⋆
                                    bytes (innerBuf + BitVec.ofNat 64 innerLen)
                                      (List.replicate (16385 - innerLen) 0) ⋆
                                    Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆
                                    bytes (outRecPtr + 5#64) (outOld.drop 5) ⋆
                                    cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro) m8 := by
                                  have hIS := bytes_append_eq innerBuf innerPacked
                                    (List.replicate (16385 - innerLen) 0) (by simp [hpackL]; omega)
                                  have hOS := bytes_append_eq outRecPtr aadBs (outOld.drop 5)
                                    (by simp [haadL, houtL]; omega)
                                  rw [hpackL] at hIS; rw [haadL] at hOS
                                  dsimp only [CRYPTO_IVEC.At]
                                  rw [CRYPTO_IVEC.toBytes_fromBytes segAd hAdL]
                                  rw [← hIS, ← hOS] at hm8; framecalc
                                have hdM8 := seal_hdM8 hAdL hIovL hNL hnonceL hInL hpackL h16385
                                  (by rw [houtL, houtPostHdrL]; exact htotA) hdAd hdIov hdN hdIn
                                  (inter_ro_bytes_same_len (by simp [haadL]) hdHdr) hdBase hm8
                                clear hm8 hm3Clean hm4' hm5 hm6Clean hm7Rec
                                sym =>
                                  fsteps_nogrp; ftactic =>
                                    rename_i m8' hm8' _
                                    let adV : CRYPTO_IVEC := { «in» := hdrPtr, len := 5#64 }
                                    have hm8Ad : (Eq (adV.At adPtr) ⋆ Eq (iovV.At iovPtr) ⋆
                                        bytes noncePtr nonceBs ⋆ bytes innerBuf innerPacked ⋆
                                        bytes (innerBuf + BitVec.ofNat 64 innerLen)
                                          (List.replicate (16385 - innerLen) 0) ⋆
                                        Eq (actx.At actxPtr) ⋆ bytes outRecPtr aadBs ⋆
                                        bytes (outRecPtr + 5#64) (outOld.drop 5) ⋆
                                        cell64 outLenPtr oldLen ⋆
                                        bytes hdrPtr aadBs ⋆ Rro) m8' := by
                                      dsimp only [adV]; simp only [BitVec.add_zero] at *; framecalc
                                    have ⟨hm8Seal, hAliasOk, hIovRd, hAdRd, hKeyRd, hNRd⟩ :=
                                      seal_pre_aead_pack hInv hpackL
                                        (by dsimp only [padZeros]; omega) h16385 hm8Ad
                                    have hinBvLen : (ptLen + 1#64 + padZeros).toNat = innerLen := by
                                      dsimp only [innerLen, padZeros]; wnf; omega
                                    refine FC.Head.head_wpRoInd_callInd rfl
                                      (vs := (actxPtr + 24#64, iovPtr, 1#64, noncePtr, adPtr,
                                        1#64, ()))
                                      (by simp [vals, Arg.val, BitVec.add_zero]) ?_
                                    refine hSealvInd (actxPtr + 24#64) iovPtr noncePtr adPtr
                                      (outRecPtr + 5#64) innerBuf (ptLen + 1#64 + padZeros) hdrPtr
                                      5#64 keys.key nonceBs aadBs innerPacked _ _ _ _ hInv.1
                                      hnonceL haadL (by rw [hpackL, hinBvLen])
                                      (by rw [haadL]; decide) (by rw [hpackL]; omega) hAliasOk
                                      hm8Seal hIovRd hAdRd hKeyRd hNRd fun m9 hm9 => ?_
                                    let ctTag := Tls13.tls13AeadSeal c keys.key nonceBs aadBs
                                      innerPacked
                                    have hctTagL : ctTag.length = innerLen + 16 := by
                                      dsimp only [ctTag]; rw [Tls13.tls13AeadSeal_length, hpackL]
                                    have hm9Post := seal_post_aead_pack haadL hctTagL hpackL
                                      hnonceL h16385 hm9
                                    clear hm9 hm8Ad hm8Seal hm8Rec
                                    refine FC.Head.head_wpRoInd_let ?_
                                    dsimp only [Op.wp, OpCode.wp, op1, vals, Arg.val, lift1,
                                      i32, i64]
                                    refine FC.Head.head_wpRoInd_let ?_
                                    dsimp only [Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, i64]
                                    refine FC.Head.head_wpRoInd_call
                                      (vs := (innerBuf, BitVec.ofNat 64 innerLen, ()))
                                      (by
                                        simp only [vals, Arg.val,
                                          show (0 : BitVec 32) = 0#32 from rfl,
                                          bv64_signExtend_zero, BitVec.add_zero, bv64_sext_8_mod64]
                                        exact Prod.ext rfl (Prod.ext (BitVec.eq_of_toNat_eq (by
                                          dsimp only [innerLen, padZeros]; wnf; omega)) rfl))
                                      (hMemzero (innerBuf, BitVec.ofNat 64 innerLen, ()) _ _ _
                                        ⟨_, by rw [show (BitVec.ofNat 64 innerLen).toNat = innerLen
                                                 by wnf; omega]; exact hm9Post,
                                         fun m10 hm10 => ?_⟩)
                                    refine FC.Head.head_wpRoInd_let ?_
                                    dsimp only [Op.wp, OpCode.wp, op1, vals, Arg.val, lift1,
                                      i32, i64]
                                    refine FC.Head.head_wpRoInd_let ?_
                                    dsimp only [Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, i64]
                                    refine FC.Head.head_wpRoInd_call
                                      (vs := (noncePtr, 12#64, ()))
                                      (by simp [vals, Arg.val, BitVec.add_zero])
                                      (hMemzero (noncePtr, 12#64, ()) _ _ _
                                        ⟨_, by rw [show (12#64 : BitVec 64).toNat = 12 from rfl]
                                               fperm hm10,
                                         fun m11 hm11 => ?_⟩)
                                    have hm11' := seal_m11_pack h16385 hm11
                                    clear hm10 hm11 hm9Post
                                    sym =>
                                      fsteps_nogrp; ftactic =>
                                        have hOutOk : aadBs ++ ctTag =
                                            Tls13.tls13RecordSeal c keys (UInt64.ofBitVec actx.seq)
                                              ptBs (UInt8.ofBitVec ctype) padZeros.toNat := by
                                          dsimp only [Tls13.tls13RecordSeal, ctTag, nonceBs]
                                          exact congrArg (fun a => a ++
                                            Tls13.tls13AeadSeal c keys.key
                                              (Tls13.tls13RecordNonce keys.iv
                                                (UInt64.ofBitVec actx.seq))
                                              a innerPacked)
                                            (by dsimp only [aadBs, cipherLen]; rw [hpackL])
                                        refine seal_unwind5_apply (P :=
                                          Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆
                                          Eq ((aadBs ++ ctTag).At outRecPtr) ⋆
                                          cell64 outLenPtr (BitVec.ofNat 64 totalLen) ⋆ R)
                                          (fun mA mI mN mIn mH hmA hmI hmN hmIn hmH hPH =>
                                            ⟨mA, hmA, hdoneIov (1#64, ()) _ ⟨mI, hmI,
                                              hdoneN (1#64, ()) _ ⟨mN, hmN,
                                                hdoneIn (1#64, ()) _ ⟨mIn, hmIn,
                                                  hdoneHdr (1#64, ()) _ ⟨mH, hmH,
                                                    hSealSpec mH (hOutOk ▸ hPH)⟩⟩⟩⟩⟩) ?_
                                        rw [← hTotalBv]
                                        change ((Eq ((actx.set_seq (actx.seq + 1#64)).At
                                            actxPtr) ⋆ Eq ((aadBs ++ ctTag).At outRecPtr) ⋆
                                          cell64 outLenPtr
                                            (5 + (ptLen + 1 + ctypeAndPad >>> 8 + 16)) ⋆ R) ⋆
                                          region hdrPtr 5 ⋆ region innerBuf 16385 ⋆
                                          region noncePtr 12 ⋆ region iovPtr 24 ⋆
                                          region adPtr 16) _
                                        rw [← bv64_sext_8_mod64]; framecalc
                      · intro Jp hJp
                        refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
                          (fun _ => ?_) (fun hc => ?_))
                        · refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let ?_)
                          refine FC.Head.head_wpRoInd_call (hint := .auto)
                            (vs := (innerBuf + BitVec.ofNat 64 (ptLen.toNat + 1), padZeros, ()))
                            (by
                              simp only [vals, Arg.val, lift2, bv64_sext_8_mod64]
                              exact Prod.ext (congrArg (innerBuf + ·)
                                (BitVec.eq_of_toNat_eq (by wnf; omega))) rfl)
                            (hMemzero (innerBuf + BitVec.ofNat 64 (ptLen.toNat + 1), padZeros, ())
                              _ _ _ ?_)
                          have ⟨hJpIn, hJpOut⟩ := seal_jp_pack hptL hptLe hpadLe
                            (by fperm hm4' :
                              (bytes innerBuf (ptBs ++ [UInt8.ofBitVec ctype] ++
                                List.replicate (16385 - (ptLen.toNat + 1)) 0) ⋆
                               (Eq (actx.At actxPtr) ⋆ bytes outRecPtr outPostHdr ⋆
                                cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro))
                                (storeMem m4 i8 (innerBuf + ptLen) ctype))
                          exact ⟨_, hJpIn, fun m' hm' => hJp () m' (by have h := hJpOut m' hm'
                                                                       fperm h)⟩
                        · dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits] at hc
                          simp only [bv64_sext_8_mod64] at hc
                          have hpad0 : padZeros.toNat = 0 := seal_ult_zero_false hc
                          have hpadEq : ptBs ++ [UInt8.ofBitVec ctype] ++
                              List.replicate (16385 - (ptLen.toNat + 1)) 0 =
                              innerPacked ++ List.replicate (16385 - innerLen) 0 := by
                            dsimp only [innerPacked, Tls13.tls13PackInnerPlaintext, innerLen]
                            rw [hpad0, Nat.add_zero]
                            simp only [List.replicate_zero, List.append_nil]
                          apply hJp; rw [← hpadEq]; exact hm4'
                    · intro Jc hJc
                      refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
                        (fun _ => ?_) (fun hc => ?_))
                      · refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let ?_)
                        refine FC.Head.head_wpRoInd_call (hint := .auto)
                          (vs := (innerBuf, ptPtr, ptLen, ()))
                          (by simp [vals, Arg.val, lift2, BitVec.add_zero])
                          (hMemcpy (innerBuf, ptPtr, ptLen, ()) _ _ _ ?_)
                        have ⟨hJcIn, hJcOut⟩ := seal_jc_pack hptL hptLe
                          (by fperm hm3Clean :
                            (bytes innerBuf (List.replicate 16385 0) ⋆
                             (Eq (actx.At actxPtr) ⋆ bytes outRecPtr outPostHdr ⋆
                              cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro)) m3)
                        let Pcp := bytes (innerBuf + BitVec.ofNat 64 ptLen.toNat)
                            (List.replicate (16385 - ptLen.toNat) 0) ⋆
                          Eq (actx.At actxPtr) ⋆ bytes outRecPtr outPostHdr ⋆
                          cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs
                        exact Or.inr (Or.inr ⟨ptBs, Pcp ⋆ Rro, hptL,
                          by dsimp only [Pcp]; fperm hJcIn,
                          seal_pt_readable_lift hdM3 hRdPt,
                          fun m' hm' => hJc () m' (by
                            have h := hJcOut m' (by dsimp only [Pcp] at hm'; fperm hm')
                            fperm h)⟩)
                      · dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits] at hc
                        have hpt0 : ptLen.toNat = 0 := seal_ult_zero_false hc
                        have hptNil : ptBs = [] := List.eq_nil_of_length_eq_zero (by omega)
                        apply hJc; rw [show ptBs ++ List.replicate (16385 - ptLen.toNat) 0 =
                          List.replicate 16385 0 by
                            rw [hptNil, hpt0, Nat.sub_zero, List.nil_append]]; exact hm3Clean

/-- Deterministic WP proof for `bssl_tls_seal_record(actx, ctype_and_pad, pt, pt_len, out_rec,
out_len)` against `bsslTlsSealRecordSpec ro`: enforces `actx == nullptr` and pointer guards first,
handles all `-80` / `-22` errors and aliasing, and deterministically returns `1#64` on valid
`SslAeadCtxInv` inputs with zero spurious `-80` branch. -/
public theorem bssl_tls_seal_record_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hAlias : Γ.Has "rec_buffers_alias" recBuffersAliasSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hStoreU16 : Γ.Has "bssl_store_u16_be" bsslStoreU16BeSpec)
    (hNonce : Γ.Has "rec_build_nonce" (recBuildNonceSpec ro))
    (hAead : EvpAeadDispatch ro Ψ) :
    ∀ xs m Q X, bsslTlsSealRecordSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_body xs m Q X := by
  rintro ⟨actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outLenPtr, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslTlsSealRecordSpec] at hspec
  let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
  let padZeros : BitVec 64 := ctypeAndPad >>> 8
  by_cases h0 : actxPtr = 0#64 ∨ outRecPtr = 0#64 ∨ outLenPtr = 0#64 ∨
      (ptPtr = 0#64 ∧ ptLen ≠ 0#64)
  · rw [ite_eq_left h0] at hspec
    exact seal_err_wp ro Γ Ψ (Or.inl ⟨h0, hspec⟩)
  · rw [ite_eq_right h0] at hspec
    rcases hspec with ⟨actx, R_actx, hmActx, hspec⟩
    by_cases h1 : actx.seq = 0xffffffffffffffff#64 ∨ ctype = 0#8 ∨ actx.ctx.aead = 0#64
    · rw [ite_eq_left h1] at hspec
      exact seal_err_wp ro Γ Ψ (Or.inr ⟨h0, actx, R_actx, hmActx, Or.inl ⟨h1, hspec⟩⟩)
    · rw [ite_eq_right h1] at hspec
      by_cases h2 : 16384 < ptLen.toNat ∨ 16384 - ptLen.toNat < padZeros.toNat
      · rw [ite_eq_left h2] at hspec
        exact seal_err_wp ro Γ Ψ (Or.inr ⟨h0, actx, R_actx, hmActx, Or.inr ⟨h1, h2, hspec⟩⟩)
      · rw [ite_eq_right h2] at hspec
        exact seal_valid_wp ro Γ Ψ hAlias hMemcpy hMemzero hStoreU16 hNonce hAead hmActx
          (fun h => h0 (Or.inl h)) (fun h => h0 (Or.inr (Or.inl h)))
          (fun h => h0 (Or.inr (Or.inr (Or.inl h)))) (fun h => h0 (Or.inr (Or.inr (Or.inr h))))
          (fun h => h1 (Or.inl h)) (fun h => h1 (Or.inr (Or.inl h)))
          (fun h => h1 (Or.inr (Or.inr h)))
          (by omega) (by dsimp only [padZeros] at h2; omega) hspec

/-- Concrete non-vacuous witnesses for `bssl_tls_seal_record`: valid AES-128-GCM seal matching
`Spec.tlsRecordSealBssl`, null-`actx` guard (`-80`), sequence overflow (`-80`), and overflow
(`-22`). -/
public theorem bssl_tls_seal_record_nonvacuous :
    let keys : Tls13TrafficKeys := ⟨List.replicate 16 0x11, List.replicate 12 0x22⟩
    let sealed := Tls13.tls13RecordSeal .aes128GcmSha256 keys 0 [0x41, 0x42] 0x17 0
    tlsRecordSealBssl .aes128GcmSha256 keys 0 [0x41, 0x42] 0x17 0 = .ok sealed ∧
    sealed.length = 5 + (2 + 1 + 0) + 16 ∧
    tlsRecordSealBssl .aes128GcmSha256 keys (UInt64.ofNat (2 ^ 64 - 1)) [0x41] 0x17 0 =
      .error sslAdInternalError ∧
    tlsRecordSealBssl .aes128GcmSha256 keys 0 [0x41] 0x17 16384 =
      .error sslAdRecordOverflow ∧
    (∀ ro Γ Ψ,
      Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_body
        (0#64, 0x17#64, 0#64, 0#64, 0x2000#64, 0x3000#64, ()) ∅
        (fun r m' => r = (-80#64, ()) ∧ m' = ∅) (fun _ _ _ _ => False)) ∧
    (∀ ro Γ Ψ,
      let actx : SSL_AEAD_CTX := (zeroSslAeadCtx 0#56).set_seq 0xffffffffffffffff#64
      Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_body
        (0x1000#64, 0x17#64, 0#64, 0#64, 0x2000#64, 0x3000#64, ()) (actx.At 0x1000#64)
        (fun r m' => r = (-80#64, ()) ∧ m' = actx.At 0x1000#64) (fun _ _ _ _ => False)) := by
  refine ⟨rfl, by simp [Tls13.tls13RecordSeal, Tls13.tls13RecordAad, CbsCbb.encodeU16BE,
    Tls13.tls13AeadSeal_length, Tls13.tls13PackInnerPlaintext_length], rfl, rfl, ?_, ?_⟩
  · intro ro Γ Ψ
    exact seal_err_wp ro Γ Ψ (Or.inl ⟨Or.inl rfl, ⟨rfl, rfl⟩⟩)
  · intro ro Γ Ψ
    let actx : SSL_AEAD_CTX := (zeroSslAeadCtx 0#56).set_seq 0xffffffffffffffff#64
    have hm : (Eq (actx.At 0x1000#64) ⋆ emp) (actx.At 0x1000#64) := by rw [sep_emp]
    exact seal_err_wp ro Γ Ψ (Or.inr ⟨by decide, actx, emp, hm, Or.inl ⟨Or.inl rfl, ⟨rfl, rfl⟩⟩⟩)

#assert_std3 bssl_tls_seal_record_wp
#assert_std3 bssl_tls_seal_record_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord
