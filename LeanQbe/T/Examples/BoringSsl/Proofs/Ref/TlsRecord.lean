/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.TlsRecord
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Crypto.Tls13.Spec
meta import LeanQbe.T.Examples.BoringSsl.Ref.Base
meta import LeanQbe.T.Examples.BoringSsl.Spec.Ref.TlsRecord

/-!
# Pure Soundness Proofs & KATs for `Spec.Ref.TlsRecord` (`Proofs.Ref.TlsRecord`)

Extracted zero-axiom (`<= std3`, `0` sorry, `0` `public section`) alert-precedence,
branchless-unpad equivalence, seal-then-open roundtrip, and all-zero `DECRYPT_ERROR = 51`
theorems plus `#guard` RFC 8448 record checks for `BoringSsl.Spec.Ref.TlsRecord`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec

open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref

/-- `tls_record.cc` short-circuit overflow (`RECORD_OVERFLOW=22`) and `seq=2^64-1`
(`INTERNAL_ERROR=80`) rejection theorems (symbolic over any keys/cipher). -/
public theorem kat_bssl_record_seal_max_seq (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (content : List UInt8) (ctype : UInt8) (padZeros : Nat) :
    tlsRecordSealBssl c keys (UInt64.ofNat (2 ^ 64 - 1)) content ctype padZeros =
      .error sslAdInternalError := by
  simp [tlsRecordSealBssl]

public theorem kat_bssl_record_seal_overflow (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seq : UInt64) (hseq : seq ≠ 0xffffffffffffffff)
    (content : List UInt8) (ctype : UInt8) (hct : ctype ≠ 0) (padZeros : Nat)
    (hlen : content.length + 1 + padZeros > tls13MaxInnerPlainLen) :
    tlsRecordSealBssl c keys seq content ctype padZeros =
      .error sslAdRecordOverflow := by
  simp [tlsRecordSealBssl, hseq, hct, hlen]

public theorem tls13UnpadScanBssl_eq_unpad (inner : List UInt8) :
    tls13UnpadScanBssl inner = tls13UnpadInnerPlaintext inner :=
  tls13UnpadScanCT_eq_unpad inner

public theorem tlsRecordOpenBssl_short_decode_error (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seq : UInt64) (recBytes : List UInt8) (h : recBytes.length < 5) :
    tlsRecordOpenBssl c keys seq recBytes = .err sslAdDecodeError := by
  rcases recBytes with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp at h; omega

public theorem tlsRecordOpenBssl_bad_outer_type (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seq : UInt64) (b0 b1 b2 b3 b4 : UInt8) (rest : List UInt8)
    (hb0 : b0 ≠ ssl3RtApplicationData) :
    tlsRecordOpenBssl c keys seq (b0 :: b1 :: b2 :: b3 :: b4 :: rest) =
      .err sslAdUnexpectedMessage := by
  simp [tlsRecordOpenBssl, hb0]

public theorem tlsRecordOpenBssl_bad_version (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seq : UInt64) (b1 b2 b3 b4 : UInt8) (rest : List UInt8)
    (hver : b1 ≠ 0x03 ∨ b2 ≠ 0x03) :
    tlsRecordOpenBssl c keys seq (ssl3RtApplicationData :: b1 :: b2 :: b3 :: b4 :: rest) =
      .err sslAdProtocolVersion := by
  rcases hver with h1 | h2
  · simp [tlsRecordOpenBssl, h1]
  · simp [tlsRecordOpenBssl, h2]

public theorem tlsRecordOpenBssl_wire_overflow (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seq : UInt64) (b3 b4 : UInt8) (rest : List UInt8)
    (hmatch : rest.length = b3.toNat * 256 + b4.toNat)
    (hovf : b3.toNat * 256 + b4.toNat > tls13MaxWireCipherLen) :
    tlsRecordOpenBssl c keys seq (ssl3RtApplicationData :: 0x03 :: 0x03 :: b3 :: b4 :: rest) =
      .err sslAdRecordOverflow := by
  simp [tlsRecordOpenBssl, hmatch, hovf]

private theorem tlsRecordAad_header_bytes (encLen : Nat) (hlt : encLen < 65536) :
    let b3 := UInt8.ofNat ((encLen / 256) % 256)
    let b4 := UInt8.ofNat (encLen % 256)
    tls13RecordAad encLen = [ssl3RtApplicationData, 0x03, 0x03, b3, b4] ∧
    b3.toNat * 256 + b4.toNat = encLen := by
  refine ⟨rfl, ?_⟩
  simp only [UInt8.toNat_ofNat', Nat.mod_mod]
  omega

/-- Full symbolic seal-then-open roundtrip for `tlsRecordSealBssl` / `tlsRecordOpenBssl`
across all 3 TLS 1.3 cipher suites. -/
public theorem tlsRecordOpenBssl_seal_roundtrip (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seq : UInt64) (hseq : seq ≠ UInt64.ofNat (2 ^ 64 - 1))
    (content : List UInt8) (ctype : UInt8) (padZeros : Nat)
    (hct0 : ctype ≠ 0) (hctCcs : ctype ≠ ssl3RtChangeCipherSpec)
    (hnonEmpty : (ctype = ssl3RtAlert ∨ ctype = ssl3RtHandshake) → content ≠ [])
    (hlen : content.length + 1 + padZeros ≤ tls13MaxInnerPlainLen)
    (recBytes : List UInt8)
    (hseal : tlsRecordSealBssl c keys seq content ctype padZeros = .ok recBytes) :
    tlsRecordOpenBssl c keys seq recBytes = .ok content ctype := by
  have hnotovf : ¬ (content.length + 1 + padZeros > tls13MaxInnerPlainLen) := by omega
  simp only [tlsRecordSealBssl, show (seq == UInt64.ofNat (2 ^ 64 - 1)) = false from
    beq_false_of_ne hseq, show (ctype == 0) = false from beq_false_of_ne hct0,
    hnotovf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hseal
  subst hseal
  let inner := tls13PackInnerPlaintext content ctype padZeros
  have hinnerLen : inner.length = content.length + 1 + padZeros :=
    tls13PackInnerPlaintext_length content ctype padZeros
  let encLen := inner.length + 16
  have hencLt : encLen < 65536 := by dsimp only [encLen, tls13MaxInnerPlainLen] at *; omega
  obtain ⟨haad, hdec⟩ := tlsRecordAad_header_bytes encLen hencLt
  let b3 := UInt8.ofNat ((encLen / 256) % 256)
  let b4 := UInt8.ofNat (encLen % 256)
  let nonce := tls13RecordNonce keys.iv seq
  let ctTag := tls13AeadSeal c keys.key nonce (tls13RecordAad encLen) inner
  have hctLen : ctTag.length = encLen := tls13AeadSeal_length c keys.key nonce _ inner
  have hptBound : inner.length ≤ ChaChaPoly.aeadMaxPtLen := by
    dsimp only [ChaChaPoly.aeadMaxPtLen, tls13MaxInnerPlainLen] at *; omega
  have hopen := tls13AeadOpen_seal_roundtrip c keys.key nonce (tls13RecordAad encLen) inner hptBound
  have hunpad := tls13Unpad_pack_roundtrip content ctype padZeros hct0
  have hrecEq : tls13RecordSeal c keys seq content ctype padZeros =
      ssl3RtApplicationData :: 0x03 :: 0x03 :: b3 :: b4 :: ctTag := by
    dsimp only [tls13RecordSeal]
    change tls13RecordAad encLen ++ ctTag = _
    rw [haad]; rfl
  rw [hrecEq]
  dsimp only [tlsRecordOpenBssl]
  have hseqB : (seq == UInt64.ofNat (2 ^ 64 - 1)) = false := beq_false_of_ne hseq
  have hccsB : (ctype == ssl3RtChangeCipherSpec) = false := beq_false_of_ne hctCcs
  have hemptyB :
      ((ctype == ssl3RtAlert || ctype == ssl3RtHandshake) && content.isEmpty) = false := by
    cases hc1 : (ctype == ssl3RtAlert) <;> cases hc2 : (ctype == ssl3RtHandshake)
    · rfl
    · have hne := hnonEmpty (Or.inr (beq_iff_eq.mp hc2))
      cases content with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    · have hne := hnonEmpty (Or.inl (beq_iff_eq.mp hc1))
      cases content with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    · have hne := hnonEmpty (Or.inl (beq_iff_eq.mp hc1))
      cases content with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
  have hwireLe : ¬ (encLen > tls13MaxWireCipherLen) := by
    dsimp only [encLen, tls13MaxWireCipherLen, tls13MaxInnerPlainLen] at *; omega
  have hwireGe : ¬ (encLen < 17) := by dsimp only [encLen] at *; omega
  have hinnerLe : ¬ (inner.length > tls13MaxInnerPlainLen) := by
    dsimp only [tls13MaxInnerPlainLen] at *; omega
  rw [show b3.toNat * 256 + b4.toNat = encLen from hdec, hctLen, ← haad]
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hwireLe, hseqB,
    hwireGe]
  rw [show tls13AeadOpen c keys.key (tls13RecordNonce keys.iv seq) (tls13RecordAad encLen) ctTag =
      some inner from hopen]
  simp only [hinnerLe, ↓reduceIte, show tls13UnpadInnerPlaintext inner = some (content, ctype) from
    hunpad, hccsB, hemptyB, Bool.false_eq_true]

/-- Decryption of an all-zero inner plaintext fails with `DECRYPT_ERROR = 51` (`tls_record.cc`). -/
public theorem tlsRecordOpenBssl_all_zero_decrypt_error (c : Tls13Cipher)
    (keys : Tls13TrafficKeys) (seq : UInt64) (hseq : seq ≠ UInt64.ofNat (2 ^ 64 - 1))
    (padZeros : Nat) (hlen : 1 + padZeros ≤ tls13MaxInnerPlainLen) :
    tlsRecordOpenBssl c keys seq (tls13RecordSeal c keys seq [] 0x00 padZeros) =
      .err sslAdDecryptError := by
  let inner := tls13PackInnerPlaintext [] 0x00 padZeros
  have hinnerLen : inner.length = 1 + padZeros := by
    simpa using tls13PackInnerPlaintext_length [] 0x00 padZeros
  let encLen := inner.length + 16
  have hencLt : encLen < 65536 := by dsimp only [encLen, tls13MaxInnerPlainLen] at *; omega
  obtain ⟨haad, hdec⟩ := tlsRecordAad_header_bytes encLen hencLt
  let b3 := UInt8.ofNat ((encLen / 256) % 256)
  let b4 := UInt8.ofNat (encLen % 256)
  let nonce := tls13RecordNonce keys.iv seq
  let ctTag := tls13AeadSeal c keys.key nonce (tls13RecordAad encLen) inner
  have hctLen : ctTag.length = encLen := tls13AeadSeal_length c keys.key nonce _ inner
  have hptBound : inner.length ≤ ChaChaPoly.aeadMaxPtLen := by
    dsimp only [ChaChaPoly.aeadMaxPtLen, tls13MaxInnerPlainLen] at *; omega
  have hopen := tls13AeadOpen_seal_roundtrip c keys.key nonce (tls13RecordAad encLen) inner hptBound
  have hzeroUnpad : tls13UnpadInnerPlaintext inner = none := by
    have hrep : inner = List.replicate (padZeros + 1) 0 := by
      simp [inner, tls13PackInnerPlaintext, List.replicate_succ]
    rw [hrep]
    induction (padZeros + 1) with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, tls13UnpadInnerPlaintext, ih]
  have hrecEq : tls13RecordSeal c keys seq [] 0x00 padZeros =
      ssl3RtApplicationData :: 0x03 :: 0x03 :: b3 :: b4 :: ctTag := by
    dsimp only [tls13RecordSeal]; change tls13RecordAad encLen ++ ctTag = _; rw [haad]; rfl
  rw [hrecEq]
  dsimp only [tlsRecordOpenBssl]
  have hseqB : (seq == UInt64.ofNat (2 ^ 64 - 1)) = false := beq_false_of_ne hseq
  have hwireLe : ¬ (encLen > tls13MaxWireCipherLen) := by
    dsimp only [encLen, tls13MaxWireCipherLen, tls13MaxInnerPlainLen] at *; omega
  have hwireGe : ¬ (encLen < 17) := by dsimp only [encLen] at *; omega
  have hinnerLe : ¬ (inner.length > tls13MaxInnerPlainLen) := by
    dsimp only [tls13MaxInnerPlainLen] at *; omega
  rw [show b3.toNat * 256 + b4.toNat = encLen from hdec, hctLen, ← haad]
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hwireLe, hseqB,
    hwireGe]
  rw [show tls13AeadOpen c keys.key (tls13RecordNonce keys.iv seq) (tls13RecordAad encLen) ctTag =
      some inner from hopen]
  simp only [hinnerLe, ↓reduceIte, hzeroUnpad]

-- `tls_record.cc` AEAD decrypt (`DECRYPT_ERROR=51`, `BAD_RECORD_MAC=20`) checks (`#guard`).
#guard
  let keys := Crypto.Tls13.rfc8448ExpectedKeySchedule.clientAppKeys
  let zeroInner := Crypto.Tls13.tls13RecordSeal .aes128GcmSha256 keys 2 [] 0x00 4
  let zeroOpenRes := tlsRecordOpenBssl .aes128GcmSha256 keys 2 zeroInner
  let badTagRes := tlsRecordOpenBssl .aes128GcmSha256 keys 0
    (Crypto.Tls13.tamperRecordTag Crypto.Tls13.rfc8448ClientAppRec0Expected 0 0x01)
  let ovfSeal := tlsRecordSealBssl .aes128GcmSha256 keys 0
    (List.replicate 16385 0x41) 0x17 0
  let ovfOk := match ovfSeal with | .error e => e == sslAdRecordOverflow | .ok _ => false
  ovfOk && zeroOpenRes == .err sslAdDecryptError && badTagRes == .err sslAdBadRecordMac

#assert_std3 kat_bssl_record_seal_max_seq
#assert_std3 kat_bssl_record_seal_overflow
#assert_std3 tls13UnpadScanBssl_eq_unpad
#assert_std3 tlsRecordOpenBssl_short_decode_error
#assert_std3 tlsRecordOpenBssl_bad_outer_type
#assert_std3 tlsRecordOpenBssl_bad_version
#assert_std3 tlsRecordOpenBssl_wire_overflow
#assert_std3 tlsRecordOpenBssl_seal_roundtrip
#assert_std3 tlsRecordOpenBssl_all_zero_decrypt_error

end LeanQbe.T.Examples.BoringSsl.Spec
