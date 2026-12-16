/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Tls13
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Rfc8446Record
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.TlsRecord
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# RFC 8446 Wire-Format Roundtrips & Byte-for-Byte Bridge Proofs (`Proofs.Ref.Rfc8446`)

Zero-axiom (`<= std3`, `0` sorry, `0` `public section`) soundness proofs linking the
RFC-8446-readable wire-format specification (`Ref.Rfc8446` + `Spec.Ref.Rfc8446Record`)
**byte-for-byte** to the pure wire functions used by every C++0 WP contract in `Spec.Ref.TlsRecord`,
`Spec.Ref.Tls13`, `Spec.Ssl.Tls13Both`, `Spec.Ssl.Tls13Client`, `Spec.Ssl.HandshakeClient`, and
`Spec.Ssl.Tls13Server`:

1. **RFC 8446 Codec Roundtrips (§4, §5.1, §5.2, §5.4, §6)**:
   `TLSPlaintext.encode_decode`, `TLSInnerPlaintext.encode_decode`, `RfcAlert.encode_decode`, and
   `HandshakeMessage.encode_decode`.
2. **Encrypted Record Layer Bridges (§5.2–§5.4)**:
   `TLSCiphertext.sealRaw_eq_tls13RecordSeal`, `TLSCiphertext.seal_eq_tlsRecordSealBssl`,
   `TLSCiphertext.open_eq_tlsRecordOpenBssl`, `TLSCiphertext.openWire_eq_tlsRecordOpenBsslWire`,
   and symbolic `TLSCiphertext.open_seal_roundtrip`.
3. **Handshake & Post-Handshake Wire Bridges (§2, §4.1.2–§4.6.3, §6, §D.4)**:
   `RfcClientHello.encodeRecord_eq_buildClientHelloRecBytes` (CH1 `0x0301` & CH2 `0x0303`, X25519
   & P-256, optional SNI/ALPN/cookie), `RfcClientHello.encodeMessage_eq_buildClientHelloMsg`,
   `RfcServerHello.encodeRecord_eq_emitShRecBytes`,
   `RfcHelloRetryRequest.encodeRecord_eq_emitShRecBytes`,
   `RfcEncryptedExtensions.empty_encodeMessage_eq_srvEeMsgBytes`,
   `RfcCertificate.empty_encodeMessage_eq_emptyClientCertMsg`,
   `RfcCertificate.single_encodeMessage_eq_srvCertMsgBytes`,
   `RfcCertificateVerify.ed25519_encodeMessage_eq_srvCvMsgBytes`,
   `RfcFinished.encodeMessage_eq_srvFinMsgBytes`, `RfcAlert.plaintextRecord_eq_plainFatalAlert`,
   `compatChangeCipherSpecRecord_eq_bssl`, `rfc8446AppDataRecord_eq`, `rfc8446KeyUpdateRecord_eq`,
   `rfc8446CloseNotifyRecord_eq`, `rfc8446FatalAlertRecord_eq`, `rfc8446ClientFinishedFlight_eq`,
   and `rfc8446ServerFullFlight_eq`.
4. **Transport Stream Framing & Byte-Conservation Bridges (§5.1 & §4)**:
   `TransportStream.splitStream_eq_splitTlsRecords`,
   `TransportStream.splitStream_eq_splitSrvRecords`, `TransportStream.splitStream_conserves_bytes`,
   and `HandshakeMessage.splitFramedStream_eq_splitHsMsgs`.
5. **Kernel-Verified RFC 8446 / RFC 8448 Concrete Wire KATs (`by decide`)**.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Rfc8446

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 0. Private Integer & Array Length Helpers -/

private theorem contentType_ofUInt8_toUInt8 (ct : ContentType) :
    ContentType.ofUInt8? ct.toUInt8 = some ct := by
  cases ct <;> rfl

private theorem contentType_toUInt8_ne_zero (ct : ContentType) :
    ct.toUInt8 ≠ 0 := by
  cases ct <;> decide

private theorem alertLevel_ofUInt8_toUInt8 (lvl : AlertLevel) :
    AlertLevel.ofUInt8? lvl.toUInt8 = some lvl := by
  cases lvl <;> rfl

private theorem alertDescription_toUInt8_ofUInt8 (b : UInt8) :
    (AlertDescription.ofUInt8 b).toUInt8 = b := by
  dsimp only [AlertDescription.ofUInt8]
  split <;> rfl

private theorem handshakeType_ofUInt8_toUInt8 (ht : HandshakeType) :
    HandshakeType.ofUInt8? ht.toUInt8 = some ht := by
  cases ht <;> rfl

private theorem decodeU16_encodeU16 (n : Nat) (hn : n < 65536) :
    (UInt8.ofNat ((n / 256) % 256)).toNat * 256 + (UInt8.ofNat (n % 256)).toNat = n := by
  simp only [UInt8.toNat_ofNat', Nat.mod_mod]
  omega

private theorem decodeU24_encodeU24 (n : Nat) (hn : n < 16777216) :
    (UInt8.ofNat ((n / 65536) % 256)).toNat * 65536 +
      (UInt8.ofNat ((n / 256) % 256)).toNat * 256 +
      (UInt8.ofNat (n % 256)).toNat = n := by
  simp only [UInt8.toNat_ofNat', Nat.mod_mod]
  omega

private theorem uint16_ofNat_toNat_eq (v : UInt16) :
    UInt16.ofNat v.toNat = v := by
  cases v with
  | ofBitVec bv =>
    apply UInt16.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change bv.toNat % 2 ^ 16 = bv.toNat
    exact Nat.mod_eq_of_lt bv.isLt

private theorem uint8_ofBitVec_setWidth_and_ff (alert : BitVec 32) :
    UInt8.ofBitVec (BitVec.setWidth 8 (alert &&& 0xff#32)) =
      UInt8.ofNat (alert.toNat % 256) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (alert.toNat &&& 255) % 256 = (alert.toNat % 256) % 256
  have h1 : alert.toNat &&& 255 = alert.toNat % 256 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod alert.toNat 8
  rw [h1]

private theorem c0ArrToByteList_len {n : Nat} (xs : C0Arr (BitVec 8) n) :
    (c0ArrToByteList xs).length = n := by
  simpa [c0ArrToByteList] using c0ArrToBytes_bits_length 1 8 n xs

private theorem encodeU16BE_len (n : Nat) : (encodeU16BE n).length = 2 := rfl

private theorem encodeU24BE_len (n : Nat) : (encodeU24BE n).length = 3 := rfl

private theorem scanReverse_replicate_zero :
    ∀ n, TLSInnerPlaintext.scanReverse (List.replicate n 0) = none
  | 0 => rfl
  | k + 1 => by
    simp only [List.replicate_succ, TLSInnerPlaintext.scanReverse, scanReverse_replicate_zero k]
    rfl

private theorem scanReverse_append_some (xs ys content : List UInt8) (ct : UInt8) (z : Nat)
    (hy : TLSInnerPlaintext.scanReverse ys = some (content, ct, z)) :
    TLSInnerPlaintext.scanReverse (xs ++ ys) = some (xs ++ content, ct, z) := by
  induction xs with
  | nil => exact hy
  | cons x rest ih =>
    simp only [List.cons_append, TLSInnerPlaintext.scanReverse, ih]

/-! ## 1. RFC 8446 Codec Roundtrip Theorems (§4, §5.1, §5.2, §5.4, §6) -/

/-- RFC 8446 §5.1 `TLSPlaintext` exact encode/decode roundtrip for any fragment `< 65536` bytes. -/
public theorem TLSPlaintext.encode_decode (rec : TLSPlaintext)
    (hlen : rec.fragment.length < 65536) :
    TLSPlaintext.decode rec.encode = some rec := by
  dsimp only [TLSPlaintext.encode, encodeU16BE, TLSPlaintext.decode]
  simp only [List.cons_append, List.nil_append, contentType_ofUInt8_toUInt8]
  rw [decodeU16_encodeU16 rec.fragment.length hlen,
    decodeU16_encodeU16 rec.legacy_record_version.toNat (UInt16.toNat_lt rec.legacy_record_version),
    uint16_ofNat_toNat_eq]
  simp

/-- RFC 8446 §5.2 / §5.4 `TLSInnerPlaintext` unconditional encode/decode roundtrip recovering
`content`, `type`, and padding count `zeros`. -/
public theorem TLSInnerPlaintext.encode_decode (inner : TLSInnerPlaintext) :
    TLSInnerPlaintext.decode inner.encode = some inner := by
  have hne : inner.type.toUInt8 ≠ 0 := contentType_toUInt8_ne_zero inner.type
  have hbeq : (inner.type.toUInt8 == 0) = false := beq_false_of_ne hne
  have htail :
      TLSInnerPlaintext.scanReverse (inner.type.toUInt8 :: List.replicate inner.zeros 0) =
        some ([], inner.type.toUInt8, inner.zeros) := by
    simp only [TLSInnerPlaintext.scanReverse, scanReverse_replicate_zero, hbeq,
      Bool.false_eq_true, ↓reduceIte, List.length_replicate]
  have hscan :
      TLSInnerPlaintext.scanReverse inner.encode =
        some (inner.content, inner.type.toUInt8, inner.zeros) := by
    dsimp only [TLSInnerPlaintext.encode]
    rw [List.append_assoc, List.singleton_append]
    simpa using scanReverse_append_some inner.content
      (inner.type.toUInt8 :: List.replicate inner.zeros 0) [] inner.type.toUInt8 inner.zeros htail
  simp only [TLSInnerPlaintext.decode, hscan, contentType_ofUInt8_toUInt8, Option.map_some]

/-- Exact equivalence between `TLSInnerPlaintext.scanReverse` and
`Crypto.Tls13.tls13UnpadInnerPlaintext` on every byte sequence. -/
public theorem TLSInnerPlaintext.scanReverse_eq_unpad (bytes : List UInt8) :
    (TLSInnerPlaintext.scanReverse bytes).map (fun x => (x.1, x.2.1)) =
      Crypto.Tls13.tls13UnpadInnerPlaintext bytes := by
  induction bytes with
  | nil => rfl
  | cons b rest ih =>
    dsimp only [TLSInnerPlaintext.scanReverse, Crypto.Tls13.tls13UnpadInnerPlaintext]
    cases h : TLSInnerPlaintext.scanReverse rest with
    | none =>
      rw [h, Option.map_none] at ih
      rw [← ih]
      cases hb : (b == 0) <;> rfl
    | some val =>
      rcases val with ⟨c, ct, z⟩
      rw [h, Option.map_some] at ih
      rw [← ih]
      rfl

/-- RFC 8446 §6 `Alert` encode/decode roundtrip for any canonical `AlertDescription`. -/
public theorem RfcAlert.encode_decode (al : RfcAlert)
    (hcanon : AlertDescription.ofUInt8 al.description.toUInt8 = al.description) :
    RfcAlert.decode al.encode = some al := by
  simp only [RfcAlert.encode, RfcAlert.decode, alertLevel_ofUInt8_toUInt8, hcanon,
    Option.map_some]

/-- RFC 8446 §4 `HandshakeMessage` exact encode/decode roundtrip for any body `< 2^24` bytes. -/
public theorem HandshakeMessage.encode_decode (msg : HandshakeMessage)
    (hlen : msg.body.length < 16777216) :
    HandshakeMessage.decode msg.encode = some msg := by
  dsimp only [HandshakeMessage.encode, encodeU24BE, HandshakeMessage.decode]
  simp only [List.cons_append, List.nil_append, handshakeType_ofUInt8_toUInt8]
  rw [decodeU24_encodeU24 msg.body.length hlen]
  simp

/-! ## 2. `TLSCiphertext` Record Layer Bridges (§5.2–§5.4 ↔ `Spec.Ref.TlsRecord`) -/

/-- Exact byte-for-byte equality between `TLSCiphertext.sealRaw` and
`Crypto.Tls13.tls13RecordSeal`. -/
public theorem TLSCiphertext.sealRaw_eq_tls13RecordSeal (cipher : CipherSuite)
    (keys : TrafficKeys) (seq : UInt64) (inner : TLSInnerPlaintext) :
    TLSCiphertext.sealRaw cipher keys seq inner =
      Crypto.Tls13.tls13RecordSeal cipher keys seq inner.content inner.type.toUInt8 inner.zeros :=
  rfl

/-- Exact byte-for-byte equality between `TLSCiphertext.seal` and `Spec.tlsRecordSealBssl` across
all ciphers, traffic keys, sequence numbers, content types, and padding lengths. -/
public theorem TLSCiphertext.seal_eq_tlsRecordSealBssl (cipher : CipherSuite)
    (keys : TrafficKeys) (seq : UInt64) (inner : TLSInnerPlaintext) :
    TLSCiphertext.seal cipher keys seq inner =
      Spec.tlsRecordSealBssl cipher keys seq inner.content inner.type.toUInt8 inner.zeros := by
  have hct0 : (inner.type.toUInt8 == 0) = false :=
    beq_false_of_ne (contentType_toUInt8_ne_zero inner.type)
  have hlen : inner.encode.length = inner.content.length + 1 + inner.zeros := by
    simp [TLSInnerPlaintext.encode]; omega
  dsimp only [TLSCiphertext.seal, Spec.tlsRecordSealBssl]
  rw [hct0, hlen]
  cases hseq : (seq == UInt64.ofNat (2 ^ 64 - 1)) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hovf : inner.content.length + 1 + inner.zeros > tls13MaxInnerPlainLen
    · simp [hovf]
    · simp [hovf, TLSCiphertext.sealRaw_eq_tls13RecordSeal]

private theorem unpad_match_eq (innerBytes : List UInt8) :
    (match TLSInnerPlaintext.scanReverse innerBytes with
     | none => RecordOpenResult.err sslAdDecryptError
     | some (content, ctype, _) =>
       if ctype == ContentType.change_cipher_spec.toUInt8 then .err sslAdUnexpectedMessage
       else if (ctype == ContentType.alert.toUInt8 ||
                ctype == ContentType.handshake.toUInt8) && content.isEmpty then
         .err sslAdUnexpectedMessage
       else .ok content ctype) =
    (match Crypto.Tls13.tls13UnpadInnerPlaintext innerBytes with
     | none => RecordOpenResult.err sslAdDecryptError
     | some (content, ctype) =>
       if ctype == ssl3RtChangeCipherSpec then .err sslAdUnexpectedMessage
       else if (ctype == ssl3RtAlert || ctype == ssl3RtHandshake) && content.isEmpty then
         .err sslAdUnexpectedMessage
       else .ok content ctype) := by
  have hscan := TLSInnerPlaintext.scanReverse_eq_unpad innerBytes
  cases hs : TLSInnerPlaintext.scanReverse innerBytes with
  | none => rw [hs, Option.map_none] at hscan; rw [← hscan]
  | some val =>
    rcases val with ⟨content, ctype, z⟩
    rw [hs, Option.map_some] at hscan; rw [← hscan]
    rfl

/-- Exact equivalence between `TLSCiphertext.open` and `Spec.tlsRecordOpenBssl` on EVERY possible
input byte sequence `wire` (covering all alert precedence branches and valid records). -/
public theorem TLSCiphertext.open_eq_tlsRecordOpenBssl (cipher : CipherSuite)
    (keys : TrafficKeys) (seq : UInt64) (wire : List UInt8) :
    TLSCiphertext.open cipher keys seq wire =
      Spec.tlsRecordOpenBssl cipher keys seq wire := by
  rcases wire with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · unfold TLSCiphertext.open Spec.tlsRecordOpenBssl tls13PerRecordNonce
    have hct : ContentType.application_data.toUInt8 = ssl3RtApplicationData := rfl
    simp only [hct]
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
    cases Crypto.Tls13.tls13AeadOpen cipher keys.key
        (Crypto.Tls13.tls13RecordNonce keys.iv seq) [b0, b1, b2, b3, b4] rest with
    | none => rfl
    | some innerBytes =>
      dsimp only
      congr 1
      exact unpad_match_eq innerBytes

/-- Exact equivalence between `TLSCiphertext.openWire` and `Spec.tlsRecordOpenBsslWire` on EVERY
possible input byte sequence `wire`. -/
public theorem TLSCiphertext.openWire_eq_tlsRecordOpenBsslWire (cipher : CipherSuite)
    (keys : TrafficKeys) (seq : UInt64) (wire : List UInt8) :
    TLSCiphertext.openWire cipher keys seq wire =
      Spec.tlsRecordOpenBsslWire cipher keys seq wire := by
  rcases wire with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · unfold TLSCiphertext.openWire Spec.tlsRecordOpenBsslWire tls13PerRecordNonce
    have hct : ContentType.application_data.toUInt8 = ssl3RtApplicationData := rfl
    simp only [hct]
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
    cases Crypto.Tls13.tls13AeadOpen cipher keys.key
        (Crypto.Tls13.tls13RecordNonce keys.iv seq) [b0, b1, b2, b3, b4] rest with
    | none => rfl
    | some innerBytes =>
      dsimp only
      rw [tls13UnpadScanBssl_eq_unpad]
      exact unpad_match_eq innerBytes

/-- End-to-end symbolic RFC 8446 §5.2–§5.4 seal-then-open roundtrip theorem. -/
public theorem TLSCiphertext.open_seal_roundtrip (cipher : CipherSuite) (keys : TrafficKeys)
    (seq : UInt64) (hseq : seq ≠ UInt64.ofNat (2 ^ 64 - 1))
    (inner : TLSInnerPlaintext)
    (hnoCcs : inner.type ≠ .change_cipher_spec)
    (hnonEmpty : (inner.type = .alert ∨ inner.type = .handshake) → inner.content ≠ [])
    (hlen : inner.encode.length ≤ tls13MaxInnerPlainLen)
    (wire : List UInt8)
    (hseal : TLSCiphertext.seal cipher keys seq inner = .ok wire) :
    TLSCiphertext.open cipher keys seq wire = .ok inner.content inner.type.toUInt8 := by
  rw [TLSCiphertext.seal_eq_tlsRecordSealBssl] at hseal
  rw [TLSCiphertext.open_eq_tlsRecordOpenBssl]
  have hlen' : inner.content.length + 1 + inner.zeros ≤ tls13MaxInnerPlainLen := by
    have he : inner.encode.length = inner.content.length + 1 + inner.zeros := by
      simp [TLSInnerPlaintext.encode]; omega
    omega
  have hctCcs : inner.type.toUInt8 ≠ ssl3RtChangeCipherSpec := by
    cases hty : inner.type with
    | change_cipher_spec => exact absurd hty hnoCcs
    | alert => decide
    | handshake => decide
    | application_data => decide
  have hne' : (inner.type.toUInt8 = ssl3RtAlert ∨ inner.type.toUInt8 = ssl3RtHandshake) →
      inner.content ≠ [] := by
    intro h
    cases hty : inner.type with
    | change_cipher_spec => exact absurd hty hnoCcs
    | alert => exact hnonEmpty (Or.inl hty)
    | handshake => exact hnonEmpty (Or.inr hty)
    | application_data =>
      simp [hty, ContentType.toUInt8, ssl3RtAlert, ssl3RtHandshake, ssl3RtApplicationData] at h
  exact tlsRecordOpenBssl_seal_roundtrip cipher keys seq hseq inner.content inner.type.toUInt8
    inner.zeros (contentType_toUInt8_ne_zero inner.type) hctCcs hne' hlen' wire hseal

/-! ## 3. Plaintext Control & Handshake Wire Bridges (§4, §6, §D.4) -/

/-- RFC 8446 §D.4 `compatChangeCipherSpecRecord` equals BoringSSL's `compatCcsRecord` /
`ccsRecordBytes` across all client, server, and shared specs. -/
public theorem compatChangeCipherSpecRecord_eq_bssl :
    compatChangeCipherSpecRecord = Ssl.Tls13Both.compatCcsRecord ∧
    compatChangeCipherSpecRecord = Ssl.HandshakeClient.ccsRecordBytes ∧
    compatChangeCipherSpecRecord = Ssl.Tls13Server.ccsRecordBytes :=
  ⟨rfl, rfl, rfl⟩

/-- RFC 8446 §6 `RfcAlert.plaintextRecord` matches BoringSSL's 7-byte plaintext fatal alert
record across `Tls13Both`, `HandshakeClient`, and `Tls13Server` for every `alert : BitVec 32`. -/
public theorem RfcAlert.plaintextRecord_eq_plainFatalAlert (alert : BitVec 32) :
    let desc := AlertDescription.ofUInt8 (UInt8.ofNat (alert.toNat % 256))
    (RfcAlert.fatal desc).plaintextRecord = Ssl.Tls13Both.plainFatalAlertRecord alert ∧
    (RfcAlert.fatal desc).plaintextRecord = Ssl.HandshakeClient.plainFatalAlertBytes alert ∧
    (RfcAlert.fatal desc).plaintextRecord = Ssl.Tls13Server.plainFatalAlertBytes alert := by
  dsimp only [RfcAlert.fatal, RfcAlert.plaintextRecord, RfcAlert.encode, TLSPlaintext.encode,
    ContentType.toUInt8, AlertLevel.toUInt8, ssl3RtAlert, ssl3VersionTls12, encodeU16BE,
    Ssl.Tls13Both.plainFatalAlertRecord, Ssl.HandshakeClient.plainFatalAlertBytes,
    Ssl.Tls13Server.plainFatalAlertBytes]
  rw [alertDescription_toUInt8_ofUInt8, uint8_ofBitVec_setWidth_and_ff]
  have hhdr :
      ([21] ++ [UInt8.ofNat ((0x0303 : UInt16).toNat / 256 % 256),
          UInt8.ofNat ((0x0303 : UInt16).toNat % 256)] ++
        [UInt8.ofNat (2 / 256 % 256), UInt8.ofNat (2 % 256)] : List UInt8) =
        [21, 3, 3, 0, 2] := by decide
  simp only [List.length_cons, List.length_nil]
  rw [show (0 : Nat) + 1 + 1 = 2 from rfl, hhdr]
  exact ⟨rfl, rfl, rfl⟩

/-- Exact byte-for-byte equality between `RfcClientHello.encodeMessage` and
`Spec.buildClientHelloMsg` (`Spec/Ref/Tls13.lean`). -/
public theorem RfcClientHello.encodeMessage_eq_buildClientHelloMsg
    (clientRandom sessionId : List UInt8) (cipherIds : List UInt16)
    (groupId : UInt16) (keyShare : List UInt8) :
    let ch : RfcClientHello :=
      { legacy_version := ssl3VersionTls12
        random := clientRandom
        legacy_session_id := sessionId
        cipher_suites := cipherIds
        legacy_compression_methods := [0x00]
        extensions :=
          [ extSupportedVersionsClient [tls13Version]
          , extSupportedGroups [groupId]
          , extKeyShareClient [{ group := groupId, key_exchange := keyShare }] ] }
    ch.encodeMessage =
      Spec.buildClientHelloMsg clientRandom sessionId cipherIds groupId keyShare := by
  have hsv : (extSupportedVersionsClient [tls13Version]).encode =
      encodeU16BE 0x002b ++ encodeU16BE 3 ++ [2] ++ encodeU16BE tls13Version.toNat := by
    simp only [extSupportedVersionsClient, Extension.encode, vecU8, vecU16,
      extTypeSupportedVersions, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, List.length_cons, List.length_nil, encodeU16BE_len, List.append_assoc]
    rfl
  have hsg : (extSupportedGroups [groupId]).encode =
      encodeU16BE 0x000a ++ encodeU16BE 4 ++ encodeU16BE 2 ++ encodeU16BE groupId.toNat := by
    simp only [extSupportedGroups, Extension.encode, vecU16, extTypeSupportedGroups,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      encodeU16BE_len, List.append_assoc]
    rfl
  have hks : (extKeyShareClient [{ group := groupId, key_exchange := keyShare }]).encode =
      let ksEntry := encodeU16BE groupId.toNat ++ encodeU16BE keyShare.length ++ keyShare
      encodeU16BE 0x0033 ++ encodeU16BE (2 + ksEntry.length) ++
        encodeU16BE ksEntry.length ++ ksEntry := by
    simp only [extKeyShareClient, Extension.encode, KeyShareEntry.encode, vecU16,
      extTypeKeyShare, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, encodeU16BE_len, List.append_assoc]
    rfl
  dsimp only [RfcClientHello.encodeMessage, RfcClientHello.toHandshakeMessage,
    RfcClientHello.encodeBody, HandshakeMessage.encode, HandshakeType.toUInt8,
    vecU8, vecU16, Spec.buildClientHelloMsg]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hsv, hsg, hks,
    List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-- Exact byte-for-byte equality between `RfcClientHello.encodeRecord` and
`HandshakeClient.buildClientHelloRecBytes` across:
- BOTH CH1 (`hs.hrr_received = 0#8` → `legacy_record_version = 0x0301`) AND CH2
  (`hs.hrr_received ≠ 0#8` → `legacy_record_version = 0x0303`),
- BOTH X25519 (`32` B) AND NIST P-256 (`65` B),
- ALL 8 combinations of optional SNI, ALPN, and HRR `cookie` extensions. -/
public theorem RfcClientHello.encodeRecord_eq_buildClientHelloRecBytes
    (hs : SSL_HANDSHAKE) (sid pub : List UInt8)
    (hsni : hs.sni_len.toNat ≤ 64)
    (halpn : hs.alpn_len.toNat ≤ 32)
    (hcookie : hs.hrr_cookie_len.toNat ≤ 126)
    (hpub : (if Ssl.HandshakeClient.chRecGroup hs = 0x0017#16 then 65 else 32) ≤ pub.length) :
    let grp := Ssl.HandshakeClient.chRecGroup hs
    let ksPubLen := if grp = 0x0017#16 then 65 else 32
    let ch : RfcClientHello :=
      { legacy_version := ssl3VersionTls12
        random := c0ArrToByteList hs.client_random
        legacy_session_id := sid
        cipher_suites :=
          [tlsCipherAes256GcmSha384, tlsCipherAes128GcmSha256, tlsCipherChaCha20Poly1305Sha256]
        legacy_compression_methods := [0x00]
        extensions :=
          [ extSupportedVersionsClient [tls13Version]
          , extSupportedGroups [namedGroupX25519, namedGroupSecp256r1]
          , extSignatureAlgorithms [sigAlgEd25519]
          , extKeyShareClient
              [{ group := UInt16.ofBitVec grp, key_exchange := pub.take ksPubLen }] ] ++
          (if hs.sni_len ≠ 0#8 then
            [extServerName ((c0ArrToByteList hs.sni).take hs.sni_len.toNat)]
           else []) ++
          (if hs.alpn_len ≠ 0#8 then
            [extAlpn ((c0ArrToByteList hs.alpn).take hs.alpn_len.toNat)]
           else []) ++
          (if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then
            [extCookie ((c0ArrToByteList hs.hrr_cookie).take hs.hrr_cookie_len.toNat)]
           else []) }
    ch.encodeRecord (decide (hs.hrr_received ≠ 0#8)) =
      Ssl.HandshakeClient.buildClientHelloRecBytes hs sid pub := by
  intro grp ksPubLen ch
  have hpubLen : (pub.take ksPubLen).length = ksPubLen := by
    rw [List.length_take]; exact Nat.min_eq_left hpub
  have hgrpNat : (UInt16.ofBitVec grp).toNat = grp.toNat := rfl
  have hsniLen : ((c0ArrToByteList hs.sni).take hs.sni_len.toNat).length = hs.sni_len.toNat := by
    rw [List.length_take, c0ArrToByteList_len]; exact Nat.min_eq_left hsni
  have halpnLen :
      ((c0ArrToByteList hs.alpn).take hs.alpn_len.toNat).length = hs.alpn_len.toNat := by
    rw [List.length_take, c0ArrToByteList_len]; exact Nat.min_eq_left halpn
  have hckLen :
      ((c0ArrToByteList hs.hrr_cookie).take hs.hrr_cookie_len.toNat).length =
        hs.hrr_cookie_len.toNat := by
    rw [List.length_take, c0ArrToByteList_len]; exact Nat.min_eq_left hcookie
  have hsvEq : (extSupportedVersionsClient [tls13Version]).encode =
      encodeU16BE 0x002b ++ encodeU16BE 3 ++ [2] ++ encodeU16BE 0x0304 := by decide
  have hsgEq : (extSupportedGroups [namedGroupX25519, namedGroupSecp256r1]).encode =
      encodeU16BE 0x000a ++ encodeU16BE 6 ++ encodeU16BE 4 ++
        encodeU16BE 0x001d ++ encodeU16BE 0x0017 := by decide
  have hsaEq : (extSignatureAlgorithms [sigAlgEd25519]).encode =
      encodeU16BE 0x000d ++ encodeU16BE 4 ++ encodeU16BE 2 ++ encodeU16BE 0x0807 := by decide
  have hksEq :
      (extKeyShareClient
        [{ group := UInt16.ofBitVec grp, key_exchange := pub.take ksPubLen }]).encode =
      encodeU16BE 0x0033 ++ encodeU16BE (6 + ksPubLen) ++ encodeU16BE (4 + ksPubLen) ++
        encodeU16BE grp.toNat ++ encodeU16BE ksPubLen ++ pub.take ksPubLen := by
    simp only [extKeyShareClient, Extension.encode, KeyShareEntry.encode, vecU16, extTypeKeyShare,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, encodeU16BE_len,
      hpubLen, hgrpNat, List.append_assoc]
    have h1 : 2 + (2 + ksPubLen) = 4 + ksPubLen := by omega
    have h2 : 2 + (4 + ksPubLen) = 6 + ksPubLen := by omega
    rw [h1, h2]
    rfl
  have hsniEq :
      (if hs.sni_len ≠ 0#8 then
        [extServerName ((c0ArrToByteList hs.sni).take hs.sni_len.toNat)]
       else []).flatMap Extension.encode =
      if hs.sni_len ≠ 0#8 then
        let sl := hs.sni_len.toNat
        encodeU16BE 0x0000 ++ encodeU16BE (5 + sl) ++ encodeU16BE (3 + sl) ++ [0] ++
          encodeU16BE sl ++ (c0ArrToByteList hs.sni).take sl
      else [] := by
    split
    · simp only [extServerName, Extension.encode, vecU16, extTypeServerName, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append, List.length_cons, List.length_nil,
        encodeU16BE_len, hsniLen, List.append_assoc]
      have h1 : 0 + 1 + (2 + hs.sni_len.toNat) = 3 + hs.sni_len.toNat := by omega
      have h2 : 2 + (3 + hs.sni_len.toNat) = 5 + hs.sni_len.toNat := by omega
      rw [h1, h2]
      rfl
    · rfl
  have halpnEq :
      (if hs.alpn_len ≠ 0#8 then
        [extAlpn ((c0ArrToByteList hs.alpn).take hs.alpn_len.toNat)]
       else []).flatMap Extension.encode =
      if hs.alpn_len ≠ 0#8 then
        let al := hs.alpn_len.toNat
        encodeU16BE 0x0010 ++ encodeU16BE (2 + al) ++ encodeU16BE al ++
          (c0ArrToByteList hs.alpn).take al
      else [] := by
    split
    · simp only [extAlpn, Extension.encode, vecU16, extTypeAlpn, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append, encodeU16BE_len, halpnLen,
        List.append_assoc]
      rfl
    · rfl
  have hckEq :
      (if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then
        [extCookie ((c0ArrToByteList hs.hrr_cookie).take hs.hrr_cookie_len.toNat)]
       else []).flatMap Extension.encode =
      if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then
        let cl := hs.hrr_cookie_len.toNat
        encodeU16BE 0x002c ++ encodeU16BE (2 + cl) ++ encodeU16BE cl ++
          (c0ArrToByteList hs.hrr_cookie).take cl
      else [] := by
    split
    · simp only [extCookie, Extension.encode, vecU16, extTypeCookie, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append, encodeU16BE_len, hckLen,
        List.append_assoc]
      rfl
    · rfl
  have hverBody : encodeU16BE ssl3VersionTls12.toNat = [0x03, 0x03] := by decide
  have hmsgEq : ch.encodeMessage = Ssl.HandshakeClient.buildClientHelloMsgBytes hs sid pub := by
    dsimp only [ch, RfcClientHello.encodeMessage, RfcClientHello.toHandshakeMessage,
      RfcClientHello.encodeBody, HandshakeMessage.encode, HandshakeType.toUInt8,
      Ssl.HandshakeClient.buildClientHelloMsgBytes]
    simp only [List.flatMap_append, hsniEq, halpnEq, hckEq, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hsvEq, hsgEq, hsaEq, hksEq, hverBody, vecU8, vecU16, List.append_assoc]
    rfl
  dsimp only [RfcClientHello.encodeRecord, TLSPlaintext.encode, ContentType.toUInt8,
    Ssl.HandshakeClient.buildClientHelloRecBytes]
  rw [hmsgEq]
  by_cases hhrr : hs.hrr_received ≠ 0#8
  · have hhdr : [ssl3RtHandshake] ++ encodeU16BE ssl3VersionTls12.toNat = [22, 0x03, 0x03] := by
      decide
    rw [ite_eq_left hhrr, decide_eq_true hhrr, ite_eq_left rfl, hhdr]
  · have hhdr : [ssl3RtHandshake] ++ encodeU16BE tls10RecordVersion.toNat = [22, 0x03, 0x01] := by
      decide
    rw [ite_eq_right hhrr, decide_eq_false hhrr, ite_eq_right Bool.false_ne_true, hhdr]

/-- Exact byte-for-byte equality between `RfcServerHello.encodeRecord` and
`Tls13Server.emitShRecBytes` (`isHrr = false`) for BOTH X25519 (`32` B) and P-256 (`65` B). -/
public theorem RfcServerHello.encodeRecord_eq_emitShRecBytes
    (grp cipher : BitVec 16) (sid rand32 pubX25519 pubP256 : List UInt8)
    (hsid : sid.length ≤ 32) (hrand : rand32.length = 32)
    (hpubX : pubX25519.length = 32) (hpubP : pubP256.length = 65) :
    let g : UInt16 := if grp == 0x0017#16 then namedGroupSecp256r1 else namedGroupX25519
    let pub : List UInt8 := if grp == 0x0017#16 then pubP256 else pubX25519
    let sh : RfcServerHello :=
      { legacy_version := ssl3VersionTls12
        random := rand32
        legacy_session_id_echo := sid
        cipher_suite := UInt16.ofBitVec cipher
        legacy_compression_method := 0x00
        extensions :=
          [ extSupportedVersionsServer tls13Version
          , extKeyShareServer { group := g, key_exchange := pub } ] }
    sh.encodeRecord =
      Ssl.Tls13Server.emitShRecBytes grp cipher false sid rand32 pubX25519 pubP256 := by
  intro g pub sh
  have hsv : (extSupportedVersionsServer tls13Version).encode =
      Ssl.Tls13Server.u16BeBytes 0x002b#16 ++ Ssl.Tls13Server.u16BeBytes 2#16 ++
        Ssl.Tls13Server.u16BeBytes 0x0304#16 := by decide
  have hsvLen : (extSupportedVersionsServer tls13Version).encode.length = 6 := by decide
  have hver : encodeU16BE ssl3VersionTls12.toNat = [3, 3] := by decide
  have hcEq : (UInt16.ofBitVec cipher).toNat = cipher.toNat := rfl
  cases hgrp : (grp == 0x0017#16) with
  | true =>
    have hg : g = namedGroupSecp256r1 := by simp [g, hgrp]
    have hp : pub = pubP256 := by simp [pub, hgrp]
    have hks : (extKeyShareServer { group := g, key_exchange := pub }).encode =
        encodeU16BE 0x0033 ++ encodeU16BE 69 ++ encodeU16BE 0x0017 ++
          encodeU16BE 65 ++ pubP256 := by
      simp only [hg, hp, extKeyShareServer, Extension.encode, KeyShareEntry.encode, vecU16,
        extTypeKeyShare, namedGroupSecp256r1, List.length_append, encodeU16BE_len, hpubP,
        List.append_assoc]
      rfl
    have hksLen : (extKeyShareServer { group := g, key_exchange := pub }).encode.length = 73 := by
      rw [hks]; simp [encodeU16BE, hpubP]
    dsimp only [sh, RfcServerHello.encodeRecord, RfcServerHello.encodeMessage,
      RfcServerHello.toHandshakeMessage, RfcServerHello.encodeBody, TLSPlaintext.encode,
      HandshakeMessage.encode, ContentType.toUInt8, HandshakeType.toUInt8, vecU8, vecU16,
      Ssl.Tls13Server.emitShRecBytes, Ssl.Tls13Server.u16BeBytes, Ssl.Tls13Server.u24BeBytes,
      ssl3RtHandshake, tls3MtServerHello]
    simp only [hgrp, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, hver, hcEq, List.length_append, List.length_cons,
      List.length_nil, encodeU16BE_len, encodeU24BE_len, hrand, hsvLen, hksLen,
      BitVec.toNat_ofNat, List.append_assoc]
    rw [hsv, hks]
    have ha : (0 : Nat) + 1 + (sid.length + (2 + (0 + 1 + (2 + (6 + 73))))) =
        sid.length + 85 := by omega
    have hb : 2 + (32 + (sid.length + 85)) = 40 + sid.length + (14 + 65) := by omega
    have hc : 0 + 1 + (3 + (40 + sid.length + (14 + 65))) =
        4 + (40 + sid.length + (14 + 65)) := by omega
    have hd : (40 + sid.length + (14 + 65)) % 2 ^ 64 = 40 + sid.length + (14 + 65) := by omega
    have he : (4 + (40 + sid.length + (14 + 65))) % 2 ^ 16 =
        4 + (40 + sid.length + (14 + 65)) := by omega
    rw [ha, hb, hc, hd, he]
    simp only [Ssl.Tls13Server.u16BeBytes, BitVec.toNat_ofNat, List.append_assoc]
    rfl
  | false =>
    have hg : g = namedGroupX25519 := by simp [g, hgrp]
    have hp : pub = pubX25519 := by simp [pub, hgrp]
    have hnot : ((0x001d#16 : BitVec 16) == 0x0017#16) = false := by decide
    have hks : (extKeyShareServer { group := g, key_exchange := pub }).encode =
        encodeU16BE 0x0033 ++ encodeU16BE 36 ++ encodeU16BE 0x001d ++
          encodeU16BE 32 ++ pubX25519 := by
      simp only [hg, hp, extKeyShareServer, Extension.encode, KeyShareEntry.encode, vecU16,
        extTypeKeyShare, namedGroupX25519, List.length_append, encodeU16BE_len, hpubX,
        List.append_assoc]
      rfl
    have hksLen : (extKeyShareServer { group := g, key_exchange := pub }).encode.length = 40 := by
      rw [hks]; simp [encodeU16BE, hpubX]
    dsimp only [sh, RfcServerHello.encodeRecord, RfcServerHello.encodeMessage,
      RfcServerHello.toHandshakeMessage, RfcServerHello.encodeBody, TLSPlaintext.encode,
      HandshakeMessage.encode, ContentType.toUInt8, HandshakeType.toUInt8, vecU8, vecU16,
      Ssl.Tls13Server.emitShRecBytes, Ssl.Tls13Server.u16BeBytes, Ssl.Tls13Server.u24BeBytes,
      ssl3RtHandshake, tls3MtServerHello]
    simp only [hgrp, hnot, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hver, hcEq, List.length_append, List.length_cons, List.length_nil,
      encodeU16BE_len, encodeU24BE_len, hrand, hsvLen, hksLen, BitVec.toNat_ofNat,
      List.append_assoc]
    rw [hsv, hks]
    have ha : (0 : Nat) + 1 + (sid.length + (2 + (0 + 1 + (2 + (6 + 40))))) =
        sid.length + 52 := by omega
    have hb : 2 + (32 + (sid.length + 52)) = 40 + sid.length + (14 + 32) := by omega
    have hc : 0 + 1 + (3 + (40 + sid.length + (14 + 32))) =
        4 + (40 + sid.length + (14 + 32)) := by omega
    have hd : (40 + sid.length + (14 + 32)) % 2 ^ 64 = 40 + sid.length + (14 + 32) := by omega
    have he : (4 + (40 + sid.length + (14 + 32))) % 2 ^ 16 =
        4 + (40 + sid.length + (14 + 32)) := by omega
    rw [ha, hb, hc, hd, he]
    simp only [Ssl.Tls13Server.u16BeBytes, BitVec.toNat_ofNat, List.append_assoc]
    rfl

/-- Exact byte-for-byte equality between `RfcHelloRetryRequest.encodeRecord` and
`Tls13Server.emitShRecBytes` (`isHrr = true`, `random = kHelloRetryRequest`) for BOTH X25519
and P-256. -/
public theorem RfcHelloRetryRequest.encodeRecord_eq_emitShRecBytes
    (grp cipher : BitVec 16) (sid pubX25519 pubP256 : List UInt8)
    (hsid : sid.length ≤ 32) :
    let g : UInt16 := if grp == 0x0017#16 then namedGroupSecp256r1 else namedGroupX25519
    let hrr : RfcHelloRetryRequest :=
      { legacy_session_id_echo := sid
        cipher_suite := UInt16.ofBitVec cipher
        selected_group := g
        cookie? := none }
    hrr.encodeRecord =
      Ssl.Tls13Server.emitShRecBytes grp cipher true sid kHelloRetryRequest pubX25519 pubP256 := by
  intro g hrr
  have hrand : kHelloRetryRequest.length = 32 := rfl
  have hsv : (extSupportedVersionsServer tls13Version).encode =
      Ssl.Tls13Server.u16BeBytes 0x002b#16 ++ Ssl.Tls13Server.u16BeBytes 2#16 ++
        Ssl.Tls13Server.u16BeBytes 0x0304#16 := by decide
  have hsvLen : (extSupportedVersionsServer tls13Version).encode.length = 6 := by decide
  have hver : encodeU16BE ssl3VersionTls12.toNat = [3, 3] := by decide
  have hcEq : (UInt16.ofBitVec cipher).toNat = cipher.toNat := rfl
  have hgEq :
      g.toNat = (if grp == 0x0017#16 then (0x0017#16 : BitVec 16) else 0x001d#16).toNat := by
    dsimp only [g]; split <;> rfl
  have hks : (extKeyShareHrr g).encode =
      encodeU16BE 0x0033 ++ encodeU16BE 2 ++ encodeU16BE g.toNat := by
    simp only [extKeyShareHrr, Extension.encode, vecU16, extTypeKeyShare, encodeU16BE_len,
      List.append_assoc]
    rfl
  have hksLen : (extKeyShareHrr g).encode.length = 6 := by
    rw [hks]; simp [encodeU16BE]
  dsimp only [hrr, RfcHelloRetryRequest.encodeRecord, RfcHelloRetryRequest.toServerHello,
    RfcServerHello.encodeRecord, RfcServerHello.encodeMessage,
    RfcServerHello.toHandshakeMessage, RfcServerHello.encodeBody,
    TLSPlaintext.encode, HandshakeMessage.encode, ContentType.toUInt8, HandshakeType.toUInt8,
    vecU8, vecU16, Ssl.Tls13Server.emitShRecBytes, Ssl.Tls13Server.u16BeBytes,
    Ssl.Tls13Server.u24BeBytes, ssl3RtHandshake, tls3MtServerHello]
  simp only [↓reduceIte, List.append_nil, List.flatMap_cons, List.flatMap_nil, hver, hcEq,
    List.length_append, List.length_cons, List.length_nil, encodeU16BE_len, encodeU24BE_len,
    hrand, hsvLen, hksLen, BitVec.toNat_ofNat, List.append_assoc]
  rw [hsv, hks, hgEq]
  have ha : (0 : Nat) + 1 + (sid.length + (2 + (0 + 1 + (2 + (6 + 6))))) =
      sid.length + 18 := by omega
  have hb : 2 + (32 + (sid.length + 18)) = 40 + sid.length + 12 := by omega
  have hc : 0 + 1 + (3 + (40 + sid.length + 12)) = 4 + (40 + sid.length + 12) := by omega
  have hd : (40 + sid.length + 12) % 2 ^ 64 = 40 + sid.length + 12 := by omega
  have he : (4 + (40 + sid.length + 12)) % 2 ^ 16 = 4 + (40 + sid.length + 12) := by omega
  rw [ha, hb, hc, hd, he]
  simp only [Ssl.Tls13Server.u16BeBytes, BitVec.toNat_ofNat, List.append_assoc]
  rfl

/-- RFC 8446 §4.3.1 empty `EncryptedExtensions` matches `Tls13Server.srvEeMsgBytes`. -/
public theorem RfcEncryptedExtensions.empty_encodeMessage_eq_srvEeMsgBytes :
    RfcEncryptedExtensions.empty.encodeMessage = Ssl.Tls13Server.srvEeMsgBytes :=
  rfl

/-- RFC 8446 §4.4.2 empty client `Certificate` (`[11, 0, 0, 4, 0, 0, 0, 0]`) matches
`Tls13Client.emptyClientCertMsg`. -/
public theorem RfcCertificate.empty_encodeMessage_eq_emptyClientCertMsg :
    RfcCertificate.empty.encodeMessage = Ssl.Tls13Client.emptyClientCertMsg :=
  rfl

/-- RFC 8446 §4.4.2 single-entry server `Certificate` matches `Tls13Server.srvCertMsgBytes`. -/
public theorem RfcCertificate.single_encodeMessage_eq_srvCertMsgBytes (certDer : List UInt8) :
    (RfcCertificate.single certDer).encodeMessage = Ssl.Tls13Server.srvCertMsgBytes certDer := by
  have hentry :
      ({ cert_data := certDer, extensions := [] } : RfcCertificateEntry).encode =
        encodeU24BE certDer.length ++ certDer ++ [0, 0] := by
    simp only [RfcCertificateEntry.encode, vecU24, vecU16, List.flatMap_nil, List.length_nil,
      List.append_nil, List.append_assoc]
    rfl
  have hentryLen :
      ({ cert_data := certDer, extensions := [] } : RfcCertificateEntry).encode.length =
        5 + certDer.length := by
    rw [hentry]; simp [encodeU24BE]; omega
  dsimp only [RfcCertificate.single, RfcCertificate.encodeMessage,
    RfcCertificate.toHandshakeMessage, RfcCertificate.encodeBody, HandshakeMessage.encode,
    HandshakeType.toUInt8, vecU8, vecU24, Ssl.Tls13Server.srvCertMsgBytes, tls3MtCertificate]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    List.length_cons, List.length_nil, encodeU24BE_len, hentryLen, List.append_assoc]
  rw [hentry]
  have h2 : (0 : Nat) + 1 + (3 + (5 + certDer.length)) = 9 + certDer.length := by omega
  rw [h2]
  simp only [List.append_assoc]
  rfl

/-- RFC 8446 §4.4.3 Ed25519 `CertificateVerify` matches `Tls13Server.srvCvMsgBytes` for every
64-byte Ed25519 signature. -/
public theorem RfcCertificateVerify.ed25519_encodeMessage_eq_srvCvMsgBytes (sig64 : List UInt8)
    (hlen : sig64.length = 64) :
    (RfcCertificateVerify.mk sigAlgEd25519 sig64).encodeMessage =
      Ssl.Tls13Server.srvCvMsgBytes sig64 := by
  dsimp only [RfcCertificateVerify.encodeMessage, RfcCertificateVerify.toHandshakeMessage,
    RfcCertificateVerify.encodeBody, HandshakeMessage.encode, HandshakeType.toUInt8, vecU16,
    Ssl.Tls13Server.srvCvMsgBytes, sigAlgEd25519, tls3MtCertificateVerify]
  simp only [List.length_append, encodeU16BE_len, hlen, List.append_assoc]
  rfl

/-- RFC 8446 §4.4.4 `Finished` matches `Tls13Server.srvFinMsgBytes` identically. -/
public theorem RfcFinished.encodeMessage_eq_srvFinMsgBytes (mac : List UInt8) :
    (RfcFinished.mk mac).encodeMessage = Ssl.Tls13Server.srvFinMsgBytes mac :=
  rfl

/-- RFC 8446 §4.4.4 `Finished` matches `[20, 0, 0, hlen] ++ mac` (`Tls13Client.hsSfDeriveAppSpec`)
whenever `mac.length < 256` (covering both SHA-256 32B and SHA-384 48B MACs). -/
public theorem RfcFinished.encodeMessage_eq_shortHeader (mac : List UInt8)
    (hlen : mac.length < 256) :
    (RfcFinished.mk mac).encodeMessage = [20, 0, 0, UInt8.ofNat mac.length] ++ mac := by
  dsimp only [RfcFinished.encodeMessage, RfcFinished.toHandshakeMessage, HandshakeMessage.encode,
    HandshakeType.toUInt8, tls3MtFinished, encodeU24BE]
  have h1 : mac.length / 65536 = 0 := by omega
  have h2 : mac.length / 256 = 0 := by omega
  have h3 : mac.length % 256 = mac.length := Nat.mod_eq_of_lt hlen
  rw [h1, h2, h3]
  rfl

/-! ## 4. Named Encrypted Record & Full Flight Bridges (§2, §4.6.3, §5.2, §6) -/

/-- Exact byte-for-byte equality between `rfc8446AppDataRecord` and `Spec.tlsRecordSealBssl`
(`ctype = 23`, matching `Tls13Both.bsslTls13AppSendRecordSpec`). -/
public theorem rfc8446AppDataRecord_eq (cipher : CipherSuite) (keys : TrafficKeys) (seq : UInt64)
    (plaintext : List UInt8) (padZeros : Nat) :
    rfc8446AppDataRecord cipher keys seq plaintext padZeros =
      Spec.tlsRecordSealBssl cipher keys seq plaintext ssl3RtApplicationData padZeros :=
  TLSCiphertext.seal_eq_tlsRecordSealBssl cipher keys seq
    { content := plaintext, type := .application_data, zeros := padZeros }

/-- Exact byte-for-byte equality between `rfc8446KeyUpdateRecord` and `Spec.tlsRecordSealBssl`
of `[24, 0, 0, 1, req]` (`ctype = 22`, matching `Tls13Both.bsslTls13SendKeyUpdateSpec`). -/
public theorem rfc8446KeyUpdateRecord_eq (cipher : CipherSuite) (keys : TrafficKeys)
    (seq : UInt64) (req : KeyUpdateRequest) :
    rfc8446KeyUpdateRecord cipher keys seq req =
      Spec.tlsRecordSealBssl cipher keys seq [24, 0, 0, 1, req.toUInt8] ssl3RtHandshake 0 := by
  have hku : (RfcKeyUpdate.mk req).encodeMessage = [24, 0, 0, 1, req.toUInt8] := by
    cases req <;> decide
  dsimp only [rfc8446KeyUpdateRecord]
  rw [hku]
  exact TLSCiphertext.seal_eq_tlsRecordSealBssl cipher keys seq
    { content := [24, 0, 0, 1, req.toUInt8], type := .handshake, zeros := 0 }

/-- Exact byte-for-byte equality between `rfc8446CloseNotifyRecord` and `Spec.tlsRecordSealBssl`
of `[1, 0]` (`ctype = 21`, matching `Tls13Both.bsslTls13CloseNotifySpec`). -/
public theorem rfc8446CloseNotifyRecord_eq (cipher : CipherSuite) (keys : TrafficKeys)
    (seq : UInt64) :
    rfc8446CloseNotifyRecord cipher keys seq =
      Spec.tlsRecordSealBssl cipher keys seq [1, 0] ssl3RtAlert 0 :=
  TLSCiphertext.seal_eq_tlsRecordSealBssl cipher keys seq
    { content := RfcAlert.closeNotify.encode, type := .alert, zeros := 0 }

/-- Exact byte-for-byte equality between `rfc8446FatalAlertRecord` and `Spec.tlsRecordSealBssl`
of `[2, desc]` (`ctype = 21`, matching `Tls13Both.bsslTls13FailEmitSpec`,
`HandshakeClient.failEmitBytes`, and `Tls13Server.srvFailEmitBytes`). -/
public theorem rfc8446FatalAlertRecord_eq (cipher : CipherSuite) (keys : TrafficKeys)
    (seq : UInt64) (desc : AlertDescription) :
    rfc8446FatalAlertRecord cipher keys seq desc =
      Spec.tlsRecordSealBssl cipher keys seq [2, desc.toUInt8] ssl3RtAlert 0 :=
  TLSCiphertext.seal_eq_tlsRecordSealBssl cipher keys seq
    { content := (RfcAlert.fatal desc).encode, type := .alert, zeros := 0 }

/-- Exact byte-for-byte equality between `rfc8446ClientFinishedFlight` and the exact client
second-flight wire bytes specified in `Tls13Client.hsSfDeriveAppSpec` +
`HandshakeClient.cwSealClientFinSpec`. -/
public theorem rfc8446ClientFinishedFlight_eq (cipher : CipherSuite) (clientHsKeys : TrafficKeys)
    (includeCcs includeEmptyCert : Bool) (verifyData : List UInt8)
    (hlen : verifyData.length < 256) :
    rfc8446ClientFinishedFlight cipher clientHsKeys includeCcs includeEmptyCert verifyData =
      (if includeCcs then Ssl.HandshakeClient.ccsRecordBytes else []) ++
        Crypto.Tls13.tls13RecordSeal cipher clientHsKeys 0
          ((if includeEmptyCert then Ssl.Tls13Client.emptyClientCertMsg else []) ++
            ([20, 0, 0, UInt8.ofNat verifyData.length] ++ verifyData))
          ssl3RtHandshake 0 := by
  dsimp only [rfc8446ClientFinishedFlight]
  rw [TLSCiphertext.sealRaw_eq_tls13RecordSeal,
    RfcFinished.encodeMessage_eq_shortHeader verifyData hlen]
  rfl

/-- Exact byte-for-byte equality between `rfc8446ServerFullFlight` and the complete 1-RTT server
flight specified in `Tls13Server.bsslSrvSendFlightSpec`
(`SH || CCS? || Seal(EE) || Seal(Cert) || Seal(CV) || Seal(Fin)`). -/
public theorem rfc8446ServerFullFlight_eq (cipher : CipherSuite) (serverHsKeys : TrafficKeys)
    (grp cipherBits : BitVec 16) (sid rand32 pubX25519 pubP256 certDer sig64 sfin : List UInt8)
    (includeCcs : Bool)
    (hsid : sid.length ≤ 32) (hrand : rand32.length = 32)
    (hpubX : pubX25519.length = 32) (hpubP : pubP256.length = 65)
    (hsig : sig64.length = 64) :
    let g : UInt16 := if grp == 0x0017#16 then namedGroupSecp256r1 else namedGroupX25519
    let pub : List UInt8 := if grp == 0x0017#16 then pubP256 else pubX25519
    let sh : RfcServerHello :=
      { legacy_version := ssl3VersionTls12
        random := rand32
        legacy_session_id_echo := sid
        cipher_suite := UInt16.ofBitVec cipherBits
        legacy_compression_method := 0x00
        extensions :=
          [ extSupportedVersionsServer tls13Version
          , extKeyShareServer { group := g, key_exchange := pub } ] }
    rfc8446ServerFullFlight cipher serverHsKeys sh includeCcs
      RfcEncryptedExtensions.empty (RfcCertificate.single certDer)
      (RfcCertificateVerify.mk sigAlgEd25519 sig64) (RfcFinished.mk sfin) =
      Ssl.Tls13Server.emitShRecBytes grp cipherBits false sid rand32 pubX25519 pubP256 ++
        (if includeCcs then Ssl.Tls13Server.ccsRecordBytes else []) ++
        Crypto.Tls13.tls13RecordSeal cipher serverHsKeys 0
          Ssl.Tls13Server.srvEeMsgBytes ssl3RtHandshake 0 ++
        Crypto.Tls13.tls13RecordSeal cipher serverHsKeys 1
          (Ssl.Tls13Server.srvCertMsgBytes certDer) ssl3RtHandshake 0 ++
        Crypto.Tls13.tls13RecordSeal cipher serverHsKeys 2
          (Ssl.Tls13Server.srvCvMsgBytes sig64) ssl3RtHandshake 0 ++
        Crypto.Tls13.tls13RecordSeal cipher serverHsKeys 3
          (Ssl.Tls13Server.srvFinMsgBytes sfin) ssl3RtHandshake 0 := by
  intro g pub sh
  dsimp only [rfc8446ServerFullFlight]
  rw [RfcServerHello.encodeRecord_eq_emitShRecBytes grp cipherBits sid rand32 pubX25519 pubP256
        hsid hrand hpubX hpubP,
      RfcCertificate.single_encodeMessage_eq_srvCertMsgBytes certDer,
      RfcCertificateVerify.ed25519_encodeMessage_eq_srvCvMsgBytes sig64 hsig]
  rfl

/-! ## 5. Transport Stream Framing & Byte-Conservation Bridges (§5.1 & §4) -/

private theorem splitStreamAux_eq_splitTlsRecordsAux :
    ∀ fuel (buf : List UInt8),
      (match TLSPlaintext.splitStreamAux bsslMaxEncryptedLen buf fuel with
       | .ok recs rem => Ssl.HandshakeClient.TlsRecSplitResult.ok recs rem
       | .overflow recs rem => Ssl.HandshakeClient.TlsRecSplitResult.overflow recs rem) =
        Ssl.HandshakeClient.splitTlsRecordsAux buf fuel
  | 0, _ => rfl
  | fuel + 1, buf => by
    dsimp only [TLSPlaintext.splitStreamAux, Ssl.HandshakeClient.splitTlsRecordsAux]
    by_cases h1 : buf.length < 5
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (decodeU16BE ((buf.drop 3).take 2)).getD 0 > bsslMaxEncryptedLen
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : 5 + (decodeU16BE ((buf.drop 3).take 2)).getD 0 > buf.length
        · simp only [h3, ↓reduceIte]
        · simp only [h3, ↓reduceIte]
          have ih := splitStreamAux_eq_splitTlsRecordsAux fuel
            (buf.drop (5 + (decodeU16BE ((buf.drop 3).take 2)).getD 0))
          cases h : TLSPlaintext.splitStreamAux bsslMaxEncryptedLen
              (buf.drop (5 + (decodeU16BE ((buf.drop 3).take 2)).getD 0)) fuel with
          | ok rest rem =>
            rw [h] at ih
            rw [← ih]
          | overflow rest rem =>
            rw [h] at ih
            rw [← ih]

/-- Exact equivalence between `TransportStream.splitStream` (`maxBodyLen = 16704`) and
`HandshakeClient.splitTlsRecords` across every transport byte buffer. -/
public theorem TransportStream.splitStream_eq_splitTlsRecords (buf : List UInt8) :
    (match TransportStream.splitStream buf bsslMaxEncryptedLen with
     | .ok recs rem => Ssl.HandshakeClient.TlsRecSplitResult.ok recs rem
     | .overflow recs rem => Ssl.HandshakeClient.TlsRecSplitResult.overflow recs rem) =
      Ssl.HandshakeClient.splitTlsRecords buf :=
  splitStreamAux_eq_splitTlsRecordsAux buf.length buf

private theorem splitStreamAux_eq_splitSrvRecordsAux :
    ∀ fuel (buf : List UInt8),
      (match TLSPlaintext.splitStreamAux bsslMaxEncryptedLen buf fuel with
       | .ok recs rem => Ssl.Tls13Server.SrvRecSplitResult.ok recs rem
       | .overflow recs rem => Ssl.Tls13Server.SrvRecSplitResult.overflow recs rem) =
        Ssl.Tls13Server.splitSrvRecordsAux buf fuel
  | 0, _ => rfl
  | fuel + 1, buf => by
    dsimp only [TLSPlaintext.splitStreamAux, Ssl.Tls13Server.splitSrvRecordsAux]
    by_cases h1 : buf.length < 5
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (decodeU16BE ((buf.drop 3).take 2)).getD 0 > bsslMaxEncryptedLen
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : 5 + (decodeU16BE ((buf.drop 3).take 2)).getD 0 > buf.length
        · simp only [h3, ↓reduceIte]
        · simp only [h3, ↓reduceIte]
          have ih := splitStreamAux_eq_splitSrvRecordsAux fuel
            (buf.drop (5 + (decodeU16BE ((buf.drop 3).take 2)).getD 0))
          cases h : TLSPlaintext.splitStreamAux bsslMaxEncryptedLen
              (buf.drop (5 + (decodeU16BE ((buf.drop 3).take 2)).getD 0)) fuel with
          | ok rest rem =>
            rw [h] at ih
            rw [← ih]
          | overflow rest rem =>
            rw [h] at ih
            rw [← ih]

/-- Exact equivalence between `TransportStream.splitStream` (`maxBodyLen = 16704`) and
`Tls13Server.splitSrvRecords` across every transport byte buffer. -/
public theorem TransportStream.splitStream_eq_splitSrvRecords (buf : List UInt8) :
    (match TransportStream.splitStream buf bsslMaxEncryptedLen with
     | .ok recs rem => Ssl.Tls13Server.SrvRecSplitResult.ok recs rem
     | .overflow recs rem => Ssl.Tls13Server.SrvRecSplitResult.overflow recs rem) =
      Ssl.Tls13Server.splitSrvRecords buf :=
  splitStreamAux_eq_splitSrvRecordsAux buf.length buf

private theorem splitStreamAux_conserves_bytes (maxBodyLen : Nat) :
    ∀ fuel (buf : List UInt8),
      (match TLSPlaintext.splitStreamAux maxBodyLen buf fuel with
       | .ok recs rem => recs.flatten ++ rem
       | .overflow recs rem => recs.flatten ++ rem) = buf
  | 0, buf => by simp [TLSPlaintext.splitStreamAux]
  | fuel + 1, buf => by
    dsimp only [TLSPlaintext.splitStreamAux]
    by_cases h1 : buf.length < 5
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (decodeU16BE ((buf.drop 3).take 2)).getD 0 > maxBodyLen
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : 5 + (decodeU16BE ((buf.drop 3).take 2)).getD 0 > buf.length
        · simp [h3]
        · simp only [h3, ↓reduceIte]
          have ih := splitStreamAux_conserves_bytes maxBodyLen fuel
            (buf.drop (5 + (decodeU16BE ((buf.drop 3).take 2)).getD 0))
          cases h : TLSPlaintext.splitStreamAux maxBodyLen
              (buf.drop (5 + (decodeU16BE ((buf.drop 3).take 2)).getD 0)) fuel with
          | ok rest rem =>
            rw [h] at ih
            simp only [List.flatten_cons, List.append_assoc, ih, List.take_append_drop]
          | overflow rest rem =>
            rw [h] at ih
            simp only [List.flatten_cons, List.append_assoc, ih, List.take_append_drop]

/-- Transport-stream byte-conservation theorem (RFC 8446 §5.1): splitting ANY transport byte
stream into TLS records + remainder preserves EVERY SINGLE BYTE (`records.flatten ++ remainder
= buf`), whether framing succeeds or halts on record overflow. -/
public theorem TransportStream.splitStream_conserves_bytes (buf : List UInt8)
    (maxBodyLen : Nat) :
    (match TransportStream.splitStream buf maxBodyLen with
     | .ok recs rem => recs.flatten ++ rem
     | .overflow recs rem => recs.flatten ++ rem) = buf :=
  splitStreamAux_conserves_bytes maxBodyLen buf.length buf

private theorem splitFramedStreamAux_eq_splitHsMsgsAux (buffered : Bool) (cap : Nat) :
    ∀ fuel (stream : List UInt8),
      (match HandshakeMessage.splitFramedStreamAux buffered cap stream fuel with
       | .ok msgs rem => Ssl.HandshakeClient.HsMsgSplitResult.ok msgs rem
       | .err msgs al =>
         Ssl.HandshakeClient.HsMsgSplitResult.err msgs (BitVec.ofNat 32 al.toUInt8.toNat)) =
        Ssl.HandshakeClient.splitHsMsgsAux buffered cap stream fuel
  | 0, _ => rfl
  | fuel + 1, stream => by
    dsimp only [HandshakeMessage.splitFramedStreamAux, Ssl.HandshakeClient.splitHsMsgsAux]
    cases buffered with
    | true =>
      simp only [↓reduceIte]
      by_cases h1 : stream.length < 4
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : 4 + (decodeU24BE ((stream.drop 1).take 3)).getD 0 > cap
        · simp only [h2, ↓reduceIte]; rfl
        · simp only [h2, ↓reduceIte]
          by_cases h3 : 4 + (decodeU24BE ((stream.drop 1).take 3)).getD 0 > stream.length
          · simp only [h3, ↓reduceIte]
          · simp only [h3, ↓reduceIte]
            have ih := splitFramedStreamAux_eq_splitHsMsgsAux true cap fuel
              (stream.drop (4 + (decodeU24BE ((stream.drop 1).take 3)).getD 0))
            cases h : HandshakeMessage.splitFramedStreamAux true cap
                (stream.drop (4 + (decodeU24BE ((stream.drop 1).take 3)).getD 0)) fuel with
            | ok rest rem =>
              rw [h] at ih
              rw [← ih]
            | err rest al =>
              rw [h] at ih
              rw [← ih]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h0 : stream.isEmpty with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : stream.length < 4
        · simp only [h1, ↓reduceIte]; rfl
        · simp only [h1, ↓reduceIte]
          by_cases h2 : 4 + (decodeU24BE ((stream.drop 1).take 3)).getD 0 > stream.length
          · simp only [h2, ↓reduceIte]; rfl
          · simp only [h2, ↓reduceIte]
            have ih := splitFramedStreamAux_eq_splitHsMsgsAux false cap fuel
              (stream.drop (4 + (decodeU24BE ((stream.drop 1).take 3)).getD 0))
            cases h : HandshakeMessage.splitFramedStreamAux false cap
                (stream.drop (4 + (decodeU24BE ((stream.drop 1).take 3)).getD 0)) fuel with
            | ok rest rem =>
              rw [h] at ih
              rw [← ih]
            | err rest al =>
              rw [h] at ih
              rw [← ih]

/-- Exact equivalence between `HandshakeMessage.splitFramedStream` and
`HandshakeClient.splitHsMsgs` in both buffered and strict-direct modes. -/
public theorem HandshakeMessage.splitFramedStream_eq_splitHsMsgs (buffered : Bool) (cap : Nat)
    (stream : List UInt8) :
    (match HandshakeMessage.splitFramedStream buffered cap stream with
     | .ok msgs rem => Ssl.HandshakeClient.HsMsgSplitResult.ok msgs rem
     | .err msgs al =>
       Ssl.HandshakeClient.HsMsgSplitResult.err msgs (BitVec.ofNat 32 al.toUInt8.toNat)) =
      Ssl.HandshakeClient.splitHsMsgs buffered cap stream :=
  splitFramedStreamAux_eq_splitHsMsgsAux buffered cap stream.length stream

/-! ## 6. Kernel-Verified RFC 8446 / RFC 8448 Concrete Wire KATs (`by decide`) -/

/-- Kernel-verified concrete RFC 8446 wire checks:
- middlebox-compatibility CCS record = `[20, 3, 3, 0, 1, 1]` (§D.4),
- plaintext fatal `decode_error(50)` alert record = `[21, 3, 3, 0, 2, 2, 50]` (§6),
- empty client `Certificate` = `[11, 0, 0, 4, 0, 0, 0, 0]` (§4.4.2),
- `KeyUpdate(update_requested)` = `[24, 0, 0, 1, 1]` (§4.6.3),
- `ClientHello` CH1 record header uses `0x0301` vs CH2 `0x0303` (§5.1). -/
public theorem kat_rfc8446_wire_framings :
    compatChangeCipherSpecRecord = [20, 3, 3, 0, 1, 1] ∧
    (RfcAlert.fatal .decode_error).plaintextRecord = [21, 3, 3, 0, 2, 2, 50] ∧
    RfcCertificate.empty.encodeMessage = [11, 0, 0, 4, 0, 0, 0, 0] ∧
    (RfcKeyUpdate.mk .update_requested).encodeMessage = [24, 0, 0, 1, 1] ∧
    (let ch : RfcClientHello :=
      { random := List.replicate 32 0xaa
        legacy_session_id := []
        cipher_suites := [tlsCipherAes128GcmSha256]
        extensions := [extSupportedVersionsClient [tls13Version]] }
     (ch.encodeRecord false).take 3 = [22, 3, 1] ∧
     (ch.encodeRecord true).take 3 = [22, 3, 3]) := by
  decide

/-- Kernel-verified RFC 8448 §3 Client Finished message, record AAD, and per-record nonce
vectors (`by decide`): verifies `RfcFinished`, `tls13RecordAad`, `tls13PerRecordNonce`, and
`TransportStream.splitStream` on concrete RFC 8448 §3 byte strings. -/
public theorem kat_rfc8448_wire_vectors :
    (RfcFinished.mk Crypto.Tls13.rfc8448ExpectedClientVerifyData).encodeMessage =
      Crypto.Tls13.rfc8448ClientFinishedMsg ∧
    tls13RecordAad (Crypto.Tls13.rfc8448ClientAppPt.length + 1 + 16) =
      Crypto.Tls13.rfc8448ClientAppRec0Expected.take 5 ∧
    tls13PerRecordNonce Crypto.Tls13.rfc8448ExpectedKeySchedule.clientAppKeys.iv 1 =
      HmacHkdf.hexToBytes "5b78923dee08579033e523d8" ∧
    TransportStream.splitStream
        (compatChangeCipherSpecRecord ++ Crypto.Tls13.rfc8448ClientAppRec0Expected ++
          [0x17, 0x03]) =
      .ok [compatChangeCipherSpecRecord, Crypto.Tls13.rfc8448ClientAppRec0Expected]
        [0x17, 0x03] := by
  decide

/-! ## 7. `#assert_std3` Axiom Audits (Every `public theorem`) -/

#assert_std3 TLSPlaintext.encode_decode
#assert_std3 TLSInnerPlaintext.encode_decode
#assert_std3 TLSInnerPlaintext.scanReverse_eq_unpad
#assert_std3 RfcAlert.encode_decode
#assert_std3 HandshakeMessage.encode_decode
#assert_std3 TLSCiphertext.sealRaw_eq_tls13RecordSeal
#assert_std3 TLSCiphertext.seal_eq_tlsRecordSealBssl
#assert_std3 TLSCiphertext.open_eq_tlsRecordOpenBssl
#assert_std3 TLSCiphertext.openWire_eq_tlsRecordOpenBsslWire
#assert_std3 TLSCiphertext.open_seal_roundtrip
#assert_std3 compatChangeCipherSpecRecord_eq_bssl
#assert_std3 RfcAlert.plaintextRecord_eq_plainFatalAlert
#assert_std3 RfcClientHello.encodeMessage_eq_buildClientHelloMsg
#assert_std3 RfcClientHello.encodeRecord_eq_buildClientHelloRecBytes
#assert_std3 RfcServerHello.encodeRecord_eq_emitShRecBytes
#assert_std3 RfcHelloRetryRequest.encodeRecord_eq_emitShRecBytes
#assert_std3 RfcEncryptedExtensions.empty_encodeMessage_eq_srvEeMsgBytes
#assert_std3 RfcCertificate.empty_encodeMessage_eq_emptyClientCertMsg
#assert_std3 RfcCertificate.single_encodeMessage_eq_srvCertMsgBytes
#assert_std3 RfcCertificateVerify.ed25519_encodeMessage_eq_srvCvMsgBytes
#assert_std3 RfcFinished.encodeMessage_eq_srvFinMsgBytes
#assert_std3 RfcFinished.encodeMessage_eq_shortHeader
#assert_std3 rfc8446AppDataRecord_eq
#assert_std3 rfc8446KeyUpdateRecord_eq
#assert_std3 rfc8446CloseNotifyRecord_eq
#assert_std3 rfc8446FatalAlertRecord_eq
#assert_std3 rfc8446ClientFinishedFlight_eq
#assert_std3 rfc8446ServerFullFlight_eq
#assert_std3 TransportStream.splitStream_eq_splitTlsRecords
#assert_std3 TransportStream.splitStream_eq_splitSrvRecords
#assert_std3 TransportStream.splitStream_conserves_bytes
#assert_std3 HandshakeMessage.splitFramedStream_eq_splitHsMsgs
#assert_std3 kat_rfc8446_wire_framings
#assert_std3 kat_rfc8448_wire_vectors

end LeanQbe.T.Examples.BoringSsl.Spec.Rfc8446
