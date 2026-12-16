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

/-!
# RFC 8446 §5.2–§5.3 Encrypted Record Layer & Handshake Flights (`Spec.Ref.Rfc8446Record`)

Pure `[P-Spec]` specification (`0` theorems/lemmas, `0` `meta import`, `0` `import all`, `0`
`Src`/`Proof` imports) expressing TLS 1.3 record protection, per-record nonce construction,
`TLSCiphertext` sealing/opening, and complete encrypted handshake & post-handshake wire records
directly in the vocabulary of **RFC 8446** (`Ref.Rfc8446`):

1. **Per-Record Nonce & AAD (RFC 8446 §5.2–§5.3)**:
   `tls13PerRecordNonce` (`iv XOR (0^4 || be64(seq))`) and `tls13RecordAad`
   (`[0x17, 0x03, 0x03] ++ u16(ciphertextLen)`).
2. **`TLSCiphertext` Record Protection (RFC 8446 §5.2–§5.4)**:
   `TLSCiphertext` structure, `TLSCiphertext.sealRaw`, checked `TLSCiphertext.seal`,
   `TLSCiphertext.open`, and wire-exact `TLSCiphertext.openWire`.
3. **Named RFC 8446 Encrypted Records & Transport Flights (RFC 8446 §2, §4.6.3, §5.2, §6, §D.4)**:
   - `rfc8446AppDataRecord` (encrypted `application_data`)
   - `rfc8446KeyUpdateRecord` (encrypted `Handshake(key_update, [req])`)
   - `rfc8446CloseNotifyRecord` (encrypted `Alert(warning, close_notify)`)
   - `rfc8446FatalAlertRecord` (encrypted `Alert(fatal, desc)`)
   - `rfc8446ClientFinishedFlight` (`compatCCS? ++ TLSCiphertext(EmptyCert? ++ Finished)`)
   - `rfc8446ServerFullFlight` (`ServerHello ++ compatCCS? ++ TLSCiphertext(EE, Cert, CV, Fin)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Rfc8446

@[expose] public section

open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446

/-! ## 1. RFC 8446 Cipher Suite & Traffic Keys Aliases (§7.1 / §7.3) -/

/-- RFC 8446 Appendix B.4 TLS 1.3 AEAD cipher suite (`TLS_AES_128_GCM_SHA256`,
`TLS_AES_256_GCM_SHA384`, or `TLS_CHACHA20_POLY1305_SHA256`). -/
abbrev CipherSuite := Crypto.Tls13.Tls13Cipher

/-- RFC 8446 §7.3 directional AEAD `(write_key, write_iv)` traffic key material. -/
abbrev TrafficKeys := Crypto.Tls13.Tls13TrafficKeys

/-! ## 2. Per-Record Nonce & Additional Authenticated Data (RFC 8446 §5.2–§5.3) -/

/-- RFC 8446 §5.3 per-record AEAD nonce:
The 64-bit record sequence number is encoded in network byte order (big-endian), padded on the
left with zeros to `iv_length` (`12` bytes), and XORed with the static `write_iv`. -/
def tls13PerRecordNonce (iv : List UInt8) (seq : UInt64) : List UInt8 :=
  Crypto.Tls13.tls13RecordNonce iv seq

/-- RFC 8446 §5.2 `TLSCiphertext` 5-byte additional authenticated data (AAD), which is identical
to the outer 5-byte record header:
`[application_data(23), 0x03, 0x03] ++ uint16(ciphertextLen)`. -/
def tls13RecordAad (ciphertextLen : Nat) : List UInt8 :=
  [ContentType.application_data.toUInt8] ++
    encodeU16BE ssl3VersionTls12.toNat ++
    encodeU16BE ciphertextLen

/-! ## 3. `TLSCiphertext` Seal & Open (RFC 8446 §5.2–§5.4) -/

/-- RFC 8446 §5.2 `TLSCiphertext` record structure:
```
struct {
    ContentType opaque_type = application_data; /* 23 */
    ProtocolVersion legacy_record_version = 0x0303; /* TLS v1.2 */
    uint16 length;
    opaque encrypted_record[TLSCiphertext.length];
} TLSCiphertext;
``` -/
structure TLSCiphertext where
  opaque_type : ContentType := .application_data
  legacy_record_version : UInt16 := ssl3VersionTls12
  encrypted_record : List UInt8
  deriving DecidableEq, Repr

/-- Serialize a `TLSCiphertext` structure to its 5-byte header plus `encrypted_record`. -/
def TLSCiphertext.encode (rec : TLSCiphertext) : List UInt8 :=
  TLSPlaintext.encode
    { type := rec.opaque_type
      legacy_record_version := rec.legacy_record_version
      fragment := rec.encrypted_record }

/-- Raw RFC 8446 §5.2 AEAD record encryption of a `TLSInnerPlaintext`:
1. Encode `innerBytes := inner.encode` (`content || [type] || 0^zeros`).
2. Compute `aad := tls13RecordAad (innerBytes.length + 16)` (16-byte AEAD tag).
3. Derive `nonce := tls13PerRecordNonce keys.iv seq`.
4. Seal `encrypted_record := AEAD-Encrypt(keys.key, nonce, aad, innerBytes)`.
5. Emit `aad ++ encrypted_record`. -/
def TLSCiphertext.sealRaw (cipher : CipherSuite) (keys : TrafficKeys) (seq : UInt64)
    (inner : TLSInnerPlaintext) : List UInt8 :=
  let innerBytes := inner.encode
  let aad := tls13RecordAad (innerBytes.length + 16)
  let nonce := tls13PerRecordNonce keys.iv seq
  let encrypted := Crypto.Tls13.tls13AeadSeal cipher keys.key nonce aad innerBytes
  aad ++ encrypted

/-- Checked RFC 8446 §5.2–§5.3 `TLSCiphertext` encryption enforcing:
- sequence number must not wrap (`seq < 2^64 - 1`, §5.3 → `internal_error(80)`),
- `TLSInnerPlaintext` length `≤ 16385` (`2^14 + 1`, §5.2 → `record_overflow(22)`). -/
def TLSCiphertext.seal (cipher : CipherSuite) (keys : TrafficKeys) (seq : UInt64)
    (inner : TLSInnerPlaintext) : Except UInt8 (List UInt8) :=
  if seq == UInt64.ofNat (2 ^ 64 - 1) then .error sslAdInternalError
  else if inner.encode.length > tls13MaxInnerPlainLen then .error sslAdRecordOverflow
  else .ok (TLSCiphertext.sealRaw cipher keys seq inner)

/-- RFC 8446 §5.2–§5.4 `TLSCiphertext` decryption, authentication, and reverse-zero unpadding:
- `< 5` bytes or body-length mismatch → `decode_error(50)`
- outer `opaque_type ≠ application_data(23)` → `unexpected_message(10)`
- outer `legacy_record_version ≠ 0x0303` → `protocol_version(70)`
- outer `TLSCiphertext.length > 16640` (`2^14 + 256`, §5.2) → `record_overflow(22)`
- `seq == 2^64 - 1` (§5.3) → `internal_error(80)`
- outer `TLSCiphertext.length < 17` → `decode_error(50)`
- AEAD authentication failure → `bad_record_mac(20)`
- decrypted `TLSInnerPlaintext.length > 16385` (`2^14 + 1`) → `record_overflow(22)`
- all-zero inner plaintext (no content-type byte) → `decrypt_error(51)`
- inner `change_cipher_spec(20)` or zero-length `alert(21)`/`handshake(22)` (§5.1) →
  `unexpected_message(10)`. -/
def TLSCiphertext.open (cipher : CipherSuite) (keys : TrafficKeys) (seq : UInt64)
    (wire : List UInt8) : RecordOpenResult :=
  match wire with
  | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
    let wireLen := b3.toNat * 256 + b4.toNat
    if b0 != ContentType.application_data.toUInt8 then .err sslAdUnexpectedMessage
    else if b1 != 0x03 || b2 != 0x03 then .err sslAdProtocolVersion
    else if rest.length != wireLen then .err sslAdDecodeError
    else if wireLen > tls13MaxWireCipherLen then .err sslAdRecordOverflow
    else if seq == UInt64.ofNat (2 ^ 64 - 1) then .err sslAdInternalError
    else if wireLen < 17 then .err sslAdDecodeError
    else
      let nonce := tls13PerRecordNonce keys.iv seq
      let aad := [b0, b1, b2, b3, b4]
      match Crypto.Tls13.tls13AeadOpen cipher keys.key nonce aad rest with
      | none => .err sslAdBadRecordMac
      | some innerBytes =>
        if innerBytes.length > tls13MaxInnerPlainLen then .err sslAdRecordOverflow
        else match TLSInnerPlaintext.scanReverse innerBytes with
          | none => .err sslAdDecryptError
          | some (content, ctype, _) =>
            if ctype == ContentType.change_cipher_spec.toUInt8 then
              .err sslAdUnexpectedMessage
            else if (ctype == ContentType.alert.toUInt8 ||
                     ctype == ContentType.handshake.toUInt8) && content.isEmpty then
              .err sslAdUnexpectedMessage
            else .ok content ctype
  | _ => .err sslAdDecodeError

/-- Wire-exact variant of `TLSCiphertext.open` matching BoringSSL's `tlsRecordOpenBsslWire`
(`5 + wireLen > 16640`, `wireLen == 16` decrypts to empty inner plaintext → `decrypt_error(51)`
if the AEAD tag authenticates, or `bad_record_mac(20)` otherwise). -/
def TLSCiphertext.openWire (cipher : CipherSuite) (keys : TrafficKeys) (seq : UInt64)
    (wire : List UInt8) : RecordOpenResult :=
  match wire with
  | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
    let wireLen := b3.toNat * 256 + b4.toNat
    if b0 != ContentType.application_data.toUInt8 then .err sslAdUnexpectedMessage
    else if b1 != 0x03 || b2 != 0x03 then .err sslAdProtocolVersion
    else if rest.length != wireLen || wireLen < 16 then .err sslAdDecodeError
    else if 5 + wireLen > tls13MaxWireCipherLen then .err sslAdRecordOverflow
    else if seq == UInt64.ofNat (2 ^ 64 - 1) then .err sslAdInternalError
    else if wireLen - 16 > tls13MaxInnerPlainLen then .err sslAdRecordOverflow
    else
      let nonce := tls13PerRecordNonce keys.iv seq
      let aad := [b0, b1, b2, b3, b4]
      match Crypto.Tls13.tls13AeadOpen cipher keys.key nonce aad rest with
      | none => .err sslAdBadRecordMac
      | some innerBytes =>
        match TLSInnerPlaintext.scanReverse innerBytes with
        | none => .err sslAdDecryptError
        | some (content, ctype, _) =>
          if ctype == ContentType.change_cipher_spec.toUInt8 then
            .err sslAdUnexpectedMessage
          else if (ctype == ContentType.alert.toUInt8 ||
                   ctype == ContentType.handshake.toUInt8) && content.isEmpty then
            .err sslAdUnexpectedMessage
          else .ok content ctype
  | _ => .err sslAdDecodeError

/-! ## 4. Named RFC 8446 Encrypted Records & Transport Flights (§2, §4.6.3, §5.2, §6, §D.4) -/

/-- RFC 8446 §5.2 encrypted `application_data` record (`TLSCiphertext.seal` of `plaintext`). -/
def rfc8446AppDataRecord (cipher : CipherSuite) (keys : TrafficKeys) (seq : UInt64)
    (plaintext : List UInt8) (padZeros : Nat := 0) : Except UInt8 (List UInt8) :=
  TLSCiphertext.seal cipher keys seq
    { content := plaintext, type := .application_data, zeros := padZeros }

/-- RFC 8446 §4.6.3 encrypted `KeyUpdate` post-handshake record (`27` bytes with `0` padding):
`TLSCiphertext.seal` of `Handshake(key_update(24), [request_update])`. -/
def rfc8446KeyUpdateRecord (cipher : CipherSuite) (keys : TrafficKeys) (seq : UInt64)
    (req : KeyUpdateRequest) : Except UInt8 (List UInt8) :=
  TLSCiphertext.seal cipher keys seq
    { content := (RfcKeyUpdate.mk req).encodeMessage, type := .handshake, zeros := 0 }

/-- RFC 8446 §6.1 encrypted `close_notify` closure alert record (`24` bytes):
`TLSCiphertext.seal` of `Alert(warning(1), close_notify(0))`. -/
def rfc8446CloseNotifyRecord (cipher : CipherSuite) (keys : TrafficKeys) (seq : UInt64) :
    Except UInt8 (List UInt8) :=
  TLSCiphertext.seal cipher keys seq
    { content := RfcAlert.closeNotify.encode, type := .alert, zeros := 0 }

/-- RFC 8446 §6.2 encrypted fatal alert record (`24` bytes):
`TLSCiphertext.seal` of `Alert(fatal(2), desc)`. -/
def rfc8446FatalAlertRecord (cipher : CipherSuite) (keys : TrafficKeys) (seq : UInt64)
    (desc : AlertDescription) : Except UInt8 (List UInt8) :=
  TLSCiphertext.seal cipher keys seq
    { content := (RfcAlert.fatal desc).encode, type := .alert, zeros := 0 }

/-- RFC 8446 §2 / §4.4.4 / §D.4 client second flight transmitted on the wire:
1. Optional middlebox-compatibility `ChangeCipherSpec` record (`[20, 3, 3, 0, 1, 1]`),
2. Single `TLSCiphertext` record sealed under `client_handshake_traffic_secret` at `seq = 0`
   carrying optional empty client `Certificate` (`[11, 0, 0, 4, 0, 0, 0, 0]`) concatenated with
   client `Finished` (`[20, 0, 0, len] ++ verify_data`). -/
def rfc8446ClientFinishedFlight (cipher : CipherSuite) (clientHsKeys : TrafficKeys)
    (includeCcs includeEmptyCert : Bool) (verifyData : List UInt8) : List UInt8 :=
  let ccsPrefix := if includeCcs then compatChangeCipherSpecRecord else []
  let hsPayload :=
    (if includeEmptyCert then RfcCertificate.empty.encodeMessage else []) ++
      (RfcFinished.mk verifyData).encodeMessage
  ccsPrefix ++
    TLSCiphertext.sealRaw cipher clientHsKeys 0
      { content := hsPayload, type := .handshake, zeros := 0 }

/-- RFC 8446 §2 / §4.1.3 / §4.3–§4.4 / §D.4 complete 1-RTT server handshake flight transmitted
on the wire:
1. Plaintext `ServerHello` record (`TLSPlaintext`, `legacy_record_version = 0x0303`),
2. Optional middlebox-compatibility `ChangeCipherSpec` record (`[20, 3, 3, 0, 1, 1]`),
3. Encrypted `EncryptedExtensions` record (`TLSCiphertext`, `seq = 0`),
4. Encrypted `Certificate` record (`TLSCiphertext`, `seq = 1`),
5. Encrypted `CertificateVerify` record (`TLSCiphertext`, `seq = 2`),
6. Encrypted `Finished` record (`TLSCiphertext`, `seq = 3`). -/
def rfc8446ServerFullFlight (cipher : CipherSuite) (serverHsKeys : TrafficKeys)
    (sh : RfcServerHello) (includeCcs : Bool)
    (ee : RfcEncryptedExtensions) (cert : RfcCertificate)
    (cv : RfcCertificateVerify) (fin : RfcFinished) : List UInt8 :=
  let ccsPrefix := if includeCcs then compatChangeCipherSpecRecord else []
  sh.encodeRecord ++
    ccsPrefix ++
    TLSCiphertext.sealRaw cipher serverHsKeys 0
      { content := ee.encodeMessage, type := .handshake, zeros := 0 } ++
    TLSCiphertext.sealRaw cipher serverHsKeys 1
      { content := cert.encodeMessage, type := .handshake, zeros := 0 } ++
    TLSCiphertext.sealRaw cipher serverHsKeys 2
      { content := cv.encodeMessage, type := .handshake, zeros := 0 } ++
    TLSCiphertext.sealRaw cipher serverHsKeys 3
      { content := fin.encodeMessage, type := .handshake, zeros := 0 }

end

end LeanQbe.T.Examples.BoringSsl.Spec.Rfc8446
