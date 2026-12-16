/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Base

/-!
# RFC 8446 TLS 1.3 Wire-Format Specification (`BoringSsl.Ref.Rfc8446`)

Self-contained, pure `[P-Ref]` specification (`0` theorems/tactics, `0` `meta import`, ONLY
standard Lean + `Ref.Base`) written to read top-to-bottom like **RFC 8446** so any reader
familiar with the TLS 1.3 RFC can audit every single byte sent or received on the transport:

1. **Presentation-Language Vector Framing (RFC 8446 §3.4)**:
   `vecU8` (`<0..2^8-1>`), `vecU16` (`<0..2^16-1>`), and `vecU24` (`<0..2^24-1>`).
2. **Record Layer Framing (RFC 8446 §5.1, §5.2, §5.4, & Appendix D.4)**:
   `ContentType`, `TLSPlaintext` (`encode`, `decode`, `splitStream`), `TransportStream`,
   `TLSInnerPlaintext` (`encode`, `scanReverse`, `decode`), and `compatChangeCipherSpecRecord`.
3. **Alert Protocol (RFC 8446 §6)**:
   `AlertLevel`, `AlertDescription`, and `RfcAlert` (`encode`, `decode`, `plaintextRecord`).
4. **Handshake Framing & Extensions (RFC 8446 §4 & §4.2)**:
   `HandshakeType`, `HandshakeMessage` (`encode`, `decode`, `splitMessages`, `splitFramedStream`),
   `Extension`, `KeyShareEntry`, and named builders (`extSupportedVersionsClient`,
   `extSupportedVersionsServer`, `extSupportedGroups`, `extSignatureAlgorithms`,
   `extKeyShareClient`, `extKeyShareServer`, `extKeyShareHrr`, `extServerName`, `extAlpn`,
   `extCookie`).
5. **Handshake Messages (RFC 8446 §4.1.2–§4.6.3)**:
   `RfcClientHello` (§4.1.2, CH1 `0x0301` vs CH2 `0x0303`), `RfcServerHello` (§4.1.3),
   `RfcHelloRetryRequest` (§4.1.4), `RfcEncryptedExtensions` (§4.3.1), `RfcCertificate` (§4.4.2,
   incl. empty client cert `[0, 0, 0, 0]`), `RfcCertificateVerify` (§4.4.3), `RfcFinished`
   (§4.4.4), and `RfcKeyUpdate` / `KeyUpdateRequest` (§4.6.3).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446

@[expose] public section

open LeanQbe.T.Examples.BoringSsl.Ref

/-! ## 1. Presentation-Language Variable-Length Vectors (RFC 8446 §3.4) -/

/-- RFC 8446 §3.4 1-byte length-prefixed vector (`opaque v<0..2^8-1>`). -/
def vecU8 (bs : List UInt8) : List UInt8 :=
  [UInt8.ofNat bs.length] ++ bs

/-- RFC 8446 §3.4 2-byte big-endian length-prefixed vector (`opaque v<0..2^16-1>`). -/
def vecU16 (bs : List UInt8) : List UInt8 :=
  encodeU16BE bs.length ++ bs

/-- RFC 8446 §3.4 3-byte big-endian length-prefixed vector (`opaque v<0..2^24-1>`). -/
def vecU24 (bs : List UInt8) : List UInt8 :=
  encodeU24BE bs.length ++ bs

/-- Legacy TLS 1.0 record version `0x0301` used for the initial `ClientHello` record
(RFC 8446 §5.1). -/
def tls10RecordVersion : UInt16 := 0x0301

/-! ## 2. Record Layer: `ContentType`, `TLSPlaintext`, & `TLSInnerPlaintext` (§5.1–§5.4) -/

/-- RFC 8446 §5.1 `ContentType` enum:
```
enum {
    change_cipher_spec(20),
    alert(21),
    handshake(22),
    application_data(23),
    (255)
} ContentType;
``` -/
inductive ContentType
  | change_cipher_spec
  | alert
  | handshake
  | application_data
  deriving DecidableEq, Repr

/-- Wire byte value of a `ContentType` (RFC 8446 §5.1). -/
def ContentType.toUInt8 : ContentType → UInt8
  | .change_cipher_spec => ssl3RtChangeCipherSpec
  | .alert => ssl3RtAlert
  | .handshake => ssl3RtHandshake
  | .application_data => ssl3RtApplicationData

/-- Decode a wire byte into a valid RFC 8446 §5.1 `ContentType`. -/
def ContentType.ofUInt8? : UInt8 → Option ContentType
  | 20 => some .change_cipher_spec
  | 21 => some .alert
  | 22 => some .handshake
  | 23 => some .application_data
  | _ => none

/-- RFC 8446 §5.1 `TLSPlaintext` record structure:
```
struct {
    ContentType type;
    ProtocolVersion legacy_record_version;
    uint16 length;
    opaque fragment[TLSPlaintext.length];
} TLSPlaintext;
``` -/
structure TLSPlaintext where
  type : ContentType
  legacy_record_version : UInt16
  fragment : List UInt8
  deriving DecidableEq, Repr

/-- Serialize a `TLSPlaintext` record to wire bytes (`5`-byte header + `fragment`, RFC 8446 §5.1).
-/
def TLSPlaintext.encode (rec : TLSPlaintext) : List UInt8 :=
  [rec.type.toUInt8] ++ encodeU16BE rec.legacy_record_version.toNat ++
    encodeU16BE rec.fragment.length ++ rec.fragment

/-- Parse a single complete `TLSPlaintext` record from wire bytes (RFC 8446 §5.1), enforcing
exact fragment-length framing and a valid `ContentType`. -/
def TLSPlaintext.decode (wire : List UInt8) : Option TLSPlaintext :=
  match wire with
  | ct :: vHi :: vLo :: lHi :: lLo :: rest =>
    match ContentType.ofUInt8? ct with
    | none => none
    | some ty =>
      let len := lHi.toNat * 256 + lLo.toNat
      if rest.length == len then
        some
          { type := ty
            legacy_record_version := UInt16.ofNat (vHi.toNat * 256 + vLo.toNat)
            fragment := rest }
      else none
  | _ => none

/-- Result of framing a raw transport byte stream into complete TLS wire records (RFC 8446 §5.1):
- `.ok records remainder`: `records` are all complete framed records at the front of the stream
  and `remainder` is any incomplete trailing fragment waiting for more transport bytes;
- `.overflow records remainder`: `records` preceded a record whose 16-bit header length exceeds
  the configured maximum record body length (`maxBodyLen`). -/
inductive RecordStreamSplit
  | ok (records : List (List UInt8)) (remainder : List UInt8)
  | overflow (records : List (List UInt8)) (remainder : List UInt8)
  deriving DecidableEq, Repr

/-- Fuel-bounded transport-stream record splitter (RFC 8446 §5.1). -/
def TLSPlaintext.splitStreamAux (maxBodyLen : Nat) (stream : List UInt8) :
    Nat → RecordStreamSplit
  | 0 => .ok [] stream
  | fuel + 1 =>
    if stream.length < 5 then .ok [] stream
    else
      let fragLen := (decodeU16BE ((stream.drop 3).take 2)).getD 0
      if fragLen > maxBodyLen then .overflow [] stream
      else
        let recLen := 5 + fragLen
        if recLen > stream.length then .ok [] stream
        else
          let recBytes := stream.take recLen
          match TLSPlaintext.splitStreamAux maxBodyLen (stream.drop recLen) fuel with
          | .ok rest rem => .ok (recBytes :: rest) rem
          | .overflow rest rem => .overflow (recBytes :: rest) rem

/-- Split a raw transport byte stream into complete 5-byte-header TLS records (RFC 8446 §5.1),
rejecting any record whose header length exceeds `maxBodyLen` (default `bsslMaxEncryptedLen =
16704`, matching BoringSSL `SSL3_RT_MAX_ENCRYPTED_LENGTH`). -/
def TLSPlaintext.splitStream (stream : List UInt8)
    (maxBodyLen : Nat := bsslMaxEncryptedLen) : RecordStreamSplit :=
  TLSPlaintext.splitStreamAux maxBodyLen stream stream.length

/-- Transport-layer byte-stream framing namespace (RFC 8446 §5.1). -/
def TransportStream.splitStream (stream : List UInt8)
    (maxBodyLen : Nat := bsslMaxEncryptedLen) : RecordStreamSplit :=
  TLSPlaintext.splitStream stream maxBodyLen

/-- RFC 8446 §5.2 `TLSInnerPlaintext` structure encrypted inside a `TLSCiphertext`:
```
struct {
    opaque content[TLSPlaintext.length];
    ContentType type;
    uint8 zeros[length_of_padding];
} TLSInnerPlaintext;
``` -/
structure TLSInnerPlaintext where
  content : List UInt8
  type : ContentType
  zeros : Nat := 0
  deriving DecidableEq, Repr

/-- Encode a `TLSInnerPlaintext` (`content || [type] || 0^zeros`, RFC 8446 §5.2 & §5.4). -/
def TLSInnerPlaintext.encode (inner : TLSInnerPlaintext) : List UInt8 :=
  inner.content ++ [inner.type.toUInt8] ++ List.replicate inner.zeros 0

/-- RFC 8446 §5.4 reverse zero-padding scan: scans from the end toward the beginning to find the
last non-zero octet `rawType`, returning `(content, rawType, zeros)`, or `none` if the buffer is
empty or consists solely of zero octets. -/
def TLSInnerPlaintext.scanReverse : List UInt8 → Option (List UInt8 × UInt8 × Nat)
  | [] => none
  | b :: rest =>
    match TLSInnerPlaintext.scanReverse rest with
    | some (content, ct, z) => some (b :: content, ct, z)
    | none => if b == 0 then none else some ([], b, rest.length)

/-- Decode a decrypted `TLSInnerPlaintext` buffer via RFC 8446 §5.4 reverse zero-padding scan,
recovering `content`, `type`, and padding length `zeros`. -/
def TLSInnerPlaintext.decode (bytes : List UInt8) : Option TLSInnerPlaintext :=
  match TLSInnerPlaintext.scanReverse bytes with
  | some (content, rawCt, zeros) =>
    (ContentType.ofUInt8? rawCt).map fun ty =>
      { content := content, type := ty, zeros := zeros }
  | none => none

/-- RFC 8446 Appendix D.4 middlebox-compatibility `ChangeCipherSpec` record
(`[20, 3, 3, 0, 1, 1]`): `type = change_cipher_spec(20)`, `legacy_record_version = 0x0303`,
`length = 1`, `fragment = [0x01]`. -/
def compatChangeCipherSpecRecord : List UInt8 :=
  TLSPlaintext.encode
    { type := .change_cipher_spec
      legacy_record_version := ssl3VersionTls12
      fragment := [0x01] }

/-! ## 3. Alert Protocol (RFC 8446 §6) -/

/-- RFC 8446 §6 `AlertLevel` enum:
```
enum { warning(1), fatal(2), (255) } AlertLevel;
``` -/
inductive AlertLevel
  | warning
  | fatal
  deriving DecidableEq, Repr

def AlertLevel.toUInt8 : AlertLevel → UInt8
  | .warning => 1
  | .fatal => 2

def AlertLevel.ofUInt8? : UInt8 → Option AlertLevel
  | 1 => some .warning
  | 2 => some .fatal
  | _ => none

/-- RFC 8446 §6 `AlertDescription` enum covering all standard TLS 1.3 alert codes plus an
extensibility escape hatch `.other` for arbitrary wire alert codes. -/
inductive AlertDescription
  | close_notify
  | unexpected_message
  | bad_record_mac
  | record_overflow
  | handshake_failure
  | bad_certificate
  | unsupported_certificate
  | certificate_revoked
  | certificate_expired
  | certificate_unknown
  | illegal_parameter
  | unknown_ca
  | access_denied
  | decode_error
  | decrypt_error
  | protocol_version
  | insufficient_security
  | internal_error
  | inappropriate_fallback
  | user_canceled
  | missing_extension
  | unsupported_extension
  | unrecognized_name
  | bad_certificate_status_response
  | unknown_psk_identity
  | certificate_required
  | no_application_protocol
  | other (code : UInt8)
  deriving DecidableEq, Repr

/-- Wire byte value of an RFC 8446 §6 `AlertDescription`. -/
def AlertDescription.toUInt8 : AlertDescription → UInt8
  | .close_notify => sslAdCloseNotify
  | .unexpected_message => sslAdUnexpectedMessage
  | .bad_record_mac => sslAdBadRecordMac
  | .record_overflow => sslAdRecordOverflow
  | .handshake_failure => sslAdHandshakeFailure
  | .bad_certificate => sslAdBadCertificate
  | .unsupported_certificate => 43
  | .certificate_revoked => 44
  | .certificate_expired => 45
  | .certificate_unknown => 46
  | .illegal_parameter => sslAdIllegalParameter
  | .unknown_ca => 48
  | .access_denied => 49
  | .decode_error => sslAdDecodeError
  | .decrypt_error => sslAdDecryptError
  | .protocol_version => sslAdProtocolVersion
  | .insufficient_security => 71
  | .internal_error => sslAdInternalError
  | .inappropriate_fallback => 86
  | .user_canceled => 90
  | .missing_extension => sslAdMissingExtension
  | .unsupported_extension => sslAdUnsupportedExtension
  | .unrecognized_name => 112
  | .bad_certificate_status_response => 113
  | .unknown_psk_identity => 115
  | .certificate_required => sslAdCertificateRequired
  | .no_application_protocol => 120
  | .other code => code

/-- Decode a wire byte into an RFC 8446 §6 `AlertDescription`. -/
def AlertDescription.ofUInt8 : UInt8 → AlertDescription
  | 0 => .close_notify
  | 10 => .unexpected_message
  | 20 => .bad_record_mac
  | 22 => .record_overflow
  | 40 => .handshake_failure
  | 42 => .bad_certificate
  | 43 => .unsupported_certificate
  | 44 => .certificate_revoked
  | 45 => .certificate_expired
  | 46 => .certificate_unknown
  | 47 => .illegal_parameter
  | 48 => .unknown_ca
  | 49 => .access_denied
  | 50 => .decode_error
  | 51 => .decrypt_error
  | 70 => .protocol_version
  | 71 => .insufficient_security
  | 80 => .internal_error
  | 86 => .inappropriate_fallback
  | 90 => .user_canceled
  | 109 => .missing_extension
  | 110 => .unsupported_extension
  | 112 => .unrecognized_name
  | 113 => .bad_certificate_status_response
  | 115 => .unknown_psk_identity
  | 116 => .certificate_required
  | 120 => .no_application_protocol
  | code => .other code

/-- RFC 8446 §6 `Alert` message:
```
struct {
    AlertLevel level;
    AlertDescription description;
} Alert;
``` -/
structure RfcAlert where
  level : AlertLevel
  description : AlertDescription
  deriving DecidableEq, Repr

/-- Convenience constructor for `Alert(warning, close_notify)` (RFC 8446 §6.1). -/
def RfcAlert.closeNotify : RfcAlert :=
  { level := .warning, description := .close_notify }

/-- Convenience constructor for `Alert(fatal, desc)` (RFC 8446 §6.2). -/
def RfcAlert.fatal (desc : AlertDescription) : RfcAlert :=
  { level := .fatal, description := desc }

/-- 2-byte wire encoding `[level, description]` (RFC 8446 §6). -/
def RfcAlert.encode (al : RfcAlert) : List UInt8 :=
  [al.level.toUInt8, al.description.toUInt8]

/-- Parse a 2-byte alert payload `[level, description]` (RFC 8446 §6). -/
def RfcAlert.decode : List UInt8 → Option RfcAlert
  | [lvl, desc] =>
    (AlertLevel.ofUInt8? lvl).map fun l =>
      { level := l, description := AlertDescription.ofUInt8 desc }
  | _ => none

/-- 7-byte plaintext alert record `[21, 3, 3, 0, 2, level, desc]` sent before encryption keys
are active (RFC 8446 §5.1 & §6). -/
def RfcAlert.plaintextRecord (al : RfcAlert) : List UInt8 :=
  TLSPlaintext.encode
    { type := .alert
      legacy_record_version := ssl3VersionTls12
      fragment := al.encode }

/-! ## 4. Handshake Message Framing (RFC 8446 §4) -/

/-- RFC 8446 §4 `HandshakeType` enum:
```
enum {
    client_hello(1),
    server_hello(2),
    new_session_ticket(4),
    end_of_early_data(5),
    encrypted_extensions(8),
    certificate(11),
    certificate_request(13),
    certificate_verify(15),
    finished(20),
    key_update(24),
    message_hash(254),
    (255)
} HandshakeType;
``` -/
inductive HandshakeType
  | client_hello
  | server_hello
  | new_session_ticket
  | end_of_early_data
  | encrypted_extensions
  | certificate
  | certificate_request
  | certificate_verify
  | finished
  | key_update
  | message_hash
  deriving DecidableEq, Repr

/-- Wire byte value of an RFC 8446 §4 `HandshakeType`. -/
def HandshakeType.toUInt8 : HandshakeType → UInt8
  | .client_hello => tls3MtClientHello
  | .server_hello => tls3MtServerHello
  | .new_session_ticket => tls3MtNewSessionTicket
  | .end_of_early_data => tls3MtEndOfEarlyData
  | .encrypted_extensions => tls3MtEncryptedExtensions
  | .certificate => tls3MtCertificate
  | .certificate_request => tls3MtCertificateRequest
  | .certificate_verify => tls3MtCertificateVerify
  | .finished => tls3MtFinished
  | .key_update => tls3MtKeyUpdate
  | .message_hash => tls3MtMessageHash

/-- Decode a wire byte into an RFC 8446 §4 `HandshakeType`. -/
def HandshakeType.ofUInt8? : UInt8 → Option HandshakeType
  | 1 => some .client_hello
  | 2 => some .server_hello
  | 4 => some .new_session_ticket
  | 5 => some .end_of_early_data
  | 8 => some .encrypted_extensions
  | 11 => some .certificate
  | 13 => some .certificate_request
  | 15 => some .certificate_verify
  | 20 => some .finished
  | 24 => some .key_update
  | 254 => some .message_hash
  | _ => none

/-- RFC 8446 §4 `Handshake` framing wrapper:
```
struct {
    HandshakeType msg_type;    /* handshake type */
    uint24 length;             /* remaining bytes in message */
    opaque body[Handshake.length];
} Handshake;
``` -/
structure HandshakeMessage where
  msg_type : HandshakeType
  body : List UInt8
  deriving DecidableEq, Repr

/-- Serialize a handshake message as `[msg_type] ++ uint24(body.length) ++ body` (RFC 8446 §4). -/
def HandshakeMessage.encode (msg : HandshakeMessage) : List UInt8 :=
  [msg.msg_type.toUInt8] ++ encodeU24BE msg.body.length ++ msg.body

/-- Parse a single complete handshake message from wire bytes (RFC 8446 §4). -/
def HandshakeMessage.decode (wire : List UInt8) : Option HandshakeMessage :=
  match wire with
  | mt :: l0 :: l1 :: l2 :: rest =>
    match HandshakeType.ofUInt8? mt with
    | none => none
    | some ty =>
      let len := l0.toNat * 65536 + l1.toNat * 256 + l2.toNat
      if rest.length == len then some { msg_type := ty, body := rest } else none
  | _ => none

/-- Fuel-bounded parser splitting a byte stream of concatenated RFC 8446 §4 `Handshake` messages
into `(messages, trailingRemainder)`. -/
def HandshakeMessage.splitMessagesAux (stream : List UInt8) :
    Nat → List (List UInt8) × List UInt8
  | 0 => ([], stream)
  | fuel + 1 =>
    if stream.length < 4 then ([], stream)
    else
      let bodyLen := (decodeU24BE ((stream.drop 1).take 3)).getD 0
      let msgLen := 4 + bodyLen
      if msgLen > stream.length then ([], stream)
      else
        let msg := stream.take msgLen
        let (rest, rem) := HandshakeMessage.splitMessagesAux (stream.drop msgLen) fuel
        (msg :: rest, rem)

/-- Split a handshake payload byte stream into all complete 4-byte-framed handshake messages plus
any incomplete trailing fragment (RFC 8446 §4 & §5.1 coalescing/fragmentation). -/
def HandshakeMessage.splitMessages (stream : List UInt8) : List (List UInt8) × List UInt8 :=
  HandshakeMessage.splitMessagesAux stream stream.length

/-- Result of splitting a handshake byte stream with explicit RFC 8446 alert codes on truncation
or buffer-capacity overflow (matching buffered vs direct reassembly). -/
inductive HsStreamSplit
  | ok (messages : List (List UInt8)) (remainder : List UInt8)
  | err (messages : List (List UInt8)) (alert : AlertDescription)
  deriving DecidableEq, Repr

/-- Fuel-bounded handshake stream splitter supporting buffered reassembly (capacity `cap`) and
strict direct framing (`buffered = false`, rejecting partial trailing messages with
`decode_error`). -/
def HandshakeMessage.splitFramedStreamAux (buffered : Bool) (cap : Nat) (stream : List UInt8) :
    Nat → HsStreamSplit
  | 0 => .ok [] stream
  | fuel + 1 =>
    if buffered then
      if stream.length < 4 then .ok [] stream
      else
        let ml := (decodeU24BE ((stream.drop 1).take 3)).getD 0
        if 4 + ml > cap then .err [] .illegal_parameter
        else if 4 + ml > stream.length then .ok [] stream
        else
          let msg := stream.take (4 + ml)
          match HandshakeMessage.splitFramedStreamAux true cap (stream.drop (4 + ml)) fuel with
          | .ok rest rem => .ok (msg :: rest) rem
          | .err rest al => .err (msg :: rest) al
    else
      if stream.isEmpty then .ok [] []
      else if stream.length < 4 then .err [] .decode_error
      else
        let ml := (decodeU24BE ((stream.drop 1).take 3)).getD 0
        if 4 + ml > stream.length then .err [] .decode_error
        else
          let msg := stream.take (4 + ml)
          match HandshakeMessage.splitFramedStreamAux false cap (stream.drop (4 + ml)) fuel with
          | .ok rest rem => .ok (msg :: rest) rem
          | .err rest al => .err (msg :: rest) al

/-- Split a handshake stream in buffered or strict-direct mode (RFC 8446 §4). -/
def HandshakeMessage.splitFramedStream (buffered : Bool) (cap : Nat) (stream : List UInt8) :
    HsStreamSplit :=
  HandshakeMessage.splitFramedStreamAux buffered cap stream stream.length

/-! ## 5. Extensions & Named Builders (RFC 8446 §4.2, RFC 6066 §3, RFC 7301 §3.1) -/

/-- RFC 8446 §4.2 `ExtensionType` wire constants. -/
def extTypeServerName : UInt16 := 0x0000
def extTypeSupportedGroups : UInt16 := 0x000a
def extTypeSignatureAlgorithms : UInt16 := 0x000d
def extTypeAlpn : UInt16 := 0x0010
def extTypeSupportedVersions : UInt16 := 0x002b
def extTypeCookie : UInt16 := 0x002c
def extTypeKeyShare : UInt16 := 0x0033

/-- RFC 8446 §4.2 `Extension` structure:
```
struct {
    ExtensionType extension_type;
    opaque extension_data<0..2^16-1>;
} Extension;
``` -/
structure Extension where
  extension_type : UInt16
  extension_data : List UInt8
  deriving DecidableEq, Repr

/-- Serialize a single `Extension` (`uint16(type) ++ vecU16(data)`, RFC 8446 §4.2). -/
def Extension.encode (ext : Extension) : List UInt8 :=
  encodeU16BE ext.extension_type.toNat ++ vecU16 ext.extension_data

/-- RFC 8446 §4.2.1 `supported_versions` extension for `ClientHello`
(`ProtocolVersion versions<2..254>`). -/
def extSupportedVersionsClient (versions : List UInt16) : Extension :=
  { extension_type := extTypeSupportedVersions
    extension_data := vecU8 (versions.flatMap fun v => encodeU16BE v.toNat) }

/-- RFC 8446 §4.2.1 `supported_versions` extension for `ServerHello` / `HelloRetryRequest`
(`ProtocolVersion selected_version`). -/
def extSupportedVersionsServer (selectedVersion : UInt16) : Extension :=
  { extension_type := extTypeSupportedVersions
    extension_data := encodeU16BE selectedVersion.toNat }

/-- RFC 8446 §4.2.7 `supported_groups` extension (`NamedGroup named_group_list<2..2^16-1>`). -/
def extSupportedGroups (groups : List UInt16) : Extension :=
  { extension_type := extTypeSupportedGroups
    extension_data := vecU16 (groups.flatMap fun g => encodeU16BE g.toNat) }

/-- RFC 8446 §4.2.3 `signature_algorithms` extension
(`SignatureScheme supported_signature_algorithms<2..2^16-2>`). -/
def extSignatureAlgorithms (schemes : List UInt16) : Extension :=
  { extension_type := extTypeSignatureAlgorithms
    extension_data := vecU16 (schemes.flatMap fun s => encodeU16BE s.toNat) }

/-- RFC 8446 §4.2.8 `KeyShareEntry`:
```
struct {
    NamedGroup group;
    opaque key_exchange<1..2^16-1>;
} KeyShareEntry;
``` -/
structure KeyShareEntry where
  group : UInt16
  key_exchange : List UInt8
  deriving DecidableEq, Repr

/-- Serialize a `KeyShareEntry` (`uint16(group) ++ vecU16(key_exchange)`). -/
def KeyShareEntry.encode (entry : KeyShareEntry) : List UInt8 :=
  encodeU16BE entry.group.toNat ++ vecU16 entry.key_exchange

/-- RFC 8446 §4.2.8 `key_share` extension for `ClientHello`
(`KeyShareEntry client_shares<0..2^16-1>`). -/
def extKeyShareClient (clientShares : List KeyShareEntry) : Extension :=
  { extension_type := extTypeKeyShare
    extension_data := vecU16 (clientShares.flatMap KeyShareEntry.encode) }

/-- RFC 8446 §4.2.8 `key_share` extension for `ServerHello` (`KeyShareEntry server_share`). -/
def extKeyShareServer (serverShare : KeyShareEntry) : Extension :=
  { extension_type := extTypeKeyShare
    extension_data := serverShare.encode }

/-- RFC 8446 §4.2.8 `key_share` extension for `HelloRetryRequest`
(`NamedGroup selected_group`). -/
def extKeyShareHrr (selectedGroup : UInt16) : Extension :=
  { extension_type := extTypeKeyShare
    extension_data := encodeU16BE selectedGroup.toNat }

/-- RFC 6066 §3 `server_name` (SNI) extension with single `host_name(0)` entry:
`ServerNameList = vecU16([0x00] ++ vecU16(hostName))`. -/
def extServerName (hostName : List UInt8) : Extension :=
  { extension_type := extTypeServerName
    extension_data := vecU16 ([0x00] ++ vecU16 hostName) }

/-- Encode a list of ALPN protocol identifiers into RFC 7301 §3.1 wire format
(`opaque ProtocolName<1..2^8-1>` concatenated). -/
def encodeAlpnProtocols (protocols : List (List UInt8)) : List UInt8 :=
  protocols.flatMap vecU8

/-- RFC 7301 §3.1 `application_layer_protocol_negotiation` (ALPN) extension wrapping a
pre-formatted `protocol_name_list` wire buffer (`vecU16(protocolNameList)`). -/
def extAlpn (protocolNameList : List UInt8) : Extension :=
  { extension_type := extTypeAlpn
    extension_data := vecU16 protocolNameList }

/-- RFC 8446 §4.2.2 `cookie` extension (`opaque cookie<1..2^16-1>`). -/
def extCookie (cookie : List UInt8) : Extension :=
  { extension_type := extTypeCookie
    extension_data := vecU16 cookie }

/-! ## 6. Handshake Messages (RFC 8446 §4.1.2–§4.6.3) -/

/-- RFC 8446 §4.1.2 `ClientHello` message:
```
struct {
    ProtocolVersion legacy_version = 0x0303;    /* TLS v1.2 */
    Random random;                              /* opaque Random[32] */
    opaque legacy_session_id<0..32>;
    CipherSuite cipher_suites<2..2^16-2>;
    opaque legacy_compression_methods<1..2^8-1>;
    Extension extensions<8..2^16-1>;
} ClientHello;
``` -/
structure RfcClientHello where
  legacy_version : UInt16 := ssl3VersionTls12
  random : List UInt8
  legacy_session_id : List UInt8
  cipher_suites : List UInt16
  legacy_compression_methods : List UInt8 := [0x00]
  extensions : List Extension
  deriving DecidableEq, Repr

/-- Encode the `ClientHello` body (without the 4-byte `Handshake` header, RFC 8446 §4.1.2). -/
def RfcClientHello.encodeBody (ch : RfcClientHello) : List UInt8 :=
  let csBytes := ch.cipher_suites.flatMap fun c => encodeU16BE c.toNat
  let extBytes := ch.extensions.flatMap Extension.encode
  encodeU16BE ch.legacy_version.toNat ++
    ch.random ++
    vecU8 ch.legacy_session_id ++
    vecU16 csBytes ++
    vecU8 ch.legacy_compression_methods ++
    vecU16 extBytes

/-- Wrap a `ClientHello` body in its RFC 8446 §4 `Handshake` header (`client_hello(1)`). -/
def RfcClientHello.toHandshakeMessage (ch : RfcClientHello) : HandshakeMessage :=
  { msg_type := .client_hello, body := ch.encodeBody }

/-- Serialize a full `ClientHello` handshake message (`4`-byte header + body). -/
def RfcClientHello.encodeMessage (ch : RfcClientHello) : List UInt8 :=
  ch.toHandshakeMessage.encode

/-- Serialize a `ClientHello` as a `TLSPlaintext` record (RFC 8446 §5.1):
- Initial `ClientHello` (`isSecondClientHello = false`): `legacy_record_version = 0x0301`
  (TLS 1.0, for middlebox compatibility);
- Second `ClientHello` after `HelloRetryRequest` (`isSecondClientHello = true`):
  `legacy_record_version = 0x0303` (TLS 1.2). -/
def RfcClientHello.encodeRecord (ch : RfcClientHello) (isSecondClientHello : Bool := false) :
    List UInt8 :=
  let recVersion := if isSecondClientHello then ssl3VersionTls12 else tls10RecordVersion
  TLSPlaintext.encode
    { type := .handshake
      legacy_record_version := recVersion
      fragment := ch.encodeMessage }

/-- RFC 8446 §4.1.3 `ServerHello` message:
```
struct {
    ProtocolVersion legacy_version = 0x0303;    /* TLS v1.2 */
    Random random;                              /* opaque Random[32] */
    opaque legacy_session_id_echo<0..32>;
    CipherSuite cipher_suite;
    uint8 legacy_compression_method = 0;
    Extension extensions<6..2^16-1>;
} ServerHello;
``` -/
structure RfcServerHello where
  legacy_version : UInt16 := ssl3VersionTls12
  random : List UInt8
  legacy_session_id_echo : List UInt8
  cipher_suite : UInt16
  legacy_compression_method : UInt8 := 0x00
  extensions : List Extension
  deriving DecidableEq, Repr

/-- Encode the `ServerHello` body (without the 4-byte `Handshake` header, RFC 8446 §4.1.3). -/
def RfcServerHello.encodeBody (sh : RfcServerHello) : List UInt8 :=
  let extBytes := sh.extensions.flatMap Extension.encode
  encodeU16BE sh.legacy_version.toNat ++
    sh.random ++
    vecU8 sh.legacy_session_id_echo ++
    encodeU16BE sh.cipher_suite.toNat ++
    [sh.legacy_compression_method] ++
    vecU16 extBytes

/-- Wrap a `ServerHello` body in its RFC 8446 §4 `Handshake` header (`server_hello(2)`). -/
def RfcServerHello.toHandshakeMessage (sh : RfcServerHello) : HandshakeMessage :=
  { msg_type := .server_hello, body := sh.encodeBody }

/-- Serialize a full `ServerHello` handshake message (`4`-byte header + body). -/
def RfcServerHello.encodeMessage (sh : RfcServerHello) : List UInt8 :=
  sh.toHandshakeMessage.encode

/-- Serialize a `ServerHello` as a `TLSPlaintext` record (`legacy_record_version = 0x0303`,
RFC 8446 §4.1.3 & §5.1). -/
def RfcServerHello.encodeRecord (sh : RfcServerHello) : List UInt8 :=
  TLSPlaintext.encode
    { type := .handshake
      legacy_record_version := ssl3VersionTls12
      fragment := sh.encodeMessage }

/-- RFC 8446 §4.1.4 `HelloRetryRequest`: identical wire syntax to `ServerHello`, distinguished
by `random = SHA-256("HelloRetryRequest")` (`kHelloRetryRequest`) and a 2-byte `key_share`
carrying `selected_group` plus an optional `cookie` extension. -/
structure RfcHelloRetryRequest where
  legacy_session_id_echo : List UInt8
  cipher_suite : UInt16
  selected_group : UInt16
  cookie? : Option (List UInt8) := none
  deriving DecidableEq, Repr

/-- Convert an `RfcHelloRetryRequest` to its underlying `RfcServerHello` wire representation
(RFC 8446 §4.1.4). -/
def RfcHelloRetryRequest.toServerHello (hrr : RfcHelloRetryRequest) : RfcServerHello :=
  let cookieExts : List Extension :=
    match hrr.cookie? with
    | some c => [extCookie c]
    | none => []
  { legacy_version := ssl3VersionTls12
    random := kHelloRetryRequest
    legacy_session_id_echo := hrr.legacy_session_id_echo
    cipher_suite := hrr.cipher_suite
    legacy_compression_method := 0x00
    extensions :=
      [extSupportedVersionsServer tls13Version, extKeyShareHrr hrr.selected_group] ++ cookieExts }

/-- Serialize a full `HelloRetryRequest` handshake message (`4`-byte header + body). -/
def RfcHelloRetryRequest.encodeMessage (hrr : RfcHelloRetryRequest) : List UInt8 :=
  hrr.toServerHello.encodeMessage

/-- Serialize a `HelloRetryRequest` as a `TLSPlaintext` record (`legacy_record_version = 0x0303`,
RFC 8446 §4.1.4 & §5.1). -/
def RfcHelloRetryRequest.encodeRecord (hrr : RfcHelloRetryRequest) : List UInt8 :=
  hrr.toServerHello.encodeRecord

/-- RFC 8446 §4.3.1 `EncryptedExtensions` message:
```
struct {
    Extension extensions<0..2^16-1>;
} EncryptedExtensions;
``` -/
structure RfcEncryptedExtensions where
  extensions : List Extension := []
  deriving DecidableEq, Repr

/-- Empty `EncryptedExtensions` (`extensions = []`, wire message `[8, 0, 0, 2, 0, 0]`). -/
def RfcEncryptedExtensions.empty : RfcEncryptedExtensions :=
  { extensions := [] }

def RfcEncryptedExtensions.encodeBody (ee : RfcEncryptedExtensions) : List UInt8 :=
  vecU16 (ee.extensions.flatMap Extension.encode)

def RfcEncryptedExtensions.toHandshakeMessage (ee : RfcEncryptedExtensions) : HandshakeMessage :=
  { msg_type := .encrypted_extensions, body := ee.encodeBody }

def RfcEncryptedExtensions.encodeMessage (ee : RfcEncryptedExtensions) : List UInt8 :=
  ee.toHandshakeMessage.encode

/-- RFC 8446 §4.4.2 `CertificateEntry`:
```
struct {
    opaque cert_data<1..2^24-1>;
    Extension extensions<0..2^16-1>;
} CertificateEntry;
``` -/
structure RfcCertificateEntry where
  cert_data : List UInt8
  extensions : List Extension := []
  deriving DecidableEq, Repr

def RfcCertificateEntry.encode (entry : RfcCertificateEntry) : List UInt8 :=
  vecU24 entry.cert_data ++ vecU16 (entry.extensions.flatMap Extension.encode)

/-- RFC 8446 §4.4.2 `Certificate` message:
```
struct {
    opaque certificate_request_context<0..2^8-1>;
    CertificateEntry certificate_list<0..2^24-1>;
} Certificate;
``` -/
structure RfcCertificate where
  certificate_request_context : List UInt8 := []
  certificate_list : List RfcCertificateEntry := []
  deriving DecidableEq, Repr

/-- Empty client `Certificate` message sent when no client certificate is available
(RFC 8446 §4.4.2): body `[0, 0, 0, 0]`, wire message `[11, 0, 0, 4, 0, 0, 0, 0]`. -/
def RfcCertificate.empty : RfcCertificate :=
  { certificate_request_context := [], certificate_list := [] }

/-- Single-certificate server `Certificate` message with empty request context and no per-entry
extensions (RFC 8446 §4.4.2). -/
def RfcCertificate.single (certDer : List UInt8) : RfcCertificate :=
  { certificate_request_context := []
    certificate_list := [{ cert_data := certDer, extensions := [] }] }

def RfcCertificate.encodeBody (cert : RfcCertificate) : List UInt8 :=
  vecU8 cert.certificate_request_context ++
    vecU24 (cert.certificate_list.flatMap RfcCertificateEntry.encode)

def RfcCertificate.toHandshakeMessage (cert : RfcCertificate) : HandshakeMessage :=
  { msg_type := .certificate, body := cert.encodeBody }

def RfcCertificate.encodeMessage (cert : RfcCertificate) : List UInt8 :=
  cert.toHandshakeMessage.encode

/-- RFC 8446 §4.4.3 `CertificateVerify` message:
```
struct {
    SignatureScheme algorithm;
    opaque signature<0..2^16-1>;
} CertificateVerify;
``` -/
structure RfcCertificateVerify where
  algorithm : UInt16
  signature : List UInt8
  deriving DecidableEq, Repr

def RfcCertificateVerify.encodeBody (cv : RfcCertificateVerify) : List UInt8 :=
  encodeU16BE cv.algorithm.toNat ++ vecU16 cv.signature

def RfcCertificateVerify.toHandshakeMessage (cv : RfcCertificateVerify) : HandshakeMessage :=
  { msg_type := .certificate_verify, body := cv.encodeBody }

def RfcCertificateVerify.encodeMessage (cv : RfcCertificateVerify) : List UInt8 :=
  cv.toHandshakeMessage.encode

/-- RFC 8446 §4.4.4 `Finished` message:
```
struct {
    opaque verify_data[Hash.length];
} Finished;
``` -/
structure RfcFinished where
  verify_data : List UInt8
  deriving DecidableEq, Repr

def RfcFinished.toHandshakeMessage (fin : RfcFinished) : HandshakeMessage :=
  { msg_type := .finished, body := fin.verify_data }

def RfcFinished.encodeMessage (fin : RfcFinished) : List UInt8 :=
  fin.toHandshakeMessage.encode

/-- RFC 8446 §4.6.3 `KeyUpdateRequest` enum:
```
enum {
    update_not_requested(0),
    update_requested(1),
    (255)
} KeyUpdateRequest;
``` -/
inductive KeyUpdateRequest
  | update_not_requested
  | update_requested
  deriving DecidableEq, Repr

def KeyUpdateRequest.toUInt8 : KeyUpdateRequest → UInt8
  | .update_not_requested => 0
  | .update_requested => 1

def KeyUpdateRequest.ofUInt8? : UInt8 → Option KeyUpdateRequest
  | 0 => some .update_not_requested
  | 1 => some .update_requested
  | _ => none

/-- RFC 8446 §4.6.3 `KeyUpdate` post-handshake message:
```
struct {
    KeyUpdateRequest request_update;
} KeyUpdate;
``` -/
structure RfcKeyUpdate where
  request_update : KeyUpdateRequest
  deriving DecidableEq, Repr

def RfcKeyUpdate.toHandshakeMessage (ku : RfcKeyUpdate) : HandshakeMessage :=
  { msg_type := .key_update, body := [ku.request_update.toUInt8] }

def RfcKeyUpdate.encodeMessage (ku : RfcKeyUpdate) : List UInt8 :=
  ku.toHandshakeMessage.encode

end

end LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
