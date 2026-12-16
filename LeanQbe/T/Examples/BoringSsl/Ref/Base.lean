/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure BoringSSL TLS 1.3 Wire Constants, Enums, & Integer Codecs (`BoringSsl.Ref.Base`)

Self-contained (`0` `Spec`/`Proof`/`Src`/`Kraken` imports, `0` theorems/tactics, `[P-Ref]` clean)
foundation extracted from `BoringSsl.Spec`:
1. RFC 8446 / BoringSSL version, cipher-suite, named-group, signature-algorithm, handshake-type,
   record-type, limit, and `AlertDescription` constants (`include/openssl/ssl3.h`, `tls_record.cc`,
   `tls13_both.cc`).
2. `kHelloRetryRequest`, `kTls12DowngradeRandom`, `kTls11DowngradeRandom`, and
   `hasTls13DowngradeSentinel`.
3. Upstream state enums (`SslHsWait`, `ClientHsState`, `ServerHsState`) and `RecordOpenResult`.
4. Big-endian 16/24-bit wire helpers (`encodeU16BE`, `encodeU24BE`, `decodeU16BE`, `decodeU24BE`)
   and pure HRR policy checker `hrrPolicyAlert?`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Ref

@[expose] public section

/-! ## 1. Upstream BoringSSL Wire Constants -/

def ssl3VersionTls12 : UInt16 := 0x0303
def tls13Version : UInt16 := 0x0304

def tlsCipherAes128GcmSha256 : UInt16 := 0x1301
def tlsCipherAes256GcmSha384 : UInt16 := 0x1302
def tlsCipherChaCha20Poly1305Sha256 : UInt16 := 0x1303

def namedGroupSecp256r1 : UInt16 := 0x0017
def namedGroupX25519 : UInt16 := 0x001d

def sigAlgEcdsaSecp256r1Sha256 : UInt16 := 0x0403
def sigAlgRsaPssRsaeSha256 : UInt16 := 0x0804
def sigAlgRsaPssRsaeSha384 : UInt16 := 0x0805
def sigAlgEd25519 : UInt16 := 0x0807

def tls3MtClientHello : UInt8 := 1
def tls3MtServerHello : UInt8 := 2
def tls3MtNewSessionTicket : UInt8 := 4
def tls3MtEndOfEarlyData : UInt8 := 5
def tls3MtEncryptedExtensions : UInt8 := 8
def tls3MtCertificate : UInt8 := 11
def tls3MtCertificateRequest : UInt8 := 13
def tls3MtCertificateVerify : UInt8 := 15
def tls3MtFinished : UInt8 := 20
def tls3MtKeyUpdate : UInt8 := 24
def tls3MtMessageHash : UInt8 := 254

def ssl3RtChangeCipherSpec : UInt8 := 20
def ssl3RtAlert : UInt8 := 21
def ssl3RtHandshake : UInt8 := 22
def ssl3RtApplicationData : UInt8 := 23

/-- Maximum TLS 1.3 record plaintext (`SSL3_RT_MAX_PLAIN_LENGTH` = 16384). -/
def ssl3RtMaxPlainLen : Nat := 16384

/-- Pre-unpad decrypted `TLSInnerPlaintext` limit (`tls_record.cc:204-210`). -/
def tls13MaxInnerPlainLen : Nat := 16385

/-- RFC 8446 §5.2 maximum `TLSCiphertext.length` (`16384 + 256`). -/
def tls13MaxWireCipherLen : Nat := 16640

/-- BoringSSL `SSL3_RT_MAX_ENCRYPTED_LENGTH` (`16384 + 320`, `ssl3.h:100-103`). -/
def bsslMaxEncryptedLen : Nat := 16704

/-- Maximum consecutive peer `KeyUpdate` messages (`tls13_both.cc:41`). -/
def tls13MaxKeyUpdates : Nat := 32

/-- Upstream `AlertDescription` byte codes (`include/openssl/ssl3.h`, `tls_record.cc`). -/
def sslAdCloseNotify : UInt8 := 0
def sslAdUnexpectedMessage : UInt8 := 10
def sslAdBadRecordMac : UInt8 := 20
def sslAdRecordOverflow : UInt8 := 22
def sslAdHandshakeFailure : UInt8 := 40
def sslAdBadCertificate : UInt8 := 42
def sslAdIllegalParameter : UInt8 := 47
def sslAdDecodeError : UInt8 := 50
def sslAdDecryptError : UInt8 := 51
def sslAdProtocolVersion : UInt8 := 70
def sslAdInternalError : UInt8 := 80
def sslAdMissingExtension : UInt8 := 109
def sslAdUnsupportedExtension : UInt8 := 110
def sslAdCertificateRequired : UInt8 := 116

/-- BoringSSL `kHelloRetryRequest` (`SHA-256("HelloRetryRequest")`, `tls13_both.cc:43-47`). -/
def kHelloRetryRequest : List UInt8 :=
  [ 0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11,
    0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65, 0xb8, 0x91,
    0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e,
    0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8, 0x33, 0x9c ]

/-- RFC 8446 §4.1.3 TLS 1.2 & TLS 1.1/prior downgrade sentinels (`tls13_both.cc:50-53`). -/
def kTls12DowngradeRandom : List UInt8 :=
  [0x44, 0x4f, 0x57, 0x4e, 0x47, 0x52, 0x44, 0x01]

def kTls11DowngradeRandom : List UInt8 :=
  [0x44, 0x4f, 0x57, 0x4e, 0x47, 0x52, 0x44, 0x00]

/-! ## 2. Upstream State Enums & Record Result Type -/

/-- Upstream `enum ssl_hs_wait_t` (`ssl/internal.h:1691-1708`). -/
inductive SslHsWait
  | hsError
  | hsOk
  | hsReadServerHello
  | hsReadMessage
  | hsFlush
  | hsX509Lookup
  | hsPrivateKeyOp
  | hsCertificateVerify
  deriving DecidableEq, Repr

/-- Upstream `enum client_hs_state_t` (`ssl/tls13_client.cc:37-53`) + absorbing `hsDead`. -/
inductive ClientHsState
  | readHelloRetryRequest
  | sendSecondClientHello
  | readServerHello
  | readEncryptedExtensions
  | readCertificateRequest
  | readServerCertificate
  | readServerCertificateVerify
  | serverCertificateReverify
  | readServerFinished
  | sendEndOfEarlyData
  | sendClientEncryptedExtensions
  | sendClientCertificate
  | sendClientCertificateVerify
  | completeSecondFlight
  | done
  | hsDead
  deriving DecidableEq, Repr

def ClientHsState.toNat : ClientHsState → Nat
  | .readHelloRetryRequest => 0
  | .sendSecondClientHello => 1
  | .readServerHello => 2
  | .readEncryptedExtensions => 3
  | .readCertificateRequest => 4
  | .readServerCertificate => 5
  | .readServerCertificateVerify => 6
  | .serverCertificateReverify => 7
  | .readServerFinished => 8
  | .sendEndOfEarlyData => 9
  | .sendClientEncryptedExtensions => 10
  | .sendClientCertificate => 11
  | .sendClientCertificateVerify => 12
  | .completeSecondFlight => 13
  | .done => 14
  | .hsDead => 15

/-- Upstream `ssl/tls13_server.cc` `enum server_hs_state_t` (`BSSL-M4`). -/
inductive ServerHsState
  | srvReadClientHello
  | srvReadClientHelloAfterHrr
  | srvSendServerHello
  | srvSendServerFlight
  | srvReadClientFinished
  | srvDone
  | srvDead
  deriving DecidableEq, Repr

/-- Pure record-layer open outcome (`ssl/tls_record.cc`). -/
inductive RecordOpenResult
  | ok (content : List UInt8) (ctype : UInt8)
  | err (alert : UInt8)
  deriving DecidableEq, Repr

/-! ## 3. Big-Endian Wire Helpers & Pure Sentinel / HRR Policy Helpers -/

def encodeU16BE (n : Nat) : List UInt8 :=
  [UInt8.ofNat ((n / 256) % 256), UInt8.ofNat (n % 256)]

def encodeU24BE (n : Nat) : List UInt8 :=
  [UInt8.ofNat ((n / 65536) % 256), UInt8.ofNat ((n / 256) % 256), UInt8.ofNat (n % 256)]

def decodeU16BE : List UInt8 → Option Nat
  | [b0, b1] => some (b0.toNat * 256 + b1.toNat)
  | _ => none

def decodeU24BE : List UInt8 → Option Nat
  | [b0, b1, b2] => some (b0.toNat * 65536 + b1.toNat * 256 + b2.toNat)
  | _ => none

/-- Check RFC 8446 §4.1.3 TLS 1.2/1.1 downgrade sentinels in `ServerHello.random[24..32)`. -/
def hasTls13DowngradeSentinel (serverRandom : List UInt8) : Bool :=
  let tail := serverRandom.drop 24
  tail == kTls12DowngradeRandom || tail == kTls11DowngradeRandom

/-- HRR policy check matching `hs_sh_handle_hrr` (`Handshake.lean:397-438`). -/
def hrrPolicyAlert? (hrrSeen ch1Sent hasCookie : Bool) (group : UInt16)
    (ksLen cookieLen : Nat) : Option UInt8 :=
  if hrrSeen then some sslAdUnexpectedMessage
  else if ksLen != 0 || group != namedGroupX25519 then some sslAdIllegalParameter
  else if cookieLen > 126 then some sslAdIllegalParameter
  else if ch1Sent && !hasCookie then some sslAdIllegalParameter
  else none

end

end LeanQbe.T.Examples.BoringSsl.Ref
