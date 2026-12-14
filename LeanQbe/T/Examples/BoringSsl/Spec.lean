/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.Crypto.Ed25519.Spec
public import LeanQbe.T.Examples.Crypto.Sha512.Spec
meta import LeanQbe.T.Examples.Crypto.Tls13.Spec
meta import LeanQbe.T.Examples.Crypto.Ed25519.Spec
meta import LeanQbe.T.Examples.Crypto.Sha512.Spec

/-!
# Upstream-Faithful BoringSSL TLS 1.3 Pure Specification (`BoringSsl.Spec`)

Self-contained (`0` IR/ISA imports, `<= std3`) pure mathematical specification matching upstream
BoringSSL (`ssl/tls13_client.cc`, `ssl/tls13_both.cc`, `ssl/tls13_enc.cc`, `ssl/handshake.cc`,
`ssl/ssl_transcript.cc`, `ssl/ssl_aead_ctx.cc`, `ssl/tls_record.cc`):
1. Upstream constants, `AlertDescription`, `HandshakeType`, `SslHsWait`, and `ClientHsState`
   (all 15 `client_hs_state_t` states + absorbing `hsDead`).
2. `BoringTranscript` (`SSLTranscript`: initial buffer, rolling hash, `updateForHelloRetryRequest`
   `[0xFE, 0x00, 0x00, hashLen] || oldHash`).
3. `Tls13KsState` (`tls13_enc.cc`: dynamic-`ikm` `advanceKeySchedule`, `deriveHandshakeSecrets`,
   `deriveApplicationSecrets`, `rotateTrafficKey` `"traffic upd"`, `deriveResumptionSecret`,
   `finishedMac`).
4. `tlsRecordSealBssl` / `tlsRecordOpenBssl` (`tls_record.cc`: pre-unpad
   `TLSInnerPlaintext ≤ 16385`, wire ciphertext `≤ 16640`, `seq < 2^64 - 1`, `DECRYPT_ERROR=51`).
5. Wire-format codecs (`ClientHello`, `ServerHello` + §4.1.3 downgrade sentinels + HRR,
   `EncryptedExtensions`, `Certificate`, §4.4.3 single-NUL `CertificateVerify` input, `Finished`,
   `KeyUpdate`) and `tls13ClientStep` state machine with `ssl_dead_absorbing` and
   `ssl_fail_closed_zeroizes` theorems + `by decide` KATs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec

@[expose] public section

open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13

/-! ## 1. Upstream BoringSSL Wire Constants & State Enums -/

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
  HmacHkdf.hexToBytes "cf21ad74e59a6111be1d8c021e65b891c2a211167abb8c5e079e09e2c8a8339c"

/-- RFC 8446 §4.1.3 TLS 1.2 & TLS 1.1/prior downgrade sentinels (`tls13_both.cc:50-53`). -/
def kTls12DowngradeRandom : List UInt8 :=
  [0x44, 0x4f, 0x57, 0x4e, 0x47, 0x52, 0x44, 0x01]

def kTls11DowngradeRandom : List UInt8 :=
  [0x44, 0x4f, 0x57, 0x4e, 0x47, 0x52, 0x44, 0x00]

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

def cipherFromId? (id : UInt16) : Option Tls13Cipher :=
  if id == tlsCipherAes128GcmSha256 then some .aes128GcmSha256
  else if id == tlsCipherAes256GcmSha384 then some .aes256GcmSha384
  else if id == tlsCipherChaCha20Poly1305Sha256 then some .chacha20Poly1305Sha256
  else none

def cipherToId : Tls13Cipher → UInt16
  | .aes128GcmSha256 => tlsCipherAes128GcmSha256
  | .aes256GcmSha384 => tlsCipherAes256GcmSha384
  | .chacha20Poly1305Sha256 => tlsCipherChaCha20Poly1305Sha256

/-! ## 2. Upstream `SSLTranscript` & `tls13_enc.cc` Key Schedule -/

/-- Pure specification of BoringSSL `SSLTranscript` (`ssl/ssl_transcript.cc`). -/
structure BoringTranscript where
  hashAlg? : Option Tls13Hash
  messages : List UInt8
  deriving DecidableEq, Repr

def BoringTranscript.empty : BoringTranscript :=
  ⟨none, []⟩

def BoringTranscript.initHash (t : BoringTranscript) (h : Tls13Hash) : BoringTranscript :=
  { t with hashAlg? := some h }

def BoringTranscript.update (t : BoringTranscript) (msg : List UInt8) : BoringTranscript :=
  { t with messages := t.messages ++ msg }

/-- RFC 8446 §4.4.1 / `SSLTranscript::UpdateForHelloRetryRequest` (`ssl_transcript.cc:121-139`). -/
def BoringTranscript.updateForHrr (t : BoringTranscript) : Option BoringTranscript :=
  match t.hashAlg? with
  | none => none
  | some h =>
    let oldHash := h.hash t.messages
    let hdr : List UInt8 := [tls3MtMessageHash, 0x00, 0x00, UInt8.ofNat h.digestLen]
    some { hashAlg? := some h, messages := hdr ++ oldHash }

def BoringTranscript.getHash (t : BoringTranscript) : Option (List UInt8) :=
  t.hashAlg?.map fun h => h.hash t.messages

theorem BoringTranscript.getHash_length {t : BoringTranscript} {h : Tls13Hash} {d : List UInt8}
    (halg : t.hashAlg? = some h) (hget : t.getHash = some d) :
    d.length = h.digestLen := by
  simp [BoringTranscript.getHash, halg] at hget
  subst hget
  exact h.hash_length t.messages

def labelTrafficUpd : List UInt8 := CbsCbb.asciiBytes "traffic upd"

/-- Incremental `SSL_HANDSHAKE` key-schedule state matching `ssl/tls13_enc.cc`. -/
structure Tls13KsState where
  cipher : Tls13Cipher
  secret : List UInt8
  earlyTrafficSecret : List UInt8
  clientHsSecret : List UInt8
  serverHsSecret : List UInt8
  clientTrafficSecret0 : List UInt8
  serverTrafficSecret0 : List UInt8
  exporterSecret : List UInt8
  resumptionMasterSecret : List UInt8
  readTrafficSecret : List UInt8
  writeTrafficSecret : List UInt8
  deriving DecidableEq, Repr

/-- `tls13_init_key_schedule` (`tls13_enc.cc:65-73`). -/
def ksInit (c : Tls13Cipher) (pskOpt : Option (List UInt8)) : Tls13KsState :=
  let h := c.hash
  let z := List.replicate h.digestLen 0
  let psk := pskOpt.getD z
  { cipher := c
    secret := h.hkdfExtract z psk
    earlyTrafficSecret := []
    clientHsSecret := []
    serverHsSecret := []
    clientTrafficSecret0 := []
    serverTrafficSecret0 := []
    exporterSecret := []
    resumptionMasterSecret := []
    readTrafficSecret := []
    writeTrafficSecret := [] }

/-- `tls13_advance_key_schedule` (`tls13_enc.cc:139-149`), supporting arbitrary `ikm` length. -/
def ksAdvance (st : Tls13KsState) (ikm : List UInt8) : Tls13KsState :=
  let h := st.cipher.hash
  let derived := hkdfExpandLabel h st.secret labelDerived h.emptyHash h.digestLen
  { st with secret := h.hkdfExtract derived ikm }

/-- `tls13_derive_handshake_secrets` (`tls13_enc.cc:361-375`). -/
def ksDeriveHandshake (st : Tls13KsState) (chShHash : List UInt8) : Tls13KsState :=
  let h := st.cipher.hash
  let chs := deriveSecret h st.secret labelClientHsTraffic chShHash
  let shs := deriveSecret h st.secret labelServerHsTraffic chShHash
  { st with
    clientHsSecret := chs
    serverHsSecret := shs
    writeTrafficSecret := chs
    readTrafficSecret := shs }

/-- `tls13_derive_application_secrets` (`tls13_enc.cc:377-393`). -/
def ksDeriveApplication (st : Tls13KsState) (chSfHash : List UInt8) : Tls13KsState :=
  let h := st.cipher.hash
  let cap := deriveSecret h st.secret labelClientAppTraffic chSfHash
  let sap := deriveSecret h st.secret labelServerAppTraffic chSfHash
  let exp := deriveSecret h st.secret labelExpMaster chSfHash
  { st with
    clientTrafficSecret0 := cap
    serverTrafficSecret0 := sap
    exporterSecret := exp }

/-- `tls13_derive_resumption_secret` (`tls13_enc.cc:414-416`). -/
def ksDeriveResumption (st : Tls13KsState) (chCfHash : List UInt8) : Tls13KsState :=
  let h := st.cipher.hash
  { st with resumptionMasterSecret := deriveSecret h st.secret labelResMaster chCfHash }

/-- `tls13_rotate_traffic_key` (`tls13_enc.cc:397-410`): `"traffic upd"` ratchet. -/
def rotateTrafficSecret (h : Tls13Hash) (secret : List UInt8) : List UInt8 :=
  hkdfExpandLabel h secret labelTrafficUpd [] h.digestLen

theorem rotateTrafficSecret_length (h : Tls13Hash) (secret : List UInt8) :
    (rotateTrafficSecret h secret).length = h.digestLen :=
  hkdfExpandLabel_length h secret labelTrafficUpd [] h.digestLen (by cases h <;> decide)

/-- Stepwise `Tls13KsState` matches `computeKeySchedule` verbatim on all 1-RTT secrets. -/
theorem ksState_matches_computeKeySchedule (c : Tls13Cipher) (pskOpt : Option (List UInt8))
    (ecdheShared chShHash chSfHash : List UInt8) :
    let ks := computeKeySchedule c pskOpt ecdheShared chShHash chSfHash
    let z := List.replicate c.hash.digestLen 0
    let st1 := ksAdvance (ksInit c pskOpt) ecdheShared
    let st2 := ksDeriveHandshake st1 chShHash
    let st3 := ksAdvance st2 z
    let st4 := ksDeriveApplication st3 chSfHash
    st2.clientHsSecret = ks.clientHsTraffic ∧
    st2.serverHsSecret = ks.serverHsTraffic ∧
    st4.clientTrafficSecret0 = ks.clientAppTraffic ∧
    st4.serverTrafficSecret0 = ks.serverAppTraffic := by
  dsimp only [ksInit, ksAdvance, ksDeriveHandshake, ksDeriveApplication, computeKeySchedule,
    deriveSecret]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 3. BoringSSL-Fidelity Record Layer (`ssl/tls_record.cc`) -/

inductive RecordOpenResult
  | ok (content : List UInt8) (ctype : UInt8)
  | err (alert : UInt8)
  deriving DecidableEq, Repr

/-- BoringSSL-fidelity `tls13_record_seal`: enforces `seq < 2^64 - 1`, non-zero `ctype`, and
`TLSInnerPlaintext ≤ 16385` (`ssl3_rt_max_plain_length + 1`). -/
def tlsRecordSealBssl (c : Tls13Cipher) (keys : Tls13TrafficKeys) (seq : UInt64)
    (content : List UInt8) (ctype : UInt8) (padZeros : Nat) :
    Except UInt8 (List UInt8) :=
  if seq == UInt64.ofNat (2 ^ 64 - 1) then .error sslAdInternalError
  else if ctype == 0 then .error sslAdInternalError
  else if content.length + 1 + padZeros > tls13MaxInnerPlainLen then .error sslAdRecordOverflow
  else .ok (tls13RecordSeal c keys seq content ctype padZeros)

/-- BoringSSL-fidelity `tls_open_record` (`ssl/tls_record.cc:126-229`):
- Rejects outer `type != 0x17` (`UNEXPECTED_MESSAGE = 10`)
- Rejects outer `legacy_version != 0x0303` (`PROTOCOL_VERSION = 70`)
- Rejects truncated `< 5` bytes (`DECODE_ERROR = 50`) or length mismatch
- Rejects wire ciphertext `> 16640` (`RECORD_OVERFLOW = 22`)
- Rejects `seq == 2^64 - 1` (`INTERNAL_ERROR = 80`)
- Rejects AEAD tag failure (`BAD_RECORD_MAC = 20`)
- Enforces **pre-unpad** `TLSInnerPlaintext ≤ 16385` (`RECORD_OVERFLOW = 22`)
- Rejects all-zero inner plaintext with **`DECRYPT_ERROR = 51`** (`tls_record.cc:220-225`)
- Rejects inner `ctype == 0x14` (CCS) or empty `0x15`/`0x16` (`UNEXPECTED_MESSAGE = 10`). -/
def tlsRecordOpenBssl (c : Tls13Cipher) (keys : Tls13TrafficKeys) (seq : UInt64)
    (recBytes : List UInt8) : RecordOpenResult :=
  match recBytes with
  | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
    let wireLen := b3.toNat * 256 + b4.toNat
    if b0 != ssl3RtApplicationData then .err sslAdUnexpectedMessage
    else if b1 != 0x03 || b2 != 0x03 then .err sslAdProtocolVersion
    else if rest.length != wireLen then .err sslAdDecodeError
    else if wireLen > tls13MaxWireCipherLen then .err sslAdRecordOverflow
    else if seq == UInt64.ofNat (2 ^ 64 - 1) then .err sslAdInternalError
    else if wireLen < 17 then .err sslAdDecodeError
    else
      let nonce := tls13RecordNonce keys.iv seq
      let aad := [b0, b1, b2, b3, b4]
      match tls13AeadOpen c keys.key nonce aad rest with
      | none => .err sslAdBadRecordMac
      | some inner =>
        if inner.length > tls13MaxInnerPlainLen then .err sslAdRecordOverflow
        else match tls13UnpadInnerPlaintext inner with
          | none => .err sslAdDecryptError
          | some (content, ctype) =>
            if ctype == ssl3RtChangeCipherSpec then .err sslAdUnexpectedMessage
            else if (ctype == ssl3RtAlert || ctype == ssl3RtHandshake) && content.isEmpty then
              .err sslAdUnexpectedMessage
            else .ok content ctype
  | _ => .err sslAdDecodeError

/-! ## 4. Wire Formats & `tls13_client.cc` State Machine -/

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

/-- RFC 8446 §4.4.3 single-NUL `CertificateVerify` signature input (`tls13_both.cc:59-103`):
`64 * 0x20 || "TLS 1.3, server CertificateVerify" (33B) || 0x00 (1B) || transcriptHash`. -/
def certVerifySigInput (isServer : Bool) (transcriptHash : List UInt8) : List UInt8 :=
  let prefix64 := List.replicate 64 (0x20 : UInt8)
  let ctxStr :=
    if isServer then "TLS 1.3, server CertificateVerify"
    else "TLS 1.3, client CertificateVerify"
  prefix64 ++ CbsCbb.asciiBytes ctxStr ++ [0x00] ++ transcriptHash

theorem certVerifySigInput_length (isServer : Bool) (h : Tls13Hash) (th : List UInt8)
    (hth : th.length = h.digestLen) :
    (certVerifySigInput isServer th).length = 98 + h.digestLen := by
  cases isServer <;> simp [certVerifySigInput, CbsCbb.asciiBytes, hth] <;>
    exact by
      have : ("TLS 1.3, server CertificateVerify".toUTF8.data.toList).length = 33 := by decide
      have : ("TLS 1.3, client CertificateVerify".toUTF8.data.toList).length = 33 := by decide
      omega

/-- Check RFC 8446 §4.1.3 TLS 1.2/1.1 downgrade sentinels in `ServerHello.random[24..32)`. -/
def hasTls13DowngradeSentinel (serverRandom : List UInt8) : Bool :=
  let tail := serverRandom.drop 24
  tail == kTls12DowngradeRandom || tail == kTls11DowngradeRandom

/-- Parsed `ServerHello` body matching `parse_server_hello_tls13` (`tls13_client.cc:108-134`). -/
structure ParsedServerHello where
  random : List UInt8
  sessionId : List UInt8
  cipherId : UInt16
  supportedVersion : UInt16
  keyShareGroup : UInt16
  keyShareBytes : List UInt8
  isHrr : Bool
  deriving DecidableEq, Repr

/-- Build minimal canonical TLS 1.3 `ClientHello` handshake message (4B header + body). -/
def buildClientHelloMsg (clientRandom sessionId : List UInt8)
    (cipherIds : List UInt16) (groupId : UInt16) (keyShare : List UInt8) : List UInt8 :=
  let cipherBytes := cipherIds.flatMap fun cid => encodeU16BE cid.toNat
  let ksEntry := encodeU16BE groupId.toNat ++ encodeU16BE keyShare.length ++ keyShare
  let extSv := encodeU16BE 0x002b ++ encodeU16BE 3 ++ [2] ++ encodeU16BE tls13Version.toNat
  let extSg := encodeU16BE 0x000a ++ encodeU16BE 4 ++ encodeU16BE 2 ++ encodeU16BE groupId.toNat
  let extKs := encodeU16BE 0x0033 ++ encodeU16BE (2 + ksEntry.length) ++
    encodeU16BE ksEntry.length ++ ksEntry
  let exts := extSv ++ extSg ++ extKs
  let body := encodeU16BE ssl3VersionTls12.toNat ++ clientRandom ++
    [UInt8.ofNat sessionId.length] ++
    sessionId ++ encodeU16BE cipherBytes.length ++ cipherBytes ++ [1, 0] ++
    encodeU16BE exts.length ++ exts
  [tls3MtClientHello] ++ encodeU24BE body.length ++ body

/-- Pure `SSL_HANDSHAKE` state for the BoringSSL TLS 1.3 client state machine. -/
structure HandshakeSpecState where
  hsState : ClientHsState
  wait : SslHsWait
  lastAlert : UInt8
  hrrSeen : Bool
  certRequest : Bool
  ccsCount : Nat
  keyUpdateCount : Nat
  cipher? : Option Tls13Cipher
  offeredSessionId : List UInt8
  peerPubkey : List UInt8
  transcript : BoringTranscript
  ks : Option Tls13KsState
  deriving DecidableEq, Repr

/-- Zeroize all key-schedule secret vectors on fatal error (`ssl_fail_closed_zeroizes`). -/
def zeroizeKs (ks : Tls13KsState) : Tls13KsState :=
  { ks with
    secret := List.replicate ks.secret.length 0
    earlyTrafficSecret := List.replicate ks.earlyTrafficSecret.length 0
    clientHsSecret := List.replicate ks.clientHsSecret.length 0
    serverHsSecret := List.replicate ks.serverHsSecret.length 0
    clientTrafficSecret0 := List.replicate ks.clientTrafficSecret0.length 0
    serverTrafficSecret0 := List.replicate ks.serverTrafficSecret0.length 0
    exporterSecret := List.replicate ks.exporterSecret.length 0
    resumptionMasterSecret := List.replicate ks.resumptionMasterSecret.length 0
    readTrafficSecret := List.replicate ks.readTrafficSecret.length 0
    writeTrafficSecret := List.replicate ks.writeTrafficSecret.length 0 }

def ksAllZero (ks : Tls13KsState) : Prop :=
  ks.secret.all (· == 0) = true ∧
  ks.earlyTrafficSecret.all (· == 0) = true ∧
  ks.clientHsSecret.all (· == 0) = true ∧
  ks.serverHsSecret.all (· == 0) = true ∧
  ks.clientTrafficSecret0.all (· == 0) = true ∧
  ks.serverTrafficSecret0.all (· == 0) = true ∧
  ks.exporterSecret.all (· == 0) = true ∧
  ks.resumptionMasterSecret.all (· == 0) = true ∧
  ks.readTrafficSecret.all (· == 0) = true ∧
  ks.writeTrafficSecret.all (· == 0) = true

theorem zeroizeKs_allZero (ks : Tls13KsState) : ksAllZero (zeroizeKs ks) := by
  simp [ksAllZero, zeroizeKs]

/-- Transition to absorbing `hsDead` state with alert and CT secret wipe. -/
def failClosed (st : HandshakeSpecState) (alert : UInt8) : HandshakeSpecState :=
  { st with
    hsState := .hsDead
    wait := .hsError
    lastAlert := alert
    ks := st.ks.map zeroizeKs }

/-- Client handshake events delivered to the state machine. -/
inductive ClientHsEvent
  | serverHello (raw : List UInt8) (sh : ParsedServerHello) (sharedSecret : List UInt8)
  | encryptedExtensions (raw : List UInt8)
  | certificateRequest (raw : List UInt8)
  | certificate (raw leafPubkey : List UInt8) (x509Ok : Bool)
  | certificateVerify (raw : List UInt8) (sigOk : Bool)
  | serverFinished (raw verifyData : List UInt8)
  | completeSecondFlight
  deriving DecidableEq, Repr

/-- Exact `tls13_client.cc` state transition step preserving absorbing `hsDead`. -/
def tls13ClientStep (st : HandshakeSpecState) (ev : ClientHsEvent) : HandshakeSpecState :=
  if st.hsState == .hsDead then st
  else match st.hsState, ev with
  | .readHelloRetryRequest, .serverHello raw sh shared =>
    match cipherFromId? sh.cipherId with
    | none => failClosed st sslAdIllegalParameter
    | some c =>
      if sh.sessionId != st.offeredSessionId then failClosed st sslAdDecodeError
      else if sh.supportedVersion != tls13Version then failClosed st sslAdIllegalParameter
      else if hasTls13DowngradeSentinel sh.random then failClosed st sslAdIllegalParameter
      else if sh.isHrr then
        let tr0 := st.transcript.initHash c.hash
        match tr0.updateForHrr with
        | none => failClosed st sslAdInternalError
        | some tr1 =>
          { st with
            hsState := .sendSecondClientHello
            wait := .hsOk
            hrrSeen := true
            cipher? := some c
            transcript := tr1.update raw }
      else
        let tr1 := (st.transcript.initHash c.hash).update raw
        let ks0 := ksInit c none
        let ks1 := ksAdvance ks0 shared
        match tr1.getHash with
        | none => failClosed st sslAdInternalError
        | some hsh =>
          { st with
            hsState := .readEncryptedExtensions
            wait := .hsOk
            cipher? := some c
            transcript := tr1
            ks := some (ksDeriveHandshake ks1 hsh) }
  | .sendSecondClientHello, .serverHello raw sh shared =>
    if sh.isHrr then failClosed st sslAdUnexpectedMessage
    else match st.cipher?, cipherFromId? sh.cipherId with
    | some c0, some c =>
      if c0 != c then failClosed st sslAdIllegalParameter
      else if sh.supportedVersion != tls13Version then failClosed st sslAdIllegalParameter
      else if hasTls13DowngradeSentinel sh.random then failClosed st sslAdIllegalParameter
      else
        let tr1 := st.transcript.update raw
        let ks1 := ksAdvance (ksInit c none) shared
        match tr1.getHash with
        | none => failClosed st sslAdInternalError
        | some hsh =>
          { st with
            hsState := .readEncryptedExtensions
            wait := .hsOk
            transcript := tr1
            ks := some (ksDeriveHandshake ks1 hsh) }
    | _, _ => failClosed st sslAdIllegalParameter
  | .readEncryptedExtensions, .encryptedExtensions raw =>
    { st with hsState := .readCertificateRequest, transcript := st.transcript.update raw }
  | .readCertificateRequest, .certificateRequest raw =>
    { st with
      hsState := .readServerCertificate
      certRequest := true
      transcript := st.transcript.update raw }
  | .readCertificateRequest, .certificate raw leafPk x509Ok =>
    if !x509Ok || leafPk.isEmpty then failClosed st sslAdBadCertificate
    else
      { st with
        hsState := .readServerCertificateVerify
        peerPubkey := leafPk
        transcript := st.transcript.update raw }
  | .readServerCertificate, .certificate raw leafPk x509Ok =>
    if !x509Ok || leafPk.isEmpty then failClosed st sslAdBadCertificate
    else
      { st with
        hsState := .readServerCertificateVerify
        peerPubkey := leafPk
        transcript := st.transcript.update raw }
  | .readServerCertificateVerify, .certificateVerify raw sigOk =>
    if !sigOk then failClosed st sslAdDecryptError
    else { st with hsState := .readServerFinished, transcript := st.transcript.update raw }
  | .readServerFinished, .serverFinished raw verifyData =>
    match st.cipher?, st.ks, st.transcript.getHash with
    | some c, some ks, some th =>
      let finKey := hkdfExpandLabel c.hash ks.serverHsSecret labelFinished [] c.hash.digestLen
      let expected := tls13FinishedVerifyData c.hash finKey th
      if verifyData != expected then failClosed st sslAdDecryptError
      else
        let tr1 := st.transcript.update raw
        match tr1.getHash with
        | none => failClosed st sslAdInternalError
        | some chSfHash =>
          let z := List.replicate c.hash.digestLen 0
          let ksMaster := ksAdvance ks z
          let ksApp := ksDeriveApplication ksMaster chSfHash
          { st with
            hsState := .completeSecondFlight
            transcript := tr1
            ks := some ksApp }
    | _, _, _ => failClosed st sslAdInternalError
  | .completeSecondFlight, .completeSecondFlight =>
    { st with hsState := .done, wait := .hsOk }
  | _, _ => failClosed st sslAdUnexpectedMessage

/-- `DEAD` state absorbing theorem (`ssl_dead_absorbing`). -/
theorem ssl_dead_absorbing (st : HandshakeSpecState) (ev : ClientHsEvent)
    (hdead : st.hsState = .hsDead) :
    tls13ClientStep st ev = st := by
  simp [tls13ClientStep, hdead]

/-- Fail-closed zeroization theorem (`ssl_fail_closed_zeroizes`). -/
theorem ssl_fail_closed_zeroizes (st : HandshakeSpecState) (alert : UInt8) (ks : Tls13KsState)
    (hks : (failClosed st alert).ks = some ks) :
    (failClosed st alert).hsState = .hsDead ∧
    (failClosed st alert).wait = .hsError ∧
    ksAllZero ks := by
  dsimp only [failClosed] at hks ⊢
  cases h : st.ks with
  | none => simp [h] at hks
  | some k0 =>
    simp [h] at hks
    subst hks
    exact ⟨rfl, rfl, zeroizeKs_allZero k0⟩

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

/-- Pure specification state for the BoringSSL TLS 1.3 server handshake (`tls13_server.cc`). -/
structure ServerHandshakeSpecState where
  srvState : ServerHsState
  wait : SslHsWait
  lastAlert : UInt8
  hrrSent : Bool
  finishedVerified : Bool
  cipher? : Option Tls13Cipher
  sessionId : List UInt8
  transcript : BoringTranscript
  ks : Option Tls13KsState
  deriving DecidableEq, Repr

def srvFailClosed (st : ServerHandshakeSpecState) (alert : UInt8) : ServerHandshakeSpecState :=
  { st with
    srvState := .srvDead
    wait := .hsError
    lastAlert := alert
    ks := st.ks.map zeroizeKs }

inductive ServerHsEvent
  | clientHello (raw : List UInt8) (sessionId : List UInt8) (cipherId : UInt16)
      (hasX25519KeyShare : Bool) (sharedSecret : List UInt8) (shRaw : List UInt8)
  | hrrSent (hrrRaw : List UInt8)
  | clientFinished (raw verifyData : List UInt8)
  deriving DecidableEq, Repr

/-- Pure `tls13_server.cc` transition relation preserving absorbing `srvDead`. -/
def tls13ServerStep (st : ServerHandshakeSpecState) (ev : ServerHsEvent) :
    ServerHandshakeSpecState :=
  if st.srvState == .srvDead then st
  else match st.srvState, ev with
  | .srvReadClientHello, .clientHello chRaw sid cid hasKs shared shRaw =>
    match cipherFromId? cid with
    | none => srvFailClosed st sslAdHandshakeFailure
    | some c =>
      let tr0 := st.transcript.initHash c.hash |>.update chRaw
      if !hasKs then
        match tr0.updateForHrr with
        | none => srvFailClosed st sslAdInternalError
        | some trH =>
          { st with
            srvState := .srvReadClientHelloAfterHrr
            wait := .hsOk
            hrrSent := true
            cipher? := some c
            sessionId := sid
            transcript := trH.update shRaw }
      else
        let tr1 := tr0.update shRaw
        match tr1.getHash with
        | none => srvFailClosed st sslAdInternalError
        | some hsh =>
          let ks1 := ksAdvance (ksInit c none) shared
          { st with
            srvState := .srvReadClientFinished
            wait := .hsReadMessage
            cipher? := some c
            sessionId := sid
            transcript := tr1
            ks := some (ksDeriveHandshake ks1 hsh) }
  | .srvReadClientHelloAfterHrr, .clientHello ch2Raw _ cid hasKs shared shRaw =>
    if !hasKs then srvFailClosed st sslAdIllegalParameter
    else match st.cipher?, cipherFromId? cid with
    | some c0, some c =>
      if c0 != c then srvFailClosed st sslAdIllegalParameter
      else
        let tr1 := (st.transcript.update ch2Raw).update shRaw
        match tr1.getHash with
        | none => srvFailClosed st sslAdInternalError
        | some hsh =>
          let ks1 := ksAdvance (ksInit c none) shared
          { st with
            srvState := .srvReadClientFinished
            wait := .hsReadMessage
            transcript := tr1
            ks := some (ksDeriveHandshake ks1 hsh) }
    | _, _ => srvFailClosed st sslAdIllegalParameter
  | .srvReadClientFinished, .clientFinished raw verifyData =>
    match st.cipher?, st.ks, st.transcript.getHash with
    | some c, some ks, some th =>
      let finKey := hkdfExpandLabel c.hash ks.clientHsSecret labelFinished [] c.hash.digestLen
      let expected := tls13FinishedVerifyData c.hash finKey th
      if verifyData != expected then srvFailClosed st sslAdDecryptError
      else
        { st with
          srvState := .srvDone
          wait := .hsOk
          finishedVerified := true
          transcript := st.transcript.update raw }
    | _, _, _ => srvFailClosed st sslAdInternalError
  | _, _ => srvFailClosed st sslAdUnexpectedMessage

/-- `srvDead` absorbing theorem for the TLS 1.3 server state machine. -/
theorem srv_dead_absorbing (st : ServerHandshakeSpecState) (ev : ServerHsEvent)
    (hdead : st.srvState = .srvDead) :
    tls13ServerStep st ev = st := by
  simp [tls13ServerStep, hdead]

/-- Fail-closed secret zeroization theorem for `tls13_server.cc`. -/
theorem srv_fail_closed_zeroizes (st : ServerHandshakeSpecState) (alert : UInt8)
    (ks : Tls13KsState) (hks : (srvFailClosed st alert).ks = some ks) :
    (srvFailClosed st alert).srvState = .srvDead ∧
    (srvFailClosed st alert).wait = .hsError ∧
    ksAllZero ks := by
  dsimp only [srvFailClosed] at hks ⊢
  cases h : st.ks with
  | none => simp [h] at hks
  | some k0 =>
    simp [h] at hks
    subst hks
    exact ⟨rfl, rfl, zeroizeKs_allZero k0⟩

/-! ## 5. Kernel-Verified (`by decide`) & Executable (`#guard`) BoringSSL / RFC 8446 KATs -/

/-- RFC 8446 §4.1.3 downgrade sentinel rejection check (`by decide`). -/
theorem kat_downgrade_sentinel_rejected :
    let rand12 := List.replicate 24 (0x11 : UInt8) ++ kTls12DowngradeRandom
    let rand11 := List.replicate 24 (0x22 : UInt8) ++ kTls11DowngradeRandom
    let randOk := List.replicate 32 (0x33 : UInt8)
    hasTls13DowngradeSentinel rand12 = true ∧
    hasTls13DowngradeSentinel rand11 = true ∧
    hasTls13DowngradeSentinel randOk = false := by
  decide

/-- `tls_record.cc` short-circuit overflow (`RECORD_OVERFLOW=22`) and `seq=2^64-1`
(`INTERNAL_ERROR=80`) rejection theorems (symbolic over any keys/cipher). -/
theorem kat_bssl_record_seal_max_seq (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (content : List UInt8) (ctype : UInt8) (padZeros : Nat) :
    tlsRecordSealBssl c keys (UInt64.ofNat (2 ^ 64 - 1)) content ctype padZeros =
      .error sslAdInternalError := by
  simp [tlsRecordSealBssl]

theorem kat_bssl_record_seal_overflow (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seq : UInt64) (hseq : seq ≠ 0xffffffffffffffff)
    (content : List UInt8) (ctype : UInt8) (hct : ctype ≠ 0) (padZeros : Nat)
    (hlen : content.length + 1 + padZeros > tls13MaxInnerPlainLen) :
    tlsRecordSealBssl c keys seq content ctype padZeros =
      .error sslAdRecordOverflow := by
  simp [tlsRecordSealBssl, hseq, hct, hlen]

/-! ## 6. `CbsSpec` & `CbbSpec` (`crypto/bytestring/{cbs,cbb}.cc`) -/

/-- Pure specification of BoringSSL `CBS` (cursor over big-endian wire bytes). -/
structure CbsSpec where
  data : List UInt8
  deriving DecidableEq, Repr

def CbsSpec.init (bs : List UInt8) : CbsSpec := ⟨bs⟩

def CbsSpec.len (s : CbsSpec) : Nat := s.data.length

def CbsSpec.getU8 (s : CbsSpec) : Option (UInt8 × CbsSpec) :=
  match s.data with
  | b0 :: rest => some (b0, ⟨rest⟩)
  | [] => none

def CbsSpec.getU16 (s : CbsSpec) : Option (UInt16 × CbsSpec) :=
  match s.data with
  | b0 :: b1 :: rest =>
    some (UInt16.ofNat (b0.toNat * 256 + b1.toNat), ⟨rest⟩)
  | _ => none

def CbsSpec.getU24 (s : CbsSpec) : Option (UInt32 × CbsSpec) :=
  match s.data with
  | b0 :: b1 :: b2 :: rest =>
    some (UInt32.ofNat (b0.toNat * 65536 + b1.toNat * 256 + b2.toNat), ⟨rest⟩)
  | _ => none

def CbsSpec.getBytes (s : CbsSpec) (n : Nat) : Option (CbsSpec × CbsSpec) :=
  if n ≤ s.data.length then some (⟨s.data.take n⟩, ⟨s.data.drop n⟩) else none

def CbsSpec.getU8LenPrefixed (s : CbsSpec) : Option (CbsSpec × CbsSpec) :=
  match s.getU8 with
  | none => none
  | some (n, rest) => rest.getBytes n.toNat

def CbsSpec.getU16LenPrefixed (s : CbsSpec) : Option (CbsSpec × CbsSpec) :=
  match s.getU16 with
  | none => none
  | some (n, rest) => rest.getBytes n.toNat

def CbsSpec.getU24LenPrefixed (s : CbsSpec) : Option (CbsSpec × CbsSpec) :=
  match s.getU24 with
  | none => none
  | some (n, rest) => rest.getBytes n.toNat

/-- Pure specification of BoringSSL fixed-capacity `CBB` with optional child length framing
(`pendingChild? = some (offset, lenLen)` where `lenLen ∈ {1, 2, 3}`). -/
structure CbbSpec where
  buf : List UInt8
  cap : Nat
  err : Bool
  pendingChild? : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

def CbbSpec.initFixed (cap : Nat) : CbbSpec :=
  { buf := [], cap := cap, err := false, pendingChild? := none }

/-- Append `data` to `CbbSpec`: fails closed when an unclosed child exists, `err` is set, or
`data.length > cap - buf.length` (setting sticky `err := true` on capacity overflow). -/
def CbbSpec.addBytes (c : CbbSpec) (data : List UInt8) : Bool × CbbSpec :=
  if c.pendingChild?.isSome || c.err then (false, c)
  else if data.length > c.cap - c.buf.length then
    (false, { c with err := true })
  else
    (true, { c with buf := c.buf ++ data })

def CbbSpec.addU8 (c : CbbSpec) (v : UInt8) : Bool × CbbSpec :=
  c.addBytes [v]

def CbbSpec.addU16 (c : CbbSpec) (v : UInt16) : Bool × CbbSpec :=
  c.addBytes (encodeU16BE v.toNat)

def CbbSpec.addU24 (c : CbbSpec) (v : UInt32) : Bool × CbbSpec :=
  c.addBytes (encodeU24BE v.toNat)

/-- Open a length-prefixed child frame reserving `lenLen` (`1`, `2`, or `3`) length bytes. -/
def CbbSpec.openChild (c : CbbSpec) (lenLen : Nat) : Bool × CbbSpec :=
  if c.pendingChild?.isSome || c.err || (lenLen != 1 && lenLen != 2 && lenLen != 3) then
    (false, c)
  else if lenLen > c.cap - c.buf.length then
    (false, { c with err := true })
  else
    let off := c.buf.length
    (true, { c with
      buf := c.buf ++ List.replicate lenLen 0
      pendingChild? := some (off, lenLen) })

/-- Append bytes inside an active child frame (setting `err := true` on overflow). -/
def CbbSpec.childAddBytes (c : CbbSpec) (data : List UInt8) : Bool × CbbSpec :=
  if c.err || c.pendingChild?.isNone then (false, c)
  else if data.length > c.cap - c.buf.length then
    (false, { c with err := true })
  else
    (true, { c with buf := c.buf ++ data })

/-- Flush an active child frame, backpatching its big-endian length header. -/
def CbbSpec.flush (c : CbbSpec) : Bool × CbbSpec :=
  if c.err then (false, c)
  else match c.pendingChild? with
  | none => (true, c)
  | some (off, lenLen) =>
    if off + lenLen > c.buf.length then (false, { c with err := true })
    else
      let payloadLen := c.buf.length - (off + lenLen)
      if payloadLen ≥ 256 ^ lenLen then (false, { c with err := true })
      else
        let hdr :=
          if lenLen == 1 then [UInt8.ofNat payloadLen]
          else if lenLen == 2 then encodeU16BE payloadLen
          else encodeU24BE payloadLen
        let buf' := c.buf.take off ++ hdr ++ c.buf.drop (off + lenLen)
        (true, { c with buf := buf', pendingChild? := none })

def CbbSpec.addU8LenPrefixed (c : CbbSpec) (data : List UInt8) : Bool × CbbSpec :=
  let (ok1, c1) := c.openChild 1
  if !ok1 then (false, c1)
  else
    let (ok2, c2) := c1.childAddBytes data
    if !ok2 then (false, c2) else c2.flush

def CbbSpec.addU16LenPrefixed (c : CbbSpec) (data : List UInt8) : Bool × CbbSpec :=
  let (ok1, c1) := c.openChild 2
  if !ok1 then (false, c1)
  else
    let (ok2, c2) := c1.childAddBytes data
    if !ok2 then (false, c2) else c2.flush

def CbbSpec.addU24LenPrefixed (c : CbbSpec) (data : List UInt8) : Bool × CbbSpec :=
  let (ok1, c1) := c.openChild 3
  if !ok1 then (false, c1)
  else
    let (ok2, c2) := c1.childAddBytes data
    if !ok2 then (false, c2) else c2.flush

def CbbSpec.finish (c : CbbSpec) : Option (List UInt8) :=
  if c.pendingChild?.isSome || c.err then none else some c.buf

theorem CbsSpec.getU8_short_none : (CbsSpec.init []).getU8 = none := rfl

theorem CbsSpec.getU16_short_none (bs : List UInt8) (h : bs.length < 2) :
    (CbsSpec.init bs).getU16 = none := by
  rcases bs with _ | ⟨_, _ | ⟨_, _⟩⟩
  · rfl
  · rfl
  · simp at h; omega

theorem CbsSpec.getU24_short_none (bs : List UInt8) (h : bs.length < 3) :
    (CbsSpec.init bs).getU24 = none := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp at h; omega

theorem CbsSpec.getBytes_short_none (bs : List UInt8) (n : Nat) (h : bs.length < n) :
    (CbsSpec.init bs).getBytes n = none := by
  simp [CbsSpec.init, CbsSpec.getBytes, show ¬ n ≤ bs.length by omega]

theorem CbbSpec.addBytes_overflow_fail_closed (c : CbbSpec) (data : List UInt8)
    (hno : c.pendingChild? = none) (herr : c.err = false)
    (hovf : data.length > c.cap - c.buf.length) :
    let r := c.addBytes data
    r.1 = false ∧ r.2.err = true ∧ r.2.finish = none := by
  simp [CbbSpec.addBytes, CbbSpec.finish, hno, herr, hovf]

theorem CbbSpec.err_sticky (c : CbbSpec) (data : List UInt8) (herr : c.err = true) :
    (c.addBytes data).1 = false ∧ (c.addBytes data).2.err = true ∧ c.finish = none := by
  simp [CbbSpec.addBytes, CbbSpec.finish, herr]

theorem CbsSpec.getU8_addU8_roundtrip (v : UInt8) (tail : List UInt8) :
    (CbsSpec.init ([v] ++ tail)).getU8 = some (v, CbsSpec.init tail) := rfl

theorem CbsSpec.getU16_addU16_roundtrip (v : UInt16) (tail : List UInt8) :
    (CbsSpec.init (encodeU16BE v.toNat ++ tail)).getU16 = some (v, CbsSpec.init tail) := by
  have hv : v.toNat < 65536 := v.toBitVec.isLt
  simp only [CbsSpec.init, CbsSpec.getU16, encodeU16BE, List.cons_append, List.nil_append]
  congr 1; apply Prod.ext
  · apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp only [UInt16.toNat_toBitVec, UInt16.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_mod]
    omega
  · rfl

theorem CbsSpec.getU24_addU24_roundtrip (v : UInt32) (hv : v.toNat < 2 ^ 24) (tail : List UInt8) :
    (CbsSpec.init (encodeU24BE v.toNat ++ tail)).getU24 = some (v, CbsSpec.init tail) := by
  simp only [CbsSpec.init, CbsSpec.getU24, encodeU24BE, List.cons_append, List.nil_append]
  congr 1; apply Prod.ext
  · apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp only [UInt32.toNat_toBitVec, UInt32.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_mod]
    omega
  · rfl

theorem CbsSpec.getBytes_append_roundtrip (xs tail : List UInt8) :
    (CbsSpec.init (xs ++ tail)).getBytes xs.length = some (CbsSpec.init xs, CbsSpec.init tail) := by
  simp [CbsSpec.init, CbsSpec.getBytes]

theorem CbsSpec.cbb_u8_len_prefixed_roundtrip (data tail : List UInt8) (cap : Nat)
    (hdata : data.length < 256) (hcap : 1 + data.length ≤ cap) :
    let (ok, c) := (CbbSpec.initFixed cap).addU8LenPrefixed data
    ok = true ∧ ∃ out, c.finish = some out ∧
      (CbsSpec.init (out ++ tail)).getU8LenPrefixed =
        some (CbsSpec.init data, CbsSpec.init tail) := by
  have h1 : (CbbSpec.initFixed cap).openChild 1 =
      (true, { buf := [0], cap := cap, err := false, pendingChild? := some (0, 1) }) := by
    simp [CbbSpec.initFixed, CbbSpec.openChild, show ¬ (1 > cap) by omega]
  have h2 : ({ buf := [0], cap := cap, err := false, pendingChild? := some (0, 1) } :
      CbbSpec).childAddBytes data =
      (true, { buf := 0 :: data, cap := cap, err := false, pendingChild? := some (0, 1) }) := by
    simp [CbbSpec.childAddBytes, show ¬ (data.length > cap - 1) by omega]
  have h3 : ({ buf := 0 :: data, cap := cap, err := false, pendingChild? := some (0, 1) } :
      CbbSpec).flush =
      (true, { buf := UInt8.ofNat data.length :: data, cap := cap, err := false,
               pendingChild? := none }) := by
    simp [CbbSpec.flush, show ¬ (data.length ≥ 256) by omega]
  dsimp only [CbbSpec.addU8LenPrefixed]
  rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
  refine ⟨rfl, UInt8.ofNat data.length :: data, rfl, ?_⟩
  simp [CbsSpec.init, CbsSpec.getU8LenPrefixed, CbsSpec.getU8, CbsSpec.getBytes,
    Nat.mod_eq_of_lt hdata]

theorem CbsSpec.cbb_u16_len_prefixed_roundtrip (data tail : List UInt8) (cap : Nat)
    (hdata : data.length < 65536) (hcap : 2 + data.length ≤ cap) :
    let (ok, c) := (CbbSpec.initFixed cap).addU16LenPrefixed data
    ok = true ∧ ∃ out, c.finish = some out ∧
      (CbsSpec.init (out ++ tail)).getU16LenPrefixed =
        some (CbsSpec.init data, CbsSpec.init tail) := by
  have h1 : (CbbSpec.initFixed cap).openChild 2 =
      (true, { buf := [0, 0], cap := cap, err := false, pendingChild? := some (0, 2) }) := by
    simp [CbbSpec.initFixed, CbbSpec.openChild, show ¬ (2 > cap) by omega]
  have h2 : ({ buf := [0, 0], cap := cap, err := false, pendingChild? := some (0, 2) } :
      CbbSpec).childAddBytes data =
      (true, { buf := 0 :: 0 :: data, cap := cap, err := false,
               pendingChild? := some (0, 2) }) := by
    simp [CbbSpec.childAddBytes, show ¬ (data.length > cap - 2) by omega]
  have h3 : ({ buf := 0 :: 0 :: data, cap := cap, err := false, pendingChild? := some (0, 2) } :
      CbbSpec).flush =
      (true, { buf := encodeU16BE data.length ++ data, cap := cap, err := false,
               pendingChild? := none }) := by
    simp only [CbbSpec.flush, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      show ¬ (0 + 2 > data.length + 1 + 1) by omega,
      show data.length + 1 + 1 - (0 + 2) = data.length by omega,
      show ¬ (data.length ≥ 256 ^ 2) by omega, show (2 == 1) = false by decide,
      beq_self_eq_true, List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero]
  dsimp only [CbbSpec.addU16LenPrefixed]
  rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
  refine ⟨rfl, encodeU16BE data.length ++ data, rfl, ?_⟩
  rw [List.append_assoc]
  have hu := CbsSpec.getU16_addU16_roundtrip (UInt16.ofNat data.length) (data ++ tail)
  have huNat : (UInt16.ofNat data.length).toNat = data.length := by
    simp only [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hdata]
  rw [huNat] at hu
  dsimp only [CbsSpec.getU16LenPrefixed]
  rw [hu]
  simp [CbsSpec.getBytes, CbsSpec.init, huNat]

/-! ## 7. `BufferedTranscript` & `BoringTranscript` Refinement Lemmas (`ssl_transcript.cc`) -/

/-- Buffered representation matching `SSL_TRANSCRIPT` (`buffer` before `InitHash`, streaming
`hashedMsgs` once `md?` is bound, and sticky `err`). -/
structure BufferedTranscript where
  md? : Option Tls13Hash
  err : Bool
  buffer : List UInt8
  bufferCap : Nat
  hashedMsgs : List UInt8
  deriving DecidableEq, Repr

def BufferedTranscript.init (cap : Nat) : BufferedTranscript :=
  { md? := none, err := false, buffer := [], bufferCap := cap, hashedMsgs := [] }

def BufferedTranscript.toBoring (t : BufferedTranscript) : BoringTranscript :=
  { hashAlg? := t.md?, messages := t.hashedMsgs ++ t.buffer }

def BufferedTranscript.update (t : BufferedTranscript) (msg : List UInt8) :
    Bool × BufferedTranscript :=
  if t.err then (false, t)
  else match t.md? with
  | some _ => (true, { t with hashedMsgs := t.hashedMsgs ++ msg })
  | none =>
    if msg.length > t.bufferCap - t.buffer.length then
      (false, { t with err := true })
    else
      (true, { t with buffer := t.buffer ++ msg })

def BufferedTranscript.initHash (t : BufferedTranscript) (cid : UInt16) :
    Bool × BufferedTranscript :=
  if t.err || t.md?.isSome then (false, t)
  else match cipherFromId? cid with
  | none => (false, t)
  | some c =>
    (true, { t with
      md? := some c.hash
      hashedMsgs := t.buffer
      buffer := [] })

def BufferedTranscript.getHash (t : BufferedTranscript) : Option (List UInt8) :=
  if t.err then none
  else t.md?.map fun h => h.hash t.hashedMsgs

def BufferedTranscript.updateForHrr (t : BufferedTranscript) : Bool × BufferedTranscript :=
  if t.err then (false, t)
  else match t.md? with
  | none => (false, t)
  | some h =>
    let oldHash := h.hash t.hashedMsgs
    let hdr : List UInt8 := [tls3MtMessageHash, 0x00, 0x00, UInt8.ofNat h.digestLen]
    (true, { t with hashedMsgs := hdr ++ oldHash, buffer := [] })

theorem BoringTranscript.update_append (t : BoringTranscript) (a b : List UInt8) :
    (t.update a).update b = t.update (a ++ b) := by
  simp [BoringTranscript.update, List.append_assoc]

theorem BoringTranscript.updateForHrr_none_of_uninit {t : BoringTranscript}
    (h : t.hashAlg? = none) : t.updateForHrr = none := by
  simp [BoringTranscript.updateForHrr, h]

theorem BoringTranscript.updateForHrr_spec {t t' : BoringTranscript} {h : Tls13Hash}
    (halg : t.hashAlg? = some h) (hupd : t.updateForHrr = some t') :
    t'.hashAlg? = some h ∧
    t'.messages = [tls3MtMessageHash, 0x00, 0x00, UInt8.ofNat h.digestLen] ++ h.hash t.messages ∧
    t'.messages.length = 4 + h.digestLen := by
  simp only [BoringTranscript.updateForHrr, halg, Option.some.injEq] at hupd
  subst hupd
  refine ⟨rfl, rfl, ?_⟩
  simp [Tls13Hash.hash_length]; omega

theorem BufferedTranscript.initHash_clears_buffer {t t' : BufferedTranscript} {cid : UInt16}
    {c : Tls13Cipher} (herr : t.err = false) (hmd : t.md? = none) (hbc : t.hashedMsgs = [])
    (hcid : cipherFromId? cid = some c) (hres : t.initHash cid = (true, t')) :
    t'.buffer = [] ∧ t'.md? = some c.hash ∧ t'.toBoring = t.toBoring.initHash c.hash := by
  simp only [BufferedTranscript.initHash, herr, hmd, Option.isSome_none, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hcid, Prod.mk.injEq, true_and] at hres
  subst hres
  simp [BufferedTranscript.toBoring, BoringTranscript.initHash, hbc]

theorem BufferedTranscript.updateForHrr_simulates {t t' : BufferedTranscript} {h : Tls13Hash}
    (herr : t.err = false) (hmd : t.md? = some h) (hbuf : t.buffer = [])
    (hres : t.updateForHrr = (true, t')) :
    t'.buffer = [] ∧ t.toBoring.updateForHrr = some t'.toBoring := by
  simp only [BufferedTranscript.updateForHrr, herr, hmd, Bool.false_eq_true, ↓reduceIte,
    Prod.mk.injEq, true_and] at hres
  subst hres
  simp [BufferedTranscript.toBoring, BoringTranscript.updateForHrr, hmd, hbuf]

/-! ## 8. BoringSSL Record Layer Soundness, Alert Precedence & Branchless Unpad -/

/-- Exact branchless reverse-scan unpadding matching `bssl_tls_open_record` (`Record.lean`). -/
def tls13UnpadScanBssl (inner : List UInt8) : Option (List UInt8 × UInt8) :=
  tls13UnpadScanCT inner

theorem tls13UnpadScanBssl_eq_unpad (inner : List UInt8) :
    tls13UnpadScanBssl inner = tls13UnpadInnerPlaintext inner :=
  tls13UnpadScanCT_eq_unpad inner

/-- Exact wire-level record open specification matching `bssl_tls_open_record` (`Record.lean`)
line-for-line, including `rec_len > 16640` and `wireLen == 16` (`inner_len = 0` → AEAD open then
`DECRYPT_ERROR = 51` if tag authenticates or `BAD_RECORD_MAC = 20` if tag fails). -/
def tlsRecordOpenBsslWire (c : Tls13Cipher) (keys : Tls13TrafficKeys) (seq : UInt64)
    (recBytes : List UInt8) : RecordOpenResult :=
  match recBytes with
  | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
    let wireLen := b3.toNat * 256 + b4.toNat
    if b0 != ssl3RtApplicationData then .err sslAdUnexpectedMessage
    else if b1 != 0x03 || b2 != 0x03 then .err sslAdProtocolVersion
    else if rest.length != wireLen || wireLen < 16 then .err sslAdDecodeError
    else if 5 + wireLen > tls13MaxWireCipherLen then .err sslAdRecordOverflow
    else if seq == UInt64.ofNat (2 ^ 64 - 1) then .err sslAdInternalError
    else if wireLen - 16 > tls13MaxInnerPlainLen then .err sslAdRecordOverflow
    else
      let nonce := tls13RecordNonce keys.iv seq
      let aad := [b0, b1, b2, b3, b4]
      match tls13AeadOpen c keys.key nonce aad rest with
      | none => .err sslAdBadRecordMac
      | some inner =>
        match tls13UnpadScanBssl inner with
        | none => .err sslAdDecryptError
        | some (content, ctype) =>
          if ctype == ssl3RtChangeCipherSpec then .err sslAdUnexpectedMessage
          else if (ctype == ssl3RtAlert || ctype == ssl3RtHandshake) && content.isEmpty then
            .err sslAdUnexpectedMessage
          else .ok content ctype
  | _ => .err sslAdDecodeError

theorem tlsRecordOpenBssl_short_decode_error (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seq : UInt64) (recBytes : List UInt8) (h : recBytes.length < 5) :
    tlsRecordOpenBssl c keys seq recBytes = .err sslAdDecodeError := by
  rcases recBytes with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp at h; omega

theorem tlsRecordOpenBssl_bad_outer_type (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seq : UInt64) (b0 b1 b2 b3 b4 : UInt8) (rest : List UInt8)
    (hb0 : b0 ≠ ssl3RtApplicationData) :
    tlsRecordOpenBssl c keys seq (b0 :: b1 :: b2 :: b3 :: b4 :: rest) =
      .err sslAdUnexpectedMessage := by
  simp [tlsRecordOpenBssl, hb0]

theorem tlsRecordOpenBssl_bad_version (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seq : UInt64) (b1 b2 b3 b4 : UInt8) (rest : List UInt8)
    (hver : b1 ≠ 0x03 ∨ b2 ≠ 0x03) :
    tlsRecordOpenBssl c keys seq (ssl3RtApplicationData :: b1 :: b2 :: b3 :: b4 :: rest) =
      .err sslAdProtocolVersion := by
  rcases hver with h1 | h2
  · simp [tlsRecordOpenBssl, h1]
  · simp [tlsRecordOpenBssl, h2]

theorem tlsRecordOpenBssl_wire_overflow (c : Tls13Cipher) (keys : Tls13TrafficKeys)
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
theorem tlsRecordOpenBssl_seal_roundtrip (c : Tls13Cipher) (keys : Tls13TrafficKeys)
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
theorem tlsRecordOpenBssl_all_zero_decrypt_error (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seq : UInt64) (hseq : seq ≠ UInt64.ofNat (2 ^ 64 - 1)) (padZeros : Nat)
    (hlen : 1 + padZeros ≤ tls13MaxInnerPlainLen) :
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

/-! ## 9. Key Schedule Completeness, Post-Handshake `KeyUpdate`, & HRR Policy -/

/-- `tls13_finished_mac` (`tls13_enc.cc:439-470`):
`HMAC(HKDF-Expand-Label(hsSecret, "finished"), th)`. -/
def ksFinishedMac (st : Tls13KsState) (isServer : Bool) (transcriptHash : List UInt8) :
    List UInt8 :=
  let h := st.cipher.hash
  let baseSec := if isServer then st.serverHsSecret else st.clientHsSecret
  let finKey := hkdfExpandLabel h baseSec labelFinished [] h.digestLen
  tls13FinishedVerifyData h finKey transcriptHash

/-- `tls13_rotate_traffic_key` (`tls13_enc.cc:397-413`) with `BSSL_MAX_KEY_UPDATES = 32` cap. -/
def ksRotateTrafficKey (st : Tls13KsState) (isRead : Bool) (keyUpdateCount : Nat) :
    Option (Tls13KsState × Nat) :=
  if keyUpdateCount ≥ tls13MaxKeyUpdates then none
  else
    let h := st.cipher.hash
    if isRead then
      some ({ st with readTrafficSecret := rotateTrafficSecret h st.readTrafficSecret },
        keyUpdateCount + 1)
    else
      some ({ st with writeTrafficSecret := rotateTrafficSecret h st.writeTrafficSecret },
        keyUpdateCount + 1)

theorem ksInit_secret_length (c : Tls13Cipher) (pskOpt : Option (List UInt8)) :
    (ksInit c pskOpt).secret.length = c.hash.digestLen :=
  c.hash.hkdfExtract_length _ _

theorem ksAdvance_secret_length (st : Tls13KsState) (ikm : List UInt8) :
    (ksAdvance st ikm).secret.length = st.cipher.hash.digestLen :=
  st.cipher.hash.hkdfExtract_length _ _

theorem ksDeriveHandshake_lengths (st : Tls13KsState) (chShHash : List UInt8) :
    let st' := ksDeriveHandshake st chShHash
    st'.clientHsSecret.length = st.cipher.hash.digestLen ∧
    st'.serverHsSecret.length = st.cipher.hash.digestLen ∧
    st'.writeTrafficSecret.length = st.cipher.hash.digestLen ∧
    st'.readTrafficSecret.length = st.cipher.hash.digestLen := by
  dsimp only [ksDeriveHandshake]
  exact ⟨deriveSecret_length _ _ _ _, deriveSecret_length _ _ _ _,
    deriveSecret_length _ _ _ _, deriveSecret_length _ _ _ _⟩

theorem ksDeriveApplication_lengths (st : Tls13KsState) (chSfHash : List UInt8) :
    let st' := ksDeriveApplication st chSfHash
    st'.clientTrafficSecret0.length = st.cipher.hash.digestLen ∧
    st'.serverTrafficSecret0.length = st.cipher.hash.digestLen ∧
    st'.exporterSecret.length = st.cipher.hash.digestLen := by
  dsimp only [ksDeriveApplication]
  exact ⟨deriveSecret_length _ _ _ _, deriveSecret_length _ _ _ _, deriveSecret_length _ _ _ _⟩

theorem ksDeriveResumption_length (st : Tls13KsState) (chCfHash : List UInt8) :
    (ksDeriveResumption st chCfHash).resumptionMasterSecret.length = st.cipher.hash.digestLen :=
  deriveSecret_length _ _ _ _

theorem ksFinishedMac_length (st : Tls13KsState) (isServer : Bool) (th : List UInt8) :
    (ksFinishedMac st isServer th).length = st.cipher.hash.digestLen :=
  st.cipher.hash.hmac_length _ _

theorem ksRotateTrafficKey_max_reject (st : Tls13KsState) (isRead : Bool) (cnt : Nat)
    (hmax : cnt ≥ tls13MaxKeyUpdates) :
    ksRotateTrafficKey st isRead cnt = none := by
  simp [ksRotateTrafficKey, hmax]

theorem ksRotateTrafficKey_ok_spec (st : Tls13KsState) (isRead : Bool) (cnt : Nat)
    (hlt : cnt < tls13MaxKeyUpdates) :
    ∃ st', ksRotateTrafficKey st isRead cnt = some (st', cnt + 1) ∧
      (if isRead then st'.readTrafficSecret.length else st'.writeTrafficSecret.length) =
        st.cipher.hash.digestLen := by
  have hge : ¬ (cnt ≥ tls13MaxKeyUpdates) := by omega
  cases isRead
  · exact ⟨{ st with writeTrafficSecret :=
        rotateTrafficSecret st.cipher.hash st.writeTrafficSecret },
      by simp [ksRotateTrafficKey, hge], by simpa using rotateTrafficSecret_length _ _⟩
  · exact ⟨{ st with readTrafficSecret :=
        rotateTrafficSecret st.cipher.hash st.readTrafficSecret },
      by simp [ksRotateTrafficKey, hge], by simpa using rotateTrafficSecret_length _ _⟩

theorem zeroizeKs_idempotent (ks : Tls13KsState) :
    zeroizeKs (zeroizeKs ks) = zeroizeKs ks := by
  simp [zeroizeKs]

/-- HRR policy check matching `hs_sh_handle_hrr` (`Handshake.lean:397-438`). -/
def hrrPolicyAlert? (hrrSeen ch1Sent hasCookie : Bool) (group : UInt16)
    (ksLen cookieLen : Nat) : Option UInt8 :=
  if hrrSeen then some sslAdUnexpectedMessage
  else if ksLen != 0 || group != namedGroupX25519 then some sslAdIllegalParameter
  else if cookieLen > 126 then some sslAdIllegalParameter
  else if ch1Sent && !hasCookie then some sslAdIllegalParameter
  else none

/-- Post-handshake record events (`WireTransport.lean:325-414`, `tls13_both.cc`). -/
inductive PostHandshakeEvent
  | appSend (pt : List UInt8)
  | appRecvData (pt : List UInt8)
  | appRecvCloseNotify
  | appRecvFatalAlert (alert : UInt8)
  | sendKeyUpdate (reqUpd : UInt8)
  | recvKeyUpdate (reqUpd : UInt8)
  | recvNewSessionTicket (bodyLen : Nat)
  | recvUnknownCtrl
  deriving DecidableEq, Repr

/-- Exact post-handshake transition matching `bssl_tls13_app_{send,recv}_record` and
`bssl_tls13_send_key_update`:
- Preserves absorbing `hsDead`
- Resets `keyUpdateCount := 0` upon receiving `ApplicationData`
- Enforces `reqUpd ≤ 1` (`ILLEGAL_PARAMETER = 47`) and `keyUpdateCount < 32`
  (`UNEXPECTED_MESSAGE = 10`) on `KeyUpdate` rotations. -/
def tls13PostHandshakeStep (st : HandshakeSpecState) (ev : PostHandshakeEvent) :
    HandshakeSpecState :=
  if st.hsState == .hsDead then st
  else if st.hsState != .done then failClosed st sslAdInternalError
  else match ev with
  | .appSend _ => st
  | .appRecvData _ => { st with keyUpdateCount := 0 }
  | .appRecvCloseNotify => st
  | .appRecvFatalAlert _ => failClosed st sslAdUnexpectedMessage
  | .sendKeyUpdate reqUpd =>
    if reqUpd > 1 then failClosed st sslAdIllegalParameter
    else match st.ks with
    | none => failClosed st sslAdInternalError
    | some ks =>
      match ksRotateTrafficKey ks false st.keyUpdateCount with
      | none => failClosed st sslAdUnexpectedMessage
      | some (ks', cnt') => { st with ks := some ks', keyUpdateCount := cnt' }
  | .recvKeyUpdate reqUpd =>
    if reqUpd > 1 then failClosed st sslAdIllegalParameter
    else match st.ks with
    | none => failClosed st sslAdInternalError
    | some ks =>
      match ksRotateTrafficKey ks true st.keyUpdateCount with
      | none => failClosed st sslAdUnexpectedMessage
      | some (ks1, cnt1) =>
        if reqUpd == 1 then
          match ksRotateTrafficKey ks1 false cnt1 with
          | none => failClosed { st with ks := some ks1 } sslAdUnexpectedMessage
          | some (ks2, cnt2) => { st with ks := some ks2, keyUpdateCount := cnt2 }
        else
          { st with ks := some ks1, keyUpdateCount := cnt1 }
  | .recvNewSessionTicket bodyLen =>
    if bodyLen < 13 then failClosed st sslAdDecodeError else st
  | .recvUnknownCtrl => failClosed st sslAdUnexpectedMessage

theorem post_hs_dead_absorbing (st : HandshakeSpecState) (ev : PostHandshakeEvent)
    (hdead : st.hsState = .hsDead) :
    tls13PostHandshakeStep st ev = st := by
  simp [tls13PostHandshakeStep, hdead]

theorem post_hs_app_data_resets_ku (st : HandshakeSpecState) (pt : List UInt8)
    (hdone : st.hsState = .done) :
    (tls13PostHandshakeStep st (.appRecvData pt)).keyUpdateCount = 0 := by
  simp [tls13PostHandshakeStep, hdone]

theorem post_hs_ku_overflow_fail_closed (st : HandshakeSpecState) (ks : Tls13KsState)
    (hdone : st.hsState = .done) (hks : st.ks = some ks)
    (hmax : st.keyUpdateCount ≥ tls13MaxKeyUpdates) :
    (tls13PostHandshakeStep st (.recvKeyUpdate 0)).hsState = .hsDead ∧
    (tls13PostHandshakeStep st (.recvKeyUpdate 0)).lastAlert = sslAdUnexpectedMessage := by
  simp [tls13PostHandshakeStep, hdone, hks, ksRotateTrafficKey, hmax, failClosed]

theorem post_hs_ku_bad_req_illegal_param (st : HandshakeSpecState) (req : UInt8)
    (hdone : st.hsState = .done) (hbad : req > 1) :
    (tls13PostHandshakeStep st (.sendKeyUpdate req)).hsState = .hsDead ∧
    (tls13PostHandshakeStep st (.sendKeyUpdate req)).lastAlert = sslAdIllegalParameter := by
  simp [tls13PostHandshakeStep, hdone, hbad, failClosed]

theorem tls13ClientStep_second_hrr_rejected (st : HandshakeSpecState) (raw shared : List UInt8)
    (sh : ParsedServerHello) (hst : st.hsState = .sendSecondClientHello) (hhrr : sh.isHrr = true) :
    tls13ClientStep st (.serverHello raw sh shared) = failClosed st sslAdUnexpectedMessage := by
  simp [tls13ClientStep, hst, hhrr]

theorem tls13ClientStep_hrr_cipher_lock (st : HandshakeSpecState) (raw shared : List UInt8)
    (sh : ParsedServerHello) (c0 c : Tls13Cipher)
    (hst : st.hsState = .sendSecondClientHello) (hhrr : sh.isHrr = false)
    (hc0 : st.cipher? = some c0) (hc : cipherFromId? sh.cipherId = some c) (hne : c0 ≠ c) :
    tls13ClientStep st (.serverHello raw sh shared) = failClosed st sslAdIllegalParameter := by
  simp [tls13ClientStep, hst, hhrr, hc0, hc, hne]

theorem tls13ServerStep_hrr_cipher_lock (st : ServerHandshakeSpecState)
    (ch2Raw sid shared shRaw : List UInt8) (cid : UInt16) (c0 c : Tls13Cipher)
    (hst : st.srvState = .srvReadClientHelloAfterHrr) (hc0 : st.cipher? = some c0)
    (hc : cipherFromId? cid = some c) (hne : c0 ≠ c) :
    tls13ServerStep st (.clientHello ch2Raw sid cid true shared shRaw) =
      srvFailClosed st sslAdIllegalParameter := by
  simp [tls13ServerStep, hst, hc0, hc, hne]

theorem tls13ServerStep_hrr_no_ks_rejected (st : ServerHandshakeSpecState)
    (ch2Raw sid shared shRaw : List UInt8) (cid : UInt16)
    (hst : st.srvState = .srvReadClientHelloAfterHrr) :
    tls13ServerStep st (.clientHello ch2Raw sid cid false shared shRaw) =
      srvFailClosed st sslAdIllegalParameter := by
  simp [tls13ServerStep, hst]

/-! ## 10. Strict Canonical DER TLV, RFC 8032 Scalar Check, & `Ed25519CertSpec` -/

/-- RFC 8032 §5.1.7 canonical scalar check `s < L` on a 32-byte little-endian scalar. -/
def ed25519ScalarIsCanonical (s32 : List UInt8) : Bool :=
  s32.length == 32 && decide (Ed25519.leBytesToNat s32 < Ed25519.edL)

/-- 4-limb little-endian comparison matching `bssl_ed25519_scalar_is_canonical`
(`Asymmetric.lean:85-98`). -/
def ed25519ScalarIsCanonicalLimbs (s0 s1 s2 s3 : UInt64) : Bool :=
  let l0 : UInt64 := 0x5812631a5cf5d3ed
  let l1 : UInt64 := 0x14def9dea2f79cd6
  let l2 : UInt64 := 0x0000000000000000
  let l3 : UInt64 := 0x1000000000000000
  if s3 != l3 then decide (s3 < l3)
  else if s2 != l2 then decide (s2 < l2)
  else if s1 != l1 then decide (s1 < l1)
  else decide (s0 < l0)

theorem ed25519ScalarIsCanonicalLimbs_iff_lt_edL (s0 s1 s2 s3 : UInt64) :
    ed25519ScalarIsCanonicalLimbs s0 s1 s2 s3 = true ↔
      s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128 + s3.toNat * 2 ^ 192 < Ed25519.edL := by
  have hs0 : s0.toNat < 2 ^ 64 := s0.toBitVec.isLt
  have hs1 : s1.toNat < 2 ^ 64 := s1.toBitVec.isLt
  have hs2 : s2.toNat < 2 ^ 64 := s2.toBitVec.isLt
  have hs3 : s3.toNat < 2 ^ 64 := s3.toBitVec.isLt
  have hedL : Ed25519.edL =
      0x5812631a5cf5d3ed + 0x14def9dea2f79cd6 * 2 ^ 64 + 0 * 2 ^ 128 +
        0x1000000000000000 * 2 ^ 192 := by decide
  rw [hedL]
  dsimp only [ed25519ScalarIsCanonicalLimbs]
  have hlt_iff : ∀ a b : UInt64, (a < b) ↔ a.toNat < b.toNat := fun _ _ => Iff.rfl
  by_cases h3 : s3 = 0x1000000000000000
  · subst h3
    by_cases h2 : s2 = 0
    · subst h2
      by_cases h1 : s1 = 0x14def9dea2f79cd6
      · subst h1
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, hlt_iff]
        have : (0x5812631a5cf5d3ed : UInt64).toNat = 0x5812631a5cf5d3ed := rfl
        have : (0x14def9dea2f79cd6 : UInt64).toNat = 0x14def9dea2f79cd6 := rfl
        have : (0x1000000000000000 : UInt64).toNat = 0x1000000000000000 := rfl
        have : (0 : UInt64).toNat = 0 := rfl
        omega
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          show (s1 != 0x14def9dea2f79cd6) = true from bne_iff_ne.mpr h1,
          decide_eq_true_eq, hlt_iff]
        have h1ne : s1.toNat ≠ 0x14def9dea2f79cd6 := fun h => h1 (UInt64.eq_of_toBitVec_eq
          (BitVec.eq_of_toNat_eq h))
        have : (0x14def9dea2f79cd6 : UInt64).toNat = 0x14def9dea2f79cd6 := rfl
        have : (0x1000000000000000 : UInt64).toNat = 0x1000000000000000 := rfl
        have : (0 : UInt64).toNat = 0 := rfl
        omega
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        show (s2 != 0) = true from bne_iff_ne.mpr h2, decide_eq_true_eq, hlt_iff]
      have h2ne : s2.toNat ≠ 0 := fun h => h2 (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      have : (0 : UInt64).toNat = 0 := rfl
      have : (0x1000000000000000 : UInt64).toNat = 0x1000000000000000 := rfl
      omega
  · simp only [show (s3 != 0x1000000000000000) = true from bne_iff_ne.mpr h3, ↓reduceIte,
      decide_eq_true_eq, hlt_iff]
    have h3ne : s3.toNat ≠ 0x1000000000000000 := fun h => h3 (UInt64.eq_of_toBitVec_eq
      (BitVec.eq_of_toNat_eq h))
    have : (0x1000000000000000 : UInt64).toNat = 0x1000000000000000 := rfl
    omega

/-- Pure RFC 8032 §5.1.7 Ed25519 verification matching `bssl_ed25519_verify`
(`Asymmetric.lean:127-172`). -/
def ed25519VerifySpec (pub32 msg sig64 : List UInt8) : Bool :=
  if pub32.length != 32 || sig64.length != 64 then false
  else
    let rBytes := sig64.take 32
    let sBytes := sig64.drop 32
    if !ed25519ScalarIsCanonical sBytes then false
    else match Ed25519.edPointDecode pub32, Ed25519.edPointDecode rBytes with
    | some aPt, some rPt =>
      let h64 := Sha512.Spec.sha512 (rBytes ++ pub32 ++ msg)
      let k32 := Ed25519.edScalarReduceBytes h64
      let lhsEnc := Ed25519.edScalarmultBaseSpec sBytes
      let kaPt := Ed25519.edScalarmult (Ed25519.leBytesToNat k32) aPt
      let rhsEnc := Ed25519.edPointEncode (Ed25519.edPointAdd rPt kaPt)
      lhsEnc == rhsEnc
    | _, _ => false

/-- Pure RFC 8032 §5.1.6 Ed25519 signing matching `bssl_ed25519_sign`
(`Asymmetric.lean:176-259`). -/
def ed25519SignSpec (seed32 msg : List UInt8) : Option (List UInt8) :=
  if seed32.length != 32 then none
  else
    let az := Sha512.Spec.sha512 seed32
    let aRaw := az.take 32
    let prefix32 := az.drop 32
    let aClamped := Ed25519.natToLEBytes 32 (Ed25519.clampScalarNat (Ed25519.leBytesToNat aRaw))
    let pub32 := Ed25519.edDerivePubkeySpec aRaw
    let rHash := Sha512.Spec.sha512 (prefix32 ++ msg)
    let r32 := Ed25519.edScalarReduceBytes rHash
    let sigR := Ed25519.edScalarmultBaseSpec r32
    let kHash := Sha512.Spec.sha512 (sigR ++ pub32 ++ msg)
    let k32 := Ed25519.edScalarReduceBytes kHash
    let sigS := Ed25519.edScalarMulAddBytes k32 aClamped r32
    some (sigR ++ sigS)

theorem ed25519VerifySpec_requires_canonical (pub32 msg sig64 : List UInt8)
    (hok : ed25519VerifySpec pub32 msg sig64 = true) :
    pub32.length = 32 ∧ sig64.length = 64 ∧
      ed25519ScalarIsCanonical (sig64.drop 32) = true := by
  unfold ed25519VerifySpec at hok
  split at hok
  · cases hok
  · rename_i hlen
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hlen
    dsimp only at hok
    split at hok
    · cases hok
    · rename_i hcan
      exact ⟨hlen.1, hlen.2, by cases h : ed25519ScalarIsCanonical (sig64.drop 32) <;>
        simp [h] at hcan ⊢⟩

/-- Strict canonical ASN.1 DER TLV parser matching `bssl_der_get_tlv` (`Asymmetric.lean:263-288`):
rejects indefinite length `0x80`, non-minimal `0x81 < 0x80`, non-minimal `0x82 < 256`,
lengths `≥ 0x83`, and truncated payloads. -/
def derGetTlv (bs : List UInt8) (expectedTag : UInt8) : Option (List UInt8 × List UInt8) :=
  match bs with
  | tag :: len0 :: rest =>
    if tag != expectedTag then none
    else if len0.toNat < 0x80 then
      let n := len0.toNat
      if rest.length < n then none else some (rest.take n, rest.drop n)
    else if len0 == 0x81 then
      match rest with
      | l1 :: body =>
        if l1.toNat < 0x80 || body.length < l1.toNat then none
        else some (body.take l1.toNat, body.drop l1.toNat)
      | [] => none
    else if len0 == 0x82 then
      match rest with
      | hi :: lo :: body =>
        let n := hi.toNat * 256 + lo.toNat
        if n < 256 || body.length < n then none
        else some (body.take n, body.drop n)
      | _ => none
    else none
  | _ => none

/-- Canonical DER TLV encoder for lengths `< 65536`. -/
def derEncodeTlv (tag : UInt8) (val : List UInt8) : Option (List UInt8) :=
  let n := val.length
  if n < 0x80 then some (tag :: UInt8.ofNat n :: val)
  else if n < 256 then some (tag :: 0x81 :: UInt8.ofNat n :: val)
  else if n < 65536 then some (tag :: 0x82 :: encodeU16BE n ++ val)
  else none

theorem derGetTlv_rejects_indefinite (tag : UInt8) (rest : List UInt8) :
    derGetTlv (tag :: 0x80 :: rest) tag = none := by
  simp [derGetTlv]

theorem derGetTlv_rejects_noncanonical_81 (tag lenByte : UInt8) (rest : List UInt8)
    (h : lenByte.toNat < 0x80) :
    derGetTlv (tag :: 0x81 :: lenByte :: rest) tag = none := by
  simp [derGetTlv, h]

theorem derGetTlv_rejects_noncanonical_82 (tag lo : UInt8) (rest : List UInt8) :
    derGetTlv (tag :: 0x82 :: 0x00 :: lo :: rest) tag = none := by
  have hlo : lo.toNat < 256 := lo.toBitVec.isLt
  simp [derGetTlv, hlo]

theorem derGetTlv_encode_roundtrip (tag : UInt8) (val rest enc : List UInt8)
    (henc : derEncodeTlv tag val = some enc) :
    derGetTlv (enc ++ rest) tag = some (val, rest) := by
  unfold derEncodeTlv at henc
  by_cases h1 : val.length < 0x80
  · simp only [h1, ↓reduceIte, Option.some.injEq] at henc
    subst henc
    simp only [List.cons_append, derGetTlv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : val.length < 256), h1,
      List.length_append, show ¬ (val.length + rest.length < val.length) by omega,
      List.take_left, List.drop_left]
  · by_cases h2 : val.length < 256
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at henc
      subst henc
      simp only [List.cons_append, derGetTlv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        show ¬ ((0x81 : UInt8).toNat < 0x80) by decide, beq_self_eq_true,
        UInt8.toNat_ofNat', Nat.mod_eq_of_lt h2,
        show decide (val.length < 0x80) = false from decide_eq_false h1,
        List.length_append, show decide (val.length + rest.length < val.length) = false by
          exact decide_eq_false (by omega),
        Bool.or_self, List.take_left, List.drop_left]
    · by_cases h3 : val.length < 65536
      · simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at henc
        subst henc
        have hlen : (UInt8.ofNat ((val.length / 256) % 256)).toNat * 256 +
            (UInt8.ofNat (val.length % 256)).toNat = val.length := by
          simp only [UInt8.toNat_ofNat', Nat.mod_mod]; omega
        simp only [encodeU16BE, List.cons_append, List.nil_append, derGetTlv, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, show ¬ ((0x82 : UInt8).toNat < 0x80) by decide,
          show ((0x82 : UInt8) == 0x81) = false by decide, beq_self_eq_true, hlen,
          show decide (val.length < 256) = false from decide_eq_false h2,
          List.length_append, show decide (val.length + rest.length < val.length) = false by
            exact decide_eq_false (by omega),
          Bool.or_self, List.take_left, List.drop_left]
      · simp [h1, h2, h3] at henc

/-- Extracted X.509 v3 Ed25519 certificate fields matching `bssl_x509_extract_ed25519_cert`. -/
structure ExtractedEd25519Cert where
  tbsOff : Nat
  tbsLen : Nat
  sigOff : Nat
  pub32 : List UInt8
  deriving DecidableEq, Repr

/-- Check DER AlgorithmIdentifier SEQUENCE for Ed25519 OID `1.3.101.112` (`2b 65 70`). -/
def isEd25519AlgSeq (alg : List UInt8) : Bool :=
  match derGetTlv alg 0x06 with
  | some (oid, []) => oid == [0x2b, 0x65, 0x70]
  | _ => false

/-- Check DER UTCTime (`0x17`, 13 B) or GeneralizedTime (`0x18`, 15 B). -/
def checkDerTime (bs : List UInt8) : Option (List UInt8) :=
  match bs with
  | 0x17 :: _ =>
    match derGetTlv bs 0x17 with
    | some (t, rest) => if t.length == 13 then some rest else none
    | none => none
  | 0x18 :: _ =>
    match derGetTlv bs 0x18 with
    | some (t, rest) => if t.length == 15 then some rest else none
    | none => none
  | _ => none

def skipTagLoop : Nat → UInt8 → List UInt8 → Option (List UInt8)
  | 0, _, bs => some bs
  | fuel + 1, tag, bs =>
    match bs with
    | b0 :: _ =>
      if b0 == tag then
        match derGetTlv bs tag with
        | some (_, rest) => skipTagLoop fuel tag rest
        | none => none
      else some bs
    | [] => some []

def checkV3ExtList : Nat → List UInt8 → Bool → Option Bool
  | 0, [], bcCa => some bcCa
  | 0, _ :: _, _ => none
  | fuel + 1, bs, bcCa =>
    if bs.isEmpty then some bcCa
    else match derGetTlv bs 0x30 with
    | none => none
    | some (ext0, restExts) =>
      match derGetTlv ext0 0x06 with
      | none => none
      | some (oid, ext1) =>
        let critStep : Option (Bool × List UInt8) :=
          match ext1 with
          | 0x01 :: _ =>
            match derGetTlv ext1 0x01 with
            | some ([0xff], r) => some (true, r)
            | some ([0x00], r) => some (false, r)
            | _ => none
          | _ => some (false, ext1)
        match critStep with
        | none => none
        | some (crit, ext2) =>
          match derGetTlv ext2 0x04 with
          | some (val, []) =>
            if oid == [0x55, 0x1d, 0x13] then
              match derGetTlv val 0x30 with
              | some (bc0, []) =>
                let caStep : Option (Bool × List UInt8) :=
                  match bc0 with
                  | 0x01 :: _ =>
                    match derGetTlv bc0 0x01 with
                    | some ([0xff], r) => some (true, r)
                    | some ([0x00], r) => some (bcCa, r)
                    | _ => none
                  | _ => some (bcCa, bc0)
                match caStep with
                | none => none
                | some (bcCa', bc1) =>
                  let bcEnd :=
                    if bc1.isEmpty then some []
                    else (derGetTlv bc1 0x02).map Prod.snd
                  match bcEnd with
                  | some [] => checkV3ExtList fuel restExts bcCa'
                  | _ => none
              | _ => none
            else
              let knownCrit :=
                oid == [0x55, 0x1d, 0x0f] || oid == [0x55, 0x1d, 0x11] ||
                  oid == [0x55, 0x1d, 0x25]
              if crit && !knownCrit then none
              else checkV3ExtList fuel restExts bcCa
          | _ => none

/-- Check X.509 v3 optional unique IDs, BasicConstraints (`CA:TRUE`), and critical extensions
matching `asym_check_v3_extensions` (`Asymmetric.lean:325-385`). -/
def checkV3Extensions (tbs : List UInt8) (isV3 requireCa : Bool) : Bool :=
  let s1 :=
    match tbs with
    | 0x81 :: _ => if !isV3 then none else skipTagLoop tbs.length 0x81 tbs
    | _ => some tbs
  match s1 with
  | none => false
  | some t1 =>
    let s2 :=
      match t1 with
      | 0x82 :: _ => if !isV3 then none else skipTagLoop t1.length 0x82 t1
      | _ => some t1
    match s2 with
    | none => false
    | some t2 =>
      if t2.isEmpty then !requireCa
      else if !isV3 then false
      else match derGetTlv t2 0xa3 with
      | some (extsWrap, []) =>
        match derGetTlv extsWrap 0x30 with
        | some (extsSeq, []) =>
          match checkV3ExtList extsSeq.length extsSeq false with
          | some bcCa => !requireCa || bcCa
          | none => false
        | _ => false
      | _ => false

def extractSpkiEd25519Pub32 (tbs6 : List UInt8) (isV3 requireCa : Bool) :
    Option (List UInt8) :=
  match derGetTlv tbs6 0x30 with
  | none => none
  | some (spki, tbs7) =>
    match derGetTlv spki 0x30 with
    | none => none
    | some (spkiAlg, spki1) =>
      if !isEd25519AlgSeq spkiAlg then none
      else match derGetTlv spki1 0x03 with
      | some (pkBits, []) =>
        if pkBits.length != 33 || pkBits[0]? != some 0 then none
        else if !checkV3Extensions tbs7 isV3 requireCa then none
        else some (pkBits.drop 1)
      | _ => none

theorem extractSpkiEd25519Pub32_length {tbs6 : List UInt8} {isV3 req : Bool} {pk : List UInt8}
    (h : extractSpkiEd25519Pub32 tbs6 isV3 req = some pk) :
    pk.length = 32 := by
  unfold extractSpkiEd25519Pub32 at h
  cases h1 : derGetTlv tbs6 0x30 with
  | none => simp [h1] at h
  | some p1 =>
    simp only [h1] at h
    cases h2 : derGetTlv p1.1 0x30 with
    | none => simp [h2] at h
    | some p2 =>
      simp only [h2] at h
      by_cases ha : (!isEd25519AlgSeq p2.1) = true
      · simp [ha] at h
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        cases h3 : derGetTlv p2.2 0x03 with
        | none => simp [h3] at h
        | some p3 =>
          rcases p3 with ⟨pkBits, rest⟩
          cases rest with
          | cons _ _ => simp [h3] at h
          | nil =>
            simp only [h3] at h
            by_cases hpk : (pkBits.length != 33 || pkBits[0]? != some 0) = true
            · simp [hpk] at h
            · simp only [hpk, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hv : (!checkV3Extensions p1.2 isV3 req) = true
              · simp [hv] at h
              · simp only [hv, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                subst h
                simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hpk
                simp [hpk.1]

/-- Pure X.509 v3 Ed25519 certificate parser matching `asym_extract_ed25519_cert_impl`
(`Asymmetric.lean:389-451`). -/
def extractEd25519Cert (certDer : List UInt8) (requireCa : Bool) :
    Option ExtractedEd25519Cert :=
  let certLen := certDer.length
  match derGetTlv certDer 0x30 with
  | some (certSeq, []) =>
    if certSeq.length > certLen then none
    else
      let tbsOff := certLen - certSeq.length
      match derGetTlv certSeq 0x30 with
      | none => none
      | some (tbs0, certSeq1) =>
        let tbsEnd := certLen - certSeq1.length
        if tbsEnd ≤ tbsOff then none
        else match derGetTlv certSeq1 0x30 with
        | none => none
        | some (sigAlg, certSeq2) =>
          if !isEd25519AlgSeq sigAlg then none
          else match derGetTlv certSeq2 0x03 with
          | some (sigBits, []) =>
            if sigBits.length != 65 || sigBits[0]? != some 0 || certLen < 64 then none
            else
              let verStep : Option (Bool × List UInt8) :=
                match tbs0 with
                | 0xa0 :: _ =>
                  match derGetTlv tbs0 0xa0 with
                  | some (verWrap, tbsRest) =>
                    match derGetTlv verWrap 0x02 with
                    | some ([v], []) =>
                      if v.toNat > 2 then none else some (v == 2, tbsRest)
                    | _ => none
                  | _ => none
                | _ => some (false, tbs0)
              match verStep with
              | none => none
              | some (isV3, tbs1) =>
                match derGetTlv tbs1 0x02 with
                | none => none
                | some (_, tbs2) =>
                  match derGetTlv tbs2 0x30 with
                  | none => none
                  | some (tbsSigAlg, tbs3) =>
                    if !isEd25519AlgSeq tbsSigAlg then none
                    else match derGetTlv tbs3 0x30 with
                    | none => none
                    | some (_, tbs4) =>
                      match derGetTlv tbs4 0x30 with
                      | none => none
                      | some (validity, tbs5) =>
                        match checkDerTime validity with
                        | none => none
                        | some val1 =>
                          match checkDerTime val1 with
                          | some [] =>
                            match derGetTlv tbs5 0x30 with
                            | none => none
                            | some (_, tbs6) =>
                              match extractSpkiEd25519Pub32 tbs6 isV3 requireCa with
                              | none => none
                              | some pub32 =>
                                some { tbsOff := tbsOff
                                       tbsLen := tbsEnd - tbsOff
                                       sigOff := certLen - 64
                                       pub32 := pub32 }
                          | _ => none
          | _ => none
  | _ => none

/-- Verify a single DER-encoded Ed25519 certificate under `trustedCaPk32`, returning its
32-byte subject public key (`bssl_x509_verify_ed25519{_ca}_der`). -/
def verifyEd25519CertDer (certDer trustedCaPk32 : List UInt8) (requireCa : Bool) :
    Option (List UInt8) :=
  match extractEd25519Cert certDer requireCa with
  | none => none
  | some ext =>
    let tbsBytes := (certDer.drop ext.tbsOff).take ext.tbsLen
    let sigBytes := (certDer.drop ext.sigOff).take 64
    if ed25519VerifySpec trustedCaPk32 tbsBytes sigBytes then some ext.pub32 else none

def verifyChainRev : List (List UInt8) → List UInt8 → Option (List UInt8)
  | [], _ => none
  | [leaf], curPk => verifyEd25519CertDer leaf curPk false
  | ca :: rest, curPk =>
    match verifyEd25519CertDer ca curPk true with
    | none => none
    | some nextPk => verifyChainRev rest nextPk

/-- Verify a TLS 1.3 leaf-first certificate chain `[leaf, inter_1, ..., inter_k]` against
`trustedRootPk32` matching `bssl_x509_verify_peer_cert` (`Handshake.lean:139-203`):
requires `1 ≤ entries.length ≤ 16`, verifies every intermediate with `BasicConstraints CA:TRUE`,
and returns the authenticated 32-byte leaf Ed25519 public key. -/
def verifyEd25519CertChain (entries : List (List UInt8)) (trustedRootPk32 : List UInt8) :
    Option (List UInt8) :=
  if entries.isEmpty || entries.length > 16 then none
  else verifyChainRev entries.reverse trustedRootPk32

theorem extractEd25519Cert_pub_length {certDer : List UInt8} {req : Bool}
    {ext : ExtractedEd25519Cert} (h : extractEd25519Cert certDer req = some ext) :
    ext.pub32.length = 32 := by
  unfold extractEd25519Cert at h
  dsimp only at h
  repeat (first | (split at h <;> try cases h))
  rename_i hspki
  exact extractSpkiEd25519Pub32_length hspki

theorem verifyEd25519CertDer_pub_length {certDer ca : List UInt8} {req : Bool}
    {pk : List UInt8} (h : verifyEd25519CertDer certDer ca req = some pk) :
    pk.length = 32 := by
  unfold verifyEd25519CertDer at h
  cases he : extractEd25519Cert certDer req with
  | none => simp [he] at h
  | some ext =>
    simp only [he] at h
    split at h
    · cases h; exact extractEd25519Cert_pub_length he
    · cases h

theorem verifyEd25519CertChain_empty_none (root : List UInt8) :
    verifyEd25519CertChain [] root = none := rfl

theorem verifyEd25519CertChain_too_long_none (entries : List (List UInt8)) (root : List UInt8)
    (h : entries.length > 16) :
    verifyEd25519CertChain entries root = none := by
  simp [verifyEd25519CertChain, h]

private theorem verifyChainRev_pub_length :
    ∀ (xs : List (List UInt8)) (curPk pk : List UInt8),
      verifyChainRev xs curPk = some pk → pk.length = 32
  | [], _, _, h => by cases h
  | [leaf], curPk, pk, h => verifyEd25519CertDer_pub_length h
  | ca :: c2 :: rest, curPk, pk, h => by
    dsimp only [verifyChainRev] at h
    cases hc : verifyEd25519CertDer ca curPk true with
    | none => simp [hc] at h
    | some nextPk =>
      simp only [hc] at h
      exact verifyChainRev_pub_length (c2 :: rest) nextPk pk h

theorem verifyEd25519CertChain_pub_length {entries : List (List UInt8)} {root pk : List UInt8}
    (h : verifyEd25519CertChain entries root = some pk) :
    pk.length = 32 := by
  unfold verifyEd25519CertChain at h
  split at h
  · cases h
  · exact verifyChainRev_pub_length entries.reverse root pk h

end

-- RFC 8446 §4.4.3 single-NUL `CertificateVerify` input length & separator check (`130B` / `146B`).
#guard
  let th256 := List.replicate 32 (0x11 : UInt8)
  let th384 := List.replicate 48 (0x22 : UInt8)
  let cv256 := Spec.certVerifySigInput true th256
  let cv384 := Spec.certVerifySigInput true th384
  cv256.length == 130 && cv384.length == 146 && cv256[97]? == some 0x00 &&
    cv256[96]? == some 0x79 && cv256[98]? == some 0x11

-- `tls_record.cc` AEAD decrypt (`DECRYPT_ERROR=51`, `BAD_RECORD_MAC=20`) checks (`#guard`).
#guard
  let keys := Crypto.Tls13.rfc8448ExpectedKeySchedule.clientAppKeys
  let zeroInner := Crypto.Tls13.tls13RecordSeal .aes128GcmSha256 keys 2 [] 0x00 4
  let zeroOpenRes := Spec.tlsRecordOpenBssl .aes128GcmSha256 keys 2 zeroInner
  let badTagRes := Spec.tlsRecordOpenBssl .aes128GcmSha256 keys 0
    (Crypto.Tls13.tamperRecordTag Crypto.Tls13.rfc8448ClientAppRec0Expected 0 0x01)
  let ovfSeal := Spec.tlsRecordSealBssl .aes128GcmSha256 keys 0
    (List.replicate 16385 0x41) 0x17 0
  let ovfOk := match ovfSeal with | .error e => e == Spec.sslAdRecordOverflow | .ok _ => false
  ovfOk && zeroOpenRes == .err Spec.sslAdDecryptError && badTagRes == .err Spec.sslAdBadRecordMac

-- `"traffic upd"` key rotation (`tls13_rotate_traffic_key`) KAT (`#guard`).
#guard
  let sec0 := Crypto.Tls13.rfc8448ExpectedKeySchedule.clientAppTraffic
  let sec1 := Spec.rotateTrafficSecret .sha256 sec0
  let keys1 := Crypto.Tls13.deriveTrafficKeys .aes128GcmSha256 sec1
  sec1.length == 32 && keys1.key.length == 16 && keys1.iv.length == 12 && sec1 != sec0

-- HRR `message_hash` transcript replacement (`0xFE || 00 00 20 || SHA-256(CH1)`) KAT (`#guard`).
#guard
  let ch1 := Spec.buildClientHelloMsg (List.replicate 32 0xaa) []
    [Spec.tlsCipherAes128GcmSha256] Spec.namedGroupX25519 (List.replicate 32 0xbb)
  let tr0 := (Spec.BoringTranscript.empty.update ch1).initHash .sha256
  match tr0.updateForHrr with
  | none => false
  | some tr1 =>
    tr1.messages.length == 36 && tr1.messages.take 4 == [0xfe, 0x00, 0x00, 0x20]

end LeanQbe.T.Examples.BoringSsl.Spec
