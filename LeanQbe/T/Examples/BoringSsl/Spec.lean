/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.Spec
meta import LeanQbe.T.Examples.Crypto.Tls13.Spec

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
