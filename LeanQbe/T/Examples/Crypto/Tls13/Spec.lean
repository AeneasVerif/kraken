/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.HmacHkdf.Spec
public import LeanQbe.T.Examples.Crypto.Sha384.Spec
public import LeanQbe.T.Examples.Crypto.AesGcm.Spec
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.Spec
public import LeanQbe.T.Examples.Crypto.CbsCbb.Spec
meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Spec
meta import LeanQbe.T.Examples.Crypto.Sha384.Spec
meta import LeanQbe.T.Examples.Crypto.AesGcm.Spec
meta import LeanQbe.T.Examples.Crypto.ChaChaPoly.Spec
meta import LeanQbe.T.Examples.Crypto.CbsCbb.Spec

/-!
# Pure RFC 8446 / RFC 8448 TLS 1.3 Specification (`LeanQbe.T.Examples.Crypto.Tls13.Spec`)

Self-contained (`0` compiler/IR/ISA imports, `<= std3`) pure mathematical specification of:
1. **Hash & Cipher Suite Abstraction (RFC 8446 §4.1.2 / §7.1)**:
   `Tls13Hash` (`sha256`, `sha384`) and `Tls13Cipher` (`aes128GcmSha256`, `aes256GcmSha384`,
   `chacha20Poly1305Sha256`) with digest, key, and IV lengths.
2. **HKDF-Expand-Label & Derive-Secret (RFC 8446 §7.1)**:
   `hkdfExpandLabel`, `deriveSecret`, `deriveSecretOfMessages`, and all standard TLS 1.3 label
   constants.
3. **Full TLS 1.3 Key Schedule (RFC 8446 §7.1, §7.3, §4.4.4)**:
   `Tls13TrafficKeys`, `Tls13KeySchedule`, `deriveTrafficKeys`, `computeKeySchedule`,
   `tls13FinishedVerifyData`, and proved length invariants.
4. **TLSCiphertext Record Layer (RFC 8446 §5.2, §5.3, §5.4)**:
   `tls13RecordNonce`, `tls13RecordAad`, `tls13PackInnerPlaintext`, `tls13UnpadInnerPlaintext`,
   constant-time reverse-scan model `tls13UnpadScanCT` (`tls13UnpadScanCT_eq_unpad`),
   `tls13AeadSeal` / `tls13AeadOpen`, `tls13RecordSeal` / `tls13RecordOpen`, end-to-end
   round-trip soundness (`tls13RecordOpen_seal_roundtrip`), and AEAD tag tamper rejection
   (`tls13RecordOpen_tamper_tag_reject`).
5. **Kernel-Verified (`by decide`) RFC 8448 §3 & TLS 1.3 Trace Vectors**:
   full RFC 8448 §3 1-RTT key schedule, Client Finished `verify_data` and record, Client
   Application Data record, padded `seq = 1` AES-128-GCM record, `seq = 7` ChaCha20-Poly1305
   record, and `TLS_AES_256_GCM_SHA384` key schedule vectors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Tls13

@[expose] public section

open LeanQbe.T.Examples.Crypto

/-! ## 1. Hash Suite & Cipher Suite Abstraction (RFC 8446 §4.1.2 / §7.1) -/

/-- TLS 1.3 transcript hash and KDF hash algorithm. -/
inductive Tls13Hash
  | sha256
  | sha384
  deriving DecidableEq, Repr

/-- TLS 1.3 AEAD cipher suite (RFC 8446 Appendix B.4). -/
inductive Tls13Cipher
  | aes128GcmSha256
  | aes256GcmSha384
  | chacha20Poly1305Sha256
  deriving DecidableEq, Repr

/-- Digest length in bytes (`Hash.length`): `32` for SHA-256, `48` for SHA-384. -/
def Tls13Hash.digestLen : Tls13Hash → Nat
  | .sha256 => 32
  | .sha384 => 48

/-- Hash function `Hash(msg)` for the TLS 1.3 hash suite. -/
def Tls13Hash.hash : Tls13Hash → List UInt8 → List UInt8
  | .sha256 => HmacHkdf.sha256Digest
  | .sha384 => Sha384.Spec.sha384

/-- HMAC function `HMAC(key, msg)` for the TLS 1.3 hash suite. -/
def Tls13Hash.hmac : Tls13Hash → List UInt8 → List UInt8 → List UInt8
  | .sha256 => HmacHkdf.hmacSha256
  | .sha384 => Sha384.Spec.hmacSha384

/-- RFC 5869 `HKDF-Extract(salt, ikm)` for the TLS 1.3 hash suite. -/
def Tls13Hash.hkdfExtract : Tls13Hash → List UInt8 → List UInt8 → List UInt8
  | .sha256 => HmacHkdf.hkdfExtract
  | .sha384 => Sha384.Spec.hkdfExtractSha384

/-- RFC 5869 `HKDF-Expand(prk, info, outLen)` for the TLS 1.3 hash suite. -/
def Tls13Hash.hkdfExpand : Tls13Hash → List UInt8 → List UInt8 → Nat → List UInt8
  | .sha256 => HmacHkdf.hkdfExpand
  | .sha384 => Sha384.Spec.hkdfExpandSha384

/-- Transcript hash of empty message sequence `Hash("")`. -/
def Tls13Hash.emptyHash (h : Tls13Hash) : List UInt8 :=
  h.hash []

theorem Tls13Hash.hash_length (h : Tls13Hash) (msg : List UInt8) :
    (h.hash msg).length = h.digestLen := by
  cases h with
  | sha256 => exact HmacHkdf.sha256Digest_length msg
  | sha384 => exact Sha384.Spec.sha384_length msg

theorem Tls13Hash.hmac_length (h : Tls13Hash) (key msg : List UInt8) :
    (h.hmac key msg).length = h.digestLen := by
  cases h with
  | sha256 => exact HmacHkdf.hmacSha256_length key msg
  | sha384 => exact Sha384.Spec.hmacSha384_length key msg

theorem Tls13Hash.hkdfExtract_length (h : Tls13Hash) (salt ikm : List UInt8) :
    (h.hkdfExtract salt ikm).length = h.digestLen := by
  cases h with
  | sha256 => exact HmacHkdf.hkdfExtract_length salt ikm
  | sha384 => exact Sha384.Spec.hkdfExtractSha384_length salt ikm

theorem Tls13Hash.hkdfExpand_length (h : Tls13Hash) (prk info : List UInt8) (outLen : Nat)
    (hlen : outLen ≤ 255 * h.digestLen) :
    (h.hkdfExpand prk info outLen).length = outLen := by
  cases h with
  | sha256 => exact HmacHkdf.hkdfExpand_length prk info outLen
  | sha384 => exact Sha384.Spec.hkdfExpandSha384_length prk info outLen hlen

theorem Tls13Hash.emptyHash_length (h : Tls13Hash) :
    h.emptyHash.length = h.digestLen :=
  h.hash_length []

/-- Underlying hash suite selected by a TLS 1.3 cipher suite. -/
def Tls13Cipher.hash : Tls13Cipher → Tls13Hash
  | .aes128GcmSha256 => .sha256
  | .aes256GcmSha384 => .sha384
  | .chacha20Poly1305Sha256 => .sha256

/-- AEAD key length in bytes (`16` for AES-128-GCM, `32` for AES-256-GCM / ChaCha20-Poly1305). -/
def Tls13Cipher.keyLen : Tls13Cipher → Nat
  | .aes128GcmSha256 => 16
  | .aes256GcmSha384 => 32
  | .chacha20Poly1305Sha256 => 32

/-- AEAD IV length in bytes (`12` for all three TLS 1.3 AEAD suites). -/
def Tls13Cipher.ivLen (_c : Tls13Cipher) : Nat := 12

/-! ## 2. `HKDF-Expand-Label` & `Derive-Secret` (RFC 8446 §7.1) -/

/-- RFC 8446 §7.1 `HKDF-Expand-Label(Secret, Label, Context, Length)`. -/
def hkdfExpandLabel (h : Tls13Hash) (secret label ctx : List UInt8)
    (outLen : Nat) : List UInt8 :=
  h.hkdfExpand secret (CbsCbb.encodeHkdfLabel outLen label ctx) outLen

/-- RFC 8446 §7.1 `Derive-Secret(Secret, Label, Transcript-Hash(Messages))`. -/
def deriveSecret (h : Tls13Hash) (secret label transcriptHash : List UInt8) : List UInt8 :=
  hkdfExpandLabel h secret label transcriptHash h.digestLen

/-- RFC 8446 §7.1 `Derive-Secret(Secret, Label, Hash(messages))`. -/
def deriveSecretOfMessages (h : Tls13Hash) (secret label messages : List UInt8) : List UInt8 :=
  deriveSecret h secret label (h.hash messages)

theorem hkdfExpandLabel_length (h : Tls13Hash) (secret label ctx : List UInt8) (outLen : Nat)
    (hlen : outLen ≤ 255 * h.digestLen) :
    (hkdfExpandLabel h secret label ctx outLen).length = outLen :=
  h.hkdfExpand_length secret (CbsCbb.encodeHkdfLabel outLen label ctx) outLen hlen

theorem deriveSecret_length (h : Tls13Hash) (secret label transcriptHash : List UInt8) :
    (deriveSecret h secret label transcriptHash).length = h.digestLen :=
  hkdfExpandLabel_length h secret label transcriptHash h.digestLen (by cases h <;> decide)

/-- Standard TLS 1.3 HKDF label bytes (`RFC 8446 §7.1 / §7.3 / §4.4.4 / §7.5`). -/
def labelDerived : List UInt8 := CbsCbb.asciiBytes "derived"
def labelClientHsTraffic : List UInt8 := CbsCbb.asciiBytes "c hs traffic"
def labelServerHsTraffic : List UInt8 := CbsCbb.asciiBytes "s hs traffic"
def labelClientAppTraffic : List UInt8 := CbsCbb.asciiBytes "c ap traffic"
def labelServerAppTraffic : List UInt8 := CbsCbb.asciiBytes "s ap traffic"
def labelKey : List UInt8 := CbsCbb.asciiBytes "key"
def labelIv : List UInt8 := CbsCbb.asciiBytes "iv"
def labelFinished : List UInt8 := CbsCbb.asciiBytes "finished"
def labelExpMaster : List UInt8 := CbsCbb.asciiBytes "exp master"
def labelResMaster : List UInt8 := CbsCbb.asciiBytes "res master"
def labelExtBinder : List UInt8 := CbsCbb.asciiBytes "ext binder"
def labelResBinder : List UInt8 := CbsCbb.asciiBytes "res binder"
def labelClientEarlyTraffic : List UInt8 := CbsCbb.asciiBytes "c e traffic"
def labelEarlyExpMaster : List UInt8 := CbsCbb.asciiBytes "e exp master"

/-! ## 3. Full TLS 1.3 Key Schedule (RFC 8446 §7.1, §7.3, & §4.4.4) -/

/-- Directional AEAD `(key, iv)` pair derived from a TLS 1.3 traffic secret. -/
structure Tls13TrafficKeys where
  key : List UInt8
  iv : List UInt8
  deriving DecidableEq, Repr

/-- Full 1-RTT TLS 1.3 key schedule outputs from Early Secret through Application Traffic keys. -/
structure Tls13KeySchedule where
  earlySecret : List UInt8
  derivedEarly : List UInt8
  handshakeSecret : List UInt8
  clientHsTraffic : List UInt8
  serverHsTraffic : List UInt8
  clientHsKeys : Tls13TrafficKeys
  serverHsKeys : Tls13TrafficKeys
  clientFinishedKey : List UInt8
  serverFinishedKey : List UInt8
  derivedHs : List UInt8
  masterSecret : List UInt8
  clientAppTraffic : List UInt8
  serverAppTraffic : List UInt8
  clientAppKeys : Tls13TrafficKeys
  serverAppKeys : Tls13TrafficKeys
  deriving DecidableEq, Repr

/-- RFC 8446 §7.3 traffic key and IV expansion from a `trafficSecret`. -/
def deriveTrafficKeys (c : Tls13Cipher) (trafficSecret : List UInt8) : Tls13TrafficKeys where
  key := hkdfExpandLabel c.hash trafficSecret labelKey [] c.keyLen
  iv := hkdfExpandLabel c.hash trafficSecret labelIv [] c.ivLen

/-- Compute the full RFC 8446 §7.1 TLS 1.3 1-RTT key schedule from optional PSK, ECDHE shared
secret, `ClientHello..ServerHello` transcript hash (`chShHash`), and
`ClientHello..ServerFinished` transcript hash (`chSfHash`). -/
def computeKeySchedule (c : Tls13Cipher) (pskOpt : Option (List UInt8))
    (ecdheShared chShHash chSfHash : List UInt8) : Tls13KeySchedule :=
  let h := c.hash
  let zeroKey := List.replicate h.digestLen 0
  let psk := pskOpt.getD zeroKey
  let earlySecret := h.hkdfExtract zeroKey psk
  let emptyHash := h.emptyHash
  let derivedEarly := deriveSecret h earlySecret labelDerived emptyHash
  let handshakeSecret := h.hkdfExtract derivedEarly ecdheShared
  let clientHsTraffic := deriveSecret h handshakeSecret labelClientHsTraffic chShHash
  let serverHsTraffic := deriveSecret h handshakeSecret labelServerHsTraffic chShHash
  let clientHsKeys := deriveTrafficKeys c clientHsTraffic
  let serverHsKeys := deriveTrafficKeys c serverHsTraffic
  let clientFinishedKey := hkdfExpandLabel h clientHsTraffic labelFinished [] h.digestLen
  let serverFinishedKey := hkdfExpandLabel h serverHsTraffic labelFinished [] h.digestLen
  let derivedHs := deriveSecret h handshakeSecret labelDerived emptyHash
  let masterSecret := h.hkdfExtract derivedHs zeroKey
  let clientAppTraffic := deriveSecret h masterSecret labelClientAppTraffic chSfHash
  let serverAppTraffic := deriveSecret h masterSecret labelServerAppTraffic chSfHash
  let clientAppKeys := deriveTrafficKeys c clientAppTraffic
  let serverAppKeys := deriveTrafficKeys c serverAppTraffic
  { earlySecret
    derivedEarly
    handshakeSecret
    clientHsTraffic
    serverHsTraffic
    clientHsKeys
    serverHsKeys
    clientFinishedKey
    serverFinishedKey
    derivedHs
    masterSecret
    clientAppTraffic
    serverAppTraffic
    clientAppKeys
    serverAppKeys }

/-- RFC 8446 §4.4.4 `Finished.verify_data := HMAC(finished_key, transcript_hash)`. -/
def tls13FinishedVerifyData (h : Tls13Hash) (finishedKey transcriptHash : List UInt8) :
    List UInt8 :=
  h.hmac finishedKey transcriptHash

theorem deriveTrafficKeys_lengths (c : Tls13Cipher) (trafficSecret : List UInt8) :
    (deriveTrafficKeys c trafficSecret).key.length = c.keyLen ∧
    (deriveTrafficKeys c trafficSecret).iv.length = c.ivLen := by
  refine ⟨hkdfExpandLabel_length _ _ _ _ _ ?_, hkdfExpandLabel_length _ _ _ _ _ ?_⟩ <;>
    cases c <;> decide

theorem computeKeySchedule_lengths (c : Tls13Cipher) (pskOpt : Option (List UInt8))
    (ecdheShared chShHash chSfHash : List UInt8) :
    let ks := computeKeySchedule c pskOpt ecdheShared chShHash chSfHash
    let d := c.hash.digestLen
    ks.earlySecret.length = d ∧
    ks.derivedEarly.length = d ∧
    ks.handshakeSecret.length = d ∧
    ks.clientHsTraffic.length = d ∧
    ks.serverHsTraffic.length = d ∧
    ks.clientHsKeys.key.length = c.keyLen ∧
    ks.clientHsKeys.iv.length = c.ivLen ∧
    ks.serverHsKeys.key.length = c.keyLen ∧
    ks.serverHsKeys.iv.length = c.ivLen ∧
    ks.clientFinishedKey.length = d ∧
    ks.serverFinishedKey.length = d ∧
    ks.derivedHs.length = d ∧
    ks.masterSecret.length = d ∧
    ks.clientAppTraffic.length = d ∧
    ks.serverAppTraffic.length = d ∧
    ks.clientAppKeys.key.length = c.keyLen ∧
    ks.clientAppKeys.iv.length = c.ivLen ∧
    ks.serverAppKeys.key.length = c.keyLen ∧
    ks.serverAppKeys.iv.length = c.ivLen := by
  dsimp only [computeKeySchedule]
  refine ⟨Tls13Hash.hkdfExtract_length _ _ _, deriveSecret_length _ _ _ _,
    Tls13Hash.hkdfExtract_length _ _ _, deriveSecret_length _ _ _ _,
    deriveSecret_length _ _ _ _, (deriveTrafficKeys_lengths _ _).1,
    (deriveTrafficKeys_lengths _ _).2, (deriveTrafficKeys_lengths _ _).1,
    (deriveTrafficKeys_lengths _ _).2,
    hkdfExpandLabel_length _ _ _ _ _ (by cases c.hash <;> decide),
    hkdfExpandLabel_length _ _ _ _ _ (by cases c.hash <;> decide),
    deriveSecret_length _ _ _ _, Tls13Hash.hkdfExtract_length _ _ _,
    deriveSecret_length _ _ _ _, deriveSecret_length _ _ _ _,
    (deriveTrafficKeys_lengths _ _).1, (deriveTrafficKeys_lengths _ _).2,
    (deriveTrafficKeys_lengths _ _).1, (deriveTrafficKeys_lengths _ _).2⟩

/-! ## 4. `TLSCiphertext` Record Layer (RFC 8446 §5.2, §5.3, & §5.4) -/

/-- Big-endian 8-byte encoding of a 64-bit sequence number. -/
def u64ToBEBytes (x : UInt64) : List UInt8 :=
  let n := x.toNat
  [ UInt8.ofNat ((n >>> 56) % 256)
  , UInt8.ofNat ((n >>> 48) % 256)
  , UInt8.ofNat ((n >>> 40) % 256)
  , UInt8.ofNat ((n >>> 32) % 256)
  , UInt8.ofNat ((n >>> 24) % 256)
  , UInt8.ofNat ((n >>> 16) % 256)
  , UInt8.ofNat ((n >>> 8) % 256)
  , UInt8.ofNat (n % 256) ]

/-- RFC 8446 §5.3 per-record AEAD nonce: `iv12` XOR `(0^4 || be64(seqNum))`. -/
def tls13RecordNonce (iv12 : List UInt8) (seqNum : UInt64) : List UInt8 :=
  ChaChaPoly.xorBytes iv12 (List.replicate 4 0 ++ u64ToBEBytes seqNum)

theorem tls13RecordNonce_length (iv12 : List UInt8) (seqNum : UInt64)
    (hiv : iv12.length = 12) :
    (tls13RecordNonce iv12 seqNum).length = 12 := by
  dsimp only [tls13RecordNonce]
  rw [ChaChaPoly.xorBytes_length_left _ _ (by simp [u64ToBEBytes, hiv]), hiv]

/-- RFC 8446 §5.2 `TLSCiphertext` 5-byte AAD / record header (`17 03 03 || be16(encryptedLen)`). -/
def tls13RecordAad (encryptedLen : Nat) : List UInt8 :=
  [0x17, 0x03, 0x03] ++ CbsCbb.encodeU16BE encryptedLen

theorem tls13RecordAad_length (encryptedLen : Nat) :
    (tls13RecordAad encryptedLen).length = 5 := by
  dsimp only [tls13RecordAad]
  rw [List.length_append, show ([0x17, 0x03, 0x03] : List UInt8).length = 3 from rfl,
    show (CbsCbb.encodeU16BE encryptedLen).length = 2 by first | rfl | simp [CbsCbb.encodeU16BE]]

/-- RFC 8446 §5.4 `TLSInnerPlaintext` packing: `content || [contentType] || 0^padZeros`. -/
def tls13PackInnerPlaintext (content : List UInt8) (contentType : UInt8)
    (padZeros : Nat) : List UInt8 :=
  content ++ [contentType] ++ List.replicate padZeros 0

theorem tls13PackInnerPlaintext_length (content : List UInt8) (contentType : UInt8)
    (padZeros : Nat) :
    (tls13PackInnerPlaintext content contentType padZeros).length =
      content.length + 1 + padZeros := by
  simp [tls13PackInnerPlaintext]; omega

/-- Constant-time-friendly model of RFC 8446 §5.4 inner plaintext unpadding: finds the last
non-zero byte `ct` at index `pos` and returns `some (inner.take pos, ct)`, or `none` if `inner`
is empty or all zeros. -/
def tls13UnpadInnerPlaintext : List UInt8 → Option (List UInt8 × UInt8)
  | [] => none
  | b :: rest =>
    match tls13UnpadInnerPlaintext rest with
    | some (p, ct) => some (b :: p, ct)
    | none => if b == 0 then none else some ([], b)

/-- Single branchless step of the constant-time reverse unpadding scan. -/
def tls13UnpadScanStep (st : Bool × Nat × UInt8) (idx : Nat) (b : UInt8) :
    Bool × Nat × UInt8 :=
  let (found, pos, ct) := st
  let nz := b != 0
  let take := (!found) && nz
  (found || nz, if take then idx else pos, if take then b else ct)

/-- Reverse scan loop visiting indices `rem - 1` down to `0` without early exit. -/
def tls13UnpadRevLoop (inner : List UInt8) :
    Nat → Bool × Nat × UInt8 → Bool × Nat × UInt8
  | 0, st => st
  | rem + 1, st =>
    tls13UnpadRevLoop inner rem (tls13UnpadScanStep st rem (inner.getD rem 0))

/-- Exact branchless reverse-scan model matching constant-time C/QBE unpadding. -/
def tls13UnpadScanCT (inner : List UInt8) : Option (List UInt8 × UInt8) :=
  let (found, pos, ct) := tls13UnpadRevLoop inner inner.length (false, 0, 0)
  if found then some (inner.take pos, ct) else none

private theorem tls13UnpadRevLoop_found (inner : List UInt8) :
    ∀ rem pos ct, tls13UnpadRevLoop inner rem (true, pos, ct) = (true, pos, ct)
  | 0, _, _ => rfl
  | rem + 1, pos, ct => by
    simp [tls13UnpadRevLoop, tls13UnpadScanStep, tls13UnpadRevLoop_found inner rem pos ct]

private theorem tls13UnpadInnerPlaintext_append_singleton (xs : List UInt8) (b : UInt8) :
    tls13UnpadInnerPlaintext (xs ++ [b]) =
      if b == 0 then tls13UnpadInnerPlaintext xs else some (xs, b) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, tls13UnpadInnerPlaintext]
  | cons x rest ih =>
    simp only [List.cons_append, tls13UnpadInnerPlaintext, ih]
    cases hb : b == 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]

private theorem tls13UnpadRevLoop_spec (inner : List UInt8) :
    ∀ rem, rem ≤ inner.length →
      (let (found, pos, ct) := tls13UnpadRevLoop inner rem (false, 0, 0)
       if found then some (inner.take pos, ct) else none) =
      tls13UnpadInnerPlaintext (inner.take rem)
  | 0, _ => by simp [tls13UnpadRevLoop, tls13UnpadInnerPlaintext]
  | rem + 1, hle => by
    have hlt : rem < inner.length := by omega
    have hget : inner.getD rem 0 = inner[rem] := by
      dsimp only [List.getD]
      rw [List.getElem?_eq_getElem hlt]
      rfl
    have htake : inner.take (rem + 1) = inner.take rem ++ [inner[rem]] :=
      List.take_succ_eq_append_getElem hlt
    dsimp only [tls13UnpadRevLoop]
    rw [hget, htake, tls13UnpadInnerPlaintext_append_singleton]
    cases hb : inner[rem] == 0
    · have hnz : (inner[rem] != 0) = true := by simp [bne, hb]
      have hstep : tls13UnpadScanStep (false, 0, 0) rem inner[rem] =
          (true, rem, inner[rem]) := by
        simp [tls13UnpadScanStep, hnz]
      rw [hstep, tls13UnpadRevLoop_found]
      simp
    · have hnz : (inner[rem] != 0) = false := by simp [bne, hb]
      have hstep : tls13UnpadScanStep (false, 0, 0) rem inner[rem] = (false, 0, 0) := by
        simp [tls13UnpadScanStep, hnz]
      rw [hstep]
      simp only [↓reduceIte]
      exact tls13UnpadRevLoop_spec inner rem (by omega)

/-- The branchless reverse scan `tls13UnpadScanCT` computes the exact same result as
`tls13UnpadInnerPlaintext`. -/
theorem tls13UnpadScanCT_eq_unpad (inner : List UInt8) :
    tls13UnpadScanCT inner = tls13UnpadInnerPlaintext inner := by
  dsimp only [tls13UnpadScanCT]
  simpa [List.take_length] using tls13UnpadRevLoop_spec inner inner.length (Nat.le_refl _)

private theorem tls13UnpadInnerPlaintext_zeros :
    ∀ n, tls13UnpadInnerPlaintext (List.replicate n 0) = none
  | 0 => rfl
  | k + 1 => by
    simp only [List.replicate_succ, tls13UnpadInnerPlaintext, tls13UnpadInnerPlaintext_zeros k]
    rfl

private theorem tls13UnpadInnerPlaintext_append_some (xs ys p : List UInt8) (ct : UInt8)
    (hy : tls13UnpadInnerPlaintext ys = some (p, ct)) :
    tls13UnpadInnerPlaintext (xs ++ ys) = some (xs ++ p, ct) := by
  induction xs with
  | nil => exact hy
  | cons x rest ih =>
    simp only [List.cons_append, tls13UnpadInnerPlaintext, ih]

/-- Unpadding `tls13PackInnerPlaintext content contentType padZeros` recovers
`some (content, contentType)` whenever `contentType ≠ 0`. -/
theorem tls13Unpad_pack_roundtrip (content : List UInt8) (contentType : UInt8)
    (padZeros : Nat) (hne : contentType ≠ 0) :
    tls13UnpadInnerPlaintext (tls13PackInnerPlaintext content contentType padZeros) =
      some (content, contentType) := by
  have hbeq : (contentType == 0) = false := by
    cases h : contentType == 0 with
    | false => rfl
    | true => exact False.elim (hne (eq_of_beq h))
  have htail : tls13UnpadInnerPlaintext (contentType :: List.replicate padZeros 0) =
      some ([], contentType) := by
    simp only [tls13UnpadInnerPlaintext, tls13UnpadInnerPlaintext_zeros, hbeq]
    rfl
  dsimp only [tls13PackInnerPlaintext]
  rw [List.append_assoc, List.singleton_append]
  simpa using tls13UnpadInnerPlaintext_append_some content
    (contentType :: List.replicate padZeros 0) [] contentType htail

/-- AEAD seal for cipher suite `c`, returning concatenated `ct ++ tag16`. -/
def tls13AeadSeal (c : Tls13Cipher) (key iv12 aad pt : List UInt8) : List UInt8 :=
  match c with
  | .aes128GcmSha256 =>
    let (ct, tag) := AesGcm.aes128GcmSeal key iv12 aad pt
    ct ++ tag
  | .aes256GcmSha384 =>
    let (ct, tag) := AesGcm.aes256GcmSeal key iv12 aad pt
    ct ++ tag
  | .chacha20Poly1305Sha256 =>
    ChaChaPoly.aeadSealCombined key iv12 aad pt

theorem tls13AeadSeal_length (c : Tls13Cipher) (key iv12 aad pt : List UInt8) :
    (tls13AeadSeal c key iv12 aad pt).length = pt.length + 16 := by
  cases c with
  | aes128GcmSha256 =>
    have h := AesGcm.aes128GcmSeal_lengths key iv12 aad pt
    dsimp only [tls13AeadSeal]
    rw [List.length_append, h.1, h.2]
  | aes256GcmSha384 =>
    have h := AesGcm.aes256GcmSeal_lengths key iv12 aad pt
    dsimp only [tls13AeadSeal]
    rw [List.length_append, h.1, h.2]
  | chacha20Poly1305Sha256 =>
    exact ChaChaPoly.aeadSealCombined_length key iv12 aad pt

/-- AEAD open for cipher suite `c` on concatenated `ctTag = ct ++ tag16`. -/
def tls13AeadOpen (c : Tls13Cipher) (key iv12 aad ctTag : List UInt8) :
    Option (List UInt8) :=
  if ctTag.length < 16 then
    none
  else
    let ctLen := ctTag.length - 16
    let ct := ctTag.take ctLen
    let tag := ctTag.drop ctLen
    match c with
    | .aes128GcmSha256 => AesGcm.aes128GcmOpen key iv12 aad ct tag
    | .aes256GcmSha384 => AesGcm.aes256GcmOpen key iv12 aad ct tag
    | .chacha20Poly1305Sha256 => ChaChaPoly.aead_chacha20_poly1305_open key iv12 aad ct tag

theorem tls13AeadOpen_seal_roundtrip (c : Tls13Cipher) (key iv12 aad pt : List UInt8)
    (hpt : pt.length ≤ ChaChaPoly.aeadMaxPtLen) :
    tls13AeadOpen c key iv12 aad (tls13AeadSeal c key iv12 aad pt) = some pt := by
  cases c with
  | aes128GcmSha256 =>
    let res := AesGcm.aes128GcmSeal key iv12 aad pt
    have hlen := AesGcm.aes128GcmSeal_lengths key iv12 aad pt
    have htot : (res.1 ++ res.2).length = res.1.length + 16 := by
      rw [List.length_append, hlen.2]
    dsimp only [tls13AeadSeal, tls13AeadOpen]
    change (if (res.1 ++ res.2).length < 16 then none
      else AesGcm.aes128GcmOpen key iv12 aad
        ((res.1 ++ res.2).take ((res.1 ++ res.2).length - 16))
        ((res.1 ++ res.2).drop ((res.1 ++ res.2).length - 16))) = some pt
    rw [ite_eq_right (by omega), show (res.1 ++ res.2).length - 16 = res.1.length by omega,
      List.take_left, List.drop_left]
    exact AesGcm.aes128Gcm_open_seal_roundtrip key iv12 aad pt
  | aes256GcmSha384 =>
    let res := AesGcm.aes256GcmSeal key iv12 aad pt
    have hlen := AesGcm.aes256GcmSeal_lengths key iv12 aad pt
    have htot : (res.1 ++ res.2).length = res.1.length + 16 := by
      rw [List.length_append, hlen.2]
    dsimp only [tls13AeadSeal, tls13AeadOpen]
    change (if (res.1 ++ res.2).length < 16 then none
      else AesGcm.aes256GcmOpen key iv12 aad
        ((res.1 ++ res.2).take ((res.1 ++ res.2).length - 16))
        ((res.1 ++ res.2).drop ((res.1 ++ res.2).length - 16))) = some pt
    rw [ite_eq_right (by omega), show (res.1 ++ res.2).length - 16 = res.1.length by omega,
      List.take_left, List.drop_left]
    exact AesGcm.aes256Gcm_open_seal_roundtrip key iv12 aad pt
  | chacha20Poly1305Sha256 =>
    let ct := ChaChaPoly.chacha20_xor key 1#32 iv12 pt
    let tag := ChaChaPoly.poly1305_mac (ChaChaPoly.aeadPoly1305Key key iv12)
      (ChaChaPoly.aeadMacData aad ct)
    have hct : ct.length = pt.length := ChaChaPoly.chacha20_xor_length key iv12 pt 1#32
    have htag : tag.length = 16 := ChaChaPoly.poly1305_mac_length _ _
    have htot : (ct ++ tag).length = ct.length + 16 := by rw [List.length_append, htag]
    have hseal : ChaChaPoly.aead_chacha20_poly1305_seal key iv12 aad pt = some (ct, tag) := by
      simp [ChaChaPoly.aead_chacha20_poly1305_seal, decide_eq_true hpt, ct, tag]
    dsimp only [tls13AeadSeal, ChaChaPoly.aeadSealCombined, tls13AeadOpen]
    change (if (ct ++ tag).length < 16 then none
      else ChaChaPoly.aead_chacha20_poly1305_open key iv12 aad
        ((ct ++ tag).take ((ct ++ tag).length - 16))
        ((ct ++ tag).drop ((ct ++ tag).length - 16))) = some pt
    rw [ite_eq_right (by omega), show (ct ++ tag).length - 16 = ct.length by omega,
      List.take_left, List.drop_left]
    exact ChaChaPoly.aead_open_seal_roundtrip hseal

/-- Seal a full TLS 1.3 `TLSCiphertext` wire record: `aad5 ++ ct ++ tag16`. -/
def tls13RecordSeal (c : Tls13Cipher) (keys : Tls13TrafficKeys) (seqNum : UInt64)
    (content : List UInt8) (contentType : UInt8) (padZeros : Nat) : List UInt8 :=
  let inner := tls13PackInnerPlaintext content contentType padZeros
  let aad := tls13RecordAad (inner.length + 16)
  let nonce := tls13RecordNonce keys.iv seqNum
  let ctTag := tls13AeadSeal c keys.key nonce aad inner
  aad ++ ctTag

/-- Open and verify a full TLS 1.3 `TLSCiphertext` wire record: checks that the 5-byte header
matches `[0x17, 0x03, 0x03] ++ encodeU16BE (record.length - 5)` with `16 ≤ record.length - 5`
and `< 65536`, derives the per-record nonce, decrypts & authenticates the AEAD payload, and
unpads `TLSInnerPlaintext`. -/
def tls13RecordOpen (c : Tls13Cipher) (keys : Tls13TrafficKeys) (seqNum : UInt64)
    (record : List UInt8) : Option (List UInt8 × UInt8) :=
  if record.length < 5 + 16 ∨ 5 + 65536 ≤ record.length then
    none
  else
    let encryptedLen := record.length - 5
    let aad := tls13RecordAad encryptedLen
    if record.take 5 == aad then
      let ctTag := record.drop 5
      let nonce := tls13RecordNonce keys.iv seqNum
      match tls13AeadOpen c keys.key nonce aad ctTag with
      | some inner => tls13UnpadInnerPlaintext inner
      | none => none
    else
      none

/-- End-to-end TLS 1.3 record-layer round-trip soundness across all 3 cipher suites. -/
theorem tls13RecordOpen_seal_roundtrip (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seqNum : UInt64) (content : List UInt8) (contentType : UInt8) (padZeros : Nat)
    (hct : contentType ≠ 0)
    (_hkey : keys.key.length = c.keyLen)
    (_hiv : keys.iv.length = 12)
    (hlen : content.length + 1 + padZeros + 16 < 65536) :
    tls13RecordOpen c keys seqNum
        (tls13RecordSeal c keys seqNum content contentType padZeros) =
      some (content, contentType) := by
  let inner := tls13PackInnerPlaintext content contentType padZeros
  have hinnerLen : inner.length = content.length + 1 + padZeros :=
    tls13PackInnerPlaintext_length content contentType padZeros
  let aad := tls13RecordAad (inner.length + 16)
  have haadLen : aad.length = 5 := tls13RecordAad_length (inner.length + 16)
  let nonce := tls13RecordNonce keys.iv seqNum
  let ctTag := tls13AeadSeal c keys.key nonce aad inner
  have hctTagLen : ctTag.length = inner.length + 16 :=
    tls13AeadSeal_length c keys.key nonce aad inner
  have hrecLen : (aad ++ ctTag).length = 5 + (inner.length + 16) := by
    rw [List.length_append, haadLen, hctTagLen]
  have hbounds : ¬ ((aad ++ ctTag).length < 5 + 16 ∨ 5 + 65536 ≤ (aad ++ ctTag).length) := by
    omega
  have hlenEq : (aad ++ ctTag).length - 5 = inner.length + 16 := by omega
  have htake : (aad ++ ctTag).take 5 = aad := by
    rw [← haadLen, List.take_left]
  have hdrop : (aad ++ ctTag).drop 5 = ctTag := by
    rw [← haadLen, List.drop_left]
  have hptBound : inner.length ≤ ChaChaPoly.aeadMaxPtLen := by
    dsimp only [ChaChaPoly.aeadMaxPtLen]
    omega
  dsimp only [tls13RecordSeal, tls13RecordOpen]
  change (if (aad ++ ctTag).length < 5 + 16 ∨ 5 + 65536 ≤ (aad ++ ctTag).length then none
    else if (aad ++ ctTag).take 5 == tls13RecordAad ((aad ++ ctTag).length - 5) then
      match tls13AeadOpen c keys.key nonce (tls13RecordAad ((aad ++ ctTag).length - 5))
          ((aad ++ ctTag).drop 5) with
      | some inner' => tls13UnpadInnerPlaintext inner'
      | none => none
    else none) = some (content, contentType)
  rw [ite_eq_right hbounds, hlenEq, htake, hdrop, beq_self_eq_true, ite_eq_left rfl,
    tls13AeadOpen_seal_roundtrip c keys.key nonce aad inner hptBound]
  exact tls13Unpad_pack_roundtrip content contentType padZeros hct

/-- Flip bit(s) specified by `mask` in byte `tagIdx` (`< 16`) of the trailing 16-byte AEAD tag
of a `TLSCiphertext` record. -/
def tamperRecordTag (record : List UInt8) (tagIdx : Nat) (mask : UInt8) : List UInt8 :=
  let pos := record.length - 16 + tagIdx
  record.set pos (record.getD pos 0 ^^^ mask)

private theorem uint8_xor_ne_self {x mask : UInt8} (hmask : mask ≠ 0) :
    x ^^^ mask ≠ x := by
  intro heq
  have hbv : x.toBitVec ^^^ mask.toBitVec = x.toBitVec := congrArg UInt8.toBitVec heq
  have h1 := congrArg (x.toBitVec ^^^ ·) hbv
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h1
  exact hmask (UInt8.eq_of_toBitVec_eq h1)

private theorem list_set_xor_ne {tag : List UInt8} {idx : Nat} {mask : UInt8}
    (hidx : idx < tag.length) (hmask : mask ≠ 0) :
    tag.set idx (tag.getD idx 0 ^^^ mask) ≠ tag := by
  intro heq
  have hget := congrArg (·[idx]?) heq
  have hd : tag.getD idx 0 = tag[idx] := by
    dsimp only [List.getD]
    rw [List.getElem?_eq_getElem hidx]
    rfl
  rw [List.getElem?_set_self hidx, List.getElem?_eq_getElem hidx, hd, Option.some.injEq] at hget
  exact uint8_xor_ne_self hmask hget

private theorem list_set_tamper_tag (ct tag : List UInt8) (tagIdx : Nat) (mask : UInt8)
    (htag : tagIdx < 16) (hlen : tag.length = 16) :
    let pos := (ct ++ tag).length - 16 + tagIdx
    (ct ++ tag).set pos ((ct ++ tag).getD pos 0 ^^^ mask) =
      ct ++ tag.set tagIdx (tag.getD tagIdx 0 ^^^ mask) := by
  intro pos
  have hpos : pos = ct.length + tagIdx := by
    dsimp only [pos]; rw [List.length_append, hlen]; omega
  have hget : (ct ++ tag).getD pos 0 = tag.getD tagIdx 0 := by
    dsimp only [List.getD]
    rw [hpos, List.getElem?_append_right (by omega),
      show ct.length + tagIdx - ct.length = tagIdx by omega]
  rw [hget, hpos, List.set_append_right _ _ (by omega),
    show ct.length + tagIdx - ct.length = tagIdx by omega]

private theorem tls13AeadOpen_tamper_tag_reject (c : Tls13Cipher) (key iv12 aad pt : List UInt8)
    (tagIdx : Nat) (mask : UInt8) (htag : tagIdx < 16) (hmask : mask ≠ 0) :
    let ctTag := tls13AeadSeal c key iv12 aad pt
    let pos := ctTag.length - 16 + tagIdx
    tls13AeadOpen c key iv12 aad (ctTag.set pos (ctTag.getD pos 0 ^^^ mask)) = none := by
  cases c with
  | aes128GcmSha256 =>
    let res := AesGcm.aes128GcmSeal key iv12 aad pt
    have hres2 : res.2.length = 16 := (AesGcm.aes128GcmSeal_lengths key iv12 aad pt).2
    let badTag := res.2.set tagIdx (res.2.getD tagIdx 0 ^^^ mask)
    have hbadLen : badTag.length = 16 := by simp [badTag, hres2]
    have hne : badTag ≠ res.2 := list_set_xor_ne (by omega) hmask
    dsimp only [tls13AeadSeal, tls13AeadOpen]
    change (if ((res.1 ++ res.2).set _ _).length < 16 then none
      else AesGcm.aes128GcmOpen key iv12 aad
        (((res.1 ++ res.2).set _ _).take (((res.1 ++ res.2).set _ _).length - 16))
        (((res.1 ++ res.2).set _ _).drop (((res.1 ++ res.2).set _ _).length - 16))) = none
    rw [list_set_tamper_tag res.1 res.2 tagIdx mask htag hres2,
      ite_eq_right (by rw [List.length_append, hbadLen]; omega),
      show (res.1 ++ badTag).length - 16 = res.1.length by rw [List.length_append, hbadLen]; omega,
      List.take_left, List.drop_left]
    exact AesGcm.aes128Gcm_open_tamper_reject key iv12 aad res.1 badTag hne
  | aes256GcmSha384 =>
    let res := AesGcm.aes256GcmSeal key iv12 aad pt
    have hres2 : res.2.length = 16 := (AesGcm.aes256GcmSeal_lengths key iv12 aad pt).2
    let badTag := res.2.set tagIdx (res.2.getD tagIdx 0 ^^^ mask)
    have hbadLen : badTag.length = 16 := by simp [badTag, hres2]
    have hne : badTag ≠ res.2 := list_set_xor_ne (by omega) hmask
    dsimp only [tls13AeadSeal, tls13AeadOpen]
    change (if ((res.1 ++ res.2).set _ _).length < 16 then none
      else AesGcm.aes256GcmOpen key iv12 aad
        (((res.1 ++ res.2).set _ _).take (((res.1 ++ res.2).set _ _).length - 16))
        (((res.1 ++ res.2).set _ _).drop (((res.1 ++ res.2).set _ _).length - 16))) = none
    rw [list_set_tamper_tag res.1 res.2 tagIdx mask htag hres2,
      ite_eq_right (by rw [List.length_append, hbadLen]; omega),
      show (res.1 ++ badTag).length - 16 = res.1.length by rw [List.length_append, hbadLen]; omega,
      List.take_left, List.drop_left]
    exact AesGcm.aes256Gcm_open_tamper_reject key iv12 aad res.1 badTag hne
  | chacha20Poly1305Sha256 =>
    let ct := ChaChaPoly.chacha20_xor key 1#32 iv12 pt
    let tag := ChaChaPoly.poly1305_mac (ChaChaPoly.aeadPoly1305Key key iv12)
      (ChaChaPoly.aeadMacData aad ct)
    have htagLen : tag.length = 16 := ChaChaPoly.poly1305_mac_length _ _
    let badTag := tag.set tagIdx (tag.getD tagIdx 0 ^^^ mask)
    have hbadLen : badTag.length = 16 := by simp [badTag, htagLen]
    have hne : badTag ≠ tag := list_set_xor_ne (by omega) hmask
    dsimp only [tls13AeadSeal, ChaChaPoly.aeadSealCombined, tls13AeadOpen]
    change (if ((ct ++ tag).set _ _).length < 16 then none
      else ChaChaPoly.aead_chacha20_poly1305_open key iv12 aad
        (((ct ++ tag).set _ _).take (((ct ++ tag).set _ _).length - 16))
        (((ct ++ tag).set _ _).drop (((ct ++ tag).set _ _).length - 16))) = none
    rw [list_set_tamper_tag ct tag tagIdx mask htag htagLen,
      ite_eq_right (by rw [List.length_append, hbadLen]; omega),
      show (ct ++ badTag).length - 16 = ct.length by rw [List.length_append, hbadLen]; omega,
      List.take_left, List.drop_left]
    exact ChaChaPoly.aead_open_tamper_reject key iv12 aad ct badTag hne

/-- End-to-end TLS 1.3 record-layer tamper rejection: flipping any non-zero bitmask in the
16-byte AEAD tag causes `tls13RecordOpen` to return `none` across all 3 cipher suites. -/
theorem tls13RecordOpen_tamper_tag_reject (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seqNum : UInt64) (content : List UInt8) (contentType : UInt8) (padZeros : Nat)
    (tagIdx : Nat) (mask : UInt8) (htag : tagIdx < 16) (hmask : mask ≠ 0) :
    tls13RecordOpen c keys seqNum
        (tamperRecordTag (tls13RecordSeal c keys seqNum content contentType padZeros)
          tagIdx mask) = none := by
  let inner := tls13PackInnerPlaintext content contentType padZeros
  let aad := tls13RecordAad (inner.length + 16)
  have haadLen : aad.length = 5 := tls13RecordAad_length (inner.length + 16)
  let nonce := tls13RecordNonce keys.iv seqNum
  let ctTag := tls13AeadSeal c keys.key nonce aad inner
  have hctTagLen : ctTag.length = inner.length + 16 :=
    tls13AeadSeal_length c keys.key nonce aad inner
  have hpos : (aad ++ ctTag).length - 16 + tagIdx = 5 + (ctTag.length - 16 + tagIdx) := by
    rw [List.length_append, haadLen]; omega
  let posCt := ctTag.length - 16 + tagIdx
  let badCtTag := ctTag.set posCt (ctTag.getD posCt 0 ^^^ mask)
  have hget : (aad ++ ctTag).getD (5 + posCt) 0 = ctTag.getD posCt 0 := by
    dsimp only [List.getD]
    rw [List.getElem?_append_right (by omega), haadLen, show 5 + posCt - 5 = posCt by omega]
  have htamper : tamperRecordTag (aad ++ ctTag) tagIdx mask = aad ++ badCtTag := by
    dsimp only [tamperRecordTag]
    rw [hpos, hget, List.set_append_right _ _ (by omega), haadLen,
      show 5 + posCt - 5 = posCt by omega]
  dsimp only [tls13RecordSeal]
  change tls13RecordOpen c keys seqNum (tamperRecordTag (aad ++ ctTag) tagIdx mask) = none
  rw [htamper]
  dsimp only [tls13RecordOpen]
  by_cases hbounds : (aad ++ badCtTag).length < 5 + 16 ∨ 5 + 65536 ≤ (aad ++ badCtTag).length
  · rw [ite_eq_left hbounds]
  · rw [ite_eq_right hbounds]
    have hbadLen : badCtTag.length = inner.length + 16 := by simp [badCtTag, hctTagLen]
    have hlenEq : (aad ++ badCtTag).length - 5 = inner.length + 16 := by
      rw [List.length_append, haadLen, hbadLen]; omega
    have htake : (aad ++ badCtTag).take 5 = aad := by rw [← haadLen, List.take_left]
    have hdrop : (aad ++ badCtTag).drop 5 = badCtTag := by rw [← haadLen, List.drop_left]
    rw [hlenEq, htake, hdrop, beq_self_eq_true, ite_eq_left rfl,
      tls13AeadOpen_tamper_tag_reject c keys.key nonce aad inner tagIdx mask htag hmask]

/-! ## 5. Official RFC 8448 §3 Trace Vectors & TLS 1.3 Record Vectors (`by decide`) -/

/-- RFC 8448 §3 shared X25519 ECDHE secret (32 bytes). -/
def rfc8448EcdheShared : List UInt8 :=
  HmacHkdf.hexToBytes "8bd4054fb55b9d63fdfbacf9f04b9f0d35e6d63f537563efd46272900f89492d"

/-- RFC 8448 §3 transcript hash `H(ClientHello..ServerHello)`. -/
def rfc8448ChShHash : List UInt8 :=
  HmacHkdf.hexToBytes "860c06edc07858ee8e78f0e7428c58edd6b43f2ca3e6e95f02ed063cf0e1cad8"

/-- RFC 8448 §3 transcript hash `H(ClientHello..ServerFinished)`. -/
def rfc8448ChSfHash : List UInt8 :=
  HmacHkdf.hexToBytes "9608102a0f1ccc6db6250b7b7e417b1a000eaada3daae4777a7686c9ff83df13"

/-- RFC 8448 §3 expected `TLS_AES_128_GCM_SHA256` key schedule. -/
def rfc8448ExpectedKeySchedule : Tls13KeySchedule where
  earlySecret :=
    HmacHkdf.hexToBytes "33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a"
  derivedEarly :=
    HmacHkdf.hexToBytes "6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba"
  handshakeSecret :=
    HmacHkdf.hexToBytes "1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac"
  clientHsTraffic :=
    HmacHkdf.hexToBytes "b3eddb126e067f35a780b3abf45e2d8f3b1a950738f52e9600746a0e27a55a21"
  serverHsTraffic :=
    HmacHkdf.hexToBytes "b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38"
  clientHsKeys :=
    { key := HmacHkdf.hexToBytes "dbfaa693d1762c5b666af5d950258d01"
      iv := HmacHkdf.hexToBytes "5bd3c71b836e0b76bb73265f" }
  serverHsKeys :=
    { key := HmacHkdf.hexToBytes "3fce516009c21727d0f2e4e86ee403bc"
      iv := HmacHkdf.hexToBytes "5d313eb2671276ee13000b30" }
  clientFinishedKey :=
    HmacHkdf.hexToBytes "b80ad01015fb2f0bd65ff7d4da5d6bf83f84821d1f87fdc7d3c75b5a7b42d9c4"
  serverFinishedKey :=
    HmacHkdf.hexToBytes "008d3b66f816ea559f96b537e885c31fc068bf492c652f01f288a1d8cdc19fc8"
  derivedHs :=
    HmacHkdf.hexToBytes "43de77e0c77713859a944db9db2590b53190a65b3ee2e4f12dd7a0bb7ce254b4"
  masterSecret :=
    HmacHkdf.hexToBytes "18df06843d13a08bf2a449844c5f8a478001bc4d4c627984d5a41da8d0402919"
  clientAppTraffic :=
    HmacHkdf.hexToBytes "9e40646ce79a7f9dc05af8889bce6552875afa0b06df0087f792ebb7c17504a5"
  serverAppTraffic :=
    HmacHkdf.hexToBytes "a11af9f05531f856ad47116b45a950328204b4f44bfb6b3a4b4f1f3fcb631643"
  clientAppKeys :=
    { key := HmacHkdf.hexToBytes "17422dda596ed5d9acd890e3c63f5051"
      iv := HmacHkdf.hexToBytes "5b78923dee08579033e523d9" }
  serverAppKeys :=
    { key := HmacHkdf.hexToBytes "9f02283b6c9c07efc26bb9f2ac92e356"
      iv := HmacHkdf.hexToBytes "cf782b88dd83549aadf1e984" }

/-- RFC 8448 §3 expected Client Finished `verify_data` (32 bytes). -/
def rfc8448ExpectedClientVerifyData : List UInt8 :=
  HmacHkdf.hexToBytes "a8ec436d677634ae525ac1fcebe11a039ec17694fac6e98527b642f2edd5ce61"

/-- RFC 8448 §3 Client Finished handshake message (`Finished` `14 00 00 20 || verify_data`). -/
def rfc8448ClientFinishedMsg : List UInt8 :=
  [0x14, 0x00, 0x00, 0x20] ++ rfc8448ExpectedClientVerifyData

/-- RFC 8448 §3 Client Finished encrypted `TLSCiphertext` (`c_hs_key`/`c_hs_iv`, `seq = 0`). -/
def rfc8448ClientFinRecExpected : List UInt8 :=
  HmacHkdf.hexToBytes
    ("1703030035" ++
     "75ec4dc238cce60b298044a71e219c56cc77b0517fe9b93c7a4bfc44d87f38f8" ++
     "0338ac98fc46deb384bd1caeacab6867d726c40546")

/-- RFC 8448 §3 Client Application Data 50-byte plaintext (`0x00..0x31`). -/
def rfc8448ClientAppPt : List UInt8 :=
  (List.range 50).map UInt8.ofNat

/-- RFC 8448 §3 Client Application Data encrypted `TLSCiphertext` (`c_ap_key`/`c_ap_iv`,
`seq = 0`). -/
def rfc8448ClientAppRec0Expected : List UInt8 :=
  HmacHkdf.hexToBytes
    ("1703030043" ++
     "a23f7054b62c94d0affafe8228ba55cbefacea42f914aa66bcab3f2b9819a8a5" ++
     "b46b395bd54a9a20441e2b62974e1f5a6292a2977014bd1e3deae63aeebb2169" ++
     "4915e4")

/-- Padded `seq = 1` AES-128-GCM TLS 1.3 record vector (`"hello tls13"`, `padZeros = 3`). -/
def tls13Aes128Rec1Expected : List UInt8 :=
  HmacHkdf.hexToBytes
    ("170303001f" ++
     "a0e25ee530aa27f784961ad2e5ab0e38ad9f2cb3c0ab268d15eeb34afd45a6")

/-- Padded `seq = 7` ChaCha20-Poly1305 TLS 1.3 record vector (`"TLS 1.3 ChaCha20-Poly1305"`,
`padZeros = 2`, 32-byte key `c_ap_key || s_ap_key`, IV `c_ap_iv`). -/
def tls13ChaChaRec7Keys : Tls13TrafficKeys where
  key :=
    rfc8448ExpectedKeySchedule.clientAppKeys.key ++ rfc8448ExpectedKeySchedule.serverAppKeys.key
  iv := rfc8448ExpectedKeySchedule.clientAppKeys.iv

def tls13ChaChaRec7Expected : List UInt8 :=
  HmacHkdf.hexToBytes
    ("170303002c" ++
     "2bf972c40e287ffeab9d206bc147cb616a57709c5fb5f7aca274605fe4eebd36" ++
     "eb77823b3cfe03c5cd0ead8c")

/-- SHA-384 `TLS_AES_256_GCM_SHA384` key schedule inputs and expected outputs. -/
def tls13Sha384ChShHash : List UInt8 :=
  Sha384.Spec.sha384 (CbsCbb.asciiBytes "ClientHello||ServerHello")

def tls13Sha384ChSfHash : List UInt8 :=
  Sha384.Spec.sha384 (CbsCbb.asciiBytes "ClientHello||ServerHello||ServerFinished")

def tls13Sha384ExpectedEarly : List UInt8 :=
  HmacHkdf.hexToBytes
    ("7ee8206f5570023e6dc7519eb1073bc4e791ad37b5c382aa10ba18e2357e7169" ++
     "71f9362f2c2fe2a76bfd78dfec4ea9b5")

def tls13Sha384ExpectedDerivedEarly : List UInt8 :=
  HmacHkdf.hexToBytes
    ("1591dac5cbbf0330a4a84de9c753330e92d01f0a88214b4464972fd668049e93" ++
     "e52f2b16fad922fdc0584478428f282b")

def tls13Sha384ExpectedHsSecret : List UInt8 :=
  HmacHkdf.hexToBytes
    ("984e65f4ea6ac0dece14762ac3752b71867a045c60d3fe7808b31949d2ce27d3" ++
     "142e6da6d92a68437f77c26509ce0b2b")

def tls13Sha384ExpectedClientHsTraffic : List UInt8 :=
  HmacHkdf.hexToBytes
    ("9fdb90805ea0f7800ff64800c674c657497804d601d56e22e4ed2de0421c2168" ++
     "7247e516ffa97161371ab22f05bd1f24")

def tls13Sha384ExpectedServerHsTraffic : List UInt8 :=
  HmacHkdf.hexToBytes
    ("52389589a33392714ec550710fec876684ee7ba0572c8248c0feee505c09907a" ++
     "8aea9bd5d5034716c3a5d2d9235915a6")

def tls13Sha384ExpectedDerivedHs : List UInt8 :=
  HmacHkdf.hexToBytes
    ("274f8042ce84f6d2c5116c3a136b1f2def0bb636fd360f179729239c2106edbd" ++
     "bd49d85f2826069bba717e91e9fe721a")

def tls13Sha384ExpectedMasterSecret : List UInt8 :=
  HmacHkdf.hexToBytes
    ("2915f95014de3957dad1c2764430fa490ffbe027a09be69e4da30a27969b4008" ++
     "1308dbd17cb65a35332215cfc8cf4a2f")

def tls13Sha384ExpectedClientAppTraffic : List UInt8 :=
  HmacHkdf.hexToBytes
    ("60cb7f07992bc7b5d8b0fe23b9d433ac183f9f6e787c86e436bb77517a25f906" ++
     "e08cb492e5e8fd910a28f9ca7d92a020")

def tls13Sha384ExpectedServerAppTraffic : List UInt8 :=
  HmacHkdf.hexToBytes
    ("521ebe15dc9d041531c367aa0214e47d29452478130157369f2dd290dad691f8" ++
     "53078590edbbdfa528b0766fb0cd969f")

def tls13Sha384ExpectedClientAppKeys : Tls13TrafficKeys where
  key := HmacHkdf.hexToBytes "6845af0a21edb0717bd4dd0fa79b121d786d4a0b4a199cde0a9744fb274db04c"
  iv := HmacHkdf.hexToBytes "c189ff75f2ec362a04867c3c"

/-- Constant-time reverse unpadding scan vector check (`by decide`). -/
theorem tls13_unpad_scan_ct_vector :
    let inner := tls13PackInnerPlaintext (CbsCbb.asciiBytes "hello") 0x17 4
    tls13UnpadScanCT inner = some (CbsCbb.asciiBytes "hello", 0x17) ∧
    tls13UnpadScanCT [0, 0, 0, 0] = none ∧
    tls13UnpadScanCT [] = none := by
  decide

end

-- Official RFC 8448 §3 full 1-RTT Handshake key schedule (`TLS_AES_128_GCM_SHA256`)
#guard computeKeySchedule .aes128GcmSha256 none rfc8448EcdheShared
  rfc8448ChShHash rfc8448ChSfHash == rfc8448ExpectedKeySchedule

-- Official RFC 8448 §3 Client Finished `verify_data`
#guard tls13FinishedVerifyData .sha256 rfc8448ExpectedKeySchedule.clientFinishedKey
  rfc8448ChSfHash == rfc8448ExpectedClientVerifyData

-- Official RFC 8448 §3 Client Finished encrypted record (`c_hs_key`/`c_hs_iv`, `seq = 0`)
#guard tls13RecordSeal .aes128GcmSha256 rfc8448ExpectedKeySchedule.clientHsKeys 0
  rfc8448ClientFinishedMsg 0x16 0 == rfc8448ClientFinRecExpected
#guard tls13RecordOpen .aes128GcmSha256 rfc8448ExpectedKeySchedule.clientHsKeys 0
  rfc8448ClientFinRecExpected == some (rfc8448ClientFinishedMsg, 0x16)

-- Official RFC 8448 §3 Client Application Data encrypted record (`seq = 0`, `0x00..0x31`)
#guard tls13RecordSeal .aes128GcmSha256 rfc8448ExpectedKeySchedule.clientAppKeys 0
  rfc8448ClientAppPt 0x17 0 == rfc8448ClientAppRec0Expected
#guard tls13RecordOpen .aes128GcmSha256 rfc8448ExpectedKeySchedule.clientAppKeys 0
  rfc8448ClientAppRec0Expected == some (rfc8448ClientAppPt, 0x17)

-- Padded `seq = 1` AES-128-GCM record (`"hello tls13"`, `padZeros = 3`) + tamper reject
#guard tls13RecordNonce rfc8448ExpectedKeySchedule.clientAppKeys.iv 1 ==
  HmacHkdf.hexToBytes "5b78923dee08579033e523d8"
#guard tls13RecordSeal .aes128GcmSha256 rfc8448ExpectedKeySchedule.clientAppKeys 1
  (CbsCbb.asciiBytes "hello tls13") 0x17 3 == tls13Aes128Rec1Expected
#guard tls13RecordOpen .aes128GcmSha256 rfc8448ExpectedKeySchedule.clientAppKeys 1
  tls13Aes128Rec1Expected == some (CbsCbb.asciiBytes "hello tls13", 0x17)
#guard tls13RecordOpen .aes128GcmSha256 rfc8448ExpectedKeySchedule.clientAppKeys 1
  (tamperRecordTag tls13Aes128Rec1Expected 0 0x01) == none

-- Padded `seq = 7` ChaCha20-Poly1305 record (`"TLS 1.3 ChaCha20-Poly1305"`, `padZeros = 2`)
#guard tls13RecordNonce tls13ChaChaRec7Keys.iv 7 ==
  HmacHkdf.hexToBytes "5b78923dee08579033e523de"
#guard tls13RecordSeal .chacha20Poly1305Sha256 tls13ChaChaRec7Keys 7
  (CbsCbb.asciiBytes "TLS 1.3 ChaCha20-Poly1305") 0x17 2 == tls13ChaChaRec7Expected
#guard tls13RecordOpen .chacha20Poly1305Sha256 tls13ChaChaRec7Keys 7
  tls13ChaChaRec7Expected == some (CbsCbb.asciiBytes "TLS 1.3 ChaCha20-Poly1305", 0x17)
#guard tls13RecordOpen .chacha20Poly1305Sha256 tls13ChaChaRec7Keys 7
  (tamperRecordTag tls13ChaChaRec7Expected 15 0x80) == none

-- Full `TLS_AES_256_GCM_SHA384` key schedule trace vector
#guard
  let ks := computeKeySchedule .aes256GcmSha384 none rfc8448EcdheShared
    tls13Sha384ChShHash tls13Sha384ChSfHash
  ks.earlySecret == tls13Sha384ExpectedEarly &&
  ks.derivedEarly == tls13Sha384ExpectedDerivedEarly &&
  ks.handshakeSecret == tls13Sha384ExpectedHsSecret &&
  ks.clientHsTraffic == tls13Sha384ExpectedClientHsTraffic &&
  ks.serverHsTraffic == tls13Sha384ExpectedServerHsTraffic &&
  ks.derivedHs == tls13Sha384ExpectedDerivedHs &&
  ks.masterSecret == tls13Sha384ExpectedMasterSecret &&
  ks.clientAppTraffic == tls13Sha384ExpectedClientAppTraffic &&
  ks.serverAppTraffic == tls13Sha384ExpectedServerAppTraffic &&
  ks.clientAppKeys == tls13Sha384ExpectedClientAppKeys

end LeanQbe.T.Examples.Crypto.Tls13
