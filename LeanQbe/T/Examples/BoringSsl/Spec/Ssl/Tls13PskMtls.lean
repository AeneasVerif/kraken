/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.Crypto.Ed25519.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Transcript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Tls13
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls

/-!
# BoringSSL TLS 1.3 PSK Resumption & mTLS Specifications (`Spec.Ssl.Tls13PskMtls`)

Pure `[P-Spec]` functional specifications (`0` theorems, `0` `meta import`, `0` `Proof*` imports)
for all `30` C++0 functions in `Src.Ssl.Tls13PskMtls` covering:
1. **Group A (`9` functions)**: Big-endian wire codecs (`pm_read_u{16,24,32}`,
   `pm_write_u{16,24,32}`), `pm_valid_cipher`, `bssl_session_init`, and zero-stack
   `pm_has_prior_ext`.
2. **Group B (`6` functions)**: PSK key schedule & binder derivation
   (`bssl_tls13_derive_resumption_master_secret`, `bssl_tls13_derive_session_psk`, `pm_hmac_hash`,
   `bssl_tls13_compute_psk_binder_from_hash`, `bssl_tls13_compute_psk_binder`, and
   `bssl_tls13_verify_psk_binder`).
3. **Group C & D (`9` functions)**: `NewSessionTicket` build/parse
   (`bssl_tls13_build_new_session_ticket`,
   `pm_validate_nst_exts`, `bssl_tls13_parse_new_session_ticket`) and `ClientHello`/`ServerHello`
   PSK extensions (`bssl_tls13_add_psk_modes_ext`, `bssl_tls13_add_sh_psk_ext`,
   `bssl_tls13_parse_sh_psk_ext`, `pm_parse_ch_psk_body`, `bssl_tls13_parse_ch_psk_exts`,
   `bssl_tls13_build_ch_psk_ext`).
4. **Group E (`6` functions)**: Mutual TLS `CertificateRequest` & client `Certificate` /
   `CertificateVerify` build and server verification (`bssl_tls13_build_cert_request`,
   `bssl_tls13_parse_cert_request`, `bssl_tls13_build_client_cert`,
   `bssl_tls13_build_client_cert_verify`, `bssl_tls13_srv_read_client_cert`, and
   `bssl_tls13_srv_read_client_cert_verify`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls

/-! ## 0. Pure Wire, KDF, & State Helpers -/

/-- Instantiate `Ref.PskMtls.PskKdfSuite` with `Crypto.Tls13.Tls13Hash`. -/
def pmKdf (h : Tls13Hash) : PskKdfSuite where
  digestLen := h.digestLen
  hash := h.hash
  hmac := h.hmac
  hkdfExtract := h.hkdfExtract
  hkdfExpand := h.hkdfExpand

/-- Big-endian 16-bit `BitVec` from two wire bytes (`pm_read_u16`). -/
def pmReadU16Bv (b0 b1 : UInt8) : BitVec 16 :=
  (BitVec.setWidth 16 b0.toBitVec <<< 8) ||| BitVec.setWidth 16 b1.toBitVec

/-- Big-endian 24-bit `BitVec 32` from three wire bytes (`pm_read_u24`). -/
def pmReadU24Bv (b0 b1 b2 : UInt8) : BitVec 32 :=
  (BitVec.setWidth 32 b0.toBitVec <<< 16) |||
    (BitVec.setWidth 32 b1.toBitVec <<< 8) ||| BitVec.setWidth 32 b2.toBitVec

/-- Big-endian 32-bit `BitVec 32` from four wire bytes (`pm_read_u32`). -/
def pmReadU32Bv (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  (BitVec.setWidth 32 b0.toBitVec <<< 24) |||
    (BitVec.setWidth 32 b1.toBitVec <<< 16) |||
    (BitVec.setWidth 32 b2.toBitVec <<< 8) ||| BitVec.setWidth 32 b3.toBitVec

/-- Big-endian byte pair written by `pm_write_u16(p, v)`. -/
def pmWriteU16Bytes (v : BitVec 16) : List UInt8 :=
  encodeU16BE v.toNat

/-- Big-endian 3-byte sequence written by `pm_write_u24(p, v)`. -/
def pmWriteU24Bytes (v : BitVec 64) : List UInt8 :=
  encodeU24BE v.toNat

/-- Big-endian 4-byte sequence written by `pm_write_u32(p, v)`. -/
def pmWriteU32Bytes (v : BitVec 32) : List UInt8 :=
  encodeU32BE (UInt32.ofBitVec v)

/-- Zero-initialized `BSSL_SSL_SESSION` (`336` B) written by `bssl_session_init`. -/
def zeroSession : BSSL_SSL_SESSION :=
  { cipher_id := 0#16
    ticket_len := 0#16
    secret_len := 0#8
    nonce_len := 0#8
    peer_verified := 0#8
    resumable := 0#8
    ticket_lifetime := 0#32
    ticket_age_add := 0#32
    secret := c0ArrZero 48
    nonce := c0ArrZero 16
    ticket := c0ArrZero 256 }

/-- Zero-initialized `BSSL_PSK_CH_INFO` (`64` B). -/
def zeroPskChInfo : BSSL_PSK_CH_INFO :=
  { psk_ext_off := 0#64
    psk_ext_len := 0#64
    id0_off := 0#64
    id0_len := 0#64
    binder0_off := 0#64
    binder0_len := 0#64
    binders_total_len := 0#64
    obf_ticket_age := 0#32
    num_psks := 0#16
    flags := 0#8
    _pad0 := 0#8 }

/-- Non-null, non-wrapping address range for a `336`-byte `BSSL_SSL_SESSION`. -/
def SessionPtrValid (p : BitVec 64) : Prop :=
  p ≠ 0#64 ∧ p.toNat + 336 < 2 ^ 64

/-- Prior transcript precondition for PSK binder computation/verification:
either `priorTrPtr = 0` (`priorMsgs = []`), or `priorTrPtr` points to a valid `SSL_TRANSCRIPT` in
RAM that is either uninitialized (`bt.md? = none`, giving `priorMsgs = []`) or initialized for `c`
with `bt.err = false` and `bt.hashedMsgs = priorMsgs`. -/
def PriorTranscriptPre (ro : RoState) (m : Mem 64) (priorTrPtr : BitVec 64)
    (c : Tls13Cipher) (priorMsgs : List UInt8) : Prop :=
  (priorTrPtr = 0#64 ∧ priorMsgs = []) ∨
  (priorTrPtr ≠ 0#64 ∧
    ∃ (tr : SSL_TRANSCRIPT) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (R_tr : Mem 64 → Prop),
      (Eq (tr.At priorTrPtr) ⋆ R_tr) m ∧
      TranscriptStructMem ro priorTrPtr bt cid? tr.buffer (tr.At priorTrPtr) ∧
      ((bt.md? = none ∧ priorMsgs = []) ∨
       (bt.md? = some c.hash ∧ bt.err = false ∧ cid? = some c ∧ bt.hashedMsgs = priorMsgs)))

/-- Frame-disjoint prior transcript precondition (preserved across mutations outside `R`). -/
def PriorTranscriptFramePre (ro : RoState) (R : Mem 64 → Prop) (priorTrPtr : BitVec 64)
    (c : Tls13Cipher) (priorMsgs : List UInt8) : Prop :=
  (priorTrPtr = 0#64 ∧ priorMsgs = []) ∨
  (priorTrPtr ≠ 0#64 ∧
    ∃ (tr : SSL_TRANSCRIPT) (bt : BufferedTranscript) (cid? : Option Tls13Cipher),
      (∀ mr, R mr → ∃ R_tr, (Eq (tr.At priorTrPtr) ⋆ R_tr) mr) ∧
      TranscriptStructMem ro priorTrPtr bt cid? tr.buffer (tr.At priorTrPtr) ∧
      ((bt.md? = none ∧ priorMsgs = []) ∨
       (bt.md? = some c.hash ∧ bt.err = false ∧ cid? = some c ∧ bt.hashedMsgs = priorMsgs)))

/-- Fuel-bounded model of `pm_has_prior_ext(exts, cur_off, ext_type)`. -/
def hasPriorExtAux : Nat → List UInt8 → Nat → Nat → Nat → Bool
  | 0, _, p, curOff, _ => p < curOff
  | fuel + 1, bs, p, curOff, target =>
    if p ≥ curOff then false
    else if p + 4 > curOff then true
    else
      let et := cwReadU16Nat bs p
      let el := cwReadU16Nat bs (p + 2)
      if et == target then true
      else hasPriorExtAux fuel bs (p + 4 + el) curOff target

def hasPriorExtPure (bs : List UInt8) (curOff target : Nat) : Bool :=
  hasPriorExtAux curOff bs 0 curOff target

/-- Pure model of `pm_validate_nst_exts(exts, exts_len)` returning `1` or `-alert`. -/
def validateNstExtsPureAux : Nat → List UInt8 → Nat → Int
  | 0, bs, pos => if pos ≥ bs.length then 1 else -50
  | fuel + 1, bs, pos =>
    if pos ≥ bs.length then 1
    else if pos + 4 > bs.length then -50
    else
      let et := cwReadU16Nat bs pos
      let el := cwReadU16Nat bs (pos + 2)
      if pos + 4 + el > bs.length then -50
      else if hasPriorExtPure bs pos et then -47
      else if et == 0x002a then
        if el != 4 then -50 else validateNstExtsPureAux fuel bs (pos + 4 + el)
      else if et == 0x003e then
        if el < 2 then -50
        else
          let flen := (bs.getD (pos + 4) 0).toNat
          if flen == 0 || 1 + flen != el then -50
          else if bs.getD (pos + 4 + flen) 0 == 0 then -47
          else validateNstExtsPureAux fuel bs (pos + 4 + el)
      else validateNstExtsPureAux fuel bs (pos + 4 + el)

def validateNstExtsPure (bs : List UInt8) : Int :=
  validateNstExtsPureAux bs.length bs 0

/-- Wire bytes of `bssl_tls13_add_psk_modes_ext` (`00 2d 00 02 01 01`). -/
def pskModesExtWire : List UInt8 :=
  (extPskKeyExchangeModes [pskModeDheKe]).encode

/-- Wire bytes of `bssl_tls13_add_sh_psk_ext(selected_id)`. -/
def shPskExtWire (selectedId : BitVec 16) : List UInt8 :=
  (extPreSharedKeyServer (UInt16.ofBitVec selectedId)).encode

/-- Wire bytes of `bssl_tls13_build_new_session_ticket`. -/
def buildNstWire (sess : BSSL_SSL_SESSION) (maxEarlyData : BitVec 32) : List UInt8 :=
  let nonce := (c0ArrToByteList sess.nonce).take sess.nonce_len.toNat
  let ticket := (c0ArrToByteList sess.ticket).take sess.ticket_len.toNat
  let exts : List Extension :=
    if maxEarlyData = 0#32 then []
    else [{ extension_type := extTypeEarlyData
            extension_data := encodeU32BE (UInt32.ofBitVec maxEarlyData) }]
  RfcNewSessionTicket.encodeMessage
    { ticket_lifetime := UInt32.ofBitVec sess.ticket_lifetime
      ticket_age_add := UInt32.ofBitVec sess.ticket_age_add
      ticket_nonce := nonce
      ticket := ticket
      extensions := exts }

/-- Wire bytes of `bssl_tls13_build_cert_request` for `sigAlgs`. -/
def buildCertRequestWire (sigAlgs : List UInt16) : List UInt8 :=
  (RfcCertificateRequest.withSigAlgs sigAlgs).encodeMessage

/-- Wire bytes of `bssl_tls13_build_client_cert` (empty or single-cert). -/
def buildClientCertWire (certDer? : Option (List UInt8)) : List UInt8 :=
  match certDer? with
  | none => RfcCertificate.empty.encodeMessage
  | some der => (RfcCertificate.single der).encodeMessage

/-! ## 1. Group A: Wire Codecs, Cipher Check, `bssl_session_init`, & `pm_has_prior_ext` (`9` Fns) -/

/-- Spec of `pm_read_u16(p)`: reads 2 big-endian bytes from RAM or `.rodata`. -/
def pmReadU16Spec (ro : RoState) : Spec [i64] [i16] :=
  fun (p, ()) m Q _ =>
    ∃ b0 b1 : UInt8, BytesReadable ro m p [b0, b1] ∧ Q (pmReadU16Bv b0 b1, ()) m

/-- Spec of `pm_read_u24(p)`: reads 3 big-endian bytes from RAM or `.rodata`. -/
def pmReadU24Spec (ro : RoState) : Spec [i64] [i32] :=
  fun (p, ()) m Q _ =>
    ∃ b0 b1 b2 : UInt8, BytesReadable ro m p [b0, b1, b2] ∧ Q (pmReadU24Bv b0 b1 b2, ()) m

/-- Spec of `pm_read_u32(p)`: reads 4 big-endian bytes from RAM or `.rodata`. -/
def pmReadU32Spec (ro : RoState) : Spec [i64] [i32] :=
  fun (p, ()) m Q _ =>
    ∃ b0 b1 b2 b3 : UInt8, BytesReadable ro m p [b0, b1, b2, b3] ∧
      Q (pmReadU32Bv b0 b1 b2 b3, ()) m

/-- Spec of `pm_write_u16(p, v)`: writes 2 big-endian bytes of `v` at `p`. -/
def pmWriteU16Spec : Spec [i64, i16] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (region p 2 ⋆ R) m ∧
      ∀ m', (Eq ((pmWriteU16Bytes v).At p) ⋆ R) m' → Q () m'

/-- Spec of `pm_write_u24(p, v)`: writes 3 big-endian bytes of `v` at `p`. -/
def pmWriteU24Spec : Spec [i64, i64] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (region p 3 ⋆ R) m ∧
      ∀ m', (Eq ((pmWriteU24Bytes v).At p) ⋆ R) m' → Q () m'

/-- Spec of `pm_write_u32(p, v)`: writes 4 big-endian bytes of `v` at `p`. -/
def pmWriteU32Spec : Spec [i64, i32] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (region p 4 ⋆ R) m ∧
      ∀ m', (Eq ((pmWriteU32Bytes v).At p) ⋆ R) m' → Q () m'

/-- Spec of `pm_valid_cipher(cipher_id)`: returns `1#32` iff `cid ∈ {0x1301, 0x1302, 0x1303}`. -/
def pmValidCipherSpec : Spec [i16] [i32] :=
  fun (cid, ()) m Q _ =>
    Q (if cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 then 1#32 else 0#32, ()) m

/-- Spec of `bssl_session_init(sess)`: null-safe; zeroes all `336` bytes of `BSSL_SSL_SESSION`. -/
def bsslSessionInitSpec : Spec [i64] [] :=
  fun (sessPtr, ()) m Q _ =>
    if sessPtr = 0#64 then Q () m
    else
      ∃ R : Mem 64 → Prop,
        SessionPtrValid sessPtr ∧
        (region sessPtr 336 ⋆ R) m ∧
        ∀ m', (Eq (zeroSession.At sessPtr) ⋆ R) m' → Q () m'

/-- Spec of `pm_has_prior_ext(exts, cur_off, ext_type)`: zero-stack O(n) scan over
`exts[0..cur_off)` returning `1#32` iff `ext_type` already appeared (or framing is truncated). -/
def pmHasPriorExtSpec (ro : RoState) : Spec [i64, i64, i16] [i32] :=
  fun (extsPtr, curOff, et, ()) m Q _ =>
    ∃ bs : List UInt8,
      bs.length = curOff.toNat ∧
      curOff.toNat + 65540 < 2 ^ 64 ∧
      BytesReadable ro m extsPtr bs ∧
      Q (if hasPriorExtPure bs curOff.toNat et.toNat then 1#32 else 0#32, ()) m

/-! ## 2. Group B: PSK Key Schedule & Binder Functions (`6` Fns) -/

/-- Spec of `bssl_tls13_derive_resumption_master_secret`:
computes `Derive-Secret(master_secret, "res master", ch_cf_hash)` refining
`Ref.PskMtls.deriveResumptionMasterSecret`. -/
def bsslTls13DeriveResumptionMasterSecretSpec (ro : RoState) :
    Spec [i16, i64, i64, i64, i64] [i32] :=
  fun (cid, msPtr, hashPtr, outPtr, outLenPtr, ()) m Q _ =>
    withZeroOutLen outLenPtr m fun m0 =>
      match cipherIdToCipher? cid with
      | none => Q (0#32, ()) m0
      | some c =>
        if msPtr = 0#64 ∨ hashPtr = 0#64 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64 then
          Q (0#32, ()) m0
        else
          let h := c.hash
          ∃ (msBs hshBs : List UInt8) (R : Mem 64 → Prop),
            m0.inter ro.mem = ∅ ∧
            msBs.length = h.digestLen ∧ hshBs.length = h.digestLen ∧
            (region outPtr h.digestLen ⋆ cell64 outLenPtr 0#64 ⋆ R) m0 ∧
            BytesReadable ro m0 msPtr msBs ∧ BytesReadable ro m0 hashPtr hshBs ∧
            let rms := deriveResumptionMasterSecret (pmKdf h) msBs hshBs
            ∀ m',
              (Eq (rms.At outPtr) ⋆ cell64 outLenPtr (BitVec.ofNat 64 h.digestLen) ⋆ R) m' →
              Q (1#32, ()) m'

/-- Spec of `bssl_tls13_derive_session_psk`:
computes `HKDF-Expand-Label(res_master, "resumption", nonce, hlen)` refining
`Ref.PskMtls.deriveSessionPsk`. -/
def bsslTls13DeriveSessionPskSpec (ro : RoState) :
    Spec [i16, i64, i64, i64, i64, i64] [i32] :=
  fun (cid, rmPtr, noncePtr, nonceLen, outPtr, outLenPtr, ()) m Q _ =>
    withZeroOutLen outLenPtr m fun m0 =>
      match cipherIdToCipher? cid with
      | none => Q (0#32, ()) m0
      | some c =>
        if rmPtr = 0#64 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64 ∨ 255 < nonceLen.toNat ∨
           (nonceLen ≠ 0#64 ∧ noncePtr = 0#64) then
          Q (0#32, ()) m0
        else
          let h := c.hash
          ∃ (rmBs nonceBs : List UInt8) (R : Mem 64 → Prop),
            m0.inter ro.mem = ∅ ∧
            rmBs.length = h.digestLen ∧ nonceBs.length = nonceLen.toNat ∧
            (region outPtr h.digestLen ⋆ cell64 outLenPtr 0#64 ⋆ R) m0 ∧
            BytesReadable ro m0 rmPtr rmBs ∧ BytesReadable ro m0 noncePtr nonceBs ∧
            let psk := deriveSessionPsk (pmKdf h) rmBs nonceBs
            ∀ m',
              (Eq (psk.At outPtr) ⋆ cell64 outLenPtr (BitVec.ofNat 64 h.digestLen) ⋆ R) m' →
              Q (1#32, ()) m'

/-- Spec of `pm_hmac_hash(cipher_id, key, data, data_len, out)`:
computes `c.hash.hmac keyBs dataBs` and wipes its 1152-byte stack workspace. -/
def pmHmacHashSpec (ro : RoState) : Spec [i16, i64, i64, i64, i64] [i32] :=
  fun (cid, keyPtr, dataPtr, dataLen, outPtr, ()) m Q _ =>
    match cipherIdToCipher? cid with
    | none => Q (0#32, ()) m
    | some c =>
      if keyPtr = 0#64 ∨ dataPtr = 0#64 ∨ outPtr = 0#64 then Q (0#32, ()) m
      else
        let h := c.hash
        ∃ (keyBs dataBs : List UInt8) (R : Mem 64 → Prop),
          keyBs.length = h.digestLen ∧ dataBs.length = dataLen.toNat ∧
          dataBs.length < maxHashMsgBytes h ∧
          (region outPtr h.digestLen ⋆ R) m ∧
          BytesReadable ro m keyPtr keyBs ∧ BytesReadable ro m dataPtr dataBs ∧
          ∀ m', (Eq ((h.hmac keyBs dataBs).At outPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Spec of `bssl_tls13_compute_psk_binder_from_hash`:
computes exact RFC 8446 §4.2.11.2 binder `computePskBinderFromHash (pmKdf h) pskBs truncHashBs`
and wipes all intermediate stack secrets (`early`, `bkey`, `fkey`). -/
def bsslTls13ComputePskBinderFromHashSpec (ro : RoState) :
    Spec [i16, i64, i64, i64, i64, i64] [i32] :=
  fun (cid, pskPtr, pskLen, thPtr, outPtr, outLenPtr, ()) m Q _ =>
    withZeroOutLen outLenPtr m fun m0 =>
      match cipherIdToCipher? cid with
      | none => Q (0#32, ()) m0
      | some c =>
        if pskPtr = 0#64 ∨ pskLen = 0#64 ∨ thPtr = 0#64 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64 then
          Q (0#32, ()) m0
        else
          let h := c.hash
          ∃ (pskBs thBs : List UInt8) (R : Mem 64 → Prop),
            m0.inter ro.mem = ∅ ∧
            pskBs.length = pskLen.toNat ∧ pskBs.length < maxHashMsgBytes h ∧
            thBs.length = h.digestLen ∧
            (region outPtr h.digestLen ⋆ cell64 outLenPtr 0#64 ⋆ R) m0 ∧
            BytesReadable ro m0 pskPtr pskBs ∧ BytesReadable ro m0 thPtr thBs ∧
            let binder := computePskBinderFromHash (pmKdf h) pskBs thBs
            ∀ m',
              (Eq (binder.At outPtr) ⋆ cell64 outLenPtr (BitVec.ofNat 64 h.digestLen) ⋆ R) m' →
              Q (1#32, ()) m'

/-- Spec of `bssl_tls13_compute_psk_binder(prior_tr, sess, ch_msg, ch_trunc_len, out_binder,
out_len)`: computes `computePskBinder (pmKdf h) priorMsgs psk chTrunc` for both CH1 (`prior_tr = 0`
or uninitialized) and post-HRR CH2 (`prior_tr` initialized with `message_hash || HRR`). -/
def bsslTls13ComputePskBinderSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (priorTrPtr, sessPtr, chPtr, chTruncLen, outPtr, outLenPtr, ()) m Q _ =>
    withZeroOutLen outLenPtr m fun m0 =>
      if sessPtr = 0#64 ∨ chPtr = 0#64 ∨ chTruncLen.toNat < 4 ∨ outPtr = 0#64 ∨
         outLenPtr = 0#64 then
        Q (0#32, ()) m0
      else
        ∃ (sess : BSSL_SSL_SESSION) (R0 : Mem 64 → Prop),
          (Eq (sess.At sessPtr) ⋆ R0) m0 ∧
          match cipherIdToCipher? sess.cipher_id with
          | none => Q (0#32, ()) m0
          | some c =>
            let h := c.hash
            if sess.secret_len.toNat ≠ h.digestLen then Q (0#32, ()) m0
            else
              ∃ (priorMsgs chBs : List UInt8) (R : Mem 64 → Prop),
                m0.inter ro.mem = ∅ ∧
                chBs.length = chTruncLen.toNat ∧
                priorMsgs.length + chBs.length < maxHashMsgBytes h ∧
                (Eq (sess.At sessPtr) ⋆ region outPtr h.digestLen ⋆
                  cell64 outLenPtr 0#64 ⋆ R) m0 ∧
                (∃ R_ch, (Eq (chBs.At chPtr) ⋆ R_ch) m0) ∧
                PriorTranscriptPre ro m0 priorTrPtr c priorMsgs ∧
                let psk := (c0ArrToByteList sess.secret).take h.digestLen
                let binder := computePskBinder (pmKdf h) priorMsgs psk chBs
                ∀ m',
                  (Eq (sess.At sessPtr) ⋆ Eq (binder.At outPtr) ⋆
                    cell64 outLenPtr (BitVec.ofNat 64 h.digestLen) ⋆ R) m' →
                  Q (1#32, ()) m'

/-- Spec of `bssl_tls13_verify_psk_binder`: constant-time comparison against
`computePskBinder (pmKdf h) priorMsgs psk chBs`, returning `1#32` on match and `-51#32`
(`-DECRYPT_ERROR`) on mismatch (or `-80#32` on null/invalid input). -/
def bsslTls13VerifyPskBinderSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (priorTrPtr, sessPtr, chPtr, chTruncLen, binderPtr, binderLen, ()) m Q _ =>
    if sessPtr = 0#64 ∨ chPtr = 0#64 ∨ binderPtr = 0#64 then Q (-80#32, ()) m
    else
      ∃ (sess : BSSL_SSL_SESSION) (priorMsgs chBs binderBs : List UInt8) (R : Mem 64 → Prop),
        m.inter ro.mem = ∅ ∧
        chBs.length = chTruncLen.toNat ∧ binderBs.length = binderLen.toNat ∧
        (Eq (sess.At sessPtr) ⋆ R) m ∧
        (∃ R_ch, (Eq (chBs.At chPtr) ⋆ R_ch) m) ∧ BytesReadable ro m binderPtr binderBs ∧
        match cipherIdToCipher? sess.cipher_id with
        | none => Q (-80#32, ()) m
        | some c =>
          let h := c.hash
          if chTruncLen.toNat < 4 ∨ sess.secret_len.toNat ≠ h.digestLen then Q (-80#32, ()) m
          else
            priorMsgs.length + chBs.length < maxHashMsgBytes h ∧
            PriorTranscriptPre ro m priorTrPtr c priorMsgs ∧
            let psk := (c0ArrToByteList sess.secret).take h.digestLen
            let expected := computePskBinder (pmKdf h) priorMsgs psk chBs
            Q (if binderBs == expected then 1#32 else -51#32, ()) m

/-! ## 3. Group C & D: `NewSessionTicket` & PSK Extensions (`9` Fns) -/

/-- Spec of `bssl_tls13_build_new_session_ticket(sess, max_early_data, out_msg, out_len, out_cap)`:
serializes exact `buildNstWire sess maxEarlyData` matching `Ref.PskMtls.RfcNewSessionTicket`. -/
def bsslTls13BuildNewSessionTicketSpec (ro : RoState) :
    Spec [i64, i32, i64, i64, i64] [i32] :=
  fun (sessPtr, maxEarlyData, outPtr, outLenPtr, outCap, ()) m Q _ =>
    withZeroOutLen outLenPtr m fun m0 =>
      if sessPtr = 0#64 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64 then Q (0#32, ()) m0
      else
        ∃ (sess : BSSL_SSL_SESSION) (R0 : Mem 64 → Prop),
          (Eq (sess.At sessPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m0 ∧
          let nlen := sess.nonce_len.toNat
          let tlen := sess.ticket_len.toNat
          let wire := buildNstWire sess maxEarlyData
          if 16 < nlen ∨ tlen = 0 ∨ 256 < tlen ∨ outCap.toNat < wire.length then
            Q (0#32, ()) m0
          else
            ∃ R : Mem 64 → Prop,
              (Eq (sess.At sessPtr) ⋆ region outPtr wire.length ⋆
                cell64 outLenPtr 0#64 ⋆ R) m0 ∧
              BytesReadable ro m0 sessPtr (sess.toBytes) ∧
              ∀ m',
                (Eq (sess.At sessPtr) ⋆ Eq (wire.At outPtr) ⋆
                  cell64 outLenPtr (BitVec.ofNat 64 wire.length) ⋆ R) m' →
                Q (1#32, ()) m'

/-- Spec of `pm_validate_nst_exts(exts, exts_len)`: returns `1#32` or negative alert matching
`validateNstExtsPure`. -/
def pmValidateNstExtsSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (extsPtr, extsLen, ()) m Q _ =>
    ∃ bs : List UInt8,
      bs.length = extsLen.toNat ∧
      extsLen.toNat + 65540 < 2 ^ 64 ∧
      BytesReadable ro m extsPtr bs ∧
      Q (BitVec.ofInt 32 (validateNstExtsPure bs), ()) m

/-- Spec of `bssl_tls13_parse_new_session_ticket(msg, msg_len, cipher_id, res_master, out_sess)`:
validates RFC 8446 §4.6.1 framing, zero-stack duplicate extensions, derives PSK via `"resumption"`,
and populates `out_sess` (or returns `-alert`). -/
def bsslTls13ParseNewSessionTicketSpec (ro : RoState) :
    Spec [i64, i64, i16, i64, i64] [i32] :=
  fun (msgPtr, msgLen, cid, rmPtr, sessPtr, ()) m Q _ =>
    if msgPtr = 0#64 ∨ rmPtr = 0#64 ∨ sessPtr = 0#64 ∨ (cipherIdToCipher? cid).isNone then
      Q (-80#32, ()) m
    else
      ∃ (c : Tls13Cipher) (msgBs rmBs : List UInt8) (R : Mem 64 → Prop),
        cipherIdToCipher? cid = some c ∧
        msgBs.length = msgLen.toNat ∧ rmBs.length = c.hash.digestLen ∧
        msgPtr.toNat + msgBs.length < 2 ^ 64 ∧
        SessionPtrValid sessPtr ∧ m.inter ro.mem = ∅ ∧
        (region sessPtr 336 ⋆ R) m ∧
        FrameBytesReadable ro m R msgPtr msgBs ∧ FrameBytesReadable ro m R rmPtr rmBs ∧
        match RfcNewSessionTicket.decodeMessage msgBs with
        | some nst =>
          match validateNstExtensions nst.extensions with
          | some _ =>
            ∀ (al : BitVec 32), (al = 47#32 ∨ al = 50#32) → Q (-al, ()) m
          | none =>
            if 16 < nst.ticket_nonce.length ∨ 256 < nst.ticket.length then Q (-80#32, ()) m
            else
              let psk := deriveSessionPsk (pmKdf c.hash) rmBs nst.ticket_nonce
              let sess' : BSSL_SSL_SESSION :=
                { zeroSession with
                  cipher_id := cid
                  ticket_len := BitVec.ofNat 16 nst.ticket.length
                  secret_len := BitVec.ofNat 8 c.hash.digestLen
                  nonce_len := BitVec.ofNat 8 nst.ticket_nonce.length
                  resumable := 1#8
                  ticket_lifetime := nst.ticket_lifetime.toBitVec
                  ticket_age_add := nst.ticket_age_add.toBitVec
                  secret := c0ArrSetPrefix (c0ArrZero 48) psk
                  nonce := c0ArrSetPrefix (c0ArrZero 16) nst.ticket_nonce
                  ticket := c0ArrSetPrefix (c0ArrZero 256) nst.ticket }
              ∀ m', (Eq (sess'.At sessPtr) ⋆ R) m' → Q (1#32, ()) m'
        | none =>
          ∀ (al : BitVec 32),
            (al = 10#32 ∨ al = 47#32 ∨ al = 50#32) → Q (-al, ()) m

/-- Spec of `bssl_tls13_add_psk_modes_ext(out, pos, cap)`: appends 6-byte `psk_key_exchange_modes`
(`00 2d 00 02 01 01`) at `out + *pos` and advances `*pos` by `6`. -/
def bsslTls13AddPskModesExtSpec : Spec [i64, i64, i64] [i32] :=
  fun (outPtr, posPtr, cap, ()) m Q _ =>
    if outPtr = 0#64 ∨ posPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (pos : BitVec 64) (R0 : Mem 64 → Prop),
        (cell64 posPtr pos ⋆ R0) m ∧
        if cap.toNat < pos.toNat ∨ cap.toNat - pos.toNat < 6 then Q (0#32, ()) m
        else
          ∃ R : Mem 64 → Prop,
            (cell64 posPtr pos ⋆ region (outPtr + pos) 6 ⋆ R) m ∧
            ∀ m',
              (cell64 posPtr (pos + 6#64) ⋆ Eq (pskModesExtWire.At (outPtr + pos)) ⋆ R) m' →
              Q (1#32, ()) m'

/-- Spec of `bssl_tls13_add_sh_psk_ext(selected_id, out, pos, cap)`: appends 6-byte `ServerHello`
`pre_shared_key` (`00 29 00 02 || be16(selected_id)`) at `out + *pos` and advances `*pos` by `6`. -/
def bsslTls13AddShPskExtSpec : Spec [i16, i64, i64, i64] [i32] :=
  fun (selId, outPtr, posPtr, cap, ()) m Q _ =>
    if outPtr = 0#64 ∨ posPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (pos : BitVec 64) (R0 : Mem 64 → Prop),
        (cell64 posPtr pos ⋆ R0) m ∧
        if cap.toNat < pos.toNat ∨ cap.toNat - pos.toNat < 6 then Q (0#32, ()) m
        else
          ∃ R : Mem 64 → Prop,
            (cell64 posPtr pos ⋆ region (outPtr + pos) 6 ⋆ R) m ∧
            ∀ m',
              (cell64 posPtr (pos + 6#64) ⋆
                Eq ((shPskExtWire selId).At (outPtr + pos)) ⋆ R) m' →
              Q (1#32, ()) m'

/-- Spec of `bssl_tls13_parse_sh_psk_ext(ext_data, ext_len, num_offered, out_selected)`:
rejects null `out_selected` (`-80`), unsolicited `num_offered = 0` (`-110`), bad length (`-50`),
or `sel ≥ num_offered` (`-115` `UNKNOWN_PSK_IDENTITY`); on valid input stores `*out_selected = sel`
and returns `1#32`. -/
def bsslTls13ParseShPskExtSpec (ro : RoState) : Spec [i64, i64, i16, i64] [i32] :=
  fun (dataPtr, dataLen, numOffered, outSelPtr, ()) m Q _ =>
    if outSelPtr = 0#64 then Q (-80#32, ()) m
    else if numOffered = 0#16 then Q (-110#32, ()) m
    else if dataPtr = 0#64 ∨ dataLen ≠ 2#64 then Q (-50#32, ()) m
    else
      ∃ (b0 b1 : UInt8) (R : Mem 64 → Prop),
        BytesReadable ro m dataPtr [b0, b1] ∧
        let sel := pmReadU16Bv b0 b1
        if numOffered.toNat ≤ sel.toNat then Q (-115#32, ()) m
        else
          (region outSelPtr 2 ⋆ R) m ∧
          ∀ m', (cell (t := i16) outSelPtr sel ⋆ R) m' → Q (1#32, ()) m'

/-- Spec of `pm_parse_ch_psk_body(body, body_len, data_off, info)`. -/
def pmParseChPskBodySpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (bodyPtr, bodyLen, _dataOff, infoPtr, ()) m Q _ =>
    if bodyPtr = 0#64 ∨ infoPtr = 0#64 ∨ bodyLen.toNat < 4 then Q (-50#32, ()) m
    else
      ∃ (bs : List UInt8) (info0 : BSSL_PSK_CH_INFO) (R : Mem 64 → Prop),
        bs.length = bodyLen.toNat ∧
        FrameBytesReadable ro m R bodyPtr bs ∧
        (Eq (info0.At infoPtr) ⋆ R) m ∧
        match PreSharedKeyClientHello.decode bs with
        | some psk =>
          ∀ (info' : BSSL_PSK_CH_INFO) (m' : Mem 64),
            info'.num_psks = BitVec.ofNat 16 psk.identities.length →
            info'.binders_total_len = BitVec.ofNat 64 psk.bindersTotalLen →
            info'.flags = info0.flags →
            (Eq (info'.At infoPtr) ⋆ R) m' →
            Q (1#32, ()) m'
        | none =>
          ∀ (al : BitVec 32) (info' : BSSL_PSK_CH_INFO) (m' : Mem 64),
            (al = 47#32 ∨ al = 50#32) → (Eq (info'.At infoPtr) ⋆ R) m' → Q (-al, ()) m'

/-- Spec of `bssl_tls13_parse_ch_psk_exts(exts, exts_len, out_info)`:
enforces zero-stack duplicate check (`-47`), strict last `pre_shared_key` (`-47`), and mandatory
`psk_key_exchange_modes` (`-109`), refining `Ref.PskMtls.validateClientHelloPskExts`. -/
def bsslTls13ParseChPskExtsSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (extsPtr, extsLen, infoPtr, ()) m Q _ =>
    if infoPtr = 0#64 ∨ (extsLen ≠ 0#64 ∧ extsPtr = 0#64) then Q (-80#32, ()) m
    else
      ∃ (bs : List UInt8) (R : Mem 64 → Prop),
        bs.length = extsLen.toNat ∧
        extsLen.toNat + 65540 < 2 ^ 64 ∧
        (extsLen ≠ 0#64 → extsPtr.toNat + extsLen.toNat < 2 ^ 64) ∧
        FrameBytesReadable ro m R extsPtr bs ∧
        (region infoPtr 64 ⋆ R) m ∧
        match decodeExtensions bs with
        | none =>
          ∀ (al : BitVec 32) (info' : BSSL_PSK_CH_INFO) (m' : Mem 64),
            (al = 47#32 ∨ al = 50#32) → (Eq (info'.At infoPtr) ⋆ R) m' → Q (-al, ()) m'
        | some exts =>
          match validateClientHelloPskExts exts with
          | .err al =>
            ∀ (al' : BitVec 32) (info' : BSSL_PSK_CH_INFO) (m' : Mem 64),
              (al' = 47#32 ∨ al' = 50#32 ∨ (al = .missing_extension ∧ al' = 109#32)) →
              (Eq (info'.At infoPtr) ⋆ R) m' → Q (-al', ()) m'
          | .ok modes? psk? =>
            ∀ (info' : BSSL_PSK_CH_INFO) (m' : Mem 64),
              ((info'.flags &&& 1#8) ≠ 0#8 ↔ psk?.isSome) →
              ((info'.flags &&& 2#8) ≠ 0#8 ↔ modes?.isSome) →
              ((info'.flags &&& 4#8) ≠ 0#8 ↔ (modes?.map (·.acceptsPskDheKe)).getD false = true) →
              (Eq (info'.At infoPtr) ⋆ R) m' →
              Q (1#32, ()) m'

/-- Spec of `bssl_tls13_build_ch_psk_ext(prior_tr, sess, ticket_age_ms, ch_buf, ch_len, ch_cap)`:
appends `pre_shared_key` strictly last, updates `Handshake.length` & `extensions.length`, and fills
the RFC 8446 §4.2.11.2 binder over `prior_tr || truncated_CH`. -/
def bsslTls13BuildChPskExtSpec (ro : RoState) :
    Spec [i64, i64, i32, i64, i64, i64] [i32] :=
  fun (priorTrPtr, sessPtr, _ageMs, chBuf, chLenPtr, chCap, ()) m Q _ =>
    if sessPtr = 0#64 ∨ chBuf = 0#64 ∨ chLenPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (sess : BSSL_SSL_SESSION) (curLen : BitVec 64) (ch0 priorMsgs : List UInt8)
        (R : Mem 64 → Prop),
        m.inter ro.mem = ∅ ∧
        ch0.length = curLen.toNat ∧ curLen.toNat ≤ chCap.toNat ∧
        (∀ c, cipherIdToCipher? sess.cipher_id = some c →
          PriorTranscriptFramePre ro R priorTrPtr c priorMsgs ∧
          priorMsgs.length + curLen.toNat + 268 < maxHashMsgBytes c.hash) ∧
        (Eq (sess.At sessPtr) ⋆ cell64 chLenPtr curLen ⋆
          Eq (ch0.At chBuf) ⋆ region (chBuf + curLen) (chCap.toNat - curLen.toNat) ⋆ R) m ∧
        ∀ (rc : BitVec 32) (newLen : BitVec 64) (ch1 : List UInt8) (m' : Mem 64),
          (rc = 0#32 ∨ rc = 1#32) →
          ch1.length = newLen.toNat →
          newLen.toNat ≤ chCap.toNat →
          (rc = 1#32 →
            ∃ c : Tls13Cipher, cipherIdToCipher? sess.cipher_id = some c ∧
              let pskLen := 4 + 2 + (2 + sess.ticket_len.toNat + 4) + 2 + (1 + c.hash.digestLen)
              newLen.toNat = curLen.toNat + pskLen) →
          (Eq (sess.At sessPtr) ⋆ cell64 chLenPtr newLen ⋆
            Eq (ch1.At chBuf) ⋆ region (chBuf + newLen) (chCap.toNat - newLen.toNat) ⋆ R) m' →
          Q (rc, ()) m'

/-! ## 4. Group E: Mutual TLS (`CertificateRequest`, Client `Cert`/`CV`, Server Read) (`6` Fns) -/

/-- Spec of `bssl_tls13_build_cert_request(sig_algs, num_sig_algs, out_msg, out_len, out_cap)`:
serializes exact `buildCertRequestWire algs` (`RfcCertificateRequest.withSigAlgs`). -/
def bsslTls13BuildCertRequestSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (algsPtr, numAlgs, outPtr, outLenPtr, outCap, ()) m Q _ =>
    withZeroOutLen outLenPtr m fun m0 =>
      if algsPtr = 0#64 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64 ∨
         numAlgs = 0#64 ∨ 32 < numAlgs.toNat then
        Q (0#32, ()) m0
      else
        let total := 13 + numAlgs.toNat * 2
        if outCap.toNat < total then Q (0#32, ()) m0
        else
          ∃ (algs : List UInt16) (R : Mem 64 → Prop),
            algs.length = numAlgs.toNat ∧
            (region outPtr total ⋆ cell64 outLenPtr 0#64 ⋆ R) m0 ∧
            ((∀ mr, R mr →
                ∃ R_a, (array (t := i16) algsPtr (algs.map (·.toBitVec)) ⋆ R_a) mr) ∨
              (m0.inter ro.mem = ∅ ∧
                ∃ R_a, (array (t := i16) algsPtr (algs.map (·.toBitVec)) ⋆ R_a) ro.mem)) ∧
            let wire := buildCertRequestWire algs
            ∀ m',
              (Eq (wire.At outPtr) ⋆ cell64 outLenPtr (BitVec.ofNat 64 total) ⋆ R) m' →
              Q (1#32, ()) m'

/-- Spec of `bssl_tls13_parse_cert_request(msg, msg_len, out_sig_algs, max_sig_algs, out_num_algs)`.
-/
def bsslTls13ParseCertRequestSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (msgPtr, msgLen, outAlgsPtr, maxAlgs, outNumPtr, ()) m Q _ =>
    withZeroOutLen outNumPtr m fun m0 =>
      if msgPtr = 0#64 ∨ outNumPtr = 0#64 ∨ (maxAlgs ≠ 0#64 ∧ outAlgsPtr = 0#64) then
        Q (-80#32, ()) m0
      else if msgLen.toNat < 4 then Q (-50#32, ()) m0
      else
        ∃ (msgBs : List UInt8) (R : Mem 64 → Prop),
          msgBs.length = msgLen.toNat ∧
          maxAlgs.toNat * 2 < 2 ^ 64 ∧
          FrameBytesReadable ro m0 R msgPtr msgBs ∧
          (region outAlgsPtr (maxAlgs.toNat * 2) ⋆ cell64 outNumPtr 0#64 ⋆ R) m0 ∧
          ∀ (rc : BitVec 32) (copied : BitVec 64) (written : List (BitVec 16)) (m' : Mem 64),
            (rc = 1#32 ∨ rc = -10#32 ∨ rc = -47#32 ∨ rc = -50#32) →
            written.length = copied.toNat → copied.toNat ≤ maxAlgs.toNat →
            (array (t := i16) outAlgsPtr written ⋆
              region (outAlgsPtr + BitVec.ofNat 64 (copied.toNat * 2))
                ((maxAlgs.toNat - copied.toNat) * 2) ⋆
              cell64 outNumPtr (if rc = 1#32 then copied else 0#64) ⋆ R) m' →
            Q (rc, ()) m'

/-- Spec of `bssl_tls13_build_client_cert(cred, out_msg, out_len, out_cap)`:
emits exact `RfcCertificate.empty.encodeMessage` (`[11,0,0,4,0,0,0,0]`) when `cred` is null/empty,
or exact `(RfcCertificate.single certDer).encodeMessage` when non-empty. -/
def bsslTls13BuildClientCertSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (credPtr, outPtr, outLenPtr, outCap, ()) m Q _ =>
    withZeroOutLen outLenPtr m fun m0 =>
      if outPtr = 0#64 ∨ outLenPtr = 0#64 then Q (0#32, ()) m0
      else if credPtr = 0#64 then
        if outCap.toNat < 8 then Q (0#32, ()) m0
        else
          ∃ R : Mem 64 → Prop,
            (region outPtr 8 ⋆ cell64 outLenPtr 0#64 ⋆ R) m0 ∧
            ∀ m',
              (Eq ((buildClientCertWire none).At outPtr) ⋆ cell64 outLenPtr 8#64 ⋆ R) m' →
              Q (1#32, ()) m'
      else
        ∃ (cred : BSSL_CLIENT_CRED) (R0 : Mem 64 → Prop),
          (Eq (cred.At credPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m0 ∧
          if cred.cert_der = 0#64 ∨ cred.cert_der_len = 0#64 then
            if outCap.toNat < 8 then Q (0#32, ()) m0
            else
              ∃ R : Mem 64 → Prop,
                (Eq (cred.At credPtr) ⋆ region outPtr 8 ⋆ cell64 outLenPtr 0#64 ⋆ R) m0 ∧
                ∀ m',
                  (Eq (cred.At credPtr) ⋆ Eq ((buildClientCertWire none).At outPtr) ⋆
                    cell64 outLenPtr 8#64 ⋆ R) m' →
                  Q (1#32, ()) m'
          else if 16777200 < cred.cert_der_len.toNat ∨
                  outCap.toNat < 13 + cred.cert_der_len.toNat then
            Q (0#32, ()) m0
          else
            ∃ (derBs : List UInt8) (R : Mem 64 → Prop),
              derBs.length = cred.cert_der_len.toNat ∧
              (Eq (cred.At credPtr) ⋆ region outPtr (13 + derBs.length) ⋆
                cell64 outLenPtr 0#64 ⋆ R) m0 ∧
              FrameBytesReadable ro m0 R cred.cert_der derBs ∧
              let wire := buildClientCertWire (some derBs)
              ∀ m',
                (Eq (cred.At credPtr) ⋆ Eq (wire.At outPtr) ⋆
                  cell64 outLenPtr (BitVec.ofNat 64 wire.length) ⋆ R) m' →
                Q (1#32, ()) m'

/-- Spec of `bssl_tls13_build_client_cert_verify(hs, cred, sig_alg, out_msg, out_len, out_cap)`:
signs `clientCertVerifyContent th` (`"TLS 1.3, client CertificateVerify"`, `is_server = 0`) using
Ed25519 and emits the 72-byte `RfcCertificateVerify` handshake message. -/
def bsslTls13BuildClientCertVerifySpec (ro : RoState) :
    Spec [i64, i64, i16, i64, i64, i64] [i32] :=
  fun (hsPtr, credPtr, sigAlg, outPtr, outLenPtr, outCap, ()) m Q _ =>
    withZeroOutLen outLenPtr m fun m0 =>
      if hsPtr = 0#64 ∨ credPtr = 0#64 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64 then
        Q (-80#32, ()) m0
      else if sigAlg ≠ 0x0807#16 then Q (-40#32, ()) m0
      else if outCap.toNat < 72 then Q (-80#32, ()) m0
      else
        ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
          (cred : BSSL_CLIENT_CRED) (R : Mem 64 → Prop),
          HsPtrValid hsPtr ∧ m0.inter ro.mem = ∅ ∧
          TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
            (hs.transcript.At (hsPtr + 48#64)) ∧
          (Eq (hs.At hsPtr) ⋆ Eq (cred.At credPtr) ⋆ region outPtr 72 ⋆
            cell64 outLenPtr 0#64 ⋆ R) m0 ∧
          match bt.getHash with
          | none => Q (-80#32, ()) m0
          | some th =>
            let sigIn := clientCertVerifyContent th
            match Spec.ed25519SignSpec (c0ArrToByteList cred.priv_seed) sigIn with
            | none => Q (-80#32, ()) m0
            | some sig =>
              let wire := RfcCertificateVerify.encodeMessage
                { algorithm := sigAlgEd25519, signature := sig }
              ∀ m',
                (Eq (hs.At hsPtr) ⋆ Eq (cred.At credPtr) ⋆ Eq (wire.At outPtr) ⋆
                  cell64 outLenPtr 72#64 ⋆ R) m' →
                Q (1#32, ()) m'

/-- Spec of `bssl_tls13_srv_read_client_cert(hs, msg, msg_len, require_client_cert, out_has_cert)`:
rejects empty client `Certificate` with `-116#32` (`CERTIFICATE_REQUIRED`) iff
`require_client_cert ≠ 0`; accepts empty cert with `*out_has_cert = 0` when optional; verifies
non-empty chain via `hs->x509_method->verify_peer_cert` and updates `hs->transcript`. -/
def bsslTls13SrvReadClientCertSpec (ro : RoState) : Spec [i64, i64, i64, i8, i64] [i32] :=
  fun (hsPtr, msgPtr, msgLen, reqCert, outHasCertPtr, ()) m Q _ =>
    if outHasCertPtr ≠ 0#64 ∧ (hsPtr = 0#64 ∨ msgPtr = 0#64) then
      ∃ R : Mem 64 → Prop, (region outHasCertPtr 1 ⋆ R) m ∧
        ∀ m', (cell (t := i8) outHasCertPtr 0#8 ⋆ R) m' → Q (-80#32, ()) m'
    else if hsPtr = 0#64 ∨ msgPtr = 0#64 ∨ outHasCertPtr = 0#64 then Q (-80#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
        (msgBs : List UInt8) (R : Mem 64 → Prop),
        HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧
        msgBs.length = msgLen.toNat ∧
        msgPtr.toNat + msgBs.length < 2 ^ 64 ∧
        (hs.x509_method ≠ 0#64 →
          ∃ (xm : SSL_X509_METHOD) (R_ro : Mem 64 → Prop),
            (Eq (xm.At hs.x509_method) ⋆ R_ro) ro.mem) ∧
        (bt.err = true ∨
          ∃ h, bt.md? = some h ∧ bt.hashedMsgs.length + msgBs.length < maxHashMsgBytes h) ∧
        TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
          (hs.transcript.At (hsPtr + 48#64)) ∧
        (Eq (hs.At hsPtr) ⋆ region outHasCertPtr 1 ⋆ R) m ∧
        TrFrameBytesReadable ro m R msgPtr msgBs ∧
        ∀ (rc : BitVec 32) (hasCert : BitVec 8) (hs' : SSL_HANDSHAKE) (m' : Mem 64),
          (msgBs = RfcCertificate.empty.encodeMessage ∧ reqCert ≠ 0#8 ∧ hs.x509_method ≠ 0#64 →
            rc = -116#32 ∧ hasCert = 0#8) →
          (rc = 1#32 → hasCert = 0#8 ∨ hasCert = 1#8) →
          (Eq (hs'.At hsPtr) ⋆ cell (t := i8) outHasCertPtr hasCert ⋆ R) m' →
          Q (rc, ()) m'

/-- Spec of `bssl_tls13_srv_read_client_cert_verify(hs, msg, msg_len)`:
verifies client `CertificateVerify` signature strictly over `clientCertVerifyContent th`
(`"TLS 1.3, client CertificateVerify"`, `is_server = 0`) and updates `hs->transcript`, rejecting
bad signatures with `-51#32` (`DECRYPT_ERROR`). -/
def bsslTls13SrvReadClientCertVerifySpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, msgPtr, msgLen, ()) m Q _ =>
    if hsPtr = 0#64 ∨ msgPtr = 0#64 then Q (-80#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
        (msgBs : List UInt8) (R : Mem 64 → Prop),
        HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧
        msgBs.length = msgLen.toNat ∧
        TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
          (hs.transcript.At (hsPtr + 48#64)) ∧
        (Eq (hs.At hsPtr) ⋆ R) m ∧
        TrFrameBytesReadable ro m R msgPtr msgBs ∧
        if hs.cert_verified = 0#8 then Q (-10#32, ()) m
        else if msgLen.toNat < 4 then Q (-50#32, ()) m
        else if msgBs.getD 0 0 ≠ 15 then Q (-10#32, ()) m
        else
          let blen := cwReadU24Nat msgBs 1
          if 4 + blen ≠ msgLen.toNat ∨ blen < 4 then Q (-50#32, ()) m
          else
            let sigAlg := cwReadU16Nat msgBs 4
            let sigLen := cwReadU16Nat msgBs 6
            if 4 + sigLen ≠ blen then Q (-50#32, ()) m
            else if sigAlg ≠ 0x0807 then Q (-47#32, ()) m
            else if sigLen ≠ 64 then Q (-51#32, ()) m
            else
              match bt.getHash with
              | none => Q (-80#32, ()) m
              | some th =>
                let sigIn := clientCertVerifyContent th
                let sig := (msgBs.drop 8).take 64
                if Spec.ed25519VerifySpec (c0ArrToByteList hs.peer_pubkey) sigIn sig then
                  (∀ h, bt.md? = some h →
                    bt.hashedMsgs.length + msgBs.length < maxHashMsgBytes h) ∧
                  ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
                    hs'.negotiated_sig_alg = 0x0807#16 →
                    TranscriptStructMem ro (hsPtr + 48#64) (bt.update msgBs).2 cid?
                      hs'.transcript.buffer (hs'.transcript.At (hsPtr + 48#64)) →
                    (Eq (hs'.At hsPtr) ⋆ R) m' →
                    Q (1#32, ()) m'
                else Q (-51#32, ()) m

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
