/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base

/-!
# BoringSSL-Fidelity TLS 1.3 Record Layer Reference Spec (`Spec.Ref.TlsRecord`)

Pure `[P-Spec]` specification of `ssl/tls_record.cc`:
`tlsRecordSealBssl`, `tlsRecordOpenBssl`, branchless reverse-scan `tls13UnpadScanBssl`, and
exact wire-level `tlsRecordOpenBsslWire` (`0` theorems, `0` `meta import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec

@[expose] public section

open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref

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

/-- Exact branchless reverse-scan unpadding matching `bssl_tls_open_record` (`Record.lean`). -/
def tls13UnpadScanBssl (inner : List UInt8) : Option (List UInt8 × UInt8) :=
  tls13UnpadScanCT inner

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

end

end LeanQbe.T.Examples.BoringSsl.Spec
