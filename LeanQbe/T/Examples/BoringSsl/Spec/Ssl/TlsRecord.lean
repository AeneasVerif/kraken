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
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# BoringSSL TLS 1.3 Record Layer Interface Specifications (`Spec.Ssl.TlsRecord`)

Pure `[P-Spec]` functional specifications (`0` theorems, `0` `meta import`, `0` `Proof*` imports)
for the `3` C++0 functions in `Src.Ssl.TlsRecord` (upstream `ssl/tls_record.cc`):
1. Pure branchless reverse-unpadding model (`bsslUnpadBitwiseStep`, `bsslUnpadBitwiseLoop`,
   `bsslUnpadBitwiseScan`) and complete wire-level outcome function `bsslOpenOutcome` matching
   `tls_record.cc:115-260` across all alert branches and refining `Spec.tlsRecordOpenBssl` /
   `Spec.tlsRecordOpenBsslWire`.
2. Canonical `: Spec` contracts over `SslAeadCtxInv`:
   - `bsslTlsSealRecordSpec` (null `actx` guard first, deterministic `1#64` on valid inputs with
     zero spurious `-80` branch, exact `Spec.tlsRecordSealBssl` ciphertext/header/tag, `seq + 1`,
     exact `*out_len = total_len`, exact `-80` / `-22` errors & aliasing);
   - `bsslTlsOpenRecordSpec` (complete across all error branches, RAM/`.rodata` header checks,
     RAM & in-place `out_pt = rec` AEAD decryption, explicit plaintext non-leakage & stack wipe
     on AEAD auth failure);
   - `bsslTlsSealRecordCapSpec` (exact cap check delegating cleanly to `bsslTlsSealRecordSpec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Pure Constant-Time Reverse Unpadding & Record Open Outcome -/

/-- Single branchless bitwise reverse-scan step matching `bssl_tls_open_record`
(`Src.Ssl.TlsRecord`, `tls_record.cc:220-228`). -/
def bsslUnpadBitwiseStep (found foundIdx : BitVec 64) (foundType : BitVec 8)
    (idx : BitVec 64) (b : BitVec 8) : BitVec 64 × BitVec 64 × BitVec 8 :=
  let bv : BitVec 64 := BitVec.setWidth 64 b
  let nz : BitVec 64 := (bv ||| (0#64 - bv)) >>> 63
  let mask : BitVec 64 := 0#64 - (nz &&& (found ^^^ 1#64))
  (found ||| nz, (foundIdx &&& ~~~mask) ||| (idx &&& mask),
   BitVec.setWidth 8 ((BitVec.setWidth 64 foundType &&& ~~~mask) ||| (bv &&& mask)))

/-- Branchless reverse-unpadding loop visiting indices `rem - 1` down to `0`. -/
def bsslUnpadBitwiseLoop (inner : List UInt8) :
    Nat → BitVec 64 × BitVec 64 × BitVec 8 → BitVec 64 × BitVec 64 × BitVec 8
  | 0, st => st
  | rem + 1, (f, fi, ft) =>
    bsslUnpadBitwiseLoop inner rem
      (bsslUnpadBitwiseStep f fi ft (BitVec.ofNat 64 rem) (inner.getD rem 0).toBitVec)

/-- Option-valued wrapper of `bsslUnpadBitwiseLoop` matching `Spec.tls13UnpadScanBssl`. -/
def bsslUnpadBitwiseScan (inner : List UInt8) : Option (List UInt8 × UInt8) :=
  let (f, fi, ft) := bsslUnpadBitwiseLoop inner inner.length (0#64, 0#64, 0#8)
  if f != 0#64 then some (inner.take fi.toNat, UInt8.ofBitVec ft) else none

/-- Pure outcome of `bssl_tls_open_record` matching `Src.Ssl.TlsRecord` line-for-line across all
`tls_record.cc:115-260` alert paths and refining `Spec.tlsRecordOpenBssl` /
`Spec.tlsRecordOpenBsslWire`. -/
def bsslOpenOutcome (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seq : UInt64) : List UInt8 → RecordOpenResult
  | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
    let wireLen := b3.toNat * 256 + b4.toNat
    if rest.length != wireLen then .err sslAdDecodeError
    else if b1 != 0x03 || b2 != 0x03 then .err sslAdProtocolVersion
    else if wireLen > bsslMaxEncryptedLen then .err sslAdRecordOverflow
    else if seq == UInt64.ofNat (2 ^ 64 - 1) then .err sslAdInternalError
    else if wireLen < 16 then .err sslAdBadRecordMac
    else
      match tls13AeadOpen c keys.key (tls13RecordNonce keys.iv seq)
          [b0, b1, b2, b3, b4] rest with
      | none => .err sslAdBadRecordMac
      | some inner =>
        if wireLen - 16 > tls13MaxInnerPlainLen then .err sslAdRecordOverflow
        else if b0 != ssl3RtApplicationData then .err sslAdDecodeError
        else match tls13UnpadScanBssl inner with
          | none => .err sslAdDecryptError
          | some (content, ctype) =>
            if ctype == ssl3RtChangeCipherSpec then .err sslAdUnexpectedMessage
            else if (ctype == ssl3RtAlert || ctype == ssl3RtHandshake) &&
                content.isEmpty then
              .err sslAdUnexpectedMessage
            else .ok content ctype
  | _ => .err sslAdDecodeError

/-! ## 2. Canonical TLS 1.3 Record Layer Specifications (`3` C++0 Functions) -/

/-- Deterministic specification of `bssl_tls_seal_record(actx, ctype_and_pad, pt, pt_len, out_rec,
out_len)` (`tls_record.cc:411-444`):
- checks `actx == nullptr`, `out_rec == nullptr`, `out_len == nullptr`, and `pt == nullptr ∧
  pt_len > 0` first, returning `-80#64` with zero memory requirements;
- checks `actx.seq == 2^64 - 1 ∨ ctype == 0 ∨ actx.ctx.aead == nullptr` (`-80#64`), inner
  plaintext overflow `pt_len > 16384 ∨ pad_zeros > 16384 - pt_len` (`-22#64`), and buffer
  aliasing `recBuffersAlias pt pt_len out_rec total_len` (`-80#64`);
- on valid live `SslAeadCtxInv ro actx c keys seq` inputs (`pt` readable from frame `R` or
  `.rodata`, `region outRecPtr totalLen`, `region outLenPtr 8`): deterministically returns
  `1#64` with exact `Spec.tlsRecordSealBssl` wire bytes, `actx.seq + 1#64`, `*out_len =
  total_len`, and stack `inner_buf` / `nonce` zeroized. -/
def bsslTlsSealRecordSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outLenPtr, ()) m Q _ =>
    let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
    let padZeros : BitVec 64 := ctypeAndPad >>> 8
    if actxPtr = 0#64 ∨ outRecPtr = 0#64 ∨ outLenPtr = 0#64 ∨
       (ptPtr = 0#64 ∧ ptLen ≠ 0#64) then
      Q (-80#64, ()) m
    else
      ∃ (actx : SSL_AEAD_CTX) (R_actx : Mem 64 → Prop),
        (Eq (actx.At actxPtr) ⋆ R_actx) m ∧
        if actx.seq = 0xffffffffffffffff#64 ∨ ctype = 0#8 ∨ actx.ctx.aead = 0#64 then
          Q (-80#64, ()) m
        else if 16384 < ptLen.toNat ∨ 16384 - ptLen.toNat < padZeros.toNat then
          Q (-22#64, ()) m
        else
          let innerLen := ptLen.toNat + 1 + padZeros.toNat
          let totalLen := 5 + innerLen + 16
          if recBuffersAlias ptPtr ptLen outRecPtr (BitVec.ofNat 64 totalLen) then
            Q (-80#64, ()) m
          else
            ∃ (c : Tls13Cipher) (keys : Tls13TrafficKeys) (ptBs : List UInt8)
              (R : Mem 64 → Prop),
              SslAeadCtxInv ro actx c keys (UInt64.ofBitVec actx.seq) ∧
              m.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro actx.ctx.aead ∧
              ptBs.length = ptLen.toNat ∧
              (Eq (actx.At actxPtr) ⋆ region outRecPtr totalLen ⋆
                region outLenPtr 8 ⋆ R) m ∧
              FrameBytesReadable ro m R ptPtr ptBs ∧
              match tlsRecordSealBssl c keys (UInt64.ofBitVec actx.seq) ptBs
                  (UInt8.ofBitVec ctype) padZeros.toNat with
              | .error _ => False
              | .ok sealedRec =>
                ∀ m',
                  (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆
                    Eq (sealedRec.At outRecPtr) ⋆
                    cell64 outLenPtr (BitVec.ofNat 64 totalLen) ⋆ R) m' →
                  Q (1#64, ()) m'

/-- Complete functional specification of `bssl_tls_open_record(actx, rec, rec_len, out_pt,
out_len, out_type)` (`tls_record.cc:115-260`) across all error branches and valid unpadded
plaintext:
- `rec_len < 5 ∨ rec == nullptr` or `5 + wire_len ≠ rec_len` → `-50#64` (`DECODE_ERROR`);
- `legacy_record_version ≠ 0x0303` → `-70#64` (`PROTOCOL_VERSION`);
- `wire_len > 16704` → `-22#64` (`RECORD_OVERFLOW`);
- null `actx`/`out_pt`/`out_len`/`out_type`, null `actx.ctx.aead`, or `actx.seq == 2^64 - 1` →
  `-80#64` (`INTERNAL_ERROR`);
- `wire_len < 16` → `-20#64` (`BAD_RECORD_MAC`);
- AEAD decrypt/verify (`bsslOpenOutcome`, refining `tlsRecordOpenBssl{,Wire}`):
  - on `.err alert` (incl. AEAD tag failure `-20`, post-AEAD overflow `-22`, bad outer type `-50`,
    all-zero inner `-51`, CCS or empty alert/handshake `-10`): wipes stack `inner_buf` (`16688` B
    on AEAD failure) & `nonce` and returns `-alert` with caller heap `m` (`out_pt`, `*out_len`,
    `*out_type`, `actx`) completely untouched;
  - on `.ok content ctype` (supporting disjoint RAM AND in-place `out_pt = rec`):
    copies `content` to `out_pt`, wipes stack `inner_buf` & `nonce`, increments `actx.seq`,
    writes `*out_len = content.length` and `*out_type = ctype`, and returns `1#64`. -/
def bsslTlsOpenRecordSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (actxPtr, recPtr, recLen, outPtPtr, outLenPtr, outTypePtr, ()) m Q _ =>
    if recLen.toNat < 5 ∨ recPtr = 0#64 then
      Q (-50#64, ()) m
    else
      ∃ (recBs : List UInt8),
        recBs.length = recLen.toNat ∧ BytesReadable ro m recPtr recBs ∧
        match recBs with
        | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
          let wireLen : Nat := b3.toNat * 256 + b4.toNat
          if 5 + wireLen ≠ recLen.toNat then Q (-50#64, ()) m
          else if b1 ≠ 0x03 ∨ b2 ≠ 0x03 then Q (-70#64, ()) m
          else if wireLen > bsslMaxEncryptedLen then Q (-22#64, ()) m
          else if actxPtr = 0#64 ∨ outPtPtr = 0#64 ∨
                  outLenPtr = 0#64 ∨ outTypePtr = 0#64 then
            Q (-80#64, ()) m
          else
            ∃ (actx : SSL_AEAD_CTX) (R_actx : Mem 64 → Prop),
              (Eq (actx.At actxPtr) ⋆ R_actx) m ∧
              if actx.ctx.aead = 0#64 ∨ actx.seq + 1#64 = 0#64 then Q (-80#64, ()) m
              else if wireLen < 16 then Q (-20#64, ()) m
              else
                ∃ (c : Tls13Cipher) (keys : Tls13TrafficKeys) (R_open : Mem 64 → Prop),
                  SslAeadCtxInv ro actx c keys (UInt64.ofBitVec actx.seq) ∧
                  m.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro actx.ctx.aead ∧
                  (Eq (actx.At actxPtr) ⋆
                    Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆ R_open) m ∧
                  match bsslOpenOutcome c keys (UInt64.ofBitVec actx.seq)
                      (b0 :: b1 :: b2 :: b3 :: b4 :: rest) with
                  | .err alert =>
                    Q (-BitVec.setWidth 64 (BitVec.ofNat 32 alert.toNat), ()) m
                  | .ok content ctype =>
                    ∃ (R : Mem 64 → Prop),
                      (Eq (actx.At actxPtr) ⋆ region outPtPtr content.length ⋆
                        region outLenPtr 8 ⋆ region outTypePtr 1 ⋆ R) m ∧
                      ∀ m',
                        (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆
                          Eq (content.At outPtPtr) ⋆
                          cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆
                          cell (t := i8) outTypePtr ctype.toBitVec ⋆ R) m' →
                        Q (1#64, ()) m'
        | _ => False

/-- Deterministic specification of `bssl_tls_seal_record_cap(actx, ctype_and_pad, pt, pt_len,
out_rec, out_len_cap)` (`tls_record.cc:411-444`): enforces non-null `out_len_cap` (`-80#64`),
inner plaintext overflow (`-22#64`), and output capacity `need ≤ *out_len_cap` (`-80#64`), then
delegates directly to `bsslTlsSealRecordSpec ro`. -/
def bsslTlsSealRecordCapSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outCapPtr, ()) m Q X =>
    if outCapPtr = 0#64 then
      Q (-80#64, ()) m
    else
      ∃ (outCap : BitVec 64) (R_cap : Mem 64 → Prop),
        (cell64 outCapPtr outCap ⋆ R_cap) m ∧
        let padZeros : BitVec 64 := ctypeAndPad >>> 8
        if 16384 < ptLen.toNat ∨ 16384 - ptLen.toNat < padZeros.toNat then
          Q (-22#64, ()) m
        else if outCap.toNat < 5 + ptLen.toNat + 1 + padZeros.toNat + 16 then
          Q (-80#64, ()) m
        else
          bsslTlsSealRecordSpec ro
            (actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outCapPtr, ()) m Q X

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
