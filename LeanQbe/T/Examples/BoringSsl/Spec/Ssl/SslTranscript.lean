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
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Transcript
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# BoringSSL `SSL_TRANSCRIPT` Interface Specifications (`Spec.Ssl.SslTranscript`)

Pure `[P-Spec]` functional specifications (`0` theorems, `0` `meta import`, `0` `Proof*` imports)
for the `5` C++0 functions in `Src.Ssl.SslTranscript` (upstream `ssl/ssl_transcript.cc`):
1. Canonical streaming digest memory predicates (`Sha256CtxMem`, `Sha384CtxMem`, `HashCtxMem`),
   `SSL_TRANSCRIPT` header/struct/state predicates (`TranscriptHdrMem`, `TranscriptStructMem`,
   `TranscriptBufMem`, `TranscriptStateMem`), and `.data.rel.ro` `EVP_MD` vtable predicate
   (`EvpMdRo`).
2. Canonical `: Spec` contracts for `bssl_transcript_init`, `bssl_transcript_update`,
   `bssl_transcript_init_hash`, `bssl_transcript_get_hash`, and `bssl_transcript_update_for_hrr`
   — deterministic over `TranscriptStateMem` / `TranscriptStructMem`, refining
   `Spec.BufferedTranscript` with `BytesReadable` input support and zero spurious failure branches.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. `EVP_MD` Symbols, Streaming Hash Contexts, & `TranscriptStateMem` -/

/-- `.data.rel.ro` symbol name of the `EVP_MD` vtable for TLS 1.3 hash suite `h`. -/
def evpMdSym : Tls13Hash → Sym
  | .sha256 => "k_evp_sha256__ro_bytes"
  | .sha384 => "k_evp_sha384__ro_bytes"

/-- Maximum accumulated message byte length supported by the streaming SHA-256 / SHA-384 kernels
(`2^60` B for SHA-256 so `8 * len < 2^64`, `2^56` B for SHA-384). -/
def maxHashMsgBytes : Tls13Hash → Nat
  | .sha256 => HmacHkdf.maxMsgBytes
  | .sha384 => 2 ^ 56

/-- Packed little-endian metadata word at `SHA512_CTX + 64`:
`num : u16 | (md_len : u16) << 16 | (bytes_so_far_high : u32) << 32`. -/
def packSha512Meta (num mdLen high : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (num % 65536) |||
    (BitVec.ofNat 64 (mdLen % 65536) <<< 16) |||
    (BitVec.ofNat 64 (high % 2 ^ 32) <<< 32)

/-- Streaming SHA-384 chaining state after compressing all full 128-byte blocks of `acc`. -/
def sha384Chain (acc : List UInt8) : Sha384.Spec.State512 :=
  Sha384.Spec.sha512CompressBlocks (acc.length / 128) Sha384.Spec.initState384 acc 0

/-- Trailing `< 128`-byte buffered tail of `acc` for streaming SHA-384. -/
def sha384Tail (acc : List UInt8) : List UInt8 :=
  acc.drop (128 * (acc.length / 128))

/-- Exact `112`-byte live BoringSSL `SHA256_CTX` memory predicate for accumulated bytes `acc`. -/
def Sha256CtxMem (acc : List UInt8) (ctx : BitVec 64) : Mem 64 → Prop :=
  let r := acc.length % 64
  let bits := acc.length * 8
  array (t := i32) ctx (HmacHkdf.sha256Chain acc).toWords ⋆
  cell (t := i32) (ctx + 32#64) (BitVec.ofNat 32 bits) ⋆
  cell (t := i32) (ctx + 36#64) (BitVec.ofNat 32 (bits / 2 ^ 32)) ⋆
  Eq ((HmacHkdf.sha256Tail acc).At (ctx + 40#64)) ⋆
  region (ctx + 40#64 + BitVec.ofNat 64 r) (64 - r) ⋆
  cell (t := i32) (ctx + 104#64) (BitVec.ofNat 32 r) ⋆
  cell (t := i32) (ctx + 108#64) 32#32

/-- Exact `208`-byte live BoringSSL `SHA512_CTX` (SHA-384) memory predicate for `acc`. -/
def Sha384CtxMem (acc : List UInt8) (ctx : BitVec 64) : Mem 64 → Prop :=
  let r := acc.length % 128
  let metaW := packSha512Meta r 48 (acc.length / 2 ^ 64)
  let lowW := BitVec.ofNat 64 acc.length
  array64 ctx (sha384Chain acc).toList ⋆
  array64 (ctx + 64#64) [metaW, lowW] ⋆
  Eq ((sha384Tail acc).At (ctx + 80#64)) ⋆
  region (ctx + 80#64 + BitVec.ofNat 64 r) (128 - r)

/-- Exact `208`-byte `bssl_hash_ctx_u` union predicate inside `SSL_TRANSCRIPT.hash.raw`. -/
def HashCtxMem (h : Tls13Hash) (acc : List UInt8) (p : BitVec 64) : Mem 64 → Prop :=
  match h with
  | .sha256 => Sha256CtxMem acc p ⋆ region (p + 112#64) 96
  | .sha384 => Sha384CtxMem acc p

/-- `.data.rel.ro` `EVP_MD` vtable presence for hash suite `h` in `ro`. -/
def EvpMdVtableRo (ro : RoState) (h : Tls13Hash) : Prop :=
  ∃ (mdPtr : BitVec 64) (mdV : EVP_MD) (R_ro : Mem 64 → Prop),
    ro.addr (evpMdSym h) = some mdPtr ∧ mdPtr ≠ 0#64 ∧
    mdV.md_size = BitVec.ofNat 32 h.digestLen ∧
    (Eq (mdV.At mdPtr) ⋆ R_ro) ro.mem

/-- Both `.data.rel.ro` `EVP_MD` vtables (`SHA-256` and `SHA-384`) present in `ro`. -/
def EvpMdRo (ro : RoState) : Prop :=
  EvpMdVtableRo ro .sha256 ∧ EvpMdVtableRo ro .sha384

/-- `40`-byte `SSL_TRANSCRIPT` header (`md`, `active_hash_type`, `error`, `buffer_len`,
`buffer_cap`, `buffer`). -/
def TranscriptHdrMem (trPtr mdPtr : BitVec 64) (activeType err : BitVec 32)
    (bufLen bufCap bufPtr : BitVec 64) : Mem 64 → Prop :=
  cell64 trPtr mdPtr ⋆
  cell (t := i32) (trPtr + 8#64) activeType ⋆
  cell (t := i32) (trPtr + 12#64) err ⋆
  cell64 (trPtr + 16#64) bufLen ⋆
  cell64 (trPtr + 24#64) bufCap ⋆
  cell64 (trPtr + 32#64) bufPtr

/-- Initial zeroed `SSL_TRANSCRIPT` value written by `bssl_transcript_init(tr, bufPtr, cap)`. -/
def transcriptInitVal (bufPtr cap : BitVec 64) : SSL_TRANSCRIPT :=
  { md := 0#64
    active_hash_type := 0#32
    error := 0#32
    buffer_len := 0#64
    buffer_cap := cap
    buffer := bufPtr
    hash := { _bytes := 0#1664 } }

/-- Canonical `248`-byte `SSL_TRANSCRIPT` struct invariant tying `md`, `active_hash_type`,
`error`, `buffer_len`, `buffer_cap`, `buffer`, and `hash.raw` (`HashCtxMem`) to
`Spec.BufferedTranscript` `bt` and optional bound cipher `cid?`. -/
def TranscriptStructMem (ro : RoState) (trPtr : BitVec 64)
    (bt : BufferedTranscript) (cid? : Option Tls13Cipher) (bufPtr : BitVec 64) :
    Mem 64 → Prop :=
  fun m =>
    bt.bufferCap < 2 ^ 64 ∧ bt.buffer.length ≤ bt.bufferCap ∧
    match bt.md? with
    | none =>
      cid? = none ∧
      if bt.err then
        ∃ (actType err : BitVec 32), err ≠ 0#32 ∧
          (TranscriptHdrMem trPtr 0#64 actType err
            (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
            region (trPtr + 40#64) 208) m
      else
        (TranscriptHdrMem trPtr 0#64 0#32 0#32
          (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
          region (trPtr + 40#64) 208) m
    | some h =>
      ∃ (c : Tls13Cipher) (mdPtr : BitVec 64),
        cid? = some c ∧ c.hash = h ∧ ro.addr (evpMdSym h) = some mdPtr ∧ mdPtr ≠ 0#64 ∧
        if bt.err then
          ∃ (err : BitVec 32), err ≠ 0#32 ∧
            (TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) err
              (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
              region (trPtr + 40#64) 208) m
        else
          bt.hashedMsgs.length < maxHashMsgBytes h ∧
          (TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32
            (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
            HashCtxMem h bt.hashedMsgs (trPtr + 40#64)) m

/-- External pre-`InitHash` transcript staging buffer at `bufPtr` (`bt.buffer` prefix plus
`bt.bufferCap - bt.buffer.length` free capacity bytes). -/
def TranscriptBufMem (bufPtr : BitVec 64) (bt : BufferedTranscript) : Mem 64 → Prop :=
  Eq (bt.buffer.At bufPtr) ⋆
  region (bufPtr + BitVec.ofNat 64 bt.buffer.length) (bt.bufferCap - bt.buffer.length)

/-- Full canonical `SSL_TRANSCRIPT` memory invariant (`TranscriptStructMem` + `TranscriptBufMem`)
tying `SSL_TRANSCRIPT` and its staging buffer directly to `Spec.BufferedTranscript`. -/
def TranscriptStateMem (ro : RoState) (trPtr : BitVec 64)
    (bt : BufferedTranscript) (cid? : Option Tls13Cipher) (bufPtr : BitVec 64) :
    Mem 64 → Prop :=
  TranscriptStructMem ro trPtr bt cid? bufPtr ⋆ TranscriptBufMem bufPtr bt

/-- Read-only byte slice readable from either frame `R` (disjoint from mutated destination) or
disjoint `.rodata` `ro.mem` (implies `BytesReadable ro m p bs`). -/
def TrFrameBytesReadable (ro : RoState) (m : Mem 64) (R : Mem 64 → Prop)
    (p : BitVec 64) (bs : List UInt8) : Prop :=
  (∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
  (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)

/-! ## 2. Canonical `SSL_TRANSCRIPT` Specifications (`5` C++0 Functions) -/

/-- Specification of `bssl_transcript_init(tr, buf, cap)` (`ssl_transcript.cc:33-42`):
accepts uninitialized `region trPtr 248`, initializes all header fields, zeroes `hash.raw`
(`208` B), and returns `1#32`, refining `Spec.BufferedTranscript.init cap.toNat`. -/
def bsslTranscriptInitSpec : Spec [i64, i64, i64] [i32] :=
  fun (trPtr, bufPtr, cap, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (region trPtr 248 ⋆ R) m ∧
      ∀ m', (Eq ((transcriptInitVal bufPtr cap).At trPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Specification of `bssl_transcript_update(tr, data, len)` (`ssl_transcript.cc:55-65`):
- sticky error (`bt.err = true`): returns `0#32` without touching memory or `data`;
- streaming mode (`bt.md? = some h`): feeds `data[0..len)` (readable from RAM or `.rodata`) into
  `HashCtxMem`, refining `bt.update dataBs`, returning `1#32` without touching `tr.buffer`;
- buffered overflow (`bt.bufferCap - bt.buffer.length < len`): sets `error := 1` and returns
  `0#32` WITHOUT requiring `data` or `tr.buffer` memory;
- buffered append (`len ≤ bt.bufferCap - bt.buffer.length`): appends `data[0..len)` into
  `TranscriptStateMem`, refining `bt.update dataBs`, returning `1#32`. -/
def bsslTranscriptUpdateSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (trPtr, dataPtr, len, ()) m Q _ =>
    ∃ (bt : BufferedTranscript) (cid? : Option Tls13Cipher) (bufPtr : BitVec 64)
      (R : Mem 64 → Prop),
      if bt.err then
        (TranscriptStructMem ro trPtr bt cid? bufPtr ⋆ R) m ∧ Q (0#32, ()) m
      else match bt.md? with
      | some h =>
        ∃ (dataBs : List UInt8),
          dataBs.length = len.toNat ∧
          bt.hashedMsgs.length + dataBs.length < maxHashMsgBytes h ∧
          m.inter ro.mem = ∅ ∧
          (TranscriptStructMem ro trPtr bt cid? bufPtr ⋆ R) m ∧
          TrFrameBytesReadable ro m R dataPtr dataBs ∧
          ∀ m',
            (TranscriptStructMem ro trPtr (bt.update dataBs).2 cid? bufPtr ⋆ R) m' →
            Q (1#32, ()) m'
      | none =>
        if bt.bufferCap - bt.buffer.length < len.toNat then
          (TranscriptStructMem ro trPtr bt none bufPtr ⋆ R) m ∧
          ∀ m',
            (TranscriptStructMem ro trPtr { bt with err := true } none bufPtr ⋆ R) m' →
            Q (0#32, ()) m'
        else
          ∃ (dataBs : List UInt8),
            dataBs.length = len.toNat ∧
            (TranscriptStateMem ro trPtr bt none bufPtr ⋆ R) m ∧
            TrFrameBytesReadable ro m R dataPtr dataBs ∧
            ∀ m',
              (TranscriptStateMem ro trPtr (bt.update dataBs).2 none bufPtr ⋆ R) m' →
              Q (1#32, ()) m'

/-- Specification of `bssl_transcript_init_hash(tr, cipher_id)` (`ssl_transcript.cc:43-64`):
- null `tr`, sticky `bt.err`, or invalid `cipher_id ∉ {0x1301, 0x1302, 0x1303}`: returns `0#32`
  without mutating memory;
- already initialized (`bt.md?.isSome`): idempotently returns `1#32` iff `cid? = some c`, else
  `0#32`, without mutating memory;
- fresh initialization (`bt.md? = none`): binds `md` and `active_hash_type`, hashes buffered
  prefix `bt.buffer`, zeroes `bufPtr[0..bt.buffer.length)`, clears `buffer_len := 0`, and returns
  `1#32` deterministically, refining `Spec.BufferedTranscript.initHash`. -/
def bsslTranscriptInitHashSpec (ro : RoState) : Spec [i64, i16] [i32] :=
  fun (trPtr, cipherId, ()) m Q _ =>
    if trPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (bt : BufferedTranscript) (cid? : Option Tls13Cipher) (bufPtr : BitVec 64)
        (R : Mem 64 → Prop),
        (TranscriptStructMem ro trPtr bt cid? bufPtr ⋆ R) m ∧
        if bt.err then Q (0#32, ()) m
        else match cipherFromId? (UInt16.ofBitVec cipherId) with
        | none => Q (0#32, ()) m
        | some c =>
          ∃ (mdPtr : BitVec 64), ro.addr (evpMdSym c.hash) = some mdPtr ∧
          if bt.md?.isSome then
            Q (if cid? = some c then 1#32 else 0#32, ()) m
          else
            ∃ (R1 : Mem 64 → Prop),
              bt.buffer.length < maxHashMsgBytes c.hash ∧
              m.inter ro.mem = ∅ ∧
              (TranscriptStructMem ro trPtr bt none bufPtr ⋆
                Eq (bt.buffer.At bufPtr) ⋆ R1) m ∧
              let bt' := (bt.initHash (UInt16.ofBitVec cipherId)).2
              ∀ m',
                (TranscriptStructMem ro trPtr bt' (some c) bufPtr ⋆
                  Eq ((List.replicate bt.buffer.length 0).At bufPtr) ⋆ R1) m' →
                Q (1#32, ()) m'

/-- Deterministic specification of `bssl_transcript_get_hash(tr, out, out_len)`
(`ssl_transcript.cc:150-170`):
- when `bt.getHash = none` (`bt.err ∨ bt.md?.isNone`): returns `0#32` with `m` untouched and no
  requirement on `out` / `out_len`;
- when `bt.getHash = some digest` (`¬ bt.err ∧ bt.md? = some h`): deterministically returns `1#32`
  with exact `digest = h.hash bt.hashedMsgs` written to `out[0..h.digestLen)`, `*out_len =
  h.digestLen`, stack `tmp[208]` zeroized, and `tr` preserved byte-for-byte. -/
def bsslTranscriptGetHashSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (trPtr, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (tr : SSL_TRANSCRIPT) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (R0 : Mem 64 → Prop),
      TranscriptStructMem ro trPtr bt cid? tr.buffer (tr.At trPtr) ∧
      (Eq (tr.At trPtr) ⋆ R0) m ∧
      match bt.getHash with
      | none => Q (0#32, ()) m
      | some digest =>
        ∃ (h : Tls13Hash) (R : Mem 64 → Prop),
          bt.md? = some h ∧
          m.inter ro.mem = ∅ ∧
          (Eq (tr.At trPtr) ⋆ region outPtr h.digestLen ⋆ region outLenPtr 8 ⋆ R) m ∧
          ∀ m',
            (Eq (tr.At trPtr) ⋆ Eq (digest.At outPtr) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 h.digestLen) ⋆ R) m' →
            Q (1#32, ()) m'

/-- Deterministic specification of `bssl_transcript_update_for_hrr(tr)`
(`ssl_transcript.cc:121-139`):
- null `tr`, sticky `bt.err`, or uninitialized `bt.md? = none`: returns `0#32`, `m` untouched;
- valid initialized transcript (`¬ bt.err ∧ bt.md? = some h`): deterministically replaces rolling
  hash with `Hash([0xFE, 0x00, 0x00, h.digestLen] ++ h.hash bt.hashedMsgs)`, wipes stack
  `old_hash[48]`, conditionally zeroes `tr.buffer[0..buffer_len)`, clears `buffer_len := 0`, and
  returns `1#32`, refining `Spec.BufferedTranscript.updateForHrr`. -/
def bsslTranscriptUpdateForHrrSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (trPtr, ()) m Q _ =>
    if trPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (bt : BufferedTranscript) (cid? : Option Tls13Cipher) (bufPtr : BitVec 64)
        (R0 : Mem 64 → Prop),
        (TranscriptStructMem ro trPtr bt cid? bufPtr ⋆ R0) m ∧
        if bt.err || bt.md?.isNone then Q (0#32, ()) m
        else
          ∃ (R : Mem 64 → Prop),
            m.inter ro.mem = ∅ ∧
            let hasBuf := bufPtr ≠ 0#64 ∧ 0 < bt.buffer.length
            (TranscriptStructMem ro trPtr bt cid? bufPtr ⋆
              (if hasBuf then region bufPtr bt.buffer.length else emp) ⋆ R) m ∧
            let bt' := bt.updateForHrr.2
            ∀ m',
              (TranscriptStructMem ro trPtr bt' cid? bufPtr ⋆
                (if hasBuf then Eq ((List.replicate bt.buffer.length 0).At bufPtr) else emp) ⋆
                R) m' →
              Q (1#32, ()) m'

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
