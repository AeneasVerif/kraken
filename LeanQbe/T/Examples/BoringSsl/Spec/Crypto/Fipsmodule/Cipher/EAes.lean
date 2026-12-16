/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.Crypto.AesGcm.Spec
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# Canonical Specifications for BoringSSL AES-GCM `EVP_AEAD` (`Spec.Crypto.Fipsmodule.Cipher.EAes`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof.*`/`Src.Crypto.*`
imports) for all `11` C++0 functions in `Src/Crypto/Fipsmodule/Cipher/EAes.lean` (upstream
`crypto/fipsmodule/cipher/e_aes.cc.inc`):
1. Shared `EVP_AEAD_CTX.state` (`560` B) key-state invariant `AeadStateMem`, `CRYPTO_IOVEC`/
   `CRYPTO_IVEC` memory predicates (`IovecMem`, `IvecMem`), overflow-safe `aeadCheckAliasB`, and
   config serialization `aeadCfgBytes`.
2. Canonical `: Spec` contracts for `aead_key_init`, `bssl_aead_{aes128,aes256}_init`,
   `bssl_aead_cleanup`, `fill_cfg_words`, `bssl_aead_{aes128,aes256}_{sealv,openv}`, and
   `bssl_evp_aead_{aes128,aes256}_gcm`:
   - `sealv` / `openv` support BOTH disjoint (`region outPtr ...`) AND exact in-place (`out = in`)
     operation, PLUS iovec-count, short-ciphertext, partial-overlap, and length-overflow reject
     branches, with NO spurious `rc = 0` branch on valid `sealv` and explicit output zeroization
     on `openv` tag failure!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Shared AEAD State, Iovec, Alias-Check, & Config Helpers -/

/-- `24`-byte `CRYPTO_IOVEC` memory predicate (`out` `+0`, `in` `+8`, `len` `+16`). -/
def IovecMem (p outPtr inPtr len : BitVec 64) : Mem 64 → Prop :=
  cell64 p outPtr ⋆ cell64 (p + 8#64) inPtr ⋆ cell64 (p + 16#64) len

/-- `16`-byte `CRYPTO_IVEC` memory predicate (`in` `+0`, `len` `+8`). -/
def IvecMem (p inPtr len : BitVec 64) : Mem 64 → Prop :=
  cell64 p inPtr ⋆ cell64 (p + 8#64) len

/-- Separation-logic predicate for `EVP_AEAD_CTX.state` (`560` B) initialized by `aead_key_init`:
stores `key` (`16` or `32` B) padded with zeroes to `32` B, `key.length` at `+32`, `tag_len = 16`
at `+40`, and `512` zero bytes at `+48..560)`. -/
def AeadStateMem (key : List UInt8) (rawCtx : BitVec 64) : Mem 64 → Prop :=
  Eq (key.At rawCtx) ⋆
  Eq ((List.replicate (32 - key.length) (0 : UInt8)).At (rawCtx + BitVec.ofNat 64 key.length)) ⋆
  cell64 (rawCtx + 32#64) (BitVec.ofNat 64 key.length) ⋆
  cell64 (rawCtx + 40#64) 16#64 ⋆
  Eq ((List.replicate 512 (0 : UInt8)).At (rawCtx + 48#64))

/-- Predicate `P` holds on a sub-heap of every frame state satisfying `R`. -/
def FramePred (R P : Mem 64 → Prop) : Prop :=
  ∀ mr, R mr → ∃ R', (P ⋆ R') mr

/-- Read-only byte slice readable from frame `R` (disjoint from mutated destination) or disjoint
`.rodata` `ro.mem`. -/
def AeadFrameBytesReadable (ro : RoState) (m : Mem 64) (R : Mem 64 → Prop)
    (p : BitVec 64) (bs : List UInt8) : Prop :=
  (∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
  (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)

/-- Overflow-safe BoringSSL `check_alias` (`crypto/fipsmodule/cipher/aead.cc.inc`):
allows exact in-place (`inPtr == outPtr`), empty buffers (`inLen == 0` or `outLen == 0`), and
non-overlapping ranges; rejects partial overlap. -/
def aeadCheckAliasB (inPtr inLen outPtr outLen : BitVec 64) : Bool :=
  if inPtr == outPtr || inLen == 0#64 || outLen == 0#64 then
    true
  else if inPtr.ult outPtr then
    inLen.ule (outPtr - inPtr)
  else
    outLen.ule (inPtr - outPtr)

/-- Serialize `n` into `8` little-endian bytes (`n mod 2^64`). -/
def u64ToLEBytes (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n % 256)
  , UInt8.ofNat ((n >>> 8) % 256)
  , UInt8.ofNat ((n >>> 16) % 256)
  , UInt8.ofNat ((n >>> 24) % 256)
  , UInt8.ofNat ((n >>> 32) % 256)
  , UInt8.ofNat ((n >>> 40) % 256)
  , UInt8.ofNat ((n >>> 48) % 256)
  , UInt8.ofNat ((n >>> 56) % 256) ]

/-- Serialized BoringSSL AEAD config buffer built by `fill_cfg_words`:
`key || nonce12 || le64(12) || (le64(16) if withTag) || le64(maxOut)`. -/
def aeadCfgBytes (key nonce : List UInt8) (withTag : Bool) (maxOut : Nat) : List UInt8 :=
  if withTag then
    key ++ nonce ++ u64ToLEBytes 12 ++ u64ToLEBytes 16 ++ u64ToLEBytes maxOut
  else
    key ++ nonce ++ u64ToLEBytes 12 ++ u64ToLEBytes maxOut

/-- Combined `ciphertext ++ tag16` output of AES-128-GCM (`false`) or AES-256-GCM (`true`). -/
def aesGcmSealBytes (is256 : Bool) (key iv12 aad pt : List UInt8) : List UInt8 :=
  if is256 then AesGcm.aes256GcmSealBytes key iv12 aad pt
  else AesGcm.aes128GcmSealBytes key iv12 aad pt

/-- Authenticated decryption of AES-128-GCM (`false`) or AES-256-GCM (`true`) with 16B tag. -/
def aesGcmOpenBytes (is256 : Bool) (key iv12 aad ct tag16 : List UInt8) : Option (List UInt8) :=
  if is256 then AesGcm.aes256GcmOpen key iv12 aad ct tag16
  else AesGcm.aes128GcmOpen key iv12 aad ct tag16

/-! ## 2. Key Init, Cleanup, & Config Marshaling Specs (`5` functions) -/

/-- Specification of `aead_key_init(raw_ctx, key, key_len, want_key_len, tag_len)`:
- `key_len ≠ want_key_len ∨ tag_len ≠ 16`: returns `0#32` without touching memory (covers null);
- valid lengths (`want_key_len ≤ 32`): zeroes `region rawCtx 560`, copies `key` (RAM or `.rodata`),
  stores `want_key_len` and `16`, establishing `AeadStateMem key rawCtx`, and returns `1#32`. -/
def aeadKeyInitSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rawCtx, keyPtr, keyLen, wantLen, tagLen, ()) m Q _ =>
    if keyLen ≠ wantLen ∨ tagLen ≠ 16#64 then
      Q (0#32, ()) m
    else
      ∃ (key : List UInt8) (R : Mem 64 → Prop),
        key.length = wantLen.toNat ∧ wantLen.toNat ≤ 32 ∧
        (region rawCtx 560 ⋆ R) m ∧
        AeadFrameBytesReadable ro m R keyPtr key ∧
        ∀ m', (AeadStateMem key rawCtx ⋆ R) m' → Q (1#32, ()) m'

/-- Specification of `bssl_aead_aes128_init(ctx, key, key_len, tag_len)` (`want_key_len = 16`). -/
def bsslAeadAes128InitSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (rawCtx, keyPtr, keyLen, tagLen, ()) m Q _ =>
    aeadKeyInitSpec ro (rawCtx, keyPtr, keyLen, 16#64, tagLen, ()) m Q (fun _ _ _ _ => False)

/-- Specification of `bssl_aead_aes256_init(ctx, key, key_len, tag_len)` (`want_key_len = 32`). -/
def bsslAeadAes256InitSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (rawCtx, keyPtr, keyLen, tagLen, ()) m Q _ =>
    aeadKeyInitSpec ro (rawCtx, keyPtr, keyLen, 32#64, tagLen, ()) m Q (fun _ _ _ _ => False)

/-- Specification of `bssl_aead_cleanup(raw_ctx)`: zeroes all `560` bytes of `EVP_AEAD_CTX.state`
(accepting arbitrary `region rawCtx 560`). -/
def bsslAeadCleanupSpec : Spec [i64] [] :=
  fun (rawCtx, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (region rawCtx 560 ⋆ R) m ∧
      ∀ m', (Eq ((List.replicate 560 (0 : UInt8)).At rawCtx) ⋆ R) m' → Q () m'

/-- Specification of `fill_cfg_words(cfg, key_bytes, key_len, nonce12, max_out, with_taglen)`:
populates `cfg` (`key_len + 36` B when `with_taglen ≠ 0`, `key_len + 28` B when `with_taglen = 0`)
with exact `aeadCfgBytes key nonce (with_taglen ≠ 0) max_out`, supporting RAM & `.rodata` inputs.
-/
def fillCfgWordsSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i32] [] :=
  fun (cfg, keyPtr, keyLen, noncePtr, maxOut, withTag, ()) m Q _ =>
    ∃ (key nonce : List UInt8) (R : Mem 64 → Prop),
      key.length = keyLen.toNat ∧ nonce.length = 12 ∧
      let cfgLen := key.length + (if withTag ≠ 0#32 then 36 else 28)
      cfgLen < 2 ^ 64 ∧
      (region cfg cfgLen ⋆ R) m ∧
      AeadFrameBytesReadable ro m R keyPtr key ∧
      AeadFrameBytesReadable ro m R noncePtr nonce ∧
      ∀ m',
        (Eq ((aeadCfgBytes key nonce (decide (withTag ≠ 0#32)) maxOut.toNat).At cfg) ⋆ R) m' →
        Q () m'

/-! ## 3. AES-128-GCM & AES-256-GCM `sealv` / `openv` & Vtable Getters (`6` functions) -/

/-- Unified 4-mode specification for `bssl_aead_aes{128,256}_sealv`:
- `num_iovs ≠ 1 ∨ num_ad ≠ 1`: returns `0#32` without touching memory;
- partial overlap (`aeadCheckAliasB = false`): returns `0#32` without touching memory;
- valid alias + AAD/PT length overflow or `pt_len + 16` wrap: zeroizes `out[0..maxOut)`, returns
  `0#32`;
- disjoint valid seal (`region outPtr (pt_len + 16)`): writes `aesGcmSealBytes`, returns `1#32`
  deterministically (ZERO spurious `rc = 0` branch);
- exact in-place (`outPtr = ptPtr`) valid seal: encrypts `pt` in-place + appends 16B tag into
  `region (outPtr + ptLen) 16`, returns `1#32` deterministically.
Stack `cfg` (`52`/`68` B) is scrubbed on all paths. -/
def aeadGcmSealvSpec (ro : RoState) (is256 : Bool) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (rawCtx, iovs, numIovs, noncePtr, ad, numAd, ()) m Q _ =>
    if numIovs ≠ 1#64 ∨ numAd ≠ 1#64 then
      Q (0#32, ()) m
    else
      ∃ (outPtr ptPtr ptLen aadPtr aadLen : BitVec 64) (key nonce : List UInt8),
        key.length = (if is256 then 32 else 16) ∧ nonce.length = 12 ∧
        let maxOutBv := ptLen + 16#64
        (-- Case 1: partial overlap -> fail closed without mutating memory
         (aeadCheckAliasB ptPtr ptLen outPtr maxOutBv = false ∧
           (∃ R0, (IovecMem iovs outPtr ptPtr ptLen ⋆ R0) m) ∧
           (∃ R1, (IvecMem ad aadPtr aadLen ⋆ R1) m) ∧
           BytesReadable ro m rawCtx key ∧ BytesReadable ro m noncePtr nonce ∧
           Q (0#32, ()) m) ∨
         -- Case 2: valid alias + length/wrap overflow -> zeroize out[0..maxOut), return 0
         (aeadCheckAliasB ptPtr ptLen outPtr maxOutBv = true ∧
           (AesGcm.gcmMaxAadBytes < aadLen.toNat ∨ AesGcm.gcmMaxPtBytes < ptLen.toNat ∨
             maxOutBv.toNat < ptLen.toNat + 16) ∧
           ∃ (R : Mem 64 → Prop),
             (region outPtr maxOutBv.toNat ⋆ R) m ∧
             FramePred R (IovecMem iovs outPtr ptPtr ptLen) ∧
             FramePred R (IvecMem ad aadPtr aadLen) ∧
             AeadFrameBytesReadable ro m R rawCtx key ∧
             AeadFrameBytesReadable ro m R noncePtr nonce ∧
             ∀ m', (Eq ((List.replicate maxOutBv.toNat (0 : UInt8)).At outPtr) ⋆ R) m' →
               Q (0#32, ()) m') ∨
         -- Case 3: disjoint valid seal -> deterministic 1#32
         (aeadCheckAliasB ptPtr ptLen outPtr maxOutBv = true ∧
           ∃ (aadBs ptBs : List UInt8) (R : Mem 64 → Prop),
             aadBs.length = aadLen.toNat ∧ ptBs.length = ptLen.toNat ∧
             aadBs.length ≤ AesGcm.gcmMaxAadBytes ∧ ptBs.length ≤ AesGcm.gcmMaxPtBytes ∧
             (region outPtr (ptBs.length + 16) ⋆ Eq (aadBs.At aadPtr) ⋆
               Eq (ptBs.At ptPtr) ⋆ R) m ∧
             FramePred R (IovecMem iovs outPtr ptPtr ptLen) ∧
             FramePred R (IvecMem ad aadPtr aadLen) ∧
             AeadFrameBytesReadable ro m R rawCtx key ∧
             AeadFrameBytesReadable ro m R noncePtr nonce ∧
             ∀ m',
               (Eq ((aesGcmSealBytes is256 key nonce aadBs ptBs).At outPtr) ⋆
                 Eq (aadBs.At aadPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ R) m' →
               Q (1#32, ()) m') ∨
         -- Case 4: exact in-place (outPtr = ptPtr) valid seal -> deterministic 1#32
         (outPtr = ptPtr ∧
           ∃ (aadBs ptBs : List UInt8) (R : Mem 64 → Prop),
             aadBs.length = aadLen.toNat ∧ ptBs.length = ptLen.toNat ∧
             aadBs.length ≤ AesGcm.gcmMaxAadBytes ∧ ptBs.length ≤ AesGcm.gcmMaxPtBytes ∧
             (Eq (ptBs.At outPtr) ⋆ region (outPtr + ptLen) 16 ⋆ Eq (aadBs.At aadPtr) ⋆ R) m ∧
             FramePred R (IovecMem iovs outPtr ptPtr ptLen) ∧
             FramePred R (IvecMem ad aadPtr aadLen) ∧
             AeadFrameBytesReadable ro m R rawCtx key ∧
             AeadFrameBytesReadable ro m R noncePtr nonce ∧
             ∀ m',
               (Eq ((aesGcmSealBytes is256 key nonce aadBs ptBs).At outPtr) ⋆
                 Eq (aadBs.At aadPtr) ⋆ R) m' →
               Q (1#32, ()) m'))

/-- Unified 4-mode specification for `bssl_aead_aes{128,256}_openv`:
- `num_iovs ≠ 1 ∨ num_ad ≠ 1` or `iovs[0].len < 16`: returns `0#32` without touching memory;
- partial overlap (`aeadCheckAliasB = false`): returns `0#32` without touching memory;
- valid alias + AAD/CT length overflow: zeroizes `out[0..ctLen)`, returns `0#32`;
- disjoint valid open (`region outPtr ctLen`): writes `pt` and returns `1#32` iff tag matches,
  else zeroizes `out[0..ctLen)` (`List.replicate ctLen 0`) and returns `0#32`;
- exact in-place (`outPtr = ctPtr`) valid open: verifies unclobbered tag, writes `pt` (or zeroes
  `ctLen` bytes on auth failure) in `[0..ctLen)` while preserving `[ctLen..ctLen + 16)`.
Stack `cfg` (`52`/`68` B) is scrubbed on all paths. -/
def aeadGcmOpenvSpec (ro : RoState) (is256 : Bool) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (rawCtx, iovs, numIovs, noncePtr, ad, numAd, ()) m Q _ =>
    if numIovs ≠ 1#64 ∨ numAd ≠ 1#64 then
      Q (0#32, ()) m
    else
      ∃ (outPtr ctPtr iovLen : BitVec 64) (R0 : Mem 64 → Prop),
        (IovecMem iovs outPtr ctPtr iovLen ⋆ R0) m ∧
        if iovLen.toNat < 16 then
          Q (0#32, ()) m
        else
          let ctLen := iovLen.toNat - 16
          let maxOutBv := iovLen - 16#64
          ∃ (aadPtr aadLen : BitVec 64) (key nonce : List UInt8),
            key.length = (if is256 then 32 else 16) ∧ nonce.length = 12 ∧
            (-- Case 1: partial overlap -> fail closed without mutating memory
             (aeadCheckAliasB ctPtr iovLen outPtr maxOutBv = false ∧
               (∃ R1, (IvecMem ad aadPtr aadLen ⋆ R1) m) ∧
               BytesReadable ro m rawCtx key ∧ BytesReadable ro m noncePtr nonce ∧
               Q (0#32, ()) m) ∨
             -- Case 2: valid alias + AAD/CT length overflow -> zeroize out[0..ctLen), return 0
             (aeadCheckAliasB ctPtr iovLen outPtr maxOutBv = true ∧
               (AesGcm.gcmMaxAadBytes < aadLen.toNat ∨ AesGcm.gcmMaxPtBytes < ctLen) ∧
               ∃ (R : Mem 64 → Prop),
                 (region outPtr ctLen ⋆ R) m ∧
                 FramePred R (IovecMem iovs outPtr ctPtr iovLen) ∧
                 FramePred R (IvecMem ad aadPtr aadLen) ∧
                 AeadFrameBytesReadable ro m R rawCtx key ∧
                 AeadFrameBytesReadable ro m R noncePtr nonce ∧
                 ∀ m', (Eq ((List.replicate ctLen (0 : UInt8)).At outPtr) ⋆ R) m' →
                   Q (0#32, ()) m') ∨
             -- Case 3: disjoint valid open
             (aeadCheckAliasB ctPtr iovLen outPtr maxOutBv = true ∧
               ∃ (aadBs ctTag : List UInt8) (R : Mem 64 → Prop),
                 aadBs.length = aadLen.toNat ∧ ctTag.length = iovLen.toNat ∧
                 aadBs.length ≤ AesGcm.gcmMaxAadBytes ∧ ctLen ≤ AesGcm.gcmMaxPtBytes ∧
                 (region outPtr ctLen ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R) m ∧
                 FramePred R (IovecMem iovs outPtr ctPtr iovLen) ∧
                 FramePred R (IvecMem ad aadPtr aadLen) ∧
                 AeadFrameBytesReadable ro m R rawCtx key ∧
                 AeadFrameBytesReadable ro m R noncePtr nonce ∧
                 ∀ m',
                   let op := aesGcmOpenBytes is256 key nonce aadBs
                     (ctTag.take ctLen) (ctTag.drop ctLen)
                   let outBs := match op with | some pt => pt | none => List.replicate ctLen 0
                   (Eq (outBs.At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R) m' →
                   Q (if op.isSome then 1#32 else 0#32, ()) m') ∨
             -- Case 4: exact in-place (outPtr = ctPtr) valid open
             (outPtr = ctPtr ∧
               ∃ (aadBs ctTag : List UInt8) (R : Mem 64 → Prop),
                 aadBs.length = aadLen.toNat ∧ ctTag.length = iovLen.toNat ∧
                 aadBs.length ≤ AesGcm.gcmMaxAadBytes ∧ ctLen ≤ AesGcm.gcmMaxPtBytes ∧
                 (Eq (ctTag.At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ R) m ∧
                 FramePred R (IovecMem iovs outPtr ctPtr iovLen) ∧
                 FramePred R (IvecMem ad aadPtr aadLen) ∧
                 AeadFrameBytesReadable ro m R rawCtx key ∧
                 AeadFrameBytesReadable ro m R noncePtr nonce ∧
                 ∀ m',
                   let op := aesGcmOpenBytes is256 key nonce aadBs
                     (ctTag.take ctLen) (ctTag.drop ctLen)
                   let prefixBs := match op with | some pt => pt | none => List.replicate ctLen 0
                   (Eq ((prefixBs ++ ctTag.drop ctLen).At outPtr) ⋆
                     Eq (aadBs.At aadPtr) ⋆ R) m' →
                   Q (if op.isSome then 1#32 else 0#32, ()) m'))

/-- Specification of `bssl_aead_aes128_sealv`. -/
def bsslAeadAes128SealvSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  aeadGcmSealvSpec ro false

/-- Specification of `bssl_aead_aes128_openv`. -/
def bsslAeadAes128OpenvSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  aeadGcmOpenvSpec ro false

/-- Specification of `bssl_aead_aes256_sealv`. -/
def bsslAeadAes256SealvSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  aeadGcmSealvSpec ro true

/-- Specification of `bssl_aead_aes256_openv`. -/
def bsslAeadAes256OpenvSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  aeadGcmOpenvSpec ro true

/-- Specification of `bssl_evp_aead_aes128_gcm()`: returns `.data.rel.ro` address of
`k_aead_aes_128_gcm`. -/
def bsslEvpAeadAes128GcmSpec (ro : RoState) : Spec [] [i64] :=
  roSymGetterSpec ro "k_aead_aes_128_gcm__ro_bytes"

/-- Specification of `bssl_evp_aead_aes256_gcm()`: returns `.data.rel.ro` address of
`k_aead_aes_256_gcm`. -/
def bsslEvpAeadAes256GcmSpec (ro : RoState) : Spec [] [i64] :=
  roSymGetterSpec ro "k_aead_aes_256_gcm__ro_bytes"

/-! ## 4. Canonical `SpecEntry` Table (`Src/Crypto/Fipsmodule/Cipher/EAes.lean` 1-to-1) -/

/-- Canonical `SpecEntry` table matching all `11` functions in `Src.Crypto.Fipsmodule.Cipher.EAes`
1-to-1. -/
def specs (ro : RoState) : List SpecEntry :=
  [ ⟨"aead_key_init", [i64, i64, i64, i64, i64], [i32], aeadKeyInitSpec ro, true⟩
  , ⟨"bssl_aead_aes128_init", [i64, i64, i64, i64], [i32], bsslAeadAes128InitSpec ro, true⟩
  , ⟨"bssl_aead_aes256_init", [i64, i64, i64, i64], [i32], bsslAeadAes256InitSpec ro, true⟩
  , ⟨"bssl_aead_cleanup", [i64], [], bsslAeadCleanupSpec, true⟩
  , ⟨"fill_cfg_words", [i64, i64, i64, i64, i64, i32], [], fillCfgWordsSpec ro, true⟩
  , ⟨"bssl_aead_aes128_sealv", [i64, i64, i64, i64, i64, i64], [i32],
      bsslAeadAes128SealvSpec ro, true⟩
  , ⟨"bssl_aead_aes128_openv", [i64, i64, i64, i64, i64, i64], [i32],
      bsslAeadAes128OpenvSpec ro, true⟩
  , ⟨"bssl_aead_aes256_sealv", [i64, i64, i64, i64, i64, i64], [i32],
      bsslAeadAes256SealvSpec ro, true⟩
  , ⟨"bssl_aead_aes256_openv", [i64, i64, i64, i64, i64, i64], [i32],
      bsslAeadAes256OpenvSpec ro, true⟩
  , ⟨"bssl_evp_aead_aes128_gcm", [], [i64], bsslEvpAeadAes128GcmSpec ro, true⟩
  , ⟨"bssl_evp_aead_aes256_gcm", [], [i64], bsslEvpAeadAes256GcmSpec ro, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
