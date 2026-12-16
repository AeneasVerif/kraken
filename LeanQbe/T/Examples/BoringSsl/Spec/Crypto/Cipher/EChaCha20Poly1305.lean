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
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.Spec
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# Canonical Specifications for BoringSSL ChaCha20-Poly1305 (`Spec.Crypto.Cipher.EChaCha20Poly1305`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof.*`/`Src.Crypto.*`
imports) for all `4` C++0 functions in `Src/Crypto/Cipher/EChaCha20Poly1305.lean` (upstream
`crypto/cipher/e_chacha20poly1305.cc`):
- `bsslAeadChachaInitSpec` (`bssl_aead_chacha_init`): delegates to `aeadKeyInitSpec` (`32` B key)
- `bsslAeadChachaSealvSpec` (`bssl_aead_chacha_sealv`): 4-mode disjoint + exact in-place + alias/
  overflow reject, deterministic `1#32` on valid inputs, refining `ChaChaPoly.aeadSealCombined`
- `bsslAeadChachaOpenvSpec` (`bssl_aead_chacha_openv`): 4-mode disjoint + exact in-place + alias/
  short/overflow reject + output zeroization on tag failure, refining
  `ChaChaPoly.aead_chacha20_poly1305_open`
- `bsslEvpAeadChaCha20Poly1305Spec` (`bssl_evp_aead_chacha20_poly1305`): `.data.rel.ro` getter
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Canonical ChaCha20-Poly1305 `EVP_AEAD` Specifications (`4` functions) -/

/-- Specification of `bssl_aead_chacha_init(ctx, key, key_len, tag_len)` (`want_key_len = 32`):
delegates directly to `aeadKeyInitSpec`, establishing `AeadStateMem key rawCtx`. -/
def bsslAeadChachaInitSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (rawCtx, keyPtr, keyLen, tagLen, ()) m Q _ =>
    aeadKeyInitSpec ro (rawCtx, keyPtr, keyLen, 32#64, tagLen, ()) m Q (fun _ _ _ _ => False)

/-- Unified 4-mode specification for `bssl_aead_chacha_sealv` (`e_chacha20poly1305.cc:221-233`):
- `num_iovs ≠ 1 ∨ num_ad ≠ 1`: returns `0#32` without touching memory;
- partial overlap (`aeadCheckAliasB = false`): returns `0#32` without touching memory;
- valid alias + counter-overflow (`ptLen > aeadMaxPtLen`) or `ptLen + 16` wrap: zeroizes
  `out[0..maxOut)` and returns `0#32`;
- disjoint valid seal (`region outPtr (ptLen + 16)`): writes `ChaChaPoly.aeadSealCombined` and
  returns `1#32` deterministically (ZERO spurious `rc = 0` branch);
- exact in-place (`outPtr = ptPtr`) valid seal: encrypts `pt` in-place + appends 16B Poly1305 tag
  into `region (outPtr + ptLen) 16`, returning `1#32` deterministically.
Stack `cfg[60]` is scrubbed on all paths. -/
def bsslAeadChachaSealvSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (rawCtx, iovs, numIovs, noncePtr, ad, numAd, ()) m Q _ =>
    if numIovs ≠ 1#64 ∨ numAd ≠ 1#64 then
      Q (0#32, ()) m
    else
      ∃ (outPtr ptPtr ptLen aadPtr aadLen : BitVec 64) (key nonce : List UInt8),
        key.length = 32 ∧ nonce.length = 12 ∧
        let maxOutBv := ptLen + 16#64
        (-- Case 1: partial overlap -> fail closed without mutating memory
         (aeadCheckAliasB ptPtr ptLen outPtr maxOutBv = false ∧
           (∃ R0, (IovecMem iovs outPtr ptPtr ptLen ⋆ R0) m) ∧
           (∃ R1, (IvecMem ad aadPtr aadLen ⋆ R1) m) ∧
           BytesReadable ro m rawCtx key ∧ BytesReadable ro m noncePtr nonce ∧
           Q (0#32, ()) m) ∨
         -- Case 2: valid alias + counter-overflow / wrap -> zeroize out[0..maxOut), return 0
         (aeadCheckAliasB ptPtr ptLen outPtr maxOutBv = true ∧
           (ChaChaPoly.aeadMaxPtLen < ptLen.toNat ∨ maxOutBv.toNat < ptLen.toNat + 16) ∧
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
             ptBs.length ≤ ChaChaPoly.aeadMaxPtLen ∧
             (region outPtr (ptBs.length + 16) ⋆ Eq (aadBs.At aadPtr) ⋆
               Eq (ptBs.At ptPtr) ⋆ R) m ∧
             FramePred R (IovecMem iovs outPtr ptPtr ptLen) ∧
             FramePred R (IvecMem ad aadPtr aadLen) ∧
             AeadFrameBytesReadable ro m R rawCtx key ∧
             AeadFrameBytesReadable ro m R noncePtr nonce ∧
             ∀ m',
               (Eq ((ChaChaPoly.aeadSealCombined key nonce aadBs ptBs).At outPtr) ⋆
                 Eq (aadBs.At aadPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ R) m' →
               Q (1#32, ()) m') ∨
         -- Case 4: exact in-place (outPtr = ptPtr) valid seal -> deterministic 1#32
         (outPtr = ptPtr ∧
           ∃ (aadBs ptBs : List UInt8) (R : Mem 64 → Prop),
             aadBs.length = aadLen.toNat ∧ ptBs.length = ptLen.toNat ∧
             ptBs.length ≤ ChaChaPoly.aeadMaxPtLen ∧
             (Eq (ptBs.At outPtr) ⋆ region (outPtr + ptLen) 16 ⋆ Eq (aadBs.At aadPtr) ⋆ R) m ∧
             FramePred R (IovecMem iovs outPtr ptPtr ptLen) ∧
             FramePred R (IvecMem ad aadPtr aadLen) ∧
             AeadFrameBytesReadable ro m R rawCtx key ∧
             AeadFrameBytesReadable ro m R noncePtr nonce ∧
             ∀ m',
               (Eq ((ChaChaPoly.aeadSealCombined key nonce aadBs ptBs).At outPtr) ⋆
                 Eq (aadBs.At aadPtr) ⋆ R) m' →
               Q (1#32, ()) m'))

/-- Unified 4-mode specification for `bssl_aead_chacha_openv` (`e_chacha20poly1305.cc:335-345`):
- `num_iovs ≠ 1 ∨ num_ad ≠ 1` or `iovs[0].len < 16`: returns `0#32` without touching memory;
- partial overlap (`aeadCheckAliasB = false`): returns `0#32` without touching memory;
- valid alias + counter-overflow (`ctLen > aeadMaxPtLen`): zeroizes `out[0..ctLen)`, returns `0#32`;
- disjoint valid open (`region outPtr ctLen`): writes `pt` and returns `1#32` iff Poly1305 tag
  matches, else zeroizes `out[0..ctLen)` (`List.replicate ctLen 0`) and returns `0#32`;
- exact in-place (`outPtr = ctPtr`) valid open: verifies unclobbered tag, writes `pt` (or zeroes
  `ctLen` bytes on auth failure) in `[0..ctLen)` while preserving `[ctLen..ctLen + 16)`.
Stack `cfg[60]` is scrubbed on all paths. -/
def bsslAeadChachaOpenvSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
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
            key.length = 32 ∧ nonce.length = 12 ∧
            (-- Case 1: partial overlap -> fail closed without mutating memory
             (aeadCheckAliasB ctPtr iovLen outPtr maxOutBv = false ∧
               (∃ R1, (IvecMem ad aadPtr aadLen ⋆ R1) m) ∧
               BytesReadable ro m rawCtx key ∧ BytesReadable ro m noncePtr nonce ∧
               Q (0#32, ()) m) ∨
             -- Case 2: valid alias + counter-overflow -> zeroize out[0..ctLen), return 0
             (aeadCheckAliasB ctPtr iovLen outPtr maxOutBv = true ∧
               ChaChaPoly.aeadMaxPtLen < ctLen ∧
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
                 ctLen ≤ ChaChaPoly.aeadMaxPtLen ∧
                 (region outPtr ctLen ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R) m ∧
                 FramePred R (IovecMem iovs outPtr ctPtr iovLen) ∧
                 FramePred R (IvecMem ad aadPtr aadLen) ∧
                 AeadFrameBytesReadable ro m R rawCtx key ∧
                 AeadFrameBytesReadable ro m R noncePtr nonce ∧
                 ∀ m',
                   let op := ChaChaPoly.aead_chacha20_poly1305_open key nonce aadBs
                     (ctTag.take ctLen) (ctTag.drop ctLen)
                   let outBs := match op with | some pt => pt | none => List.replicate ctLen 0
                   (Eq (outBs.At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R) m' →
                   Q (if op.isSome then 1#32 else 0#32, ()) m') ∨
             -- Case 4: exact in-place (outPtr = ctPtr) valid open
             (outPtr = ctPtr ∧
               ∃ (aadBs ctTag : List UInt8) (R : Mem 64 → Prop),
                 aadBs.length = aadLen.toNat ∧ ctTag.length = iovLen.toNat ∧
                 ctLen ≤ ChaChaPoly.aeadMaxPtLen ∧
                 (Eq (ctTag.At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ R) m ∧
                 FramePred R (IovecMem iovs outPtr ctPtr iovLen) ∧
                 FramePred R (IvecMem ad aadPtr aadLen) ∧
                 AeadFrameBytesReadable ro m R rawCtx key ∧
                 AeadFrameBytesReadable ro m R noncePtr nonce ∧
                 ∀ m',
                   let op := ChaChaPoly.aead_chacha20_poly1305_open key nonce aadBs
                     (ctTag.take ctLen) (ctTag.drop ctLen)
                   let prefixBs := match op with | some pt => pt | none => List.replicate ctLen 0
                   (Eq ((prefixBs ++ ctTag.drop ctLen).At outPtr) ⋆
                     Eq (aadBs.At aadPtr) ⋆ R) m' →
                   Q (if op.isSome then 1#32 else 0#32, ()) m'))

/-- Specification of `bssl_evp_aead_chacha20_poly1305()`: returns `.data.rel.ro` address of
`k_aead_chacha20_poly1305`. -/
def bsslEvpAeadChaCha20Poly1305Spec (ro : RoState) : Spec [] [i64] :=
  roSymGetterSpec ro "k_aead_chacha20_poly1305__ro_bytes"

/-! ## 2. Canonical `SpecEntry` Table (`Src/Crypto/Cipher/EChaCha20Poly1305.lean` 1-to-1) -/

/-- Canonical `SpecEntry` table matching all `4` functions in
`Src.Crypto.Cipher.EChaCha20Poly1305` 1-to-1. -/
def specs (ro : RoState) : List SpecEntry :=
  [ ⟨"bssl_aead_chacha_init", [i64, i64, i64, i64], [i32], bsslAeadChachaInitSpec ro, true⟩
  , ⟨"bssl_aead_chacha_sealv", [i64, i64, i64, i64, i64, i64], [i32],
      bsslAeadChachaSealvSpec ro, true⟩
  , ⟨"bssl_aead_chacha_openv", [i64, i64, i64, i64, i64, i64], [i32],
      bsslAeadChachaOpenvSpec ro, true⟩
  , ⟨"bssl_evp_aead_chacha20_poly1305", [], [i64], bsslEvpAeadChaCha20Poly1305Spec ro, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
