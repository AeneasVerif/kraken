/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecordM7b
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecordM7b
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.WnfSyntax
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfSyntax
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Infrastructure for M7-B Zero-Stack `TlsRecordM7b` (`Proofs.Ssl.TlsRecordM7b.Basic`)

FrameCalc V2.9 helpers (`0` `public section`, `<= std3`, `framecalc.check true`):
1. **Kernel-Verified DOIT Safety & 99.5% Stackalloc Reduction:**
   - `tflatStackBytes` / `tflatStackAlignedBytes` summing exact static `stackalloc` bytes
   - `bssl_tls_record_m7b_doit` (`fnIsDoitSafe = true` for both functions)
   - `bssl_tls_record_m7b_stack_verified`: `57` B raw / `80` B 16B-aligned (`<= 160` B) per-function
     QBE IR static `stackalloc` (excluding AEAD callee frames) vs M6's `16,442` / `16,740` B raw
     (`16,480` / `16,752` B aligned).
2. **Uniform Case-4 Exact In-Place `EvpAeadDispatch` Bridges:**
   - `evpAeadDispatch_lookup_inplace_sealv` (Case 4 `outPtr = ptPtr` across all 3 cipher suites)
   - `evpAeadDispatch_lookup_inplace_openv` (Case 4 `outPtr = ctPtr` across all 3 cipher suites).
3. **Shared `SSL_AEAD_CTX` / `CRYPTO_IOVEC` / `CRYPTO_IVEC` & Post-Openv Unpad Helpers:**
   - `m7b_iovec_mem`, `m7b_ivec_mem`, `m7b_actx_key_readable`, `m7b_fixed_nonce_readable`,
     `m7b_unwind4_apply`.
   - `bssl_tls_open_record_m7b_post_openv_wp`: unified direct-to-`out_pt` constant-time reverse
     unpadding & scrub proof shared across BOTH Case A (disjoint `out_pt`) AND Case B (exact
     in-place `out_pt = rec + 5`)!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecordM7b

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecordM7b
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecordM7b
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord
open scoped LeanQbe.T.FC

/-! ## 1. Kernel-Verified DOIT Safety & Static Stackalloc Audit -/

mutual
/-- Total raw static `stackalloc` bytes across all paths in a `TFlat` term. -/
@[expose] public def tflatStackBytes {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k
  | .call _ _ _ k _ | .callTable _ _ _ _ k | .callInd _ _ _ k => tflatStackBytes k
  | .stackalloc size _ _ body k => size + tflatStackBytes body + tflatStackBytes k
  | .jnz _ t e => tflatStackBytes t + tflatStackBytes e
  | .group bodies k => tblocksStackBytes bodies + tflatStackBytes k
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0

@[expose] public def tblocksStackBytes {rs : List Ty} : {sig : List (List Ty)} →
    TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => tflatStackBytes b + tblocksStackBytes bs
end

mutual
/-- Total 16-byte-aligned static `stackalloc` bytes across all paths in a `TFlat` term. -/
@[expose] public def tflatStackAlignedBytes {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k
  | .call _ _ _ k _ | .callTable _ _ _ _ k | .callInd _ _ _ k => tflatStackAlignedBytes k
  | .stackalloc size align _ body k =>
    stackAlignUp size (max align 16) + tflatStackAlignedBytes body + tflatStackAlignedBytes k
  | .jnz _ t e => tflatStackAlignedBytes t + tflatStackAlignedBytes e
  | .group bodies k => tblocksStackAlignedBytes bodies + tflatStackAlignedBytes k
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0

@[expose] public def tblocksStackAlignedBytes {rs : List Ty} : {sig : List (List Ty)} →
    TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => tflatStackAlignedBytes b + tblocksStackAlignedBytes bs
end

/-- Raw static `stackalloc` bytes of a typed LeanQbe `Fn`. -/
@[expose] public def fnStackBytes (fn : Fn) : Nat :=
  tflatStackBytes (toTFlat (fn.body K KL (Tup.levels fn.as 0)) fn.as.length 0)

/-- 16-byte-aligned static `stackalloc` bytes of a typed LeanQbe `Fn`. -/
@[expose] public def fnStackAlignedBytes (fn : Fn) : Nat :=
  tflatStackAlignedBytes (toTFlat (fn.body K KL (Tup.levels fn.as 0)) fn.as.length 0)

/-- Both M7-B zero-stack record functions are 100% DOIT hardware-safe (`fnIsDoitSafe = true`). -/
public theorem bssl_tls_record_m7b_doit :
    bssl_tls_record_m7b_fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

/-- **Kernel-Verified 99.5% Stack-Allocation Reduction:**
- M6 `bssl_tls_seal_record`: `16,442` B raw / `16,480` B aligned
- M7-B `bssl_tls_seal_record_m7b`: `57` B raw / `80` B aligned (`≤ 160` B, **99.5% reduction**)
- M6 `bssl_tls_open_record`: `16,740` B raw / `16,752` B aligned
- M7-B `bssl_tls_open_record_m7b`: `57` B raw / `80` B aligned (`≤ 160` B, **99.5% reduction**). -/
public theorem bssl_tls_record_m7b_stack_verified :
    fnStackBytes bssl_tls_seal_record_m7b = 57 ∧
    fnStackAlignedBytes bssl_tls_seal_record_m7b = 80 ∧
    fnStackAlignedBytes bssl_tls_seal_record_m7b ≤ 160 ∧
    fnStackBytes bssl_tls_open_record_m7b = 57 ∧
    fnStackAlignedBytes bssl_tls_open_record_m7b = 80 ∧
    fnStackAlignedBytes bssl_tls_open_record_m7b ≤ 160 ∧
    fnStackBytes bssl_tls_seal_record = 16442 ∧
    fnStackBytes bssl_tls_open_record = 16740 := by
  decide

/-! ## 2. Uniform Case-4 Exact In-Place `EvpAeadDispatch` Bridges -/

/-- Uniform Case-4 exact in-place (`outPtr = ptPtr`) `EVP_AEAD::sealv` lookup bridge across all
3 verified TLS 1.3 cipher suites (`AES-128-GCM`, `AES-256-GCM`, `ChaCha20-Poly1305`). -/
public theorem evpAeadDispatch_lookup_inplace_sealv {ro : RoState} {Ψ : CodeSpecEnv}
    (hAead : EvpAeadDispatch ro Ψ) (c : Tls13Cipher) :
    ∃ (p : BitVec 64) (v : EVP_AEAD) (R_ro : Mem 64 → Prop),
      ro.addr (evpAeadSym c) = some p ∧ p ≠ 0#64 ∧
      (Eq (v.At p) ⋆ R_ro) ro.mem ∧
      ∀ (rawCtx iovs noncePtr ad bodyPtr ptLen aadPtr aadLen : BitVec 64)
        (key nonce aadBs ptBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
        (Q : Post [i32]) (X : XPost),
        key.length = c.keyLen → nonce.length = 12 →
        aadBs.length = aadLen.toNat → ptBs.length = ptLen.toNat →
        aadBs.length ≤ AesGcm.gcmMaxAadBytes →
        ptBs.length ≤ 16385 →
        (Eq (ptBs.At bodyPtr) ⋆ region (bodyPtr + ptLen) 16 ⋆ Eq (aadBs.At aadPtr) ⋆ R) m →
        FramePred R (IovecMem iovs bodyPtr bodyPtr ptLen) →
        FramePred R (IvecMem ad aadPtr aadLen) →
        AeadFrameBytesReadable ro m R rawCtx key →
        AeadFrameBytesReadable ro m R noncePtr nonce →
        (∀ m', (Eq ((Tls13.tls13AeadSeal c key nonce aadBs ptBs).At bodyPtr) ⋆
            Eq (aadBs.At aadPtr) ⋆ R) m' → Q (1#32, ()) m') →
        Ψ v.sealv [i64, i64, i64, i64, i64, i64] [i32]
          (rawCtx, iovs, 1#64, noncePtr, ad, 1#64, ()) m Q X := by
  cases c with
  | aes128GcmSha256 =>
    obtain ⟨⟨p, v, R_ro, hp, hpNe, hro, _, hSeal, _⟩, _, _⟩ := hAead
    refine ⟨p, v, R_ro, hp, hpNe, hro, ?_⟩
    intro rawCtx iovs noncePtr ad bodyPtr ptLen aadPtr aadLen key nonce aadBs ptBs
      R m Q X hkL hnL haL hpL haMax hpMax hm hIov hAd hKey hNonce hQ
    apply hSeal; dsimp only [bsslAeadAes128SealvSpec, aeadGcmSealvSpec]
    rw [ite_eq_right (by decide)]
    refine ⟨bodyPtr, bodyPtr, ptLen, aadPtr, aadLen, key, nonce, hkL, hnL,
      Or.inr (Or.inr (Or.inr ⟨rfl, aadBs, ptBs, R, haL, hpL, haMax,
        by unfold AesGcm.gcmMaxPtBytes; omega, hm, hIov, hAd, hKey, hNonce, ?_⟩))⟩
    intro m' hm'; apply hQ m'
    have hEq : aesGcmSealBytes false key nonce aadBs ptBs =
        Tls13.tls13AeadSeal .aes128GcmSha256 key nonce aadBs ptBs := by
      simp [aesGcmSealBytes, AesGcm.aes128GcmSealBytes, Tls13.tls13AeadSeal]
    rwa [← hEq]
  | aes256GcmSha384 =>
    obtain ⟨_, ⟨p, v, R_ro, hp, hpNe, hro, _, hSeal, _⟩, _⟩ := hAead
    refine ⟨p, v, R_ro, hp, hpNe, hro, ?_⟩
    intro rawCtx iovs noncePtr ad bodyPtr ptLen aadPtr aadLen key nonce aadBs ptBs
      R m Q X hkL hnL haL hpL haMax hpMax hm hIov hAd hKey hNonce hQ
    apply hSeal; dsimp only [bsslAeadAes256SealvSpec, aeadGcmSealvSpec]
    rw [ite_eq_right (by decide)]
    refine ⟨bodyPtr, bodyPtr, ptLen, aadPtr, aadLen, key, nonce, hkL, hnL,
      Or.inr (Or.inr (Or.inr ⟨rfl, aadBs, ptBs, R, haL, hpL, haMax,
        by unfold AesGcm.gcmMaxPtBytes; omega, hm, hIov, hAd, hKey, hNonce, ?_⟩))⟩
    intro m' hm'; apply hQ m'
    have hEq : aesGcmSealBytes true key nonce aadBs ptBs =
        Tls13.tls13AeadSeal .aes256GcmSha384 key nonce aadBs ptBs := by
      simp [aesGcmSealBytes, AesGcm.aes256GcmSealBytes, Tls13.tls13AeadSeal]
    rwa [← hEq]
  | chacha20Poly1305Sha256 =>
    obtain ⟨_, _, ⟨p, v, R_ro, hp, hpNe, hro, _, hSeal, _⟩⟩ := hAead
    refine ⟨p, v, R_ro, hp, hpNe, hro, ?_⟩
    intro rawCtx iovs noncePtr ad bodyPtr ptLen aadPtr aadLen key nonce aadBs ptBs
      R m Q X hkL hnL haL hpL _ hpMax hm hIov hAd hKey hNonce hQ
    apply hSeal; dsimp only [bsslAeadChachaSealvSpec]
    rw [ite_eq_right (by decide)]
    refine ⟨bodyPtr, bodyPtr, ptLen, aadPtr, aadLen, key, nonce, hkL, hnL,
      Or.inr (Or.inr (Or.inr ⟨rfl, aadBs, ptBs, R, haL, hpL,
        by unfold ChaChaPoly.aeadMaxPtLen; omega, hm, hIov, hAd, hKey, hNonce, ?_⟩))⟩
    intro m' hm'; apply hQ m'
    have hEq : ChaChaPoly.aeadSealCombined key nonce aadBs ptBs =
        Tls13.tls13AeadSeal .chacha20Poly1305Sha256 key nonce aadBs ptBs := by
      simp [ChaChaPoly.aeadSealCombined, Tls13.tls13AeadSeal]
    rwa [← hEq]

/-- Uniform Case-4 exact in-place (`outPtr = ctPtr`) `EVP_AEAD::openv` lookup bridge across all
3 verified TLS 1.3 cipher suites (`AES-128-GCM`, `AES-256-GCM`, `ChaCha20-Poly1305`). -/
public theorem evpAeadDispatch_lookup_inplace_openv {ro : RoState} {Ψ : CodeSpecEnv}
    (hAead : EvpAeadDispatch ro Ψ) (c : Tls13Cipher) :
    ∃ (p : BitVec 64) (v : EVP_AEAD) (R_ro : Mem 64 → Prop),
      ro.addr (evpAeadSym c) = some p ∧ p ≠ 0#64 ∧
      (Eq (v.At p) ⋆ R_ro) ro.mem ∧
      ∀ (rawCtx iovs noncePtr ad ctPtr iovLen aadPtr aadLen : BitVec 64)
        (key nonce aadBs ctTag : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
        (Q : Post [i32]) (X : XPost),
        key.length = c.keyLen → nonce.length = 12 →
        16 ≤ iovLen.toNat →
        aadBs.length = aadLen.toNat → ctTag.length = iovLen.toNat →
        aadBs.length ≤ AesGcm.gcmMaxAadBytes →
        iovLen.toNat - 16 ≤ 16688 →
        (Eq (ctTag.At ctPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ R) m →
        FramePred R (IovecMem iovs ctPtr ctPtr iovLen) →
        FramePred R (IvecMem ad aadPtr aadLen) →
        AeadFrameBytesReadable ro m R rawCtx key →
        AeadFrameBytesReadable ro m R noncePtr nonce →
        (∀ m',
          let op := Tls13.tls13AeadOpen c key nonce aadBs ctTag
          let prefixBs := match op with
            | some pt => pt
            | none => List.replicate (iovLen.toNat - 16) 0
          (Eq ((prefixBs ++ ctTag.drop (iovLen.toNat - 16)).At ctPtr) ⋆
            Eq (aadBs.At aadPtr) ⋆ R) m' →
          Q (if op.isSome then 1#32 else 0#32, ()) m') →
        Ψ v.openv [i64, i64, i64, i64, i64, i64] [i32]
          (rawCtx, iovs, 1#64, noncePtr, ad, 1#64, ()) m Q X := by
  have extractIov : ∀ {iovs ctPtr iovLen aadPtr : BitVec 64} {aadBs ctTag : List UInt8}
      {R : Mem 64 → Prop} {m : Mem 64},
      (Eq (ctTag.At ctPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ R) m →
      FramePred R (IovecMem iovs ctPtr ctPtr iovLen) →
      ∃ R0, (IovecMem iovs ctPtr ctPtr iovLen ⋆ R0) m := by
    intro iovs ctPtr iovLen aadPtr aadBs ctTag R m hm hIov
    rcases sep_iff.mp (by fperm hm :
      (R ⋆ (Eq (ctTag.At ctPtr) ⋆ Eq (aadBs.At aadPtr))) m) with ⟨mr, mrest, hu, hd, hR, hrest⟩
    obtain ⟨R', hI⟩ := hIov mr hR
    have hcomb : ((IovecMem iovs ctPtr ctPtr iovLen ⋆ R') ⋆
        (Eq (ctTag.At ctPtr) ⋆ Eq (aadBs.At aadPtr))) m :=
      sep_iff.mpr ⟨mr, mrest, hu, hd, hI, hrest⟩
    exact ⟨_, by fperm hcomb⟩
  cases c with
  | aes128GcmSha256 =>
    obtain ⟨⟨p, v, R_ro, hp, hpNe, hro, _, _, hOpen⟩, _, _⟩ := hAead
    refine ⟨p, v, R_ro, hp, hpNe, hro, ?_⟩
    intro rawCtx iovs noncePtr ad ctPtr iovLen aadPtr aadLen key nonce aadBs ctTag
      R m Q X hkL hnL hge16 haL hcL haMax hctMax hm hIov hAd hKey hNonce hQ
    apply hOpen; dsimp only [bsslAeadAes128OpenvSpec, aeadGcmOpenvSpec]
    rw [ite_eq_right (by decide)]
    obtain ⟨R0, hmIov0⟩ := extractIov hm hIov
    refine ⟨ctPtr, ctPtr, iovLen, R0, hmIov0, ?_⟩
    rw [ite_eq_right (by omega)]
    refine ⟨aadPtr, aadLen, key, nonce, hkL, hnL,
      Or.inr (Or.inr (Or.inr ⟨rfl, aadBs, ctTag, R, haL, hcL, haMax,
        by unfold AesGcm.gcmMaxPtBytes; omega, hm, hIov, hAd, hKey, hNonce, ?_⟩))⟩
    intro m' hm'
    have hOpEq : aesGcmOpenBytes false key nonce aadBs (ctTag.take (iovLen.toNat - 16))
          (ctTag.drop (iovLen.toNat - 16)) =
        Tls13.tls13AeadOpen .aes128GcmSha256 key nonce aadBs ctTag := by
      simp [aesGcmOpenBytes, Tls13.tls13AeadOpen, hcL, show ¬ (iovLen.toNat < 16) by omega]
    rw [hOpEq] at hm' ⊢; exact hQ m' hm'
  | aes256GcmSha384 =>
    obtain ⟨_, ⟨p, v, R_ro, hp, hpNe, hro, _, _, hOpen⟩, _⟩ := hAead
    refine ⟨p, v, R_ro, hp, hpNe, hro, ?_⟩
    intro rawCtx iovs noncePtr ad ctPtr iovLen aadPtr aadLen key nonce aadBs ctTag
      R m Q X hkL hnL hge16 haL hcL haMax hctMax hm hIov hAd hKey hNonce hQ
    apply hOpen; dsimp only [bsslAeadAes256OpenvSpec, aeadGcmOpenvSpec]
    rw [ite_eq_right (by decide)]
    obtain ⟨R0, hmIov0⟩ := extractIov hm hIov
    refine ⟨ctPtr, ctPtr, iovLen, R0, hmIov0, ?_⟩
    rw [ite_eq_right (by omega)]
    refine ⟨aadPtr, aadLen, key, nonce, hkL, hnL,
      Or.inr (Or.inr (Or.inr ⟨rfl, aadBs, ctTag, R, haL, hcL, haMax,
        by unfold AesGcm.gcmMaxPtBytes; omega, hm, hIov, hAd, hKey, hNonce, ?_⟩))⟩
    intro m' hm'
    have hOpEq : aesGcmOpenBytes true key nonce aadBs (ctTag.take (iovLen.toNat - 16))
          (ctTag.drop (iovLen.toNat - 16)) =
        Tls13.tls13AeadOpen .aes256GcmSha384 key nonce aadBs ctTag := by
      simp [aesGcmOpenBytes, Tls13.tls13AeadOpen, hcL, show ¬ (iovLen.toNat < 16) by omega]
    rw [hOpEq] at hm' ⊢; exact hQ m' hm'
  | chacha20Poly1305Sha256 =>
    obtain ⟨_, _, ⟨p, v, R_ro, hp, hpNe, hro, _, _, hOpen⟩⟩ := hAead
    refine ⟨p, v, R_ro, hp, hpNe, hro, ?_⟩
    intro rawCtx iovs noncePtr ad ctPtr iovLen aadPtr aadLen key nonce aadBs ctTag
      R m Q X hkL hnL hge16 haL hcL _ hctMax hm hIov hAd hKey hNonce hQ
    apply hOpen; dsimp only [bsslAeadChachaOpenvSpec]
    rw [ite_eq_right (by decide)]
    obtain ⟨R0, hmIov0⟩ := extractIov hm hIov
    refine ⟨ctPtr, ctPtr, iovLen, R0, hmIov0, ?_⟩
    rw [ite_eq_right (by omega)]
    refine ⟨aadPtr, aadLen, key, nonce, hkL, hnL,
      Or.inr (Or.inr (Or.inr ⟨rfl, aadBs, ctTag, R, haL, hcL,
        by unfold ChaChaPoly.aeadMaxPtLen; omega, hm, hIov, hAd, hKey, hNonce, ?_⟩))⟩
    intro m' hm'
    have hOpEq : ChaChaPoly.aead_chacha20_poly1305_open key nonce aadBs
          (ctTag.take (iovLen.toNat - 16)) (ctTag.drop (iovLen.toNat - 16)) =
        Tls13.tls13AeadOpen .chacha20Poly1305Sha256 key nonce aadBs ctTag := by
      simp [Tls13.tls13AeadOpen, hcL, show ¬ (iovLen.toNat < 16) by omega]
    rw [hOpEq] at hm' ⊢; exact hQ m' hm'

/-! ## 3. Shared `SSL_AEAD_CTX`, `CRYPTO_IOVEC`, `CRYPTO_IVEC`, & 4-Slot Unwind Helpers -/

public theorem m7b_iovec_mem {iov : CRYPTO_IOVEC} {p : BitVec 64} :
    Eq (iov.At p) = IovecMem p iov.out iov.in iov.len := by
  have hlen := CRYPTO_IOVEC.toBytes_length iov
  have hsp : iov.toBytes = iov.toBytes.take 8 ++ (iov.toBytes.drop 8).take 8 ++
      iov.toBytes.drop 16 := by
    have h1 := (List.take_append_drop 8 iov.toBytes).symm
    have h2 : iov.toBytes.drop 8 = (iov.toBytes.drop 8).take 8 ++ iov.toBytes.drop 16 := by
      simpa [List.drop_drop] using (List.take_append_drop 8 (iov.toBytes.drop 8)).symm
    rw [h2] at h1; simpa [List.append_assoc] using h1
  have h3 : iov.toBytes.drop 16 = (iov.toBytes.drop 16).take 8 :=
    (List.take_of_length_le (by simp [List.length_drop, hlen])).symm
  rw [h3, CRYPTO_IOVEC.slice_out, CRYPTO_IOVEC.slice_in, CRYPTO_IOVEC.slice_len] at hsp
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
  change Eq (iov.toBytes.At p) = _; conv => lhs; rw [hsp]
  rw [Mem.At_append_sep _ _ p (by simp [List.length_append, h8]),
    Mem.At_append_sep _ _ p (by simp [h8])]
  simp only [List.length_append, h8]; rfl

public theorem m7b_ivec_mem {ad : CRYPTO_IVEC} {p : BitVec 64} :
    Eq (ad.At p) = IvecMem p ad.in ad.len := by
  have hlen := CRYPTO_IVEC.toBytes_length ad
  have hsp : ad.toBytes = ad.toBytes.take 8 ++ ad.toBytes.drop 8 :=
    (List.take_append_drop 8 ad.toBytes).symm
  have h2 : ad.toBytes.drop 8 = (ad.toBytes.drop 8).take 8 :=
    (List.take_of_length_le (by simp [List.length_drop, hlen])).symm
  rw [h2, CRYPTO_IVEC.slice_in, CRYPTO_IVEC.slice_len] at hsp
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
  change Eq (ad.toBytes.At p) = _; conv => lhs; rw [hsp]
  rw [Mem.At_append_sep _ _ p (by simp [h8]), h8]; rfl

public theorem m7b_actx_key_readable {ro : RoState} {actx : SSL_AEAD_CTX} {actxPtr : BitVec 64}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} {seq : UInt64}
    (hInv : SslAeadCtxInv ro actx c keys seq) :
    ∀ {F : Mem 64 → Prop} {mr : Mem 64}, (Eq (actx.At actxPtr) ⋆ F) mr →
      ∃ R', (Eq (keys.key.At (actxPtr + 24#64)) ⋆ R') mr := by
  intro F mr hmr
  rcases hInv with ⟨hkL, _, _, _, _, _, _, _, _, _, _, _, hStEq, _⟩
  have hkLe : keys.key.length ≤ 32 := by rw [hkL]; cases c <;> decide
  rw [ssl_aead_ctx_split_state actx actxPtr, hStEq] at hmr
  have hkeySp : bytes (actxPtr + 24#64) (aeadStateBytes keys.key) =
      (Eq (keys.key.At (actxPtr + 24#64)) ⋆
        Eq ((List.replicate (32 - keys.key.length) 0 ++
          Int.toBytes 8 (BitVec.ofNat 64 keys.key.length).toInt ++
          Int.toBytes 8 (16#64 : BitVec 64).toInt ++ List.replicate 512 0).At
          (actxPtr + 24#64 + BitVec.ofNat 64 keys.key.length))) := by
    have hEq : aeadStateBytes keys.key = keys.key ++ (List.replicate (32 - keys.key.length) 0 ++
        Int.toBytes 8 (BitVec.ofNat 64 keys.key.length).toInt ++
        Int.toBytes 8 (16#64 : BitVec 64).toInt ++ List.replicate 512 0) := by
      dsimp only [aeadStateBytes]; simp only [List.append_assoc]
    dsimp only [bytes]; rw [hEq]
    exact Mem.At_append_sep _ _ (actxPtr + 24#64)
      (by simp only [List.length_append, List.length_replicate, Int.toBytes_length]; omega)
  rw [hkeySp] at hmr; exact ⟨_, by fperm hmr⟩

public theorem m7b_fixed_nonce_readable {actx : SSL_AEAD_CTX} {actxPtr : BitVec 64}
    {iv : List UInt8} (hFixed : c0ArrToByteList actx.fixed_nonce = iv) :
    ∀ {F : Mem 64 → Prop} {mr : Mem 64}, (Eq (actx.At actxPtr) ⋆ F) mr →
      ∃ R', (Eq (iv.At (actxPtr + 592#64)) ⋆ R') mr := by
  intro F mr hmr
  have hsp := sep_slice_focus actxPtr actx.toBytes 608 592 12 F mr
    (SSL_AEAD_CTX.toBytes_length actx) (by decide) (by decide) hmr
  rw [SSL_AEAD_CTX.slice_fixed_nonce,
    show c0ArrToBytes (c0ScalarToBytes 1 8) actx.fixed_nonce = iv from hFixed] at hsp
  exact ⟨_, by fperm hsp⟩

/-- Unwind the 4 tiny stack allocations (`hdr[5]`, `nonce[12]`, `iov[24]`, `ad[16]` = `57` B total)
of both `bssl_tls_seal_record_m7b` and `bssl_tls_open_record_m7b`. -/
public theorem m7b_unwind4_apply {hdrPtr noncePtr iovPtr adPtr : BitVec 64}
    {P : Mem 64 → Prop} {m : Mem 64} {G : Prop}
    (hstep : ∀ mA mI mN mH,
      (Eq mA ⋆ region adPtr 16) m → (Eq mI ⋆ region iovPtr 24) mA →
      (Eq mN ⋆ region noncePtr 12) mI → (Eq mH ⋆ region hdrPtr 5) mN → P mH → G)
    (hmEnd : (P ⋆ region hdrPtr 5 ⋆ region noncePtr 12 ⋆
      region iovPtr 24 ⋆ region adPtr 16) m) : G := by
  obtain ⟨mA, hmA, hPA⟩ := unwind_stack
    (P := P ⋆ region hdrPtr 5 ⋆ region noncePtr 12 ⋆ region iovPtr 24) (by fperm hmEnd)
  obtain ⟨mI, hmI, hPI⟩ := unwind_stack
    (P := P ⋆ region hdrPtr 5 ⋆ region noncePtr 12) hPA
  obtain ⟨mN, hmN, hPN⟩ := unwind_stack (P := P ⋆ region hdrPtr 5) hPI
  obtain ⟨mH, hmH, hPH⟩ := unwind_stack (P := P) hPN
  exact hstep mA mI mN mH hmA hmI hmN hmH hPH

/-! ## 4. Direct-to-`out_pt` Post-Openv Unpad & Scrub Helper (Case A & Case B Unified) -/

@[expose] public def m7bOpenWipeErrExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (outPtPtr innerLenBv : V i64) (doneAd : L [i64]) (alert : BitVec 32) : Expr V L rs :=
  .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
    (.var outPtPtr, .var innerLenBv, ()) fun _ =>
  .let_ { sig := [i32], code := .zext 32 64, args := (.imm alert, ()) } fun p3 =>
  .let_ { sig := [i64], code := .neg i64, args := (.var p3.1, ()) } fun p4 =>
  .jump doneAd (.var p4.1, ())

@[expose] public def m7bOpenPostUnpadExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (actxPtr outPtPtr outCapPtr outTypePtr innerLenBv foundIdx : V i64)
    (foundType : V i8) (doneAd : L [i64]) : Expr V L rs :=
  .group (sig := [[]])
    (fun _ => .cons (fun _ => m7bOpenWipeErrExpr outPtPtr innerLenBv doneAd 10) .nil)
    fun Js =>
    .let_ { sig := [i8], code := .zext 8 32, args := (.var foundType, ()) } fun p82 =>
    .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool rfl, args := (.var p82.1, .imm 20, ()) }
      fun p83 =>
    .jnz (.var p83.1) (.jump Js.1 ())
      (.group (sig := [[]])
        (fun _ => .cons (fun _ =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var outPtPtr, .var foundIdx, ()) } fun pDst =>
          .let_ { sig := [i64, i64], code := .sub i64,
                  args := (.var innerLenBv, .var foundIdx, ()) } fun pRem =>
          .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
            (.var pDst.1, .var pRem.1, ()) fun _ =>
          .let_ { sig := [i64, i64], code := .add i64, args := (.var actxPtr, .imm 8, ()) }
            fun p89 =>
          .load i64 (.var p89.1) fun ldSeq =>
          .let_ { sig := [i64, i64], code := .add i64, args := (.var ldSeq, .imm 1, ()) }
            fun p90 =>
          .let_ { sig := [i64, i64], code := .add i64, args := (.var actxPtr, .imm 8, ()) }
            fun p91 =>
          .store (.var p90.1) (.var p91.1)
            (.store (.var foundIdx) (.var outCapPtr)
              (.store (.var foundType) (.var outTypePtr)
                (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 1, ()) } fun pRet =>
                 .jump doneAd (.var pRet.1, ()))))) .nil)
        fun Js1 =>
        .group (sig := [[]])
          (fun _ => .cons (fun _ =>
            .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool rfl,
                    args := (.var foundIdx, .imm 0, ()) } fun p0 =>
            .jnz (.var p0.1) (.jump Js.1 ()) (.jump Js1.1 ())) .nil)
          fun Js2 =>
          .let_ { sig := [i8], code := .zext 8 32, args := (.var foundType, ()) } fun p1 =>
          .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool rfl,
                  args := (.var p1.1, .imm 21, ()) } fun p2 =>
          .jnz (.var p2.1) (.jump Js2.1 ())
            (.let_ { sig := [i8], code := .zext 8 32, args := (.var foundType, ()) } fun p3 =>
             .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool rfl,
                     args := (.var p3.1, .imm 22, ()) } fun p4 =>
             .jnz (.var p4.1) (.jump Js2.1 ()) (.jump Js1.1 ())))

@[expose] public def m7bOpenPostOpenvExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (actxPtr outPtPtr outCapPtr outTypePtr hdrPtr innerLenBv : V i64)
    (rc : V i32) (doneAd : L [i64]) : Expr V L rs :=
  .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool rfl, args := (.var rc, .imm 0, ()) }
    fun p71 =>
  .jnz (.var p71.1) (m7bOpenWipeErrExpr outPtPtr innerLenBv doneAd 20)
    (.let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool rfl,
             args := (.var innerLenBv, .imm 16385, ()) } fun p72 =>
     .jnz (.var p72.1) (m7bOpenWipeErrExpr outPtPtr innerLenBv doneAd 22)
       (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 0, ()) } fun p73 =>
        .let_ { sig := [i64, i64], code := .add i64, args := (.var hdrPtr, .var p73.1, ()) }
          fun p74 =>
        .load i8 (.var p74.1) fun ld =>
        .let_ { sig := [i8], code := .zext 8 32, args := (.var ld, ()) } fun p75 =>
        .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool rfl,
                args := (.var p75.1, .imm 23, ()) } fun p76 =>
        .jnz (.var p76.1) (m7bOpenWipeErrExpr outPtPtr innerLenBv doneAd 50)
          (bsslUnpadRevLoopExpr outPtPtr innerLenBv fun found foundIdx foundType =>
            .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool rfl,
                    args := (.var found, .imm 0, ()) } fun p81 =>
            .jnz (.var p81.1) (m7bOpenWipeErrExpr outPtPtr innerLenBv doneAd 51)
              (m7bOpenPostUnpadExpr actxPtr outPtPtr outCapPtr outTypePtr innerLenBv
                foundIdx foundType doneAd))))

private theorem m7b_zext8_32_eq_iff (b : BitVec 8) (k : UInt8) :
    (BitVec.setWidth 32 b = BitVec.ofNat 32 k.toNat) ↔ (UInt8.ofBitVec b = k) := by
  constructor
  · intro h; have ht := congrArg BitVec.toNat h
    rw [bv_zext_toNat (by decide), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := k.toBitVec.isLt; dsimp only [UInt8.toNat] at *; omega)] at ht
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ht)
  · intro h; subst h; apply BitVec.eq_of_toNat_eq
    rw [bv_zext_toNat (by decide), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := b.isLt; dsimp only [UInt8.toNat]; omega)]; rfl

private theorem m7b_open_wipe_err_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q_ad : Post [i64]} {X_ad : XPost} {doneAd : Cont [i64]}
    {actxPtr outPtPtr outCapPtr outTypePtr hdrPtr noncePtr iovPtr adPtr : BitVec 64}
    {actx : SSL_AEAD_CTX} {outCap : BitVec 64} {innerLen : Nat}
    {outBs hdrBs : List UInt8} {R_post : Mem 64 → Prop} {m : Mem 64} {alert : BitVec 32}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hinLe : innerLen ≤ 16688) (houtL : outBs.length = innerLen) (hhdrL : hdrBs.length = 5)
    (hm : (bytes outPtPtr outBs ⋆ Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆
      region outTypePtr 1 ⋆ bytes hdrPtr hdrBs ⋆ R_post ⋆
      region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16) m)
    (hdone : ∀ mOut, (Eq (actx.At actxPtr) ⋆ Eq ((List.replicate innerLen 0).At outPtPtr) ⋆
      cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆ R_post ⋆
      region hdrPtr 5 ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16) mOut →
      doneAd (-BitVec.setWidth 64 alert, ()) mOut) :
    wpRoInd ro Γ Ψ Q_ad X_ad
      (m7bOpenWipeErrExpr outPtPtr (BitVec.ofNat 64 innerLen) doneAd alert) m := by
  dsimp only [m7bOpenWipeErrExpr]
  have hlenBv : (BitVec.ofNat 64 innerLen).toNat = innerLen := by wnf; omega
  have hmReg : (region outPtPtr innerLen ⋆
      (Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆
        bytes hdrPtr hdrBs ⋆ R_post ⋆
        region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16)) m :=
    sep_mono (fun _ (hx : bytes outPtPtr outBs _) => ⟨outBs, houtL, Eq.symm hx⟩) (by fperm hm)
  refine FC.Head.head_wpRoInd_call (vs := (outPtPtr, BitVec.ofNat 64 innerLen, ())) rfl
    (hMemzero (outPtPtr, BitVec.ofNat 64 innerLen, ()) m _ _
      ⟨_, by rw [hlenBv]; exact hmReg, fun m' hm' => ?_⟩)
  refine FC.Head.head_wpRoInd_let_of (fun _ h => h) ?_
  refine FC.Head.head_wpRoInd_let_of (fun _ h => h) ?_
  rw [hlenBv] at hm'
  exact hdone m' (by
    have h1 : (bytes hdrPtr hdrBs ⋆ (Eq (actx.At actxPtr) ⋆
        Eq ((List.replicate innerLen 0).At outPtPtr) ⋆ cell64 outCapPtr outCap ⋆
        region outTypePtr 1 ⋆ R_post ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆
        region adPtr 16)) m' := by fperm hm'
    have h2 : (region hdrPtr 5 ⋆ (Eq (actx.At actxPtr) ⋆
        Eq ((List.replicate innerLen 0).At outPtPtr) ⋆ cell64 outCapPtr outCap ⋆
        region outTypePtr 1 ⋆ R_post ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆
        region adPtr 16)) m' :=
      sep_mono (fun _ (hx : bytes hdrPtr hdrBs _) => ⟨hdrBs, hhdrL, Eq.symm hx⟩) h1
    fperm h2)

/-- Unified direct-to-`out_pt` post-unpad WP helper for `bssl_tls_open_record_m7b` supporting
BOTH disjoint `out_pt` (Case A) and exact in-place `out_pt = rec + 5` (Case B). -/
public theorem bssl_tls_open_record_m7b_post_unpad_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q_ad : Post [i64]} {X_ad : XPost} {doneAd : Cont [i64]}
    {actxPtr outPtPtr outCapPtr outTypePtr hdrPtr noncePtr iovPtr adPtr : BitVec 64}
    {actx : SSL_AEAD_CTX} {outCap : BitVec 64} {outBs hdrBs : List UInt8}
    {foundIdx : BitVec 64} {foundType : BitVec 8}
    {innerLen : Nat} {R_post : Mem 64 → Prop} {m10 : Mem 64}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hinLe : innerLen ≤ 16688) (houtBsL : outBs.length = innerLen) (hhdrL : hdrBs.length = 5)
    (hIdxLt : foundIdx.toNat < innerLen)
    (hm10 : (bytes outPtPtr outBs ⋆ Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆
      region outTypePtr 1 ⋆ bytes hdrPtr hdrBs ⋆ R_post ⋆
      region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16) m10)
    (hOutcome :
      let content := outBs.take foundIdx.toNat
      let ctype := UInt8.ofBitVec foundType
      match (if ctype == ssl3RtChangeCipherSpec then RecordOpenResult.err sslAdUnexpectedMessage
             else if (ctype == ssl3RtAlert || ctype == ssl3RtHandshake) && content.isEmpty
               then .err sslAdUnexpectedMessage
             else .ok content ctype) with
      | .err alert =>
        ∀ mOut, (Eq (actx.At actxPtr) ⋆ Eq ((List.replicate innerLen 0).At outPtPtr) ⋆
          cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆ R_post ⋆
          region hdrPtr 5 ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16) mOut →
          doneAd (-BitVec.setWidth 64 (BitVec.ofNat 32 alert.toNat), ()) mOut
      | .ok content ctype =>
        ∀ mOut,
          (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆
            Eq ((content ++ List.replicate (innerLen - content.length) 0).At outPtPtr) ⋆
            cell64 outCapPtr (BitVec.ofNat 64 content.length) ⋆
            cell (t := i8) outTypePtr ctype.toBitVec ⋆ R_post ⋆
            region hdrPtr 5 ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16) mOut →
          doneAd (1#64, ()) mOut) :
    wpRoInd ro Γ Ψ Q_ad X_ad
      (m7bOpenPostUnpadExpr actxPtr outPtPtr outCapPtr outTypePtr
        (BitVec.ofNat 64 innerLen) foundIdx foundType doneAd) m10 := by
  dsimp only [m7bOpenPostUnpadExpr]
  let content := outBs.take foundIdx.toNat; let ctype := UInt8.ofBitVec foundType
  let innerLenBv : BitVec 64 := BitVec.ofNat 64 innerLen
  have hinBvNat : innerLenBv.toNat = innerLen := by dsimp only [innerLenBv]; wnf; omega
  have hcontL : content.length = foundIdx.toNat := List.length_take_of_le (by omega)
  refine FC.Head.wpRoInd_join_group (ts := []) (fun () ml => m10 = ml ∧
      (ctype = ssl3RtChangeCipherSpec ∨
       ((ctype = ssl3RtAlert ∨ ctype = ssl3RtHandshake) ∧ foundIdx = 0#64))) ?_ ?_
  · rintro _ ⟨⟩ ml ⟨rfl, herr10⟩
    have h10 : (if ctype == ssl3RtChangeCipherSpec then
        RecordOpenResult.err sslAdUnexpectedMessage
      else if (ctype == ssl3RtAlert || ctype == ssl3RtHandshake) &&
          content.isEmpty then .err sslAdUnexpectedMessage
      else .ok content ctype) = .err sslAdUnexpectedMessage := by
      rcases herr10 with h20 | ⟨hct, hidx0⟩
      · simp [h20]
      · have hnil : content = [] := List.eq_nil_of_length_eq_zero (by rw [hcontL, hidx0]; rfl)
        have hemp : content.isEmpty = true := by rw [hnil]; rfl
        rcases hct with h21 | h22
        · simp [h21, ssl3RtChangeCipherSpec, ssl3RtAlert, hemp]
        · simp [h22, ssl3RtChangeCipherSpec, ssl3RtHandshake, hemp]
    dsimp only at hOutcome; rw [h10] at hOutcome
    exact m7b_open_wipe_err_wp (alert := 10#32) hMemzero hinLe houtBsL hhdrL hm10 hOutcome
  intro J_err10 hJ_err10
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_))
  · intro h20; exact hJ_err10 () m10 ⟨rfl, Or.inl ((m7b_zext8_32_eq_iff foundType
      ssl3RtChangeCipherSpec).mp (eq_of_cmp_eq_true h20))⟩
  intro hne20
  have hne20' : ctype ≠ ssl3RtChangeCipherSpec := fun heq =>
    ne_of_cmp_eq_false hne20 ((m7b_zext8_32_eq_iff foundType ssl3RtChangeCipherSpec).mpr heq)
  refine FC.Head.wpRoInd_join_group (ts := []) (fun () ml => m10 = ml ∧
      ¬ ((ctype = ssl3RtAlert ∨ ctype = ssl3RtHandshake) ∧ foundIdx = 0#64)) ?_ ?_
  · rintro _ ⟨⟩ ml ⟨rfl, hokCond⟩
    have hOkRes : (if ctype == ssl3RtChangeCipherSpec then
        RecordOpenResult.err sslAdUnexpectedMessage
      else if (ctype == ssl3RtAlert || ctype == ssl3RtHandshake) &&
          content.isEmpty then .err sslAdUnexpectedMessage
      else .ok content ctype) = .ok content ctype := by
      have hb20 : (ctype == ssl3RtChangeCipherSpec) = false := beq_false_of_ne hne20'
      have hnonEmpty : (ctype = ssl3RtAlert ∨ ctype = ssl3RtHandshake) →
          content.isEmpty = false := fun h => by
        have hne0 : foundIdx ≠ 0#64 := fun h0 => hokCond ⟨h, h0⟩
        have hpos : 0 < content.length := by
          rw [hcontL]; exact Nat.pos_of_ne_zero fun hz =>
            hne0 (BitVec.eq_of_toNat_eq (by simpa using hz))
        cases hce : content with
        | nil => exact absurd (hce ▸ hpos) (by decide)
        | cons _ _ => rfl
      have hbEm : ((ctype == ssl3RtAlert || ctype == ssl3RtHandshake) &&
          content.isEmpty) = false := by
        cases h1 : (ctype == ssl3RtAlert) <;> cases h2 : (ctype == ssl3RtHandshake)
        · rfl
        · rw [hnonEmpty (Or.inr (eq_of_beq h2))]; rfl
        · rw [hnonEmpty (Or.inl (eq_of_beq h1))]; rfl
        · rw [hnonEmpty (Or.inl (eq_of_beq h1))]; rfl
      simp only [hb20, hbEm, Bool.false_eq_true, ↓reduceIte]
    dsimp only at hOutcome; rw [hOkRes] at hOutcome
    refine FC.Head.head_wpRoInd_let_of (fun _ h => h) ?_
    refine FC.Head.head_wpRoInd_let_of (fun _ h => h) ?_
    have hremBv : (innerLenBv - foundIdx).toNat = innerLen - foundIdx.toNat := by
      dsimp only [innerLenBv]; wnf; omega
    have hSpOut := bytes_append_eq outPtPtr content (outBs.drop foundIdx.toNat)
      (by rw [hcontL, List.length_drop, houtBsL]; omega)
    rw [hcontL, List.take_append_drop, show BitVec.ofNat 64 foundIdx.toNat = foundIdx by simp]
      at hSpOut
    have hm10Sp : (region (outPtPtr + foundIdx) (innerLen - foundIdx.toNat) ⋆
        (bytes outPtPtr content ⋆ Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆
          region outTypePtr 1 ⋆ bytes hdrPtr hdrBs ⋆ R_post ⋆
          region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16)) m10 := by
      rw [← hSpOut] at hm10
      have h1 : (bytes (outPtPtr + foundIdx) (outBs.drop foundIdx.toNat) ⋆
          (bytes outPtPtr content ⋆ Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆
            region outTypePtr 1 ⋆ bytes hdrPtr hdrBs ⋆ R_post ⋆
            region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16)) m10 := by fperm hm10
      exact sep_mono (fun _ (hx : _ = _) =>
        ⟨outBs.drop foundIdx.toNat, by rw [List.length_drop, houtBsL], Eq.symm hx⟩) h1
    refine FC.Head.head_wpRoInd_call (vs := (outPtPtr + foundIdx, innerLenBv - foundIdx, ())) rfl
      (hMemzero (outPtPtr + foundIdx, innerLenBv - foundIdx, ()) m10 _ _
        ⟨_, by rw [hremBv]; exact hm10Sp, fun mZ hmZ => ?_⟩)
    rw [hremBv] at hmZ
    have hOutComb := bytes_append_eq outPtPtr content
      (List.replicate (innerLen - foundIdx.toNat) 0)
      (by rw [hcontL, List.length_replicate]; omega)
    rw [hcontL, show BitVec.ofNat 64 foundIdx.toNat = foundIdx by simp] at hOutComb
    have hmZComb : (Eq ((content ++ List.replicate (innerLen - content.length) 0).At outPtPtr) ⋆
        Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆
        region hdrPtr 5 ⋆ R_post ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆
        region adPtr 16) mZ := by
      rw [hcontL]
      have h1 : (bytes hdrPtr hdrBs ⋆
          (bytes outPtPtr (content ++ List.replicate (innerLen - foundIdx.toNat) 0) ⋆
            Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆
            R_post ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16)) mZ := by
        rw [← hOutComb]; dsimp only [bytes] at hmZ ⊢; fperm hmZ
      have h2 : (region hdrPtr 5 ⋆
          (bytes outPtPtr (content ++ List.replicate (innerLen - foundIdx.toNat) 0) ⋆
            Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆
            R_post ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16)) mZ :=
        sep_mono (fun _ (hx : bytes hdrPtr hdrBs _) => ⟨hdrBs, hhdrL, Eq.symm hx⟩) h1
      dsimp only [bytes] at h2; fperm h2
    obtain ⟨otBs, hotL, hmZ1⟩ : ∃ otBs : List UInt8, otBs.length = 1 ∧
        (Eq (otBs.At outTypePtr) ⋆ Eq (actx.At actxPtr) ⋆
          Eq ((content ++ List.replicate (innerLen - content.length) 0).At outPtPtr) ⋆
          cell64 outCapPtr outCap ⋆ R_post ⋆
          region hdrPtr 5 ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16) mZ := by
      rcases sep_iff.mp (by fperm hmZComb : (region outTypePtr 1 ⋆ _) mZ) with
        ⟨_, m2, hu, hd, ⟨bs, hl, rfl⟩, h2⟩
      have h := sep_iff.mpr ⟨bs.At outTypePtr, m2, hu, hd, rfl, h2⟩
      exact ⟨bs, hl, by fperm h⟩
    let oldType : BitVec 8 := BitVec.ofInt 8 (Int.ofBytes otBs)
    have hotCell : Eq (otBs.At outTypePtr) = cell (t := i8) outTypePtr oldType := by
      rw [FC.cell_i8_eq_bytes]
      change Eq (otBs.At outTypePtr) = Eq ((Int.toBytes 1 oldType.toInt).At outTypePtr)
      rw [FC.toBytes_ofInt_ofBytes 8 1 rfl hotL]
    have hmZTop : (Eq (actx.At actxPtr) ⋆
        Eq ((content ++ List.replicate (innerLen - content.length) 0).At outPtPtr) ⋆
        cell64 outCapPtr outCap ⋆ cell (t := i8) outTypePtr oldType ⋆
        (R_post ⋆ region hdrPtr 5 ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆
          region adPtr 16)) mZ := by
      rw [hotCell] at hmZ1; fperm hmZ1
    clear hmZ hmZComb hmZ1
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i hmFin
        have hIdxEq : BitVec.ofNat 64 content.length = foundIdx := by rw [hcontL]; simp
        rw [hIdxEq]; fperm hmFin
  intro J_ok hJ_ok
  refine FC.Head.wpRoInd_join_group (ts := [])
    (fun () ml => m10 = ml ∧ (ctype = ssl3RtAlert ∨ ctype = ssl3RtHandshake)) ?_ ?_
  · rintro _ ⟨⟩ ml ⟨rfl, hAH⟩
    exact FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
      (fun h0 => hJ_err10 () m10 ⟨rfl, Or.inr ⟨hAH, eq_of_cmp_eq_true h0⟩⟩)
      (fun hne0 => hJ_ok () m10 ⟨rfl, fun h => ne_of_cmp_eq_false hne0 h.2⟩))
  intro J_chk0 hJ_chk0
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_))
  · intro h21
    exact hJ_chk0 () m10 ⟨rfl, Or.inl ((m7b_zext8_32_eq_iff foundType ssl3RtAlert).mp
      (eq_of_cmp_eq_true h21))⟩
  intro hne21
  have hne21' : ctype ≠ ssl3RtAlert := fun heq =>
    ne_of_cmp_eq_false hne21 ((m7b_zext8_32_eq_iff foundType ssl3RtAlert).mpr heq)
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_))
  · intro h22; exact hJ_chk0 () m10 ⟨rfl, Or.inr ((m7b_zext8_32_eq_iff foundType
      ssl3RtHandshake).mp (eq_of_cmp_eq_true h22))⟩
  intro hne22
  have hne22' : ctype ≠ ssl3RtHandshake := fun heq =>
    ne_of_cmp_eq_false hne22 ((m7b_zext8_32_eq_iff foundType ssl3RtHandshake).mpr heq)
  exact hJ_ok () m10 ⟨rfl, fun h => by rcases h.1 with h1 | h2; exact hne21' h1; exact hne22' h2⟩

/-- Unified post-`openv` WP helper for `bssl_tls_open_record_m7b` across BOTH Case A (disjoint
`out_pt`) and Case B (exact in-place `out_pt = rec + 5`). -/
public theorem bssl_tls_open_record_m7b_post_openv_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    {Q_ad : Post [i64]} {X_ad : XPost} {doneAd : Cont [i64]}
    {actxPtr outPtPtr outCapPtr outTypePtr hdrPtr noncePtr iovPtr adPtr : BitVec 64}
    {actx : SSL_AEAD_CTX} {outCap : BitVec 64} {b0 b3 b4 : UInt8} {rest outBs : List UInt8}
    {rc : BitVec 32} {R_post : Mem 64 → Prop} {m10 : Mem 64}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hrestL : rest.length = b3.toNat * 256 + b4.toNat)
    (h16 : 16 ≤ b3.toNat * 256 + b4.toNat) (hmax : b3.toNat * 256 + b4.toNat ≤ 16704)
    (hseqNe : actx.seq ≠ 0xffffffffffffffff#64)
    (houtBsL : outBs.length = b3.toNat * 256 + b4.toNat - 16)
    (hOpenRes :
      let nonceBs := Tls13.tls13RecordNonce keys.iv (UInt64.ofBitVec actx.seq)
      (rc = 0#32 ∧ Tls13.tls13AeadOpen c keys.key nonceBs [b0, 0x03, 0x03, b3, b4] rest = none) ∨
      (rc = 1#32 ∧
        Tls13.tls13AeadOpen c keys.key nonceBs [b0, 0x03, 0x03, b3, b4] rest = some outBs))
    (hm10 : (bytes outPtPtr outBs ⋆ Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆
      region outTypePtr 1 ⋆ bytes hdrPtr [b0, 0x03, 0x03, b3, b4] ⋆ R_post ⋆
      region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16) m10)
    (hOutcome :
      let innerLen := b3.toNat * 256 + b4.toNat - 16
      match bsslOpenOutcome c keys (UInt64.ofBitVec actx.seq)
          (b0 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) with
      | .err alert =>
        ∀ mOut, (Eq (actx.At actxPtr) ⋆ Eq ((List.replicate innerLen 0).At outPtPtr) ⋆
          cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆ R_post ⋆
          region hdrPtr 5 ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16) mOut →
          doneAd (-BitVec.setWidth 64 (BitVec.ofNat 32 alert.toNat), ()) mOut
      | .ok content ctype =>
        ∀ mOut,
          (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆
            Eq ((content ++ List.replicate (innerLen - content.length) 0).At outPtPtr) ⋆
            cell64 outCapPtr (BitVec.ofNat 64 content.length) ⋆
            cell (t := i8) outTypePtr ctype.toBitVec ⋆ R_post ⋆
            region hdrPtr 5 ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16) mOut →
          doneAd (1#64, ()) mOut) :
    wpRoInd ro Γ Ψ Q_ad X_ad
      (m7bOpenPostOpenvExpr actxPtr outPtPtr outCapPtr outTypePtr hdrPtr
        (BitVec.ofNat 64 (b3.toNat * 256 + b4.toNat - 16)) rc doneAd) m10 := by
  dsimp only [m7bOpenPostOpenvExpr]
  let wireLen := b3.toNat * 256 + b4.toNat; let innerLen := wireLen - 16
  let innerLenBv : BitVec 64 := BitVec.ofNat 64 innerLen
  let recBs : List UInt8 := b0 :: 0x03 :: 0x03 :: b3 :: b4 :: rest
  let hdrBs : List UInt8 := [b0, 0x03, 0x03, b3, b4]
  have hinLe : innerLen ≤ 16688 := by dsimp only [innerLen, wireLen]; omega
  have hinBvNat : innerLenBv.toNat = innerLen := by dsimp only [innerLenBv]; wnf; omega
  have hOutcomePre :
      bsslOpenOutcome c keys (UInt64.ofBitVec actx.seq) recBs =
        match Tls13.tls13AeadOpen c keys.key
            (Tls13.tls13RecordNonce keys.iv (UInt64.ofBitVec actx.seq))
            hdrBs rest with
        | none => .err sslAdBadRecordMac
        | some inner =>
          if innerLen > tls13MaxInnerPlainLen then .err sslAdRecordOverflow
          else if b0 != ssl3RtApplicationData then .err sslAdDecodeError
          else match Spec.tls13UnpadScanBssl inner with
            | none => .err sslAdDecryptError
            | some (content, ctype) =>
              if ctype == ssl3RtChangeCipherSpec then .err sslAdUnexpectedMessage
              else if (ctype == ssl3RtAlert || ctype == ssl3RtHandshake) &&
                  content.isEmpty then .err sslAdUnexpectedMessage
              else .ok content ctype := by
    dsimp only [bsslOpenOutcome, recBs, hdrBs]
    have hseqB : (UInt64.ofBitVec actx.seq == UInt64.ofNat (2 ^ 64 - 1)) = false :=
      beq_false_of_ne (fun h => hseqNe (congrArg UInt64.toBitVec h))
    simp only [show (rest.length != b3.toNat * 256 + b4.toNat) = false by simp [hrestL],
      show ¬ (b3.toNat * 256 + b4.toNat > bsslMaxEncryptedLen) by
        dsimp only [bsslMaxEncryptedLen]; omega,
      hseqB, show ¬ (b3.toNat * 256 + b4.toNat < 16) by omega,
      bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [hOutcomePre] at hOutcome
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_)
  · intro hrc0
    have hrcEq : rc = 0#32 := eq_of_cmp_eq_true hrc0
    rcases hOpenRes with ⟨_, hNone⟩ | ⟨h1, _⟩
    · rw [hNone] at hOutcome
      exact m7b_open_wipe_err_wp (alert := 20#32) hMemzero hinLe houtBsL rfl hm10 hOutcome
    · rw [h1] at hrcEq; cases hrcEq
  intro hrcNe
  have hrcNe0 : rc ≠ 0#32 := ne_of_cmp_eq_false hrcNe
  rcases hOpenRes with ⟨h0, _⟩ | ⟨_, hSome⟩
  · exact absurd h0 hrcNe0
  rw [hSome] at hOutcome; dsimp only at hOutcome
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_)
  · intro hovf
    have hovfNat : innerLen > tls13MaxInnerPlainLen := by
      dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits, tls13MaxInnerPlainLen] at hovf ⊢
      simp only [BitVec.ult, decide_eq_true_eq, show (16385 : BitVec 64).toNat = 16385 from rfl]
        at hovf
      have hofN : (BitVec.ofNat 64 (b3.toNat * 256 + b4.toNat - 16)).toNat = innerLen := hinBvNat
      rw [hofN] at hovf; omega
    rw [ite_eq_left hovfNat] at hOutcome
    exact m7b_open_wipe_err_wp (alert := 22#32) hMemzero hinLe houtBsL rfl hm10 hOutcome
  intro hnotOvf
  have hnotOvfNat : ¬ (innerLen > tls13MaxInnerPlainLen) := by
    dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits, tls13MaxInnerPlainLen] at hnotOvf ⊢
    simp only [BitVec.ult, decide_eq_false_iff_not, show (16385 : BitVec 64).toNat = 16385 from rfl]
      at hnotOvf
    have hofN : (BitVec.ofNat 64 (b3.toNat * 256 + b4.toNat - 16)).toNat = innerLen := hinBvNat
    rw [hofN] at hnotOvf; omega
  rw [ite_eq_right hnotOvfNat] at hOutcome
  refine FC.Head.head_wpRoInd_let_of (fun _ h => h) ?_
  refine FC.Head.head_wpRoInd_let_of (fun _ h => h) ?_
  have hld0 : loadVal (roLoadMem ro.mem m10) i8
      (hdrPtr + BitVec.signExtend 64 (0 : BitVec 32)) = some b0.toBitVec := by
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from bv64_signExtend_zero]
    have hm10Hdr : (Eq (hdrBs.At hdrPtr) ⋆
        (bytes outPtPtr outBs ⋆ Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆
          region outTypePtr 1 ⋆ R_post ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆
          region adPtr 16)) m10 := by
      have h := hm10; dsimp only [hdrBs, bytes] at h ⊢; fperm h
    have h := load_byte_off_ro ro hdrPtr hdrBs 5 0 _ m10 rfl (by decide) (by decide) hm10Hdr
    simpa [hdrBs] using h
  refine FC.Head.head_wpRoInd_load rfl hld0
    (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_)))
  · intro hb0Ne
    have hb0Ne' : (b0 != ssl3RtApplicationData) = true := by
      dsimp only [vals, Arg.val, lift1, liftCmp, CmpOp.evalBits] at hb0Ne
      have hne : b0 ≠ 23 := fun heq => by subst heq; exact absurd hb0Ne (by decide)
      simp [ssl3RtApplicationData, bne, beq_false_of_ne hne]
    rw [ite_eq_left hb0Ne'] at hOutcome
    exact m7b_open_wipe_err_wp (alert := 50#32) hMemzero hinLe houtBsL rfl hm10 hOutcome
  intro hb0Eq
  have hb0Eq' : b0 = 23 := (m7b_zext8_32_eq_iff b0.toBitVec 23).mp (eq_of_cmp_ne_false hb0Eq)
  rw [ite_eq_right (by rw [hb0Eq']; decide)] at hOutcome
  refine wpRoInd_bssl_unpad_rev_loop (inner := outBs) (by rw [hinBvNat]; exact houtBsL)
    (R := Eq (actx.At actxPtr) ⋆ cell64 outCapPtr outCap ⋆ region outTypePtr 1 ⋆
      bytes hdrPtr hdrBs ⋆ R_post ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16)
    (by have h := hm10; dsimp only [hdrBs, bytes] at h ⊢; fperm h) ?_
  intro hScan
  generalize hTup : encodeUnpadState (Tls13.tls13UnpadRevLoop outBs outBs.length (false, 0, 0))
    = tup at hScan ⊢
  rcases tup with ⟨found, foundIdx, foundType⟩
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_)
  · intro hf0
    rcases hScan with ⟨_, hNone⟩ | ⟨h1, _⟩
    · rw [hNone] at hOutcome
      exact m7b_open_wipe_err_wp (alert := 51#32) hMemzero hinLe houtBsL rfl hm10 hOutcome
    · rw [h1] at hf0; exact absurd hf0 (by decide)
  · intro hf1
    rcases hScan with ⟨h0, _⟩ | ⟨_, hIdxLt, hSomeU⟩
    · rw [h0] at hf1; exact absurd hf1 (by decide)
    rw [hSomeU] at hOutcome
    exact bssl_tls_open_record_m7b_post_unpad_wp hMemzero hinLe houtBsL rfl (by omega) hm10
      hOutcome

#assert_std3 bssl_tls_record_m7b_doit
#assert_std3 bssl_tls_record_m7b_stack_verified
#assert_std3 evpAeadDispatch_lookup_inplace_sealv
#assert_std3 evpAeadDispatch_lookup_inplace_openv
#assert_std3 m7b_iovec_mem
#assert_std3 m7b_ivec_mem
#assert_std3 m7b_actx_key_readable
#assert_std3 m7b_fixed_nonce_readable
#assert_std3 m7b_unwind4_apply
#assert_std3 bssl_tls_open_record_m7b_post_unpad_wp
#assert_std3 bssl_tls_open_record_m7b_post_openv_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecordM7b
