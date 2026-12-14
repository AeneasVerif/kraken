/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.WP
public import LeanQbe.T.WPGen
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.WPGenLemmas
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Native.RoPortable
public import LeanQbe.T.Examples.BoringSsl.Spec
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.LibCrypto
public import LeanQbe.T.Examples.BoringSsl.Record
public import LeanQbe.T.Examples.BoringSsl.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Asymmetric
public import LeanQbe.T.Examples.BoringSsl.FullMod
public import LeanQbe.T.Examples.BoringSsl.Proofs.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.LibCrypto
public import LeanQbe.T.Examples.BoringSsl.Proofs.LibCryptoEvp
public import LeanQbe.T.Examples.BoringSsl.Proofs.Record
public import LeanQbe.T.Examples.BoringSsl.Proofs.RecordOpen
public import LeanQbe.T.Examples.BoringSsl.Proofs.RecordOpenCt
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ct
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# BoringSSL Core Proof Facade (`ProofsCore`)

Thin FrameCalc V2.9 facade (`<= std3`, `0` ISA imports, `0` legacy C191 casts)
re-exporting the modular proof suite under `LeanQbe.T.Examples.BoringSsl.Proofs.*`
(`Base`, `LibCrypto`, `LibCryptoEvp`, `Record`, `RecordOpen`, `RecordOpenCt`, `Ct`) and preserving
legacy theorem signatures consumed by `Cert.lean` and `BoringSslM3FidTest.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.BoringSsl.ProofsCore

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.SemExt
open LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.LibCrypto
open LeanQbe.T.Examples.BoringSsl.Record
open LeanQbe.T.Examples.BoringSsl.FullMod

public section

/-! ## 1. Re-Exports from `Proofs.Base` (8-Module CryptoBase + Lifting + FullMod WF) -/

export LeanQbe.T.Examples.BoringSsl.Proofs.Base (
  roState_empty_extends wp_to_wpRoInd wpGen_to_wpGenRo wpGenCt_to_wpGenRo
  bsslHmacNames bsslSha384Names bsslAesNames bsslChachaNames bsslX25519Names
  bsslSha512ExtraNames bsslEd25519ExtraNames
  bsslCryptoBaseEnv bsslCryptoBaseCtEnv
  bsslTls13FullMod_calls_ro_wf_ok bsslCryptoBase_wpRoInd bsslCryptoBase_ct_wpGenRo
  roConformsAt_roAddr roConformsAt_roAddr_byName wpRoInd_loop1 wpGenRo_loop1
  bssl_spec_all_std3)

/-! ## 2. Re-Exports from `LibCrypto`, `LibCryptoEvp`, `Record*`, & `Ct` -/

export LeanQbe.T.Examples.BoringSsl.Proofs.LibCrypto (
  bssl_memcpy_u8_wp bssl_memzero_u8_wp bssl_memzero_u8_ct
  bssl_ct_zero_mask_wp bssl_ct_zero_mask_ct bssl_ct_memeq_ct
  bssl_cbs_init_wp bssl_store_u16_be_wp bssl_store_u64_be_wp
  bssl_memzero_u8_nonvacuous bssl_ct_zero_mask_nonvacuous bssl_ct_memeq_nonvacuous)

export LeanQbe.T.Examples.BoringSsl.Proofs.LibCryptoEvp (
  bssl_evp_sha256_wp bssl_evp_sha384_wp
  bssl_evp_aead_aes_128_gcm_wp bssl_evp_aead_aes_256_gcm_wp bssl_evp_aead_chacha20_poly1305_wp
  bssl_bio_s_mem_wp bssl_bio_mem_bwrite_wp bssl_bio_mem_bread_wp bssl_bio_mem_ctrl_wp
  bssl_tls13_hkdf_expand_label_reject_wp
  bssl_transcript_init_wp bssl_transcript_update_wp bssl_transcript_get_hash_wp
  bssl_evp_ro_getters_nonvacuous bssl_transcript_init_nonvacuous)

export LeanQbe.T.Examples.BoringSsl.Proofs.Record (
  rec_zero_aead_ctx_wp rec_buffers_alias_wp rec_build_nonce_wp
  bssl_aead_ctx_init_wp bssl_aead_ctx_cleanup_wp
  bssl_tls_seal_record_wp bssl_tls_seal_record_cap_wp bssl_tls_seal_record_nonvacuous)

export LeanQbe.T.Examples.BoringSsl.Proofs.RecordOpenCt (
  bssl_tls_open_record_wp bssl_tls_open_record_refines_spec bssl_tls_open_record_refines_wire
  bssl_tls_open_record_doit bssl_unpad_rev_scan_is_ct bssl_unpad_rev_scan_smooth_ct
  bssl_unpad_rev_scan_noninterference bssl_tls_open_record_valid_padded_nonvacuous
  bssl_unpad_rev_scan_ct_nonvacuous)

export LeanQbe.T.Examples.BoringSsl.Proofs.Ct (
  bssl_lc_core_doit bssl_lc_evp_doit bssl_rec_doit
  bsslCryptoBaseFns_doit bsslTls13FullMod_doit
  bssl_bio_mem_bwrite_ct bssl_memcpy_u8_ct bssl_store_u64_be_ct)

/-! ## 3. Compatibility Wrappers Preserving Legacy `Cert.lean` Signatures -/

/-- Legacy name alias for `Proofs.LibCryptoEvp.bssl_evp_aead_aes_128_gcm_wp`. -/
public theorem bssl_evp_aead_aes128_gcm_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hconf : RoConformsAt bssl_lc_evp_module ro) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ p, ro.addr "k_aead_aes_128_gcm__ro_bytes" = some p → Q (p, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_evp_aead_aes128_gcm_body () m Q X :=
  bssl_evp_aead_aes_128_gcm_wp ro Γ Ψ hconf m Q X hQ

/-- Legacy name alias for `Proofs.LibCryptoEvp.bssl_evp_aead_aes_256_gcm_wp`. -/
public theorem bssl_evp_aead_aes256_gcm_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hconf : RoConformsAt bssl_lc_evp_module ro) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ p, ro.addr "k_aead_aes_256_gcm__ro_bytes" = some p → Q (p, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_evp_aead_aes256_gcm_body () m Q X :=
  bssl_evp_aead_aes_256_gcm_wp ro Γ Ψ hconf m Q X hQ

/-- Compatibility wrapper over `Proofs.LibCrypto.bssl_ct_memeq_wp` preserving the positional
signature used by `BoringSsl.Cert.bsslCtMemeq_callSpec_gen`. -/
public theorem bssl_ct_memeq_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (aPtr bPtr : BitVec 64) (xs ys : List UInt8) (R1 R2 : Mem 64 → Prop) (m : Mem 64)
    (hxy : xs.length = ys.length) (hlen : xs.length < 2 ^ 64)
    (hm1 : (Eq (xs.At aPtr) ⋆ R1) m) (hm2 : (Eq (ys.At bPtr) ⋆ R2) m)
    (Q : Post [i64]) (X : XPost)
    (hQ : Q (if xs = ys then 1#64 else 0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_ct_memeq_body (aPtr, bPtr, BitVec.ofNat 64 xs.length, ()) m Q X :=
  Proofs.LibCrypto.bssl_ct_memeq_wp ro Γ Ψ (aPtr, bPtr, BitVec.ofNat 64 xs.length, ()) m Q X
    ⟨xs, ys, R1, R2, by simp [Nat.mod_eq_of_lt hlen],
      by rw [← hxy]; simp [Nat.mod_eq_of_lt hlen], hm1, hm2, hQ⟩

/-! ## 4. `#assert_std3` Audits -/

#assert_std3 roState_empty_extends
#assert_std3 wp_to_wpRoInd
#assert_std3 wpGen_to_wpGenRo
#assert_std3 wpGenCt_to_wpGenRo
#assert_std3 bsslTls13FullMod_calls_ro_wf_ok
#assert_std3 bsslCryptoBase_wpRoInd
#assert_std3 bsslCryptoBase_ct_wpGenRo
#assert_std3 roConformsAt_roAddr
#assert_std3 roConformsAt_roAddr_byName
#assert_std3 wpRoInd_loop1
#assert_std3 wpGenRo_loop1
#assert_std3 bssl_spec_all_std3
#assert_std3 bssl_memcpy_u8_wp
#assert_std3 bssl_memzero_u8_wp
#assert_std3 bssl_memzero_u8_ct
#assert_std3 bssl_ct_zero_mask_wp
#assert_std3 bssl_ct_zero_mask_ct
#assert_std3 bssl_ct_memeq_wp
#assert_std3 bssl_ct_memeq_ct
#assert_std3 bssl_cbs_init_wp
#assert_std3 bssl_store_u16_be_wp
#assert_std3 bssl_store_u64_be_wp
#assert_std3 bssl_memzero_u8_nonvacuous
#assert_std3 bssl_ct_zero_mask_nonvacuous
#assert_std3 bssl_ct_memeq_nonvacuous
#assert_std3 bssl_evp_sha256_wp
#assert_std3 bssl_evp_sha384_wp
#assert_std3 bssl_evp_aead_aes_128_gcm_wp
#assert_std3 bssl_evp_aead_aes_256_gcm_wp
#assert_std3 bssl_evp_aead_aes128_gcm_wp
#assert_std3 bssl_evp_aead_aes256_gcm_wp
#assert_std3 bssl_evp_aead_chacha20_poly1305_wp
#assert_std3 bssl_bio_s_mem_wp
#assert_std3 bssl_bio_mem_bwrite_wp
#assert_std3 bssl_bio_mem_bread_wp
#assert_std3 bssl_bio_mem_ctrl_wp
#assert_std3 bssl_tls13_hkdf_expand_label_reject_wp
#assert_std3 bssl_transcript_init_wp
#assert_std3 bssl_transcript_update_wp
#assert_std3 bssl_transcript_get_hash_wp
#assert_std3 bssl_evp_ro_getters_nonvacuous
#assert_std3 bssl_transcript_init_nonvacuous
#assert_std3 rec_zero_aead_ctx_wp
#assert_std3 rec_buffers_alias_wp
#assert_std3 rec_build_nonce_wp
#assert_std3 bssl_aead_ctx_init_wp
#assert_std3 bssl_aead_ctx_cleanup_wp
#assert_std3 bssl_tls_seal_record_wp
#assert_std3 bssl_tls_seal_record_cap_wp
#assert_std3 bssl_tls_seal_record_nonvacuous
#assert_std3 bssl_tls_open_record_wp
#assert_std3 bssl_tls_open_record_refines_spec
#assert_std3 bssl_tls_open_record_refines_wire
#assert_std3 bssl_tls_open_record_doit
#assert_std3 bssl_unpad_rev_scan_is_ct
#assert_std3 bssl_unpad_rev_scan_smooth_ct
#assert_std3 bssl_unpad_rev_scan_noninterference
#assert_std3 bssl_tls_open_record_valid_padded_nonvacuous
#assert_std3 bssl_unpad_rev_scan_ct_nonvacuous
#assert_std3 bssl_lc_core_doit
#assert_std3 bssl_lc_evp_doit
#assert_std3 bssl_rec_doit
#assert_std3 bsslCryptoBaseFns_doit
#assert_std3 bsslTls13FullMod_doit
#assert_std3 bssl_bio_mem_bwrite_ct
#assert_std3 bssl_memcpy_u8_ct
#assert_std3 bssl_store_u64_be_ct

end

end LeanQbe.T.Examples.BoringSsl.ProofsCore
