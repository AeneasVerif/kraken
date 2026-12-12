/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.AesBitsliced.Program
public import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslProgram
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProgram
meta import Lean
meta import LeanQbe.T.Examples.FlatMatElab
meta import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProgram
meta import LeanQbe.T.Examples.Crypto.AesBitsliced.Program
meta import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslProgram
meta import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProgram

/-!
# Arch-Free Materialized `TFlatFn` Modules & Stack-Bound Tables for Dual-Arch `ctOpCleanProg` Shards
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs

open LeanQbe.T
open LeanQbe.T.Examples.Crypto.ChaChaPoly
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Crypto.AesGcm
open LeanQbe.T.Examples.FiatCrypto.P256Ecc

@[expose] def i64 : Ty := Ty.bits 64
@[expose] def i32 : Ty := Ty.bits 32

meta section
run_cmd do
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `chaChaBsslFlatMod `chaChaBsslFlatFns
    ``LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslMod
    chaChaPolyBsslMod
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `p256BsslFlatMod `p256BsslFlatFns
    ``LeanQbe.T.Examples.FiatCrypto.P256Ecc.p256BsslMod
    p256BsslMod
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `aesGcmBsslFlatMod `aesGcmBsslFlatFns
    ``LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslMod
    aesGcmBsslMod
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `aesBsTailFlatMod `aesBsTailFlatFns
    ``LeanQbe.T.Examples.Crypto.AesBitsliced.aesBitslicedMod
    aesBitslicedMod
end

theorem chaChaBsslFlatMod_eq : chaChaBsslFlatMod = chaChaPolyBsslMod :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module))
    chaChaBsslFlatMod_fns_eq

theorem p256BsslFlatMod_eq : p256BsslFlatMod = p256BsslMod :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module))
    p256BsslFlatMod_fns_eq

theorem aesGcmBsslFlatMod_eq : aesGcmBsslFlatMod = aesGcmBsslMod :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module))
    aesGcmBsslFlatMod_fns_eq

theorem aesBsTailFlatMod_eq : aesBsTailFlatMod = aesBitslicedMod :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module))
    aesBsTailFlatMod_fns_eq

theorem aesCore9_eq : aesGcmBsslMod.fns.take 9 = aesBitslicedMod.fns.take 9 := rfl

theorem aesBitslicedMod_split9 :
    aesBitslicedMod.fns = aesGcmBsslFlatMod.fns.take 9 ++ aesBsTailFlatMod.fns.drop 9 := by
  have h1 : aesGcmBsslFlatMod.fns = aesGcmBsslMod.fns := aesGcmBsslFlatMod_fns_eq
  have h2 : aesBsTailFlatMod.fns = aesBitslicedMod.fns := aesBsTailFlatMod_fns_eq
  rw [h1, h2, aesCore9_eq, List.take_append_drop]

@[expose] def chaChaArm64Entries : List (SigEntry × Nat) := [
  (("ct_eq16", [i64, i64], [i64]), 0),
  (("memzero_bytes", [i64, i64], []), 0),
  (("ct_mask_bytes", [i64, i64, Ty.bool], []), 0),
  (("poly1305_blocks", [i64, i64, i64, i64], []), 0),
  (("poly1305_step_block", [i64, i64, i64, i64, i64], []), 0),
  (("poly1305_horner_tail", [i64, i64, i64, i64], []), 0),
  (("poly1305_finish", [i64, i64, i64], []), 0),
  (("poly1305_feed_padded", [i64, i64, i64], []), 64),
  (("poly1305_aead_mac", [i64, i64, i64, i64, i64, i64], []), 128),
  (("chacha_qr_mem", [i64, i64, i64, i64, i64], []), 0),
  (("chacha20_block", [i64, i64, i32, i64], []), 80),
  (("chacha20_xor_core", [i64, i64, i64, i64, i64, i32], []), 144),
  (("poly1305_mac", [i64, i64, i64, i64, i64], [i64]), 64),
  (("chacha20_xor", [i64, i64, i64, i64, i64, i64], [i64]), 160),
  (("aead_chacha20_poly1305_seal", [i64, i64, i64, i64, i64, i64], [i64]), 224),
  (("aead_chacha20_poly1305_open", [i64, i64, i64, i64, i64, i64], [i64]), 224),
  (("chacha_check_alias", [i64, i64, i64, i64], [i64]), 0),
  (("chacha_copy_bytes", [i64, i64, i64], []), 0),
  (("aead_chacha20_poly1305_bssl_seal", [i64, i64, i64, i64, i64, i64], [i64]), 320),
  (("aead_chacha20_poly1305_bssl_open", [i64, i64, i64, i64, i64, i64], [i64]), 336),
  (("aead_chacha20_poly1305_bssl_open_inplace_entry", [i64, i64, i64, i64, i64, i64], [i64]), 384)
]

@[expose] def p256X64Entries : List (SigEntry × Nat) := [
  (("p256_mul", [i64, i64, i64], []), 88),
  (("p256_sqr", [i64, i64], []), 56),
  (("p256_add", [i64, i64, i64], []), 24),
  (("p256_sub", [i64, i64, i64], []), 24),
  (("p256_opp", [i64, i64], []), 24),
  (("p256_selectznz", [i64, i64, i64, i64], []), 40),
  (("p256_fe_sqr_n", [i64, i64], []), 88),
  (("p256_fe_inv", [i64, i64, i64], []), 168),
  (("p256_point_neg", [i64, i64], []), 56),
  (("p256_point_double", [i64, i64, i64], []), 184),
  (("p256_point_add", [i64, i64, i64, i64], []), 296),
  (("p256_scalarmult", [i64, i64, i64, i64], []), 440),
  (("p256_scalarmult_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 456),
  (("p256_point_on_curve", [i64, i64], [i64]), 152),
  (("p256_scalar_valid", [i64], [i64]), 0),
  (("p256_be32_swap", [i64, i64], []), 0),
  (("p256_memzero", [i64, i64], []), 0),
  (("p256_scalarmult_checked", [i64, i64, i64, i64], [i64]), 440),
  (("p256_scalarmult_bytes_checked", [i64, i64, i64, i64, i64, i64], [i64]), 488),
  (("p256_ecdh_sec1_ws", [i64, i64, i64, i64], [i64]), 488),
  (("p256_ecdh_sec1", [i64, i64, i64, i64, i64, i64], [i64]), 1416),
  (("p256_keygen_sec1_ws", [i64, i64, i64], [i64]), 520),
  (("p256_keygen_sec1", [i64, i64, i64, i64], [i64]), 1448)
]

@[expose] def p256Arm64Entries : List (SigEntry × Nat) := [
  (("p256_mul", [i64, i64, i64], []), 32),
  (("p256_sqr", [i64, i64], []), 0),
  (("p256_add", [i64, i64, i64], []), 0),
  (("p256_sub", [i64, i64, i64], []), 0),
  (("p256_opp", [i64, i64], []), 0),
  (("p256_selectznz", [i64, i64, i64, i64], []), 0),
  (("p256_fe_sqr_n", [i64, i64], []), 32),
  (("p256_fe_inv", [i64, i64, i64], []), 112),
  (("p256_point_neg", [i64, i64], []), 32),
  (("p256_point_double", [i64, i64, i64], []), 128),
  (("p256_point_add", [i64, i64, i64, i64], []), 256),
  (("p256_scalarmult", [i64, i64, i64, i64], []), 400),
  (("p256_scalarmult_bytes", [i64, i64, i64, i64, i64, i64], [i64]), 416),
  (("p256_point_on_curve", [i64, i64], [i64]), 96),
  (("p256_scalar_valid", [i64], [i64]), 0),
  (("p256_be32_swap", [i64, i64], []), 0),
  (("p256_memzero", [i64, i64], []), 0),
  (("p256_scalarmult_checked", [i64, i64, i64, i64], [i64]), 400),
  (("p256_scalarmult_bytes_checked", [i64, i64, i64, i64, i64, i64], [i64]), 448),
  (("p256_ecdh_sec1_ws", [i64, i64, i64, i64], [i64]), 448),
  (("p256_ecdh_sec1", [i64, i64, i64, i64, i64, i64], [i64]), 1376),
  (("p256_keygen_sec1_ws", [i64, i64, i64], [i64]), 480),
  (("p256_keygen_sec1", [i64, i64, i64, i64], [i64]), 1408)
]

@[expose] def aesGcmX64Entries : List (SigEntry × Nat) := [
  (("aes_sbox_bs", [i64], []), 200),
  (("aes_sub_word_ct", [i64], [i64]), 184),
  (("aes_store_rk_bs", [i64, i64, i64], []), 40),
  (("aes128_expand_key", [i64, i64], []), 232),
  (("aes256_expand_key", [i64, i64], []), 280),
  (("aes_encrypt_4blocks_rounds", [i64, i64, i64, i64], []), 232),
  (("aes128_encrypt_4blocks", [i64, i64, i64], []), 248),
  (("aes256_encrypt_4blocks", [i64, i64, i64], []), 248),
  (("ghash_blocks", [i64, i64, i64, i64], []), 72),
  (("gcm_ct_eq16", [i64, i64], [i64]), 0),
  (("gcm_memzero", [i64, i64], []), 0),
  (("gcm_ct_mask_bytes", [i64, i64, Ty.bool], []), 0),
  (("gcm_ghash_step", [i64, i64, i64, i64], []), 88),
  (("gcm_ghash_feed", [i64, i64, i64, i64, i64], []), 168),
  (("gcm_gctr_core", [i64, i64, i64, i64, i64, i64], []), 312),
  (("gcm_tag_core", [i64, i64, i64, i64, i64, i64], []), 248),
  (("aes128_gcm_seal", [i64, i64, i64, i64, i64, i64], [i64]), 424),
  (("aes128_gcm_open", [i64, i64, i64, i64, i64, i64], [i64]), 424),
  (("aes256_gcm_seal", [i64, i64, i64, i64, i64, i64], [i64]), 424),
  (("aes256_gcm_open", [i64, i64, i64, i64, i64, i64], [i64]), 424),
  (("gcm_check_alias", [i64, i64, i64, i64], [i64]), 0),
  (("gcm_ct_eq_n", [i64, i64, i64], [i64]), 0),
  (("gcm_copy_bytes", [i64, i64, i64], []), 0),
  (("aes128_gcm_bssl_seal", [i64, i64, i64, i64, i64, i64], [i64]), 1368),
  (("aes128_gcm_bssl_open", [i64, i64, i64, i64, i64, i64], [i64]), 1384),
  (("aes256_gcm_bssl_seal", [i64, i64, i64, i64, i64, i64], [i64]), 1624),
  (("aes256_gcm_bssl_open", [i64, i64, i64, i64, i64, i64], [i64]), 1640),
  (("aes128_gcm_bssl_open_inplace_entry", [i64, i64, i64, i64, i64, i64], [i64]), 1432),
  (("aes256_gcm_bssl_open_inplace_entry", [i64, i64, i64, i64, i64, i64], [i64]), 1688)
]

@[expose] def aesGcmArm64Entries : List (SigEntry × Nat) := [
  (("aes_sbox_bs", [i64], []), 128),
  (("aes_sub_word_ct", [i64], [i64]), 112),
  (("aes_store_rk_bs", [i64, i64, i64], []), 0),
  (("aes128_expand_key", [i64, i64], []), 160),
  (("aes256_expand_key", [i64, i64], []), 208),
  (("aes_encrypt_4blocks_rounds", [i64, i64, i64, i64], []), 160),
  (("aes128_encrypt_4blocks", [i64, i64, i64], []), 176),
  (("aes256_encrypt_4blocks", [i64, i64, i64], []), 176),
  (("ghash_blocks", [i64, i64, i64, i64], []), 0),
  (("gcm_ct_eq16", [i64, i64], [i64]), 0),
  (("gcm_memzero", [i64, i64], []), 0),
  (("gcm_ct_mask_bytes", [i64, i64, Ty.bool], []), 0),
  (("gcm_ghash_step", [i64, i64, i64, i64], []), 16),
  (("gcm_ghash_feed", [i64, i64, i64, i64, i64], []), 96),
  (("gcm_gctr_core", [i64, i64, i64, i64, i64, i64], []), 240),
  (("gcm_tag_core", [i64, i64, i64, i64, i64, i64], []), 176),
  (("aes128_gcm_seal", [i64, i64, i64, i64, i64, i64], [i64]), 352),
  (("aes128_gcm_open", [i64, i64, i64, i64, i64, i64], [i64]), 352),
  (("aes256_gcm_seal", [i64, i64, i64, i64, i64, i64], [i64]), 352),
  (("aes256_gcm_open", [i64, i64, i64, i64, i64, i64], [i64]), 352),
  (("gcm_check_alias", [i64, i64, i64, i64], [i64]), 0),
  (("gcm_ct_eq_n", [i64, i64, i64], [i64]), 0),
  (("gcm_copy_bytes", [i64, i64, i64], []), 0),
  (("aes128_gcm_bssl_seal", [i64, i64, i64, i64, i64, i64], [i64]), 1312),
  (("aes128_gcm_bssl_open", [i64, i64, i64, i64, i64, i64], [i64]), 1328),
  (("aes256_gcm_bssl_seal", [i64, i64, i64, i64, i64, i64], [i64]), 1568),
  (("aes256_gcm_bssl_open", [i64, i64, i64, i64, i64, i64], [i64]), 1584),
  (("aes128_gcm_bssl_open_inplace_entry", [i64, i64, i64, i64, i64, i64], [i64]), 1376),
  (("aes256_gcm_bssl_open_inplace_entry", [i64, i64, i64, i64, i64, i64], [i64]), 1632)
]

@[expose] def extOf (entries : List (SigEntry × Nat)) (k : Nat) : List (SigEntry × Nat) :=
  (entries.take k).reverse

end LeanQbeTest.T.Common.BsslM2FidShards.FlatAndSigs

end
