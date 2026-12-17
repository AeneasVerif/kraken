/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rodata
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Crypto.X25519.BoringSslProofs
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.StackHelpers
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_ct_memeq_mask
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_ct_gt_u32
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_reduce_once
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_reduce_partial
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_reduce
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_ntt_layer
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem_scalar_ntt
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_inv_ntt_layer
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem_scalar_inverse_ntt
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_scalar_add
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_scalar_sub
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_vec_mulcache_compute
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_scalar_mult_acc
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_scalar_from_acc
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_matrix_mult
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_scalar_inner_product
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_sample_ntt_block
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_matrix_expand
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_cbd_eta2_prf
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_compress
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_decompress
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_scalar_encode_12
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_scalar_decode_12
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_scalar_encode_10
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_scalar_decode_10
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_scalar_encode_4
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_scalar_decode_4
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_scalar_encode_1
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_scalar_decode_1
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_encrypt_cpa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_decrypt_cpa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem768_generate_key_seed
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem768_parse_public_key
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem768_encap_entropy
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem768_decap
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.bssl_x25519_mlkem768_keygen
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.bssl_x25519_mlkem768_encap
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.bssl_x25519_mlkem768_decap
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Subsystem Proof Hub for `BoringSsl.Crypto.Fipsmodule.MlKem` (`Proofs.Crypto.Fipsmodule.MlKem`)

Upward-only hub re-exporting all `38` per-function FrameCalc V2.9 functional proofs and `10` DOIT
constant-time (`ObsSem.ct`) proofs for `Src.Crypto.Fipsmodule.MlKem.MlKem` (FIPS 203 ML-KEM-768 +
RFC 10024 `X25519MLKEM768` hybrid combiner), certifying `specs_nodup`, `specs_noExit`, `specs_sigs`,
`bssl_mlkem_doit`, and `mlkem_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open LeanQbe.T LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem

private theorem table_hit {e : SpecEntry} {rest : List SpecEntry} {fn : Fn}
    (hn : e.name = fn.name) (ha : e.as = fn.as) (hr : e.rs = fn.rs)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Env.ofTable (e :: rest) fn.name fn.as fn.rs xs m Q X) :
    e.cast ha hr xs m Q X :=
  h.elim (fun ⟨_, h⟩ => h) (fun ⟨hne, _⟩ => absurd ⟨hn, ha, hr⟩ hne)

private theorem table_miss_drop {fn : Fn} {xs : Tup Val fn.as} {m : Mem 64}
    {Q : Post fn.rs} {X : XPost} :
    ∀ (k : Nat) {tbl : List SpecEntry},
      (tbl.take k).all (fun e => !(e.name == fn.name)) = true →
      Env.ofTable tbl fn.name fn.as fn.rs xs m Q X →
      Env.ofTable (tbl.drop k) fn.name fn.as fn.rs xs m Q X
  | 0, _, _, h => h
  | k + 1, [], _, h => h
  | k + 1, e :: rest, hall, h => by
    simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hall
    have hrest : Env.ofTable rest fn.name fn.as fn.rs xs m Q X :=
      h.elim (fun ⟨h1, _⟩ => by simp [h1.1] at hall) (fun ⟨_, h2⟩ => h2)
    exact table_miss_drop k (tbl := rest) hall.2 hrest

private theorem env_ofTable_at {e : SpecEntry} {xs : Tup Val e.as} {m : Mem 64}
    {Q : Post e.rs} {X : XPost} :
    ∀ (k : Nat) (tbl : List SpecEntry),
      tbl[k]? = some e →
      (tbl.take k).all (fun e' => !(e'.name == e.name)) = true →
      e.eff xs m Q X →
      Env.ofTable tbl e.name e.as e.rs xs m Q X
  | 0, [], hget, _, _ => by cases hget
  | 0, e0 :: _, hget, _, hsp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget; exact Or.inl ⟨⟨rfl, rfl, rfl⟩, by dsimp only [SpecEntry.cast]; exact hsp⟩
  | k + 1, [], hget, _, _ => by cases hget
  | k + 1, e0 :: rest, hget, hall, hsp => by
    simp only [List.getElem?_cons_succ] at hget
    simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hall
    exact Or.inr ⟨fun heq => by simp [heq.1] at hall, env_ofTable_at k rest hget hall.2 hsp⟩

private theorem has_of_sub {ro : RoState} {Γ : Env}
    (hSub : ∀ f as rs xs m Q X,
      Env.ofTable (Spec.Crypto.Fipsmodule.MlKem.MlKem.specs ro) f as rs xs m Q X →
      Γ f as rs xs m Q X)
    (k : Nat) {e : SpecEntry}
    (hget : (Spec.Crypto.Fipsmodule.MlKem.MlKem.specs ro)[k]? = some e)
    (hpre : ((Spec.Crypto.Fipsmodule.MlKem.MlKem.specs ro).take k).all
      (fun e' => !(e'.name == e.name)) = true)
    (heff : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X) :
    Γ.Has e.name e.spec := fun xs m Q X hsp =>
  hSub e.name e.as e.rs xs m Q X (env_ofTable_at k _ hget hpre (heff xs m Q X hsp))

public theorem specs_nodup (ro : RoState) :
    ((Spec.Crypto.Fipsmodule.MlKem.MlKem.specs ro).map SpecEntry.name).Nodup := by
  dsimp only [Spec.Crypto.Fipsmodule.MlKem.MlKem.specs, List.map, SpecEntry.name]
  decide

public theorem specs_noExit (ro : RoState) :
    (Spec.Crypto.Fipsmodule.MlKem.MlKem.specs ro).all SpecEntry.noExit = true := rfl

public theorem specs_sigs (ro : RoState) :
    (Spec.Crypto.Fipsmodule.MlKem.MlKem.specs ro).map SpecEntry.sig =
      bssl_mlkem_fns.map Fn.sig := rfl

public theorem bssl_mlkem_doit : bssl_mlkem_fns.all fnIsDoitSafe = true := by decide +kernel

/-- Subsystem bundle soundness: every function in `Src.Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem_fns`
satisfies its canonical contract in `Spec.Crypto.Fipsmodule.MlKem.MlKem.specs ro` under any
environment `Γ` extending `specs ro` with the `8` external BoringSSL callees (`bssl_memcpy_u8`,
`bssl_memzero_u8`, `bssl_keccak_{init,absorb,squeeze,oneshot}`, `X25519`,
`X25519_public_from_private`). -/
public theorem mlkem_ok (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSelf : ∀ f as rs xs m Q X,
      Env.ofTable (Spec.Crypto.Fipsmodule.MlKem.MlKem.specs ro) f as rs xs m Q X →
      Γ f as rs xs m Q X)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hKInit : Γ.Has "bssl_keccak_init" bsslKeccakInitSpec)
    (hKAbs : Γ.Has "bssl_keccak_absorb" (bsslKeccakAbsorbSpec ro))
    (hKSqz : Γ.Has "bssl_keccak_squeeze" (bsslKeccakSqueezeSpec ro))
    (hKOne : Γ.Has "bssl_keccak_oneshot" (bsslKeccakOneshotSpec ro))
    (hX25519 : Γ.Has "X25519" X25519.x25519EcdhSpec_wp)
    (hXPub : Γ.Has "X25519_public_from_private" X25519.x25519PubFromPrivSpec_wp) :
    ∀ fn ∈ bssl_mlkem_fns, ∀ xs m Q X,
      Env.ofTable (Spec.Crypto.Fipsmodule.MlKem.MlKem.specs ro) fn.name fn.as fn.rs xs m Q X →
      Func.wpRoInd ro Γ Ψ fn.body xs m Q X := by
  have h0  := has_of_sub hSelf 0  rfl rfl (fun _ _ _ _ h => h)
  have h1  := has_of_sub hSelf 1  rfl rfl (fun _ _ _ _ h => h)
  have h2  := has_of_sub hSelf 2  rfl rfl (fun _ _ _ _ h => h)
  have h3  := has_of_sub hSelf 3  rfl rfl (fun _ _ _ _ h => h)
  have h4  := has_of_sub hSelf 4  rfl rfl (fun _ _ _ _ h => h)
  have h5  := has_of_sub hSelf 5  rfl rfl (fun _ _ _ _ h => h)
  have h6  := has_of_sub hSelf 6  rfl rfl (fun _ _ _ _ h => h)
  have h7  := has_of_sub hSelf 7  rfl rfl (fun _ _ _ _ h => h)
  have h8  := has_of_sub hSelf 8  rfl rfl (fun _ _ _ _ h => h)
  have h9  := has_of_sub hSelf 9  rfl rfl (fun _ _ _ _ h => h)
  have h10 := has_of_sub hSelf 10 rfl rfl (fun _ _ _ _ h => h)
  have h11 := has_of_sub hSelf 11 rfl rfl (fun _ _ _ _ h => h)
  have h12 := has_of_sub hSelf 12 rfl rfl (fun _ _ _ _ h => h)
  have h13 := has_of_sub hSelf 13 rfl rfl (fun _ _ _ _ h => h)
  have h14 := has_of_sub hSelf 14 rfl rfl (fun _ _ _ _ h => h)
  have h15 := has_of_sub hSelf 15 rfl rfl (fun _ _ _ _ h => h)
  have h16 := has_of_sub hSelf 16 rfl rfl (fun _ _ _ _ h => h)
  have h17 := has_of_sub hSelf 17 rfl rfl (fun _ _ _ _ h => h)
  have h18 := has_of_sub hSelf 18 rfl rfl (fun _ _ _ _ h => h)
  have h19 := has_of_sub hSelf 19 rfl rfl (fun _ _ _ _ h => h)
  have h20 := has_of_sub hSelf 20 rfl rfl (fun _ _ _ _ h => h)
  have h21 := has_of_sub hSelf 21 rfl rfl (fun _ _ _ _ h => h)
  have h22 := has_of_sub hSelf 22 rfl rfl (fun _ _ _ _ h => h)
  have h23 := has_of_sub hSelf 23 rfl rfl (fun _ _ _ _ h => h)
  have h24 := has_of_sub hSelf 24 rfl rfl (fun _ _ _ _ h => h)
  have h25 := has_of_sub hSelf 25 rfl rfl (fun _ _ _ _ h => h)
  have h26 := has_of_sub hSelf 26 rfl rfl (fun _ _ _ _ h => h)
  have h27 := has_of_sub hSelf 27 rfl rfl (fun _ _ _ _ h => h)
  have h28 := has_of_sub hSelf 28 rfl rfl (fun _ _ _ _ h => h)
  have h29 := has_of_sub hSelf 29 rfl rfl (fun _ _ _ _ h => h)
  have h30 := has_of_sub hSelf 30 rfl rfl (fun _ _ _ _ h => h)
  have h31 := has_of_sub hSelf 31 rfl rfl (fun _ _ _ _ h => h)
  have h32 := has_of_sub hSelf 32 rfl rfl (fun _ _ _ _ h => h)
  have h33 := has_of_sub hSelf 33 rfl rfl (fun _ _ _ _ h => h)
  have h34 := has_of_sub hSelf 34 rfl rfl (fun _ _ _ _ h => h)
  intro fn hfn xs m Q X hspec
  simp only [bssl_mlkem_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mlkem_ct_memeq_mask_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 0 rfl hspec))
  · exact mlkem_ct_gt_u32_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 1 rfl hspec))
  · exact mlkem_reduce_once_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 2 rfl hspec))
  · exact mlkem_reduce_partial_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 3 rfl hspec))
  · exact mlkem_reduce_wp ro Γ Ψ h3 h2 xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 4 rfl hspec))
  · exact mlkem_ntt_layer_wp ro Γ Ψ h3 xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 5 rfl hspec))
  · exact bssl_mlkem_scalar_ntt_wp ro Γ Ψ h5 h4 xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 6 rfl hspec))
  · exact mlkem_inv_ntt_layer_wp ro Γ Ψ h3 xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 7 rfl hspec))
  · exact bssl_mlkem_scalar_inverse_ntt_wp ro Γ Ψ h7 h4 hZero xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 8 rfl hspec))
  · exact mlkem_scalar_add_wp ro Γ Ψ h2 xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 9 rfl hspec))
  · exact mlkem_scalar_sub_wp ro Γ Ψ h2 xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 10 rfl hspec))
  · exact mlkem_vec_mulcache_compute_wp ro Γ Ψ h4 xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 11 rfl hspec))
  · exact mlkem_scalar_mult_acc_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 12 rfl hspec))
  · exact mlkem_scalar_from_acc_wp ro Γ Ψ h4 xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 13 rfl hspec))
  · exact mlkem_matrix_mult_wp ro Γ Ψ h12 h13 hZero xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 14 rfl hspec))
  · exact mlkem_scalar_inner_product_wp ro Γ Ψ h12 h13 hZero xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 15 rfl hspec))
  · exact mlkem_sample_ntt_block_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 16 rfl hspec))
  · exact mlkem_matrix_expand_wp ro Γ Ψ hCpy hKInit hKAbs hKSqz h16 xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 17 rfl hspec))
  · exact mlkem_cbd_eta2_prf_wp ro Γ Ψ hCpy hKOne hZero xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 18 rfl hspec))
  · exact mlkem_compress_wp ro Γ Ψ h1 xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 19 rfl hspec))
  · exact mlkem_decompress_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 20 rfl hspec))
  · exact mlkem_scalar_encode_12_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 21 rfl hspec))
  · exact mlkem_scalar_decode_12_wp ro Γ Ψ h1 xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 22 rfl hspec))
  · exact mlkem_scalar_encode_10_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 23 rfl hspec))
  · exact mlkem_scalar_decode_10_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 24 rfl hspec))
  · exact mlkem_scalar_encode_4_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 25 rfl hspec))
  · exact mlkem_scalar_decode_4_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 26 rfl hspec))
  · exact mlkem_scalar_encode_1_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 27 rfl hspec))
  · exact mlkem_scalar_decode_1_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 28 rfl hspec))
  · exact mlkem_encrypt_cpa_wp ro Γ Ψ h18 h6 h11 h14 h8 h9 h19 h23 h15 h28 h20 h25 hZero xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 29 rfl hspec))
  · exact mlkem_decrypt_cpa_wp ro Γ Ψ h24 h20 h6 h11 h26 h15 h8 h10 h19 h27 hZero xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 30 rfl hspec))
  · exact bssl_mlkem768_generate_key_seed_wp ro Γ Ψ hCpy hKOne h17 h18 h6 h11 h14 h9 h21 hZero
      xs m Q X (table_hit rfl rfl rfl (table_miss_drop 31 rfl hspec))
  · exact bssl_mlkem768_parse_public_key_wp ro Γ Ψ h22 hCpy h17 hKOne xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 32 rfl hspec))
  · exact bssl_mlkem768_encap_entropy_wp ro Γ Ψ hCpy hKOne h29 hZero xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 33 rfl hspec))
  · exact bssl_mlkem768_decap_wp ro Γ Ψ h30 hCpy hKOne h29 hKInit hKAbs hKSqz h0 hZero xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 34 rfl hspec))
  · exact bssl_x25519_mlkem768_keygen_wp ro Γ Ψ h31 hCpy hXPub xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 35 rfl hspec))
  · exact bssl_x25519_mlkem768_encap_wp ro Γ Ψ h32 hX25519 h33 hXPub hZero xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 36 rfl hspec))
  · exact bssl_x25519_mlkem768_decap_wp ro Γ Ψ h34 hX25519 hZero xs m Q X
      (table_hit rfl rfl rfl (table_miss_drop 37 rfl hspec))

#assert_std3 specs_nodup
#assert_std3 specs_noExit
#assert_std3 specs_sigs
#assert_std3 bssl_mlkem_doit
#assert_std3 mlkem_ok

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
