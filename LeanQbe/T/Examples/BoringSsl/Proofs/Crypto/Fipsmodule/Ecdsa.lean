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
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.Ct
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_load_u64_le
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_store_u64_le
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_u8_to_u64x4
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_u64x4_to_u8
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_mul64_128
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_fe_lt_p256
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_ord_cond_sub5
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_ord_reduce_once
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_ord_add
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_ord_mul_mont
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_ord_sqr_n_mont
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_ord_inv0_mont
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_sha256_one_shot
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_hmac_sha256_k32
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.bssl_ecdsa_p256_pubkey_valid
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_der_parse_int32
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.bssl_ecdsa_sig_der_decode
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_der_write_int32
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.bssl_ecdsa_sig_der_encode
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_aff_to_jac_mont
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_p256_cmp_x_coordinate
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.bssl_ecdsa_verify_p256_fixed
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.bssl_ecdsa_verify_p256_sha256
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.bssl_ecdsa_sign_p256_fixed_nonce
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.bssl_ecdsa_sign_p256_sha256_nonce
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.bssl_ecdsa_sign_p256_sha256
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.bssl_x509_is_ecdsa_sha256_alg_seq
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.bssl_x509_is_p256_spki_alg_seq
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.bssl_ecdsa_tls13_verify_cv_body
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.bssl_ecdsa_tls13_build_cv_msg
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Canonical Upward-Only Proof Hub for `BoringSsl.Crypto.Fipsmodule.Ecdsa`

Re-exports all `30` per-function FrameCalc V2.9 WP proofs, the DOIT / `ObsSem.ct` /
`IsSmoothCTAlloc` security suite (`Ct`), `.rodata` packing soundness (`bssl_ecdsa_roOk`), and
whole-subsystem bundle soundness (`ecdsa_ok`) for `Src.Crypto.Fipsmodule.Ecdsa.Ecdsa`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt
open LeanQbe.T.Examples.FiatCrypto.P256
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

/-! ## 1. Spec Table Structural Certificates (`30/30` 1-to-1 Alignment) -/

public theorem specs_nodup (ro : RoState) :
    ((Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro).map SpecEntry.name).Nodup := by
  change (["ecdsa_load_u64_le", "ecdsa_store_u64_le", "ecdsa_u8_to_u64x4", "ecdsa_u64x4_to_u8",
    "ecdsa_mul64_128", "ecdsa_fe_lt_p256", "ecdsa_ord_cond_sub5", "ecdsa_ord_reduce_once",
    "ecdsa_ord_add", "ecdsa_ord_mul_mont", "ecdsa_ord_sqr_n_mont", "ecdsa_ord_inv0_mont",
    "ecdsa_sha256_one_shot", "ecdsa_hmac_sha256_k32", "bssl_ecdsa_p256_pubkey_valid",
    "ecdsa_der_parse_int32", "bssl_ecdsa_sig_der_decode", "ecdsa_der_write_int32",
    "bssl_ecdsa_sig_der_encode", "ecdsa_aff_to_jac_mont", "ecdsa_p256_cmp_x_coordinate",
    "bssl_ecdsa_verify_p256_fixed", "bssl_ecdsa_verify_p256_sha256",
    "bssl_ecdsa_sign_p256_fixed_nonce", "bssl_ecdsa_sign_p256_sha256_nonce",
    "bssl_ecdsa_sign_p256_sha256", "bssl_x509_is_ecdsa_sha256_alg_seq",
    "bssl_x509_is_p256_spki_alg_seq", "bssl_ecdsa_tls13_verify_cv_body",
    "bssl_ecdsa_tls13_build_cv_msg"] : List Sym).Nodup
  decide

public theorem specs_noExit (ro : RoState) :
    (Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro).all SpecEntry.noExit = true := rfl

public theorem specs_sigs (ro : RoState) :
    (Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro).map SpecEntry.sig =
      bssl_ecdsa_fns.map Fn.sig := rfl

public theorem bssl_ecdsa_fns_count : bssl_ecdsa_fns.length = 30 := rfl

/-! ## 2. Exact `.rodata` Byte-for-Byte Verification (`11/11` Constant Tables) -/

/-- Every `.rodata` layout extending `bssl_ecdsa_rodata` at non-null addresses satisfies
`EcdsaRoOk ro` (certifying byte-for-byte identity of all `11` C++0 `.rodata` tables against the
pure mathematical constants in `Ref.EcdsaP256`). -/
public theorem bssl_ecdsa_roOk {ro : RoState} {R_ext : Mem 64 → Prop}
    (hPack : (rodataMem ro.addr bssl_ecdsa_rodata ⋆ R_ext) ro.mem)
    (hNonNull : ∀ d ∈ bssl_ecdsa_rodata, ∀ p, ro.addr d.name = some p → p ≠ 0#64) :
    EcdsaRoOk ro := by
  have mk : ∀ (i : Nat) (hi : i < bssl_ecdsa_rodata.length) (nm : Sym) (bs : List UInt8),
      (bssl_ecdsa_rodata[i]'hi).name = nm →
      (bssl_ecdsa_rodata[i]'hi).evalBytes = bs →
      EcdsaRoHasBytes ro nm bs := by
    intro i hi nm bs hnm hbs
    have hmem : bssl_ecdsa_rodata[i]'hi ∈ bssl_ecdsa_rodata := List.getElem_mem hi
    obtain ⟨m1, m2, hu, hd, hm1, _⟩ := sep_iff.mp hPack
    obtain ⟨p, R1, hAddr, _, _, _, hAt⟩ := rodataMem_lookup hmem hm1
    rw [hnm] at hAddr
    rw [hbs] at hAt
    have hfull : (Eq (bs.At p) ⋆ (R1 ⋆ Eq m2)) ro.mem := by
      have hs : ((Eq (bs.At p) ⋆ R1) ⋆ Eq m2) ro.mem :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hAt, rfl⟩
      rwa [sep_assoc] at hs
    exact ⟨p, R1 ⋆ Eq m2, hAddr, hNonNull _ hmem p (by rwa [hnm]), hfull⟩
  exact
    { field    := mk 0  (by decide) "k_p256_field"        _ rfl (by decide)
      order    := mk 1  (by decide) "k_p256_order"        _ rfl (by decide)
      order_rr := mk 2  (by decide) "k_p256_order_rr"     _ rfl (by decide)
      field_r  := mk 3  (by decide) "k_p256_field_r"      _ rfl (by decide)
      field_rr := mk 4  (by decide) "k_p256_field_rr"     _ rfl (by decide)
      gen_le   := mk 5  (by decide) "k_p256_gen_le"       _ rfl (by decide)
      inv_p    := mk 6  (by decide) "k_ord_inv_p"         _ rfl (by decide)
      inv_i    := mk 7  (by decide) "k_ord_inv_i"         _ rfl (by decide)
      oid_ec   := mk 8  (by decide) "k_oid_ec_public_key" _ rfl (by decide)
      oid_p256 := mk 9  (by decide) "k_oid_prime256v1"    _ rfl (by decide)
      oid_sig  := mk 10 (by decide) "k_oid_ecdsa_sha256"  _ rfl (by decide) }

/-! ## 3. Whole-Subsystem Bundle Soundness (`30/30` Functions) -/

private theorem table_hit {e : SpecEntry} {rest : List SpecEntry} {fn : Fn}
    (hn : e.name = fn.name) (ha : e.as = fn.as) (hr : e.rs = fn.rs)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Env.ofTable (e :: rest) fn.name fn.as fn.rs xs m Q X) :
    e.cast ha hr xs m Q X :=
  h.elim (fun ⟨_, h⟩ => h) (fun ⟨hne, _⟩ => absurd ⟨hn, ha, hr⟩ hne)

private theorem table_miss {e : SpecEntry} {rest : List SpecEntry} {fn : Fn}
    (hne : (e.name == fn.name) = false) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    {X : XPost} (h : Env.ofTable (e :: rest) fn.name fn.as fn.rs xs m Q X) :
    Env.ofTable rest fn.name fn.as fn.rs xs m Q X :=
  h.elim (fun ⟨h1, _⟩ => by simp [h1.1] at hne) (fun ⟨_, h2⟩ => h2)

private theorem ofTable_get {es : List SpecEntry} (hnodup : (es.map SpecEntry.name).Nodup)
    (i : Nat) (hi : i < es.length) {fn : Fn}
    (hn : (es[i]'hi).name = fn.name) (ha : (es[i]'hi).as = fn.as) (hr : (es[i]'hi).rs = fn.rs)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Env.ofTable es fn.name fn.as fn.rs xs m Q X) :
    (es[i]'hi).cast ha hr xs m Q X := by
  induction es generalizing i with
  | nil => simp at hi
  | cons e rest ih =>
    cases i with
    | zero => exact table_hit hn ha hr h
    | succ i =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      have hne : e.name ≠ fn.name := fun he => hnodup.1 (by
        rw [he, ← hn]
        exact List.mem_map.mpr ⟨rest[i]'(by simp at hi; omega), List.getElem_mem _, rfl⟩)
      exact ih hnodup.2 i (by simp at hi; omega) hn ha hr
        (table_miss (beq_eq_false_iff_ne.mpr hne) h)

/-- External callee contracts required by `bssl_ecdsa_fns` (all already verified in
`Proofs.Lib.Base`, `Proofs.Crypto.Mem`, `Proofs.Crypto.Bytestring.Cbs`, and
`Proofs.Crypto.Fipsmodule.Digest.Digests`). -/
public structure EcdsaExtEnvOk (ro : RoState) (Γ : Env) : Prop where
  p256Mul : Γ.Has "p256_mul" p256MulSpec
  p256Sqr : Γ.Has "p256_sqr" p256SqrSpec
  p256Selectznz : Γ.Has "p256_selectznz" p256SelectznzSpec
  p256PointAdd : Γ.Has "p256_point_add" p256PointAddSpec
  p256PointOnCurve : Γ.Has "p256_point_on_curve" p256PointOnCurveSpec
  p256ScalarValid : Γ.Has "p256_scalar_valid" p256ScalarValidSpec
  p256Be32Swap : Γ.Has "p256_be32_swap" p256Be32SwapSpec
  p256ScalarmultChecked : Γ.Has "p256_scalarmult_checked" p256ScalarmultCheckedSpec
  p256KeygenSec1 : Γ.Has "p256_keygen_sec1" p256KeygenSec1Spec_wp
  memcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)
  memzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec
  ctMemeq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro)
  ctZeroMask : Γ.Has "bssl_ct_zero_mask" bsslCtZeroMaskSpec
  cbsInit : Γ.Has "bssl_cbs_init" bsslCbsInitSpec
  sha256Init : Γ.Has "bssl_md_sha256_init" bsslMdSha256InitSpec
  sha256Update : Γ.Has "bssl_md_sha256_update" (bsslMdSha256UpdateSpec ro)
  sha256Final : Γ.Has "bssl_md_sha256_final" bsslMdSha256FinalSpec

/-- Subsystem bundle soundness: every function in `Src.Crypto.Fipsmodule.Ecdsa.Ecdsa.bssl_ecdsa_fns`
(`30/30` functions) satisfies its canonical contract in
`Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro` under any environment `Γ` providing the verified
external CryptoBase/Mem/Cbs/Digests contracts (`EcdsaExtEnvOk`) and the ECDSA spec table. -/
public theorem ecdsa_ok (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hExt : EcdsaExtEnvOk ro Γ)
    (hSelf : ∀ e ∈ Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro,
      Γ.Has e.name e.spec) :
    ∀ fn ∈ bssl_ecdsa_fns, ∀ xs m Q X,
      Env.ofTable (Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro) fn.name fn.as fn.rs xs m Q X →
      Func.wpRoInd ro Γ Ψ fn.body xs m Q X := by
  have hlen : (Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro).length = 30 := rfl
  have hnd := specs_nodup ro
  have hasSelf : ∀ (i : Nat) (hi : i < (Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro).length),
      Γ.Has ((Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro)[i]'hi).name
        ((Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro)[i]'hi).spec :=
    fun i hi => hSelf _ (List.getElem_mem hi)
  have h0  := hasSelf 0  (by rw [hlen]; decide)
  have h1  := hasSelf 1  (by rw [hlen]; decide)
  have h2  := hasSelf 2  (by rw [hlen]; decide)
  have h3  := hasSelf 3  (by rw [hlen]; decide)
  have h4  := hasSelf 4  (by rw [hlen]; decide)
  have h5  := hasSelf 5  (by rw [hlen]; decide)
  have h6  := hasSelf 6  (by rw [hlen]; decide)
  have h7  := hasSelf 7  (by rw [hlen]; decide)
  have h8  := hasSelf 8  (by rw [hlen]; decide)
  have h9  := hasSelf 9  (by rw [hlen]; decide)
  have h10 := hasSelf 10 (by rw [hlen]; decide)
  have h11 := hasSelf 11 (by rw [hlen]; decide)
  have h12 := hasSelf 12 (by rw [hlen]; decide)
  have h13 := hasSelf 13 (by rw [hlen]; decide)
  have h14 := hasSelf 14 (by rw [hlen]; decide)
  have h15 := hasSelf 15 (by rw [hlen]; decide)
  have h16 := hasSelf 16 (by rw [hlen]; decide)
  have h17 := hasSelf 17 (by rw [hlen]; decide)
  have h18 := hasSelf 18 (by rw [hlen]; decide)
  have h19 := hasSelf 19 (by rw [hlen]; decide)
  have h20 := hasSelf 20 (by rw [hlen]; decide)
  have h21 := hasSelf 21 (by rw [hlen]; decide)
  have h22 := hasSelf 22 (by rw [hlen]; decide)
  have h23 := hasSelf 23 (by rw [hlen]; decide)
  have h25 := hasSelf 25 (by rw [hlen]; decide)
  intro fn hfn xs m Q X hspec
  simp only [bssl_ecdsa_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ecdsa_load_u64_le_wp ro Γ Ψ xs m Q X
      (ofTable_get hnd 0 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact ecdsa_store_u64_le_wp ro Γ Ψ xs m Q X
      (ofTable_get hnd 1 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact ecdsa_u8_to_u64x4_wp ro Γ Ψ h0 xs m Q X
      (ofTable_get hnd 2 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact ecdsa_u64x4_to_u8_wp ro Γ Ψ h1 xs m Q X
      (ofTable_get hnd 3 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact ecdsa_mul64_128_wp ro Γ Ψ xs m Q X
      (ofTable_get hnd 4 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact ecdsa_fe_lt_p256_wp ro Γ Ψ xs m Q X
      (ofTable_get hnd 5 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact ecdsa_ord_cond_sub5_wp ro Γ Ψ hExt.memzero xs m Q X
      (ofTable_get hnd 6 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact ecdsa_ord_reduce_once_wp ro Γ Ψ h6 hExt.memzero xs m Q X
      (ofTable_get hnd 7 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact ecdsa_ord_add_wp ro Γ Ψ h6 hExt.memzero xs m Q X
      (ofTable_get hnd 8 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact ecdsa_ord_mul_mont_wp ro Γ Ψ h4 h6 hExt.memzero xs m Q X
      (ofTable_get hnd 9 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact ecdsa_ord_sqr_n_mont_wp ro Γ Ψ h9 xs m Q X
      (ofTable_get hnd 10 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact ecdsa_ord_inv0_mont_wp ro Γ Ψ h10 h9 hExt.memzero xs m Q X
      (ofTable_get hnd 11 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact ecdsa_sha256_one_shot_wp ro Γ Ψ hExt.sha256Init hExt.sha256Update hExt.sha256Final
      xs m Q X (ofTable_get hnd 12 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact ecdsa_hmac_sha256_k32_wp ro Γ Ψ hExt.sha256Init hExt.sha256Update hExt.sha256Final
      hExt.memzero xs m Q X (ofTable_get hnd 13 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact bssl_ecdsa_p256_pubkey_valid_wp ro Γ Ψ hExt.p256Be32Swap h2 h5 hExt.p256PointOnCurve
      xs m Q X (ofTable_get hnd 14 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact ecdsa_der_parse_int32_wp ro Γ Ψ hExt.memzero hExt.memcpy xs m Q X
      (ofTable_get hnd 15 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact bssl_ecdsa_sig_der_decode_wp ro Γ Ψ hExt.cbsInit h15 hExt.p256Be32Swap
      hExt.p256ScalarValid hExt.memcpy xs m Q X
      (ofTable_get hnd 16 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact ecdsa_der_write_int32_wp ro Γ Ψ hExt.memcpy xs m Q X
      (ofTable_get hnd 17 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact bssl_ecdsa_sig_der_encode_wp ro Γ Ψ hExt.p256Be32Swap hExt.p256ScalarValid h17
      hExt.memcpy xs m Q X (ofTable_get hnd 18 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact ecdsa_aff_to_jac_mont_wp ro Γ Ψ h3 hExt.memzero hExt.p256Mul hExt.p256Selectznz
      xs m Q X (ofTable_get hnd 19 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact ecdsa_p256_cmp_x_coordinate_wp ro Γ Ψ hExt.memzero hExt.ctMemeq hExt.p256Sqr
      hExt.p256Mul h2 h5 h3 xs m Q X
      (ofTable_get hnd 20 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact bssl_ecdsa_verify_p256_fixed_wp ro Γ Ψ h14 hExt.p256Be32Swap hExt.p256ScalarValid
      h2 h7 h11 h9 h3 hExt.p256ScalarmultChecked h19 hExt.p256PointAdd h20 xs m Q X
      (ofTable_get hnd 21 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact bssl_ecdsa_verify_p256_sha256_wp ro Γ Ψ h16 h12 h21 xs m Q X
      (ofTable_get hnd 22 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact bssl_ecdsa_sign_p256_fixed_nonce_wp ro Γ Ψ hExt.p256Be32Swap hExt.p256ScalarValid
      hExt.p256KeygenSec1 h2 h7 h3 h9 h8 h11 hExt.ctZeroMask hExt.memcpy hExt.memzero xs m Q X
      (ofTable_get hnd 23 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact bssl_ecdsa_sign_p256_sha256_nonce_wp ro Γ Ψ h12 h23 h18 hExt.memzero xs m Q X
      (ofTable_get hnd 24 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact bssl_ecdsa_sign_p256_sha256_wp ro Γ Ψ hExt.p256Be32Swap hExt.p256ScalarValid
      hExt.memzero h12 h2 h7 h3 hExt.memcpy h13 h23 h18 xs m Q X
      (ofTable_get hnd 25 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact bssl_x509_is_ecdsa_sha256_alg_seq_wp ro Γ Ψ hExt.ctMemeq xs m Q X
      (ofTable_get hnd 26 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact bssl_x509_is_p256_spki_alg_seq_wp ro Γ Ψ hExt.ctMemeq xs m Q X
      (ofTable_get hnd 27 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact bssl_ecdsa_tls13_verify_cv_body_wp ro Γ Ψ h22 xs m Q X
      (ofTable_get hnd 28 (by rw [hlen]; decide) rfl rfl rfl hspec)
  · exact bssl_ecdsa_tls13_build_cv_msg_wp ro Γ Ψ h25 hExt.memzero xs m Q X
      (ofTable_get hnd 29 (by rw [hlen]; decide) rfl rfl rfl hspec)

#assert_std3 specs_nodup
#assert_std3 specs_noExit
#assert_std3 specs_sigs
#assert_std3 bssl_ecdsa_fns_count
#assert_std3 bssl_ecdsa_roOk
#assert_std3 ecdsa_ok

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
