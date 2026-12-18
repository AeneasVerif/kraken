/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Hmac
public import LeanQbe.T.Examples.BoringSsl.Proofs.FullM7M6Spec
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecordM7b
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.BioSsl
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13M7Adapters
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.LimbGrind
import LeanQbe.T.Examples.Bignum
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed `644`-Function BoringSSL M7 Capability Bundles (`Proofs.FullM7Caps`)

Exports verified capability bundles on `bsslTls13M7Env Ψ ro` for EVERY M6 + M7 subsystem
(`<= std3`, `0` `public section`, `0` `sorry`, `0` mock callees, `0` `MainLinkGen` dependency so
every `#assert_std3` guard runs cleanly):
- `bsslTls13M7Env_has_p384` (`FiatCrypto.P384Ecc` SEC1 & core curve suite)
- `bsslTls13M7Env_has_ecdsa` (`30/30` FIPS 186-4 ECDSA-P256 functions)
- `bsslTls13M7Env_has_keccak` (`12/12` Keccak-f[1600] / SHA-3 / SHAKE functions)
- `bsslTls13M7Env_has_mlkem` (`38/38` FIPS 203 ML-KEM-768 + RFC 10024 `X25519MLKEM768`)
- `bsslTls13M7Env_has_rsapss` (Montgomery RSA-PSS + TLS 1.3 CV `0x0804`/`0x0805`/`0x0806`)
- `bsslTls13M7Env_has_webpki` (RFC 5280/6125 WebPKI X.509 + mixed Ed25519/ECDSA-P256 verify)
- `bsslTls13M7Env_has_tls_record_m7b` (99.5% stack-reduced in-place record seal & open)
- `bsslTls13M7Env_has_m7_adapters` (`8/8` capacity-guarded & ECDSA link adapters)
- `bsslTls13M7Env_has_ssl_lib` (M7-B BIO-driven `SSL_*` API, CSPRNG fail-closed hooks, feeders)
- `bsslTls13M7Env_has_bio_ssl` (`7/7` `BIO_f_ssl` filter BIO functions)
- `bsslTls13M7Env_has_psk_mtls` (RFC 8446 §4.2.11 PSK resumption, NST, & mTLS suite).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Caps

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.Bignum LeanQbe.T.Examples.FiatCrypto LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Full
open LeanQbe.T.Examples.BoringSsl.Src.FullM7
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Base
open LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Hmac
open LeanQbe.T.Examples.BoringSsl.Proofs.FullM7M6Spec
open scoped LeanQbe.T.FC

export LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Base
  (bsslTls13M7Env bsslTls13M7Mod_ok_core bsslTls13M7Env_has_of_wp
   bsslTls13M7Env_has_cryptoBase bsslTls13M7Env_has_p384 bsslTls13M7Env_has_specMono)
export LeanQbe.T.Examples.BoringSsl.Proofs.FullM7M6Spec
  (BsslM7CoreRoOk BsslM7VtableCodeOk BsslM7M6CoreDeps BsslM7M6TlsDeps)

/-! ## 1. M7 `.rodata` & Vtable Dispatch Bundles (`BsslM7RoOk`, `BsslM7VtableCodeOk`) -/

/-- Complete `.rodata` / `.data.rel.ro` preconditions for the closed `644`-function M7 module. -/
public structure BsslM7RoOk (ro : RoState) : Prop where
  m6 : BsslM7CoreRoOk ro
  ecdsa : Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.EcdsaRoOk ro
  webpki : Proofs.Crypto.X509.WebPki.WebPkiRo ro
  pskMtls : Proofs.Ssl.Tls13PskMtls.Tls13PskMtlsRo ro
  hrrRand : ∃ (pHrr : BitVec 64) (R_ro : Mem 64 → Prop),
    ro.addr "k_ssl_hrr_random" = some pHrr ∧
    (Eq (Ref.kHelloRetryRequest.At pHrr) ⋆ R_ro) ro.mem

/-- Concrete M7 signature oracle backed by verified Ed25519 (`Spec.ed25519VerifySpec`) and verified
FIPS 186-4 ECDSA-P256 (`Ref.ecdsaP256VerifyFixed` over `Sha256.sha256Digest`). -/
@[expose] public def bsslM7SigOracle : Ref.WebPki.SigOracle :=
  { verifyEd25519 := Spec.ed25519VerifySpec
    verifyEcdsaP256 := fun pub tbs rs =>
      Ref.ecdsaP256VerifyFixed pub (Crypto.Sha256.sha256Digest tbs) rs }

/-- `ro`-disjoint wrapper around `bsslX509VerifyCertSigSpec` for closed-module linking with
`bssl_ecdsa_p256_verify_raw` (`bssl_ecdsa_verify_p256_fixed`). -/
@[expose] public def bsslX509VerifyCertSigM7Spec (ro : RoState) :
    Spec [i64, i64, i8, i64] [i32] :=
  fun a m Q X =>
    m.inter ro.mem = ∅ ∧
    Spec.Crypto.X509.WebPki.bsslX509VerifyCertSigSpec ro bsslM7SigOracle a m Q X

/-! ## 2. Local Helpers & CryptoBase Selectors -/

private theorem m7_has_c0 {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {g : Fn} (hg : g ∈ bsslTls13M7Fns) {S : Spec g.as g.rs}
    (hwp : ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro (bsslTls13M7Env Ψ ro) (Ψ ro) g.body xs m Q X) :
    (bsslTls13M7Env Ψ ro).Has g.name S :=
  bsslTls13M7Env_has_of_wp hg hwp

private theorem m7_has_base {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {fn : Fn} (hM6 : fn ∈ bsslCryptoBaseFns) {S : Spec fn.as fn.rs}
    (hEq : bsslCryptoBaseEnv fn.name fn.as fn.rs = S) :
    (bsslTls13M7Env Ψ ro).Has fn.name S := by
  have h0 := bsslTls13M7Env_has_cryptoBase Ψ ro fn (List.mem_append_left _ hM6)
  have hni : fn.name ∉ bsslP384Names := by
    have hnd : (bsslCryptoBaseFns.map Fn.name ++ bsslP384Names).Nodup :=
      listNodup_nodup (by t_kernel_rfl)
    exact fun hx => (List.nodup_append.mp hnd).2.2 fn.name (List.mem_map_of_mem hM6) fn.name hx rfl
  have hE : bsslM7CryptoBaseEnv fn.name fn.as fn.rs = S := by
    dsimp only [bsslM7CryptoBaseEnv]; rw [ite_eq_right hni, hEq]
  rwa [hE] at h0

private theorem ofTable_of_forall {tbl : List SpecEntry} {Γ : Env}
    (h : ∀ e ∈ tbl, ∀ xs m Q X, e.eff xs m Q X → e.spec xs m Q X)
    (hSelf : ∀ e ∈ tbl, Γ.Has e.name e.spec) :
    ∀ f as rs xs m Q X, Env.ofTable tbl f as rs xs m Q X → Γ f as rs xs m Q X := by
  induction tbl with
  | nil => intro _ _ _ _ _ _ _ hf; exact False.elim hf
  | cons e rest ih =>
    intro f as rs xs m Q X hf
    rcases hf with ⟨⟨rfl, rfl, rfl⟩, hc⟩ | ⟨_, hr⟩
    · exact hSelf e List.mem_cons_self xs m Q X (h e List.mem_cons_self xs m Q X hc)
    · exact ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
        (fun e' he' => hSelf e' (List.mem_cons_of_mem _ he')) f as rs xs m Q X hr

local macro "mem_list" : tactic =>
  `(tactic| repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

private theorem eff_nil :
    ∀ e ∈ ([] : List SpecEntry), ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X :=
  fun _ h => nomatch h

private theorem eff_cons {e₀ : SpecEntry} {rest : List SpecEntry}
    (h0 : ∀ xs m Q X, e₀.spec xs m Q X → e₀.eff xs m Q X)
    (hr : ∀ e ∈ rest, ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X) :
    ∀ e ∈ e₀ :: rest, ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X :=
  fun _ h => (List.mem_cons.mp h).elim (fun h1 => h1 ▸ h0) (hr _)

private theorem spec_nil :
    ∀ e ∈ ([] : List SpecEntry), ∀ xs m Q X, e.eff xs m Q X → e.spec xs m Q X :=
  fun _ h => nomatch h

private theorem spec_cons {e₀ : SpecEntry} {rest : List SpecEntry}
    (h0 : ∀ xs m Q X, e₀.eff xs m Q X → e₀.spec xs m Q X)
    (hr : ∀ e ∈ rest, ∀ xs m Q X, e.eff xs m Q X → e.spec xs m Q X) :
    ∀ e ∈ e₀ :: rest, ∀ xs m Q X, e.eff xs m Q X → e.spec xs m Q X :=
  fun _ h => (List.mem_cons.mp h).elim (fun h1 => h1 ▸ h0) (hr _)

local macro "xindep_eff" : tactic =>
  `(tactic| repeat first | exact eff_nil | (apply eff_cons; (intro _ _ _ _ hs; exact hs)))

local macro "xindep_spec" : tactic =>
  `(tactic| repeat first | exact spec_nil | (apply spec_cons; (intro _ _ _ _ hs; exact hs)))

/-! ## 3. M7 Crypto Capability Bundles (`Ecdsa`, `Keccak`, `MlKem`, `RsaPss`) -/

private theorem m7_has_p256 {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (fn : Fn) (h : fn ∈ P256Ecc.p256BsslFns := by
      dsimp only [P256Ecc.p256BsslFns, P256Ecc.p256EccMod, List.append]; mem_list) :
    (bsslTls13M7Env Ψ ro).Has fn.name (P256Ecc.p256BsslEnv fn.name fn.as fn.rs) := by
  have hm : fn ∈ bsslCryptoBaseFns := by
    simp only [bsslCryptoBaseFns, List.mem_append, h, or_true]
  have hnd : (bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames ++
      bsslX25519Names ++ bsslSha512ExtraNames ++ bsslEd25519ExtraNames ++ bsslP256Names).Nodup :=
    listNodup_nodup (by t_kernel_rfl)
  have hni : fn.name ∉ bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames ++
      bsslX25519Names ++ bsslSha512ExtraNames ++ bsslEd25519ExtraNames :=
    fun hx => (List.nodup_append.mp hnd).2.2 fn.name hx fn.name (List.mem_map_of_mem h) rfl
  simp only [List.mem_append, not_or] at hni
  exact m7_has_base hm (by dsimp only [bsslCryptoBaseEnv, bsslDispatch8]; simp [hni])

private theorem m7_has_x25519 {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (fn : Fn) (h : fn ∈ X25519.x25519BsslFns := by
      dsimp only [X25519.x25519BsslFns, X25519.x25519Mod, List.append]; mem_list) :
    (bsslTls13M7Env Ψ ro).Has fn.name (X25519.x25519BsslEnv fn.name fn.as fn.rs) := by
  have hm : fn ∈ bsslCryptoBaseFns := by
    simp only [bsslCryptoBaseFns, List.mem_append, h, true_or, or_true]
  have hnd : (bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames ++
      bsslX25519Names).Nodup := listNodup_nodup (by t_kernel_rfl)
  have hni : fn.name ∉ bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames :=
    fun hx => (List.nodup_append.mp hnd).2.2 fn.name hx fn.name (List.mem_map_of_mem h) rfl
  simp only [List.mem_append, not_or] at hni
  have hmx : fn.name ∈ bsslX25519Names := List.mem_map_of_mem h
  exact m7_has_base hm (by dsimp only [bsslCryptoBaseEnv, bsslDispatch8]; simp [hni, hmx])

private theorem m7_has_sha512ext {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (fn : Fn) (h : fn ∈ bsslSha512ExtraFns := by dsimp only [bsslSha512ExtraFns]; mem_list) :
    (bsslTls13M7Env Ψ ro).Has fn.name (Sha512.Ctx.sha512CtxEnv fn.name fn.as fn.rs) := by
  have hm : fn ∈ bsslCryptoBaseFns := by
    simp only [bsslCryptoBaseFns, List.mem_append, h, true_or, or_true]
  have hnd : (bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames ++
      bsslX25519Names ++ bsslSha512ExtraNames).Nodup := listNodup_nodup (by t_kernel_rfl)
  have hni : fn.name ∉ bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames ++
      bsslX25519Names :=
    fun hx => (List.nodup_append.mp hnd).2.2 fn.name hx fn.name (List.mem_map_of_mem h) rfl
  simp only [List.mem_append, not_or] at hni
  have hms : fn.name ∈ bsslSha512ExtraNames := List.mem_map_of_mem h
  exact m7_has_base hm (by dsimp only [bsslCryptoBaseEnv, bsslDispatch8]; simp [hni, hms])

private theorem m7_has_sha384_k {Ψ : RoState → CodeSpecEnv} {ro : RoState} :
    (bsslTls13M7Env Ψ ro).Has "sha512_init_k" Sha384.sha512InitKSpec := by
  have hfn : Sha512.sha512InitKFn ∈ Sha384.boringSha384Fns := by
    dsimp only [Sha384.boringSha384Fns]; mem_list
  have hm : Sha512.sha512InitKFn ∈ bsslCryptoBaseFns := by
    simp only [bsslCryptoBaseFns, List.mem_append, hfn, true_or, or_true]
  have hnd : (bsslHmacNames ++ bsslSha384Names).Nodup := listNodup_nodup (by t_kernel_rfl)
  have hni : Sha512.sha512InitKFn.name ∉ bsslHmacNames :=
    fun hx => (List.nodup_append.mp hnd).2.2 _ hx _ (List.mem_map_of_mem hfn) rfl
  have hms : Sha512.sha512InitKFn.name ∈ bsslSha384Names := List.mem_map_of_mem hfn
  have h0 := m7_has_base (Ψ := Ψ) (ro := ro) (S := Sha384.boringSha384Env Sha512.sha512InitKFn.name
    Sha512.sha512InitKFn.as Sha512.sha512InitKFn.rs) hm (by
    dsimp only [bsslCryptoBaseEnv, bsslDispatch8]; rw [ite_eq_right hni, ite_eq_left hms])
  intro xs m Q X hS
  exact h0 xs m Q X (Sha384.boringSha384Env_sat.has_of_noExit_false
    (by dsimp only [Sha384.boringSha384SpecTbl]; mem_list) rfl xs m Q X hS)

/-- Capability bundle for ALL `30/30` ECDSA-P256 functions (`Src.Crypto.Fipsmodule.Ecdsa.Ecdsa`)
inside `bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Env_has_ecdsa (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hM6 : BsslM7M6CoreDeps Ψ ro) :
    ∀ e ∈ Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro, (bsslTls13M7Env Ψ ro).Has e.name e.spec := by
  refine promote_bundle_table (fns := Src.Crypto.Fipsmodule.Ecdsa.Ecdsa.bssl_ecdsa_fns)
    (tbl := Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro)
    (Proofs.Crypto.Fipsmodule.Ecdsa.specs_sigs ro)
    (Proofs.Crypto.Fipsmodule.Ecdsa.specs_nodup ro)
    (by dsimp only [Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs]; xindep_eff)
    ⟨bsslM7CryptoBaseFns ++ bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns ++
        Src.Ssl.TlsRecordM7b.bssl_tls_record_m7b_fns ++ Src.Full.bssl_hs_prim_fns ++
        Src.Full.bssl_hs_enc_fns ++ Src.Crypto.Curve25519.Curve25519.bssl_curve25519_fns,
      [Src.Ssl.Tls13M7Adapters.bssl_ecdsa_p256_verify_raw, Src.Ssl.SslX509.hs_read_u16] ++
        Src.Crypto.X509.WebPki.bssl_webpki_fns ++ bsslM7X509LegacyFns ++
        Src.Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_fns ++
        Src.Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem_fns ++
        Src.Crypto.Fipsmodule.Rsa.RsaPss.bssl_rsa_pss_fns ++ bsslM7HsFsmRestFns ++
        bssl_wire_fns ++ Src.Full.bssl_srv_ch_fns ++ Src.Full.bssl_srv_flight_fns ++
        Src.Full.bssl_srv_fsm_fns ++ bsslM7CapAdapterFns ++ Src.Ssl.SslLib.bssl_ssl_lib_fns ++
        Src.Ssl.BioSsl.bssl_bio_ssl_fns ++ Src.Ssl.Tls13PskMtls.bssl_psk_mtls_all_fns,
      by simp only [bsslTls13M7Fns, bsslM7C0ppFns, List.append_assoc]⟩
    fun Γ hUp hSelf => ?_
  let up {nm as rs} {S : Spec as rs} (h : (bsslTls13M7Env Ψ ro).Has nm S) : Γ.Has nm S :=
    fun xs m Q X hS => hUp nm as rs xs m Q X (h xs m Q X hS)
  exact Proofs.Crypto.Fipsmodule.Ecdsa.ecdsa_ok ro Γ (Ψ ro)
    { p256Mul := up (m7_has_p256 P256.p256MulFn)
      p256Sqr := up (m7_has_p256 P256.p256SqrFn)
      p256Selectznz := up (m7_has_p256 P256.p256SelectznzFn)
      p256PointAdd := up (m7_has_p256 P256Ecc.p256PointAddFn)
      p256PointOnCurve := up (m7_has_p256 P256Ecc.p256PointOnCurveFn)
      p256ScalarValid := up (m7_has_p256 P256Ecc.p256ScalarValidFn)
      p256Be32Swap := up (m7_has_p256 P256Ecc.p256Be32SwapFn)
      p256ScalarmultChecked := up (m7_has_p256 P256Ecc.p256ScalarmultCheckedFn)
      p256KeygenSec1 := up (m7_has_p256 P256Ecc.p256KeygenSec1Fn)
      memcpy := up hM6.memcpy, memzero := up hM6.memzero, ctMemeq := up hM6.ctMemeq,
      ctZeroMask := up hM6.ctZeroMask, cbsInit := up hM6.cbsInit, sha256Init := up hM6.sha256Init,
      sha256Update := up hM6.sha256Update, sha256Final := up hM6.sha256Final }
    hSelf

/-- Capability bundle for ALL `12/12` Keccak / SHA-3 / SHAKE functions inside `bsslTls13M7Env`. -/
public theorem bsslTls13M7Env_has_keccak (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hM6 : BsslM7M6CoreDeps Ψ ro) :
    ∀ e ∈ Spec.Crypto.Fipsmodule.Keccak.Keccak.specs ro,
      (bsslTls13M7Env Ψ ro).Has e.name e.spec := by
  refine promote_bundle_table (fns := Src.Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_fns)
    (tbl := Spec.Crypto.Fipsmodule.Keccak.Keccak.specs ro)
    (Proofs.Crypto.Fipsmodule.Keccak.Keccak.specs_sigs ro)
    (Proofs.Crypto.Fipsmodule.Keccak.Keccak.specs_nodup ro)
    (by dsimp only [Spec.Crypto.Fipsmodule.Keccak.Keccak.specs]; xindep_eff)
    ⟨bsslM7CryptoBaseFns ++ bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns ++
        Src.Ssl.TlsRecordM7b.bssl_tls_record_m7b_fns ++ Src.Full.bssl_hs_prim_fns ++
        Src.Full.bssl_hs_enc_fns ++ Src.Crypto.Curve25519.Curve25519.bssl_curve25519_fns ++
        Src.Crypto.Fipsmodule.Ecdsa.Ecdsa.bssl_ecdsa_fns ++
        [Src.Ssl.Tls13M7Adapters.bssl_ecdsa_p256_verify_raw, Src.Ssl.SslX509.hs_read_u16] ++
        Src.Crypto.X509.WebPki.bssl_webpki_fns ++ bsslM7X509LegacyFns,
      Src.Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem_fns ++
        Src.Crypto.Fipsmodule.Rsa.RsaPss.bssl_rsa_pss_fns ++ bsslM7HsFsmRestFns ++
        bssl_wire_fns ++ Src.Full.bssl_srv_ch_fns ++ Src.Full.bssl_srv_flight_fns ++
        Src.Full.bssl_srv_fsm_fns ++ bsslM7CapAdapterFns ++ Src.Ssl.SslLib.bssl_ssl_lib_fns ++
        Src.Ssl.BioSsl.bssl_bio_ssl_fns ++ Src.Ssl.Tls13PskMtls.bssl_psk_mtls_all_fns,
      by simp only [bsslTls13M7Fns, bsslM7C0ppFns, List.append_assoc]⟩
    fun Γ hUp hSelf => ?_
  have hs : ∀ (k : Nat) (hk : k < (Spec.Crypto.Fipsmodule.Keccak.Keccak.specs ro).length),
      Γ.Has ((Spec.Crypto.Fipsmodule.Keccak.Keccak.specs ro)[k]'hk).name
        ((Spec.Crypto.Fipsmodule.Keccak.Keccak.specs ro)[k]'hk).spec :=
    fun k hk => hSelf _ (List.getElem_mem hk)
  exact Proofs.Crypto.Fipsmodule.Keccak.Keccak.keccak_ok ro Γ (Ψ ro)
    (hs 0 (by simp [Spec.Crypto.Fipsmodule.Keccak.Keccak.specs]))
    (hs 1 (by simp [Spec.Crypto.Fipsmodule.Keccak.Keccak.specs]))
    (hs 2 (by simp [Spec.Crypto.Fipsmodule.Keccak.Keccak.specs]))
    (hs 3 (by simp [Spec.Crypto.Fipsmodule.Keccak.Keccak.specs]))
    (hs 4 (by simp [Spec.Crypto.Fipsmodule.Keccak.Keccak.specs]))
    (hs 5 (by simp [Spec.Crypto.Fipsmodule.Keccak.Keccak.specs]))
    (hs 6 (by simp [Spec.Crypto.Fipsmodule.Keccak.Keccak.specs]))
    (hs 7 (by simp [Spec.Crypto.Fipsmodule.Keccak.Keccak.specs]))
    (hs 8 (by simp [Spec.Crypto.Fipsmodule.Keccak.Keccak.specs]))
    (hs 9 (by simp [Spec.Crypto.Fipsmodule.Keccak.Keccak.specs]))
    (hs 10 (by simp [Spec.Crypto.Fipsmodule.Keccak.Keccak.specs]))
    (fun xs m Q X hS => hUp _ _ _ xs m Q X (hM6.memzero xs m Q X hS))

/-- Capability bundle for ALL `38/38` FIPS 203 ML-KEM-768 + RFC 10024 `X25519MLKEM768` functions
inside `bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Env_has_mlkem (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hM6 : BsslM7M6CoreDeps Ψ ro) :
    ∀ e ∈ Spec.Crypto.Fipsmodule.MlKem.MlKem.specs ro, (bsslTls13M7Env Ψ ro).Has e.name e.spec := by
  have hK := bsslTls13M7Env_has_keccak Ψ ro hM6
  have hKAt : ∀ (k : Nat) (hk : k < (Spec.Crypto.Fipsmodule.Keccak.Keccak.specs ro).length),
      (bsslTls13M7Env Ψ ro).Has ((Spec.Crypto.Fipsmodule.Keccak.Keccak.specs ro)[k]'hk).name
        ((Spec.Crypto.Fipsmodule.Keccak.Keccak.specs ro)[k]'hk).spec :=
    fun k hk => hK _ (List.getElem_mem hk)
  refine promote_bundle_table (fns := Src.Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem_fns)
    (tbl := Spec.Crypto.Fipsmodule.MlKem.MlKem.specs ro)
    (Proofs.Crypto.Fipsmodule.MlKem.MlKem.specs_sigs ro)
    (Proofs.Crypto.Fipsmodule.MlKem.MlKem.specs_nodup ro)
    (by dsimp only [Spec.Crypto.Fipsmodule.MlKem.MlKem.specs]; xindep_eff)
    ⟨bsslM7CryptoBaseFns ++ bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns ++
        Src.Ssl.TlsRecordM7b.bssl_tls_record_m7b_fns ++ Src.Full.bssl_hs_prim_fns ++
        Src.Full.bssl_hs_enc_fns ++ Src.Crypto.Curve25519.Curve25519.bssl_curve25519_fns ++
        Src.Crypto.Fipsmodule.Ecdsa.Ecdsa.bssl_ecdsa_fns ++
        [Src.Ssl.Tls13M7Adapters.bssl_ecdsa_p256_verify_raw, Src.Ssl.SslX509.hs_read_u16] ++
        Src.Crypto.X509.WebPki.bssl_webpki_fns ++ bsslM7X509LegacyFns ++
        Src.Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_fns,
      Src.Crypto.Fipsmodule.Rsa.RsaPss.bssl_rsa_pss_fns ++ bsslM7HsFsmRestFns ++
        bssl_wire_fns ++ Src.Full.bssl_srv_ch_fns ++ Src.Full.bssl_srv_flight_fns ++
        Src.Full.bssl_srv_fsm_fns ++ bsslM7CapAdapterFns ++ Src.Ssl.SslLib.bssl_ssl_lib_fns ++
        Src.Ssl.BioSsl.bssl_bio_ssl_fns ++ Src.Ssl.Tls13PskMtls.bssl_psk_mtls_all_fns,
      by simp only [bsslTls13M7Fns, bsslM7C0ppFns, List.append_assoc]⟩
    fun Γ hUp hSelf => ?_
  let up {nm as rs} {S : Spec as rs} (h : (bsslTls13M7Env Ψ ro).Has nm S) : Γ.Has nm S :=
    fun xs m Q X hS => hUp nm as rs xs m Q X (h xs m Q X hS)
  exact Proofs.Crypto.Fipsmodule.MlKem.MlKem.mlkem_ok ro Γ (Ψ ro)
    (ofTable_of_forall
      (by dsimp only [Spec.Crypto.Fipsmodule.MlKem.MlKem.specs]; xindep_spec) hSelf)
    (up hM6.memcpy) (up hM6.memzero)
    (up (hKAt 5 (by simp [Spec.Crypto.Fipsmodule.Keccak.Keccak.specs])))
    (up (hKAt 8 (by simp [Spec.Crypto.Fipsmodule.Keccak.Keccak.specs])))
    (up (hKAt 10 (by simp [Spec.Crypto.Fipsmodule.Keccak.Keccak.specs])))
    (up (hKAt 11 (by simp [Spec.Crypto.Fipsmodule.Keccak.Keccak.specs])))
    (up (m7_has_x25519 X25519.x25519EcdhFn))
    (up (m7_has_x25519 X25519.x25519PubFromPrivFn))

private theorem m7_wR (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    {g : Fn} {S : Spec g.as g.rs}
    (hw : ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro (bsslTls13M7Env Ψ ro) (Ψ ro) g.body xs m Q X)
    (hg : g ∈ Src.Crypto.Fipsmodule.Rsa.RsaPss.bssl_rsa_pss_fns := by
      dsimp only [Src.Crypto.Fipsmodule.Rsa.RsaPss.bssl_rsa_pss_fns]; mem_list) :
    (bsslTls13M7Env Ψ ro).Has g.name S :=
  m7_has_c0 (by simp only [bsslTls13M7Fns, bsslM7C0ppFns, List.mem_append, hg, true_or, or_true]) hw

private theorem m7_wCap (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    {g : Fn} {S : Spec g.as g.rs}
    (hw : ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro (bsslTls13M7Env Ψ ro) (Ψ ro) g.body xs m Q X)
    (hg : g ∈ bsslM7CapAdapterFns := by
      dsimp only [bsslM7CapAdapterFns, Src.Ssl.Tls13M7Adapters.bssl_m7_adapters_fns, List.drop]
      mem_list) :
    (bsslTls13M7Env Ψ ro).Has g.name S :=
  m7_has_c0 (by simp only [bsslTls13M7Fns, bsslM7C0ppFns, List.mem_append, hg, true_or, or_true]) hw

private theorem m7_wW (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    {g : Fn} {S : Spec g.as g.rs}
    (hw : ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro (bsslTls13M7Env Ψ ro) (Ψ ro) g.body xs m Q X)
    (hg : g ∈ Src.Crypto.X509.WebPki.bssl_webpki_fns := by
      dsimp only [Src.Crypto.X509.WebPki.bssl_webpki_fns]; mem_list) :
    (bsslTls13M7Env Ψ ro).Has g.name S :=
  m7_has_c0 (by simp only [bsslTls13M7Fns, bsslM7C0ppFns, List.mem_append, hg, true_or, or_true]) hw

private theorem m7_wS (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    {g : Fn} {S : Spec g.as g.rs}
    (hw : ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro (bsslTls13M7Env Ψ ro) (Ψ ro) g.body xs m Q X)
    (hg : g ∈ Src.Ssl.SslLib.bssl_ssl_lib_fns := by
      dsimp only [Src.Ssl.SslLib.bssl_ssl_lib_fns]; mem_list) :
    (bsslTls13M7Env Ψ ro).Has g.name S :=
  m7_has_c0 (by simp only [bsslTls13M7Fns, bsslM7C0ppFns, List.mem_append, hg, true_or, or_true]) hw

private theorem m7_wB (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    {g : Fn} {S : Spec g.as g.rs}
    (hw : ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro (bsslTls13M7Env Ψ ro) (Ψ ro) g.body xs m Q X)
    (hg : g ∈ Src.Ssl.BioSsl.bssl_bio_ssl_fns := by
      dsimp only [Src.Ssl.BioSsl.bssl_bio_ssl_fns]; mem_list) :
    (bsslTls13M7Env Ψ ro).Has g.name S :=
  m7_has_c0 (by simp only [bsslTls13M7Fns, bsslM7C0ppFns, List.mem_append, hg, true_or, or_true]) hw

private theorem m7_wP (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    {g : Fn} {S : Spec g.as g.rs}
    (hw : ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro (bsslTls13M7Env Ψ ro) (Ψ ro) g.body xs m Q X)
    (hg : g ∈ Src.Ssl.Tls13PskMtls.bssl_psk_mtls_all_fns := by
      dsimp only [Src.Ssl.Tls13PskMtls.bssl_psk_mtls_all_fns,
        Src.Ssl.Tls13PskMtls.bssl_psk_prim_fns, Src.Ssl.Tls13PskMtls.bssl_psk_wire_fns,
        Src.Ssl.Tls13PskMtls.bssl_mtls_hs_fns, List.append]; mem_list) :
    (bsslTls13M7Env Ψ ro).Has g.name S :=
  m7_has_c0 (by simp only [bsslTls13M7Fns, bsslM7C0ppFns, List.mem_append, hg, or_true]) hw

/-- Capability bundle for RSA-PSS Montgomery modular exponentiation, SHA-512 wrappers, MGF1,
EMSA-PSS verification, and TLS 1.3 `CertificateVerify` (`0x0804`/`0x0805`/`0x0806`) inside
`bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Env_has_rsapss (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hM6 : BsslM7M6CoreDeps Ψ ro) :
    (bsslTls13M7Env Ψ ro).Has "bssl_rsa_check_public_key"
      Spec.Crypto.Fipsmodule.Rsa.RsaPss.bsslRsaCheckPublicKeySpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_rsa_mod_exp_pub"
      Spec.Crypto.Fipsmodule.Rsa.RsaPss.bsslRsaModExpPubSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_rsa_verify_raw"
      (Spec.Crypto.Fipsmodule.Rsa.RsaPss.bsslRsaVerifyRawSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_pkcs1_mgf1"
      (Spec.Crypto.Fipsmodule.Rsa.RsaPss.bsslPkcs1Mgf1Spec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_rsa_verify_pkcs1_pss_mgf1"
      (Spec.Crypto.Fipsmodule.Rsa.RsaPss.bsslRsaVerifyPkcs1PssMgf1Spec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_rsa_pss_verify_hash"
      (Spec.Crypto.Fipsmodule.Rsa.RsaPss.bsslRsaPssVerifyHashSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_rsa_pss_verify_tls13_cv"
      (Spec.Crypto.Fipsmodule.Rsa.RsaPss.bsslRsaPssVerifyTls13CvSpec ro) := by
  open Src.Crypto.Fipsmodule.Rsa.RsaPss Proofs.Crypto.Fipsmodule.Rsa in
  have hCp := hM6.memcpy; have hZr := hM6.memzero; have hEq := hM6.ctMemeq
  have h2I' := hM6.sha256Init; have h2U' := hM6.sha256Update; have h2F' := hM6.sha256Final
  have h3I' := hM6.sha384Init; have h3U' := hM6.sha384Update; have h3F' := hM6.sha384Final
  have hMul := m7_wR Ψ ro (g := bssl_rsa_mul64_128) (bssl_rsa_mul64_128_wp ro _ _)
  have hN0 := m7_wR Ψ ro (g := bssl_rsa_mont_n0) (bssl_rsa_mont_n0_wp ro _ _)
  have hGe := m7_wR Ψ ro (g := bssl_rsa_limbs_ge) (bssl_rsa_limbs_ge_wp ro _ _)
  have hSub := m7_wR Ψ ro (g := bssl_rsa_limbs_sub_raw) (bssl_rsa_limbs_sub_raw_wp ro _ _)
  have hDbl := m7_wR Ψ ro (g := bssl_rsa_limbs_double_mod)
    (bssl_rsa_limbs_double_mod_wp ro _ _ hGe hSub)
  have hR2 := m7_wR Ψ ro (g := bssl_rsa_mont_r2) (bssl_rsa_mont_r2_wp ro _ _ hDbl)
  have hMa := m7_wR Ψ ro (g := rsa_cios_mul_add) (rsa_cios_mul_add_wp ro _ _ hMul)
  have hRed := m7_wR Ψ ro (g := rsa_cios_reduce_step) (rsa_cios_reduce_step_wp ro _ _ hMul)
  have hMM := m7_wR Ψ ro (g := bssl_rsa_mont_mul) (bssl_rsa_mont_mul_wp ro _ _ hMa hRed hGe hSub)
  have hExp := m7_wR Ψ ro (g := bssl_rsa_mod_exp_pub)
    (bssl_rsa_mod_exp_pub_wp ro _ _ hGe hN0 hR2 hMM)
  have hB2L := m7_wR Ψ ro (g := bssl_rsa_bytes_to_limbs) (bssl_rsa_bytes_to_limbs_wp ro _ _)
  have hL2B := m7_wR Ψ ro (g := bssl_rsa_limbs_to_bytes) (bssl_rsa_limbs_to_bytes_wp ro _ _)
  have hChk := m7_wR Ψ ro (g := bssl_rsa_check_public_key) (bssl_rsa_check_public_key_wp ro _ _)
  have hRaw := m7_wR Ψ ro (g := bssl_rsa_verify_raw)
    (bssl_rsa_verify_raw_wp ro _ _ hChk hB2L hGe hExp hL2B)
  have h5I := m7_wR Ψ ro (g := bssl_md_sha512_init)
    (bssl_md_sha512_init_wp ro _ _ (m7_has_sha512ext Sha512.Ctx.sha512CtxInitFn))
  have h5U := m7_wR Ψ ro (g := bssl_md_sha512_update)
    (bssl_md_sha512_update_wp ro _ _ m7_has_sha384_k
      (m7_has_sha512ext Sha512.Ctx.sha512CtxUpdate208Fn) hZr)
  have h5F := m7_wR Ψ ro (g := bssl_md_sha512_final)
    (bssl_md_sha512_final_wp ro _ _ m7_has_sha384_k
      (m7_has_sha512ext Sha512.Ctx.sha512CtxFinal208Fn) hZr)
  have hHLen := m7_wR Ψ ro (g := bssl_rsa_hash_len) (bssl_rsa_hash_len_wp ro _ _)
  have hSch := m7_wR Ψ ro (g := bssl_rsa_tls13_scheme_to_hash)
    (bssl_rsa_tls13_scheme_to_hash_wp ro _ _)
  have hHI := m7_wR Ψ ro (g := rsa_hash_init) (rsa_hash_init_wp ro _ _ h2I' h3I' h5I)
  have hHU := m7_wR Ψ ro (g := rsa_hash_update) (rsa_hash_update_wp ro _ _ h2U' h3U' h5U)
  have hHF := m7_wR Ψ ro (g := rsa_hash_final) (rsa_hash_final_wp ro _ _ h2F' h3F' h5F)
  have hMgf := m7_wR Ψ ro (g := bssl_pkcs1_mgf1)
    (bssl_pkcs1_mgf1_wp ro _ _ hHLen hHI hHU hHF hCp hZr)
  have hPss := m7_wR Ψ ro (g := bssl_rsa_verify_pkcs1_pss_mgf1)
    (bssl_rsa_verify_pkcs1_pss_mgf1_wp ro _ _ hHLen hCp hMgf hHI hHU hHF hEq)
  have hVerH := m7_wR Ψ ro (g := bssl_rsa_pss_verify_hash)
    (bssl_rsa_pss_verify_hash_wp ro _ _ hRaw hPss)
  have hCv := m7_wR Ψ ro (g := bssl_rsa_pss_verify_tls13_cv)
    (bssl_rsa_pss_verify_tls13_cv_wp ro _ _ hSch hHLen hHI hHU hHF hVerH)
  exact ⟨hChk, hExp, hRaw, hMgf, hPss, hVerH, hCv⟩

/-! ## 4. M7 Link Adapters (`8/8`) & Zero-Stack Record Layer (`TlsRecordM7b`) -/

/-- Capability bundle for ALL `8/8` M7 link adapters (`bssl_ecdsa_p256_verify_raw` + all `7`
capacity-guarded `*_cap` TLS 1.3 wrappers) inside `bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Env_has_m7_adapters (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hM6 : BsslM7M6CoreDeps Ψ ro) (hM6T : BsslM7M6TlsDeps Ψ ro) :
    (bsslTls13M7Env Ψ ro).Has "bssl_ecdsa_p256_verify_raw"
      (Spec.Ssl.Tls13M7Adapters.bsslEcdsaP256VerifyRawSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_fail_emit_cap"
      (Spec.Ssl.Tls13M7Adapters.bsslTls13FailEmitCapSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_close_notify_cap"
      (Spec.Ssl.Tls13M7Adapters.bsslTls13CloseNotifyCapSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_app_send_record_cap"
      (Spec.Ssl.Tls13M7Adapters.bsslTls13AppSendRecordCapSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_send_key_update_cap"
      (Spec.Ssl.Tls13M7Adapters.bsslTls13SendKeyUpdateCapSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_app_recv_record_cap"
      (Spec.Ssl.Tls13M7Adapters.bsslTls13AppRecvRecordCapSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_client_recv_record_cap"
      (Spec.Ssl.Tls13M7Adapters.bsslTls13ClientRecvRecordCapSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_server_step_cap"
      (Spec.Ssl.Tls13M7Adapters.bsslTls13ServerStepCapSpec ro) := by
  open Src.Ssl.Tls13M7Adapters Proofs.Ssl.Tls13M7Adapters in
  have hEc := bsslTls13M7Env_has_ecdsa Ψ ro hM6
  have hFix : (bsslTls13M7Env Ψ ro).Has "bssl_ecdsa_verify_p256_fixed"
      (Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.bsslEcdsaVerifyP256FixedSpec ro) :=
    hEc ((Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro)[21]'(by
      simp [Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs])) (List.getElem_mem _)
  exact ⟨m7_has_c0 (g := bssl_ecdsa_p256_verify_raw)
      (by simp only [bsslTls13M7Fns, bsslM7C0ppFns, List.mem_append, List.mem_cons,
            true_or, or_true])
      (bssl_ecdsa_p256_verify_raw_wp ro _ _ hFix),
    m7_wCap Ψ ro (g := bssl_tls13_fail_emit_cap)
      (bssl_tls13_fail_emit_cap_wp ro _ _ hM6T.failClosed hM6T.failEmit),
    m7_wCap Ψ ro (g := bssl_tls13_close_notify_cap)
      (bssl_tls13_close_notify_cap_wp ro _ _ hM6T.closeNotify),
    m7_wCap Ψ ro (g := bssl_tls13_app_send_record_cap)
      (bssl_tls13_app_send_record_cap_wp ro _ _ hM6T.appSendRecord),
    m7_wCap Ψ ro (g := bssl_tls13_send_key_update_cap)
      (bssl_tls13_send_key_update_cap_wp ro _ _ hM6T.sendKeyUpdate),
    m7_wCap Ψ ro (g := bssl_tls13_app_recv_record_cap)
      (bssl_tls13_app_recv_record_cap_wp ro _ _ hM6T.appRecvRecord),
    m7_wCap Ψ ro (g := bssl_tls13_client_recv_record_cap)
      (bssl_tls13_client_recv_record_cap_wp ro _ _ hM6T.clientRecvRecord),
    m7_wCap Ψ ro (g := bssl_tls13_server_step_cap)
      (bssl_tls13_server_step_cap_wp ro _ _ hM6T.serverStep)⟩

/-- Capability bundle for BOTH M7-B zero-stack in-place TLS 1.3 record functions
(`bssl_tls_seal_record_m7b`, `bssl_tls_open_record_m7b`) inside `bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Env_has_tls_record_m7b (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hV : BsslM7VtableCodeOk ro (Ψ ro)) (hM6 : BsslM7M6CoreDeps Ψ ro) :
    (bsslTls13M7Env Ψ ro).Has "bssl_tls_seal_record_m7b"
      (Spec.Ssl.TlsRecordM7b.bsslTlsSealRecordM7bSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls_open_record_m7b"
      (Spec.Ssl.TlsRecordM7b.bsslTlsOpenRecordM7bSpec ro) :=
  ⟨m7_has_c0 (g := Src.Ssl.TlsRecordM7b.bssl_tls_seal_record_m7b)
      (by have hm : Src.Ssl.TlsRecordM7b.bssl_tls_seal_record_m7b ∈
            Src.Ssl.TlsRecordM7b.bssl_tls_record_m7b_fns := by
            dsimp only [Src.Ssl.TlsRecordM7b.bssl_tls_record_m7b_fns]; mem_list
          simp only [bsslTls13M7Fns, bsslM7C0ppFns, List.mem_append, hm, true_or, or_true])
      (Proofs.Ssl.TlsRecordM7b.bssl_tls_seal_record_m7b_wp ro _ _ hM6.recBuffersAlias hM6.memcpy
        hM6.memzero hM6.storeU16Be hM6.recBuildNonce hV.evpAead),
    m7_has_c0 (g := Src.Ssl.TlsRecordM7b.bssl_tls_open_record_m7b)
      (by have hm : Src.Ssl.TlsRecordM7b.bssl_tls_open_record_m7b ∈
            Src.Ssl.TlsRecordM7b.bssl_tls_record_m7b_fns := by
            dsimp only [Src.Ssl.TlsRecordM7b.bssl_tls_record_m7b_fns]; mem_list
          simp only [bsslTls13M7Fns, bsslM7C0ppFns, List.mem_append, hm, true_or, or_true])
      (Proofs.Ssl.TlsRecordM7b.bssl_tls_open_record_m7b_wp ro _ _ hM6.recBuffersAlias hM6.memcpy
        hM6.memzero hM6.recBuildNonce hV.evpAead)⟩

/-! ## 5. M7 WebPKI X.509 Capability Bundle (`bsslTls13M7Env_has_webpki`) -/

private theorem m7_has_p256_be32_swap_ro (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (bsslTls13M7Env Ψ ro).Has "p256_be32_swap"
      (Proofs.Crypto.X509.WebPki.p256Be32SwapRoSpec ro) := by
  have hSwap := m7_has_p256 (Ψ := Ψ) (ro := ro) P256Ecc.p256Be32SwapFn
  rintro ⟨dst, src, ⟨⟩⟩ m Q X ⟨srcBs, R, hlen, hm, hfb, hQ⟩
  rcases hfb with hRam | ⟨hdisj, R_ro, hro⟩
  · obtain ⟨mDst, mR, hu, hd, hDst, hRm⟩ := sep_iff.mp hm
    obtain ⟨oldDst, hOldL, hDstEq⟩ := hDst
    obtain ⟨R', hmR'⟩ := hRam mR hRm
    obtain ⟨mSrc, mRest, huR, hdR, hSrcEq, _⟩ := sep_iff.mp hmR'
    have hm1 : (Eq (oldDst.At dst) ⋆ Eq (srcBs.At src) ⋆ Eq mRest) m := by
      have h1 : (Eq (oldDst.At dst) ⋆ (Eq (srcBs.At src) ⋆ Eq mRest)) m :=
        sep_iff.mpr ⟨mDst, mR, hu, hd, hDstEq.symm,
          sep_iff.mpr ⟨mSrc, mRest, huR, hdR, hSrcEq, rfl⟩⟩
      fperm h1
    refine hSwap (dst, src, ()) m Q X
      (Or.inl ⟨oldDst, srcBs, Eq mRest, hOldL, hlen, hm1, fun m' hm' => ?_⟩)
    obtain ⟨mDst', mR', hu', hd', hDst', hSR'⟩ := sep_iff.mp (by fperm hm' :
      (Eq (srcBs.reverse.At dst) ⋆ (Eq (srcBs.At src) ⋆ Eq mRest)) m')
    obtain ⟨mSrc', mRest', huR', hdR', hSrc', hRest'⟩ := sep_iff.mp hSR'
    have hEqR : mR' = mR := by rw [← huR', ← hSrc', ← hRest', hSrcEq, huR]
    exact hQ m' (sep_iff.mpr ⟨mDst', mR', hu', hd', hDst', hEqR ▸ hRm⟩)
  · -- `.rodata` source: direct 4-word `loadVal_roLoadMem_of_ro` + `Bignum.store4K_spec`!
    refine m7_has_c0 (g := P256Ecc.p256Be32SwapFn)
      (by have hmP : P256Ecc.p256Be32SwapFn ∈ P256Ecc.p256BsslFns := by
            dsimp only [P256Ecc.p256BsslFns, P256Ecc.p256EccMod, List.append]; mem_list
          simp only [bsslTls13M7Fns, bsslM7CryptoBaseFns, bsslCryptoBaseFns, List.mem_append,
            hmP, true_or, or_true])
      (S := fun (d, s, ()) m0 Q0 _ =>
        d = dst ∧ s = src ∧ m0 = m ∧ Q0 = Q)
      (fun (d, s, ()) m0 Q0 X0 ⟨h1, h2, h3, h4⟩ => by
        subst h1; subst h2; subst h3; subst h4
        obtain ⟨mDst, mR, hu, hd, ⟨oldDst, hOldL, hDstE⟩, hRm⟩ := sep_iff.mp hm
        have hDstEq : (Eq (oldDst.At d) ⋆ R) m0 := sep_iff.mpr ⟨mDst, mR, hu, hd, hDstE.symm, hRm⟩
        have hAtO := eq_At_to_array64_n (p := d) 4 (by decide) hOldL
        have hAtS := eq_At_to_array64_n (p := s) 4 (by decide) hlen
        obtain ⟨w0, w1, w2, w3, hwEq⟩ := list4_bv_eq (decodeLimbs64_length 4 srcBs)
        have hbytes : bytes64 [w0, w1, w2, w3] = srcBs := by
          rw [← hwEq]; exact bytes64_decodeLimbs64 4 srcBs hlen
        have hroArr : (array64 s [w0, w1, w2, w3] ⋆ R_ro) ro.mem := by
          rw [← hwEq, ← hAtS]; exact hro
        have hld0 : loadVal (roLoadMem ro.mem m0) i64 s = some w0 := by
          simpa using loadVal_roLoadMem_of_ro hdisj (loadVal_array64 (i := 0) (by simp) hroArr)
        have hld1 : loadVal (roLoadMem ro.mem m0) i64 (s + 8#64) = some w1 := by
          simpa using loadVal_roLoadMem_of_ro hdisj (loadVal_array64 (i := 1) (by simp) hroArr)
        have hld2 : loadVal (roLoadMem ro.mem m0) i64 (s + 16#64) = some w2 := by
          simpa using loadVal_roLoadMem_of_ro hdisj (loadVal_array64 (i := 2) (by simp) hroArr)
        have hld3 : loadVal (roLoadMem ro.mem m0) i64 (s + 24#64) = some w3 := by
          simpa using loadVal_roLoadMem_of_ro hdisj (loadVal_array64 (i := 3) (by simp) hroArr)
        have hmArr : (array64 d (decodeLimbs64 4 oldDst) ⋆ R) m0 := by
          rw [← hAtO]; exact hDstEq
        dsimp only [Func.wpRoInd, P256Ecc.p256Be32SwapFn, P256Ecc.p256Be32SwapBody,
          load4K, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2]
        refine ⟨w0, hld0, w1, hld1, w2, hld2, w3, hld3, ?_⟩
        have hst : wp (bsslTls13M7Env Ψ ro) Q0 X0 (store4K d (bswapBits w3)
            (bswapBits w2) (bswapBits w1) (bswapBits w0) (.ret ())) m0 :=
          store4K_spec (decodeLimbs64_length 4 oldDst) hmArr fun m' hm' => by
            rw [array64_eq_bytes64_At d _ (by simp), P256Ecc.bytes64_bswap4_eq_reverse,
              hbytes] at hm'
            exact hQ m' hm'
        exact wp_to_wpRoInd
          (f := (fun _ _ (a, v0, v1, v2, v3, ()) => store4K a v3 v2 v1 v0 (.ret ()) :
            Func [i64, i64, i64, i64, i64] []))
          (xs := (d, bswapBits w0, bswapBits w1, bswapBits w2, bswapBits w3, ())) hst)
      (dst, src, ()) m Q X ⟨rfl, rfl, rfl, rfl⟩

private theorem inter_ro_same_dom {ro : RoState} {m m' : Mem 64}
    (hdom : ∀ k, k ∈ m' → k ∈ m) (hd : m.inter ro.mem = ∅) : m'.inter ro.mem = ∅ := by
  rw [eq_empty_iff_forall_not_mem] at hd ⊢
  intro k hk; rw [inter_eq, mem_inter_iff] at hk
  exact hd k (by rw [inter_eq, mem_inter_iff]; exact ⟨hdom k hk.1, hk.2⟩)

private theorem region_same_dom_m7 {p : BitVec 64} {n : Nat} {m1 m2 : Mem 64}
    (h1 : region p n m1) (h2 : region p n m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  rcases h1 with ⟨b1, hl1, rfl⟩; rcases h2 with ⟨b2, hl2, rfl⟩
  intro k; simp only [mem_At_iff, hl1, hl2]

private theorem bytes_region_same_dom_m7 {bs : List UInt8} {n : Nat} {p : BitVec 64}
    {m1 m2 : Mem 64} (hl : bs.length = n) (h1 : region p n m1) (h2 : Eq (bs.At p) m2) :
    ∀ k, k ∈ m1 ↔ k ∈ m2 :=
  region_same_dom_m7 h1 ⟨bs, hl, h2.symm⟩

private theorem sep_eq_same_dom_m7 {A1 A2 : Mem 64 → Prop} {mR m1 m2 : Mem 64}
    (hA : ∀ a1 a2, A1 a1 → A2 a2 → ∀ k, k ∈ a1 ↔ k ∈ a2)
    (h1 : (A1 ⋆ Eq mR) m1) (h2 : (A2 ⋆ Eq mR) m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  obtain ⟨a1, _, hu1, _, ha1, rfl⟩ := sep_iff.mp h1
  obtain ⟨a2, _, hu2, _, ha2, rfl⟩ := sep_iff.mp h2
  intro k; rw [← hu1, ← hu2, union_eq, union_eq, mem_union_iff, mem_union_iff, hA a1 a2 ha1 ha2 k]

private theorem same_dom_sep_2_m7 {A1 A2 B1 B2 : Mem 64 → Prop}
    (hA : ∀ a1 a2, A1 a1 → A2 a2 → ∀ k, k ∈ a1 ↔ k ∈ a2)
    (hB : ∀ b1 b2, B1 b1 → B2 b2 → ∀ k, k ∈ b1 ↔ k ∈ b2) :
    ∀ m1 m2, (A1 ⋆ B1) m1 → (A2 ⋆ B2) m2 → ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  intro m1 m2 hm1 hm2
  obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp hm1
  obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp hm2
  intro k; rw [← hu1, ← hu2, union_eq, union_eq, mem_union_iff, mem_union_iff,
    hA a1 a2 ha1 ha2 k, hB b1 b2 hb1 hb2 k]

private theorem sep_exists_split_m7 {P Q : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q) m) :
    ∃ mp, (Eq mp ⋆ Q) m ∧ P mp := by
  obtain ⟨mp, mq, hu, hd, hp, hq⟩ := sep_iff.mp h
  exact ⟨mp, sep_iff.mpr ⟨mp, mq, hu, hd, rfl, hq⟩, hp⟩

private theorem sep_subst_eq_l_m7 {P Q : Mem 64 → Prop} {mp m : Mem 64}
    (h : (Eq mp ⋆ Q) m) (hp : P mp) : (P ⋆ Q) m :=
  sep_mono (fun _ heq => heq ▸ hp) h

private theorem bsslSha256CtxMem_to_region {acc : List UInt8} {p : BitVec 64} {m : Mem 64}
    (h : Spec.Crypto.Fipsmodule.Digest.Digests.BsslSha256CtxMem acc p m) : region p 112 m := by
  dsimp only [Spec.Crypto.Fipsmodule.Digest.Digests.BsslSha256CtxMem] at h
  have h1 := sep_mono (fun _ ha => array_i32_to_region_len (n := 8) rfl (by decide) ha) (by fperm h)
  have h2 := sep_mono (fun _ hc => cell_to_region (b := 4) hc) (by fperm h1 :
    (cell (t := i32) (p + 32#64) _ ⋆ _) m)
  have h3 := sep_mono (fun _ hc => cell_to_region (b := 4) hc) (by fperm h2 :
    (cell (t := i32) (p + 36#64) _ ⋆ _) m)
  have htlL : (HmacHkdf.sha256Tail acc).length = acc.length % 64 := by
    simp [HmacHkdf.sha256Tail, List.length_drop]; omega
  have h4 := sep_mono (P := Eq ((HmacHkdf.sha256Tail acc).At (p + 40#64)))
    (P' := region (p + 40#64) (acc.length % 64)) (fun _ hb => ⟨_, htlL, hb.symm⟩)
    (by fperm h3 : (Eq ((HmacHkdf.sha256Tail acc).At (p + 40#64)) ⋆ _) m)
  have h5 := sep_mono (fun _ hc => cell_to_region (b := 4) hc) (by fperm h4 :
    (cell (t := i32) (p + 104#64) _ ⋆ _) m)
  have h6 := sep_mono (fun _ hc => cell_to_region (b := 4) hc) (by fperm h5 :
    (cell (t := i32) (p + 108#64) _ ⋆ _) m)
  have hspT : region (p + 40#64) 64 = (region (p + 40#64) (acc.length % 64) ⋆
      region (p + 40#64 + BitVec.ofNat 64 (acc.length % 64)) (64 - acc.length % 64)) := by
    simpa [show acc.length % 64 + (64 - acc.length % 64) = 64 by omega] using
      FC.RegionBytes.region_split_eq (a := p + 40#64) (n1 := acc.length % 64)
        (n2 := 64 - acc.length % 64) (by omega) (by omega)
  rw [@FC.RegionBytes.region_split_eq p 108 4 112 rfl (by decide),
    @FC.RegionBytes.region_split_eq p 104 4 108 rfl (by decide),
    @FC.RegionBytes.region_split_eq p 40 64 104 rfl (by decide),
    @FC.RegionBytes.region_split_eq p 36 4 40 rfl (by decide),
    @FC.RegionBytes.region_split_eq p 32 4 36 rfl (by decide), hspT]
  fperm h6

private theorem parseEcdsaDerSigP256_len_m7 {bs rs64 : List UInt8}
    (h : Ref.WebPki.parseEcdsaDerSigP256 bs = some rs64) : rs64.length = 64 := by
  have hsc : ∀ {x s : List UInt8}, Ref.WebPki.parseDerP256Scalar32 x = some s → s.length = 32 := by
    intro x s hs; unfold Ref.WebPki.parseDerP256Scalar32 at hs
    by_cases h1 : (!Ref.WebPki.derIntegerValid24 x true) = true
    · simp only [h1, ↓reduceIte] at hs; cases hs
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hs
    generalize hB : (if decide (x.length > 1) && x.getD 0 0 == 0x00 then x.drop 1 else x) =
      body at hs
    by_cases h2 : (body.isEmpty || decide (body.length > 32)) = true
    · simp only [h2, ↓reduceIte] at hs; cases hs
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hs
    by_cases h3 : (decide (1 ≤ Ref.WebPki.fromBytesBE body) &&
        decide (Ref.WebPki.fromBytesBE body < Ref.WebPki.p256Order)) = true
    · simp only [h3, ↓reduceIte, Option.some.injEq] at hs; subst hs
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h2; simp; omega
    · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
  unfold Ref.WebPki.parseEcdsaDerSigP256 at h
  by_cases h0 : (decide (bs.length < 8) || decide (bs.length > 72)) = true
  · simp only [h0, ↓reduceIte] at h; cases h
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
  cases h1 : Ref.WebPki.derGetTlv24 bs 0x30 with
  | none => simp only [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨seq, r1⟩; cases r1 with
    | cons _ _ => simp only [h1] at h; cases h
    | nil =>
      simp only [h1] at h
      cases h2 : Ref.WebPki.derGetTlv24 seq 0x02 with
      | none => simp only [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨rBs, seq1⟩; simp only [h2] at h
        cases h3 : Ref.WebPki.derGetTlv24 seq1 0x02 with
        | none => simp only [h3] at h; cases h
        | some p3 =>
          rcases p3 with ⟨sBs, r3⟩; cases r3 with
          | cons _ _ => simp only [h3] at h; cases h
          | nil =>
            simp only [h3] at h
            cases hr : Ref.WebPki.parseDerP256Scalar32 rBs with
            | none => simp only [hr] at h; cases h
            | some r32 =>
              simp only [hr] at h
              cases hs : Ref.WebPki.parseDerP256Scalar32 sBs with
              | none => simp only [hs] at h; cases h
              | some s32 =>
                simp only [hs, Option.some.injEq] at h; subst h
                rw [List.length_append, hsc hr, hsc hs]

private theorem m7_has_x509_verify_cert_sig (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hRo : BsslM7RoOk ro) (hM6 : BsslM7M6CoreDeps Ψ ro)
    (hSigP : (bsslTls13M7Env Ψ ro).Has "bssl_ecdsa_p256_sig_parse_der"
      (Spec.Crypto.X509.WebPki.bsslEcdsaP256SigParseDerSpec ro)) :
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_verify_cert_sig" (bsslX509VerifyCertSigM7Spec ro) := by
  have hZr := hM6.memzero; have hEdV := hM6.ed25519Verify
  have h2I' := hM6.sha256Init; have h2U' := hM6.sha256Update; have h2F' := hM6.sha256Final
  have hEc := bsslTls13M7Env_has_ecdsa Ψ ro hM6
  have hFix : (bsslTls13M7Env Ψ ro).Has "bssl_ecdsa_verify_p256_fixed"
      (Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.bsslEcdsaVerifyP256FixedSpec ro) :=
    hEc ((Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro)[21]'(by
      simp [Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs])) (List.getElem_mem _)
  have hRaw : (bsslTls13M7Env Ψ ro).Has "bssl_ecdsa_p256_verify_raw"
      (Spec.Ssl.Tls13M7Adapters.bsslEcdsaP256VerifyRawSpec ro) :=
    m7_has_c0 (g := Src.Ssl.Tls13M7Adapters.bssl_ecdsa_p256_verify_raw)
      (by simp only [bsslTls13M7Fns, bsslM7C0ppFns, List.mem_append, List.mem_cons,
            true_or, or_true])
      (Proofs.Ssl.Tls13M7Adapters.bssl_ecdsa_p256_verify_raw_wp ro _ _ hFix)
  let Γd := envRoDisj ro (bsslTls13M7Env Ψ ro)
  let Ψ0 : CodeSpecEnv := fun _ _ _ _ _ _ _ => False
  have hEdD : Γd.Has "bssl_ed25519_verify"
      (Proofs.Crypto.X509.WebPki.ed25519VerifyOracleSpec bsslM7SigOracle.verifyEd25519) := by
    rintro ⟨pubPtr, msgPtr, msgLen, sigPtr, ⟨⟩⟩ m Q X hS hdisj
    refine hEdV (pubPtr, msgPtr, msgLen, sigPtr, ()) m _ _ ?_
    dsimp only [Proofs.Crypto.X509.WebPki.ed25519VerifyOracleSpec,
      Spec.Crypto.Curve25519.Curve25519.bsslEd25519VerifySpec] at hS ⊢
    split at hS <;> rename_i h0
    · rw [ite_eq_left h0]; exact ⟨hdisj, hS⟩
    · rw [ite_eq_right h0]
      obtain ⟨pubBs, msgBs, sigBs, hp, hs, hm, hpR, hsR, hmR, hQ⟩ := hS
      exact ⟨pubBs, msgBs, sigBs, hp, hs, hm, hpR, hsR, hmR, ⟨hdisj, hQ⟩⟩
  have hRawD : Γd.Has "bssl_ecdsa_p256_verify_raw"
      (Proofs.Crypto.X509.WebPki.ecdsaP256VerifyRawOracleSpec Ref.ecdsaP256VerifyFixed) := by
    rintro ⟨pubPtr, digPtr, sigPtr, ⟨⟩⟩ m Q X hS hdisj
    refine hRaw (pubPtr, digPtr, sigPtr, ()) m _ _ ?_
    dsimp only [Proofs.Crypto.X509.WebPki.ecdsaP256VerifyRawOracleSpec,
      Spec.Ssl.Tls13M7Adapters.bsslEcdsaP256VerifyRawSpec,
      Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.bsslEcdsaVerifyP256FixedSpec] at hS ⊢
    split at hS <;> rename_i h0
    · rw [ite_eq_left h0]; exact ⟨hdisj, hS⟩
    · rw [ite_eq_right h0]
      obtain ⟨pubBs, digBs, sigBs, hp, hd, hs, hpR, hdR, hsR, hQ⟩ := hS
      exact ⟨hRo.ecdsa, hdisj, pubBs, digBs, sigBs, hp, hd, hs, hpR, hdR, hsR, ⟨hdisj, hQ⟩⟩
  have hSigPD : Γd.Has "bssl_ecdsa_p256_sig_parse_der"
      (Spec.Crypto.X509.WebPki.bsslEcdsaP256SigParseDerSpec ro) := by
    rintro ⟨derPtr, derLen, outRsPtr, ⟨⟩⟩ m Q X hS hdisj
    refine hSigP (derPtr, derLen, outRsPtr, ()) m _ _ ?_
    dsimp only [Spec.Crypto.X509.WebPki.bsslEcdsaP256SigParseDerSpec] at hS ⊢
    split at hS <;> rename_i h0
    · rw [ite_eq_left h0]; exact ⟨hdisj, hS⟩
    · rw [ite_eq_right h0]
      obtain ⟨hNull, derBs, R, hl, hfit, hm, hbr, hrest⟩ := hS
      obtain ⟨mR, hmEq, hR⟩ := sep_exists_split_m7 (by fperm hm : (R ⋆ region outRsPtr 64) m)
      have hbrEq : Spec.Crypto.X509.WebPki.WebPkiFrameBytesReadable ro m (Eq mR) derPtr derBs :=
        hbr.elim (fun hr => Or.inl fun _ heq => heq ▸ hr mR hR) Or.inr
      refine ⟨hNull, derBs, Eq mR, hl, hfit, by fperm hmEq, hbrEq, ?_⟩
      cases hD : Ref.WebPki.parseEcdsaDerSigP256 derBs with
      | none =>
        rw [hD] at hrest
        intro m' hm'
        have hdom : ∀ k, k ∈ m' → k ∈ m := fun k hk =>
          (sep_eq_same_dom_m7 (fun _ _ => region_same_dom_m7) (by fperm hmEq) hm' k).mpr hk
        exact ⟨inter_ro_same_dom hdom hdisj,
          hrest m' (by have h := sep_subst_eq_l_m7 (by fperm hm') hR; fperm h)⟩
      | some rs64 =>
        rw [hD] at hrest
        intro m' hm'
        have hdom : ∀ k, k ∈ m' → k ∈ m := fun k hk =>
          (sep_eq_same_dom_m7 (fun _ _ => bytes_region_same_dom_m7 (parseEcdsaDerSigP256_len_m7 hD))
            (by fperm hmEq) hm' k).mpr hk
        exact ⟨inter_ro_same_dom hdom hdisj,
          hrest m' (by have h := sep_subst_eq_l_m7 (by fperm hm') hR; fperm h)⟩
  have h2ID : Γd.Has "bssl_md_sha256_init"
      Spec.Crypto.Fipsmodule.Digest.Digests.bsslMdSha256InitSpec := by
    rintro ⟨ctxPtr, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩ hdisj
    obtain ⟨mR, hmEq, hR⟩ := sep_exists_split_m7 (by fperm hm : (R ⋆ region ctxPtr 112) m)
    refine h2I' (ctxPtr, ()) m _ _ ⟨Eq mR, by fperm hmEq, fun m' hm' => ?_⟩
    have hdom : ∀ k, k ∈ m' → k ∈ m := fun k hk =>
      (sep_eq_same_dom_m7 (fun _ _ h1 h2 => region_same_dom_m7 h1 (bsslSha256CtxMem_to_region h2))
        (by fperm hmEq) hm' k).mpr hk
    exact ⟨inter_ro_same_dom hdom hdisj,
      hQ m' (by have h := sep_subst_eq_l_m7 (by fperm hm') hR; fperm h)⟩
  have h2UD : Γd.Has "bssl_md_sha256_update"
      (Spec.Crypto.Fipsmodule.Digest.Digests.bsslMdSha256UpdateSpec ro) := by
    rintro ⟨ctxPtr, dataPtr, len, ⟨⟩⟩ m Q X hS hdisj
    dsimp only [Spec.Crypto.Fipsmodule.Digest.Digests.bsslMdSha256UpdateSpec] at hS
    by_cases h0 : len = 0#64
    · rw [ite_eq_left h0] at hS
      refine h2U' (ctxPtr, dataPtr, len, ()) m _ _ ?_
      dsimp only [Spec.Crypto.Fipsmodule.Digest.Digests.bsslMdSha256UpdateSpec]
      rw [ite_eq_left h0]; exact ⟨hdisj, hS⟩
    · rw [ite_eq_right h0] at hS
      obtain ⟨acc, dataBs, R, hl, hbits, hm, hfb, hQ⟩ := hS
      obtain ⟨mR, hmEq, hR⟩ := sep_exists_split_m7 (by fperm hm :
        (R ⋆ Spec.Crypto.Fipsmodule.Digest.Digests.BsslSha256CtxMem acc ctxPtr) m)
      have hfbEq : Spec.Crypto.Fipsmodule.Digest.Digests.DigestFrameBytesReadable
          (Eq mR) dataPtr dataBs := fun _ heq => heq ▸ hfb mR hR
      refine h2U' (ctxPtr, dataPtr, len, ()) m _ _ ?_
      dsimp only [Spec.Crypto.Fipsmodule.Digest.Digests.bsslMdSha256UpdateSpec]
      rw [ite_eq_right h0]
      refine ⟨acc, dataBs, Eq mR, hl, hbits, by fperm hmEq, hfbEq, fun m' hm' => ?_⟩
      have hdom : ∀ k, k ∈ m' → k ∈ m := fun k hk =>
        (sep_eq_same_dom_m7
          (fun _ _ h1 h2 =>
            region_same_dom_m7 (bsslSha256CtxMem_to_region h1) (bsslSha256CtxMem_to_region h2))
          (by fperm hmEq) hm' k).mpr hk
      exact ⟨inter_ro_same_dom hdom hdisj,
        hQ m' (by have h := sep_subst_eq_l_m7 (by fperm hm') hR; fperm h)⟩
  have h2FD : Γd.Has "bssl_md_sha256_final"
      Spec.Crypto.Fipsmodule.Digest.Digests.bsslMdSha256FinalSpec := by
    rintro ⟨outPtr, ctxPtr, ⟨⟩⟩ m Q X ⟨acc, R, hbits, hm, hQ⟩ hdisj
    obtain ⟨mR, hmEq, hR⟩ := sep_exists_split_m7 (by fperm hm :
      (R ⋆ (region outPtr 32 ⋆
        Spec.Crypto.Fipsmodule.Digest.Digests.BsslSha256CtxMem acc ctxPtr)) m)
    refine h2F' (outPtr, ctxPtr, ()) m _ _ ⟨acc, Eq mR, hbits, by fperm hmEq, fun m' hm' => ?_⟩
    have hdom : ∀ k, k ∈ m' → k ∈ m := fun k hk =>
      (sep_eq_same_dom_m7
        (same_dom_sep_2_m7
          (fun _ _ => bytes_region_same_dom_m7 (HmacHkdf.sha256Digest_length acc))
          (fun _ _ h1 h2 => bytes_region_same_dom_m7
            (List.length_replicate (n := 112) (a := (0 : UInt8)))
            (bsslSha256CtxMem_to_region h1) h2))
        (by fperm hmEq)
        (by dsimp only [Spec.Crypto.Fipsmodule.Digest.Digests.bsslSha256CtxBytes] at hm'; fperm hm')
        k).mpr hk
    exact ⟨inter_ro_same_dom hdom hdisj,
      hQ m' (by have h := sep_subst_eq_l_m7 (by fperm hm') hR; fperm h)⟩
  have hZrD : Γd.Has "bssl_memzero_u8" Spec.Crypto.Mem.bsslMemzeroU8Spec := by
    rintro ⟨dst, n, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩ hdisj
    obtain ⟨mR, hmEq, hR⟩ := sep_exists_split_m7 (by fperm hm : (R ⋆ region dst n.toNat) m)
    refine hZr (dst, n, ()) m _ _ ⟨Eq mR, by fperm hmEq, fun m' hm' => ?_⟩
    have hdom : ∀ k, k ∈ m' → k ∈ m := fun k hk =>
      (sep_eq_same_dom_m7 (fun _ _ => bytes_region_same_dom_m7 List.length_replicate)
        (by fperm hmEq) hm' k).mpr hk
    exact ⟨inter_ro_same_dom hdom hdisj,
      hQ m' (by have h := sep_subst_eq_l_m7 (by fperm hm') hR; fperm h)⟩
  have hMemSig : Src.Crypto.X509.WebPki.bssl_x509_verify_cert_sig ∈ bsslTls13M7Fns := by
    have hm : Src.Crypto.X509.WebPki.bssl_x509_verify_cert_sig ∈
        Src.Crypto.X509.WebPki.bssl_webpki_fns := by
      dsimp only [Src.Crypto.X509.WebPki.bssl_webpki_fns]; mem_list
    simp only [bsslTls13M7Fns, bsslM7C0ppFns, List.mem_append, hm, true_or, or_true]
  refine m7_has_c0 (g := Src.Crypto.X509.WebPki.bssl_x509_verify_cert_sig) hMemSig ?_
  rintro ⟨certPtr, parsedPtr, issType, issPubPtr, ⟨⟩⟩ m Q X ⟨hdisj, hS⟩
  have hwp0 := Proofs.Crypto.X509.WebPki.bssl_x509_verify_cert_sig_wp ro Γd Ψ0
    bsslM7SigOracle Ref.ecdsaP256VerifyFixed hEdD hSigPD h2ID h2UD h2FD hRawD hZrD
    (fun _ _ _ => rfl) (certPtr, parsedPtr, issType, issPubPtr, ()) m
    (fun r m' => m'.inter ro.mem = ∅ → Q r m')
    (fun g cs ys m' => m'.inter ro.mem = ∅ → X g cs ys m')
    (by
      dsimp only [Spec.Crypto.X509.WebPki.bsslX509VerifyCertSigSpec] at hS ⊢
      split at hS <;> rename_i h0
      · rw [ite_eq_left h0]; exact fun _ => hS
      · rw [ite_eq_right h0]
        obtain ⟨hn, rec, p, cd, ip, R, h1, h2, h3, h4, h5, h6, h7, h8, hQ⟩ := hS
        exact ⟨hn, rec, p, cd, ip, R, h1, h2, h3, h4, h5, h6, h7, h8,
          fun res hr1 hr2 _ => hQ res hr1 hr2⟩)
  have hwfSig : Src.Crypto.X509.WebPki.bssl_x509_verify_cert_sig.Wf :=
    bsslTls13M7Mod_wf Src.Crypto.X509.WebPki.bssl_x509_verify_cert_sig hMemSig
  have hwp1 := func_wpRoInd_roDisj (ro := ro) (Γ := bsslTls13M7Env Ψ ro) (Ψ := Ψ0)
    (fun _ _ _ _ _ _ _ _ hf => False.elim hf) hwfSig hdisj hwp0
  exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ hf => False.elim hf) (fun _ _ h => h) (fun _ _ _ _ h => h)
    (Src.Crypto.X509.WebPki.bssl_x509_verify_cert_sig_body Val Cont
      (certPtr, parsedPtr, issType, issPubPtr, ())) m hwp1

/-- Capability bundle for the complete WebPKI X.509 & TLS wire-cap verification suite
(`Src.Crypto.X509.WebPki`) inside `bsslTls13M7Env Ψ ro`, with `bssl_x509_verify_cert_sig` linked
to the REAL verified `bssl_ed25519_verify` and `bssl_ecdsa_p256_verify_raw` implementations. -/
public theorem bsslTls13M7Env_has_webpki (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hRo : BsslM7RoOk ro) (hM6 : BsslM7M6CoreDeps Ψ ro) :
    (bsslTls13M7Env Ψ ro).Has "bssl_der_get_tlv" (Spec.Crypto.X509.WebPki.bsslDerGetTlv24Spec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ecdsa_p256_sig_parse_der"
      (Spec.Crypto.X509.WebPki.bsslEcdsaP256SigParseDerSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_utc_time14_from_posix"
      (Spec.Crypto.X509.WebPki.bsslUtcTime14FromPosixSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_name_eq_canon"
      (Spec.Crypto.X509.WebPki.bsslX509NameEqCanonSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_dns_match_rfc6125"
      (Spec.Crypto.X509.WebPki.bsslX509DnsMatchRfc6125Spec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_parse_ipv4"
      (Spec.Crypto.X509.WebPki.bsslX509ParseIpv4Spec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_parse_ipv6"
      (Spec.Crypto.X509.WebPki.bsslX509ParseIpv6Spec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_san_matches_host"
      (Spec.Crypto.X509.WebPki.bsslX509SanMatchesHostSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_san_matches_ip"
      (Spec.Crypto.X509.WebPki.bsslX509SanMatchesIpSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_parse_cert"
      (Spec.Crypto.X509.WebPki.bsslX509ParseCertSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_verify_cert_sig" (bsslX509VerifyCertSigM7Spec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_trust_anchor_from_der"
      (Spec.Crypto.X509.WebPki.bsslX509TrustAnchorFromDerSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_subject_matches_issuer"
      (Spec.Crypto.X509.WebPki.bsslX509SubjectMatchesIssuerCanonSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls_check_no_dup_u16_tlv"
      (Spec.Crypto.X509.WebPki.bsslTlsCheckNoDupU16TlvSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "chp_check_legacy_version_tls13"
      Spec.Crypto.X509.WebPki.chpCheckLegacyVersionTls13Spec := by
  open Src.Crypto.X509.WebPki Proofs.Crypto.X509.WebPki in
  have hCp := hM6.memcpy; have hZr := hM6.memzero; have hEq := hM6.ctMemeq; have hCbs := hM6.cbsInit
  have hSwapRo := m7_has_p256_be32_swap_ro Ψ ro
  have hSwap := m7_has_p256 (Ψ := Ψ) (ro := ro) P256Ecc.p256Be32SwapFn
  have hOnC := m7_has_p256 (Ψ := Ψ) (ro := ro) P256Ecc.p256PointOnCurveFn
  have hScV := m7_has_p256 (Ψ := Ψ) (ro := ro) P256Ecc.p256ScalarValidFn
  have hR16 := hM6.hsReadU16
  have hDer := m7_wW Ψ ro (g := bssl_der_get_tlv) (bssl_der_get_tlv_wp ro _ _)
  have hBs := m7_wW Ψ ro (g := asym_is_valid_bitstring) (asym_is_valid_bitstring_wp ro _ _)
  have hInt := m7_wW Ψ ro (g := asym_is_valid_der_integer) (asym_is_valid_der_integer_wp ro _ _)
  have hSat := m7_wW Ψ ro (g := asym_parse_der_uint64_sat)
    (asym_parse_der_uint64_sat_wp ro _ _ hInt)
  have hOidB := m7_wW Ψ ro (g := asym_oid_eq_bytes) (asym_oid_eq_bytes_wp ro _ _ hEq)
  have hOid3 := m7_wW Ψ ro (g := wpki_oid_eq3) (wpki_oid_eq3_wp ro _ _)
  have hSigAlg := m7_wW Ψ ro (g := asym_parse_sig_alg_seq)
    (asym_parse_sig_alg_seq_wp ro _ _ hRo.webpki hDer hOidB)
  have hLt := m7_wW Ψ ro (g := asym_be32_lt) (asym_be32_lt_wp ro _ _)
  have hPt := m7_wW Ψ ro (g := asym_check_p256_sec1_point)
    (asym_check_p256_sec1_point_wp ro _ _ hRo.webpki hLt hSwapRo hOnC hZr)
  have hSpki := m7_wW Ψ ro (g := asym_parse_spki_mixed)
    (asym_parse_spki_mixed_wp ro _ _ hRo.webpki hDer hOidB hPt hZr hCp)
  have hSc := m7_wW Ψ ro (g := asym_der_p256_scalar_to_be32)
    (asym_der_p256_scalar_to_be32_wp ro _ _ hInt hZr hCp hSwap hScV)
  have hSigP := m7_wW Ψ ro (g := bssl_ecdsa_p256_sig_parse_der)
    (bssl_ecdsa_p256_sig_parse_der_wp ro _ _ hCbs hDer hSc)
  have hValT := m7_wW Ψ ro (g := asym_validate_time14) (asym_validate_time14_wp ro _ _)
  have hTime := m7_wW Ψ ro (g := asym_check_der_time) (asym_check_der_time_wp ro _ _ hDer hValT)
  have hTle := m7_wW Ψ ro (g := asym_time14_le) (asym_time14_le_wp ro _ _)
  have hDiv := m7_wW Ψ ro (g := asym_udivrem_bits) (asym_udivrem_bits_wp ro _ _)
  have hPut2 := m7_wW Ψ ro (g := asym_put_2digits) (asym_put_2digits_wp ro _ _)
  have hUtc := m7_wW Ψ ro (g := bssl_utc_time14_from_posix)
    (bssl_utc_time14_from_posix_wp ro _ _ hDiv hPut2)
  have hDName := m7_wW Ψ ro (g := asym_check_der_name) (asym_check_der_name_wp ro _ _ hDer)
  have hNTag := m7_wW Ψ ro (g := asym_is_norm_dir_tag) (asym_is_norm_dir_tag_wp ro _ _)
  have hChs := m7_wW Ψ ro (g := asym_check_dir_charset) (asym_check_dir_charset_wp ro _ _)
  have hNxt := m7_wW Ψ ro (g := asym_next_canon_byte) (asym_next_canon_byte_wp ro _ _)
  have hAtvEq := m7_wW Ψ ro (g := asym_atv_val_eq_canon)
    (asym_atv_val_eq_canon_wp ro _ _ hNTag hChs hNxt hEq)
  have hPAtv := m7_wW Ψ ro (g := asym_parse_atv) (asym_parse_atv_wp ro _ _ hDer)
  have hRdn := m7_wW Ψ ro (g := asym_rdn_eq_canon)
    (asym_rdn_eq_canon_wp ro _ _ hDer hPAtv hEq hAtvEq)
  have hNameEq := m7_wW Ψ ro (g := bssl_x509_name_eq_canon)
    (bssl_x509_name_eq_canon_wp ro _ _ hDer hRdn)
  have hLow := m7_wW Ψ ro (g := asym_ascii_lower) (asym_ascii_lower_wp ro _ _)
  have hAln := m7_wW Ψ ro (g := asym_is_alnum) (asym_is_alnum_wp ro _ _)
  have hNoc := m7_wW Ψ ro (g := asym_ascii_eq_nocase) (asym_ascii_eq_nocase_wp ro _ _ hLow)
  have hDns := m7_wW Ψ ro (g := bssl_x509_dns_match_rfc6125)
    (bssl_x509_dns_match_rfc6125_wp ro _ _ hAln hNoc)
  have hV4 := m7_wW Ψ ro (g := bssl_x509_parse_ipv4) (bssl_x509_parse_ipv4_wp ro _ _)
  have hHex := m7_wW Ψ ro (g := asym_parse_hex_u16) (asym_parse_hex_u16_wp ro _ _)
  have hV6 := m7_wW Ψ ro (g := bssl_x509_parse_ipv6)
    (bssl_x509_parse_ipv6_wp ro _ _ hZr hCp hV4 hHex)
  have hSan := m7_wW Ψ ro (g := asym_validate_san_ext) (asym_validate_san_ext_wp ro _ _ hDer hDName)
  have hSanH := m7_wW Ψ ro (g := bssl_x509_san_matches_host)
    (bssl_x509_san_matches_host_wp ro _ _ hV4 hV6 hDer hEq hDns)
  have hSanI := m7_wW Ψ ro (g := bssl_x509_san_matches_ip)
    (bssl_x509_san_matches_ip_wp ro _ _ hDer hEq)
  have hEku := m7_wW Ψ ro (g := asym_parse_eku_ext)
    (asym_parse_eku_ext_wp ro _ _ hRo.webpki hDer hOidB)
  have hDup := m7_wW Ψ ro (g := asym_der_exts_has_dup_oid)
    (asym_der_exts_has_dup_oid_wp ro _ _ hCbs hDer hEq)
  have hV3 := m7_wW Ψ ro (g := asym_parse_v3_extensions)
    (asym_parse_v3_extensions_wp ro _ _ hDer hBs hDup hOid3 hSat hSan hEku)
  have hParse := m7_wW Ψ ro (g := bssl_x509_parse_cert)
    (bssl_x509_parse_cert_wp ro _ _ hZr hCbs hDer hSigAlg hBs hInt hEq hDName hTime hTle hSpki hV3)
  have hTA := m7_wW Ψ ro (g := bssl_x509_trust_anchor_from_der)
    (bssl_x509_trust_anchor_from_der_wp ro _ _ hParse hZr hCp)
  have hSmi := m7_wW Ψ ro (g := bssl_x509_subject_matches_issuer)
    (bssl_x509_subject_matches_issuer_wp ro _ _ hParse hNameEq)
  have hTlvDup := m7_wW Ψ ro (g := bssl_tls_check_no_dup_u16_tlv)
    (bssl_tls_check_no_dup_u16_tlv_wp ro _ _ hR16)
  have hLegV := m7_wW Ψ ro (g := chp_check_legacy_version_tls13)
    (chp_check_legacy_version_tls13_wp ro _ _)
  have hVerSig := m7_has_x509_verify_cert_sig Ψ ro hRo hM6 hSigP
  exact ⟨hDer, hSigP, hUtc, hNameEq, hDns, hV4, hV6, hSanH, hSanI, hParse, hVerSig, hTA, hSmi,
    hTlvDup, hLegV⟩

/-! ## 6. M7-B `SslLib` & `BioSsl` Capability Bundles -/

/-- Monotone capacity-guarded `SslLib` helper specs instantiated with real M7 adapters. -/
@[expose] public def m7FailEmitCapSpec (ro : RoState) :=
  Spec.Ssl.Tls13M7Adapters.SpecMono (Spec.Ssl.Tls13M7Adapters.bsslTls13FailEmitCapSpec ro)

@[expose] public def m7CloseNotifyCapSpec (ro : RoState) :=
  Spec.Ssl.Tls13M7Adapters.SpecMono (Spec.Ssl.Tls13M7Adapters.bsslTls13CloseNotifyCapSpec ro)

@[expose] public def m7AppSendCapSpec (ro : RoState) :=
  Spec.Ssl.Tls13M7Adapters.SpecMono (Spec.Ssl.Tls13M7Adapters.bsslTls13AppSendRecordCapSpec ro)

@[expose] public def m7SendKuCapSpec (ro : RoState) :=
  Spec.Ssl.Tls13M7Adapters.SpecMono (Spec.Ssl.Tls13M7Adapters.bsslTls13SendKeyUpdateCapSpec ro)

@[expose] public def m7AppRecvCapSpec (ro : RoState) :=
  Spec.Ssl.Tls13M7Adapters.SpecMono (Spec.Ssl.Tls13M7Adapters.bsslTls13AppRecvRecordCapSpec ro)

@[expose] public def m7CliRecvCapSpec (ro : RoState) :=
  Spec.Ssl.Tls13M7Adapters.SpecMono (Spec.Ssl.Tls13M7Adapters.bsslTls13ClientRecvRecordCapSpec ro)

@[expose] public def m7SrvStepCapSpec (ro : RoState) :=
  Spec.Ssl.Tls13M7Adapters.SpecMono (Spec.Ssl.Tls13M7Adapters.bsslTls13ServerStepCapSpec ro)

@[expose] public def m7ConsumeSpec :=
  Spec.Ssl.Tls13M7Adapters.SpecMono Spec.Ssl.SslLib.slConsumeReadBufSpec

/-- Capability bundle for the M7-B BIO-driven `SSL_*` API, mandatory fail-closed CSPRNG hooks
(retiring `BSSL-DEV-011`), `BSSL_BIO` memory adapter, and explicit-`out_cap` streaming feeders
inside `bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Env_has_ssl_lib (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hRo : BsslM7RoOk ro) (hM6 : BsslM7M6CoreDeps Ψ ro) (hM6T : BsslM7M6TlsDeps Ψ ro)
    {breadSpec bwriteSpec : Spec [i64, i64, i32] [i32]}
    {bwriteExSpec : Spec [i64, i64, i64, i64] [i32]}
    (hBioRd : Spec.Ssl.SslLib.BioReadDispatch ro (Ψ ro) breadSpec) (hBrMono : breadSpec.Mono)
    (hBioWr : Spec.Ssl.SslLib.BioWriteDispatch ro (Ψ ro) bwriteSpec bwriteExSpec)
    (hBwMono : bwriteSpec.Mono) (hBweMono : bwriteExSpec.Mono)
    (hRand : ∀ fnPtr, Spec.Ssl.SslLib.RandFnDispatch (Ψ ro) fnPtr) :
    let hFlushS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.sslFlushWriteBufSpec ro bwriteSpec bwriteExSpec)
    let hFillS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.sslFillReadBufSpec ro breadSpec)
    let hAbortS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.sslAbortWithAlertSpec (m7FailEmitCapSpec ro) hFlushS)
    let hReadNextS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.sslReadNextRecordSpec ro hFillS hAbortS)
    let hDoHsS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.bsslSslDoHandshakeDirectSpec hFlushS
        (Spec.Ssl.Tls13M7Adapters.SpecMono Spec.Ssl.SslLib.sslRandBytesNonzeroSpec)
        (Spec.Ssl.Tls13M7Adapters.SpecMono (Spec.Ssl.SslLib.sslRandServerRandomSpec ro))
        (Spec.Ssl.Tls13M7Adapters.SpecMono (Spec.Ssl.Tls13Enc.bsslTls13FailClosedSpec ro))
        (Spec.Ssl.Tls13M7Adapters.SpecMono
          (Spec.Ssl.HandshakeClient.bsslTls13BuildClientHelloRecSpec ro))
        hReadNextS (m7CliRecvCapSpec ro) (m7SrvStepCapSpec ro) m7ConsumeSpec)
    let hReadImplS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.sslReadImplDirectSpec ro hFlushS hDoHsS hReadNextS (m7AppRecvCapSpec ro)
        m7ConsumeSpec)
    let hPeekS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.bsslSslPeekDirectSpec hReadImplS)
    let hSetConnS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.bsslSslSetConnectStateSpec
        (Spec.Ssl.Tls13M7Adapters.SpecMono (Spec.Ssl.Handshake.bsslSslHandshakeInitSpec ro)))
    (bsslTls13M7Env Ψ ro).Has "bssl_bio_init" Spec.Ssl.SslLib.bsslBioInitSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_bio_s_mem_bio" (Spec.Ssl.SslLib.bsslBioSMemBioSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "ssl_ct_is_all_zero" (Spec.Ssl.SslLib.sslCtIsAllZeroSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "ssl_rand_bytes_nonzero" Spec.Ssl.SslLib.sslRandBytesNonzeroSpec ∧
    (bsslTls13M7Env Ψ ro).Has "ssl_rand_server_random"
      (Spec.Ssl.SslLib.sslRandServerRandomSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_set_rand" Spec.Ssl.SslLib.bsslSslSetRandSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_init" Spec.Ssl.SslLib.bsslSslInitSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_set_bio" Spec.Ssl.SslLib.bsslSslSetBioSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_set_arena" Spec.Ssl.SslLib.bsslSslSetArenaSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_pending" Spec.Ssl.SslLib.bsslSslPendingSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_in_init" Spec.Ssl.SslLib.bsslSslInInitSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_is_init_finished"
      Spec.Ssl.SslLib.bsslSslIsInitFinishedSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_get_shutdown" Spec.Ssl.SslLib.bsslSslGetShutdownSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_get_error" Spec.Ssl.SslLib.bsslSslGetErrorDirectSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_do_handshake" hDoHsS ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_connect"
      (Spec.Ssl.SslLib.bsslSslConnectSpec hSetConnS hDoHsS) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_accept" (Spec.Ssl.SslLib.bsslSslAcceptSpec hDoHsS) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_peek" hPeekS ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_read" (Spec.Ssl.SslLib.bsslSslReadDirectSpec hPeekS) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_write"
      (Spec.Ssl.SslLib.bsslSslWriteDirectSpec hDoHsS hFlushS (m7AppSendCapSpec ro)) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_key_update"
      (Spec.Ssl.SslLib.bsslSslKeyUpdateDirectSpec hFlushS (m7SendKuCapSpec ro)) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_shutdown"
      (Spec.Ssl.SslLib.bsslSslShutdownDirectSpec hFlushS (m7CloseNotifyCapSpec ro) hReadImplS) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_client_feed_bytes_m7b"
      (Spec.Ssl.SslLib.bsslTls13ClientFeedBytesM7bSpec ro (m7FailEmitCapSpec ro)
        (m7CliRecvCapSpec ro) m7ConsumeSpec) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_server_feed_bytes_m7b"
      (Spec.Ssl.SslLib.bsslTls13ServerFeedBytesM7bSpec ro (m7FailEmitCapSpec ro)
        (m7SrvStepCapSpec ro) m7ConsumeSpec) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_app_feed_bytes"
      (Spec.Ssl.SslLib.bsslTls13AppFeedBytesSpec ro (m7FailEmitCapSpec ro)
        (m7AppRecvCapSpec ro) m7ConsumeSpec) := by
  open Src.Ssl.SslLib Proofs.Ssl.SslLib Proofs.Ssl.Tls13M7Adapters in
  have hCp := hM6.memcpy; have hZr := hM6.memzero; have hEq := hM6.ctMemeq
  have hFc := hM6T.failClosed; have hHsI := hM6T.handshakeInit
  have hBch := hM6T.buildClientHelloRec
  have ⟨_, hFeC, hCnC, hSendC, hKuC, hRecvC, hCliC, hSrvC⟩ :=
    bsslTls13M7Env_has_m7_adapters Ψ ro hM6 hM6T
  have hFeM := bsslTls13M7Env_has_specMono hFeC
  have hCnM := bsslTls13M7Env_has_specMono hCnC
  have hSendM := bsslTls13M7Env_has_specMono hSendC
  have hKuM := bsslTls13M7Env_has_specMono hKuC
  have hRecvM := bsslTls13M7Env_has_specMono hRecvC
  have hCliM := bsslTls13M7Env_has_specMono hCliC
  have hSrvM := bsslTls13M7Env_has_specMono hSrvC
  have hU16 := m7_wS Ψ ro (g := sl_u16) (sl_u16_wp ro _ _)
  have hCons := bsslTls13M7Env_has_specMono (m7_wS Ψ ro (g := sl_consume_read_buf)
    (sl_consume_read_buf_wp ro _ _))
  have hAllZ := m7_wS Ψ ro (g := ssl_ct_is_all_zero) (ssl_ct_is_all_zero_wp ro _ _)
  have hRandNz := m7_wS Ψ ro (g := ssl_rand_bytes_nonzero)
    (ssl_rand_bytes_nonzero_wp ro _ _ hZr hAllZ hRand)
  have hRandSrv := m7_wS Ψ ro (g := ssl_rand_server_random)
    (ssl_rand_server_random_wp ro _ _ hRandNz hEq hZr hRo.hrrRand)
  have hInInit := m7_wS Ψ ro (g := bssl_ssl_in_init) (bssl_ssl_in_init_wp ro _ _)
  have hFlush := bsslTls13M7Env_has_specMono (m7_wS Ψ ro (g := ssl_flush_write_buf)
    (ssl_flush_write_buf_wp ro _ _ hBioWr hBwMono hBweMono))
  have hFill := bsslTls13M7Env_has_specMono (m7_wS Ψ ro (g := ssl_fill_read_buf)
    (ssl_fill_read_buf_wp ro _ _ hBioRd hBrMono))
  have hAbort := bsslTls13M7Env_has_specMono (m7_wS Ψ ro (g := ssl_abort_with_alert)
    (ssl_abort_with_alert_wp ro _ _ hFeM (specMono_mono _) hFlush (specMono_mono _)))
  have hRdNxt := bsslTls13M7Env_has_specMono (m7_wS Ψ ro (g := ssl_read_next_record)
    (ssl_read_next_record_wp ro _ _ hFill (specMono_mono _) hU16 hAbort (specMono_mono _)))
  have hDoHs := bsslTls13M7Env_has_specMono (m7_wS Ψ ro (g := bssl_ssl_do_handshake)
    (bssl_ssl_do_handshake_wp ro _ _ hFlush (specMono_mono _)
      (bsslTls13M7Env_has_specMono hRandNz) (specMono_mono _)
      (bsslTls13M7Env_has_specMono hRandSrv) (specMono_mono _) hZr
      (bsslTls13M7Env_has_specMono hFc) (specMono_mono _)
      (bsslTls13M7Env_has_specMono hBch) (specMono_mono _)
      hRdNxt (specMono_mono _) hCliM (specMono_mono _) hSrvM (specMono_mono _)
      hCons (specMono_mono _)))
  have hRdImpl := bsslTls13M7Env_has_specMono (m7_wS Ψ ro (g := ssl_read_impl)
    (ssl_read_impl_wp ro _ _ hInInit hFlush (specMono_mono _) hDoHs (specMono_mono _)
      hRdNxt (specMono_mono _) hRecvM (specMono_mono _) hCons (specMono_mono _) hCp hZr))
  have hPeek := bsslTls13M7Env_has_specMono (m7_wS Ψ ro (g := bssl_ssl_peek)
    (bssl_ssl_peek_wp ro _ _ hRdImpl (specMono_mono _) hCp))
  have hSetConn := bsslTls13M7Env_has_specMono (m7_wS Ψ ro (g := bssl_ssl_set_connect_state)
    (bssl_ssl_set_connect_state_wp ro _ _ (bsslTls13M7Env_has_specMono hHsI) (specMono_mono _)))
  have hRr := m7_wS Ψ ro (g := ssl_bio_retry_reason_to_error)
    (ssl_bio_retry_reason_to_error_wp ro _ _)
  exact ⟨m7_wS Ψ ro (g := bssl_bio_init) (bssl_bio_init_wp ro _ _),
    m7_wS Ψ ro (g := bssl_bio_s_mem_bio) (bssl_bio_s_mem_bio_wp ro _ _),
    hAllZ, hRandNz, hRandSrv,
    m7_wS Ψ ro (g := bssl_ssl_set_rand) (bssl_ssl_set_rand_wp ro _ _),
    m7_wS Ψ ro (g := bssl_ssl_init) (bssl_ssl_init_wp ro _ _ hZr),
    m7_wS Ψ ro (g := bssl_ssl_set_bio) (bssl_ssl_set_bio_wp ro _ _),
    m7_wS Ψ ro (g := bssl_ssl_set_arena) (bssl_ssl_set_arena_wp ro _ _),
    m7_wS Ψ ro (g := bssl_ssl_pending) (bssl_ssl_pending_wp ro _ _),
    hInInit,
    m7_wS Ψ ro (g := bssl_ssl_is_init_finished) (bssl_ssl_is_init_finished_wp ro _ _ hInInit),
    m7_wS Ψ ro (g := bssl_ssl_get_shutdown) (bssl_ssl_get_shutdown_wp ro _ _),
    m7_wS Ψ ro (g := bssl_ssl_get_error) (bssl_ssl_get_error_wp ro _ _ hRr),
    hDoHs,
    m7_wS Ψ ro (g := bssl_ssl_connect)
      (bssl_ssl_connect_wp ro _ _ hSetConn (specMono_mono _) hDoHs (specMono_mono _)),
    m7_wS Ψ ro (g := bssl_ssl_accept) (bssl_ssl_accept_wp ro _ _ hDoHs (specMono_mono _)),
    hPeek,
    m7_wS Ψ ro (g := bssl_ssl_read) (bssl_ssl_read_wp ro _ _ hPeek (specMono_mono _) hZr),
    m7_wS Ψ ro (g := bssl_ssl_write)
      (bssl_ssl_write_wp ro _ _ hInInit hDoHs (specMono_mono _) hFlush (specMono_mono _)
        hSendM (specMono_mono _)),
    m7_wS Ψ ro (g := bssl_ssl_key_update)
      (bssl_ssl_key_update_wp ro _ _ hInInit hFlush (specMono_mono _) hKuM (specMono_mono _)),
    m7_wS Ψ ro (g := bssl_ssl_shutdown)
      (bssl_ssl_shutdown_wp ro _ _ hInInit hFlush (specMono_mono _) hCnM (specMono_mono _)
        hRdImpl (specMono_mono _)),
    m7_wS Ψ ro (g := bssl_tls13_client_feed_bytes_m7b)
      (bssl_tls13_client_feed_bytes_m7b_wp ro _ _ hFeM (specMono_mono _) hCp hU16
        hCliM (specMono_mono _) hCons (specMono_mono _)),
    m7_wS Ψ ro (g := bssl_tls13_server_feed_bytes_m7b)
      (bssl_tls13_server_feed_bytes_m7b_wp ro _ _ hFeM (specMono_mono _) hCp hU16
        hSrvM (specMono_mono _) hCons (specMono_mono _)),
    m7_wS Ψ ro (g := bssl_tls13_app_feed_bytes)
      (bssl_tls13_app_feed_bytes_wp ro _ _ hFeM (specMono_mono _) hCp hU16
        hRecvM (specMono_mono _) hCons (specMono_mono _))⟩

/-- Capability bundle for ALL `7/7` `BIO_f_ssl` filter BIO functions (`Src.Ssl.BioSsl`) wired to
the real `SSL_*` entrypoints inside `bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Env_has_bio_ssl (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hRo : BsslM7RoOk ro) (hM6 : BsslM7M6CoreDeps Ψ ro) (hM6T : BsslM7M6TlsDeps Ψ ro)
    {breadSpec bwriteSpec : Spec [i64, i64, i32] [i32]}
    {bwriteExSpec : Spec [i64, i64, i64, i64] [i32]}
    (hBioRd : Spec.Ssl.SslLib.BioReadDispatch ro (Ψ ro) breadSpec) (hBrMono : breadSpec.Mono)
    (hBioWr : Spec.Ssl.SslLib.BioWriteDispatch ro (Ψ ro) bwriteSpec bwriteExSpec)
    (hBwMono : bwriteSpec.Mono) (hBweMono : bwriteExSpec.Mono)
    (hRand : ∀ fnPtr, Spec.Ssl.SslLib.RandFnDispatch (Ψ ro) fnPtr) :
    let hFlushS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.sslFlushWriteBufSpec ro bwriteSpec bwriteExSpec)
    let hFillS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.sslFillReadBufSpec ro breadSpec)
    let hAbortS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.sslAbortWithAlertSpec (m7FailEmitCapSpec ro) hFlushS)
    let hReadNextS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.sslReadNextRecordSpec ro hFillS hAbortS)
    let hDoHsS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.bsslSslDoHandshakeDirectSpec hFlushS
        (Spec.Ssl.Tls13M7Adapters.SpecMono Spec.Ssl.SslLib.sslRandBytesNonzeroSpec)
        (Spec.Ssl.Tls13M7Adapters.SpecMono (Spec.Ssl.SslLib.sslRandServerRandomSpec ro))
        (Spec.Ssl.Tls13M7Adapters.SpecMono (Spec.Ssl.Tls13Enc.bsslTls13FailClosedSpec ro))
        (Spec.Ssl.Tls13M7Adapters.SpecMono
          (Spec.Ssl.HandshakeClient.bsslTls13BuildClientHelloRecSpec ro))
        hReadNextS (m7CliRecvCapSpec ro) (m7SrvStepCapSpec ro) m7ConsumeSpec)
    let hReadImplS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.sslReadImplDirectSpec ro hFlushS hDoHsS hReadNextS (m7AppRecvCapSpec ro)
        m7ConsumeSpec)
    let hPeekS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.bsslSslPeekDirectSpec hReadImplS)
    let hReadS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.bsslSslReadDirectSpec hPeekS)
    let hWriteS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.bsslSslWriteDirectSpec hDoHsS hFlushS (m7AppSendCapSpec ro))
    let hShutS := Spec.Ssl.Tls13M7Adapters.SpecMono
      (Spec.Ssl.SslLib.bsslSslShutdownDirectSpec hFlushS (m7CloseNotifyCapSpec ro) hReadImplS)
    let hErrS := Spec.Ssl.Tls13M7Adapters.SpecMono Spec.Ssl.SslLib.bsslSslGetErrorDirectSpec
    let hPendS := Spec.Ssl.Tls13M7Adapters.SpecMono Spec.Ssl.SslLib.bsslSslPendingSpec
    (bsslTls13M7Env Ψ ro).Has "bssl_bio_f_ssl" (Spec.Ssl.BioSsl.bsslBioFSslSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bio_ssl_create" Spec.Ssl.BioSsl.bioSslCreateSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bio_ssl_callback_ctrl" Spec.Ssl.BioSsl.bioSslCallbackCtrlSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bio_ssl_destroy" (Spec.Ssl.BioSsl.bioSslDestroySpec hShutS) ∧
    (bsslTls13M7Env Ψ ro).Has "bio_ssl_bread" (Spec.Ssl.BioSsl.bioSslBreadSpec hReadS hErrS) ∧
    (bsslTls13M7Env Ψ ro).Has "bio_ssl_bwrite" (Spec.Ssl.BioSsl.bioSslBwriteSpec hWriteS hErrS) ∧
    (bsslTls13M7Env Ψ ro).Has "bio_ssl_ctrl" (Spec.Ssl.BioSsl.bioSslCtrlCoreSpec hPendS) := by
  open Src.Ssl.BioSsl Proofs.Ssl.BioSsl Proofs.Ssl.Tls13M7Adapters in
  have ⟨_, _, _, _, _, _, _, _, _, hPend, _, _, _, hErr, _, _, _, _, hRd, hWr, _, hSh, _, _, _⟩ :=
    bsslTls13M7Env_has_ssl_lib Ψ ro hRo hM6 hM6T hBioRd hBrMono hBioWr hBwMono hBweMono hRand
  have hRdM := bsslTls13M7Env_has_specMono hRd
  have hWrM := bsslTls13M7Env_has_specMono hWr
  have hShM := bsslTls13M7Env_has_specMono hSh
  have hErrM := bsslTls13M7Env_has_specMono hErr
  have hPendM := bsslTls13M7Env_has_specMono hPend
  exact ⟨m7_wB Ψ ro (g := bssl_bio_f_ssl) (bssl_bio_f_ssl_wp ro _ _),
    m7_wB Ψ ro (g := bio_ssl_create) (bio_ssl_create_wp ro _ _),
    m7_wB Ψ ro (g := bio_ssl_callback_ctrl) (bio_ssl_callback_ctrl_wp ro _ _),
    m7_wB Ψ ro (g := bio_ssl_destroy) (bio_ssl_destroy_wp ro _ _ hShM (specMono_mono _)),
    m7_wB Ψ ro (g := bio_ssl_bread)
      (bio_ssl_bread_wp ro _ _ hRdM (specMono_mono _) hErrM (specMono_mono _)),
    m7_wB Ψ ro (g := bio_ssl_bwrite)
      (bio_ssl_bwrite_wp ro _ _ hWrM (specMono_mono _) hErrM (specMono_mono _)),
    m7_wB Ψ ro (g := bio_ssl_ctrl) (bio_ssl_ctrl_wp ro _ _ hPendM (specMono_mono _))⟩

/-! ## 7. M7-C2 PSK Resumption & mTLS Capability Bundle (`bsslTls13M7Env_has_psk_mtls`) -/

/-- Capability bundle for the complete M7-C2 RFC 8446 §4.2.11 PSK resumption, `NewSessionTicket`,
and mTLS client-auth suite (`Src.Ssl.Tls13PskMtls`) inside `bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Env_has_psk_mtls (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hRo : BsslM7RoOk ro) (hV : BsslM7VtableCodeOk ro (Ψ ro))
    (hM6 : BsslM7M6CoreDeps Ψ ro) (hM6T : BsslM7M6TlsDeps Ψ ro) :
    (bsslTls13M7Env Ψ ro).Has "bssl_session_init" Spec.Ssl.Tls13PskMtls.bsslSessionInitSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_derive_resumption_master_secret"
      (Spec.Ssl.Tls13PskMtls.bsslTls13DeriveResumptionMasterSecretSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_derive_session_psk"
      (Spec.Ssl.Tls13PskMtls.bsslTls13DeriveSessionPskSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_compute_psk_binder_from_hash"
      (Spec.Ssl.Tls13PskMtls.bsslTls13ComputePskBinderFromHashSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_compute_psk_binder"
      (Spec.Ssl.Tls13PskMtls.bsslTls13ComputePskBinderSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_verify_psk_binder"
      (Spec.Ssl.Tls13PskMtls.bsslTls13VerifyPskBinderSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_build_new_session_ticket"
      (Spec.Ssl.Tls13PskMtls.bsslTls13BuildNewSessionTicketSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_parse_new_session_ticket"
      (Spec.Ssl.Tls13PskMtls.bsslTls13ParseNewSessionTicketSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_add_psk_modes_ext"
      Spec.Ssl.Tls13PskMtls.bsslTls13AddPskModesExtSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_add_sh_psk_ext"
      Spec.Ssl.Tls13PskMtls.bsslTls13AddShPskExtSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_parse_sh_psk_ext"
      (Spec.Ssl.Tls13PskMtls.bsslTls13ParseShPskExtSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_parse_ch_psk_exts"
      (Spec.Ssl.Tls13PskMtls.bsslTls13ParseChPskExtsSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_build_ch_psk_ext"
      (Spec.Ssl.Tls13PskMtls.bsslTls13BuildChPskExtSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_build_cert_request"
      (Spec.Ssl.Tls13PskMtls.bsslTls13BuildCertRequestSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_parse_cert_request"
      (Spec.Ssl.Tls13PskMtls.bsslTls13ParseCertRequestSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_build_client_cert"
      (Spec.Ssl.Tls13PskMtls.bsslTls13BuildClientCertSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_build_client_cert_verify"
      (Spec.Ssl.Tls13PskMtls.bsslTls13BuildClientCertVerifySpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_srv_read_client_cert"
      (Spec.Ssl.Tls13PskMtls.bsslTls13SrvReadClientCertSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_srv_read_client_cert_verify"
      (Spec.Ssl.Tls13PskMtls.bsslTls13SrvReadClientCertVerifySpec ro) := by
  open Src.Ssl.Tls13PskMtls Proofs.Ssl.Tls13PskMtls in
  have hCp := hM6.memcpy; have hZr := hM6.memzero; have hEq := hM6.ctMemeq
  have hEdV := hM6.ed25519Verify; have hEdS := hM6.ed25519Sign
  have hTrI := hM6T.transcriptInit; have hTrU := hM6T.transcriptUpdate
  have hTrH := hM6T.transcriptInitHash; have hTrG := hM6T.transcriptGetHash
  have hExL := hM6T.hkdfExpandLabel; have hCvIn := hM6T.certVerifySigInput
  have hS2 := hM6.evpSha256; have hS3 := hM6.evpSha384; have hVc := hM6.ksValidCipher
  have hDer := hM6T.hsDeriveSecret; have hEmp := hM6T.hsExpandEmpty
  have hExt := bsslTls13M7Env_has_hs_hkdf_extract Ψ ro hCp hZr hVc
  have hR16 := m7_wP Ψ ro (g := pm_read_u16) (pm_read_u16_wp ro _ _)
  have hR24 := m7_wP Ψ ro (g := pm_read_u24) (pm_read_u24_wp ro _ _)
  have hR32 := m7_wP Ψ ro (g := pm_read_u32) (pm_read_u32_wp ro _ _)
  have hW16 := m7_wP Ψ ro (g := pm_write_u16) (pm_write_u16_wp ro _ _)
  have hW24 := m7_wP Ψ ro (g := pm_write_u24) (pm_write_u24_wp ro _ _)
  have hW32 := m7_wP Ψ ro (g := pm_write_u32) (pm_write_u32_wp ro _ _)
  have hVal := m7_wP Ψ ro (g := pm_valid_cipher) (pm_valid_cipher_wp ro _ _)
  have hSessI := m7_wP Ψ ro (g := bssl_session_init) (bssl_session_init_wp ro _ _ hZr)
  have hPrior := m7_wP Ψ ro (g := pm_has_prior_ext) (pm_has_prior_ext_wp ro _ _ hR16)
  have hPmH := bsslTls13M7Env_has_pm_hmac_hash Ψ ro hZr
  have hRms := m7_wP Ψ ro (g := bssl_tls13_derive_resumption_master_secret)
    (bssl_tls13_derive_resumption_master_secret_wp ro _ _ hRo.pskMtls hVal hDer)
  have hPsk := m7_wP Ψ ro (g := bssl_tls13_derive_session_psk)
    (bssl_tls13_derive_session_psk_wp ro _ _ hRo.m6.nullRo hRo.pskMtls hRo.m6.evpMd hVal hS2 hS3
      hExL)
  have hBfh := m7_wP Ψ ro (g := bssl_tls13_compute_psk_binder_from_hash)
    (bssl_tls13_compute_psk_binder_from_hash_wp ro _ _ hRo.m6.nullRo hRo.pskMtls hVal hZr hExt
      hDer hEmp hPmH)
  have hBnd := m7_wP Ψ ro (g := bssl_tls13_compute_psk_binder)
    (bssl_tls13_compute_psk_binder_wp ro _ _ hRo.m6.nullRo hRo.m6.evpMd hVal hTrI hTrH hTrU hTrG
      hBfh hCp hZr)
  have hVerB := m7_wP Ψ ro (g := bssl_tls13_verify_psk_binder)
    (bssl_tls13_verify_psk_binder_wp ro _ _ hRo.m6.nullRo hBnd hEq hZr)
  have hValN := m7_wP Ψ ro (g := pm_validate_nst_exts) (pm_validate_nst_exts_wp ro _ _ hR16 hPrior)
  have hBNst := m7_wP Ψ ro (g := bssl_tls13_build_new_session_ticket)
    (bssl_tls13_build_new_session_ticket_wp ro _ _ hW16 hW24 hW32 hCp)
  have hPNst := m7_wP Ψ ro (g := bssl_tls13_parse_new_session_ticket)
    (bssl_tls13_parse_new_session_ticket_wp ro _ _ hRo.m6.nullRo hVal hR16 hR24 hR32 hValN hSessI
      hPsk hCp)
  have hAddM := m7_wP Ψ ro (g := bssl_tls13_add_psk_modes_ext)
    (bssl_tls13_add_psk_modes_ext_wp ro _ _ hW16)
  have hAddS := m7_wP Ψ ro (g := bssl_tls13_add_sh_psk_ext)
    (bssl_tls13_add_sh_psk_ext_wp ro _ _ hW16)
  have hParS := m7_wP Ψ ro (g := bssl_tls13_parse_sh_psk_ext)
    (bssl_tls13_parse_sh_psk_ext_wp ro _ _ hR16)
  have hChB := m7_wP Ψ ro (g := pm_parse_ch_psk_body) (pm_parse_ch_psk_body_wp ro _ _ hR16 hR32)
  have hPCh := m7_wP Ψ ro (g := bssl_tls13_parse_ch_psk_exts)
    (bssl_tls13_parse_ch_psk_exts_wp ro _ _ hR16 hPrior hChB)
  have hBCh := m7_wP Ψ ro (g := bssl_tls13_build_ch_psk_ext)
    (bssl_tls13_build_ch_psk_ext_wp ro _ _ hRo.m6.nullRo hVal hR16 hR24 hW16 hW24 hW32 hCp hBnd hZr)
  have hBCr := m7_wP Ψ ro (g := bssl_tls13_build_cert_request)
    (bssl_tls13_build_cert_request_wp ro _ _ hW16 hW24)
  have hPCr := m7_wP Ψ ro (g := bssl_tls13_parse_cert_request)
    (bssl_tls13_parse_cert_request_wp ro _ _ hR16 hR24 hPrior)
  have hBCc := m7_wP Ψ ro (g := bssl_tls13_build_client_cert)
    (bssl_tls13_build_client_cert_wp ro _ _ hW24 hCp)
  have hBCv := m7_wP Ψ ro (g := bssl_tls13_build_client_cert_verify)
    (bssl_tls13_build_client_cert_verify_wp ro _ _ hRo.m6.nullRo hCvIn hEdS hZr hW16)
  have hRCc := m7_wP Ψ ro (g := bssl_tls13_srv_read_client_cert)
    (bssl_tls13_srv_read_client_cert_wp ro _ _ hRo.m6.nullRo hR24 hV.x509Verify hTrU)
  have hRCv := m7_wP Ψ ro (g := bssl_tls13_srv_read_client_cert_verify)
    (bssl_tls13_srv_read_client_cert_verify_wp ro _ _ hRo.m6.nullRo hR16 hR24 hCvIn hEdV hZr hTrU)
  exact ⟨hSessI, hRms, hPsk, hBfh, hBnd, hVerB, hBNst, hPNst, hAddM, hAddS, hParS, hPCh, hBCh,
    hBCr, hPCr, hBCc, hBCv, hRCc, hRCv⟩

#assert_std3 bsslTls13M7Env_has_ecdsa
#assert_std3 bsslTls13M7Env_has_keccak
#assert_std3 bsslTls13M7Env_has_mlkem
#assert_std3 bsslTls13M7Env_has_rsapss
#assert_std3 bsslTls13M7Env_has_m7_adapters
#assert_std3 bsslTls13M7Env_has_tls_record_m7b
#assert_std3 bsslTls13M7Env_has_webpki
#assert_std3 bsslTls13M7Env_has_ssl_lib
#assert_std3 bsslTls13M7Env_has_bio_ssl
#assert_std3 bsslTls13M7Env_has_psk_mtls

end LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Caps
