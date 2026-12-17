/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.FiatCrypto.P384Ecc.BoringSslProgram
public import LeanQbe.T.Examples.BoringSsl.Src.Full
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecordM7b
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.BioSsl
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13M7Adapters
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed `644`-Function BoringSSL TLS 1.3 M7 Module (`BoringSsl.Src.FullM7`)

Composes the complete closed BoringSSL M7 TLS 1.3 module `bsslTls13M7Mod` (`644` functions, `0`
externs, `0` exits, `0` `call_table`s, `66` unique `.rodata`/`.data.rel.ro` entries with real
relocations, genuine `Expr.fnAddr`/`Expr.callInd` dispatch, and `644/644` DOIT safety):
- `183` CryptoBase functions (`160` M6 `bsslCryptoBaseFns` + `23` `FiatCrypto.P384Ecc.p384BsslFns`)
- `210` non-superseded M6 C++0 functions (dropping the `8` identical-signature X.509 helpers
  upgraded in-place by `WebPki`)
- `251` M7 C++0 functions (`30` `Ecdsa` + `12` `Keccak` + `38` `MlKem` + `29` `RsaPss` +
  `46` `WebPki` + `2` `TlsRecordM7b` + `7` `BioSsl` + `49` `SslLib` + `30` `PskMtls` +
  `8` `Tls13M7Adapters`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.FullM7

open LeanQbe.T LeanQbe.T.SemExt
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Full

/-! ## 1. M7 Module Slices & Closed `644`-Function Topological Order -/

/-- `183` CryptoBase primitive functions (`160` M6 + `23` NIST P-384). -/
@[expose] public def bsslM7CryptoBaseFns : List Fn :=
  bsslCryptoBaseFns ++ LeanQbe.T.Examples.FiatCrypto.P384Ecc.p384BsslFns

/-- `9` non-superseded legacy M6 X.509 Ed25519 functions (the `8` upgraded DER/DN/time helpers
come from `Src.Crypto.X509.WebPki`). -/
@[expose] public def bsslM7X509LegacyFns : List Fn :=
  [ Crypto.X509.X509.asym_is_ed25519_alg_seq
  , Crypto.X509.X509.asym_oid_eq3
  , Crypto.X509.X509.asym_check_v3_extensions
  , Crypto.X509.X509.asym_extract_ed25519_cert_impl
  , Crypto.X509.X509.asym_extract_tbs_names
  , Crypto.X509.X509.bssl_x509_extract_ed25519_cert
  , Crypto.X509.X509.bssl_x509_verify_ed25519_der
  , Crypto.X509.X509.bssl_x509_verify_ed25519_ca_depth_der
  , Crypto.X509.X509.bssl_x509_verify_ed25519_ca_der ]

/-- `48` handshake FSM functions (`bssl_hs_fsm_fns` excluding `hs_read_u16`, which is placed
ahead of `WebPki`). -/
@[expose] public def bsslM7HsFsmRestFns : List Fn :=
  bssl_hs_fsm_fns.drop 1

/-- `7` capacity-guarded TLS 1.3 link adapters (`bssl_m7_adapters_fns` excluding
`bssl_ecdsa_p256_verify_raw`, which is placed right before `WebPki`). -/
@[expose] public def bsslM7CapAdapterFns : List Fn :=
  Ssl.Tls13M7Adapters.bssl_m7_adapters_fns.drop 1

/-- Topological concatenation of all `461` M6 + M7 C++0 functions (`210` M6 + `251` M7). -/
@[expose] public def bsslM7C0ppFns : List Fn :=
  bssl_lc_core_fns ++
  bssl_lc_evp_fns ++
  bssl_rec_fns ++
  Ssl.TlsRecordM7b.bssl_tls_record_m7b_fns ++
  bssl_hs_prim_fns ++
  bssl_hs_enc_fns ++
  Crypto.Curve25519.Curve25519.bssl_curve25519_fns ++
  Crypto.Fipsmodule.Ecdsa.Ecdsa.bssl_ecdsa_fns ++
  [Ssl.Tls13M7Adapters.bssl_ecdsa_p256_verify_raw, Ssl.SslX509.hs_read_u16] ++
  Crypto.X509.WebPki.bssl_webpki_fns ++
  bsslM7X509LegacyFns ++
  Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_fns ++
  Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem_fns ++
  Crypto.Fipsmodule.Rsa.RsaPss.bssl_rsa_pss_fns ++
  bsslM7HsFsmRestFns ++
  bssl_wire_fns ++
  bssl_srv_ch_fns ++
  bssl_srv_flight_fns ++
  bssl_srv_fsm_fns ++
  bsslM7CapAdapterFns ++
  Ssl.SslLib.bssl_ssl_lib_fns ++
  Ssl.BioSsl.bssl_bio_ssl_fns ++
  Ssl.Tls13PskMtls.bssl_psk_mtls_all_fns

/-- Complete closed `644`-function BoringSSL M7 TLS 1.3 function list in strict topological
callee-before-caller order. -/
@[expose] public def bsslTls13M7Fns : List Fn :=
  bsslM7CryptoBaseFns ++ bsslM7C0ppFns

/-- Deduplicated `WebPki` `.rodata` (omitting `k_oid_ecdsa_sha256`, whose identical 8-byte table
is already emitted by `Ecdsa.bssl_ecdsa_rodata`). -/
@[expose] public def bsslM7WebPkiRodataDedup : List RodataDef :=
  Crypto.X509.WebPki.bssl_webpki_rodata.filter (fun r => r.name != "k_oid_ecdsa_sha256")

/-- All `66` unique `.rodata` and `.data.rel.ro` definitions across the closed M7 module. -/
@[expose] public def bsslTls13M7Rodata : List RodataDef :=
  bsslTls13AllRodata ++
  Crypto.Fipsmodule.Ecdsa.Ecdsa.bssl_ecdsa_rodata ++
  Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_rodata ++
  Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem_rodata ++
  Crypto.Fipsmodule.Rsa.RsaPss.bssl_rsa_pss_rodata ++
  bsslM7WebPkiRodataDedup ++
  Ssl.BioSsl.bssl_bio_ssl_rodata ++
  Ssl.SslLib.bssl_ssl_lib_rodata ++
  Ssl.Tls13PskMtls.bssl_psk_mtls_all_rodata ++
  Ssl.Tls13M7Adapters.bssl_m7_adapters_rodata

/-- Closed `644`-function BoringSSL M7 TLS 1.3 module (`0` externs, `0` exits, `0` call tables,
real `.data.rel.ro` relocations, `644/644` DOIT-safe). -/
@[expose] public def bsslTls13M7Mod : Module :=
  ⟨bsslTls13M7Fns, [], [], bsslTls13M7Rodata⟩

/-! ## 2. Exact Counts, Names, `.rodata`, Call Tables, & Indirect Calls -/

public theorem bsslTls13M7Mod_externs : bsslTls13M7Mod.externs = [] := rfl
public theorem bsslTls13M7Mod_exits : bsslTls13M7Mod.exits = [] := rfl
public theorem bsslTls13M7Mod_fn_count : bsslTls13M7Mod.fns.length = 644 := by t_kernel_rfl

public theorem bsslTls13M7Mod_allNamesNodup : bsslTls13M7Mod.allNamesNodup :=
  Module.allNamesNodup_of_checkAllNamesNodup (by t_kernel_rfl)

public theorem bsslTls13M7Mod_rodataWf : bsslTls13M7Mod.rodataWf :=
  Module.rodataWf_of_checkRodataWf (by t_kernel_rfl)

private theorem rodata_any_append_left {p : RodataDef → Bool} {xs ys : List RodataDef}
    (h : xs.any p = true) : (xs ++ ys).any p = true := by
  simp only [List.any_append, h, Bool.true_or]

public theorem bsslTls13M7Mod_has_relocs :
    bsslTls13M7Mod.rodata.any RodataDef.hasRelocs = true := by
  have h : bsslTls13AllRodata.any RodataDef.hasRelocs = true := bsslTls13FullMod_has_relocs
  change (bsslTls13AllRodata ++ _).any RodataDef.hasRelocs = true
  exact rodata_any_append_left h

private theorem bssl_srv_fsm_uses_callInd_m7 :
    bssl_srv_fsm_fns.any (fun fn => bsslTflatHasCallInd (reifyFunc fn.body)) = true := by
  t_kernel_rfl

public theorem bsslTls13M7Mod_uses_callInd :
    bsslModUsesCallInd bsslTls13M7Mod = true := by
  obtain ⟨f, hf, hci⟩ := List.any_eq_true.mp bssl_srv_fsm_uses_callInd_m7
  apply List.any_eq_true.mpr
  refine ⟨f, ?_, hci⟩
  simp only [bsslTls13M7Mod, bsslTls13M7Fns, bsslM7C0ppFns, List.mem_append, hf, true_or, or_true]

/-! ## 3. Zero Call Tables (`bsslTls13M7Mod_no_callTables`) & Full DOIT Safety (`644/644`) -/

private theorem all_append {α : Type _} {p : α → Bool} {xs ys : List α}
    (hx : xs.all p = true) (hy : ys.all p = true) : (xs ++ ys).all p = true := by
  simp only [List.all_append, hx, hy, Bool.and_self]

private theorem all_drop {α : Type _} {p : α → Bool} {xs : List α} {n : Nat}
    (h : xs.all p = true) : (xs.drop n).all p = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (List.mem_of_mem_drop hx)

private theorem m6_base_no_ct : bsslCryptoBaseFns.all bsslFnNoCallTable = true := by
  have h := bsslTls13FullMod_no_callTables
  simp only [bsslTls13FullMod, bsslTls13FullFns, List.all_append, Bool.and_eq_true] at h
  exact h.1

private theorem p384_no_ct :
    LeanQbe.T.Examples.FiatCrypto.P384Ecc.p384BsslFns.all bsslFnNoCallTable = true := by
  t_kernel_rfl

public theorem bsslTls13M7Mod_no_callTables :
    bsslTls13M7Mod.fns.all bsslFnNoCallTable = true := by
  have hC0m6 : bsslC0ppFns.all bsslFnNoCallTable = true := by
    have h := bsslTls13FullMod_no_callTables
    simp only [bsslTls13FullMod, bsslTls13FullFns, List.all_append, Bool.and_eq_true] at h
    exact h.2
  simp only [bsslC0ppFns, bssl_asym_fns, List.all_append, Bool.and_eq_true] at hC0m6
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h6⟩, ⟨h7, _⟩⟩, hFsm⟩, h16⟩, h17⟩, h18⟩, h19⟩ := hC0m6
  have h4 : Ssl.TlsRecordM7b.bssl_tls_record_m7b_fns.all bsslFnNoCallTable = true := by
    t_kernel_rfl
  have h8 : Crypto.Fipsmodule.Ecdsa.Ecdsa.bssl_ecdsa_fns.all bsslFnNoCallTable = true := by
    t_kernel_rfl
  have h9 : [Ssl.Tls13M7Adapters.bssl_ecdsa_p256_verify_raw, Ssl.SslX509.hs_read_u16].all
      bsslFnNoCallTable = true := by t_kernel_rfl
  have h10 : Crypto.X509.WebPki.bssl_webpki_fns.all bsslFnNoCallTable = true := by t_kernel_rfl
  have h11 : bsslM7X509LegacyFns.all bsslFnNoCallTable = true := by t_kernel_rfl
  have h12 : Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_fns.all bsslFnNoCallTable = true := by
    t_kernel_rfl
  have h13 : Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem_fns.all bsslFnNoCallTable = true := by
    t_kernel_rfl
  have h14 : Crypto.Fipsmodule.Rsa.RsaPss.bssl_rsa_pss_fns.all bsslFnNoCallTable = true := by
    t_kernel_rfl
  have h15 : bsslM7HsFsmRestFns.all bsslFnNoCallTable = true := all_drop hFsm
  have h20 : bsslM7CapAdapterFns.all bsslFnNoCallTable = true := by t_kernel_rfl
  have h21 : Ssl.SslLib.bssl_ssl_lib_fns.all bsslFnNoCallTable = true := by t_kernel_rfl
  have h22 : Ssl.BioSsl.bssl_bio_ssl_fns.all bsslFnNoCallTable = true := by t_kernel_rfl
  have h23 : Ssl.Tls13PskMtls.bssl_psk_mtls_all_fns.all bsslFnNoCallTable = true := by
    t_kernel_rfl
  have hBase := all_append m6_base_no_ct p384_no_ct
  have hC0 : bsslM7C0ppFns.all bsslFnNoCallTable = true := by
    simp only [bsslM7C0ppFns, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
      h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩
  exact all_append hBase hC0

private theorem cryptoBase_doit : bsslM7CryptoBaseFns.all fnIsDoitSafe = true := by
  have h1 : LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfFns.all fnIsDoitSafe = true :=
    LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdf_all_doitSafe
  have h2 : LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns.all fnIsDoitSafe = true := by
    t_kernel_rfl
  have h3 : LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslFns.all fnIsDoitSafe = true :=
    LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslMod_doitSafe
  have h4 : LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslFns.all fnIsDoitSafe = true :=
    LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslMod_doitSafe
  have h5 : LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns.all fnIsDoitSafe = true :=
    LeanQbe.T.Examples.Crypto.X25519.x25519BsslMod_doitSafe
  have h6 : bsslSha512ExtraFns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h7 : bsslEd25519ExtraFns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h8 : LeanQbe.T.Examples.FiatCrypto.P256Ecc.p256BsslFns.all fnIsDoitSafe = true :=
    LeanQbe.T.Examples.FiatCrypto.P256Ecc.p256BsslMod_doitSafe
  have h9 : LeanQbe.T.Examples.FiatCrypto.P384Ecc.p384BsslFns.all fnIsDoitSafe = true :=
    LeanQbe.T.Examples.FiatCrypto.P384Ecc.p384BsslMod_doitSafe
  exact all_append (all_append (all_append (all_append (all_append (all_append
    (all_append (all_append h1 h2) h3) h4) h5) h6) h7) h8) h9

private theorem c0pp_m7_doit : bsslM7C0ppFns.all fnIsDoitSafe = true := by
  have h1 : bssl_lc_core_fns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h2 : bssl_lc_evp_fns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h3 : bssl_rec_fns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h4 : Ssl.TlsRecordM7b.bssl_tls_record_m7b_fns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h5 : bssl_hs_prim_fns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h6 : bssl_hs_enc_fns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h7 : Crypto.Curve25519.Curve25519.bssl_curve25519_fns.all fnIsDoitSafe = true := by
    t_kernel_rfl
  have h8 : Crypto.Fipsmodule.Ecdsa.Ecdsa.bssl_ecdsa_fns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h9 : [Ssl.Tls13M7Adapters.bssl_ecdsa_p256_verify_raw, Ssl.SslX509.hs_read_u16].all
      fnIsDoitSafe = true := by t_kernel_rfl
  have h10 : Crypto.X509.WebPki.bssl_webpki_fns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h11 : bsslM7X509LegacyFns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h12 : Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_fns.all fnIsDoitSafe = true := by
    t_kernel_rfl
  have h13 : Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem_fns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h14 : Crypto.Fipsmodule.Rsa.RsaPss.bssl_rsa_pss_fns.all fnIsDoitSafe = true := by
    t_kernel_rfl
  have h15 : bsslM7HsFsmRestFns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h16 : bssl_wire_fns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h17 : bssl_srv_ch_fns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h18 : bssl_srv_flight_fns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h19 : bssl_srv_fsm_fns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h20 : bsslM7CapAdapterFns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h21 : Ssl.SslLib.bssl_ssl_lib_fns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h22 : Ssl.BioSsl.bssl_bio_ssl_fns.all fnIsDoitSafe = true := by t_kernel_rfl
  have h23 : Ssl.Tls13PskMtls.bssl_psk_mtls_all_fns.all fnIsDoitSafe = true := by t_kernel_rfl
  simp only [bsslM7C0ppFns, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
    h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩

/-- All `644/644` functions in `bsslTls13M7Mod` are hardware DOIT constant-time safe. -/
public theorem bsslTls13M7Mod_doit :
    bsslTls13M7Mod.fns.all SemExt.fnIsDoitSafe = true :=
  all_append cryptoBase_doit c0pp_m7_doit

/-! ## 4. Acyclic `callsOk` (`0` Unresolved Calls Across All `644` Functions) -/

private theorem checkFnsCallsOk_append (exits : List Sym) (extSigs : List SigEntry) :
    ∀ (allowed : List SigEntry) (xs ys : List Fn),
      Module.checkFnsCallsOk exits extSigs allowed (xs ++ ys) =
        (Module.checkFnsCallsOk exits extSigs allowed xs &&
         Module.checkFnsCallsOk exits extSigs (allowed ++ xs.map Fn.sig) ys)
  | _, [], ys => by simp [Module.checkFnsCallsOk]
  | allowed, x :: xs, ys => by
    simp only [List.cons_append, Module.checkFnsCallsOk, List.map_cons,
      checkFnsCallsOk_append exits extSigs (allowed ++ [x.sig]) xs ys, List.append_assoc,
      List.nil_append, Bool.and_assoc]

private theorem check_chunk {xs ys : List Fn} {allowed : List SigEntry}
    (hx : Module.checkFnsCallsOk [] [] allowed xs = true)
    (hy : Module.checkFnsCallsOk [] [] (allowed ++ xs.map Fn.sig) ys = true) :
    Module.checkFnsCallsOk [] [] allowed (xs ++ ys) = true := by
  rw [checkFnsCallsOk_append, hx, hy]; rfl

private theorem list_any_mono {α : Type _} {p : α → Bool} {a b : List α}
    (hsub : ∀ x, x ∈ a → x ∈ b) (h : a.any p = true) : b.any p = true := by
  obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨x, hsub x hx, hp⟩

mutual
  private theorem expr_checkCallsOk_mono {a1 a2 : List SigEntry} {exits : List Sym}
      (hsub : ∀ s, s ∈ a1 → s ∈ a2) {rs : List Ty} :
      ∀ (e : Expr (fun _ => Unit) (fun _ => Unit) rs),
        e.checkCallsOk a1 exits = true → e.checkCallsOk a2 exits = true
    | .let_ _ k, h => expr_checkCallsOk_mono hsub (k (Tup.units _)) h
    | .roAddr _ k, h | .fnAddr _ k, h | .load _ _ k, h => expr_checkCallsOk_mono hsub (k ()) h
    | .store _ _ k, h => expr_checkCallsOk_mono hsub k h
    | .call f (as := as) (bs := bs) _ k _, h => by
      dsimp only [Expr.checkCallsOk] at h ⊢
      rcases (Bool.and_eq_true _ _).mp h with ⟨h1, h2⟩
      exact (Bool.and_eq_true _ _).mpr
        ⟨list_any_mono hsub h1, expr_checkCallsOk_mono hsub (k (Tup.units bs)) h2⟩
    | .callTable tbl (as := as) (bs := bs) _ _ k, h => by
      dsimp only [Expr.checkCallsOk] at h ⊢
      rcases (Bool.and_eq_true _ _).mp h with ⟨h1, h2⟩
      exact (Bool.and_eq_true _ _).mpr
        ⟨List.all_eq_true.mpr fun f hf =>
            list_any_mono hsub (List.all_eq_true.mp h1 f hf),
          expr_checkCallsOk_mono hsub (k (Tup.units bs)) h2⟩
    | .callInd _ (bs := bs) _ k, h => expr_checkCallsOk_mono hsub (k (Tup.units bs)) h
    | .stackalloc _ _ (ts := ts) body k, h => by
      dsimp only [Expr.checkCallsOk] at h ⊢
      rcases (Bool.and_eq_true _ _).mp h with ⟨h1, h2⟩
      exact (Bool.and_eq_true _ _).mpr
        ⟨expr_checkCallsOk_mono hsub (body () ()) h1,
         expr_checkCallsOk_mono hsub (k (Tup.units ts)) h2⟩
    | .jnz _ t e, h => by
      dsimp only [Expr.checkCallsOk] at h ⊢
      rcases (Bool.and_eq_true _ _).mp h with ⟨h1, h2⟩
      exact (Bool.and_eq_true _ _).mpr
        ⟨expr_checkCallsOk_mono hsub t h1, expr_checkCallsOk_mono hsub e h2⟩
    | .jump _ _, h | .ret _, h | .exit _ _, h | .hlt, h => h
    | .group (sig := sig) bodies k, h => by
      dsimp only [Expr.checkCallsOk] at h ⊢
      rcases (Bool.and_eq_true _ _).mp h with ⟨h1, h2⟩
      exact (Bool.and_eq_true _ _).mpr
        ⟨blocks_checkCallsOk_mono hsub (bodies (Tup.units sig)) h1,
         expr_checkCallsOk_mono hsub (k (Tup.units sig)) h2⟩

  private theorem blocks_checkCallsOk_mono {a1 a2 : List SigEntry} {exits : List Sym}
      (hsub : ∀ s, s ∈ a1 → s ∈ a2) {rs : List Ty} :
      ∀ {sig : List (List Ty)} (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig),
        bs.checkCallsOk a1 exits = true → bs.checkCallsOk a2 exits = true
    | _, .nil, h => h
    | _, .cons b bs, h => by
      dsimp only [Blocks.checkCallsOk] at h ⊢
      rcases (Bool.and_eq_true _ _).mp h with ⟨h1, h2⟩
      exact (Bool.and_eq_true _ _).mpr
        ⟨expr_checkCallsOk_mono hsub (b (Tup.units _)) h1,
         blocks_checkCallsOk_mono hsub bs h2⟩
end

private theorem checkFnsCallsOk_mono :
    ∀ {a1 a2 : List SigEntry} {fs : List Fn},
      (∀ s, s ∈ a1 → s ∈ a2) →
      Module.checkFnsCallsOk [] [] a1 fs = true →
      Module.checkFnsCallsOk [] [] a2 fs = true
  | _, _, [], _, _ => rfl
  | a1, a2, f :: fs, hsub, h => by
    dsimp only [Module.checkFnsCallsOk] at h ⊢
    rcases (Bool.and_eq_true _ _).mp h with ⟨h1, h2⟩
    refine (Bool.and_eq_true _ _).mpr
      ⟨expr_checkCallsOk_mono (fun s hs => by simpa using hsub s (by simpa using hs)) _ h1,
       checkFnsCallsOk_mono (fun s hs => by
         simp only [List.mem_append] at hs ⊢
         exact hs.elim (fun h => Or.inl (hsub s h)) Or.inr) h2⟩

private theorem checkFnsCallsOk_of_subset {a1 a2 : List SigEntry} {fs : List Fn}
    (hsub : a1.all (fun s => a2.any (SigEntry.beq s)) = true)
    (h : Module.checkFnsCallsOk [] [] a1 fs = true) :
    Module.checkFnsCallsOk [] [] a2 fs = true :=
  checkFnsCallsOk_mono (fun s hs => by
    obtain ⟨t, ht, hbeq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hsub s hs)
    have heq : s = t := SigEntry.beq_iff_eq.mp hbeq
    exact heq ▸ ht) h

private theorem check_chunk_sub {xs ys : List Fn} {allowed a1 : List SigEntry}
    (hx : Module.checkFnsCallsOk [] [] allowed xs = true)
    (hy : Module.checkFnsCallsOk [] [] a1 ys = true)
    (hsub : a1.all (fun s => (allowed ++ xs.map Fn.sig).any (SigEntry.beq s)) = true) :
    Module.checkFnsCallsOk [] [] allowed (xs ++ ys) = true :=
  check_chunk hx (checkFnsCallsOk_of_subset hsub hy)

private theorem check_chunk_acyclic {xs : List Fn} {M : Module} {allowed : List SigEntry}
    (hx : Module.checkFnsCallsOk [] [] allowed xs = true)
    (hEx : M.exits = []) (hExt : M.externs = []) (hM : M.checkAcyclic = true) :
    Module.checkFnsCallsOk [] [] allowed (xs ++ M.fns) = true := by
  dsimp only [Module.checkAcyclic] at hM; rw [hEx, hExt] at hM
  have h2 := ((Bool.and_eq_true _ _).mp hM).2
  exact check_chunk hx (checkFnsCallsOk_mono (fun _ hs => False.elim (List.not_mem_nil hs))
    (by simpa using h2))

private theorem m7_cryptoBase_callsOk :
    Module.checkFnsCallsOk [] [] [] bsslM7CryptoBaseFns = true := by
  have h1 : Module.checkFnsCallsOk [] [] []
      LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfFns = true := by
    have h := LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfMod_acyclic
    dsimp only [Module.checkAcyclic, LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfMod] at h
    exact ((Bool.and_eq_true _ _).mp h).2
  have h2_0 : Module.checkFnsCallsOk [] [] []
      LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns = true := by t_kernel_rfl
  have h12 := check_chunk h1
    (checkFnsCallsOk_mono (fun _ hs => False.elim (List.not_mem_nil hs)) h2_0)
  have h123 := check_chunk_acyclic h12 (M := LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslMod)
    rfl rfl LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslMod_checkAcyclic
  have h1234 := check_chunk_acyclic h123
    (M := LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslMod) rfl rfl
    LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslMod_checkAcyclic
  have h12345 := check_chunk_acyclic h1234 (M := LeanQbe.T.Examples.Crypto.X25519.x25519BsslMod)
    rfl rfl LeanQbe.T.Examples.Crypto.X25519.x25519BsslMod_checkAcyclic
  have h6_0 : Module.checkFnsCallsOk [] []
      (LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns.map Fn.sig) bsslSha512ExtraFns = true := by
    t_kernel_rfl
  have h16 := check_chunk_sub h12345 h6_0 (by t_kernel_rfl)
  have h7_0 : Module.checkFnsCallsOk [] []
      (LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns.map Fn.sig) bsslEd25519ExtraFns = true := by
    t_kernel_rfl
  have h17 := check_chunk_sub h16 h7_0 (by t_kernel_rfl)
  have h18 : Module.checkFnsCallsOk [] [] [] bsslCryptoBaseFns = true :=
    check_chunk_acyclic h17 (M := LeanQbe.T.Examples.FiatCrypto.P256Ecc.p256BsslMod) rfl rfl
      LeanQbe.T.Examples.FiatCrypto.P256Ecc.p256BsslMod_checkAcyclic
  exact check_chunk_acyclic h18 (M := LeanQbe.T.Examples.FiatCrypto.P384Ecc.p384BsslMod) rfl rfl
    LeanQbe.T.Examples.FiatCrypto.P384Ecc.p384BsslMod_checkAcyclic

private theorem c0pp_m6_pieces :
    Module.checkFnsCallsOk [] [] (bsslCryptoBaseFns.map Fn.sig) bssl_lc_core_fns = true ∧
    Module.checkFnsCallsOk [] [] (bsslCryptoBaseFns.map Fn.sig ++ bssl_lc_core_fns.map Fn.sig)
      bssl_lc_evp_fns = true ∧
    Module.checkFnsCallsOk [] []
      (bsslCryptoBaseFns.map Fn.sig ++ (bssl_lc_core_fns ++ bssl_lc_evp_fns).map Fn.sig)
      bssl_rec_fns = true ∧
    Module.checkFnsCallsOk [] []
      (bsslCryptoBaseFns.map Fn.sig ++
        (bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns).map Fn.sig)
      bssl_hs_prim_fns = true ∧
    Module.checkFnsCallsOk [] []
      (bsslCryptoBaseFns.map Fn.sig ++
        (bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns ++ bssl_hs_prim_fns).map Fn.sig)
      bssl_hs_enc_fns = true ∧
    Module.checkFnsCallsOk [] []
      (bsslCryptoBaseFns.map Fn.sig ++
        (bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns ++ bssl_hs_prim_fns ++
         bssl_hs_enc_fns ++ bssl_asym_fns).map Fn.sig ++ [Ssl.SslX509.hs_read_u16.sig])
      bsslM7HsFsmRestFns = true ∧
    Module.checkFnsCallsOk [] []
      (bsslCryptoBaseFns.map Fn.sig ++
        (bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns ++ bssl_hs_prim_fns ++
         bssl_hs_enc_fns ++ bssl_asym_fns ++ bssl_hs_fsm_fns).map Fn.sig)
      bssl_wire_fns = true ∧
    Module.checkFnsCallsOk [] []
      (bsslCryptoBaseFns.map Fn.sig ++
        (bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns ++ bssl_hs_prim_fns ++
         bssl_hs_enc_fns ++ bssl_asym_fns ++ bssl_hs_fsm_fns ++ bssl_wire_fns).map Fn.sig)
      bssl_srv_ch_fns = true ∧
    Module.checkFnsCallsOk [] []
      (bsslCryptoBaseFns.map Fn.sig ++
        (bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns ++ bssl_hs_prim_fns ++
         bssl_hs_enc_fns ++ bssl_asym_fns ++ bssl_hs_fsm_fns ++ bssl_wire_fns ++
         bssl_srv_ch_fns).map Fn.sig)
      bssl_srv_flight_fns = true ∧
    Module.checkFnsCallsOk [] []
      (bsslCryptoBaseFns.map Fn.sig ++
        (bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns ++ bssl_hs_prim_fns ++
         bssl_hs_enc_fns ++ bssl_asym_fns ++ bssl_hs_fsm_fns ++ bssl_wire_fns ++
         bssl_srv_ch_fns ++ bssl_srv_flight_fns).map Fn.sig)
      bssl_srv_fsm_fns = true := by
  have h := c0pp_callsOk
  simp only [bsslC0ppFns, checkFnsCallsOk_append, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  have h7' : Module.checkFnsCallsOk [] []
      (bsslCryptoBaseFns.map Fn.sig ++
        (bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns ++ bssl_hs_prim_fns ++
         bssl_hs_enc_fns ++ bssl_asym_fns).map Fn.sig ++ [Ssl.SslX509.hs_read_u16.sig])
      bsslM7HsFsmRestFns = true := by
    have hcons : bssl_hs_fsm_fns = Ssl.SslX509.hs_read_u16 :: bsslM7HsFsmRestFns := rfl
    rw [hcons] at h7; simp only [Module.checkFnsCallsOk, Bool.and_eq_true] at h7; exact h7.2
  exact ⟨h1, h2, h3, h4, h5, h7', h8, h9, h10, h11⟩

/-- All `461` C++0 functions in `bsslM7C0ppFns` resolve strictly backward against
`bsslM7CryptoBaseFns` + prior C++0 functions. -/
public theorem bsslM7C0pp_callsOk :
    Module.checkFnsCallsOk [] [] (bsslM7CryptoBaseFns.map Fn.sig) bsslM7C0ppFns = true := by
  obtain ⟨hm1, hm2, hm3, hm5, hm6, hm15, hm16, hm17, hm18, hm19⟩ := c0pp_m6_pieces
  have hc1 :
      Module.checkFnsCallsOk [] [] (bsslM7CryptoBaseFns.map Fn.sig) bssl_lc_core_fns = true :=
    checkFnsCallsOk_of_subset (by t_kernel_rfl) hm1
  have h12 := check_chunk_sub hc1 hm2 (by t_kernel_rfl)
  have h13 := check_chunk_sub h12 hm3 (by t_kernel_rfl)
  have h4_0 : Module.checkFnsCallsOk [] []
      ((bssl_lc_core_fns ++ bssl_rec_fns).map Fn.sig)
      Ssl.TlsRecordM7b.bssl_tls_record_m7b_fns = true := by t_kernel_rfl
  have h14 := check_chunk_sub h13 h4_0 (by t_kernel_rfl)
  have h15 := check_chunk_sub h14 hm5 (by t_kernel_rfl)
  have h16 := check_chunk_sub h15 hm6 (by t_kernel_rfl)
  have h7_0 : Module.checkFnsCallsOk [] []
      ((LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns ++ bsslSha512ExtraFns ++
        bsslEd25519ExtraFns ++ bssl_lc_core_fns).map Fn.sig)
      Crypto.Curve25519.Curve25519.bssl_curve25519_fns = true := by t_kernel_rfl
  have h17 := check_chunk_sub h16 h7_0 (by t_kernel_rfl)
  have h8_0 : Module.checkFnsCallsOk [] []
      ((LeanQbe.T.Examples.FiatCrypto.P256Ecc.p256BsslFns ++ bssl_lc_core_fns ++
        Crypto.Fipsmodule.Digest.Digests.bssl_digests_fns).map Fn.sig)
      Crypto.Fipsmodule.Ecdsa.Ecdsa.bssl_ecdsa_fns = true := by t_kernel_rfl
  have h18 := check_chunk_sub h17 h8_0 (by t_kernel_rfl)
  have h9_0 : Module.checkFnsCallsOk [] []
      (Crypto.Fipsmodule.Ecdsa.Ecdsa.bssl_ecdsa_fns.map Fn.sig)
      [Ssl.Tls13M7Adapters.bssl_ecdsa_p256_verify_raw, Ssl.SslX509.hs_read_u16] = true := by
    t_kernel_rfl
  have h19 := check_chunk_sub h18 h9_0 (by t_kernel_rfl)
  have h10_0 : Module.checkFnsCallsOk [] []
      ((LeanQbe.T.Examples.FiatCrypto.P256Ecc.p256BsslFns ++ bssl_lc_core_fns ++
        Crypto.Fipsmodule.Digest.Digests.bssl_digests_fns ++
        Crypto.Curve25519.Curve25519.bssl_curve25519_fns ++
        [Ssl.Tls13M7Adapters.bssl_ecdsa_p256_verify_raw, Ssl.SslX509.hs_read_u16]).map Fn.sig)
      Crypto.X509.WebPki.bssl_webpki_fns = true := by t_kernel_rfl
  have h110 := check_chunk_sub h19 h10_0 (by t_kernel_rfl)
  have h11_0 : Module.checkFnsCallsOk [] []
      ((bssl_lc_core_fns ++ Crypto.Curve25519.Curve25519.bssl_curve25519_fns ++
        Crypto.X509.WebPki.bssl_webpki_fns).map Fn.sig)
      bsslM7X509LegacyFns = true := by t_kernel_rfl
  have h111 := check_chunk_sub h110 h11_0 (by t_kernel_rfl)
  have h12_0 : Module.checkFnsCallsOk [] []
      (Crypto.Mem.bssl_mem_fns.map Fn.sig)
      Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_fns = true := by t_kernel_rfl
  have h112 := check_chunk_sub h111 h12_0 (by t_kernel_rfl)
  have h13_0 : Module.checkFnsCallsOk [] []
      ((LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns ++ Crypto.Mem.bssl_mem_fns ++
        Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_fns).map Fn.sig)
      Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem_fns = true := by t_kernel_rfl
  have h113 := check_chunk_sub h112 h13_0 (by t_kernel_rfl)
  have h14_0 : Module.checkFnsCallsOk [] []
      ((LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns ++ bsslSha512ExtraFns ++
        Crypto.Mem.bssl_mem_fns ++ Crypto.Fipsmodule.Digest.Digests.bssl_digests_fns ++
        [Crypto.X509.WebPki.bssl_der_get_tlv]).map Fn.sig)
      Crypto.Fipsmodule.Rsa.RsaPss.bssl_rsa_pss_fns = true := by t_kernel_rfl
  have h114 := check_chunk_sub h113 h14_0 (by t_kernel_rfl)
  have h115 := check_chunk_sub h114 hm15 (by t_kernel_rfl)
  have h116 := check_chunk_sub h115 hm16 (by t_kernel_rfl)
  have h117 := check_chunk_sub h116 hm17 (by t_kernel_rfl)
  have h118 := check_chunk_sub h117 hm18 (by t_kernel_rfl)
  have h119 := check_chunk_sub h118 hm19 (by t_kernel_rfl)
  have h20_0 : Module.checkFnsCallsOk [] []
      ((bssl_hs_enc_fns ++ bsslM7HsFsmRestFns ++ bssl_wire_fns ++ bssl_srv_fsm_fns).map Fn.sig)
      bsslM7CapAdapterFns = true := by t_kernel_rfl
  have h120 := check_chunk_sub h119 h20_0 (by t_kernel_rfl)
  have h21_0 : Module.checkFnsCallsOk [] []
      ((Crypto.Mem.bssl_mem_fns ++ Crypto.Bio.BioMem.bssl_bio_mem_fns ++ bssl_hs_enc_fns ++
        bsslM7HsFsmRestFns ++ bssl_wire_fns ++ bssl_srv_fsm_fns ++ bsslM7CapAdapterFns).map Fn.sig)
      Ssl.SslLib.bssl_ssl_lib_fns = true := by t_kernel_rfl
  have h121 := check_chunk_sub h120 h21_0 (by t_kernel_rfl)
  have h22_0 : Module.checkFnsCallsOk [] []
      (Ssl.SslLib.bssl_ssl_lib_fns.map Fn.sig)
      Ssl.BioSsl.bssl_bio_ssl_fns = true := by t_kernel_rfl
  have h122 := check_chunk_sub h121 h22_0 (by t_kernel_rfl)
  have h23_0 : Module.checkFnsCallsOk [] []
      ((LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfFns ++
        LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns ++
        Crypto.Mem.bssl_mem_fns ++ bssl_lc_evp_fns ++ bssl_hs_prim_fns ++
        Crypto.Curve25519.Curve25519.bssl_curve25519_fns ++ bsslM7HsFsmRestFns).map Fn.sig)
      Ssl.Tls13PskMtls.bssl_psk_mtls_all_fns = true := by t_kernel_rfl
  exact check_chunk_sub h122 h23_0 (by t_kernel_rfl)

/-- Closed-module acyclicity (`0` unresolved calls across all `644` functions). -/
public theorem bsslTls13M7Mod_callsOk :
    Module.checkFnsCallsOk [] [] [] bsslTls13M7Mod.fns = true :=
  check_chunk m7_cryptoBase_callsOk (by simpa using bsslM7C0pp_callsOk)

/-! ## 5. `.rodata` Symbol Resolution (`bsslTls13M7Mod_roOk`) & Well-Formedness -/

mutual
  private theorem expr_roOk_mono {r1 r2 : List Sym} (hsub : ∀ s, s ∈ r1 → s ∈ r2) {rs : List Ty} :
      ∀ {e : Expr (fun _ => Unit) (fun _ => Unit) rs}, e.roOk r1 → e.roOk r2
    | .let_ _ k, h => expr_roOk_mono hsub (e := k (Tup.units _)) h
    | .roAddr s k, ⟨hs, hk⟩ => ⟨hsub s hs, expr_roOk_mono hsub (e := k ()) hk⟩
    | .fnAddr _ k, h | .load _ _ k, h => expr_roOk_mono hsub (e := k ()) h
    | .store _ _ k, h => expr_roOk_mono hsub (e := k) h
    | .call _ _ k _, h | .callTable _ _ _ k, h
    | .callInd _ _ k, h => expr_roOk_mono hsub (e := k (Tup.units _)) h
    | .stackalloc _ _ (ts := ts) body k, ⟨hb, hk⟩ =>
      ⟨expr_roOk_mono hsub (e := body () ()) hb, expr_roOk_mono hsub (e := k (Tup.units ts)) hk⟩
    | .jnz _ _ _, ⟨ht, he⟩ => ⟨expr_roOk_mono hsub ht, expr_roOk_mono hsub he⟩
    | .jump _ _, h | .ret _, h | .exit _ _, h | .hlt, h => h
    | .group (sig := sig) bodies k, ⟨hb, hk⟩ =>
      ⟨blocks_roOk_mono hsub (bs := bodies (Tup.units sig)) hb,
       expr_roOk_mono hsub (e := k (Tup.units sig)) hk⟩

  private theorem blocks_roOk_mono {r1 r2 : List Sym} (hsub : ∀ s, s ∈ r1 → s ∈ r2)
      {rs : List Ty} :
      ∀ {sig : List (List Ty)} {bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
        bs.roOk r1 → bs.roOk r2
    | _, .nil, h => h
    | _, .cons b _, ⟨hb, hbs⟩ =>
      ⟨expr_roOk_mono hsub (e := b (Tup.units _)) hb, blocks_roOk_mono hsub hbs⟩
end

private theorem fn_roOk_of_subset {r1 r2 : List Sym} (hsub : r1.all (fun s => r2.contains s) = true)
    {fn : Fn} (h : fn.roOk r1) : fn.roOk r2 :=
  expr_roOk_mono (fun s hs => List.contains_iff_mem.mp (List.all_eq_true.mp hsub s hs)) h

private theorem fns_roOk_of_sub {r1 : List Sym} {fs : List Fn}
    (hsub : ∀ s, s ∈ r1 → s ∈ bsslTls13M7Mod.roNames)
    (hchk : fs.all (Fn.checkRoOk r1) = true) :
    ∀ fn ∈ fs, fn.roOk bsslTls13M7Mod.roNames := fun fn hmem =>
  expr_roOk_mono hsub (Fn.roOk_of_checkRoOk (List.all_eq_true.mp hchk fn hmem))

private theorem roOk_append {xs ys : List Fn} {rs : List Sym}
    (hx : ∀ fn ∈ xs, fn.roOk rs) (hy : ∀ fn ∈ ys, fn.roOk rs) :
    ∀ fn ∈ xs ++ ys, fn.roOk rs := fun fn h =>
  (List.mem_append.mp h).elim (hx fn) (hy fn)

public theorem bsslTls13M7Mod_roOk :
    ∀ fn ∈ bsslTls13M7Mod.fns, fn.roOk bsslTls13M7Mod.roNames := by
  have hM6 : ∀ fn ∈ bsslTls13FullMod.fns, fn.roOk bsslTls13M7Mod.roNames := fun fn h =>
    expr_roOk_mono (fun s hs => by
      simp only [Module.roNames, bsslTls13M7Mod, bsslTls13M7Rodata, List.map_append,
        List.mem_append]
      simp only [Module.roNames, bsslTls13FullMod] at hs
      simp only [hs, true_or]) (bsslTls13FullMod_roOk fn h)
  have hP384 : ∀ fn ∈ LeanQbe.T.Examples.FiatCrypto.P384Ecc.p384BsslFns,
      fn.roOk bsslTls13M7Mod.roNames :=
    fns_roOk_of_sub (r1 := []) (fun _ h => nomatch h) (by t_kernel_rfl)
  have hRecM7b : ∀ fn ∈ Ssl.TlsRecordM7b.bssl_tls_record_m7b_fns,
      fn.roOk bsslTls13M7Mod.roNames :=
    fns_roOk_of_sub (r1 := []) (fun _ h => nomatch h) (by t_kernel_rfl)
  have hEcdsa : ∀ fn ∈ Crypto.Fipsmodule.Ecdsa.Ecdsa.bssl_ecdsa_fns,
      fn.roOk bsslTls13M7Mod.roNames :=
    fns_roOk_of_sub (r1 := Crypto.Fipsmodule.Ecdsa.Ecdsa.bssl_ecdsa_rodata.map RodataDef.name)
      (fun s hs => by
        simp only [Module.roNames, bsslTls13M7Mod, bsslTls13M7Rodata, List.map_append,
          List.mem_append, hs, true_or, or_true])
      (by t_kernel_rfl)
  have hAdap : ∀ fn ∈ Ssl.Tls13M7Adapters.bssl_m7_adapters_fns,
      fn.roOk bsslTls13M7Mod.roNames :=
    fns_roOk_of_sub (r1 := []) (fun _ h => nomatch h) (by t_kernel_rfl)
  have hWebPkiSub : (Crypto.X509.WebPki.bssl_webpki_rodata.map RodataDef.name).all
      (fun s => bsslTls13M7Mod.roNames.contains s) = true := by t_kernel_rfl
  have hWebPki : ∀ fn ∈ Crypto.X509.WebPki.bssl_webpki_fns,
      fn.roOk bsslTls13M7Mod.roNames :=
    fun fn hmem => fn_roOk_of_subset hWebPkiSub
      (Fn.roOk_of_checkRoOk (List.all_eq_true.mp (by t_kernel_rfl :
        Crypto.X509.WebPki.bssl_webpki_fns.all
          (Fn.checkRoOk (Crypto.X509.WebPki.bssl_webpki_rodata.map RodataDef.name)) = true)
        fn hmem))
  have hKeccak : ∀ fn ∈ Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_fns,
      fn.roOk bsslTls13M7Mod.roNames :=
    fns_roOk_of_sub (r1 := Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_rodata.map RodataDef.name)
      (fun s hs => by
        simp only [Module.roNames, bsslTls13M7Mod, bsslTls13M7Rodata, List.map_append,
          List.mem_append, hs, true_or, or_true])
      (by t_kernel_rfl)
  have hMlKem : ∀ fn ∈ Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem_fns,
      fn.roOk bsslTls13M7Mod.roNames :=
    fns_roOk_of_sub (r1 := Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem_rodata.map RodataDef.name)
      (fun s hs => by
        simp only [Module.roNames, bsslTls13M7Mod, bsslTls13M7Rodata, List.map_append,
          List.mem_append, hs, true_or, or_true])
      (by t_kernel_rfl)
  have hRsaPss : ∀ fn ∈ Crypto.Fipsmodule.Rsa.RsaPss.bssl_rsa_pss_fns,
      fn.roOk bsslTls13M7Mod.roNames :=
    fns_roOk_of_sub (r1 := Crypto.Fipsmodule.Rsa.RsaPss.bssl_rsa_pss_rodata.map RodataDef.name)
      (fun s hs => by
        simp only [Module.roNames, bsslTls13M7Mod, bsslTls13M7Rodata, List.map_append,
          List.mem_append, hs, true_or, or_true])
      (by t_kernel_rfl)
  have hSslLib : ∀ fn ∈ Ssl.SslLib.bssl_ssl_lib_fns,
      fn.roOk bsslTls13M7Mod.roNames :=
    fns_roOk_of_sub (r1 := Ssl.SslLib.bssl_ssl_lib_rodata.map RodataDef.name)
      (fun s hs => by
        simp only [Module.roNames, bsslTls13M7Mod, bsslTls13M7Rodata, List.map_append,
          List.mem_append, hs, true_or, or_true])
      (by t_kernel_rfl)
  have hBioSsl : ∀ fn ∈ Ssl.BioSsl.bssl_bio_ssl_fns,
      fn.roOk bsslTls13M7Mod.roNames :=
    fns_roOk_of_sub (r1 := Ssl.BioSsl.bssl_bio_ssl_rodata.map RodataDef.name)
      (fun s hs => by
        simp only [Module.roNames, bsslTls13M7Mod, bsslTls13M7Rodata, List.map_append,
          List.mem_append, hs, true_or, or_true])
      (by t_kernel_rfl)
  have hPskMtls : ∀ fn ∈ Ssl.Tls13PskMtls.bssl_psk_mtls_all_fns,
      fn.roOk bsslTls13M7Mod.roNames :=
    fns_roOk_of_sub (r1 := Ssl.Tls13PskMtls.bssl_psk_mtls_all_rodata.map RodataDef.name)
      (fun s hs => by
        simp only [Module.roNames, bsslTls13M7Mod, bsslTls13M7Rodata, List.map_append,
          List.mem_append, hs, true_or, or_true])
      (by t_kernel_rfl)
  have hX509Leg : ∀ fn ∈ bsslM7X509LegacyFns, fn.roOk bsslTls13M7Mod.roNames :=
    fns_roOk_of_sub (r1 := []) (fun _ h => nomatch h) (by t_kernel_rfl)
  have hFromM6C0 : ∀ {fs : List Fn}, (∀ f ∈ fs, f ∈ bsslC0ppFns) →
      ∀ fn ∈ fs, fn.roOk bsslTls13M7Mod.roNames :=
    fun hsub fn h => hM6 fn (List.mem_append_right _ (hsub fn h))
  refine roOk_append (roOk_append (fun fn h => hM6 fn (List.mem_append_left _ h)) hP384) ?_
  exact roOk_append (roOk_append (roOk_append (roOk_append (roOk_append (roOk_append (roOk_append
    (roOk_append (roOk_append (roOk_append (roOk_append (roOk_append (roOk_append (roOk_append
    (roOk_append (roOk_append (roOk_append (roOk_append (roOk_append (roOk_append (roOk_append
    (roOk_append
      (hFromM6C0 fun _ h => by simp only [bsslC0ppFns, List.mem_append, h, true_or])
      (hFromM6C0 fun _ h => by simp only [bsslC0ppFns, List.mem_append, h, true_or, or_true]))
      (hFromM6C0 fun _ h => by simp only [bsslC0ppFns, List.mem_append, h, true_or, or_true]))
      hRecM7b)
      (hFromM6C0 fun _ h => by simp only [bsslC0ppFns, List.mem_append, h, true_or, or_true]))
      (hFromM6C0 fun _ h => by simp only [bsslC0ppFns, List.mem_append, h, true_or, or_true]))
      (hFromM6C0 fun _ h => by
        simp only [bsslC0ppFns, bssl_asym_fns, List.mem_append, h, true_or, or_true]))
      hEcdsa)
      (fun fn h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hAdap _ List.mem_cons_self
        · exact hM6 _ (List.mem_append_right _ (by
            have h1 : Ssl.SslX509.hs_read_u16 ∈ bssl_hs_fsm_fns := by
              dsimp only [bssl_hs_fsm_fns]
              exact List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))
            simp only [bsslC0ppFns, List.mem_append, h1, true_or, or_true]))))
      hWebPki)
      hX509Leg)
      hKeccak)
      hMlKem)
      hRsaPss)
      (hFromM6C0 fun _ h => by
        have h1 := List.mem_of_mem_drop h
        simp only [bsslC0ppFns, List.mem_append, h1, true_or, or_true]))
      (hFromM6C0 fun _ h => by simp only [bsslC0ppFns, List.mem_append, h, true_or, or_true]))
      (hFromM6C0 fun _ h => by simp only [bsslC0ppFns, List.mem_append, h, true_or, or_true]))
      (hFromM6C0 fun _ h => by simp only [bsslC0ppFns, List.mem_append, h, true_or, or_true]))
      (hFromM6C0 fun _ h => by simp only [bsslC0ppFns, List.mem_append, h, or_true]))
      (fun fn h => hAdap fn (List.mem_of_mem_drop h)))
      hSslLib)
      hBioSsl)
      hPskMtls

private theorem wf_append {xs ys : List Fn}
    (hx : ∀ fn ∈ xs, fn.Wf) (hy : ∀ fn ∈ ys, fn.Wf) :
    ∀ fn ∈ xs ++ ys, fn.Wf := fun fn h =>
  (List.mem_append.mp h).elim (hx fn) (hy fn)

private theorem wf_cons {x : Fn} {xs : List Fn}
    (hx : x.Wf) (hxs : ∀ fn ∈ xs, fn.Wf) :
    ∀ fn ∈ x :: xs, fn.Wf := fun fn h =>
  (List.mem_cons.mp h).elim (fun heq => by subst heq; exact hx) (hxs fn)

private theorem wf_nil : ∀ fn ∈ ([] : List Fn), fn.Wf := fun _ h => nomatch h

private theorem bsslM7X509LegacyFns_wf : ∀ fn ∈ bsslM7X509LegacyFns, fn.Wf :=
  wf_cons Crypto.X509.X509.asym_is_ed25519_alg_seq_wf <|
  wf_cons Crypto.X509.X509.asym_oid_eq3_wf <|
  wf_cons Crypto.X509.X509.asym_check_v3_extensions_wf <|
  wf_cons Crypto.X509.X509.asym_extract_ed25519_cert_impl_wf <|
  wf_cons Crypto.X509.X509.asym_extract_tbs_names_wf <|
  wf_cons Crypto.X509.X509.bssl_x509_extract_ed25519_cert_wf <|
  wf_cons Crypto.X509.X509.bssl_x509_verify_ed25519_der_wf <|
  wf_cons Crypto.X509.X509.bssl_x509_verify_ed25519_ca_depth_der_wf <|
  wf_cons Crypto.X509.X509.bssl_x509_verify_ed25519_ca_der_wf wf_nil

private theorem bsslM7HsFsmRestFns_wf : ∀ fn ∈ bsslM7HsFsmRestFns, fn.Wf :=
  fun fn h => bssl_hs_fsm_fns_wf fn (List.mem_of_mem_drop h)

private theorem bsslM7CapAdapterFns_wf : ∀ fn ∈ bsslM7CapAdapterFns, fn.Wf :=
  fun fn h => Ssl.Tls13M7Adapters.bssl_m7_adapters_fns_wf fn (List.mem_of_mem_drop h)

private theorem bssl_psk_mtls_all_fns_wf :
    ∀ fn ∈ Ssl.Tls13PskMtls.bssl_psk_mtls_all_fns, fn.Wf :=
  wf_append
    (wf_append Ssl.Tls13PskMtls.bssl_psk_prim_fns_wf Ssl.Tls13PskMtls.bssl_psk_wire_fns_wf)
    Ssl.Tls13PskMtls.bssl_mtls_hs_fns_wf

/-- PHOAS well-formedness for all `461` C++0 functions in `bsslM7C0ppFns`. -/
public theorem bsslM7C0pp_wf : ∀ fn ∈ bsslM7C0ppFns, fn.Wf := by
  have h1 := bssl_lc_core_fns_wf
  have h2 := bssl_lc_evp_fns_wf
  have h3 := bssl_rec_fns_wf
  have h4 := Ssl.TlsRecordM7b.bssl_tls_record_m7b_fns_wf
  have h5 := bssl_hs_prim_fns_wf
  have h6 := bssl_hs_enc_fns_wf
  have h7 := Crypto.Curve25519.Curve25519.bssl_curve25519_fns_wf
  have h8 := Crypto.Fipsmodule.Ecdsa.Ecdsa.bssl_ecdsa_fns_wf
  have h9 : ∀ fn ∈ [Ssl.Tls13M7Adapters.bssl_ecdsa_p256_verify_raw, Ssl.SslX509.hs_read_u16],
      fn.Wf :=
    wf_cons Ssl.Tls13M7Adapters.bssl_ecdsa_p256_verify_raw_wf
      (wf_cons Ssl.SslX509.hs_read_u16_wf wf_nil)
  have h10 := Crypto.X509.WebPki.bssl_webpki_fns_wf
  have h11 := bsslM7X509LegacyFns_wf
  have h12 := Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_fns_wf
  have h13 := Crypto.Fipsmodule.MlKem.MlKem.bssl_mlkem_fns_wf
  have h14 := Crypto.Fipsmodule.Rsa.RsaPss.bssl_rsa_pss_fns_wf
  have h15 := bsslM7HsFsmRestFns_wf
  have h16 := bssl_wire_fns_wf
  have h17 := bssl_srv_ch_fns_wf
  have h18 := bssl_srv_flight_fns_wf
  have h19 := bssl_srv_fsm_fns_wf
  have h20 := bsslM7CapAdapterFns_wf
  have h21 := Ssl.SslLib.bssl_ssl_lib_fns_wf
  have h22 := Ssl.BioSsl.bssl_bio_ssl_fns_wf
  have h23 := bssl_psk_mtls_all_fns_wf
  exact wf_append (wf_append (wf_append (wf_append (wf_append (wf_append (wf_append (wf_append
    (wf_append (wf_append (wf_append (wf_append (wf_append (wf_append (wf_append (wf_append
    (wf_append (wf_append (wf_append (wf_append (wf_append (wf_append h1 h2) h3) h4) h5) h6) h7)
    h8) h9) h10) h11) h12) h13) h14) h15) h16) h17) h18) h19) h20) h21) h22) h23

#assert_std3 bsslTls13M7Mod_externs
#assert_std3 bsslTls13M7Mod_exits
#assert_std3 bsslTls13M7Mod_fn_count
#assert_std3 bsslTls13M7Mod_allNamesNodup
#assert_std3 bsslTls13M7Mod_rodataWf
#assert_std3 bsslTls13M7Mod_has_relocs
#assert_std3 bsslTls13M7Mod_no_callTables
#assert_std3 bsslTls13M7Mod_uses_callInd
#assert_std3 bsslTls13M7Mod_doit
#assert_std3 bsslM7C0pp_callsOk
#assert_std3 bsslTls13M7Mod_callsOk
#assert_std3 bsslTls13M7Mod_roOk
#assert_std3 bsslM7C0pp_wf

end LeanQbe.T.Examples.BoringSsl.Src.FullM7
