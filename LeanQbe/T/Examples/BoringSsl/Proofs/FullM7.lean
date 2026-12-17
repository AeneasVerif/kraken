/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.Examples.BoringSsl.Proofs.Full
public import LeanQbe.T.Examples.BoringSsl.Proofs.FullM7M6
public import LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Caps

/-!
# Closed `644`-Function BoringSSL M7 Certificate & Capability Hub (`Proofs.FullM7`)

Top-level closed hub for the `644`-function BoringSSL M7 TLS 1.3 module
(`Src.FullM7.bsslTls13M7Mod`, `0` externs, `0` exits, `0` call tables, real `.data.rel.ro`,
genuine `Expr.callInd`, `644/644` DOIT-safe, `0` mock callees, `<= std3`, `0` `sorry`):
- **`bsslTls13M7Mod_ok : ModuleOkRoInd (bsslTls13M7Env Ψ) Ψ bsslTls13M7Mod`**: wraps the
  `#assert_std3`-verified `bsslTls13M7Mod_ok_core` into `LeanQbe.T.ModuleOkRoInd`.
- Exports **closed, zero-assumption** capability bundles on `bsslTls13M7Env Ψ ro` for EVERY M7
  subsystem (`has_p384`, `has_ecdsa`, `has_keccak`, `has_mlkem`, `has_rsapss`, `has_webpki`,
  `has_tls_record_m7b`, `has_m7_adapters`, `has_ssl_lib`, `has_bio_ssl`, `has_psk_mtls`),
  instantiating `Proofs.FullM7Caps` (where every M7 bundle is `#assert_std3`-verified) with
  `Proofs.FullM7M6.{bsslM7M6CoreDeps_ok, bsslM7M6TlsDeps_ok}` (`0` mock callees).
- Provides bridge constructors `BsslM7CoreRoOk.ofFull` and `BsslM7VtableCodeOk.ofFull` from M6
  `Proofs.Full.{BsslFullRoOk,BsslVtableCodeOk}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.FullM7

open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src.FullM7
open LeanQbe.T.Examples.BoringSsl.Proofs.Full
open LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Base
open LeanQbe.T.Examples.BoringSsl.Proofs.FullM7M6Spec
open LeanQbe.T.Examples.BoringSsl.Proofs.FullM7M6
open LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Caps

export LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Base
  (bsslTls13M7Env bsslTls13M7Mod_ok_core bsslTls13M7Env_has_of_wp
   bsslTls13M7Env_has_cryptoBase bsslTls13M7Env_has_specMono)

export LeanQbe.T.Examples.BoringSsl.Proofs.FullM7M6Spec
  (BsslM7CoreRoOk BsslM7VtableCodeOk BsslM7M6CoreDeps BsslM7M6TlsDeps)

export LeanQbe.T.Examples.BoringSsl.Proofs.FullM7M6
  (bsslTls13M7Env_has_mem bsslTls13M7Env_has_bio_mem bsslTls13M7Env_has_ed25519
   bsslTls13M7Env_has_transcript bsslTls13M7Env_has_aead_and_record bsslTls13M7Env_has_key_schedule
   bsslTls13M7Env_has_tls13_both bsslTls13M7Env_has_client_handshake
   bsslTls13M7Env_has_server_step bsslTls13M7Env_has_vtable_targets
   bsslM7M6CoreDeps_ok bsslM7M6TlsDeps_ok)

export LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Caps
  (BsslM7RoOk bsslM7SigOracle bsslX509VerifyCertSigM7Spec
   m7FailEmitCapSpec m7CloseNotifyCapSpec m7AppSendCapSpec m7SendKuCapSpec
   m7AppRecvCapSpec m7CliRecvCapSpec m7SrvStepCapSpec m7ConsumeSpec)

/-- Universal closed `644`-function `ModuleOkRoInd` certificate for `Src.FullM7.bsslTls13M7Mod`. -/
public theorem bsslTls13M7Mod_ok (Ψ : RoState → CodeSpecEnv) :
    ModuleOkRoInd (bsslTls13M7Env Ψ) Ψ bsslTls13M7Mod :=
  let ⟨hnd, hro, hfn⟩ := bsslTls13M7Mod_ok_core Ψ
  ⟨hnd, hro, fun ro _ _ pre f post hsp => by simpa [bsslTls13M7Mod] using hfn ro pre f post hsp⟩

/-- Lift M6 `BsslFullRoOk` into `BsslM7CoreRoOk`. -/
public theorem BsslM7CoreRoOk.ofFull {ro : RoState} (h : BsslFullRoOk ro) : BsslM7CoreRoOk ro :=
  ⟨h.nullRo, h.evpMd, h.evpAead, h.tls13Enc, h.tls13Both⟩

/-- Lift M6 `BsslVtableCodeOk` into `BsslM7VtableCodeOk`. -/
public theorem BsslM7VtableCodeOk.ofFull {ro : RoState} {Ψ : CodeSpecEnv}
    (h : BsslVtableCodeOk ro Ψ) : BsslM7VtableCodeOk ro Ψ :=
  ⟨h.evpMd, h.evpAead, h.evpAeadCleanup, h.setRead, h.setWrite, h.x509Verify, h.clientDoHs,
   h.srvSetRead, h.srvSetWrite, h.srvFinStep⟩

/-- Closed `10`-entrypoint NIST P-384 capability bundle in `bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Env_has_p384 (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (bsslTls13M7Env Ψ ro).Has "p384_point_on_curve"
      LeanQbe.T.Examples.FiatCrypto.P384Ecc.p384PointOnCurveSpec ∧
    (bsslTls13M7Env Ψ ro).Has "p384_scalar_valid"
      LeanQbe.T.Examples.FiatCrypto.P384Ecc.p384ScalarValidSpec ∧
    (bsslTls13M7Env Ψ ro).Has "p384_be48_swap"
      LeanQbe.T.Examples.FiatCrypto.P384Ecc.p384Be48SwapSpec ∧
    (bsslTls13M7Env Ψ ro).Has "p384_memzero"
      LeanQbe.T.Examples.FiatCrypto.P384Ecc.p384MemzeroSpec ∧
    (bsslTls13M7Env Ψ ro).Has "p384_scalarmult_checked"
      LeanQbe.T.Examples.FiatCrypto.P384Ecc.p384ScalarmultCheckedSpec ∧
    (bsslTls13M7Env Ψ ro).Has "p384_scalarmult_bytes_checked"
      LeanQbe.T.Examples.FiatCrypto.P384Ecc.p384ScalarmultBytesCheckedSpec ∧
    (bsslTls13M7Env Ψ ro).Has "p384_ecdh_sec1_ws"
      LeanQbe.T.Examples.FiatCrypto.P384Ecc.p384EcdhSec1WsSpec ∧
    (bsslTls13M7Env Ψ ro).Has "p384_ecdh_sec1"
      LeanQbe.T.Examples.FiatCrypto.P384Ecc.p384EcdhSec1Spec_wp ∧
    (bsslTls13M7Env Ψ ro).Has "p384_keygen_sec1_ws"
      LeanQbe.T.Examples.FiatCrypto.P384Ecc.p384KeygenSec1WsSpec ∧
    (bsslTls13M7Env Ψ ro).Has "p384_keygen_sec1"
      LeanQbe.T.Examples.FiatCrypto.P384Ecc.p384KeygenSec1Spec_wp :=
  FullM7Base.bsslTls13M7Env_has_p384 Ψ ro

/-- Closed `30/30` ECDSA-P256 capability bundle in `bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Env_has_ecdsa (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    ∀ e ∈ Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro, (bsslTls13M7Env Ψ ro).Has e.name e.spec :=
  FullM7Caps.bsslTls13M7Env_has_ecdsa Ψ ro (bsslM7M6CoreDeps_ok Ψ ro)

/-- Closed `12/12` Keccak / SHA-3 / SHAKE capability bundle in `bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Env_has_keccak (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    ∀ e ∈ Spec.Crypto.Fipsmodule.Keccak.Keccak.specs ro, (bsslTls13M7Env Ψ ro).Has e.name e.spec :=
  FullM7Caps.bsslTls13M7Env_has_keccak Ψ ro (bsslM7M6CoreDeps_ok Ψ ro)

/-- Closed `38/38` FIPS 203 ML-KEM-768 + `X25519MLKEM768` capability bundle in `bsslTls13M7Env`. -/
public theorem bsslTls13M7Env_has_mlkem (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    ∀ e ∈ Spec.Crypto.Fipsmodule.MlKem.MlKem.specs ro, (bsslTls13M7Env Ψ ro).Has e.name e.spec :=
  FullM7Caps.bsslTls13M7Env_has_mlkem Ψ ro (bsslM7M6CoreDeps_ok Ψ ro)

/-- Closed RSA-PSS + TLS 1.3 CV (`0x0804`/`0x0805`/`0x0806`) capability bundle. -/
public theorem bsslTls13M7Env_has_rsapss (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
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
      (Spec.Crypto.Fipsmodule.Rsa.RsaPss.bsslRsaPssVerifyTls13CvSpec ro) :=
  FullM7Caps.bsslTls13M7Env_has_rsapss Ψ ro (bsslM7M6CoreDeps_ok Ψ ro)

/-- Closed `8/8` M7 link adapter capability bundle in `bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Env_has_m7_adapters (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hRo : BsslM7CoreRoOk ro) (hV : BsslM7VtableCodeOk ro (Ψ ro)) :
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
      (Spec.Ssl.Tls13M7Adapters.bsslTls13ServerStepCapSpec ro) :=
  FullM7Caps.bsslTls13M7Env_has_m7_adapters Ψ ro (bsslM7M6CoreDeps_ok Ψ ro)
    (bsslM7M6TlsDeps_ok Ψ ro hRo hV)

/-- Closed `TlsRecordM7b` zero-stack in-place record capability bundle in `bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Env_has_tls_record_m7b (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hV : BsslM7VtableCodeOk ro (Ψ ro)) :
    (bsslTls13M7Env Ψ ro).Has "bssl_tls_seal_record_m7b"
      (Spec.Ssl.TlsRecordM7b.bsslTlsSealRecordM7bSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls_open_record_m7b"
      (Spec.Ssl.TlsRecordM7b.bsslTlsOpenRecordM7bSpec ro) :=
  FullM7Caps.bsslTls13M7Env_has_tls_record_m7b Ψ ro hV (bsslM7M6CoreDeps_ok Ψ ro)

/-- Closed WebPKI X.509 capability bundle (REAL Ed25519 + ECDSA-P256) in `bsslTls13M7Env`. -/
public theorem bsslTls13M7Env_has_webpki (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hRo : BsslM7RoOk ro) :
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
      Spec.Crypto.X509.WebPki.chpCheckLegacyVersionTls13Spec :=
  FullM7Caps.bsslTls13M7Env_has_webpki Ψ ro hRo (bsslM7M6CoreDeps_ok Ψ ro)

/-- Closed `SslLib` BIO-driven `SSL_*` & fail-closed CSPRNG capability bundle. -/
public theorem bsslTls13M7Env_has_ssl_lib (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hRo : BsslM7RoOk ro) (hV : BsslM7VtableCodeOk ro (Ψ ro))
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
        (m7AppRecvCapSpec ro) m7ConsumeSpec) :=
  FullM7Caps.bsslTls13M7Env_has_ssl_lib Ψ ro hRo (bsslM7M6CoreDeps_ok Ψ ro)
    (bsslM7M6TlsDeps_ok Ψ ro hRo.m6 hV) hBioRd hBrMono hBioWr hBwMono hBweMono hRand

/-- Closed `7/7` `BIO_f_ssl` filter BIO capability bundle in `bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Env_has_bio_ssl (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hRo : BsslM7RoOk ro) (hV : BsslM7VtableCodeOk ro (Ψ ro))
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
    (bsslTls13M7Env Ψ ro).Has "bio_ssl_ctrl" (Spec.Ssl.BioSsl.bioSslCtrlCoreSpec hPendS) :=
  FullM7Caps.bsslTls13M7Env_has_bio_ssl Ψ ro hRo (bsslM7M6CoreDeps_ok Ψ ro)
    (bsslM7M6TlsDeps_ok Ψ ro hRo.m6 hV) hBioRd hBrMono hBioWr hBwMono hBweMono hRand

/-- Closed M7-C2 PSK resumption, `NewSessionTicket`, & mTLS capability bundle. -/
public theorem bsslTls13M7Env_has_psk_mtls (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hRo : BsslM7RoOk ro) (hV : BsslM7VtableCodeOk ro (Ψ ro)) :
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
      (Spec.Ssl.Tls13PskMtls.bsslTls13SrvReadClientCertVerifySpec ro) :=
  FullM7Caps.bsslTls13M7Env_has_psk_mtls Ψ ro hRo hV (bsslM7M6CoreDeps_ok Ψ ro)
    (bsslM7M6TlsDeps_ok Ψ ro hRo.m6 hV)

end LeanQbe.T.Examples.BoringSsl.Proofs.FullM7
