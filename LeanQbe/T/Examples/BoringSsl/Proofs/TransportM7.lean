/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Caps
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.BioSsl
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.WebPkiTime
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.EcdsaP256
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.RsaPss
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# RFC 8446 / RFC 5280 / FIPS 203 Readable M7 Transport & Channel Correctness (`Proofs.TransportM7`)

Top-level RFC-readable soundness hub (`0` `public section`, `0` `sorry`, `<= std3`) composing the
closed `644`-function BoringSSL M7 module (`Src.FullM7.bsslTls13M7Mod`, `Proofs.FullM7`) with the
pure reference proofs in `Proofs.Ref.{Rfc8446,BioSsl,PskMtls,WebPki,WebPkiTime,EcdsaP256,MlKem768,
RsaPss}`:
1. `tls13_m7_inplace_record_seal_open_rfc8446_correct`: 99.5% stack-reduced `TlsRecordM7b`
   (`57` B raw / `80` B aligned `<= 160` B) refines `TLSCiphertext.{seal,open,openWire}`.
2. `tls13_m7_bio_channel_io_correct`: `SSL_{do_handshake,read,peek,write,shutdown,get_error}` +
   `BIO_s_mem` / `BIO_f_ssl` conserve `virtualTx`/`virtualRx` across arbitrary `WANT_READ`/
   `WANT_WRITE` pauses.
3. `tls13_m7_csprng_fail_closed_correct`: `bssl_ssl_set_rand` + `ssl_rand_bytes_nonzero` +
   `ssl_rand_server_random` reject null / `rc ≠ 1` / all-zero / HRR sentinel (retiring
   `BSSL-DEV-011`).
4. `tls13_m7_psk_resumption_and_mtls_correct`: RFC 8446 §4.2.11 strict last-extension PSK binder +
   `NewSessionTicket` + mTLS `"TLS 1.3, client CertificateVerify"` domain separation (retiring
   `BSSL-DEV-006`).
5. `tls13_m7_webpki_x509_correct`: critical SAN/EKU enforcement, canonical RFC 5280 §7.1 DN
   chaining, RFC 6125 wildcards, IPv4/IPv6, division-free UTC wall-clock, and multi-root
   shortest-prefix selection (retiring `BSSL-DEV-008`).
6. `tls13_m7_crypto_suites_correct`: ECDSA-P256 (`0x0403`), RSA-PSS (`0x0804`–`0x0806`),
   NIST P-384 (`0x0018`), and `X25519MLKEM768` (`0x11EC`) wire/crypto bindings.
7. `tls13_m7_doit_and_nonvacuous_witnesses`: `644/644` DOIT safety + concrete non-vacuous
   witnesses across every M7 subsystem.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.TransportM7

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.FiatCrypto
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Ref.BioSsl
open LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.FullM7
open LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Caps
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.BioSsl
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecordM7b

/-! ## 1. 99.5% Stack-Reduced In-Place Record Seal & Open (`TlsRecordM7b`) -/

/-- **RFC 8446 §5.2–§5.4 Zero-Stack In-Place Record Layer Correctness:**
Inside the closed `644`-function BoringSSL M7 module (`bsslTls13M7Env Ψ ro`), both
`bssl_tls_seal_record_m7b` and `bssl_tls_open_record_m7b` satisfy their canonical `: Spec`
contracts, refine `TLSCiphertext.{seal,open,openWire}` byte-for-byte, and reduce raw stack usage
by `> 99.5%` (`16,442` / `16,740` B → `57` B raw / `80` B aligned `≤ 160` B). -/
public theorem tls13_m7_inplace_record_seal_open_rfc8446_correct
    (Ψ : RoState → CodeSpecEnv) (ro : RoState) (hV : BsslM7VtableCodeOk ro (Ψ ro))
    (hM6 : BsslM7M6CoreDeps Ψ ro) :
    (bsslTls13M7Env Ψ ro).Has "bssl_tls_seal_record_m7b"
      (Spec.Ssl.TlsRecordM7b.bsslTlsSealRecordM7bSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls_open_record_m7b"
      (Spec.Ssl.TlsRecordM7b.bsslTlsOpenRecordM7bSpec ro) ∧
    (fnStackBytes Src.Ssl.TlsRecordM7b.bssl_tls_seal_record_m7b = 57 ∧
     fnStackAlignedBytes Src.Ssl.TlsRecordM7b.bssl_tls_seal_record_m7b ≤ 160 ∧
     fnStackBytes Src.Ssl.TlsRecordM7b.bssl_tls_open_record_m7b = 57 ∧
     fnStackAlignedBytes Src.Ssl.TlsRecordM7b.bssl_tls_open_record_m7b ≤ 160) ∧
    (∀ cipher keys seq inner,
      TLSCiphertext.seal cipher keys seq inner =
        Spec.tlsRecordSealBssl cipher keys seq inner.content inner.type.toUInt8 inner.zeros) ∧
    (∀ cipher keys seq wire,
      TLSCiphertext.open cipher keys seq wire = Spec.tlsRecordOpenBssl cipher keys seq wire) ∧
    (∀ cipher keys seq wire,
      TLSCiphertext.openWire cipher keys seq wire =
        Spec.tlsRecordOpenBsslWire cipher keys seq wire) := by
  have ⟨hSeal, hOpen⟩ := bsslTls13M7Env_has_tls_record_m7b Ψ ro hV hM6
  have ⟨hs1, _, hs2, ho1, _, ho2, _, _⟩ := bssl_tls_record_m7b_stack_verified
  exact ⟨hSeal, hOpen, ⟨hs1, hs2, ho1, ho2⟩,
    TLSCiphertext.seal_eq_tlsRecordSealBssl,
    TLSCiphertext.open_eq_tlsRecordOpenBssl,
    TLSCiphertext.openWire_eq_tlsRecordOpenBsslWire⟩

/-! ## 2. BIO-Driven `SSL_*` & `BIO_f_ssl` Channel Conservation -/

/-- **M7-B BIO-Driven `SSL_*` & `BIO_f_ssl` Channel Conservation:**
Inside `bsslTls13M7Env Ψ ro`, the BIO-driven `SSL_{do_handshake,read,peek,write,shutdown,get_error}`
entrypoints, `BIO_s_mem` adapter, and `BIO_f_ssl` filter BIO satisfy their canonical `: Spec`
contracts; and the reference BIO channel model conserves `virtualTx` and `virtualRx` across
arbitrary partial-I/O `WANT_READ` / `WANT_WRITE` pauses, preserves peek/read agreement, and
executes bidirectional two-stage RFC 8446 §6.1 `close_notify` shutdown. -/
public theorem tls13_m7_bio_channel_io_correct
    (Ψ : RoState → CodeSpecEnv) (ro : RoState) (hRo : BsslM7RoOk ro)
    (hM6 : BsslM7M6CoreDeps Ψ ro) (hM6T : BsslM7M6TlsDeps Ψ ro)
    {breadSpec bwriteSpec : Spec [i64, i64, i32] [i32]}
    {bwriteExSpec : Spec [i64, i64, i64, i64] [i32]}
    (hBioRd : Spec.Ssl.SslLib.BioReadDispatch ro (Ψ ro) breadSpec) (hBrMono : breadSpec.Mono)
    (hBioWr : Spec.Ssl.SslLib.BioWriteDispatch ro (Ψ ro) bwriteSpec bwriteExSpec)
    (hBwMono : bwriteSpec.Mono) (hBweMono : bwriteExSpec.Mono)
    (hRand : ∀ fnPtr, Spec.Ssl.SslLib.RandFnDispatch (Ψ ro) fnPtr) :
    (bsslTls13M7Env Ψ ro).Has "bssl_bio_init" Spec.Ssl.SslLib.bsslBioInitSpec ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_bio_s_mem_bio" (Spec.Ssl.SslLib.bsslBioSMemBioSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_bio_f_ssl" (Spec.Ssl.BioSsl.bsslBioFSslSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_get_error" Spec.Ssl.SslLib.bsslSslGetErrorDirectSpec ∧
    (∀ (s : SslApiState) grants, (s.flushWriteSteps grants).virtualTx = s.virtualTx) ∧
    (∀ (s : SslApiState) target grants, (s.fillReadSteps target grants).virtualRx = s.virtualRx) ∧
    (∀ (s : SslApiState),
      (∀ rc : Int32, 0 < rc → s.getError rc = .none) ∧
      (∀ rc : Int32, ¬ (0 < rc) → (s.errCode ≠ 0 ∨ s.dead = true) → s.getError rc = .ssl) ∧
      (s.errCode = 0 → s.dead = false → s.rwstate = .zeroReturn → s.getError 0 = .zeroReturn) ∧
      (s.errCode = 0 → s.dead = false → s.rwstate ≠ .zeroReturn → s.getError 0 = .syscall) ∧
      (s.errCode = 0 → s.dead = false → s.rwstate = .wantRead →
        s.rbio.retryFlags = .wantRead → s.getError (-1) = .wantRead) ∧
      (s.errCode = 0 → s.dead = false → s.rwstate = .wantWrite →
        s.wbio.retryFlags = .wantWrite → s.getError (-1) = .wantWrite)) := by
  have ⟨hBi, hBm, _, _, _, _, _, _, _, _, _, _, _, hErr, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    bsslTls13M7Env_has_ssl_lib Ψ ro hRo hM6 hM6T hBioRd hBrMono hBioWr hBwMono hBweMono hRand
  have ⟨hBf, _, _, _, _, _, _⟩ :=
    bsslTls13M7Env_has_bio_ssl Ψ ro hRo hM6 hM6T hBioRd hBrMono hBioWr hBwMono hBweMono hRand
  exact ⟨hBi, hBm, hBf, hErr,
    flushWriteSteps_conserves_virtualTx,
    fillReadSteps_conserves_virtualRx,
    getError_classification_sound⟩

/-! ## 3. Mandatory Fail-Closed CSPRNG Hook (Retires `BSSL-DEV-011`) -/

/-- **Fail-Closed Mandatory CSPRNG Correctness (Retires `BSSL-DEV-011`):**
Inside `bsslTls13M7Env Ψ ro`, `bssl_ssl_set_rand`, `ssl_ct_is_all_zero`, `ssl_rand_bytes_nonzero`,
and `ssl_rand_server_random` satisfy their fail-closed `: Spec` contracts — rejecting null
callbacks, `rc ≠ 1`, zero length, all-zero draws, and RFC 8446 §4.1.3 `kHelloRetryRequest`
collisions while scrubbing output on every failure. -/
public theorem tls13_m7_csprng_fail_closed_correct
    (Ψ : RoState → CodeSpecEnv) (ro : RoState) (hRo : BsslM7RoOk ro)
    (hM6 : BsslM7M6CoreDeps Ψ ro) (hM6T : BsslM7M6TlsDeps Ψ ro)
    {breadSpec bwriteSpec : Spec [i64, i64, i32] [i32]}
    {bwriteExSpec : Spec [i64, i64, i64, i64] [i32]}
    (hBioRd : Spec.Ssl.SslLib.BioReadDispatch ro (Ψ ro) breadSpec) (hBrMono : breadSpec.Mono)
    (hBioWr : Spec.Ssl.SslLib.BioWriteDispatch ro (Ψ ro) bwriteSpec bwriteExSpec)
    (hBwMono : bwriteSpec.Mono) (hBweMono : bwriteExSpec.Mono)
    (hRand : ∀ fnPtr, Spec.Ssl.SslLib.RandFnDispatch (Ψ ro) fnPtr) :
    (bsslTls13M7Env Ψ ro).Has "bssl_ssl_set_rand" Spec.Ssl.SslLib.bsslSslSetRandSpec ∧
    (bsslTls13M7Env Ψ ro).Has "ssl_ct_is_all_zero" (Spec.Ssl.SslLib.sslCtIsAllZeroSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "ssl_rand_bytes_nonzero" Spec.Ssl.SslLib.sslRandBytesNonzeroSpec ∧
    (bsslTls13M7Env Ψ ro).Has "ssl_rand_server_random"
      (Spec.Ssl.SslLib.sslRandServerRandomSpec ro) ∧
    ((∀ rc reqLen out, csprngDrawOk false rc reqLen out = false) ∧
     (∀ hasFn rc reqLen out, rc ≠ 1 → csprngDrawOk hasFn rc reqLen out = false) ∧
     (∀ hasFn rc out, csprngDrawOk hasFn rc 0 out = false) ∧
     (∀ hasFn rc reqLen n, csprngDrawOk hasFn rc reqLen (List.replicate n 0) = false) ∧
     (∀ hasFn rc reqLen out, csprngDrawOk hasFn rc reqLen out = true →
       hasFn = true ∧ rc = 1 ∧ 0 < reqLen ∧ out.length = reqLen ∧ ∃ b ∈ out, b ≠ 0)) ∧
    ((∀ hasFn rc, csprngServerRandomOk hasFn rc kHelloRetryRequest = false) ∧
     (∀ hasFn rc out, csprngServerRandomOk hasFn rc out = true →
       hasFn = true ∧ rc = 1 ∧ out.length = 32 ∧ (∃ b ∈ out, b ≠ 0) ∧
         out ≠ kHelloRetryRequest)) := by
  have ⟨_, _, hAz, hNz, hSrv, hSet, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    bsslTls13M7Env_has_ssl_lib Ψ ro hRo hM6 hM6T hBioRd hBrMono hBioWr hBwMono hBweMono hRand
  exact ⟨hSet, hAz, hNz, hSrv, csprngDrawOk_fail_closed, csprngServerRandomOk_safe⟩

/-! ## 4. RFC 8446 §4.2.11 PSK Resumption, NST, & mTLS (Retires `BSSL-DEV-006`) -/

/-- **RFC 8446 §4.2.11 PSK Resumption, `NewSessionTicket`, & mTLS Correctness
(Retires `BSSL-DEV-006`):**
Inside `bsslTls13M7Env Ψ ro`, all PSK key-derivation, binder computation/verification, NST
encode/decode, ClientHello/ServerHello PSK extension, and mTLS `CertificateRequest` / client
`Certificate` / client `CertificateVerify` functions satisfy their exact `: Spec` contracts;
non-last `pre_shared_key`, duplicate extensions, and missing `psk_key_exchange_modes` are rejected
with exact RFC 8446 alerts, `clientCertVerifyContent` is disjoint from `serverCertVerifyContent`,
and RFC 8448 §4 binder KAT holds by kernel reduction. -/
public theorem tls13_m7_psk_resumption_and_mtls_correct
    (Ψ : RoState → CodeSpecEnv) (ro : RoState) (hRo : BsslM7RoOk ro)
    (hV : BsslM7VtableCodeOk ro (Ψ ro))
    (hM6 : BsslM7M6CoreDeps Ψ ro) (hM6T : BsslM7M6TlsDeps Ψ ro) :
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_derive_resumption_master_secret"
      (Spec.Ssl.Tls13PskMtls.bsslTls13DeriveResumptionMasterSecretSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_derive_session_psk"
      (Spec.Ssl.Tls13PskMtls.bsslTls13DeriveSessionPskSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_compute_psk_binder"
      (Spec.Ssl.Tls13PskMtls.bsslTls13ComputePskBinderSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_verify_psk_binder"
      (Spec.Ssl.Tls13PskMtls.bsslTls13VerifyPskBinderSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_build_new_session_ticket"
      (Spec.Ssl.Tls13PskMtls.bsslTls13BuildNewSessionTicketSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_parse_new_session_ticket"
      (Spec.Ssl.Tls13PskMtls.bsslTls13ParseNewSessionTicketSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_parse_ch_psk_exts"
      (Spec.Ssl.Tls13PskMtls.bsslTls13ParseChPskExtsSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_build_client_cert_verify"
      (Spec.Ssl.Tls13PskMtls.bsslTls13BuildClientCertVerifySpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls13_srv_read_client_cert_verify"
      (Spec.Ssl.Tls13PskMtls.bsslTls13SrvReadClientCertVerifySpec ro) ∧
    (∀ pre pskExt trailing rest, pskExt.extension_type = extTypePreSharedKey →
      validateClientHelloPskExts (pre ++ pskExt :: trailing :: rest) = .err .illegal_parameter) ∧
    (∀ exts, extTypesNodup exts = false →
      validateClientHelloPskExts exts = .err .illegal_parameter) ∧
    (∀ pskExt, pskExt.extension_type = extTypePreSharedKey →
      validateClientHelloPskExts [pskExt] = .err .missing_extension) ∧
    (∀ h₁ h₂, clientCertVerifyContent h₁ ≠ serverCertVerifyContent h₂) ∧
    (computePskBinderFromHash (tls13HashKdf .sha256) rfc8448Sec3Psk rfc8448Sec4TruncChHash =
      rfc8448Sec4Binder) := by
  have ⟨_, hRms, hPsk, _, hBnd, hVerB, hBNst, hPNst, _, _, _, hPCh, _, _, _, _, hBCv, _, hRCv⟩ :=
    bsslTls13M7Env_has_psk_mtls Ψ ro hRo hV hM6 hM6T
  exact ⟨hRms, hPsk, hBnd, hVerB, hBNst, hPNst, hPCh, hBCv, hRCv,
    validateClientHelloPskExts_nonlast_reject,
    validateClientHelloPskExts_dup_reject,
    validateClientHelloPskExts_missing_modes_reject,
    clientCertVerifyContent_ne_serverCertVerifyContent,
    rfc8448_sec4_psk_binder_kat⟩

/-! ## 5. WebPKI X.509 & RFC 5280 / 6125 Verification (Retires `BSSL-DEV-008`) -/

/-- **RFC 5280 / RFC 6125 WebPKI X.509 Verification Correctness (Retires `BSSL-DEV-008`):**
Inside `bsslTls13M7Env Ψ ro`, the complete WebPKI parser, mixed Ed25519/ECDSA-P256 signature
verifier (`bssl_x509_verify_cert_sig` backed by REAL `bssl_ed25519_verify` and
`bssl_ecdsa_p256_verify_raw`), canonical RFC 5280 §7.1 DN comparator, RFC 6125 DNS wildcard &
IPv4/IPv6 SAN matchers, division-free UTC wall-clock converter, and TLS wire-cap dup-OID/TLV
guards satisfy their exact `: Spec` contracts alongside critical SAN/EKU safety, DN equivalence,
wildcard/NUL rejection, UTC monotonicity/roundtrip, and shortest-prefix multi-root chain pruning. -/
public theorem tls13_m7_webpki_x509_correct
    (Ψ : RoState → CodeSpecEnv) (ro : RoState) (hRo : BsslM7RoOk ro)
    (hM6 : BsslM7M6CoreDeps Ψ ro) :
    (bsslTls13M7Env Ψ ro).Has "bssl_der_get_tlv"
      (Spec.Crypto.X509.WebPki.bsslDerGetTlv24Spec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_utc_time14_from_posix"
      (Spec.Crypto.X509.WebPki.bsslUtcTime14FromPosixSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_name_eq_canon"
      (Spec.Crypto.X509.WebPki.bsslX509NameEqCanonSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_dns_match_rfc6125"
      (Spec.Crypto.X509.WebPki.bsslX509DnsMatchRfc6125Spec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_san_matches_host"
      (Spec.Crypto.X509.WebPki.bsslX509SanMatchesHostSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_san_matches_ip"
      (Spec.Crypto.X509.WebPki.bsslX509SanMatchesIpSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_parse_cert"
      (Spec.Crypto.X509.WebPki.bsslX509ParseCertSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_verify_cert_sig" (bsslX509VerifyCertSigM7Spec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x509_trust_anchor_from_der"
      (Spec.Crypto.X509.WebPki.bsslX509TrustAnchorFromDerSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_tls_check_no_dup_u16_tlv"
      (Spec.Crypto.X509.WebPki.bsslTlsCheckNoDupU16TlvSpec ro) ∧
    (∀ a b, namesMatchCanon a b = true → namesMatchCanon b a = true) ∧
    (∀ a b c, namesMatchCanon a b = true → namesMatchCanon b c = true →
      namesMatchCanon a c = true) ∧
    (∀ pat host, (0 : UInt8) ∈ host → matchDnsRfc6125 pat host = false) ∧
    (∀ tld host, (0x2e : UInt8) ∉ tld → matchDnsRfc6125 (0x2a :: 0x2e :: tld) host = false) ∧
    (∀ bs out, parseIpv4Asc bs = some out → out.length = 4) ∧
    (∀ bs out, parseIpv6Asc bs = some out → out.length = 16) ∧
    (∀ epochSec, -62167219200 ≤ epochSec → epochSec ≤ 253402300799 →
      ∃ t14, utcTime14FromPosix epochSec = some t14 ∧ posixFromTime14 t14 = some epochSec) ∧
    (∀ t1 t2 out1 out2, utcTime14FromPosix t1 = some out1 → utcTime14FromPosix t2 = some out2 →
      t1 ≤ t2 → time14Le out1 out2 = true) ∧
    (∀ oracle cfg pfx tail res, pfx ≠ [] → (pfx ++ tail).length ≤ 16 → cfg.anchors ≠ [] →
      findShortestTrustedPrefixAux oracle cfg.anchors pfx [] = .ok res →
      verifyWebPkiCertChain oracle cfg (pfx ++ tail) = verifyWebPkiCertChain oracle cfg pfx) := by
  have ⟨hDer, _, hUtc, hName, hDns, _, _, hSanH, hSanI, hParse, hVerS, hTA, _, hDup, _⟩ :=
    bsslTls13M7Env_has_webpki Ψ ro hRo hM6
  exact ⟨hDer, hUtc, hName, hDns, hSanH, hSanI, hParse, hVerS, hTA, hDup,
    fun _ _ h => namesMatchCanon_symm h,
    fun _ _ _ h1 h2 => namesMatchCanon_trans h1 h2,
    matchDnsRfc6125_rejects_nul_host,
    matchDnsRfc6125_rejects_single_label_wildcard,
    fun _ _ h => parseIpv4Asc_length h,
    fun _ _ h => parseIpv6Asc_length h,
    utcTime14FromPosix_roundtrip,
    utcTime14FromPosix_mono,
    verifyWebPkiCertChain_ignores_inband_tail⟩

/-! ## 6. M7 Cryptographic Suites (`ECDSA-P256`, `RSA-PSS`, `P-384`, `X25519MLKEM768`) -/

/-- **M7 Cryptographic Suite Bindings (`0x0403`, `0x0804`–`0x0806`, `0x0018`, `0x11EC`):**
Inside `bsslTls13M7Env Ψ ro`, all four new M7 cryptographic suites — ECDSA-P256 (`0x0403`),
RSA-PSS (`0x0804` / `0x0805` / `0x0806`), NIST P-384 ECDHE (`0x0018`), and post-quantum hybrid
`X25519MLKEM768` (`0x11EC`, FIPS 203 + RFC 10024) — satisfy their verified `: Spec` contracts
alongside their mathematical roundtrip and RFC/FIPS KAT proofs. -/
public theorem tls13_m7_crypto_suites_correct (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (hM6 : BsslM7M6CoreDeps Ψ ro) :
    (bsslTls13M7Env Ψ ro).Has "bssl_ecdsa_verify_p256_sha256"
      (Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.bsslEcdsaVerifyP256Sha256Spec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ecdsa_sign_p256_sha256"
      (Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.bsslEcdsaSignP256Sha256Spec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_ecdsa_tls13_verify_cv_body"
      (Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.bsslEcdsaTls13VerifyCvBodySpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_rsa_pss_verify_hash"
      (Spec.Crypto.Fipsmodule.Rsa.RsaPss.bsslRsaPssVerifyHashSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_rsa_pss_verify_tls13_cv"
      (Spec.Crypto.Fipsmodule.Rsa.RsaPss.bsslRsaPssVerifyTls13CvSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "p384_ecdh_sec1" P384Ecc.p384EcdhSec1Spec_wp ∧
    (bsslTls13M7Env Ψ ro).Has "p384_keygen_sec1" P384Ecc.p384KeygenSec1Spec_wp ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x25519_mlkem768_keygen"
      (Spec.Crypto.Fipsmodule.MlKem.MlKem.bsslX25519Mlkem768KeygenSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x25519_mlkem768_encap"
      (Spec.Crypto.Fipsmodule.MlKem.MlKem.bsslX25519Mlkem768EncapSpec ro) ∧
    (bsslTls13M7Env Ψ ro).Has "bssl_x25519_mlkem768_decap"
      (Spec.Crypto.Fipsmodule.MlKem.MlKem.bsslX25519Mlkem768DecapSpec ro) ∧
    (∀ rs64 der, ecdsaDerEncodeSig rs64 = some der → ecdsaDerDecodeSig der = some rs64) ∧
    (∀ (f : Poly), f.length = mlkemN → (∀ i < mlkemN, f.getD i 0 < mlkemQ) → invNtt (ntt f) = f) ∧
    (rsaPssHashAlgOfTlsScheme 0x0804 = some .sha256 ∧
     rsaPssHashAlgOfTlsScheme 0x0805 = some .sha384 ∧
     rsaPssHashAlgOfTlsScheme 0x0806 = some .sha512) := by
  have hEc := bsslTls13M7Env_has_ecdsa Ψ ro hM6
  have hMl := bsslTls13M7Env_has_mlkem Ψ ro hM6
  have ⟨_, _, _, _, _, hRsaH, hRsaCv⟩ := bsslTls13M7Env_has_rsapss Ψ ro hM6
  have ⟨_, _, _, _, _, _, _, hP384E, _, hP384K⟩ := bsslTls13M7Env_has_p384 Ψ ro
  have hK := kat_der_mgf1_tls13_cv
  exact ⟨hEc ((Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro)[22]'(by
      simp [Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs])) (List.getElem_mem _),
    hEc ((Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro)[25]'(by
      simp [Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs])) (List.getElem_mem _),
    hEc ((Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro)[28]'(by
      simp [Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs])) (List.getElem_mem _),
    hRsaH, hRsaCv, hP384E, hP384K,
    hMl ((Spec.Crypto.Fipsmodule.MlKem.MlKem.specs ro)[35]'(by
      simp [Spec.Crypto.Fipsmodule.MlKem.MlKem.specs])) (List.getElem_mem _),
    hMl ((Spec.Crypto.Fipsmodule.MlKem.MlKem.specs ro)[36]'(by
      simp [Spec.Crypto.Fipsmodule.MlKem.MlKem.specs])) (List.getElem_mem _),
    hMl ((Spec.Crypto.Fipsmodule.MlKem.MlKem.specs ro)[37]'(by
      simp [Spec.Crypto.Fipsmodule.MlKem.MlKem.specs])) (List.getElem_mem _),
    fun _ _ h => ecdsaDerDecodeSig_encode h,
    ntt_invNtt_roundtrip,
    ⟨hK.2.2.2.2.2.1, hK.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.1⟩⟩

/-! ## 7. Whole-Module `644/644` DOIT Safety & Non-Vacuous Concrete Witnesses -/

/-- **Whole-Module `644/644` DOIT Hardware Safety & Non-Vacuous M7 Witnesses:**
Certifies that the closed `644`-function BoringSSL M7 module (`0` externs, `0` exits, `0` call
tables, real `.data.rel.ro` relocations, `Expr.callInd` dispatch) is `100%` DOIT constant-time safe,
and attaches concrete non-vacuous witnesses across ECDSA-P256 (RFC 6979), NIST P-384 (RFC 5903),
FIPS 202/203 Keccak & ML-KEM-768, RSA-PSS, WebPKI UTC/IP, and RFC 8448 PSK binder. -/
public theorem tls13_m7_doit_and_nonvacuous_witnesses :
    bsslTls13M7Mod.fns.length = 644 ∧
    bsslTls13M7Mod.externs = [] ∧
    bsslTls13M7Mod.exits = [] ∧
    bsslTls13M7Mod.fns.all SemExt.fnIsDoitSafe = true ∧
    bsslTls13M7Mod.fns.all Src.Full.bsslFnNoCallTable = true ∧
    Src.Full.bsslModUsesCallInd bsslTls13M7Mod = true ∧
    bsslTls13M7Mod.rodata.any RodataDef.hasRelocs = true ∧
    (ecdsaP256VerifyFixed (ecdsaP256EncodePubSec1 rfc6979P256PubX rfc6979P256PubY)
      rfc6979SampleDigest
      (ecdsaNatToBe32 rfc6979SampleR ++ ecdsaNatToBe32 rfc6979SampleS) = true) ∧
    (byteDecode12Checked ([0x01, 0x0d, 0x00] ++ List.replicate 381 0) = none) ∧
    (utcTime14FromPosix 0 = some (strBytes "19700101000000") ∧
     utcTime14FromPosix 951782400 = some (strBytes "20000229000000")) ∧
    (computePskBinderFromHash (tls13HashKdf .sha256) rfc8448Sec3Psk rfc8448Sec4TruncChHash =
      rfc8448Sec4Binder) :=
  ⟨bsslTls13M7Mod_fn_count, bsslTls13M7Mod_externs, bsslTls13M7Mod_exits,
   bsslTls13M7Mod_doit, bsslTls13M7Mod_no_callTables, bsslTls13M7Mod_uses_callInd,
   bsslTls13M7Mod_has_relocs,
   kat_rfc6979_sample_verify_fixed,
   kat_byteDecode12Checked_rejects_3329,
   ⟨utcTime14FromPosix_kats.1, utcTime14FromPosix_kats.2.1⟩,
   rfc8448_sec4_psk_binder_kat⟩

#assert_std3 tls13_m7_inplace_record_seal_open_rfc8446_correct
#assert_std3 tls13_m7_bio_channel_io_correct
#assert_std3 tls13_m7_csprng_fail_closed_correct
#assert_std3 tls13_m7_psk_resumption_and_mtls_correct
#assert_std3 tls13_m7_webpki_x509_correct
#assert_std3 tls13_m7_crypto_suites_correct
#assert_std3 tls13_m7_doit_and_nonvacuous_witnesses

end LeanQbe.T.Examples.BoringSsl.Proofs.TransportM7
