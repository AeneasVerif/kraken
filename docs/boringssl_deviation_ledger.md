# BoringSSL TLS 1.3 & Libcrypto Upstream Fidelity & Deviation Ledger

## Policy Header

- **Pinned Upstream BoringSSL Revision:**
  - Repository: `rpc://boringssl.googlesource.com/boringssl`
    (`//third_party/openssl/boringssl/src/`)
  - Pinned Commit: `22d599422c6e4274dd252b4cfebfbe98b529cef2`
    (`closest_version: 0.20261208.0`, snapshot `2026-12-09`)
  - Local Checkout: `/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`
- **Modules Covered (`461` C++0 Functions across `28` Upstream-Mirrored `Src/{Crypto,Ssl}/**`
  Modules on Disk — `19` M6 (`218` fns) + `9` M7 (`243` fns) — plus PR3
  `Src/Ssl/Tls13M7Adapters.lean` (`8` fns, `29` total C++0 modules),
  `3` Standalone Headers, `9` CryptoBase Modules (`183` fns incl. `FiatCrypto/P384Ecc`),
  & Closed Modules `Src/Full.lean` / `Src/FullM7.lean`):**
  - **Headers (`3` standalone files + module-local headers):**
    - [Src/Header.lean](../LeanQbe/T/Examples/BoringSsl/Src/Header.lean) (`bssl_tls13.hpp`:
      M6 structs, constants, and LP64 `static_assert` layout theorems — `SSL_HANDSHAKE`
      `2752` B, `SSL_SERVER_CTX` `2880` B)
    - [Src/WebPkiHeader.lean](../LeanQbe/T/Examples/BoringSsl/Src/WebPkiHeader.lean)
      (`bssl_webpki.hpp`: M7 WebPKI structs `BSSL_UTC_TIME` `16` B, `BSSL_X509_TRUST_ANCHOR`
      `104` B, `BSSL_X509_PARSED` `200` B, and raised RFC wire-cap constants `BSSL_MAX_SNI_LEN =
      255`, `BSSL_MAX_ALPN_LEN = 64`, `BSSL_MAX_HRR_COOKIE_LEN = 1024`)
    - [Src/Ssl/HeaderM7b.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/HeaderM7b.lean)
      (`bssl_tls13_m7b.hpp`: mandatory CSPRNG typedef `bssl_rand_fn`, upstream `SSL_ERROR_*` /
      `BIO_FLAGS_*` / shutdown constants, `BSSL_BIO` `56` B, `BSSL_SSL` `3016` B)
  - **CryptoBase (`9` verified primitive modules, `183` fns = `160` M6 + `23` M7):**
    - M6 (`8` modules, `160` fns): `Crypto/HmacHkdf` (`20`), `Crypto/Sha384` (`24`),
      `Crypto/AesGcm` (`29`), `Crypto/ChaChaPoly` (`21`), `Crypto/X25519` (`15`),
      `Crypto/Sha512` extra (`8`), `Crypto/Ed25519` extra (`20`), `FiatCrypto/P256Ecc` (`23`)
    - M7 (`1` module, `23` fns):
      [FiatCrypto/P384Ecc/BoringSslProgram.lean](../LeanQbe/T/Examples/FiatCrypto/P384Ecc/BoringSslProgram.lean)
      (`p384BsslMod`: `13` core `p384EccMod` fns + `10` hardened SEC1 ECDH/keygen fns, closed
      `ModuleOk` + `ModuleOkG ObsSem.ct`, RFC 5903 Group 20 KATs, arch-free `DualArchP384EccCert`)
  - **Closed Modules:**
    - [Src/Full.lean](../LeanQbe/T/Examples/BoringSsl/Src/Full.lean) (M6 closed `378`-fn
      `bsslTls13FullMod` = `160` CryptoBase + `218` C++0 fns, `0` externs, `0` exits)
    - [Src/FullM7.lean](../LeanQbe/T/Examples/BoringSsl/Src/FullM7.lean) (M7 closed
      `644`-fn `bsslTls13FullM7Mod` = `183` CryptoBase +
      `461` C++0 fns, `0` externs, `0` exits)
  - **`14` `libcrypto` C++0 modules (`239` fns = `84` M6 + `155` M7):**
    - [Src/Crypto/Mem.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Mem.lean) (`6` fns, M6:
      `crypto/mem.cc`, `crypto/internal.h` — CT memeq/zero/mask, memcpy, BE store)
    - [Src/Crypto/Bytestring/Cbs.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Bytestring/Cbs.lean)
      (`8` fns, M6: `crypto/bytestring/cbs.cc` — `CBS` init, integer/byte/length-prefixed reads)
    - [Src/Crypto/Bytestring/Cbb.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Bytestring/Cbb.lean)
      (`14` fns, M6: `crypto/bytestring/cbb.cc` — fixed-cap `CBB` & iterative child length framing)
    - [Src/Crypto/Fipsmodule/Digest/Digests.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Fipsmodule/Digest/Digests.lean)
      (`8` fns, M6: `crypto/fipsmodule/{digest/digests,sha/sha256,sha/sha512}.cc.inc` — streaming
      SHA-256/SHA-384 & `EVP_MD` vtables)
    - [Src/Crypto/Fipsmodule/Cipher/EAes.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Fipsmodule/Cipher/EAes.lean)
      (`11` fns, M6: `crypto/fipsmodule/cipher/e_aes.cc.inc` — AES-128/256-GCM `EVP_AEAD` vtables)
    - [Src/Crypto/Cipher/EChaCha20Poly1305.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Cipher/EChaCha20Poly1305.lean)
      (`4` fns, M6: `crypto/cipher/e_chacha20poly1305.cc` — ChaCha20-Poly1305 `EVP_AEAD` vtable)
    - [Src/Crypto/Bio/BioMem.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Bio/BioMem.lean)
      (`11` fns, M6: `crypto/bio/bio_mem.cc` — fixed-cap `BSSL_BIO_MEM` & `BIO_METHOD` vtable)
    - [Src/Crypto/Curve25519/Curve25519.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Curve25519/Curve25519.lean)
      (`5` fns, M6: `crypto/curve25519/curve25519.cc`, `crypto/internal.h` — RFC 8032 Ed25519
      sign/verify & canonical scalar check)
    - [Src/Crypto/X509/X509.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/X509/X509.lean)
      (`17` fns, M6: `crypto/x509/{x_x509,v3_bcons,v3_purp,x_name,x509_cmp,x_all,x509_vfy}.cc`,
      `crypto/asn1/a_time.cc`, `crypto/bytestring/cbs.cc`, `ssl/ssl_cert.cc` — legacy M6 canonical
      DER TLV & Ed25519 X.509 v3 verification)
    - [Src/Crypto/Fipsmodule/Ecdsa/Ecdsa.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Fipsmodule/Ecdsa/Ecdsa.lean)
      (`30` fns, M7: `crypto/fipsmodule/{ecdsa/ecdsa,ec/p256-nistz,ec/scalar,ec/oct,bn/montgomery,bn/bytes,bn/generic,bn/cmp,bn/div,sha/sha256,hmac/hmac}.cc.inc`,
      `crypto/{ecdsa/ecdsa_asn1,bn/bn_asn1,x509/algorithm,evp/p_ec}.cc`, `ssl/tls13_both.cc` —
      ECDSA-P256 `0x0403` sign/verify, canonical DER `ECDSA_SIG`, X.509 SPKI/algOID)
    - [Src/Crypto/Fipsmodule/Keccak/Keccak.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Fipsmodule/Keccak/Keccak.lean)
      (`12` fns, M7: `crypto/fipsmodule/keccak/keccak.cc.inc` — FIPS 202 `Keccak-f[1600]`,
      SHA3-256/384/512, SHAKE128/256, `240`-B `BSSL_KECCAK_CTX`)
    - [Src/Crypto/Fipsmodule/MlKem/MlKem.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Fipsmodule/MlKem/MlKem.lean)
      (`38` fns, M7: `crypto/fipsmodule/mlkem/mlkem.cc.inc`, `ssl/ssl_key_share.cc`,
      `crypto/{mem.cc,internal.h}` — FIPS 203 ML-KEM-768 & RFC 10024 `X25519MLKEM768` `0x11EC`
      with FO implicit rejection)
    - [Src/Crypto/Fipsmodule/Rsa/RsaPss.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Fipsmodule/Rsa/RsaPss.lean)
      (`29` fns, M7: `crypto/fipsmodule/{rsa/{rsa_impl,padding},bn/{montgomery,montgomery_inv,cmp,add,exponentiation,bytes},digest/{digests,digest},sha/sha512}.cc.inc`,
      `crypto/{rsa/rsa_asn1,bytestring/cbs}.cc`, `pki/verify_signed_data.cc`,
      `ssl/{ssl_privkey,tls13_both}.cc` — RFC 8017 RSA-PSS verify `2048`/`3072`/`4096`-bit
      `0x0804`/`0x0805`/`0x0806` & strict DER `RSAPublicKey`/SPKI)
    - [Src/Crypto/X509/WebPki.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/X509/WebPki.lean)
      (`46` fns, M7: `pki/{parse_certificate,verify_certificate_chain,verify_name_match,general_names,extended_key_usage,signature_algorithm,verify_signed_data}.cc`,
      `crypto/x509/{x_x509,x_name,v3_purp,v3_utl,x509_cmp,x509_lu}.cc`,
      `crypto/asn1/{a_time,posix_time}.cc`, `crypto/bytestring/cbs.cc`, `crypto/ecdsa/ecdsa_asn1.cc`,
      `crypto/evp/p_ec.cc`, `crypto/fipsmodule/ec/oct.cc.inc`,
      `ssl/{ssl_cert,extensions,handshake_server}.cc` — WebPKI X.509 v3: `0x83` DER TLV, critical
      SAN/EKU enforcement, streaming RFC 5280 §7.1 canonical DN & multi-ATV RDN matching, RFC 6125
      DNS/IPv4/IPv6, division-free UTC wall-clock time, multi-root trust anchors, mixed
      Ed25519+ECDSA-P256 chains, and unbounded duplicate OID/`u16`-TLV rejection)
  - **`14` `libssl` C++0 modules on disk (`222` fns = `134` M6 + `88` M7) + `1` PR3 adapter module:**
    - [Src/Ssl/SslTranscript.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/SslTranscript.lean)
      (`5` fns, M6: `ssl/ssl_transcript.cc` — `SSL_TRANSCRIPT` init/update/HRR/get_hash)
    - [Src/Ssl/SslAeadCtx.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/SslAeadCtx.lean)
      (`5` fns, M6: `ssl/ssl_aead_ctx.cc`, `crypto/internal.h` — `SSL_AEAD_CTX` init/cleanup/nonce)
    - [Src/Ssl/TlsRecord.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/TlsRecord.lean) (`3` fns, M6:
      `ssl/tls_record.cc` — M6 TLS 1.3 record seal/open with branchless reverse unpad & failure wipe)
    - [Src/Ssl/Tls13Enc.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/Tls13Enc.lean) (`16` fns, M6:
      `ssl/tls13_enc.cc`, `ssl/handshake.cc` — HKDF-Expand-Label, TLS 1.3 key schedule, traffic
      keys, `KeyUpdate` rotation, `Finished` MAC, atomic `bssl_tls13_fail_closed`)
    - [Src/Ssl/SslX509.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/SslX509.lean) (`9` fns, M6:
      `ssl/ssl_x509.cc`, `ssl/handshake.cc`, `crypto/bytestring/cbs.cc` — `SSL_X509_METHOD`
      vtable & peer certificate chain verification)
    - [Src/Ssl/Tls13Both.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/Tls13Both.lean) (`12` fns, M6:
      `ssl/tls13_both.cc`, `ssl/s3_pkt.cc`, `ssl/tls_record.cc`, `ssl/tls13_client.cc`,
      `crypto/bytestring/cbs.cc` — shared alerts, `CertificateVerify` sig input, post-HS app
      data/`KeyUpdate`/NST handling)
    - [Src/Ssl/Tls13Client.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/Tls13Client.lean)
      (`34` fns, M6: `ssl/tls13_client.cc`, `ssl/handshake_client.cc`, `ssl/extensions.cc`,
      `ssl/ssl_cipher.cc` — client TLS 1.3 FSM, SH/HRR/EE/CR/Cert/CV/Fin steps, protocol vtable)
    - [Src/Ssl/Handshake.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/Handshake.lean) (`4` fns, M6:
      `ssl/handshake.cc`, `ssl/tls13_client.cc` — `SSL_HANDSHAKE` zero/init & trusted root)
    - [Src/Ssl/HandshakeClient.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/HandshakeClient.lean)
      (`12` fns, M6: `ssl/handshake_client.cc`, `ssl/tls13_client.cc`, `ssl/tls13_both.cc`,
      `ssl/tls_record.cc`, `ssl/extensions.cc`, `ssl/ssl_key_share.cc`, `ssl/s3_both.cc`,
      `crypto/bytestring/cbb.cc` — CH1/CH2 emission, client record driver, streaming `feed_bytes`)
    - [Src/Ssl/Tls13Server.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/Tls13Server.lean)
      (`34` fns, M6: `ssl/tls13_server.cc`, `ssl/handshake_server.cc`, `ssl/extensions.cc`,
      `ssl/tls_record.cc`, `ssl/tls13_both.cc`, `ssl/ssl_key_share.cc`,
      `crypto/bytestring/{cbs,cbb}.cc` — server CH parser, HRR/cookie, flight emission, FSM,
      streaming `feed_bytes`, server protocol vtable)
    - [Src/Ssl/TlsRecordM7b.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/TlsRecordM7b.lean)
      (`2` fns, M7: `ssl/tls_record.cc` — zero-16KB-stack in-place record seal/open, `57` B raw /
      `80` B aligned stack frame, explicit `*out_len_cap`, error wipe & trailing-pad scrub)
    - [Src/Ssl/BioSsl.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/BioSsl.lean) (`7` fns, M7:
      `ssl/bio_ssl.cc` — filter `BIO_f_ssl` & `.data.rel.ro` `k_bio_ssl_method` vtable)
    - [Src/Ssl/SslLib.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/SslLib.lean) (`49` fns, M7:
      `ssl/{ssl_lib,ssl_buffer,tls_record,tls13_both,tls13_server,ssl_x509}.cc`,
      `crypto/bio/{bio,bio_mem}.cc`, `crypto/rand/rand.cc`, `crypto/bytestring/cbs.cc` —
      explicit-`out_cap` feeders, `BSSL_BIO` memory adapter, mandatory fail-closed `bssl_rand_fn`
      CSPRNG hook, and full BIO-driven `SSL_*` lifecycle & two-stage `SSL_shutdown`)
    - [Src/Ssl/Tls13PskMtls.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/Tls13PskMtls.lean)
      (`30` fns, M7: `ssl/{tls13_enc,ssl_session,extensions,tls13_server,tls13_client,tls13_both}.cc`,
      `crypto/bytestring/{cbs,cbb}.cc` — RFC 8446 `NewSessionTicket`, `pre_shared_key` /
      `psk_key_exchange_modes`, PSK binders, and mTLS `CertificateRequest` / client
      `Certificate` / client `CertificateVerify`)
    - [Src/Ssl/Tls13M7Adapters.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/Tls13M7Adapters.lean)
      (`8` fns, M7 PR3 — unified closed-module adapter glue connecting M7
      crypto, WebPKI, PSK/mTLS, and BIO/`SSL_*` subsystems into `Src/FullM7.lean`)
- **Seven Mechanically Enforced Fidelity Pillars:**
  1. **Pinned Upstream Revision + Mandatory Provenance:** Every C++0 function in
     `LeanQbe/T/Examples/BoringSsl/Src/{Crypto,Ssl}/**/*.lean` MUST carry a
     `// UPSTREAM: third_party/openssl/boringssl/src/<path>:<symbol> (L<start>-L<end>)` comment
     (or `// UPSTREAM: NONE (<reason>)` strictly for local test/harness glue).
  2. **Hard Fail-Closed Rule:** Any unimplemented upstream TLS 1.3 or X.509 feature MUST fail
     closed with the exact RFC 8446 / BoringSSL `AlertDescription`. Silent acceptance, self-signed
     CA fallbacks, silent AES-128 cipher fallbacks, unvalidated critical extensions, null CSPRNG
     callbacks, and silently ignored post-handshake messages are forbidden unless explicitly logged
     below.
  3. **Bidirectional Tag/Ledger Gate**
     ([check_boringssl_fidelity.py](../scripts/check_boringssl_fidelity.py)):
     Every deviation tag (`// -- intentional deviation [BSSL-DEV-###]:`,
     `// -- frontend-blocked [C0PP-GAP-###]:`, `// -- local bugfix:`) in C++0 code and every BoGo
     skip in [bogo_config.json](../test/boringssl/bogo_config.json) must stay `1:1` reconciled with
     this ledger (`461` C++0 fns on disk / `461` after PR3; code files enforced
     `<= 100` cols/line).
  4. **Live Compile-Time ABI Parity:**
     [check_upstream_abi.py](../test/boringssl/check_upstream_abi.py) compiles `bssl_tls13.hpp`
     against real upstream BoringSSL headers (`22d599422c6e`) with `clang++ -std=c++20`
     `static_assert`s (`0` tracked ABI gaps).
  5. **Fix Frontend / Cert, Never Distort BoringSSL:** Compiler/proof friction (`StackAllocPrep`
     scalar out-params, `bsslStratActive` exclusions, Arm64 relocs) must be solved in the
     frontend/certifier or tracked cleanly in Section 2 rather than mutating BoringSSL behavior.
  6. **Upstream BoGo + Libcrypto Differential Oracle:**
     [run_bogo.py](../test/boringssl/run_bogo.py) runs upstream `ssl/test/runner` against
     LeanQbe-compiled X64 code under `--strict-alerts --asan` and a monotonic pass-count ratchet.
  7. **4-Layer Pure Spec↔Impl + CT Closure:** Pure `[P-Ref]` wire/math specs
     (`Ref/{Rfc8446,BioSsl,PskMtls,WebPki,EcdsaP256,MlKem768,RsaPss}.lean`) and `[P-Spec]`
     upstream-mirrored specs (`Spec/{Ref,Crypto,Ssl}/**`) are enforced by
     [check_firewall.py](../scripts/check_firewall.py) (`0/19` leak groups) and
     [c0_layout.py](../scripts/c0_layout.py) (R1–R9, `0` grandfathering), with per-function
     FrameCalc V2.9 proofs (`Proofs/{Crypto,Ssl}/**`, `<= std3`, `0` `sorry`) and dual-arch
     `byteSemRoRel` realization.

---

## Section 1 — Intentional Deviations & Active Audit Debt (`[BSSL-DEV-###]`)

Tag in `LeanQbe/T/Examples/BoringSsl/Src/**/*.lean`: `// -- intentional deviation [BSSL-DEV-###]:`

> **M7 Reconciliation Note:** Every ID below remains active in Section 1 because legacy M6 `Src/**`
> paths (kept intact for M6 `Src/Full.lean`), standalone `Ecdsa.lean:770`, or `bogo_config.json`
> still cite it. For each entry, we separate what M7 has formally verified and closed from the
> narrow residual scope that remains active.

| ID | C++0 / BoGo Sites | Upstream Ref | Closed in M7 vs. Active Residual Scope & Retirement Criteria |
| :--- | :--- | :--- | :--- |
| **`BSSL-DEV-006`** | `Src/Ssl/Tls13Client.lean:745`, `Src/Ssl/HandshakeClient.lean:372`, `test/boringssl/bogo_config.json` (`*ECH*`, `*DelegatedCredential*`, `*ALPS*`, `*EarlyData*`, `*0RTT*`, `*PSK*`, `*Resumption*`) | `ssl/tls13_client.cc:1114`, `ssl/tls13_server.cc:1509` | **Closed in M7:** PSK / `NewSessionTicket` resumption & binder derivation/verification (`Src/Ssl/Tls13PskMtls.lean`, `30` fns, kernel-verified RFC 8448 §3/§4 KATs) and mutual TLS (`CertificateRequest`, client `Certificate`, client `CertificateVerify` build & verify) are formally verified; `M7B-CAP-2` (unbounded duplicate ext/group checks in `WebPki.lean` & `Tls13PskMtls.lean`) and `M7B-CAP-1` (explicit `*out_len_cap`/`out_cap` in `TlsRecordM7b.lean` & `SslLib.lean`) are retired in Section 5. **Active Residual Scope:** 0-RTT early data, ECH, ALPS, and delegated credentials remain out of scope (fail closed); M6 `Tls13Client`/`HandshakeClient` single-record helpers and `bogo_config.json` skips retain `[BSSL-DEV-006]` until BoGo wires M7 PSK/mTLS paths. **Retire:** Enable M7 PSK/mTLS in BoGo shim and implement 0-RTT/ECH/ALPS/DC if brought into scope. |
| **`BSSL-DEV-007`** | `Src/Crypto/Curve25519/Curve25519.lean:119`, `test/boringssl/bogo_config.json` (`*DTLS*`, `*QUIC*`, `*PAKE*`, `*TLS12*`, `*TLS11*`, `*TLS1-*`, `*SSL3*`, `*Renegotiate*`) | `ssl/tls13_both.cc:365`, `ssl/extensions.cc` | **Closed in M7:** Verified crypto suite expanded beyond M6 (`TLS_AES_{128,256}_GCM_SHA{256,384}`, `TLS_CHACHA20_POLY1305_SHA256`, `X25519`, `SECP256R1`, `Ed25519`) to include **ECDSA-P256** (`0x0403` sign/verify + DER, `Ecdsa.lean`), **RSA-PSS verify** (`2048`/`3072`/`4096`-bit SHA-256/384/512 `0x0804`/`0x0805`/`0x0806` + DER SPKI, `RsaPss.lean`), **NIST P-384 ECDHE** (`FiatCrypto/P384Ecc`, `23` fns), **FIPS 202 Keccak / SHA-3 / SHAKE** (`Keccak.lean`), and **FIPS 203 ML-KEM-768 / RFC 10024 `X25519MLKEM768`** (`0x11EC`, `MlKem.lean`). **Active Residual Scope:** Legacy TLS `<= 1.2` (`SSL 3.0`–`TLS 1.2` + renegotiation), DTLS, QUIC, PAKE, ECDSA-P384, and RSA-PSS signing remain disabled (fail closed); M6 `Curve25519.lean:119` retains its legacy `[BSSL-DEV-007]` tag. **Retire:** Keep legacy TLS `<= 1.2`/DTLS disabled cleanly; add RSA-PSS signing or ECDSA-P384 if needed. |
| **`BSSL-DEV-008`** | `Src/Crypto/X509/X509.lean:221,317,439` (M6 legacy path) | `crypto/x509/`, `pki/`, `ssl/tls13_both.cc:105` | **Closed / Superseded in M7:** M7 `Src/Crypto/X509/WebPki.lean` (`46` DOIT-safe fns) + `Src/WebPkiHeader.lean` (`bssl_webpki.hpp`) supersede the M6 Ed25519-only subset with full WebPKI X.509 v3 validation: canonical `0x83` DER TLV, zero unvalidated critical extension whitelist (critical `SAN` `2.5.29.17` & `EKU` `2.5.29.37` parsed/enforced, retiring `M7A-X509-1`), unbounded duplicate ext OID rejection, streaming RFC 5280 §7.1 canonical DN & multi-ATV RDN matching (`bssl_x509_name_eq_canon`, `bssl_x509_subject_matches_issuer`, retiring `M7A-X509-2`), RFC 6125 DNS wildcard + strict IPv4/IPv6 matching, division-free UTC wall-clock `notBefore <= now <= notAfter`, multi-root `BSSL_X509_TRUST_ANCHOR`, and mixed Ed25519 + ECDSA-P256 chains (plus RSA SPKI parsing in `RsaPss.lean`). **Active Residual Scope:** Legacy M6 `X509.lean` (`221, 317, 439`) remains in `Src/Full.lean` for M6 backward compatibility; OCSP/CRL revocation, NameConstraints, and policy-tree validation remain out of scope (unknown critical extensions fail closed). **Retire:** Retire once M6 `X509.lean` callers are fully deprecated in favor of `WebPki.lean`. |
| **`BSSL-DEV-009`** | `Src/Crypto/Bytestring/Cbb.lean:43`, `Src/Crypto/Bio/BioMem.lean:65` (plus `Src/Header.lean`, `Src/WebPkiHeader.lean`, `Src/Ssl/HeaderM7b.lean`) | `crypto/bytestring/cbb.cc:59`, `crypto/bio/bio_mem.cc` | **Closed in M7:** Retired all four M6 capacity/stack audit findings (`M7B-CAP-1` explicit `*out_len_cap`/`out_cap` in `TlsRecordM7b` & `SslLib`, `M7B-CAP-2` unbounded `O(n^2)` dup checks in `WebPki` & `Tls13PskMtls`, `M7B-CAP-3` raised wire-cap constants `255`/`64`/`1024` & `0x83` DER lengths, and `M7B-STACK-1` `99.5%` record stack reduction `16.7` KB -> `80` B). **Active Residual Scope:** Permanent zero-heap embedded-friendly design — `CBB`, `BSSL_BIO_MEM`, `BSSL_BIO`, `BSSL_SSL`, and `SSL_TRANSCRIPT` require caller-provided fixed arenas/buffers (`can_resize = 0`, zero `malloc`/`free` in verified C++0 code), failing closed cleanly when capacity is exceeded. **Retire:** Permanent architectural invariant for zero-heap verified deployment. |
| **`BSSL-DEV-011`** | `Src/Ssl/Handshake.lean:96`, `Src/Ssl/Tls13Server.lean`, `Src/Crypto/Fipsmodule/Ecdsa/Ecdsa.lean:770` | `crypto/rand/`, `ssl/handshake.cc`, `crypto/fipsmodule/ecdsa/ecdsa.cc.inc` | **M7 `SSL_*` Mandatory CSPRNG vs. Low-Level Caller Entropy:** M7 `Src/Ssl/HeaderM7b.lean` & `Src/Ssl/SslLib.lean` add the mandatory fail-closed `bssl_rand_fn` CSPRNG callback for `SSL_*` sessions (`bssl_ssl_set_rand`, `ssl_rand_bytes_nonzero`, `ssl_rand_server_random`, `ssl_ct_is_all_zero`), rejecting null callbacks, `rc != 1`, all-zero outputs, and RFC 8446 §4.1.3 HRR sentinel collisions (`Proofs/Ref/BioSsl.lean`: `csprngDrawOk_fail_closed`, `csprngServerRandomOk_safe`). **Active Residual Scope:** Low-level primitives (`bssl_ecdsa_sign_p256_sha256` at `Ecdsa.lean:770` with optional caller-supplied RFC 6979 hedged `entropy32`) and M6 `SSL_HANDSHAKE` (`Handshake.lean:96`, `Tls13Server.lean`) keep caller-supplied deterministic/hedged entropy hooks for M6 compatibility and deterministic KAT verification rather than invoking OS `RAND_bytes` directly. **Retire:** Route production TLS sessions through `BSSL_SSL` + `bssl_ssl_set_rand` and supply OS CSPRNG bytes for hedged ECDSA signing. |

---

## Section 2 — Partial Internal Structs & C++0 / Cert Frontend Gaps (`[C0PP-GAP-###]`)

Tag in `LeanQbe/T/Examples/BoringSsl/Src/**/*.lean`: `// -- frontend-blocked [C0PP-GAP-###]:`

| ID | Site | Upstream Struct / Pipeline Component | Gap Description & Retirement Criteria |
| :--- | :--- | :--- | :--- |
| **`C0PP-GAP-003`** | `Src/Header.lean:175-416` (extended additively by `Src/WebPkiHeader.lean` & `Src/Ssl/HeaderM7b.lean`) | `ssl/internal.h` (`SSL_HANDSHAKE`, `SSL_TRANSCRIPT`, `SSL_AEAD_CTX`, `SSL_PROTOCOL_METHOD`, `SSL_X509_METHOD`, `SSL_SERVER_CTX`, `BSSL_SSL`), `crypto/bio/internal.h` (`BSSL_BIO`) | Fixed-size zero-heap C structs and inline arrays replace C++ `bssl::Span`, `bssl::InplaceVector`, and `bssl::UniquePtr`. M7 added `bssl_webpki.hpp` (`BSSL_UTC_TIME` `16` B, `BSSL_X509_TRUST_ANCHOR` `104` B, `BSSL_X509_PARSED` `200` B, raised `BSSL_MAX_SNI_LEN = 255` / `BSSL_MAX_ALPN_LEN = 64` / `BSSL_MAX_HRR_COOKIE_LEN = 1024`) and `bssl_tls13_m7b.hpp` (`BSSL_BIO` `56` B, `BSSL_SSL` `3016` B) additively with zero churn to M6 `SSL_HANDSHAKE` (`2752` B) and `SSL_SERVER_CTX` (`2880` B). **Retire:** Maintain compile-time `check_upstream_abi.py` parity (`0` tracked gaps) as incremental fields converge. |

---

## Section 3 — Local Upstream-Divergent Bugfixes & Fail-Closed Guards

Tag in `LeanQbe/T/Examples/BoringSsl/Src/**/*.lean`: `// -- local bugfix:`

| C++0 File & Site | Function | Guard Summary |
| :--- | :--- | :--- |
| `Src/Crypto/Mem.lean:52,63` | `bssl_ct_memeq`, `bssl_ct_zero_mask` | Strict branchless XOR/OR accumulation and arithmetic bitmask selection avoiding branch leakage under `ObsSem.ct`. |
| `Src/Ssl/TlsRecord.lean:99` | `bssl_tls_open_record` | Calls `bssl_memzero_u8` explicitly on caller plaintext output slice upon `EVP_AEAD_CTX_open` authentication failure. |
| `Src/Ssl/TlsRecordM7b.lean:113` | `bssl_tls_open_record_m7b` | Calls `bssl_memzero_u8` explicitly on caller output slice on AEAD open/validation failure and scrubs trailing padding bytes (`out_pt + msg_len`) on success, enabling zero-leakage in-place decryption with a `57` B raw / `80` B aligned stack frame. |
| `Src/Ssl/Tls13Enc.lean:480` | `bssl_tls13_fail_closed` | Wipes all handshake/traffic secret arrays (`secret`, `hs`, `app`, `resumption`, `ecdhe_*`, AEAD contexts) atomically on fatal error. |

---

## Section 4 — Upstream BoGo (`ssl/test/runner`) Baseline & Ratchet Target

Runner config: [test/boringssl/bogo_config.json](../test/boringssl/bogo_config.json) (every
disabled test pattern maps to an active `[BSSL-DEV-###]` or `[C0PP-GAP-###]` ID in Sections 1–2).

- **Phase 0 Baseline (`feat/bssl-m5-fid`, before P0/framing fixes):**
  - `*TLS13*` (`1,112` tests): **`62` PASS**, `936` SKIP (`89` / `bogo_config.json`), `114` FAIL.
  - `*Ed25519*` (`40` tests): **`3` PASS** (`Server-SignDefault-Ed25519-TLS13`,
    `ServerCipherFilter-Ed25519`, `CertificateCipherMismatch-Ed25519`), `34` SKIP, `3` FAIL.
- **M6 Post-Audit Snapshot (`--strict-alerts --asan`, LeanQbe-compiled X64 ELF64):**
  - `*TLS13*`: **`31` PASS** under `--strict-alerts --asan` (**`68` PASS** under default
    loose-errors mode), `0` ASan/UBSan/LSan hits.
  - `*Ed25519*`: **`5` PASS** under `--strict-alerts --asan` (including
    `VerifyPreferences-Ed25519`), `0` ASan/UBSan/LSan hits.
- **M7 Wave 3 PR3 Snapshot (`--strict-alerts --asan`, LeanQbe-compiled X64 `FullM7`):**
  - ``*TLS13*`: `31` PASS (`912` skipped, `169` failed) and `*Ed25519*`: `5` PASS (`19` skipped, `16` failed) under `--strict-alerts --asan` via BIO-driven `bogo_shim.cc` + `lib{ssl,crypto}_verified_x64.a` (`0` ASan/UBSan/LSan hits), plus `test/boringssl/test_m7_native.cc`: `7/7` native x86-64 M7 tracks PASS (`227/227` checks, `0` ASan/UBSan/LSan hits)`
- **Ratchet Target:** Monotonically increase PASS counts under `--strict-alerts --asan` and drive
  FAIL counts toward `0` with `0` ASan/UBSan/LSan hits.

---

## Section 5 — Retired Deviations & Closed M7 Audit Milestones

| ID | Closed In | Resolution Summary |
| :--- | :--- | :--- |
| **`BSSL-DEV-001`** | Phase 1A (`feat/bssl-m5-fid`) | Swapped `CRYPTO_IOVEC` fields in `Src/Header.lean` (formerly `Types.lean`) to `{ u8 *out; const u8 *in; size_t len; }` matching `include/openssl/aead.h:409-414`, added kernel `static_assert`s + strict `check_upstream_abi.py` enforcement. |
| **`BSSL-DEV-002`** | Phase 1A (`feat/bssl-m5-fid`) | Added `trusted_root_pubkey`/`has_trusted_root` + `bssl_ssl_set_trusted_root`; fail-closed `nullptr` root in `bssl_x509_verify_ed25519_der`/`bssl_x509_verify_peer_cert`; full `c_{N-1}..c0` chain verification; TBS inner algOID equality + DER time syntax + `BasicConstraints CA:TRUE` on issuers + critical unknown ext rejection. |
| **`BSSL-DEV-003`** | Phase 1A (`feat/bssl-m5-fid`) | Fixed `pt_len`/`pad_zeros` integer wrap in `bssl_tls_seal_record`, added `bssl_tls_seal_record_cap`, replaced `out + 4096`/`out + 512` scratch offsets with `hs->legacy_session_id` / `u8 ctype[1]`, and guarded `in_len >= 5` in `bssl_tls13_server_fin_step`. |
| **`BSSL-DEV-004`** | Phase 1A (`feat/bssl-m5-fid`) | Removed `hs->early_traffic_secret` and `hs->expected_verify_data[31]` scratch use (`Tls13Enc`, `HandshakeClient`); moved `bssl_tls13_derive_resumption_secret` after client `Finished` hashing in `srv_fin_verify_and_switch`. |
| **`BSSL-DEV-005`** | Phase 1A (`feat/bssl-m5-fid`) | Enforced strict cipher validation (no AES-128 fallback), `legacy_session_id_echo`, HRR cookie/cipher/group lock + CH2 emission, `compression_methods == {0}`, duplicate/unsolicited ext rejection, post-HS validation, `key_update_count` reset on app data, full 6B CCS validation (`<= 32`), and TLS fatal Alert emission/decoding. |
| **`BSSL-DEV-010`** | Wave 1 (`feat/bssl-m5-fid`) | Ported real iterative `CBB` child framing (`bssl_cbb_flush`, `bssl_cbb_discard_child`, `bssl_cbb_add_u{8,16,24}_length_prefixed`) matching `crypto/bytestring/cbb.cc` into `Src/Crypto/Bytestring/Cbb.lean`. |
| **`C0PP-GAP-001`** | Wave 1 (`feat/bssl-m5-fid`) | Synced `EVP_MD_CTX` in `Src/Header.lean` to exact `264`-byte inline `md_data[240]` layout (`include/openssl/digest.h:394-411`) and removed `ALLOW_TRACKED_MD_CTX_GAP` in `check_upstream_abi.py` (`0` tracked ABI gaps). |
| **`C0PP-GAP-002`** | Wave 1 (`feat/bssl-m5-fid`) | Synced `BIO_METHOD` in `Src/Header.lean` & `Src/Crypto/Bio/BioMem.lean` to exact `72`-byte upstream layout (`bwrite_ex`, `callback_ctrl`, `crypto/bio/internal.h:42-52`). |
| **`C0PP-GAP-004`** | Wave 1 (`feat/bssl-m5-fid`) | Retired upstream Pass 3.6 whole-TU stack-escape checker (`cab864b1c`); local scalar `&ctype` works natively in C++0. |
| **`C0PP-GAP-005`** | Wave 1 (`feat/bssl-m5-fid`) | Added target-scoped `stratifiedCodeSpecTargets` / `moduleIndPostSigDisjointTargets` (`RealizeRoCommon.lean`, `Cert.lean`); deleted `bsslStratActive` (`0` excluded functions in `bsslStratEnv`). |
| **`C0PP-GAP-006`** | Wave 1 (`feat/bssl-m5-fid`) | Enabled full Arm64 `.data.rel.ro` (`R_AARCH64_ABS64`) realization across all `Arm64S0..Arm64S17` shards & `BoringSslM3FidArm64Test`; deleted `bsslTls13ArmPureMod`. |
| **`M7A-X509-1`** | M7 Wave 2 (`feat/bssl-m7-wave2`, `596f82d14`) | Retired unvalidated critical `SAN` (`2.5.29.17`) / `EKU` (`2.5.29.37`) whitelist (parent `BSSL-DEV-008`) in `Src/Crypto/X509/WebPki.lean` (`asym_parse_v3_extensions`, `asym_validate_san_ext`, `asym_parse_eku_ext`, `asym_check_eku_purpose`): critical SAN/EKU are strictly parsed and enforced, duplicate extension OIDs are rejected unconditionally, and unknown critical OIDs fail closed (`46/46` fns verified in `Proofs/Crypto/X509/WebPki/**`). |
| **`M7A-X509-2`** | M7 Wave 2 (`feat/bssl-m7-wave2`, `596f82d14`) | Retired missing Name chaining & wall-clock/hostname checks (parent `BSSL-DEV-008`) in `Src/Crypto/X509/WebPki.lean` & `Ref/WebPki.lean`: verified zero-heap streaming RFC 5280 §7.1 canonical DN & multi-ATV RDN bijection matching (`bssl_x509_name_eq_canon`, `bssl_x509_subject_matches_issuer`), division-free POSIX-to-Gregorian UTC wall-clock validity (`bssl_utc_time14_from_posix`), RFC 6125 DNS wildcard + strict IPv4/IPv6 SAN matching, multi-root trust-anchor resolution (`BSSL_X509_TRUST_ANCHOR`), and mixed Ed25519 + ECDSA-P256 chain validation. |
| **`M7B-CAP-1`** | M7 Wave 2 (`feat/bssl-m7-wave2`, `596f82d14`) | Retired implicit output-headroom `dst = nullptr` drop paths and missing `out_cap` on record open/app receive (parents `BSSL-DEV-006` / `BSSL-DEV-009`) via explicit in-out `*out_len_cap` on `bssl_tls_{seal,open}_record_m7b` (`Src/Ssl/TlsRecordM7b.lean`) and explicit `out_cap` across `bssl_tls13_{client,server,app}_feed_bytes*` and BIO-driven `SSL_*` I/O (`Src/Ssl/SslLib.lean`, `49/49` fns verified). |
| **`M7B-CAP-2`** | M7 Wave 2 (`feat/bssl-m7-wave2`, `596f82d14`) | Retired fixed `seen[16]`/`seen[32]` truncation-prone duplicate trackers (parents `BSSL-DEV-006` / `BSSL-DEV-009`) via zero-heap unbounded `O(n^2)` duplicate checks across X.509 extension OIDs (`asym_der_exts_has_dup_oid`), TLS `u16`-TLV extensions/groups (`bssl_tls_check_no_dup_u16_tlv` in `Src/Crypto/X509/WebPki.lean`), and PSK/NST extensions (`pm_has_prior_ext`, `pm_validate_nst_exts` in `Src/Ssl/Tls13PskMtls.lean`). |
| **`M7B-CAP-3`** | M7 Wave 2 (`feat/bssl-m7-wave2`, `596f82d14`) | Retired sub-RFC inline wire-cap limits (parents `BSSL-DEV-009` / `C0PP-GAP-003`) via raised constants in `Src/WebPkiHeader.lean` (`BSSL_MAX_SNI_LEN = 255`, `BSSL_MAX_ALPN_LEN = 64`, `BSSL_MAX_HRR_COOKIE_LEN = 1024`) and canonical 3-byte `0x83` DER TLV length parsing (`65,536..16,777,215` B) in `bssl_der_get_tlv` with zero ABI churn to M6 structs. |
| **`M7B-STACK-1`** | M7 Wave 2 (`feat/bssl-m7-wave2`, `596f82d14`) | Eliminated both 16 KB record-layer stack scratch arrays (`inner_buf[16385]` / `inner_buf[16688]`) in `Src/Ssl/TlsRecordM7b.lean` via Case-4 exact in-place AEAD staging in `out_rec + 5` and direct decrypt-to-`out_pt` with constant-time reverse unpadding and trailing-pad scrub — kernel-verified **99.5% per-function QBE `stackalloc` reduction** (`bssl_tls_record_m7b_stack_verified` in `Proofs/Ssl/TlsRecordM7b/Basic.lean`: `16,442` B raw / `16,480` B 16B-aligned & `16,740` B raw / `16,752` B 16B-aligned -> **`57` B raw / `80` B 16B-aligned**, `<= 160` B, excluding AEAD callees; total call-chain stack with AES-256-GCM drops from `~18.6` KB to `< 2` KB). |

---

## Section 6 — Post-M7 Residual Scope Summary

All six M6 spec-audit M7 follow-up tracks (`M7A-X509-1`, `M7A-X509-2`, `M7B-CAP-1`, `M7B-CAP-2`,
`M7B-CAP-3`, and `M7B-STACK-1`) are closed and recorded in Section 5 above. Remaining post-M7
items are mapped to their active parent entries in Sections 1–2:

| Area | Parent Entry | Residual Scope (All Fail Closed Unless Noted) |
| :--- | :--- | :--- |
| Protocol extensions | `BSSL-DEV-006` | 0-RTT early data, ECH, ALPS, delegated credentials; migrating BoGo shim from M6 single-record entrypoints to M7 PSK/mTLS entrypoints. |
| Legacy protocols & extra algorithms | `BSSL-DEV-007` | TLS `<= 1.2` (`SSL 3.0`–`TLS 1.2`, renegotiation), DTLS, QUIC, PAKE, ECDSA-P384, RSA-PSS signing. |
| Advanced X.509 PKI | `BSSL-DEV-008` | OCSP stapling, CRLs, `NameConstraints`, policy-tree validation; eventual deprecation of M6 legacy `Src/Crypto/X509/X509.lean` once callers move solely to `WebPki.lean`. |
| Zero-heap arena model | `BSSL-DEV-009`, `C0PP-GAP-003` | Caller-provided fixed arenas (`can_resize = 0`) instead of `malloc`/C++ `Span`/`UniquePtr` (permanent embedded-friendly verified design). |
| Low-level & M6 entropy hooks | `BSSL-DEV-011` | M7 `SslLib` enforces a mandatory fail-closed `bssl_rand_fn` CSPRNG callback for `SSL_*` sessions; low-level primitives (`bssl_ecdsa_sign_p256_sha256` at `Ecdsa.lean:770`) and M6 `SSL_HANDSHAKE` (`Handshake.lean:96`, `Tls13Server.lean`) keep caller-supplied deterministic/hedged entropy hooks. |
