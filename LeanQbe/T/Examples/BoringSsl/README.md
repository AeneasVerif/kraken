# Verified BoringSSL TLS 1.3 & Libcrypto Subset (`LeanQbe.T.Examples.BoringSsl`)

This directory contains a zero-heap C++0 (`cpp0_rodata!`) port of a TLS 1.3 and `libcrypto` subset
of BoringSSL (covering both M6 core TLS 1.3 and M7 WebPKI, BIO/`SSL_*`, PSK/mTLS, ECDSA-P256,
RSA-PSS, P-384, Keccak/SHA-3, and ML-KEM-768/`X25519MLKEM768`) organized in a 4-layer architecture
(`Ref/`, `Src/`, `Spec/`, `Proofs/`), together with pure standards-aligned wire/math specifications,
per-function FrameCalc V2.9 weakest-precondition and constant-time proofs (`<= std3`, `0` `sorry`),
and dual-architecture (x86-64 and AArch64) native compilation and realization infrastructure.

## 1. Overview, Pinned Upstream Revision, & Mechanical Gates

- **Pinned Upstream BoringSSL Revision:**
  - Repository: `rpc://boringssl.googlesource.com/boringssl`
    (`//third_party/openssl/boringssl/src/`)
  - Commit: `22d599422c6e4274dd252b4cfebfbe98b529cef2` (`closest_version: 0.20261208.0`, snapshot
    `2026-12-09`)
- **Closed Modules:**
  - **M6 Core ([`Src/Full.lean`](Src/Full.lean)):** Links `160` verified cryptographic base
    functions (`8` primitive modules) with `218` upstream-mirrored C++0 functions (`19` modules)
    into the closed `378`-function module `bsslTls13FullMod` (`0` externs, `0` exits, `0`
    call-table workarounds, real 8-byte `.data.rel.ro` relocations, genuine
    `Expr.fnAddr`/`Expr.callInd`).
  - **M7 Unified ([`Src/FullM7.lean`](Src/FullM7.lean)):** Links `183` verified cryptographic base
    functions (`9` primitive modules, adding `23`-fn
    [`FiatCrypto/P384Ecc`](../FiatCrypto/P384Ecc/)) with `461` C++0 functions
    across `29` upstream-mirrored modules (`461` C++0 fns on disk across `28` modules +
    `8` adapter fns in `Src/Ssl/Tls13M7Adapters.lean`) into the closed
    `644`-function module `bsslTls13FullM7Mod` (`0` externs, `0` exits).
- **Mechanically Enforced Gates:**
  - **Upstream Provenance & Ledger Sync:**
    [`scripts/check_boringssl_fidelity.py`](../../../../scripts/check_boringssl_fidelity.py)
    (`--verify-upstream`) verifies `100%` `// UPSTREAM:` provenance across all C++0 functions
    (`461` on disk / `461` with PR3 adapters) and `1:1` synchronization with
    [`docs/boringssl_deviation_ledger.md`](../../../../docs/boringssl_deviation_ledger.md).
  - **Live Compile-Time ABI Parity:**
    [`test/boringssl/check_upstream_abi.py`](../../../../test/boringssl/check_upstream_abi.py)
    (`--strict-no-tracked-gaps`) compiles `bssl_tls13.hpp` against pinned upstream BoringSSL
    headers with `clang++ -std=c++20` `static_assert`s (`0` tracked ABI gaps across `CBS`, `CBB`,
    `SHA256_CTX`, `SHA512_CTX`, `EVP_AEAD_CTX`, `EVP_MD_CTX`, `CRYPTO_IVEC`, `CRYPTO_IOVEC`,
    `BIO_METHOD`, RFC 8446 alerts, BIO controls, and TLS 1.3 group/signature constants).
  - **Per-Function Layout Enforcement:**
    [`scripts/c0_scopes.d/boringssl.json`](../../../../scripts/c0_scopes.d/boringssl.json) and
    [`scripts/c0_layout.py`](../../../../scripts/c0_layout.py) enforce Kissat-style per-function
    layout rules R1–R9 (`0` legacy files, `0` grandfathering entries in `gf_*`).
  - **Purity Firewalls:**
    [`scripts/check_firewall.py`](../../../../scripts/check_firewall.py) enforces `0/19` leak
    groups, including `[P-Ref]` purity on `Ref/` (`0` theorems, `0` `meta import`, `0`
    `Src`/`Spec`/`Proof` imports) and `[P-Spec]` purity on `Spec/` (`0` theorems, `0`
    `meta import`, `0` `Src.*` body imports).

## 2. Directory Layout & Subsystem Map

### 4-Layer Architecture Counts (Mechanically Measured on Disk; PR3 Totals Marked)

| Layer / Path | Files & Size | Role & Invariants |
| :--- | :--- | :--- |
| [`Ref/`](Ref/) (`Base`, `Bytestring`, `Der`, `Rfc8446`, `BioSsl`, `PskMtls`, `WebPki`, `EcdsaP256`, `MlKem768`, `RsaPss`) | `10` files (`5,761` LOC: `1,570` M6 + `4,191` M7) | Pure Layer-A mathematical & standards wire specifications (`[P-Ref]`: `0` theorems, `0` `meta import`, `0` `Src`/`Spec`/`Proof` imports). |
| [`Src/Header.lean`](Src/Header.lean), [`Src/WebPkiHeader.lean`](Src/WebPkiHeader.lean), [`Src/Ssl/HeaderM7b.lean`](Src/Ssl/HeaderM7b.lean) | `3` standalone headers (`837` LOC) + inline module headers | LP64 `static_assert` layouts: `SSL_HANDSHAKE` (`2752` B), `SSL_SERVER_CTX` (`2880` B), `BSSL_UTC_TIME` (`16` B), `BSSL_X509_TRUST_ANCHOR` (`104` B), `BSSL_X509_PARSED` (`200` B), `BSSL_BIO` (`56` B), `BSSL_SSL` (`3016` B), `BSSL_KECCAK_CTX` (`240` B), `BSSL_MLKEM768_{PUB,PRIV}` (`6208`/`7776` B), `BSSL_RSA_PUBKEY` (`528` B), and `BSSL_SSL_SESSION`. |
| [`Src/Crypto/`](Src/Crypto/) & [`Src/Ssl/`](Src/Ssl/) | `28` C++0 modules on disk (`14` `Crypto` + `14` `Ssl`, `12,584` LOC, `461` fns) + PR3 `Src/Ssl/Tls13M7Adapters.lean` (`8` fns -> `29` modules) | Upstream-mirrored C++0 (`218` M6 + `243` M7 = `461` fns on disk: `289` `extern "C"` + `172` `static`; `100%` `// UPSTREAM:` provenance, `<= 100` cols/line). |
| [`Src/Full.lean`](Src/Full.lean) & [`Src/FullM7.lean`](Src/FullM7.lean) | `Src/Full.lean` (`595` LOC, `378` fns) + PR3 `Src/FullM7.lean` (`815` LOC, `644` fns) | Closed modules (`0` externs, `0` exits, `allNamesNodup`, `rodataWf`, `no_callTables`, `uses_callInd`, `has_relocs`, `roOk`, `c0pp_wf`, `c0pp_callsOk`). |
| [`Spec/`](Spec/) (`Core`, `Ref` + `7` `Spec/Ref/**`, `14` `Spec/Crypto/**`, `22` `Spec/Ssl/**`) | `45` files (`19,921` LOC) on disk (`+` PR3 adapter spec) | Pure `[P-Spec]` separation-logic contracts (`0` theorems, `0` `meta import`, `0` `Src.*` body imports) covering all `461/461` C++0 functions on disk. |
| [`Proofs/Lib/Base.lean`](Proofs/Lib/Base.lean) | `1` file (`1,059` LOC, `39` `public theorem`s, `39` `#assert_std3`) | Shared FrameCalc V2.9 predicates, `.rodata`/vtable lemmas, and `bsslCryptoBase_wpRoInd` / `bsslCryptoBase_ct_wpGenRo` lifts. |
| [`Proofs/Ref/`](Proofs/Ref/) (`15` files: `7` M6 + `8` M7) | `15` files (`12,731` LOC, `338` `public theorem`s, `316` `#assert_std3`) | Pure algebraic/protocol soundness proofs, encode/decode roundtrips, and kernel-verified RFC 8446 / 8448 / 5280 / 6125 / 6979 / 8017 / FIPS 202 / FIPS 203 / Wycheproof KATs. |
| [`Proofs/Crypto/`](Proofs/Crypto/) & [`Proofs/Ssl/`](Proofs/Ssl/) | `540` files (`278` `Crypto` + `262` `Ssl`, `228,414` LOC, `1,974` `public theorem`s, `1,968` `#assert_std3`) | Kissat-style per-function FrameCalc V2.9 `Func.wpRoInd` proofs covering all `461/461` C++0 functions on disk (`218` M6 + `243` M7), all `<= std3`, `0` `sorry`. |
| [`Proofs/Ct.lean`](Proofs/Ct.lean) + M7 per-subsystem CT/DOIT modules | `Proofs/Ct.lean` (`2,256` LOC, `36` `public theorem`s, `42` `#assert_std3`) + M7 `Ecdsa/Ct`, `Keccak/*_ct`, `MlKem/*_ct`, & per-module DOIT theorems | Static `fnIsDoitSafe` across all M6 + M7 + `P384Ecc` functions, `ObsSem.ct` / `Func.IsCTRo`, and `Func.IsSmoothCTAlloc` on multi-`stackalloc` HKDF and ECDSA-P256 signing routines. |
| [`Proofs/Full.lean`](Proofs/Full.lean), [`Proofs/Transport.lean`](Proofs/Transport.lean), [`Proofs/FullM7.lean`](Proofs/FullM7.lean), [`Proofs/TransportM7.lean`](Proofs/TransportM7.lean) | M6: `2` files (`3,430` LOC, `33` `public theorem`s, `34` `#assert_std3`); PR3 `FullM7` (`5,253` LOC, `53` pub thms) & `TransportM7` (`381` LOC, `7` pub thms) | Closed-module `ModuleOkRoInd` assembly and end-to-end standards wire/transport composition over M6 and M7 C++0 WP proofs. |
| [`DirectCtx.lean`](DirectCtx.lean), [`Cert.lean`](Cert.lean), [`CertNative.lean`](CertNative.lean), [`CertProtocol.lean`](CertProtocol.lean), [`Hub.lean`](Hub.lean) | `5` files (`4,535` LOC, `38` `public theorem`s, `38` `#assert_std3`) | Arch-free target-scoped stratified `Env` (`0` excluded functions), closed `QbeCallSpecRoAt` native ABI contracts, and upward-only `Hub.lean`. |
| [`../FiatCrypto/P384Ecc/`](../FiatCrypto/P384Ecc/) | `7` files (`11,594` LOC, `133` `public theorem`s, `57` `#assert_std3`) | Verified `23`-function NIST P-384 CryptoBase module (`p384BsslMod`: closed `ModuleOk`, closed `ModuleOkG ObsSem.ct`, RFC 5903 Group 20 KATs, arch-free `DualArchP384EccCert`). |
| [`LeanQbeTest/T/BoringSslStages/`](../../../../LeanQbeTest/T/BoringSslStages/) & `BoringSslM3Fid*Test.lean` | `25` x86-64 + `25` AArch64 shards + `3` test suites (`+` PR3 M7 tests) | Dual-arch native lowering with `.data.rel.ro` relocations, 4-way differential parity (`FlatInterpRo`, `FastInterp.RB64`, `PrintC`/`PrintCpp` ASan+UBSan), and closed ELF64 `byteSemRoRel` tests. |

Pre-PR3 totals measured mechanically on disk:
- **`BoringSsl/**`:** `651` `.lean` files, `292,123` LOC, `2,479` `public theorem`s (`5,692` total
  theorems), `2,447` `#assert_std3` checks, `0` `sorry` (`Proofs/**` alone: `559` files, `247,890`
  LOC, `2,420` `public theorem`s, `2,399` `#assert_std3`, `0` `sorry`).
- **Combined `BoringSsl/**` + `FiatCrypto/P384Ecc/`:** `658` `.lean` files, `303,717` LOC,
  `2,612` `public theorem`s (`6,231` total theorems), `2,504` `#assert_std3` checks, `0` `sorry`
  (post-PR3 totals: `678` files, `311,345` LOC,
  `2,539` `#assert_std3`).

### Verified CryptoBase Modules (`9` Modules, `183` Functions)

| CryptoBase Module | Wave | Fns | Primitives & Proofs |
| :--- | :---: | :---: | :--- |
| `Examples/Crypto/HmacHkdf` | M6 | `20` | SHA-256, HMAC-SHA256, HKDF-Extract/Expand (`ModuleOk`, `ObsSem.ct`) |
| `Examples/Crypto/Sha384` | M6 | `24` | SHA-384, HMAC-SHA384, HKDF-SHA384 (`ModuleOk`, `ObsSem.ct`) |
| `Examples/Crypto/AesGcm` | M6 | `29` | Bitsliced AES-128/256-GCM seal/open + exact in-place Case 4 (`ModuleOk`, `ObsSem.ct`) |
| `Examples/Crypto/ChaChaPoly` | M6 | `21` | ChaCha20-Poly1305 seal/open + exact in-place Case 4 (`ModuleOk`, `ObsSem.ct`) |
| `Examples/Crypto/X25519` | M6 | `15` | RFC 7748 X25519 ECDHE (`ModuleOk`, `ObsSem.ct`) |
| `Examples/Crypto/Sha512` (extra) | M6 | `8` | Non-overlapping streaming `SHA512_CTX` ops (`ModuleOk`, `ObsSem.ct`) |
| `Examples/Crypto/Ed25519` (extra) | M6 | `20` | RFC 8032 Ed25519 ops omitting 7 reused X25519 field fns (`ModuleOk`, `ObsSem.ct`) |
| `Examples/FiatCrypto/P256Ecc` | M6 | `23` | Hardened NIST P-256 SEC1 ECDH/keygen (`ModuleOk`, `ObsSem.ct`) |
| [`Examples/FiatCrypto/P384Ecc`](../FiatCrypto/P384Ecc/) | M7 | `23` | Hardened NIST P-384 SEC1 ECDH/keygen (`p384BsslMod`: `13` core + `10` BoringSSL-fidelity fns, closed `ModuleOk` + `ObsSem.ct`, `DualArchP384EccCert`) |

### Upstream-Mirrored C++0 Subsystem Map (`29` Modules: `28` on Disk / `461` Fns + PR3 Adapter)

| Subsystem (`Src/` = `Spec/` = `Proofs/`) | Wave | Upstream BoringSSL Source(s) | C++0 Fns |
| :--- | :---: | :--- | :---: |
| `Crypto/Mem` | M6 | `crypto/mem.cc`, `crypto/internal.h` | `6` |
| `Crypto/Bytestring/Cbs` | M6 | `crypto/bytestring/cbs.cc` | `8` |
| `Crypto/Bytestring/Cbb` | M6 | `crypto/bytestring/cbb.cc` | `14` |
| `Crypto/Fipsmodule/Digest/Digests` | M6 | `crypto/fipsmodule/{digest/digests,sha/sha256,sha/sha512}.cc.inc` | `8` |
| `Crypto/Fipsmodule/Cipher/EAes` | M6 | `crypto/fipsmodule/cipher/e_aes.cc.inc` | `11` |
| `Crypto/Cipher/EChaCha20Poly1305` | M6 | `crypto/cipher/e_chacha20poly1305.cc` | `4` |
| `Crypto/Bio/BioMem` | M6 | `crypto/bio/bio_mem.cc` | `11` |
| `Crypto/Curve25519/Curve25519` | M6 | `crypto/curve25519/curve25519.cc`, `crypto/internal.h` | `5` |
| `Crypto/X509/X509` | M6 | `crypto/x509/{x_x509,v3_bcons,v3_purp,x_name,x509_cmp,x_all,x509_vfy}.cc`, `crypto/asn1/a_time.cc` | `17` |
| `Crypto/Fipsmodule/Ecdsa/Ecdsa` | M7 | `crypto/fipsmodule/{ecdsa/ecdsa,ec/p256-nistz,ec/scalar,ec/oct,bn/montgomery,bn/bytes,bn/generic,bn/cmp,bn/div,sha/sha256,hmac/hmac}.cc.inc`, `crypto/{ecdsa/ecdsa_asn1,bn/bn_asn1,x509/algorithm,evp/p_ec}.cc`, `ssl/tls13_both.cc` | `30` |
| `Crypto/Fipsmodule/Keccak/Keccak` | M7 | `crypto/fipsmodule/keccak/keccak.cc.inc` | `12` |
| `Crypto/Fipsmodule/MlKem/MlKem` | M7 | `crypto/fipsmodule/mlkem/mlkem.cc.inc`, `ssl/ssl_key_share.cc`, `crypto/{mem.cc,internal.h}` | `38` |
| `Crypto/Fipsmodule/Rsa/RsaPss` | M7 | `crypto/fipsmodule/{rsa/{rsa_impl,padding},bn/{montgomery,montgomery_inv,cmp,add,exponentiation,bytes},digest/{digests,digest},sha/sha512}.cc.inc`, `crypto/{rsa/rsa_asn1,bytestring/cbs}.cc`, `pki/verify_signed_data.cc`, `ssl/{ssl_privkey,tls13_both}.cc` | `29` |
| `Crypto/X509/WebPki` | M7 | `pki/{parse_certificate,verify_certificate_chain,verify_name_match,general_names,extended_key_usage,signature_algorithm,verify_signed_data}.cc`, `crypto/x509/{x_x509,x_name,v3_purp,v3_utl,x509_cmp,x509_lu}.cc`, `crypto/asn1/{a_time,posix_time}.cc`, `crypto/bytestring/cbs.cc`, `ssl/{ssl_cert,extensions,handshake_server}.cc` | `46` |
| `Ssl/SslTranscript` | M6 | `ssl/ssl_transcript.cc` | `5` |
| `Ssl/SslAeadCtx` | M6 | `ssl/ssl_aead_ctx.cc`, `crypto/internal.h` | `5` |
| `Ssl/TlsRecord` | M6 | `ssl/tls_record.cc` | `3` |
| `Ssl/Tls13Enc` | M6 | `ssl/tls13_enc.cc`, `ssl/handshake.cc` | `16` |
| `Ssl/SslX509` | M6 | `ssl/ssl_x509.cc`, `ssl/handshake.cc` | `9` |
| `Ssl/Tls13Both` | M6 | `ssl/tls13_both.cc`, `ssl/s3_pkt.cc`, `ssl/tls_record.cc` | `12` |
| `Ssl/Tls13Client` | M6 | `ssl/tls13_client.cc`, `ssl/handshake_client.cc`, `ssl/extensions.cc`, `ssl/ssl_cipher.cc` | `34` |
| `Ssl/Handshake` | M6 | `ssl/handshake.cc`, `ssl/tls13_client.cc` | `4` |
| `Ssl/HandshakeClient` | M6 | `ssl/handshake_client.cc`, `ssl/tls13_client.cc`, `ssl/tls13_both.cc`, `ssl/tls_record.cc` | `12` |
| `Ssl/Tls13Server` | M6 | `ssl/tls13_server.cc`, `ssl/handshake_server.cc`, `ssl/extensions.cc`, `ssl/tls_record.cc` | `34` |
| `Ssl/TlsRecordM7b` | M7 | `ssl/tls_record.cc` (zero-16KB-stack in-place seal/open + explicit `*out_len_cap`) | `2` |
| `Ssl/BioSsl` | M7 | `ssl/bio_ssl.cc` (`BIO_f_ssl` filter + `.data.rel.ro` `BIO_METHOD` vtable) | `7` |
| `Ssl/SslLib` | M7 | `ssl/{ssl_lib,ssl_buffer,tls_record,tls13_both,tls13_server,ssl_x509}.cc`, `crypto/bio/{bio,bio_mem}.cc`, `crypto/rand/rand.cc`, `crypto/bytestring/cbs.cc` | `49` |
| `Ssl/Tls13PskMtls` | M7 | `ssl/{tls13_enc,ssl_session,extensions,tls13_server,tls13_client,tls13_both}.cc`, `crypto/bytestring/{cbs,cbb}.cc` | `30` |
| `Ssl/Tls13M7Adapters` | M7-PR3 | Unified M7 closed-module adapter glue (`Src/FullM7.lean`) | `8` |

## 3. Standards & Transport Reading Guide (RFC 8446 / RFC 5280 / FIPS 203 / RFC 8017)

Every external wire format and cryptographic specification lives in pure `[P-Ref]` files (`0`
theorems, `0` compiler internals) so an engineer familiar with the RFCs/FIPS standards can audit
what is proved directly against the standards before reading any IR proofs:

1. **TLS 1.3 Wire Format, Encrypted Records, & Streaming (RFC 8446):**
   - [`Ref/Rfc8446.lean`](Ref/Rfc8446.lean) (`914` LOC): vector framing (`vecU8`/`vecU16`/`vecU24`,
     §3.4), `TLSPlaintext` stream splitting (§5.1), `TLSInnerPlaintext` reverse zero-unpadding
     (§5.2, §5.4), compatibility `ChangeCipherSpec` (Appendix D.4), `RfcAlert` (§6), and all core
     handshake/post-handshake messages (`ClientHello`, `ServerHello`, `HelloRetryRequest`,
     `EncryptedExtensions`, `Certificate`, `CertificateVerify`, `Finished`, `KeyUpdate`).
   - [`Spec/Ref/Rfc8446Record.lean`](Spec/Ref/Rfc8446Record.lean) (`261` LOC): per-record nonce
     `iv XOR (0^4 || be64(seq))`, AAD `[0x17, 0x03, 0x03] || u16(ctLen)` (§5.2–§5.3),
     `TLSCiphertext.{sealRaw,seal,open,openWire}`, and full named records/flights.
   - [`Proofs/Ref/Rfc8446.lean`](Proofs/Ref/Rfc8446.lean) (`34` `public theorem`s): codec
     roundtrips, symbolic `TLSCiphertext.open_seal_roundtrip`, stream byte conservation, pure-spec
     bridges, and RFC 8446 / RFC 8448 concrete wire vectors.
   - [`Proofs/Transport.lean`](Proofs/Transport.lean) (`18` `public theorem`s): connects the RFC
     8446 wire specs directly to M6 C++0 WP proofs across `ClientHello` (CH1 `0x0301` / CH2
     `0x0303`), `ServerHello`/HRR, CCS, AEAD record seal/open, streaming `feed_bytes`, and
     `BIO_MEM`.
2. **BIO-Driven `SSL_*` Channel, Two-Stage Shutdown, & CSPRNG (RFC 8446 §6.1):**
   - [`Ref/BioSsl.lean`](Ref/BioSsl.lean) (`479` LOC) &
     [`Proofs/Ref/BioSsl.lean`](Proofs/Ref/BioSsl.lean) (`24` `public theorem`s): byte-stream
     conservation across arbitrary `WANT_READ`/`WANT_WRITE` pauses (`virtualRx`/`virtualTx`),
     non-consuming `SSL_peek` vs. exact-prefix `SSL_read`, `max_send_fragment` `SSL_write`
     chunking into `rfc8446AppDataRecord`s, two-stage `SSL_shutdown` (`0` then `1`), `SSL_get_error`
     classification, and mandatory fail-closed CSPRNG safety (`csprngDrawOk_fail_closed`,
     `csprngServerRandomOk_safe`).
3. **PSK / `NewSessionTicket` Resumption & Mutual TLS (RFC 8446 §4.2.9, §4.2.11, §4.3.2, §4.4.3, §4.6.1; RFC 8448 §3–§4):**
   - [`Ref/PskMtls.lean`](Ref/PskMtls.lean) (`535` LOC) &
     [`Proofs/Ref/PskMtls.lean`](Proofs/Ref/PskMtls.lean) (`30` `public theorem`s): wire roundtrips
     for `NewSessionTicket`, `psk_key_exchange_modes` (`0x002d`), `pre_shared_key` (`0x0029`,
     enforcing strict last-extension placement), and `CertificateRequest`; client vs. server
     `CertificateVerify` domain separation; PSK binder key schedule; and kernel-verified RFC 8448
     §3/§4 KATs (`by decide`, `#assert_std3`).
4. **WebPKI X.509 v3, Canonical DN, SAN/EKU, & Wall-Clock UTC (RFC 5280, RFC 6125, RFC 4291):**
   - [`Ref/WebPki.lean`](Ref/WebPki.lean) (`1,267` LOC),
     [`Proofs/Ref/WebPki.lean`](Proofs/Ref/WebPki.lean) (`35` `public theorem`s), &
     [`Proofs/Ref/WebPkiTime.lean`](Proofs/Ref/WebPkiTime.lean) (`5` `public theorem`s): canonical
     `0x83` 24-bit DER TLV, zero unvalidated critical extension whitelist (critical SAN/EKU parsed
     and enforced), unbounded duplicate extension OID rejection, streaming RFC 5280 §7.1 canonical
     DN equivalence and multi-ATV RDN bijection matching, RFC 6125 leftmost-label DNS wildcard +
     strict IPv4/IPv6 matching, division-free POSIX-to-Gregorian UTC bijection over
     `[-62167219200, 253402300799]`, multi-root trust anchors, RFC 5280 §6.1.4(l)–(m)
     `max_path_length`, and mixed Ed25519 + ECDSA-P256 chain KATs.
5. **ECDSA-P256 & RFC 6979 (SEC 1, RFC 5480/5758, RFC 6979, RFC 8446 `0x0403`):**
   - [`Ref/EcdsaP256.lean`](Ref/EcdsaP256.lean) (`644` LOC),
     [`Proofs/Ref/EcdsaP256Math.lean`](Proofs/Ref/EcdsaP256Math.lean) (`51` `public theorem`s), &
     [`Proofs/Ref/EcdsaP256.lean`](Proofs/Ref/EcdsaP256.lean) (`26` `public theorem`s): 4-limb CIOS
     mod-`n256` arithmetic, Brian Smith addition-chain inversion, inversion-free
     `ecdsaCmpXCoordMont_iff`, canonical DER `ECDSA_SIG` bijection, sign/verify soundness, and RFC
     6979 KATs.
6. **FIPS 202 Keccak/SHA-3, FIPS 203 ML-KEM-768, & RFC 10024 `X25519MLKEM768` (`0x11EC`):**
   - [`Ref/MlKem768.lean`](Ref/MlKem768.lean) (`686` LOC) &
     [`Proofs/Ref/MlKem768.lean`](Proofs/Ref/MlKem768.lean) (`44` `public theorem`s): in-place
     `Keccak-f[1600]` equivalence, Barrett reduction and compression (`d ∈ {1, 4, 10}`),
     `ntt_invNtt_roundtrip` and `multiplyNTTs` algebra, FO implicit rejection `J(z || c)`, exact
     RFC 10024 `X25519MLKEM768` (`1216` B / `1120` B / `64` B) wire concatenation order, and
     kernel-verified FIPS 202 + BoringSSL `fips_known_values.inc` ML-KEM-768 self-test KATs.
7. **RFC 8017 RSA-PSS Verify & X.509 RSA SPKI (`0x0804`/`0x0805`/`0x0806`):**
   - [`Ref/RsaPss.lean`](Ref/RsaPss.lean) (`580` LOC) &
     [`Proofs/Ref/RsaPss.lean`](Proofs/Ref/RsaPss.lean) (`24` `public theorem`s): parametric
     multi-limb 64-bit CIOS Montgomery multiplication (`2048`/`3072`/`4096`-bit), 5-step
     Newton-Hensel `n0`, modular exponentiation (`e = 65537` + general odd `3 ≤ e < 2^32`), MGF1 +
     EMSA-PSS encode/verify roundtrip (`sLen == hLen`), strict DER `RSAPublicKey`/SPKI parsing, and
     real Wycheproof 2048-bit RSA-PSS SHA-256 KATs.
8. **Unified M7 Transport Composition ([`Proofs/TransportM7.lean`](Proofs/TransportM7.lean)):**
   - `381` LOC, `7` `public theorem`s (`<= std3`):
     composes the M7 record, BIO/`SSL_*`, PSK/mTLS, WebPKI, ECDSA-P256, RSA-PSS, P-384, and
     `X25519MLKEM768` reference specifications with the C++0 WP proofs.

## 4. Verified 99.5% Record-Layer Stack-Frame Reduction (`M7B-STACK-1`)

M6's `Src/Ssl/TlsRecord.lean` allocated 16 KB local scratch buffers (`inner_buf[16385]` /
`inner_buf[16688]`) inside each record call. M7's [`Src/Ssl/TlsRecordM7b.lean`](Src/Ssl/TlsRecordM7b.lean)
eliminates both arrays by staging `TLSInnerPlaintext` directly at `out_rec + 5` (reusing the proved
Case-4 exact in-place `EVP_AEAD::sealv` contract) and decrypting directly into `out_pt` (Case 3
disjoint or Case 4 `out_pt == rec + 5`) with branchless reverse unpadding, error zeroization, and
trailing-padding scrub.

Kernel theorem `bssl_tls_record_m7b_stack_verified` (`by decide`,
[`Proofs/Ssl/TlsRecordM7b/Basic.lean`](Proofs/Ssl/TlsRecordM7b/Basic.lean#L145-L154)) proves the
exact **per-function QBE `stackalloc`** reduction (excluding AEAD callees; total call-chain stack
with AES-256-GCM drops from `~18.6` KB to `< 2` KB):

| Function | Wave | Raw `stackalloc` | 16B-Aligned `stackalloc` | Per-Fn Reduction |
| :--- | :---: | :---: | :---: | :---: |
| `bssl_tls_seal_record` | M6 | `16,442` B | `16,480` B | baseline |
| `bssl_tls_seal_record_m7b` | M7 | **`57` B** | **`80` B** (`<= 160` B) | **`99.5%`** |
| `bssl_tls_open_record` | M6 | `16,740` B | `16,752` B | baseline |
| `bssl_tls_open_record_m7b` | M7 | **`57` B** | **`80` B** (`<= 160` B) | **`99.5%`** |

## 5. What Is Verified — and What Is Not Lifted to Machine-Code `byteSemRoRel`

- **QBE / C++0 IR Functional WP (`Func.wpRoInd`, `<= std3`, `0` `sorry`):**
  - All `183` CryptoBase functions (`9` modules, incl. `FiatCrypto/P384Ecc`) and all `461` C++0
    functions on disk (`218` M6 + `243` M7; `461` with PR3 adapters) carry
    compositional `Func.wpRoInd` / `ModuleOk` proofs linked into `bsslTls13FullMod` (M6) and
    `bsslTls13FullM7Mod` (M7).
- **Constant-Time & Hardware DOIT Safety:**
  - **Static DOIT (`fnIsDoitSafe = true`, zero variable-time division or floating-point):** Proved
    for all `378` M6 functions (`Proofs/Ct.lean`), all `23` `P384Ecc` functions, and all `243` M7
    C++0 functions (`Ecdsa`, `Keccak`, `MlKem`, `RsaPss`, `WebPki`, `TlsRecordM7b`, `BioSsl`,
    `SslLib`, `Tls13PskMtls`).
  - **Semantic Trace Noninterference (`ObsSem.ct` / `Func.IsCTRo` / `Func.IsSmoothCTAlloc`):**
    Proved across all `9` CryptoBase modules (including closed `p384BsslMod_ct_ok`), M6 core /
    record / method / fail-closed / Ed25519 / multi-`stackalloc` HKDF helpers (`Proofs/Ct.lean`),
    M7 ECDSA-P256 limb primitives and 16-`stackalloc` signing (`Proofs/Crypto/Fipsmodule/Ecdsa/Ct.lean`),
    `Keccak-f[1600]` (`bssl_keccak_f1600_ct` and step functions), and ML-KEM-768 constant-time
    mask/reduction/NTT/compress primitives.
- **Dual-Arch Machine-Code Realization (`byteSemRoRel`, x86-64 & AArch64):**
  - **What IS lifted to machine-code `byteSemRoRel`:**
    - M6 `bsslTls13NativeMod` lowers across `25` x86-64 shards (`X64S0..X64S17`) and `25` AArch64
      shards (`Arm64S0..Arm64S17`) with real `.data.rel.ro` relocations (`R_X86_64_64` /
      `R_AARCH64_ABS64`, `0` call-table workarounds, `0` excluded functions in `bsslStratEnv`).
      Closed `byteSemRoRel` ELF64 contracts are proved in `BoringSslM3Fid{X64,Arm64}Test` for
      `bssl_ct_memeq`, `bssl_memzero_u8`, `bssl_ct_zero_mask`, `rec_build_nonce`, `ks_valid_cipher`,
      `bssl_hs_hkdf_extract` (SHA-256), `bssl_tls_{seal,open}_record` error paths,
      `bssl_native_expect_flight{,_ind,_fnaddr}`, and `bssl_native_hs_probe`.
    - [`FiatCrypto/P384Ecc/Cert.lean`](../FiatCrypto/P384Ecc/Cert.lean) proves arch-free
      `DualArchP384EccCert` (cross-arch x86-64/AArch64 `byteSem` determinism and exact agreement)
      for the `13`-function `p384EccMod` core.
    - PR3 M7 native realization additions: `Dual-arch ELF64 lowering (`lib{crypto,ssl}_verified_{x64,arm64}.a`, `644` fns, `0` hw-div, `53` relro relocs) and `test_m7_native` (`227/227` native x86-64 checks under ASan+UBSan); closed `byteSemRoRel` machine-code proofs currently cover the M6 `BoringSslM3Fid{X64,Arm64}Test` contracts (M7 `FullM7` functions are proved at QBE/C++0 IR `Func.wpRoInd`)`.
  - **What is NOT lifted to machine-code `byteSemRoRel`:**
    - Positive-path record seal/open (both M6 `TlsRecord` and M7 `TlsRecordM7b`), streaming
      `feed_bytes`, BIO-driven `SSL_*` lifecycle, WebPKI X.509 chain verification, PSK/mTLS
      handshakes, ECDSA-P256 / RSA-PSS / ML-KEM-768 end-to-end routines, and a single monolithic
      multi-flight client/server TLS 1.3 handshake are proved at the QBE/C++0 IR level
      (`Func.wpRoInd`), not yet lifted end-to-end into closed machine-code `byteSemRoRel` theorems.
      Native execution of those paths is additionally tested via 4-way differential parity
      (`BoringSslM3FidTest`), dual-arch archive compilation, and strict ASan upstream BoGo.

## 6. Explicit Scope & Active Deviations

All active deviations are tracked `1:1` in
[`docs/boringssl_deviation_ledger.md`](../../../../docs/boringssl_deviation_ledger.md). All six M6
spec-audit follow-up items (`M7A-X509-1`, `M7A-X509-2`, `M7B-CAP-1`, `M7B-CAP-2`, `M7B-CAP-3`, and
`M7B-STACK-1`) are now closed and retired in Section 5 of the ledger.

- **Supported Subset (M6 + M7):**
  - **TLS 1.3 (`0x0304`):** Client/server handshakes, `HelloRetryRequest` + cookie, SNI/ALPN,
    streaming handshake fragment reassembly, AEAD record protection (incl. `57` B raw / `80` B
    16B-aligned per-function `stackalloc` in `TlsRecordM7b`), post-handshake `KeyUpdate`, two-stage
    `SSL_shutdown`, BIO-driven `SSL_*` & `BIO_f_ssl`, PSK / `NewSessionTicket` resumption + binders,
    and mutual TLS (`CertificateRequest` / client `Certificate` / client `CertificateVerify`).
  - **Cipher Suites & Hashes:** `TLS_AES_128_GCM_SHA256`, `TLS_AES_256_GCM_SHA384`,
    `TLS_CHACHA20_POLY1305_SHA256`, SHA-256/384/512, and FIPS 202 Keccak/SHA3-256/384/512/SHAKE128/256.
  - **Key Exchange:** `X25519` (`0x001d`), `SECP256R1` (`0x0017`), `SECP384R1` (`0x0018`,
    `FiatCrypto/P384Ecc`), and post-quantum hybrid `X25519MLKEM768` (`0x11EC`, FIPS 203 ML-KEM-768).
  - **Signatures & WebPKI X.509 v3:** `Ed25519` (`0x0807`), `ECDSA-P256` (`0x0403` sign/verify +
    canonical DER), `RSA-PSS` verify (`0x0804`/`0x0805`/`0x0806`, `2048`/`3072`/`4096`-bit + DER
    SPKI), and full WebPKI X.509 v3 verification (`WebPki.lean`: `0x83` DER TLV, critical SAN/EKU
    enforcement, streaming RFC 5280 §7.1 canonical DN & multi-ATV RDN matching, RFC 6125 DNS
    wildcard + IPv4/IPv6, division-free UTC wall-clock validity, multi-root trust anchors, mixed
    Ed25519+ECDSA-P256 chains).
- **Active Residual Deviations (Fail Closed Unless Noted):**
  - `BSSL-DEV-006`: 0-RTT early data, ECH, ALPS, and delegated credentials remain out of scope; M6
    single-record helpers and `bogo_config.json` skips retain tags until BoGo wires M7 PSK/mTLS.
  - `BSSL-DEV-007`: Legacy TLS `<= 1.2` (`SSL 3.0`–`TLS 1.2`, renegotiation), DTLS, QUIC, PAKE,
    ECDSA-P384, and RSA-PSS signing remain out of scope.
  - `BSSL-DEV-008`: Legacy M6 `Src/Crypto/X509/X509.lean` remains in `Src/Full.lean` (superseded by
    M7 `Src/Crypto/X509/WebPki.lean`); OCSP/CRL revocation, `NameConstraints`, and policy trees are
    out of scope (unknown critical extensions fail closed).
  - `BSSL-DEV-009` & `C0PP-GAP-003`: Zero-heap fixed-arena design (`can_resize = 0`, fixed C structs
    replacing `bssl::Span`/`UniquePtr`; permanent embedded-friendly invariant).
  - `BSSL-DEV-011`: M7 `Src/Ssl/SslLib.lean` adds the mandatory fail-closed `bssl_rand_fn` CSPRNG
    callback for `SSL_*` sessions, while low-level primitives (`bssl_ecdsa_sign_p256_sha256` at
    `Ecdsa.lean:770`) and M6 `SSL_HANDSHAKE` (`Handshake.lean:96`, `Tls13Server.lean`) keep
    caller-supplied deterministic/hedged entropy hooks.

## 7. How to Build, Package Archives, & Verify

```bash
# 1. Upstream ABI, provenance/ledger, Kissat per-fn layout, & purity firewall gates
python3 test/boringssl/check_upstream_abi.py --strict-no-tracked-gaps
python3 scripts/check_boringssl_fidelity.py --verify-upstream
python3 scripts/c0_layout.py audit --scope BoringSsl
python3 scripts/check_firewall.py --require-isa --data-proof --purity-ref --purity-spec --modsys

# 2. Build M6 + M7 closed modules, P-384 CryptoBase, FrameCalc WP, Transport, & CT proof suites
bash scripts/build_bounded.sh --stop-beam -j 4 -m 24G -t 600 -- --wfail \
  LeanQbe.T.Examples.FiatCrypto.P384Ecc.BoringSslProofs \
  LeanQbe.T.Examples.FiatCrypto.P384Ecc.BoringSslCtProofs \
  LeanQbe.T.Examples.FiatCrypto.P384Ecc.Cert \
  LeanQbe.T.Examples.BoringSsl.Src.Full \
  LeanQbe.T.Examples.BoringSsl.Proofs.Full \
  LeanQbe.T.Examples.BoringSsl.Proofs.Transport \
  LeanQbe.T.Examples.BoringSsl.Proofs.Ct \
  LeanQbe.T.Examples.BoringSsl.Src.FullM7 \
  LeanQbe.T.Examples.BoringSsl.Proofs.FullM7 \
  LeanQbe.T.Examples.BoringSsl.Proofs.TransportM7

# 3. Build dual-arch native realization certificates & differential/ELF64 tests
bash scripts/build_bounded.sh --stop-beam -j 4 -m 24G -t 600 -- --wfail \
  LeanQbe.T.Examples.BoringSsl.Cert \
  LeanQbe.T.Examples.BoringSsl.CertNative \
  LeanQbe.T.Examples.BoringSsl.CertProtocol
bash scripts/build_bounded.sh --stop-beam -j 2 -m 32G -t 1200 -- --wfail \
  LeanQbeTest.T.BoringSslM3FidTest \
  LeanQbeTest.T.BoringSslM3FidX64Test \
  LeanQbeTest.T.BoringSslM3FidArm64Test

# 4. Emit verified native objects / dual-arch libcrypto_verified.a & libssl_verified.a
# M6 single X64 ELF64 object (used by run_bogo.py):
lake env lean --run test/boringssl/emit_bssl_x64.lean bssl_qbe_x64.o
# M7 dual-arch (x86_64 & aarch64) static archives:
# python3 test/boringssl/build_verified_archives.py --out-dir /tmp/bssl_archives --emit-full

# 5. Run strict ASan upstream BoringSSL BoGo (ssl/test/runner) against LeanQbe-compiled X64 ELF64
python3 test/boringssl/run_bogo.py --test='*TLS13*' --strict-alerts --asan
python3 test/boringssl/run_bogo.py --test='*Ed25519*' --strict-alerts --asan
# python3 test/boringssl/run_bogo.py --test='*TLS13*' --strict-alerts --asan --ssl-archive /tmp/bssl_archives/libssl_verified_x64.a --crypto-archive /tmp/bssl_archives/libcrypto_verified_x64.a
```

### Dynamic BoGo Snapshots (`--strict-alerts --asan`)

- **M6 Post-Audit Baseline (`bsslTls13FullMod`, `188,728` B X64 ELF64, `0` ASan/UBSan/LSan hits):**
  - `*TLS13*`: `31` PASS (`912` skipped, `169` failed).
  - `*Ed25519*`: `5` PASS (`19` skipped, `16` failed, incl. `VerifyPreferences-Ed25519`).
- **M7 Wave 3 PR3 (`bsslTls13FullM7Mod`, `x86-64: `libcrypto_verified_x64.a` (`224,744` B, `416` fns, `0` undef, `37,176` insns, `0` hw-div) + `libssl_verified_x64.a` (`111,812` B, `228` fns, `0` external, `17,117` insns, `0` hw-div) / monolithic `bssl_full_x64.o` (`318,240` B, `644` fns, `53` `R_X86_64_64` relocs); AArch64: `libcrypto_verified_arm64.a` (`197,186` B, `416` fns, `0` undef, `30,230` insns, `0` hw-div) + `libssl_verified_arm64.a` (`111,318` B, `228` fns, `0` external, `16,460` insns, `0` hw-div) / monolithic `bssl_full_arm64.o` (`290,128` B, `644` fns, `53` `R_AARCH64_ABS64` relocs)`):**
  - ``*TLS13*`: `31` PASS (`912` skipped, `169` failed) and `*Ed25519*`: `5` PASS (`19` skipped, `16` failed) under `--strict-alerts --asan` via BIO-driven `bogo_shim.cc` + `lib{ssl,crypto}_verified_x64.a` (`0` ASan/UBSan/LSan hits), plus `test/boringssl/test_m7_native.cc`: `7/7` native x86-64 M7 tracks PASS (`227/227` checks, `0` ASan/UBSan/LSan hits)`
