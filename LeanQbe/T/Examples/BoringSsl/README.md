# Verified BoringSSL TLS 1.3 & Libcrypto Subset (`LeanQbe.T.Examples.BoringSsl`)

This directory contains a C++0 (`cpp0_rodata!`) port of a TLS 1.3 and `libcrypto` subset of
BoringSSL, together with pure Lean specifications, modular FrameCalc V2.9 weakest-precondition and
constant-time proofs (`<= std3`, `0` `sorry`), and dual-architecture (x86-64 and AArch64) native
realization infrastructure.

## 1. Overview & Pinned Upstream Revision

- **Pinned Upstream BoringSSL Revision:**
  - Repository: `rpc://boringssl.googlesource.com/boringssl` (`//third_party/openssl/boringssl/src/`)
  - Commit: `22d599422c6e4274dd252b4cfebfbe98b529cef2` (`closest_version: 0.20261208.0`, snapshot
    `2026-12-09`)
- **Provenance & Ledger Sync:** Every C++0 function carries an explicit `// UPSTREAM:` provenance
  annotation verified by
  [`scripts/check_boringssl_fidelity.py`](../../../../scripts/check_boringssl_fidelity.py) (`218`
  C++0 functions, `100%` provenance, 1:1 reconciled with
  [`docs/boringssl_deviation_ledger.md`](../../../../docs/boringssl_deviation_ledger.md)).
- **Live Compile-Time ABI Parity:**
  [`test/boringssl/check_upstream_abi.py`](../../../../test/boringssl/check_upstream_abi.py)
  compiles `bssl_tls13.hpp` against the pinned upstream BoringSSL headers with `clang++ -std=c++20`
  `static_assert`s (`0` tracked ABI gaps across `CBS`, `CBB`, `SHA256_CTX`, `SHA512_CTX`,
  `EVP_AEAD_CTX`, `EVP_MD_CTX`, `CRYPTO_IVEC`, `CRYPTO_IOVEC`, RFC 8446 alerts, BIO controls, and
  TLS 1.3 group/signature constants).
- **Closed Module Size:** [`FullMod.lean`](FullMod.lean) links `160` verified cryptographic base
  functions (`8` primitive modules) with `218` C++0 functions into a single closed `378`-function
  module (`bsslTls13FullMod`, `0` externs, `0` exits, `0` call-table workarounds, real 8-byte
  `.data.rel.ro` function pointers).

## 2. Module Layout

### C++0 Implementation & Specification

| File | Role | Size / Scope |
| :--- | :--- | :--- |
| [`Types.lean`](Types.lean) | Shared `bssl_tls13.hpp` structs & constants (`CBS`, `CBB`, `EVP_MD`/`EVP_AEAD`, `SSL_TRANSCRIPT`, `SSL_AEAD_CTX`, `SSL_HANDSHAKE` `2752` B, `SSL_SERVER_CTX`) | Header + `static_assert` layout theorems |
| [`LibCrypto.lean`](LibCrypto.lean) | CT memory/endian helpers, `CBS`/`CBB` (incl. child framing), streaming `SHA-256`/`SHA-384`, `EVP_MD`/`EVP_AEAD` `.data.rel.ro` vtables, `BIO_MEM`, `HKDF-Expand-Label`, `SSL_TRANSCRIPT` | `68` C++0 fns |
| [`Record.lean`](Record.lean) | `SSL_AEAD_CTX` init/cleanup, nonce derivation, TLS 1.3 record seal/open with branchless reverse unpadding and fail-closed plaintext wipe | `8` C++0 fns |
| [`KeySchedule.lean`](KeySchedule.lean) | HKDF extract/derive-secret/expand-empty, TLS 1.3 key schedule derivation, `KeyUpdate` traffic rotation, `Finished` MAC, atomic `bssl_tls13_fail_closed` wipe | `15` C++0 fns |
| [`Asymmetric.lean`](Asymmetric.lean) | RFC 8032 Ed25519 sign/verify, strict canonical ASN.1 DER TLV parser, X.509 v3 Ed25519 certificate & chain verification | `22` C++0 fns |
| [`Handshake.lean`](Handshake.lean) | TLS 1.3 client state machine (`SH`/`HRR`/`EE`/`CR`/`Cert`/`CV`/`Fin`), `SSL_PROTOCOL_METHOD` & `SSL_X509_METHOD` `.data.rel.ro` vtables | `49` C++0 fns |
| [`WireTransport.lean`](WireTransport.lean) | RFC 8446 client wire CH/record-loop/fragment reassembly/app-data/`KeyUpdate`/`close_notify` codec | `22` C++0 fns |
| [`ServerHandshake.lean`](ServerHandshake.lean) | TLS 1.3 server `ClientHello` parser, HRR/cookie, server flight emission, server FSM & `SSL_PROTOCOL_METHOD` vtable | `34` C++0 fns |
| [`FullMod.lean`](FullMod.lean) | Closed `378`-function `bsslTls13FullMod` (`160` crypto base + `218` C++0), `allNamesNodup`, `rodataWf`, `no_callTables`, `uses_callInd`, `has_relocs`, `roOk`, `c0pp_wf`, `c0pp_callsOk` | Closed module assembly |
| [`Spec.lean`](Spec.lean) | Pure Lean 4 specifications & algebraic/security lemmas (`CBS`/`CBB`, transcript/HRR, record unpad/seal/open, key schedule, dead-state absorption, HRR cipher lock, DER/X.509) | Pure reference spec |

### Modular FrameCalc Proof Suite (`Proofs/`) & Facades

All `20` modular proof files under [`Proofs/`](Proofs/) (`40,188` LOC total, `500` exported
`public theorem`s / `1,212` total theorems, all `<= std3` via `#assert_std3`, `0` `sorry`, `0`
C191 legacy-ratchet hits, every file `< 2,500` LOC):

| File | Verified Scope (`<= std3`, `0` `sorry`, `set_option framecalc.check true`) |
| :--- | :--- |
| [`Proofs/Base.lean`](Proofs/Base.lean) | Lifts all `8` CryptoBase modules (`160` fns) into `wpRoInd` and `ObsSem.ct`, proves `bsslTls13FullMod_calls_ro_wf_ok`, FrameCalc memory predicates, and `bssl_spec_all_std3` |
| [`Proofs/LibCrypto.lean`](Proofs/LibCrypto.lean) | `Func.wpRoInd` + `Func.IsCTRo` for `bssl_memcpy_u8`, `bssl_memzero_u8`, `bssl_ct_memeq`, `bssl_ct_zero_mask`, endian stores, `CBS`/`CBB` core & child-framing operations |
| [`Proofs/LibCryptoEvp.lean`](Proofs/LibCryptoEvp.lean) | `.data.rel.ro` `EVP_MD`/`EVP_AEAD`/`BIO_METHOD` getters, SHA-256/SHA-384/AEAD wrappers, `BIO_MEM`, `HKDF-Expand-Label` reject path, `SSL_TRANSCRIPT` init/update/get_hash |
| [`Proofs/HkdfTranscript.lean`](Proofs/HkdfTranscript.lean) | Positive RFC 8446 §7.1 `bssl_tls13_hkdf_expand_label_wp` up to `255 * hlen` (`Tls13.hkdfExpandLabel`), idempotent `bssl_transcript_init_hash_wp`, and `bssl_transcript_update_for_hrr_wp` (`Spec.BufferedTranscript.updateForHrr`) |
| [`Proofs/Record.lean`](Proofs/Record.lean) | `SSL_AEAD_CTX` init/cleanup, `rec_buffers_alias`, nonce derivation WP + CT (`IsSmoothCTAlloc`), `bssl_tls_seal_record` and `bssl_tls_seal_record_cap` (`Spec.tlsRecordSealBssl`) |
| [`Proofs/RecordOpen.lean`](Proofs/RecordOpen.lean) | Bitwise reverse-unpadding equivalence (`Spec.tls13UnpadScanBssl` / `Tls13.tls13UnpadInnerPlaintext`), `bsslOpenOutcome` bridges, and post-AEAD WP helpers |
| [`Proofs/RecordOpenCt.lean`](Proofs/RecordOpenCt.lean) | Headline `bssl_tls_open_record_wp` refining `Spec.tlsRecordOpenBssl{,Wire}`, reverse-unpad `IsCTRo` & `IsSmoothCT` noninterference, concrete witnesses |
| [`Proofs/KeySchedule.lean`](Proofs/KeySchedule.lean) | Cipher validation, HKDF extract/derive-secret/expand-empty, `init`/`advance` key schedule (`Spec.ksInit`/`Spec.ksAdvance`), `set_traffic_key` / `set_{read,write}_state` |
| [`Proofs/KeyScheduleOps.lean`](Proofs/KeyScheduleOps.lean) | Handshake/application/resumption secret derivation, `KeyUpdate` rotation cap (`<= 32` inbound), `Finished` MAC, `bssl_tls13_fail_closed` atomic 19-buffer secret zeroization |
| [`Proofs/Asymmetric.lean`](Proofs/Asymmetric.lean) | RFC 8032 Ed25519 scalar canonicality (`S < L`), 3-part SHA-512, Ed25519 verify & deterministic sign with 10-buffer stack zeroization, fail-closed null-CA X.509 rejection |
| [`Proofs/AsymmetricDer.lean`](Proofs/AsymmetricDer.lean) | Strict canonical ASN.1 DER TLV parser (`bssl_der_get_tlv` refining `Spec.derGetTlv`) and DER AlgorithmIdentifier/INTEGER/BIT STRING/time helpers |
| [`Proofs/AsymmetricX509.lean`](Proofs/AsymmetricX509.lean) | X.509 v3 Ed25519 cert extraction, trusted-CA & `pathLenConstraint` depth verification with signature-failure zeroization, subject/issuer RDN matching |
| [`Proofs/ClientHandshake.lean`](Proofs/ClientHandshake.lean) | `.data.rel.ro` method getters, X.509 callbacks & arbitrary-depth chain verification (`Spec.verifyEd25519CertChain`), `CertificateVerify` sig input, pre-wipe `bssl_tls13_fail_emit`, dead-state absorption, `.callInd` dispatch, client step FSM |
| [`Proofs/ClientHandshakeSteps.lean`](Proofs/ClientHandshakeSteps.lean) | Active client TLS 1.3 transition handlers: `bssl_parse_tls13_sh_raw` (`Spec.ParsedServerHello`), `hs_sh_handle_hrr`, `hs_step_server_hello` (X25519/P-256), `hs_step_encrypted_ext`, `hs_step_cert`, `hs_step_cert_verify`, `hs_step_server_finished` |
| [`Proofs/WireTransport.lean`](Proofs/WireTransport.lean) | Client wire helpers: `set_sni`/`set_alpn`, `bssl_tls13_process_alert`, `bssl_tls13_close_notify`, flight-boundary excess-data security (`cw_run_hs_msgs_flight_boundary_wp`), `bssl_tls13_build_client_hello_rec` |
| [`Proofs/WireApp.lean`](Proofs/WireApp.lean) | Client record-layer handshake driver (`bssl_tls13_client_recv_record_{dead,ccs,plain,enc}`) and streaming `bssl_tls13_client_feed_bytes` |
| [`Proofs/WireAppRecv.lean`](Proofs/WireAppRecv.lean) | Post-handshake application data, `KeyUpdate`, `NewSessionTicket` server-rejection, and `bssl_tls13_app_recv_record` refining `Spec.tls13PostHandshakeStep` |
| [`Proofs/ServerHandshake.lean`](Proofs/ServerHandshake.lean) | Server `.data.rel.ro` method WP+CT, `bssl_tls13_server_init`, `bssl_parse_tls13_ch_{raw,ctx}` (server-pref cipher, dual X25519/P-256 key share, HRR lock) |
| [`Proofs/ServerFlight.lean`](Proofs/ServerFlight.lean) | `bssl_emit_tls13_sh_rec`, `srv_send_hrr`, `bssl_srv_send_flight`, `srv_fin_verify_and_switch` (post-Finished resumption ordering + ephemeral wipe), `bssl_tls13_server_{fin_,}step` (`Spec.tls13ServerStep`) |
| [`Proofs/Ct.lean`](Proofs/Ct.lean) | Static `fnIsDoitSafe` across all `378` functions, `ObsSem.ct` / `Func.IsCTRo` across core/record/method/fail-closed/Ed25519 helpers, multi-`stackalloc` `Func.IsSmoothCTAlloc` on `bssl_hs_expand_empty`, `bssl_hs_derive_secret`, `bssl_hs_hkdf_extract` |

Thin compatibility facades [`ProofsCore.lean`](ProofsCore.lean),
[`ProofsHandshake.lean`](ProofsHandshake.lean), and [`ProofsServer.lean`](ProofsServer.lean)
re-export the modular suite, retain `bsslTls13FullMod_ok : ModuleOkRoInd ...`, and preserve
compatibility signatures used by `Cert`, `CertNative`, `CertProtocol`, and `BoringSslM3FidTest`.

### Dual-Arch Native Realization & Tests

| File / Directory | Role |
| :--- | :--- |
| [`DirectCtx.lean`](DirectCtx.lean) | Arch-free `DirectCertGen` budget (`8192` B) and target-scoped bound checker |
| [`Cert.lean`](Cert.lean), [`CertNative.lean`](CertNative.lean), [`CertProtocol.lean`](CertProtocol.lean) | Arch-free target-scoped stratified `Env` (`0` excluded functions) and closed `QbeCallSpecRoAt` native ABI contracts (`bssl_ct_memeq`, `bssl_memzero_u8`, `bssl_ct_zero_mask`, `rec_build_nonce`, `ks_valid_cipher`, `bssl_hs_hkdf_extract`, `bssl_tls_{seal,open}_record` error paths, `bssl_native_expect_flight{,_ind,_fnaddr}`, `bssl_native_hs_probe`) |
| [`LeanQbeTest/T/BoringSslStages/`](../../../../LeanQbeTest/T/BoringSslStages/) | Decoupled immutable crypto shards (`S0..S8d`) + TLS 1.3 tail shards (`S9..S17`, `25` x86-64 + `25` AArch64 shards total) with `.data.rel.ro` relocation parity |
| [`LeanQbeTest/T/BoringSslM3FidTest.lean`](../../../../LeanQbeTest/T/BoringSslM3FidTest.lean) | 4-way differential parity (`FlatInterpRo`, `FastInterp.RB64`, `PrintC` ASan+UBSan, `PrintCpp` sparse & native-mem ASan+UBSan), C11/C++17 ABI oracle, `#assert_std3` |
| [`LeanQbeTest/T/BoringSslM3FidX64Test.lean`](../../../../LeanQbeTest/T/BoringSslM3FidX64Test.lean), [`LeanQbeTest/T/BoringSslM3FidArm64Test.lean`](../../../../LeanQbeTest/T/BoringSslM3FidArm64Test.lean) | Closed x86-64 and AArch64 `byteSemRoRel` ELF64 realization tests |

## 3. What Is Verified (WP, CT, & Native Realization)

- **Functional Weakest Preconditions (`Func.wpRoInd`, `<= std3`, `0` `sorry`):**
  - The proofs are **modular, per-function compositional WP specifications** on FrameCalc V2.9
    paired with concrete non-vacuous execution witnesses (`*_nonvacuous`), refining
    [`Spec.lean`](Spec.lean) and `LeanQbe.T.Examples.Crypto.Tls13`.
  - All `8` cryptographic base modules (`160` functions) carry closed `ModuleOk` proofs lifted into
    `wpRoInd` (`bsslCryptoBase_wpRoInd`), and the full `378`-function `bsslTls13FullMod` carries
    kernel-checked `allNamesNodup`, `rodataWf`, `Wf`, `callsOk`, `roOk`, and
    `bsslTls13FullMod_ok : ModuleOkRoInd`.
  - **What is not proved as a single closed theorem yet:** A single monolithic end-to-end theorem
    composing the entire multi-flight client/server TLS 1.3 handshake over arbitrary raw TCP byte
    streams down to native machine bytes is not proved; individual per-function WP contracts and
    native entrypoint certificates (`Cert` / `CertNative`) are proved separately, and full
    wire/handshake parity is additionally exercised dynamically via `BoringSslM3FidTest` and BoGo.
- **Constant-Time & DOIT Safety:**
  - **Static DOIT:** `bsslTls13FullMod_doit` verifies `fnIsDoitSafe fn = true` for all `378`
    functions in `bsslTls13FullMod` (no variable-time instructions such as integer division or
    floating point).
  - **Trace Noninterference (`ObsSem.ct` / `Func.IsCTRo`):** Proved for `bssl_memzero_u8`,
    `bssl_ct_memeq`, `bssl_ct_zero_mask`, `bssl_memcpy_u8`, `bssl_store_u64_be`,
    `bssl_bio_mem_bwrite`, `rec_build_nonce`, `rec_zero_aead_ctx`, `bssl_aead_ctx_cleanup`,
    branchless reverse-unpad scanning (`bssl_unpad_rev_scan_is_ct` / `_smooth_ct`),
    `bssl_tls13_fail_closed`, `asym_load_u64_le`, `bssl_ed25519_scalar_is_canonical`, method
    getters, and `bssl_tls13_expect_flight`, alongside `bsslCryptoBase_ct_wpGenRo` across all `8`
    crypto base modules.
  - **Stack-Allocating CT (`Func.IsSmoothCTAlloc`):** Proved for multi-`stackalloc` HKDF/key
    schedule helpers (`bssl_hs_expand_empty`, `bssl_hs_derive_secret`, `bssl_hs_hkdf_extract`).
- **Dual-Arch Native Realization (`x86-64` & `AArch64`):**
  - Lowers `bsslTls13NativeMod` (`25` x86-64 + `25` AArch64 shards) with real 8-byte
    `.data.rel.ro` function-pointer relocations (`R_X86_64_64` / `R_AARCH64_ABS64`, `0` call-table
    workarounds) to `byteSemRoRel` certificates across `Cert`, `CertNative`, and `CertProtocol`
    (`BoringSslM3FidX64Test`, `BoringSslM3FidArm64Test`).

## 4. Explicit Scope & Known Limitations

All active deviations and gaps are tracked 1:1 in
[`docs/boringssl_deviation_ledger.md`](../../../../docs/boringssl_deviation_ledger.md):

- **Supported:**
  - TLS 1.3 (`0x0304`) client and server handshakes and record protection.
  - Cipher suites: `TLS_AES_128_GCM_SHA256`, `TLS_AES_256_GCM_SHA384`,
    `TLS_CHACHA20_POLY1305_SHA256`.
  - Key exchange groups: `X25519` (`0x001d`) and `SECP256R1` (`0x0017`, via verified
    `FiatCrypto.P256Ecc`).
  - Signatures & certificates: RFC 8032 `Ed25519` (`0x0807`) signing, verification, and X.509 v3
    leaf/CA chain verification (strict canonical DER TLV, TBS inner algOID check, DER time syntax
    and `notBefore <= notAfter`, Name RDN match, `BasicConstraints CA:TRUE` + `pathLenConstraint`,
    `KeyUsage`, critical unknown extension rejection).
  - Protocol features: streaming handshake fragment reassembly, `HelloRetryRequest` + cookie,
    SNI/ALPN negotiation, post-handshake `KeyUpdate` (bounded rotation count), `close_notify`, and
    client empty-`Certificate` response to `CertificateRequest`.
- **Not Supported (Fail Closed):**
  - TLS `<= 1.2`, DTLS, QUIC (`BSSL-DEV-007`).
  - RSA-PSS, ECDSA-P256, P-384, SHA-3, and ML-KEM certificates/signatures/groups (`BSSL-DEV-007`).
  - `NewSessionTicket` / PSK resumption, 0-RTT early data, and server-side client-cert mTLS
    (`BSSL-DEV-006`).
  - Wall-clock X.509 `now` validity check, EKU, and SAN hostname matching (`BSSL-DEV-008`).
  - Dynamic heap allocation inside verified C++0 code (`CBB`/`BIO_MEM`/`SSL_TRANSCRIPT` use
    caller-provided fixed-capacity buffers with `can_resize = 0`, `BSSL-DEV-009`).
  - OS CSPRNG inside verified C++0 code (callers supply `random32` / `ecdh_priv32` entropy buffers,
    `BSSL-DEV-011`).

## 5. How to Build & Verify

```bash
# 1. Upstream ABI & provenance / deviation-ledger gates
python3 test/boringssl/check_upstream_abi.py --strict-no-tracked-gaps
python3 scripts/check_boringssl_fidelity.py --verify-upstream

# 2. Build closed module, all 20 modular FrameCalc proofs, and compatibility facades
bash scripts/build_bounded.sh --stop-beam -j 4 -m 24G -t 600 -- --wfail \
  LeanQbe.T.Examples.BoringSsl.FullMod \
  LeanQbe.T.Examples.BoringSsl.Proofs.Base \
  LeanQbe.T.Examples.BoringSsl.Proofs.LibCrypto \
  LeanQbe.T.Examples.BoringSsl.Proofs.LibCryptoEvp \
  LeanQbe.T.Examples.BoringSsl.Proofs.HkdfTranscript \
  LeanQbe.T.Examples.BoringSsl.Proofs.Record \
  LeanQbe.T.Examples.BoringSsl.Proofs.RecordOpen \
  LeanQbe.T.Examples.BoringSsl.Proofs.RecordOpenCt \
  LeanQbe.T.Examples.BoringSsl.Proofs.KeySchedule \
  LeanQbe.T.Examples.BoringSsl.Proofs.KeyScheduleOps \
  LeanQbe.T.Examples.BoringSsl.Proofs.Asymmetric \
  LeanQbe.T.Examples.BoringSsl.Proofs.AsymmetricDer \
  LeanQbe.T.Examples.BoringSsl.Proofs.AsymmetricX509 \
  LeanQbe.T.Examples.BoringSsl.Proofs.ClientHandshake \
  LeanQbe.T.Examples.BoringSsl.Proofs.ClientHandshakeSteps \
  LeanQbe.T.Examples.BoringSsl.Proofs.WireTransport \
  LeanQbe.T.Examples.BoringSsl.Proofs.WireApp \
  LeanQbe.T.Examples.BoringSsl.Proofs.WireAppRecv \
  LeanQbe.T.Examples.BoringSsl.Proofs.ServerHandshake \
  LeanQbe.T.Examples.BoringSsl.Proofs.ServerFlight \
  LeanQbe.T.Examples.BoringSsl.Proofs.Ct \
  LeanQbe.T.Examples.BoringSsl.ProofsCore \
  LeanQbe.T.Examples.BoringSsl.ProofsHandshake \
  LeanQbe.T.Examples.BoringSsl.ProofsServer \
  LeanQbe.T.Examples.BoringSsl.Cert \
  LeanQbe.T.Examples.BoringSsl.CertNative \
  LeanQbe.T.Examples.BoringSsl.CertProtocol

# 3. Build 4-way differential parity & dual-arch native ELF64 realization tests
bash scripts/build_bounded.sh --stop-beam -j 2 -m 32G -t 1200 -- --wfail \
  LeanQbeTest.T.BoringSslM3FidTest \
  LeanQbeTest.T.BoringSslM3FidX64Test \
  LeanQbeTest.T.BoringSslM3FidArm64Test

# 4. Run upstream BoringSSL BoGo (ssl/test/runner) against LeanQbe-compiled X64 ELF64
python3 test/boringssl/run_bogo.py --test='*TLS13*' --strict-alerts --asan
python3 test/boringssl/run_bogo.py --test='*Ed25519*' --strict-alerts --asan
```

### Dynamic BoGo Snapshot (Wave 1 Baseline)

Against the LeanQbe-compiled x86-64 ELF64 object linked with
[`test/boringssl/bogo_shim.cc`](../../../../test/boringssl/bogo_shim.cc) and
[`test/boringssl/bogo_config.json`](../../../../test/boringssl/bogo_config.json) (unsupported
features explicitly skipped via `bogo_config.json`):

- `*TLS13*`: `31` PASS under `--strict-alerts --asan` (`68` PASS under default loose-errors mode),
  `0` ASan/UBSan/LSan hits.
- `*Ed25519*`: `5` PASS under `--strict-alerts --asan` (including `VerifyPreferences-Ed25519`),
  `0` ASan/UBSan/LSan hits.
