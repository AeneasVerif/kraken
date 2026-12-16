# Verified BoringSSL TLS 1.3 & Libcrypto Subset (`LeanQbe.T.Examples.BoringSsl`)

This directory contains a C++0 (`cpp0_rodata!`) port of a TLS 1.3 and `libcrypto` subset of
BoringSSL organized in a 4-layer architecture (`Ref/`, `Src/`, `Spec/`, `Proofs/`), together with
pure RFC 8446 wire specifications, per-function FrameCalc V2.9 weakest-precondition and
constant-time proofs (`<= std3`, `0` `sorry`), and dual-architecture (x86-64 and AArch64) native
realization infrastructure.

## 1. Overview, Pinned Upstream Revision, & Mechanical Gates

- **Pinned Upstream BoringSSL Revision:**
  - Repository: `rpc://boringssl.googlesource.com/boringssl`
    (`//third_party/openssl/boringssl/src/`)
  - Commit: `22d599422c6e4274dd252b4cfebfbe98b529cef2` (`closest_version: 0.20261208.0`, snapshot
    `2026-12-09`)
- **Closed Module (`Src/Full.lean`):** Links `160` verified cryptographic base functions (`8`
  primitive modules: HMAC/HKDF, SHA-384, AES-GCM, ChaCha20-Poly1305, X25519, SHA-512, Ed25519,
  Fiat-Crypto P-256) with `218` upstream-mirrored C++0 functions into a single closed
  `378`-function module `bsslTls13FullMod` (`0` externs, `0` exits, `0` call-table workarounds,
  real 8-byte `.data.rel.ro` function-pointer relocations, genuine `Expr.fnAddr`/`Expr.callInd`).
- **Mechanically Enforced Gates:**
  - **Upstream Provenance & Ledger Sync:**
    [`scripts/check_boringssl_fidelity.py`](../../../../scripts/check_boringssl_fidelity.py)
    (`--verify-upstream`) verifies `100%` `// UPSTREAM:` provenance across all `218` C++0 functions
    and `1:1` synchronization with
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
    layout rules R1–R9 (`0` grandfathering entries in `gf_*`).
  - **Purity Firewalls:**
    [`scripts/check_firewall.py`](../../../../scripts/check_firewall.py) enforces `0/18` leak
    groups, including `[P-Ref]` purity on `Ref/` (`0` theorems, `0` `meta import`, `0`
    `Src`/`Spec`/`Proof` imports) and `[P-Spec]` purity on `Spec/` (`0` theorems, `0`
    `meta import`, `0` `Src.*` body imports).

## 2. Directory Layout (Upstream BoringSSL + Kissat 4-Layer Architecture)

| Layer / Path | Files & Size | Role & Invariants |
| :--- | :--- | :--- |
| [`Ref/`](Ref/) (`Base`, `Bytestring`, `Der`, `Rfc8446`) | `4` files (`1,570` LOC) | Pure Layer-A mathematical & RFC 8446 wire definitions (`[P-Ref]`: `0` theorems, `0` `meta import`, `0` `Src`/`Spec`/`Proof` imports). |
| [`Src/Header.lean`](Src/Header.lean) | `1` file (`511` LOC) | Shared `bssl_tls13.hpp` structs, constants, and kernel `static_assert` LP64 layout theorems (`SSL_HANDSHAKE` `2752` B, `SSL_SERVER_CTX` `2880` B). |
| [`Src/Crypto/`](Src/Crypto/) & [`Src/Ssl/`](Src/Ssl/) | `19` files (`9` `Crypto` + `10` `Ssl`, `5,959` LOC) | `218` C++0 functions mirroring `third_party/openssl/boringssl/src/{crypto,ssl}/` 1-to-1 (`84` `libcrypto` + `134` `libssl`; `136` public `extern "C"` interface fns + `11` cross-TU `extern "C"` helpers + `71` `static` helpers). |
| [`Src/Full.lean`](Src/Full.lean) | `1` file (`595` LOC) | Closed `378`-function `bsslTls13FullMod` (`160` CryptoBase + `218` C++0), `allNamesNodup`, `rodataWf`, `no_callTables`, `uses_callInd`, `has_relocs`, `roOk`, `c0pp_wf`, `c0pp_callsOk`. |
| [`Spec/`](Spec/) (`Core`, `Ref` + `6` `Spec/Ref/**`, `19` `Spec/{Crypto,Ssl}/**`) | `27` files (`12,489` LOC) | Pure `[P-Spec]` specifications (`0` theorems, `0` `meta import`, `0` `Src.*` body imports): shared separation-logic predicates (`Core`), RFC 8446 record/flight specs (`Spec/Ref/Rfc8446Record.lean`), and `19` upstream-mirrored subsystem specs covering all `218/218` C++0 functions and all `136/136` public `extern "C"` interface functions. |
| [`Proofs/Lib/Base.lean`](Proofs/Lib/Base.lean) | `1` file (`1,059` LOC, `39` `public theorem`s) | Shared FrameCalc V2.9 predicates, `.rodata`/vtable loading lemmas, and `bsslCryptoBase_wpRoInd` / `bsslCryptoBase_ct_wpGenRo` lifts for all `8` CryptoBase modules (`160` fns). |
| [`Proofs/Ref/`](Proofs/Ref/) (`All`, `Bytestring`, `KeySchedule`, `Rfc8446`, `Tls13`, `TlsRecord`, `X509`) | `7` files (`2,190` LOC, `99` `public theorem`s) | Pure algebraic/security lemmas & RFC 8446 wire roundtrips/bridges (`Proofs/Ref/Rfc8446.lean`: `1,136` LOC, `34` `public theorem`s). |
| [`Proofs/Crypto/`](Proofs/Crypto/) & [`Proofs/Ssl/`](Proofs/Ssl/) | `273` files (`19` subsystem hubs + `254` per-fn/helper files, `114,644` LOC, `1,384` `public theorem`s) | Kissat-style per-function `Func.wpRoInd` proofs (`Proofs/{Crypto,Ssl}/<Subsys>/<c_fn>.lean`) covering all `218/218` C++0 functions (`136/136` public `extern "C"` interface functions + `82` internal helpers), all `<= std3`, `0` `sorry`. |
| [`Proofs/Ct.lean`](Proofs/Ct.lean) | `1` file (`2,256` LOC, `36` `public theorem`s) | Static `fnIsDoitSafe` across all `378` functions, `ObsSem.ct`/`Func.IsCTRo` across core/record/method/fail-closed/Ed25519 helpers, and `Func.IsSmoothCTAlloc` on multi-`stackalloc` HKDF/key-schedule helpers. |
| [`Proofs/Full.lean`](Proofs/Full.lean) & [`Proofs/Transport.lean`](Proofs/Transport.lean) | `2` files (`3,430` LOC, `33` `public theorem`s) | `Proofs/Full.lean` (`2,498` LOC, `15` `public theorem`s) assembles `bsslTls13FullMod_ok : ModuleOkRoInd ...`, concrete `bsslFullCodeSpec_ok`, and `11` closed-module capability bundles; `Proofs/Transport.lean` (`932` LOC, `18` `public theorem`s) composes RFC 8446 wire specs with the C++0 transport, streaming, and `BIO_MEM` WP proofs. |
| [`DirectCtx.lean`](DirectCtx.lean), [`Cert.lean`](Cert.lean), [`CertNative.lean`](CertNative.lean), [`CertProtocol.lean`](CertProtocol.lean) | `4` files | Arch-free target-scoped stratified `Env` (`0` excluded functions) and closed `QbeCallSpecRoAt` native ABI contracts (`8192` B `DirectCertGen` budget). |
| [`LeanQbeTest/T/BoringSslStages/`](../../../../LeanQbeTest/T/BoringSslStages/) & `BoringSslM3Fid*Test.lean` | `25` x86-64 + `25` AArch64 shards + `3` test suites | Dual-arch native lowering (`S0..S8d` crypto + `S9..S17` TLS 1.3 tail) with `.data.rel.ro` relocations, 4-way differential parity (`FlatInterpRo`, `FastInterp.RB64`, `PrintC`/`PrintCpp` ASan+UBSan), and closed x86-64/AArch64 `byteSemRoRel` ELF64 realization tests. |

Across all `Proofs/**` files (`Lib`, `Ref`, `Crypto`, `Ssl`, `Ct`, `Full`, and `Transport`), the
proof tree totals `284` files, `123,579` LOC, `1,591` exported `public theorem`s (`2,943` total
theorems), `1,591` `#assert_std3` checks, and `0` `sorry` (within `340` `.lean` files / `148,579`
LOC total under `BoringSsl/`).

### Upstream-Mirrored Subsystem Map (`19` Modules, `218` C++0 Functions)

| Subsystem (`Src/` = `Spec/` = `Proofs/`) | Upstream BoringSSL Source(s) | C++0 Fns |
| :--- | :--- | :---: |
| `Crypto/Mem` | `crypto/mem.cc`, `crypto/internal.h` | `6` |
| `Crypto/Bytestring/Cbs` | `crypto/bytestring/cbs.cc` | `8` |
| `Crypto/Bytestring/Cbb` | `crypto/bytestring/cbb.cc` | `14` |
| `Crypto/Fipsmodule/Digest/Digests` | `crypto/fipsmodule/{digest/digests,sha/sha256,sha/sha512}.cc.inc` | `8` |
| `Crypto/Fipsmodule/Cipher/EAes` | `crypto/fipsmodule/cipher/e_aes.cc.inc` | `11` |
| `Crypto/Cipher/EChaCha20Poly1305` | `crypto/cipher/e_chacha20poly1305.cc` | `4` |
| `Crypto/Bio/BioMem` | `crypto/bio/bio_mem.cc` | `11` |
| `Crypto/Curve25519/Curve25519` | `crypto/curve25519/curve25519.cc`, `crypto/internal.h` | `5` |
| `Crypto/X509/X509` | `crypto/x509/{x_x509,v3_bcons,v3_purp,x_name,x509_cmp,x_all,x509_vfy}.cc`, `crypto/asn1/a_time.cc` | `17` |
| `Ssl/SslTranscript` | `ssl/ssl_transcript.cc` | `5` |
| `Ssl/SslAeadCtx` | `ssl/ssl_aead_ctx.cc`, `crypto/internal.h` | `5` |
| `Ssl/TlsRecord` | `ssl/tls_record.cc` | `3` |
| `Ssl/Tls13Enc` | `ssl/tls13_enc.cc`, `ssl/handshake.cc` | `16` |
| `Ssl/SslX509` | `ssl/ssl_x509.cc`, `ssl/handshake.cc` | `9` |
| `Ssl/Tls13Both` | `ssl/tls13_both.cc`, `ssl/s3_pkt.cc`, `ssl/tls_record.cc` | `12` |
| `Ssl/Tls13Client` | `ssl/tls13_client.cc`, `ssl/handshake_client.cc`, `ssl/extensions.cc`, `ssl/ssl_cipher.cc` | `34` |
| `Ssl/Handshake` | `ssl/handshake.cc`, `ssl/tls13_client.cc` | `4` |
| `Ssl/HandshakeClient` | `ssl/handshake_client.cc`, `ssl/tls13_client.cc`, `ssl/tls13_both.cc`, `ssl/tls_record.cc` | `12` |
| `Ssl/Tls13Server` | `ssl/tls13_server.cc`, `ssl/handshake_server.cc`, `ssl/extensions.cc`, `ssl/tls_record.cc` | `34` |

## 3. RFC 8446 Transport Byte-Coverage Guide

A reader familiar with RFC 8446 can audit the exact wire format sent and received on the transport
by reading four files in order:

1. **[`Ref/Rfc8446.lean`](Ref/Rfc8446.lean) (RFC 8446 Wire Syntax, `[P-Ref]`):** Self-contained
   presentation-language vector framing (`vecU8`, `vecU16`, `vecU24`, §3.4), `TLSPlaintext`
   encode/decode/stream-splitting (§5.1), `TLSInnerPlaintext` reverse zero-unpadding (§5.2, §5.4),
   compatibility `ChangeCipherSpec` (`[20, 0x03, 0x03, 0, 1, 1]`, Appendix D.4), `RfcAlert` (§6),
   `HandshakeMessage` and `Extension` framing (§4, §4.2), and every handshake/post-handshake
   message type (`RfcClientHello`, `RfcServerHello`, `RfcHelloRetryRequest`,
   `RfcEncryptedExtensions`, `RfcCertificate`, `RfcCertificateVerify`, `RfcFinished`,
   `RfcKeyUpdate`).
2. **[`Spec/Ref/Rfc8446Record.lean`](Spec/Ref/Rfc8446Record.lean) (Encrypted Record Layer &
   Flights, `[P-Spec]`):** Per-record nonce `iv XOR (0^4 || be64(seq))` and AAD
   `[0x17, 0x03, 0x03] || u16(ctLen)` (§5.2–§5.3), `TLSCiphertext.{sealRaw,seal,open,openWire}`,
   and complete named wire records/flights (`rfc8446AppDataRecord`, `rfc8446KeyUpdateRecord`,
   `rfc8446CloseNotifyRecord`, `rfc8446FatalAlertRecord`, `rfc8446ClientFinishedFlight`,
   `rfc8446ServerFullFlight`).
3. **[`Proofs/Ref/Rfc8446.lean`](Proofs/Ref/Rfc8446.lean) (`34` `public theorem`s, `<= std3`):**
   Codec roundtrips (`encode_decode`), symbolic `TLSCiphertext.open_seal_roundtrip`, stream
   byte-conservation (`TransportStream.splitStream_conserves_bytes`), byte-for-byte equality
   bridges from every `Ref.Rfc8446` / `Spec.Rfc8446` encoder/decoder to the exact pure functions
   used in `Spec/Ssl/**`, and concrete RFC 8446 / RFC 8448 wire vectors
   (`kat_rfc8446_wire_framings`, `kat_rfc8448_wire_vectors`).
4. **[`Proofs/Transport.lean`](Proofs/Transport.lean) (Transport Boundary Composition, `18` `public theorem`s, `<= std3`):** Connects the RFC 8446 wire specs
   directly to the C++0 WP proofs across all transport entrypoints:
   - **`ClientHello` (CH1 / CH2):** `bssl_tls13_build_client_hello_rec` emits `0x0301` record
     version on CH1 and `0x0303` on CH2 (after HRR), with X25519/P-256 key share and optional
     SNI/ALPN/cookie extensions (`RfcClientHello.encodeRecord_eq_buildClientHelloRecBytes`).
   - **`ServerHello` / `HelloRetryRequest`:** `bssl_emit_tls13_sh_rec`, `srv_send_hrr`, and
     `bssl_parse_tls13_sh_raw` / `hs_sh_handle_hrr` match `RfcServerHello` / `RfcHelloRetryRequest`
     byte-for-byte, enforcing the HRR random sentinel, cipher/group/cookie lock, and RFC 8446
     §4.4.1 synthetic `message_hash` transcript update.
   - **Compatibility CCS:** Both client (`bssl_tls13_client_recv_record`) and server
     (`bssl_tls13_server_step`, `bssl_srv_send_flight`) enforce exact 6-byte
     `compatChangeCipherSpecRecord` framing and bounded consecutive CCS counts.
   - **`TLSCiphertext` Handshake & Post-Handshake Records:** `bssl_tls_seal_record`,
     `bssl_tls_open_record`, `bssl_srv_send_flight`, `bssl_tls13_client_recv_record`,
     `bssl_tls13_server_fin_step`, `bssl_tls13_app_{send,recv}_record`,
     `bssl_tls13_send_key_update`, `bssl_tls13_close_notify`, and `bssl_tls13_process_alert` refine
     `TLSCiphertext.{seal,openWire}`, `rfc8446ServerFullFlight`, `rfc8446ClientFinishedFlight`,
     `rfc8446AppDataRecord`, `rfc8446KeyUpdateRecord`, `rfc8446CloseNotifyRecord`, and
     `rfc8446FatalAlertRecord` byte-for-byte.
   - **Streaming & Fragment Reassembly:** `bssl_tls13_client_feed_bytes` and
     `bssl_tls13_server_feed_bytes` refine `TransportStream.splitStream` inductively over arbitrary
     TCP chunk boundaries (in-place read-buffer compaction, `RECORD_OVERFLOW` emission preserving
     prior output bytes, and handshake fragment reassembly via `hs_buf` /
     `HandshakeMessage.splitFramedStream`).
   - **`BIO_MEM`:** All `11` `bssl_bio_mem_*` / `bssl_bio_s_mem` functions
     (`Proofs/Crypto/Bio/BioMem/**`) refine exact byte-buffer read/write/EOF/ctrl semantics.

## 4. Interface Spec Audit Summary

All `136/136` public `extern "C"` verified-to-upstream interface functions (and all `82` internal
helpers, totaling `218/218` C++0 functions) were audited and strengthened:

- **Zero Missing Interface Proofs:** Filled `14` previously missing interface proofs so every C++0
  function has its own `Func.wpRoInd` theorem under `Proofs/{Crypto,Ssl}/<Subsys>/<c_fn>.lean`.
- **Eliminated Vacuous Legacy Shortcuts:** Replaced the vacuous legacy `client_recv_record_enc_wp`
  contract and server `else True` branch with complete, byte-exact unified contracts
  (`bsslTls13ClientRecvRecordSpec`, `bsslTls13ServerStepSpec`, `bsslTls13ServerFeedBytesSpec`,
  `bsslTls13ClientFeedBytesSpec`).
- **Deterministic Crypto & Wire Binding:** Bound ECDHE (X25519 and P-256), Ed25519 sign/verify,
  `Finished` HMAC, and emitted/parsed wire bytes deterministically to pure specifications.
- **Consolidated Pure Spec Layer:** Replaced duplicate ad-hoc proof-local specs with the `19`
  upstream-mirrored `[P-Spec]` modules under `Spec/{Crypto,Ssl}/**`.
- **Nine C++0 Edge Cases Fixed During the Audit:**
  1. `bssl_cbs_get_u{8,16,24}_len_prefixed`: save/restore `cbs->data`/`cbs->len` on truncation and
     guard null pointers.
  2. `bssl_tls_seal_record`: check `actx == nullptr` before dereferencing `actx->seq`.
  3. `bssl_tls13_set_traffic_key`: require exact `secret_len == hlen` (`32` or `48`) instead of
     `secret_len <= 48`.
  4. `bssl_x509_verify_peer_cert`: pass `target - 1` into `bssl_x509_verify_ed25519_ca_depth_der`
     to enforce intermediate `pathLenConstraint` depth.
  5. `cw_handle_hs_ctrl` & `bssl_tls13_app_recv_record`: emit `ILLEGAL_PARAMETER` (RFC 8446 §4.6.3)
     for `KeyUpdateRequest > 1` and bound buffered post-handshake prefix `p <= 16384`.
  6. `bssl_tls13_build_client_hello_rec`: emit `legacy_record_version = 0x0303` on CH2 (after HRR)
     vs `0x0301` on CH1, and reject null `sess_id` when `sid_len > 0`.
  7. `bssl_emit_tls13_sh_rec` & `srv_send_hrr`: guard null pointers / `sid_len > 32`, and check
     `emit_ok == 0 || *out_len < 5` before hashing HRR into the transcript.
  8. `bssl_srv_send_flight`: guard `*out_len > out_cap || out_cap - *out_len < 256` against
     subtraction underflow.
  9. `bssl_tls13_{client,server}_feed_bytes`: preserve prior emitted output bytes and check output
     headroom (`64` B for `RECORD_OVERFLOW` alert; `512` B client / `16384` B server per record)
     instead of overwriting `out_rec` from offset `0`.

## 5. What Is Verified (WP, CT, & Dual-Arch Machine-Code Realization)

- **QBE / C++0 IR Functional WP (`Func.wpRoInd`, `<= std3`, `0` `sorry`):**
  - All `160` CryptoBase functions (`8` primitive modules) and all `218` C++0 functions carry
    compositional `Func.wpRoInd` proofs linked into the closed `378`-function `bsslTls13FullMod`
    (`ModuleOkRoInd`, `allNamesNodup`, `rodataWf`, `Wf`, `callsOk`, `roOk`).
- **Constant-Time & DOIT Safety (`Proofs/Ct.lean`):**
  - **Static DOIT:** `bsslTls13FullMod_doit` proves `fnIsDoitSafe fn = true` for all `378`
    functions (no variable-time division or floating-point instructions).
  - **Trace Noninterference (`ObsSem.ct` / `Func.IsCTRo`):** Proved across all `8` CryptoBase
    modules (`bsslCryptoBase_ct_wpGenRo`) plus core C++0 helpers (`bssl_memzero_u8`,
    `bssl_ct_memeq`, `bssl_ct_zero_mask`, `bssl_memcpy_u8`, `bssl_store_u64_be`,
    `bssl_bio_mem_bwrite`, `rec_build_nonce`, `rec_zero_aead_ctx`, `bssl_aead_ctx_cleanup`,
    branchless reverse-unpad scanning, `bssl_tls13_fail_closed`, `asym_load_u64_le`,
    `bssl_ed25519_scalar_is_canonical`, vtable getters, and `bssl_tls13_expect_flight`).
  - **Stack-Allocating CT (`Func.IsSmoothCTAlloc`):** Proved on multi-`stackalloc` key-schedule
    helpers (`bssl_hs_expand_empty`, `bssl_hs_derive_secret`, `bssl_hs_hkdf_extract`).
- **Dual-Arch Machine-Code Realization (`byteSemRoRel`, x86-64 & AArch64):**
  - **What IS lifted to machine-code `byteSemRoRel`:** The full `bsslTls13NativeMod` lowers across
    `25` x86-64 shards (`X64S0..X64S17`) and `25` AArch64 shards (`Arm64S0..Arm64S17`) with real
    `.data.rel.ro` relocations (`R_X86_64_64` / `R_AARCH64_ABS64`, `0` call-table workarounds, `0`
    excluded functions in `bsslStratEnv`). Closed `byteSemRoRel` ELF64 contracts are proved in
    `BoringSslM3Fid{X64,Arm64}Test` for `bssl_ct_memeq`, `bssl_memzero_u8`, `bssl_ct_zero_mask`,
    `rec_build_nonce`, `ks_valid_cipher`, `bssl_hs_hkdf_extract` (SHA-256),
    `bssl_tls_{seal,open}_record` error paths, `bssl_native_expect_flight{,_ind,_fnaddr}`, and
    `bssl_native_hs_probe`.
  - **What is NOT yet lifted to machine-code `byteSemRoRel`:** Positive-path record seal/open,
    streaming `feed_bytes`, and a single monolithic multi-flight client/server TLS 1.3 handshake
    are proved at the QBE/C++0 IR level (`Func.wpRoInd`), not yet lifted end-to-end into closed
    machine-code `byteSemRoRel` theorems. Native execution of the full handshake and record paths
    is additionally tested via `BoringSslM3FidTest` (4-way differential parity) and upstream BoGo.

## 6. Explicit Scope & Known Limitations

All active deviations are tracked `1:1` in
[`docs/boringssl_deviation_ledger.md`](../../../../docs/boringssl_deviation_ledger.md):

- **Supported Subset:**
  - TLS 1.3 (`0x0304`) client and server handshakes and AEAD record protection.
  - Cipher suites: `TLS_AES_128_GCM_SHA256`, `TLS_AES_256_GCM_SHA384`,
    `TLS_CHACHA20_POLY1305_SHA256`.
  - Key exchange groups: `X25519` (`0x001d`) and `SECP256R1` (`0x0017` via verified
    `FiatCrypto.P256Ecc`).
  - Signatures & certificates: RFC 8032 `Ed25519` (`0x0807`) sign/verify and X.509 v3 leaf/CA
    chain verification (canonical DER TLV, TBS inner algOID equality, DER time syntax and
    `notBefore <= notAfter`, `BasicConstraints CA:TRUE` + `pathLenConstraint`, `KeyUsage`,
    critical unknown extension rejection).
  - Protocol features: streaming handshake fragment reassembly, `HelloRetryRequest` + cookie,
    SNI/ALPN negotiation, post-handshake `KeyUpdate` (bounded rotation count), `close_notify`, and
    empty client `Certificate` response to `CertificateRequest`.
- **Active Deviations (Fail Closed unless noted):**
  - TLS `<= 1.2`, DTLS, QUIC, RSA-PSS, ECDSA-P256, P-384, SHA-3, and ML-KEM (`BSSL-DEV-007`).
  - `NewSessionTicket` PSK resumption, 0-RTT early data, ECH, ALPS, delegated credentials, and
    server-side client-cert mTLS (`BSSL-DEV-006`).
  - Wall-clock X.509 `now` validity comparison, `EKU`, and `SAN` hostname matching (`BSSL-DEV-008`).
  - Caller-provided fixed-capacity buffers (`can_resize = 0`, zero heap allocation inside verified
    C++0 code, `BSSL-DEV-009`) and fixed C arrays replacing `bssl::Span`/`UniquePtr`
    (`C0PP-GAP-003`).
  - Caller-supplied entropy (`random32` / `ecdh_priv32` rather than OS `RAND_bytes`,
    `BSSL-DEV-011`).
- **Known M7 Follow-Up Items (Identified During the M6 Spec Audit):**
  - **Critical SAN / EKU whitelist (`Src/Crypto/X509/X509.lean:295-297`, under `BSSL-DEV-008`):**
    `asym_check_v3_extensions` currently whitelists critical `SAN` (`2.5.29.17`) and `EKU`
    (`2.5.29.37`) OIDs without parsing or enforcing their values.
  - **Uncalled issuer/subject Name check (`Src/Ssl/SslX509.lean:126-158`, under `BSSL-DEV-008`):**
    `bssl_x509_subject_matches_issuer` is implemented and proved in `Crypto/X509/X509`, but
    `bssl_x509_verify_peer_cert` does not yet invoke it between consecutive chain certificates.
  - **`out_cap` / null-`dst` edge cases (`Src/Ssl/HandshakeClient.lean:530`,
    `Src/Ssl/Tls13Server.lean:937`, `Src/Ssl/Tls13Both.lean:290`, under `BSSL-DEV-006` /
    `BSSL-DEV-009`):** `feed_bytes` uses fixed per-record output headroom thresholds (`512` B
    client / `16384` B server) and falls back to `dst = nullptr` when remaining `out_cap` is
    smaller; `bssl_tls13_app_recv_record` writes into caller `out_pt` without a separate `out_cap`
    argument.
  - **Fixed duplicate-extension tracking caps (`Src/Ssl/Tls13Client.lean:454,520`,
    `Src/Ssl/Tls13Both.lean:222`, `Src/Ssl/Tls13Server.lean:74,105`, under `BSSL-DEV-006` /
    `BSSL-DEV-009`):** Fixed `seen[16]` / `seen_grps[16]` / `seen[32]` arrays stop recording
    additional extension/group IDs past the array cap (rather than rejecting messages exceeding the
    cap).
  - **Real-world length caps (`Src/Header.lean:341,357-358`, under `BSSL-DEV-009` /
    `C0PP-GAP-003`):** Inline `sni[64]`, `alpn[32]`, and `hrr_cookie[126]` arrays (and fixed
    caller DER / work buffers) are smaller than full RFC 8446 / RFC 6066 maximums (`255` B SNI,
    multi-protocol ALPN, larger HRR cookies/certificates).

## 7. How to Build & Verify

```bash
# 1. Upstream ABI, provenance/ledger, Kissat per-fn layout, & purity firewall gates
python3 test/boringssl/check_upstream_abi.py --strict-no-tracked-gaps
python3 scripts/check_boringssl_fidelity.py --verify-upstream
python3 scripts/c0_layout.py audit --scope BoringSsl
python3 scripts/check_firewall.py --require-isa --data-proof --purity-ref --purity-spec --modsys

# 2. Build closed module and top-level FrameCalc WP, RFC 8446 Transport, & CT proof suites
bash scripts/build_bounded.sh --stop-beam -j 4 -m 24G -t 600 -- --wfail \
  LeanQbe.T.Examples.BoringSsl.Src.Full \
  LeanQbe.T.Examples.BoringSsl.Proofs.Full \
  LeanQbe.T.Examples.BoringSsl.Proofs.Transport \
  LeanQbe.T.Examples.BoringSsl.Proofs.Ct

# 3. Build dual-arch native realization certificates
bash scripts/build_bounded.sh --stop-beam -j 4 -m 24G -t 600 -- --wfail \
  LeanQbe.T.Examples.BoringSsl.Cert \
  LeanQbe.T.Examples.BoringSsl.CertNative \
  LeanQbe.T.Examples.BoringSsl.CertProtocol

# 4. Build 4-way differential parity & dual-arch native ELF64 realization tests
bash scripts/build_bounded.sh --stop-beam -j 2 -m 32G -t 1200 -- --wfail \
  LeanQbeTest.T.BoringSslM3FidTest \
  LeanQbeTest.T.BoringSslM3FidX64Test \
  LeanQbeTest.T.BoringSslM3FidArm64Test

# 5. Run upstream BoringSSL BoGo (ssl/test/runner) against LeanQbe-compiled X64 ELF64
python3 test/boringssl/run_bogo.py --test='*TLS13*' --strict-alerts --asan
python3 test/boringssl/run_bogo.py --test='*Ed25519*' --strict-alerts --asan
```

### Dynamic BoGo Snapshot (M6 Post-Audit Baseline)

Against the LeanQbe-compiled x86-64 ELF64 object (`188,728` B) linked with
[`test/boringssl/bogo_shim.cc`](../../../../test/boringssl/bogo_shim.cc) and
[`test/boringssl/bogo_config.json`](../../../../test/boringssl/bogo_config.json) (unsupported
features explicitly skipped via `bogo_config.json`):

- `*TLS13*`: `31` PASS (`912` skipped, `169` failed) under `--strict-alerts --asan`, `0`
  ASan/UBSan/LSan hits.
- `*Ed25519*`: `5` PASS (`19` skipped, `16` failed) under `--strict-alerts --asan` (including
  `VerifyPreferences-Ed25519`), `0` ASan/UBSan/LSan hits.
