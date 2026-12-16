# BoringSSL TLS 1.3 & Libcrypto Upstream Fidelity & Deviation Ledger

## Policy Header

- **Pinned Upstream BoringSSL Revision:**
  - Repository: `rpc://boringssl.googlesource.com/boringssl`
    (`//third_party/openssl/boringssl/src/`)
  - Pinned Commit: `22d599422c6e4274dd252b4cfebfbe98b529cef2`
    (`closest_version: 0.20261208.0`, snapshot `2026-12-09`)
  - Local Checkout: `/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`
- **Modules Covered (`218` C++0 Functions across `19` Upstream-Mirrored `Src/{Crypto,Ssl}/**`
  Modules + `Src/Header.lean` & `Src/Full.lean`):**
  - [Src/Header.lean](../LeanQbe/T/Examples/BoringSsl/Src/Header.lean) (`bssl_tls13.hpp` structs,
    constants, and LP64 `static_assert` layout theorems)
  - [Src/Full.lean](../LeanQbe/T/Examples/BoringSsl/Src/Full.lean) (closed `378`-fn
    `bsslTls13FullMod` = `160` CryptoBase + `218` C++0 fns, `0` externs, `0` exits)
  - `9` `libcrypto` modules (`84` C++0 fns):
    - [Src/Crypto/Mem.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Mem.lean) (`6` fns:
      `crypto/mem.cc`, `crypto/internal.h` — CT memeq/zero/mask, memcpy, BE store)
    - [Src/Crypto/Bytestring/Cbs.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Bytestring/Cbs.lean)
      (`8` fns: `crypto/bytestring/cbs.cc` — `CBS` init, integer/byte/length-prefixed reads)
    - [Src/Crypto/Bytestring/Cbb.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Bytestring/Cbb.lean)
      (`14` fns: `crypto/bytestring/cbb.cc` — fixed-cap `CBB` & iterative child length framing)
    - [Src/Crypto/Fipsmodule/Digest/Digests.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Fipsmodule/Digest/Digests.lean)
      (`8` fns: `crypto/fipsmodule/{digest/digests,sha/sha256,sha/sha512}.cc.inc` — streaming
      SHA-256/SHA-384 & `EVP_MD` vtables)
    - [Src/Crypto/Fipsmodule/Cipher/EAes.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Fipsmodule/Cipher/EAes.lean)
      (`11` fns: `crypto/fipsmodule/cipher/e_aes.cc.inc` — AES-128/256-GCM `EVP_AEAD` vtables)
    - [Src/Crypto/Cipher/EChaCha20Poly1305.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Cipher/EChaCha20Poly1305.lean)
      (`4` fns: `crypto/cipher/e_chacha20poly1305.cc` — ChaCha20-Poly1305 `EVP_AEAD` vtable)
    - [Src/Crypto/Bio/BioMem.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Bio/BioMem.lean)
      (`11` fns: `crypto/bio/bio_mem.cc` — fixed-cap `BSSL_BIO_MEM` & `BIO_METHOD` vtable)
    - [Src/Crypto/Curve25519/Curve25519.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/Curve25519/Curve25519.lean)
      (`5` fns: `crypto/curve25519/curve25519.cc`, `crypto/internal.h` — RFC 8032 Ed25519
      sign/verify & canonical scalar check)
    - [Src/Crypto/X509/X509.lean](../LeanQbe/T/Examples/BoringSsl/Src/Crypto/X509/X509.lean)
      (`17` fns: `crypto/x509/{x_x509,v3_bcons,v3_purp,x_name,x509_cmp,x_all,x509_vfy}.cc`,
      `crypto/asn1/a_time.cc`, `crypto/bytestring/cbs.cc`, `ssl/ssl_cert.cc` — canonical DER TLV
      & X.509 v3 Ed25519 extraction/verification)
  - `10` `libssl` modules (`134` C++0 fns):
    - [Src/Ssl/SslTranscript.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/SslTranscript.lean)
      (`5` fns: `ssl/ssl_transcript.cc` — `SSL_TRANSCRIPT` init/update/HRR/get_hash)
    - [Src/Ssl/SslAeadCtx.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/SslAeadCtx.lean)
      (`5` fns: `ssl/ssl_aead_ctx.cc`, `crypto/internal.h` — `SSL_AEAD_CTX` init/cleanup/nonce)
    - [Src/Ssl/TlsRecord.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/TlsRecord.lean) (`3` fns:
      `ssl/tls_record.cc` — TLS 1.3 record seal/open with branchless reverse unpad & failure wipe)
    - [Src/Ssl/Tls13Enc.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/Tls13Enc.lean) (`16` fns:
      `ssl/tls13_enc.cc`, `ssl/handshake.cc` — HKDF-Expand-Label, TLS 1.3 key schedule, traffic
      keys, `KeyUpdate` rotation, `Finished` MAC, atomic `bssl_tls13_fail_closed`)
    - [Src/Ssl/SslX509.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/SslX509.lean) (`9` fns:
      `ssl/ssl_x509.cc`, `ssl/handshake.cc`, `crypto/bytestring/cbs.cc` — `SSL_X509_METHOD`
      vtable & peer certificate chain verification)
    - [Src/Ssl/Tls13Both.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/Tls13Both.lean) (`12` fns:
      `ssl/tls13_both.cc`, `ssl/s3_pkt.cc`, `ssl/tls_record.cc`, `ssl/tls13_client.cc`,
      `crypto/bytestring/cbs.cc` — shared alerts, `CertificateVerify` sig input, post-HS app
      data/`KeyUpdate`/NST handling)
    - [Src/Ssl/Tls13Client.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/Tls13Client.lean)
      (`34` fns: `ssl/tls13_client.cc`, `ssl/handshake_client.cc`, `ssl/extensions.cc`,
      `ssl/ssl_cipher.cc` — client TLS 1.3 FSM, SH/HRR/EE/CR/Cert/CV/Fin steps, protocol vtable)
    - [Src/Ssl/Handshake.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/Handshake.lean) (`4` fns:
      `ssl/handshake.cc`, `ssl/tls13_client.cc` — `SSL_HANDSHAKE` zero/init & trusted root)
    - [Src/Ssl/HandshakeClient.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/HandshakeClient.lean)
      (`12` fns: `ssl/handshake_client.cc`, `ssl/tls13_client.cc`, `ssl/tls13_both.cc`,
      `ssl/tls_record.cc`, `ssl/extensions.cc`, `ssl/ssl_key_share.cc`, `ssl/s3_both.cc`,
      `crypto/bytestring/cbb.cc` — CH1/CH2 emission, client record driver, streaming `feed_bytes`)
    - [Src/Ssl/Tls13Server.lean](../LeanQbe/T/Examples/BoringSsl/Src/Ssl/Tls13Server.lean)
      (`34` fns: `ssl/tls13_server.cc`, `ssl/handshake_server.cc`, `ssl/extensions.cc`,
      `ssl/tls_record.cc`, `ssl/tls13_both.cc`, `ssl/ssl_key_share.cc`,
      `crypto/bytestring/{cbs,cbb}.cc` — server CH parser, HRR/cookie, flight emission, FSM,
      streaming `feed_bytes`, server protocol vtable)
- **Seven Mechanically Enforced Fidelity Pillars:**
  1. **Pinned Upstream Revision + Mandatory Provenance:** Every C++0 function in
     `LeanQbe/T/Examples/BoringSsl/Src/{Crypto,Ssl}/**/*.lean` MUST carry a
     `// UPSTREAM: third_party/openssl/boringssl/src/<path>:<symbol> (L<start>-L<end>)` comment
     (or `// UPSTREAM: NONE (<reason>)` strictly for local test/harness glue).
  2. **Hard Fail-Closed Rule:** Any unimplemented upstream TLS 1.3 or X.509 feature MUST fail
     closed with the exact RFC 8446 / BoringSSL `AlertDescription`. Silent acceptance, self-signed
     CA fallbacks, silent AES-128 cipher fallbacks, and silently ignored extensions/post-handshake
     messages are forbidden unless explicitly logged below.
  3. **Bidirectional Tag/Ledger Gate**
     ([check_boringssl_fidelity.py](../scripts/check_boringssl_fidelity.py)):
     Every deviation tag (`// -- intentional deviation [BSSL-DEV-###]:`,
     `// -- frontend-blocked [C0PP-GAP-###]:`, `// -- local bugfix:`) in C++0 code and every BoGo
     skip in [bogo_config.json](../test/boringssl/bogo_config.json) must stay `1:1` reconciled with
     this ledger (code files enforced `<= 100` cols/line).
  4. **Live Compile-Time ABI Parity:**
     [check_upstream_abi.py](../test/boringssl/check_upstream_abi.py) compiles `bssl_tls13.hpp`
     against real upstream BoringSSL headers (`22d599422c6e`) with `clang++ -std=c++20`
     `static_assert`s (`0` tracked ABI gaps).
  5. **Fix Frontend / Cert, Never Distort BoringSSL:** Compiler/proof friction (`StackAllocPrep`
     scalar out-params, `bsslStratActive` exclusions, Arm64 relocs) must be solved in the
     frontend/certifier or tracked cleanly in Section 2 rather than mutating BoringSSL behavior.
  6. **Upstream BoGo + Libcrypto Differential Oracle:**
     [run_bogo.py](../test/boringssl/run_bogo.py) runs upstream `ssl/test/runner` against
     LeanQbe-compiled X64 code under a monotonic pass-count ratchet.
  7. **4-Layer Pure Spec↔Impl + CT Closure:** Pure `[P-Ref]` wire specs
     ([Ref/Rfc8446.lean](../LeanQbe/T/Examples/BoringSsl/Ref/Rfc8446.lean)) and `[P-Spec]`
     upstream-mirrored specs (`Spec/{Ref,Crypto,Ssl}/**`) are enforced by
     [check_firewall.py](../scripts/check_firewall.py) and
     [c0_layout.py](../scripts/c0_layout.py) (R1–R9, `0` grandfathering), with per-function
     FrameCalc V2.9 proofs (`Proofs/{Crypto,Ssl}/**`, `<= std3`, `0` `sorry`) and dual-arch
     `byteSemRoRel` realization.

---

## Section 1 — Intentional Deviations & Active Audit Debt (`[BSSL-DEV-###]`)

Tag in `LeanQbe/T/Examples/BoringSsl/Src/**/*.lean`: `// -- intentional deviation [BSSL-DEV-###]:`

| ID | C++0 Site | Upstream Ref | Summary, Security/RFC Impact & Retirement Criteria |
| :--- | :--- | :--- | :--- |
| **`BSSL-DEV-006`** | `Src/Ssl/Tls13Client.lean:745`, `Src/Ssl/HandshakeClient.lean:372`, `Src/Ssl/Tls13Both.lean`, `Src/Ssl/Tls13Server.lean` | `ssl/tls13_client.cc:1114`, `ssl/tls13_server.cc:1509` | **POST-HANDSHAKE PSK / RESUMPTION / 0-RTT, SERVER mTLS, & BOUNDED PARSER CAPS:** Streaming handshake fragmentation reassembly, flight-boundary checks, SNI/ALPN, and client `CertificateRequest` empty-Cert response are implemented; `NewSessionTicket` PSK resumption, 0-RTT early data, ECH, ALPS, delegated credentials, and server-side client-cert mTLS remain out of scope. Also tracks M7 follow-ups: fixed `seen[16]`/`seen_grps[16]`/`seen[32]` duplicate-ext/group tracking arrays stop recording past cap (instead of rejecting), and `feed_bytes` fixed output-headroom fallback (`dst = nullptr` when `< 512` B client / `< 16384` B server) plus `bssl_tls13_app_recv_record` lacking an explicit `out_cap`. **Retire:** Implement PSK/NST resumption & server mTLS; reject overflow of `seen` arrays and tighten `out_cap` handling in M7. |
| **`BSSL-DEV-007`** | `Src/Crypto/Curve25519/Curve25519.lean:119` (`bogo_config.json`) | `ssl/tls13_both.cc:365`, `ssl/extensions.cc` | **CRYPTO SUITE & GROUP SUBSET:** Supports TLS 1.3 (`0x0304`) with `TLS_AES_128_GCM_SHA256`, `TLS_AES_256_GCM_SHA384`, `TLS_CHACHA20_POLY1305_SHA256`, `X25519` (`0x001d`), `SECP256R1` (`0x0017` via verified `FiatCrypto.P256Ecc`), and `Ed25519` (`0x0807`). TLS `<= 1.2`, DTLS, QUIC, PAKE, ECDSA-P256, RSA-PSS, SHA-3, and ML-KEM fail closed. **Retire:** Keep TLS `<= 1.2`/DTLS disabled cleanly; expand TLS 1.3 signature algorithms as needed. |
| **`BSSL-DEV-008`** | `Src/Crypto/X509/X509.lean:221,317,439`, `Src/Ssl/SslX509.lean:81-165` | `crypto/x509/`, `ssl/tls13_both.cc:105` | **X.509 V3 VALIDATION SUBSET & M7 CHAIN FOLLOW-UPS:** Parses TBS/inner-algOID/strict DER time + `notBefore <= notAfter`/Name RDNs/SPKI (`1.3.101.112`), `BasicConstraints` `CA:TRUE` + `pathLenConstraint`, `KeyUsage`, unknown critical exts, and sig BIT STRING, omitting wall-clock `now` comparison, `EKU`, and `SAN` hostname matching. M7 audit findings tracked here: (1) `asym_check_v3_extensions` (`X509.lean:295-297`) whitelists critical `SAN` (`2.5.29.17`) and `EKU` (`2.5.29.37`) OIDs without parsing/enforcing them; (2) `bssl_x509_verify_peer_cert` (`SslX509.lean:126-158`) does not yet call `bssl_x509_subject_matches_issuer` between consecutive chain certificates. **Retire:** Remove unvalidated critical SAN/EKU whitelist (or parse/enforce them), wire `bssl_x509_subject_matches_issuer` into `bssl_x509_verify_peer_cert`, and add wall-clock `now` validation. |
| **`BSSL-DEV-009`** | `Src/Crypto/Bytestring/Cbb.lean:43`, `Src/Crypto/Bio/BioMem.lean:65`, `Src/Header.lean:341,357-358` | `crypto/bytestring/cbb.cc:59`, `crypto/bio/bio_mem.cc` | **BOUNDED FIXED-CAPACITY BUFFERS (ZERO HEAP):** `CBB`, `BSSL_BIO_MEM`, and `SSL_TRANSCRIPT` require caller-provided fixed buffers (`can_resize = 0`) with zero `malloc` inside verified C++0 code. Also covers M7 real-world field/buffer length caps: inline `sni[64]`, `alpn[32]`, `hrr_cookie[126]` in `SSL_HANDSHAKE`, fixed DER/work buffers, fixed `seen[16]`/`seen[32]` duplicate-ext arrays, and `feed_bytes`/`app_recv_record` output-capacity edges. **Impact:** Exceeding buffer capacity fails closed cleanly (except fixed `seen` cap / `out_cap` edges queued for M7). **Retire:** Permanent verified embedded-friendly design; expand real-world SNI/ALPN/cookie/DER caps and harden `out_cap` handling in M7. |
| **`BSSL-DEV-011`** | `Src/Ssl/Handshake.lean:96`, `Src/Ssl/Tls13Server.lean` | `crypto/rand/`, `ssl/handshake.cc` | **CALLER-SUPPLIED ENTROPY BUFFER:** Verified core consumes caller-supplied `random32` / `ecdh_priv32` rather than calling OS `RAND_bytes`; test harnesses must never ship hardcoded seeds in production binaries. **Retire:** Add verified CSPRNG callback hook cleanly into `SSL_PROTOCOL_METHOD`/config. |

---

## Section 2 — Partial Internal Structs & C++0 / Cert Frontend Gaps (`[C0PP-GAP-###]`)

Tag in `LeanQbe/T/Examples/BoringSsl/Src/**/*.lean`: `// -- frontend-blocked [C0PP-GAP-###]:`

| ID | Site | Upstream Struct / Pipeline Component | Gap Description & Retirement Criteria |
| :--- | :--- | :--- | :--- |
| **`C0PP-GAP-003`** | `Src/Header.lean:175-416` | `ssl/internal.h` (`SSL_HANDSHAKE`, `SSL_TRANSCRIPT`, `SSL_AEAD_CTX`, `SSL_PROTOCOL_METHOD`, `SSL_X509_METHOD`, `SSL_SERVER_CTX`) | Fixed-size C arrays (`sni[64]`, `alpn[32]`, `hrr_cookie[126]`, fixed secret/key arrays) replace C++ `bssl::Span`, `bssl::InplaceVector`, and `bssl::UniquePtr`; extra C driver fields exist in `SSL_SERVER_CTX` instead of `SSL`+`SSL_CTX`. **Retire:** Keep layout documentation updated in `check_upstream_abi.py`, raise inline SNI/ALPN/cookie caps where needed in M7, and converge incremental fields cleanly. |

---

## Section 3 — Local Upstream-Divergent Bugfixes & Fail-Closed Guards

Tag in `LeanQbe/T/Examples/BoringSsl/Src/**/*.lean`: `// -- local bugfix:`

| C++0 File & Site | Function | Guard Summary |
| :--- | :--- | :--- |
| `Src/Crypto/Mem.lean:52,63` | `bssl_ct_memeq`, `bssl_ct_zero_mask` | Strict branchless XOR/OR accumulation and arithmetic bitmask selection avoiding branch leakage under `ObsSem.ct`. |
| `Src/Ssl/TlsRecord.lean:99` | `bssl_tls_open_record` | Calls `bssl_memzero_u8` explicitly on caller plaintext output slice upon `EVP_AEAD_CTX_open` authentication failure. |
| `Src/Ssl/Tls13Enc.lean:480` | `bssl_tls13_fail_closed` | Wipes all handshake/traffic secret arrays (`secret`, `hs`, `app`, `resumption`, `ecdhe_*`, AEAD contexts) atomically on fatal error. |

---

## Section 4 — Upstream BoGo (`ssl/test/runner`) Baseline & Ratchet Target

Runner config: [test/boringssl/bogo_config.json](../test/boringssl/bogo_config.json) (every
disabled test pattern maps to a `[BSSL-DEV-###]` or `[C0PP-GAP-###]` ID).

- **Phase 0 Baseline (`feat/bssl-m5-fid`, before P0/framing fixes):**
  - `*TLS13*` (`1,112` tests): **`62` PASS**, `936` SKIP (`89` / `bogo_config.json`), `114` FAIL.
  - `*Ed25519*` (`40` tests): **`3` PASS** (`Server-SignDefault-Ed25519-TLS13`,
    `ServerCipherFilter-Ed25519`, `CertificateCipherMismatch-Ed25519`), `34` SKIP, `3` FAIL.
- **Wave 1 Snapshot (`--strict-alerts --asan`, LeanQbe-compiled X64 ELF64):**
  - `*TLS13*`: **`31` PASS** under `--strict-alerts --asan` (**`68` PASS** under default
    loose-errors mode), `0` ASan/UBSan/LSan hits.
  - `*Ed25519*`: **`5` PASS** under `--strict-alerts --asan` (including
    `VerifyPreferences-Ed25519`), `0` ASan/UBSan/LSan hits.
- **Ratchet Target:** Monotonically increase PASS counts under `--strict-alerts --asan` and drive
  FAIL counts toward `0` as active `BSSL-DEV-006`..`BSSL-DEV-008` items and M7 follow-ups are
  retired.

---

## Section 5 — Retired Deviations (Closed Audit Items)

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

---

## Section 6 — Tracked M7 Follow-Up Backlog (Spec-Audit Findings)

Concrete hardening items discovered during the M6 per-function interface spec audit, mapped to
their parent active ledger entries above:

| Track | Parent Entry | Code Site | Finding & Planned M7 Fix |
| :--- | :--- | :--- | :--- |
| M7A-X509-1 | BSSL-DEV-008 | `Src/Crypto/X509/X509.lean:295-297` (`asym_check_v3_extensions`) | Critical `SAN` (`2.5.29.17`) and `EKU` (`2.5.29.37`) OIDs are whitelisted without parsing/enforcing their contents. Parse & enforce or fail closed on unsupported critical extensions. |
| M7A-X509-2 | BSSL-DEV-008 | `Src/Ssl/SslX509.lean:126-158` (`bssl_x509_verify_peer_cert`) | `bssl_x509_subject_matches_issuer` is implemented & proved in `X509.lean:504` but not yet invoked between consecutive chain entries. Wire Name chaining into `bssl_x509_verify_peer_cert` and extend its WP spec/proof. |
| M7B-CAP-1 | BSSL-DEV-006 / BSSL-DEV-009 | `Src/Ssl/HandshakeClient.lean:530`, `Src/Ssl/Tls13Server.lean:937`, `Src/Ssl/Tls13Both.lean:290` | `feed_bytes` drops output to `dst = nullptr` when remaining `out_cap` is below fixed `512` B (client) / `16384` B (server) thresholds, and `bssl_tls13_app_recv_record` takes no explicit `out_cap`. Fail closed cleanly on tight `out_cap` and add explicit capacity bounds. |
| M7B-CAP-2 | BSSL-DEV-006 / BSSL-DEV-009 | `Src/Ssl/Tls13Client.lean:454,520`, `Src/Ssl/Tls13Both.lean:222`, `Src/Ssl/Tls13Server.lean:74,105` | Fixed duplicate-tracking arrays (`seen[16]`, `seen_grps[16]`, `seen[32]`) stop recording once full instead of rejecting inputs with more entries. Reject or expand cleanly so duplicate detection cannot be bypassed past the cap. |
| M7B-CAP-3 | BSSL-DEV-009 / C0PP-GAP-003 | `Src/Header.lean:341,357-358` | Inline `sni[64]`, `alpn[32]`, and `hrr_cookie[126]` arrays (and caller DER/work buffers) cap real-world hostnames, ALPN lists, cookies, and certificate chains below RFC maximums. Evaluate raising inline caps (`sni[255]`, `alpn`, `hrr_cookie`) cleanly with ABI checks. |
