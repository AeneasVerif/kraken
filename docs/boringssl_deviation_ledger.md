# BoringSSL TLS 1.3 & Libcrypto Upstream Fidelity & Deviation Ledger

## Policy Header

- **Pinned Upstream BoringSSL Revision:**
  - Repository: `rpc://boringssl.googlesource.com/boringssl` (`//third_party/openssl/boringssl/src/`)
  - Pinned Commit: `22d599422c6e4274dd252b4cfebfbe98b529cef2` (`closest_version: 0.20261208.0`, snapshot `2026-12-09`)
  - Local Checkout: `/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`
- **Modules Covered (`164` C++0 Functions across `7` Code Modules + `Types`):**
  - [Types.lean](../LeanQbe/T/Examples/BoringSsl/Types.lean) (`bssl_tls13.hpp` structs & constants)
  - [LibCrypto.lean](../LeanQbe/T/Examples/BoringSsl/LibCrypto.lean) (`59` fns: constant-time mem/endian, `CBS`/`CBB`, streaming `SHA256`/`SHA384`, AEAD vtables, `BIO_MEM`, HKDF-Expand-Label, `SSL_TRANSCRIPT`)
  - [Record.lean](../LeanQbe/T/Examples/BoringSsl/Record.lean) (`6` fns: `SSL_AEAD_CTX` init/cleanup, TLS 1.3 record seal/open)
  - [KeySchedule.lean](../LeanQbe/T/Examples/BoringSsl/KeySchedule.lean) (`14` fns: HKDF extract/derive-secret, key schedule state, traffic keys, `KeyUpdate` rotation, `Finished` MAC, fail-closed wipe)
  - [Asymmetric.lean](../LeanQbe/T/Examples/BoringSsl/Asymmetric.lean) (`9` fns: RFC 8032 Ed25519 sign/verify, canonical DER TLV, X.509 v3 Ed25519 leaf verifier)
  - [Handshake.lean](../LeanQbe/T/Examples/BoringSsl/Handshake.lean) (`33` fns: TLS 1.3 client state machine, SH/HRR/EE/Cert/CV/Finished processors, `SSL_X509_METHOD`/`SSL_PROTOCOL_METHOD` vtables)
  - [WireTransport.lean](../LeanQbe/T/Examples/BoringSsl/WireTransport.lean) (`13` fns: RFC 8446 client wire CH/record-loop/app-data/`KeyUpdate` codec)
  - [ServerHandshake.lean](../LeanQbe/T/Examples/BoringSsl/ServerHandshake.lean) (`30` fns: TLS 1.3 server CH parser, HRR, server flight emission, server FSM)
- **Seven Mechanically Enforced Fidelity Pillars:**
  1. **Pinned Upstream Revision + Mandatory Provenance:** Every C++0 function in `LeanQbe/T/Examples/BoringSsl/*.lean` MUST carry a `// UPSTREAM: third_party/openssl/boringssl/src/<path>:<symbol> (L<start>-L<end>)` comment (or `// UPSTREAM: NONE (<reason>)` strictly for local test/harness glue).
  2. **Hard Fail-Closed Rule:** Any unimplemented upstream TLS 1.3 or X.509 feature MUST fail closed with the exact RFC 8446 / BoringSSL `AlertDescription`. Silent acceptance, self-signed CA fallbacks, silent AES-128 cipher fallbacks, and silently ignored extensions/post-handshake messages are strictly forbidden unless explicitly logged as temporary P0 debt below.
  3. **Bidirectional Tag/Ledger Gate (`scripts/check_boringssl_fidelity.py`):** Every deviation tag (`// -- intentional deviation [BSSL-DEV-###]:`, `// -- frontend-blocked [C0PP-GAP-###]:`, `// -- local bugfix:`) in C++0 code and every BoGo skip in [bogo_config.json](../test/boringssl/bogo_config.json) must stay `1:1` reconciled with this ledger (`<= 100` cols/line).
  4. **Live Compile-Time ABI Parity:** [check_upstream_abi.py](../test/boringssl/check_upstream_abi.py) compiles `bssl_tls13.hpp` against real upstream BoringSSL headers (`22d599422c6e`) with `clang++ -std=c++20` `static_assert`s.
  5. **Fix Frontend / Cert, Never Distort BoringSSL:** Compiler/proof friction (`StackAllocPrep` scalar out-params, `bsslStratActive` exclusions, Arm64 relocs) must be solved in the frontend/certifier or tracked cleanly in Section 2 rather than mutating BoringSSL behavior.
  6. **Upstream BoGo + Libcrypto Differential Oracle:** [run_bogo.py](../test/boringssl/run_bogo.py) runs upstream `ssl/test/runner` against LeanQbe-compiled X64 code under a monotonic pass-count ratchet.
  7. **Semantic Spec↔Impl + CT Closure:** Every BoringSSL C++0 module refines [Spec.lean](../LeanQbe/T/Examples/BoringSsl/Spec.lean) on FrameCalc V2.9 (`<= std3`) and lifts to dual-arch `byteSemRoRel`.

---

## Section 1 — Intentional Deviations & Active Audit Debt (`[BSSL-DEV-###]`)

Tag in `LeanQbe/T/Examples/BoringSsl/*.lean`: `// -- intentional deviation [BSSL-DEV-###]:`

| ID | C++0 Site | Upstream Ref | Summary, Security/RFC Impact & Retirement Criteria |
| :--- | :--- | :--- | :--- |
| **`BSSL-DEV-006`** | `Handshake.lean`, `WireTransport.lean`, `ServerHandshake.lean` | `ssl/tls13_client.cc:1114`, `ssl/tls13_server.cc:1509` | **POST-HANDSHAKE PSK / RESUMPTION / 0-RTT & SERVER mTLS SUBSET:** Streaming handshake fragmentation reassembly, flight-boundary checks, SNI/ALPN, and client `CertificateRequest` empty-Cert response are implemented; `NewSessionTicket` PSK resumption, 0-RTT early data, and server-side client-cert mTLS remain out of scope. **Retire:** Implement PSK/NST resumption and server mTLS. |
| **`BSSL-DEV-007`** | `LibCrypto.lean`, `KeySchedule.lean`, `Asymmetric.lean`, `Handshake.lean` | `ssl/tls13_both.cc:365`, `ssl/extensions.cc` | **CRYPTO SUITE & GROUP SUBSET:** Supports TLS 1.3 (`0x0304`) with `TLS_AES_128_GCM_SHA256`, `TLS_AES_256_GCM_SHA384`, `TLS_CHACHA20_POLY1305_SHA256`, `X25519` (`0x001d`), `SECP256R1` (`0x0017` via verified `FiatCrypto.P256Ecc`), and `Ed25519` (`0x0807`). TLS <= 1.2, DTLS, ECDSA-P256, RSA-PSS, SHA-3, and ML-KEM fail closed. **Retire:** Keep TLS <=1.2/DTLS disabled cleanly; expand TLS 1.3 signature algorithms under `BSSL-M3`. |
| **`BSSL-DEV-008`** | `Asymmetric.lean:251-730` | `crypto/x509/`, `ssl/tls13_both.cc:105` | **X.509 V3 VALIDATION SUBSET:** Parses TBS/inner-algOID/strict DER time + `notBefore<=notAfter`/Name RDNs/SPKI (`1.3.101.112`), `BasicConstraints` `CA:TRUE` + `pathLenConstraint`, `KeyUsage`, unknown critical exts, and sig BIT STRING, omitting wall-clock `now` comparison, `EKU`, and SAN hostname matching. **Retire:** Add wall-clock/EKU/SAN checks. |
| **`BSSL-DEV-009`** | `LibCrypto.lean:182,567,734` | `crypto/bytestring/cbb.cc:59`, `crypto/bio/bio_mem.cc` | **BOUNDED FIXED-CAPACITY BUFFERS (ZERO HEAP):** `CBB`, `BSSL_BIO_MEM`, and `SSL_TRANSCRIPT` require caller-provided fixed buffers (`can_resize = 0`) with zero `malloc` inside verified C++0 code. **Impact:** Exceeding buffer capacity fails closed cleanly. **Retire:** Permanent verified embedded-friendly design unless heap allocator added later. |
| **`BSSL-DEV-011`** | `Handshake.lean:656`, `ServerHandshake.lean:589` | `crypto/rand/`, `ssl/handshake.cc` | **CALLER-SUPPLIED ENTROPY BUFFER:** Verified core consumes caller-supplied `random32` / `ecdh_priv32` rather than calling OS `RAND_bytes`; test harnesses must never ship hardcoded seeds in production binaries. **Retire:** Add verified CSPRNG callback hook cleanly into `SSL_PROTOCOL_METHOD`/config. |

---

## Section 2 — Partial Internal Structs & C++0 / Cert Frontend Gaps (`[C0PP-GAP-###]`)

Tag in `LeanQbe/T/Examples/BoringSsl/*.lean`: `// -- frontend-blocked [C0PP-GAP-###]:`

| ID | Site | Upstream Struct / Pipeline Component | Gap Description & Retirement Criteria |
| :--- | :--- | :--- | :--- |
| **`C0PP-GAP-003`** | `Types.lean:170-360` | `ssl/internal.h` (`SSL_HANDSHAKE`, `SSL_TRANSCRIPT`, `SSL_AEAD_CTX`, `SSL_PROTOCOL_METHOD`, `SSL_X509_METHOD`) | Fixed-size C arrays replace C++ `bssl::Span`, `bssl::InplaceVector`, and `bssl::UniquePtr`; extra C driver fields exist in `SSL_SERVER_CTX` instead of `SSL`+`SSL_CTX`. **Retire:** Keep layout documentation updated in `check_upstream_abi.py` and converge incremental fields cleanly. |

---

## Section 3 — Local Upstream-Divergent Bugfixes & Fail-Closed Guards

Tag in `LeanQbe/T/Examples/BoringSsl/*.lean`: `// -- local bugfix:`

| C++0 File & Site | Function | Guard Summary |
| :--- | :--- | :--- |
| `LibCrypto.lean:89,98` | `bssl_ct_memeq`, `bssl_ct_zero_mask` | Strict branchless XOR/OR accumulation and arithmetic bitmask selection avoiding branch leakage under `ObsSem.ct`. |
| `Record.lean:199` | `bssl_tls_open_record` | Calls `bssl_memzero_u8` explicitly on caller plaintext output slice upon `EVP_AEAD_CTX_open` authentication failure. |
| `KeySchedule.lean:316` | `bssl_tls13_fail_closed` | Wipes all handshake/traffic secret arrays (`secret`, `hs`, `app`, `resumption`, `ecdhe_*`, AEAD contexts) atomically on fatal error. |

---

## Section 4 — Upstream BoGo (`ssl/test/runner`) Baseline & Ratchet Target

Runner config: [test/boringssl/bogo_config.json](../test/boringssl/bogo_config.json) (every disabled test pattern maps to a `[BSSL-DEV-###]` or `[C0PP-GAP-###]` ID).
- **Phase 0 Baseline (`feat/bssl-m5-fid`, before P0/framing fixes):**
  - `*TLS13*` (`1,112` tests): **`62` PASS**, `936` SKIP (`89` / `bogo_config.json`), `114` FAIL.
  - `*Ed25519*` (`40` tests): **`3` PASS** (`Server-SignDefault-Ed25519-TLS13`, `ServerCipherFilter-Ed25519`, `CertificateCipherMismatch-Ed25519`), `34` SKIP, `3` FAIL.
- **Ratchet Target:** Monotonically increase PASS counts and drive FAIL counts toward `0` across Phases 1–3 as `BSSL-DEV-001`..`BSSL-DEV-008` are retired.

---

## Section 5 — Retired Deviations (Closed Audit Items)

| ID | Closed In | Resolution Summary |
| :--- | :--- | :--- |
| **`BSSL-DEV-001`** | Phase 1A (`feat/bssl-m5-fid`) | Swapped `CRYPTO_IOVEC` fields in `Types.lean` to `{ u8 *out; const u8 *in; size_t len; }` matching `include/openssl/aead.h:409-414`, added kernel `static_assert`s + strict `check_upstream_abi.py` enforcement. |
| **`BSSL-DEV-002`** | Phase 1A (`feat/bssl-m5-fid`) | Added `trusted_root_pubkey`/`has_trusted_root` + `bssl_ssl_set_trusted_root`; fail-closed `nullptr` root in `bssl_x509_verify_ed25519_der`/`bssl_x509_verify_peer_cert`; full `c_{N-1}..c0` chain verification; TBS inner algOID equality + DER time syntax + `BasicConstraints CA:TRUE` on issuers + critical unknown ext rejection. |
| **`BSSL-DEV-003`** | Phase 1A (`feat/bssl-m5-fid`) | Fixed `pt_len`/`pad_zeros` integer wrap in `bssl_tls_seal_record`, added `bssl_tls_seal_record_cap`, replaced `out + 4096`/`out + 512` scratch offsets with `hs->legacy_session_id` / `u8 ctype[1]`, and guarded `in_len >= 5` in `bssl_tls13_server_fin_step`. |
| **`BSSL-DEV-004`** | Phase 1A (`feat/bssl-m5-fid`) | Removed `hs->early_traffic_secret` and `hs->expected_verify_data[31]` scratch use (`KeySchedule`, `WireTransport`); moved `bssl_tls13_derive_resumption_secret` after client `Finished` hashing in `srv_fin_verify_and_switch`. |
| **`BSSL-DEV-005`** | Phase 1A (`feat/bssl-m5-fid`) | Enforced strict cipher validation (no AES-128 fallback), `legacy_session_id_echo`, HRR cookie/cipher/group lock + CH2 emission, `compression_methods == {0}`, duplicate/unsolicited ext rejection, post-HS validation, `key_update_count` reset on app data, full 6B CCS validation (`<= 32`), and TLS fatal Alert emission/decoding. |
| **`BSSL-DEV-010`** | Wave 1 (`feat/bssl-m5-fid`) | Ported real iterative `CBB` child framing (`bssl_cbb_flush`, `bssl_cbb_discard_child`, `bssl_cbb_add_u{8,16,24}_length_prefixed`) matching `crypto/bytestring/cbb.cc` into `LibCrypto.lean`. |
| **`C0PP-GAP-001`** | Wave 1 (`feat/bssl-m5-fid`) | Synced `EVP_MD_CTX` in `Types.lean` to exact `264`-byte inline `md_data[240]` layout (`include/openssl/digest.h:394-411`) and removed `ALLOW_TRACKED_MD_CTX_GAP` in `check_upstream_abi.py` (`0` tracked ABI gaps). |
| **`C0PP-GAP-002`** | Wave 1 (`feat/bssl-m5-fid`) | Synced `BIO_METHOD` in `Types.lean` & `LibCrypto.lean` to exact `72`-byte upstream layout (`bwrite_ex`, `callback_ctrl`, `crypto/bio/internal.h:42-52`). |
| **`C0PP-GAP-004`** | Wave 1 (`feat/bssl-m5-fid`) | Retired upstream Pass 3.6 whole-TU stack-escape checker (`cab864b1c`); local scalar `&ctype` works natively in C++0. |
| **`C0PP-GAP-005`** | Wave 1 (`feat/bssl-m5-fid`) | Added target-scoped `stratifiedCodeSpecTargets` / `moduleIndPostSigDisjointTargets` (`RealizeRoCommon.lean`, `Cert.lean`); deleted `bsslStratActive` (`0` excluded functions in `bsslStratEnv`). |
| **`C0PP-GAP-006`** | Wave 1 (`feat/bssl-m5-fid`) | Enabled full Arm64 `.data.rel.ro` (`R_AARCH64_ABS64`) realization across all `Arm64S0..Arm64S17` shards & `BoringSslM3FidArm64Test`; deleted `bsslTls13ArmPureMod`. |
