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
| **`BSSL-DEV-001`** | `Types.lean:120` (`CRYPTO_IOVEC`) | `include/openssl/aead.h:409-414` | **P0 ABI BUG:** Local `CRYPTO_IOVEC` declares `in` before `out`, swapping fields vs upstream `{ uint8_t *out; const uint8_t *in; size_t len; }`. **Impact:** ABI mismatch with real BoringSSL `EVP_AEAD`. **Retire:** Swap `out`/`in` fields in `Types.lean` and update callers in `LibCrypto.lean`/`Record.lean`. |
| **`BSSL-DEV-002`** | `Handshake.lean:118-175`, `Asymmetric.lean:336-355` | `ssl/ssl_x509.cc:92-270`, `ssl/handshake.cc:266` | **P0 MITM BYPASS:** `bssl_x509_verify_peer_cert` passes `nullptr` as trusted CA on single certs / chain tail (falling back to self-signed leaf key), skips `c2..ck` chain certs, and `bssl_x509_check_ca` is a `return 1` stub. **Impact:** Accepts forged self-signed certs unless caller configures trusted root. **Retire:** Require explicit root CA pubkey (fail closed otherwise), verify full chain `c0..ck <- root`, and move chain/constraint checks into X.509 verifier. |
| **`BSSL-DEV-003`** | `Record.lean:125,161`, `WireTransport.lean:168,268`, `ServerHandshake.lean:183,358,523` | `ssl/tls_record.cc:91-444`, `ssl/tls13_server.cc:1010-1509` | **P0 MEM-SAFETY BUG:** Missing overflow check before `pt_len + 1 + pad_zeros` in `bssl_tls_seal_record`; undocumented scratch offsets `out + 4096` / `out + 512`; missing `out_cap` parameters on record/server outputs and missing `in_len >= 1` guard in `bssl_tls13_server_fin_step`. **Impact:** Potential stack/caller buffer overflow on hostile inputs. **Retire:** Enforce overflow guard, remove hidden offsets, pass explicit `out_cap`, bounds-check `in_len`. |
| **`BSSL-DEV-004`** | `KeySchedule.lean:182`, `WireTransport.lean:232,275`, `ServerHandshake.lean:354` | `ssl/tls13_enc.cc:176-438`, `ssl/tls13_server.cc:1446` | **P0 RFC 8446 / SECRET HYGIENE BUG:** Clobbers `hs->early_traffic_secret` and `hs->expected_verify_data[31]` as temporary scratch; calls `bssl_tls13_derive_resumption_secret` before client `Finished` is hashed. **Impact:** Wrong `resumption_master_secret` vs RFC 8446 §7.1 and tangled secret ownership. **Retire:** Eliminate secret-field scratch use (`C0PP-GAP-004` / clean temporaries) and move resumption derivation to `srv_fin_verify_and_switch`. |
| **`BSSL-DEV-005`** | `KeySchedule.lean:77`, `Handshake.lean:205,351`, `WireTransport.lean:225,245`, `ServerHandshake.lean:130` | `ssl/tls13_client.cc:431`, `ssl/tls13_server.cc:479`, `ssl/tls13_both.cc:680` | **RFC 8446 FSM GAPS:** Missing `legacy_session_id_echo` match on client; silent AES-128 fallback on unknown `cipher_id` in `bssl_hs_derive_secret`/`init_hash`; CH2 after HRR does not lock cipher/`session_id`/cookie/selected_group; accepts non-zero `legacy_compression_methods`; tolerates duplicate/unsolicited extensions & unknown post-handshake messages; lifetime `key_update_count` cap not reset on app data; 1-byte CCS check without checking `03 03 00 01 01`. **Retire:** Enforce all RFC 8446 validation rules with exact alert codes. |
| **`BSSL-DEV-006`** | `Handshake.lean`, `WireTransport.lean`, `ServerHandshake.lean` | `ssl/tls13_client.cc:1114`, `ssl/tls13_server.cc:1509` | **RECORD/FLIGHT FRAMING & POST-HANDSHAKE SUBSET:** Expects unfragmented single-handshake messages per TLS record, lacks arbitrary-split `BIO` record/handshake reassembly, lacks client `CertificateRequest` mTLS response, `NewSessionTicket` parsing/PSK resumption, SNI/ALPN callbacks, and TLS Alert record emission (`close_notify`/fatal). **Impact:** Causes BoGo fragmentation/mTLS/PSK/ALPN/alert skips. **Retire:** Port streaming `BIO` framing/reassembly and TLS 1.3 extensions/mTLS/PSK. |
| **`BSSL-DEV-007`** | `LibCrypto.lean`, `KeySchedule.lean`, `Asymmetric.lean`, `Handshake.lean` | `ssl/tls13_both.cc:365`, `ssl/extensions.cc` | **CRYPTO SUITE & GROUP SUBSET:** Supports only TLS 1.3 (`0x0304`) with `TLS_AES_128_GCM_SHA256`, `TLS_AES_256_GCM_SHA384`, `TLS_CHACHA20_POLY1305_SHA256`, `X25519` (`0x001d`), and `Ed25519` (`0x0807`). TLS <= 1.2, DTLS, P-256 ECDHE/ECDSA, RSA-PSS, SHA-3, and ML-KEM fail closed. **Retire:** Keep TLS <=1.2/DTLS disabled cleanly; expand TLS 1.3 crypto under `BSSL-M3`. |
| **`BSSL-DEV-008`** | `Asymmetric.lean:251-360` | `crypto/x509/`, `ssl/tls13_both.cc:105` | **X.509 V3 VALIDATION SUBSET:** Parses TBS/algOID/SPKI (`1.3.101.112`) and signature BIT STRING, omitting TBS inner `signatureAlgorithm == outer` equality, ASN.1 validity windows (`notBefore`/`notAfter`), `BasicConstraints`, `KeyUsage`/`EKU`, critical extension enforcement, and SAN matching. **Retire:** Implement strict X.509 v3 constraints under `BSSL-DEV-002` remediation. |
| **`BSSL-DEV-009`** | `LibCrypto.lean:182,567,734` | `crypto/bytestring/cbb.cc:59`, `crypto/bio/bio_mem.cc` | **BOUNDED FIXED-CAPACITY BUFFERS (ZERO HEAP):** `CBB`, `BSSL_BIO_MEM`, and `SSL_TRANSCRIPT` require caller-provided fixed buffers (`can_resize = 0`) with zero `malloc` inside verified C++0 code. **Impact:** Exceeding buffer capacity fails closed cleanly. **Retire:** Permanent verified embedded-friendly design unless heap allocator added later. |
| **`BSSL-DEV-010`** | `LibCrypto.lean:182-248`, `WireTransport.lean:87`, `ServerHandshake.lean:183,282` | `crypto/bytestring/cbb.cc:341-355` | **MISSING `CBB` CHILD LENGTH-PREFIXING:** `bssl_cbb_add_u{8,16,24}_length_prefixed` and `CBB_flush` are absent; handshake encoders write u16/u24 lengths manually. **Retire:** Port child `CBB` framing helpers in `LibCrypto.lean` and convert encoders. |
| **`BSSL-DEV-011`** | `Handshake.lean:656`, `ServerHandshake.lean:589` | `crypto/rand/`, `ssl/handshake.cc` | **CALLER-SUPPLIED ENTROPY BUFFER:** Verified core consumes caller-supplied `random32` / `ecdh_priv32` rather than calling OS `RAND_bytes`; test harnesses must never ship hardcoded seeds in production binaries. **Retire:** Add verified CSPRNG callback hook cleanly into `SSL_PROTOCOL_METHOD`/config. |

---

## Section 2 — Partial Internal Structs & C++0 / Cert Frontend Gaps (`[C0PP-GAP-###]`)

Tag in `LeanQbe/T/Examples/BoringSsl/*.lean`: `// -- frontend-blocked [C0PP-GAP-###]:`

| ID | Site | Upstream Struct / Pipeline Component | Gap Description & Retirement Criteria |
| :--- | :--- | :--- | :--- |
| **`C0PP-GAP-001`** | `Types.lean:112` | `include/openssl/digest.h:394-411` (`EVP_MD_CTX`) | Upstream embeds `uint8_t md_data[EVP_MAX_MD_DATA_SIZE]` (`sizeof == 264`); local C++0 struct is `32` B (`u8 *md_data`). **Retire:** Embed `md_data` buffer or track callers cleanly via `EVP_MD_CTX` alignment pass. |
| **`C0PP-GAP-002`** | `Types.lean:157` | `crypto/bio/internal.h:42-52` (`BIO_METHOD`) | Local struct preserves `const char *name` and lacks `bwrite_ex`/`callback_ctrl` (`72` B vs current BoringSSL vtable). **Retire:** Sync `BIO_METHOD` fields and callbacks to `crypto/bio/internal.h:42-52`. |
| **`C0PP-GAP-003`** | `Types.lean:170-345` | `ssl/internal.h` (`SSL_HANDSHAKE`, `SSL_TRANSCRIPT`, `SSL_AEAD_CTX`, `SSL_PROTOCOL_METHOD`, `SSL_X509_METHOD`) | Fixed-size C arrays replace C++ `bssl::Span`, `bssl::InplaceVector`, and `bssl::UniquePtr`; extra C driver fields exist in `SSL_SERVER_CTX` instead of `SSL`+`SSL_CTX`. **Retire:** Keep layout documentation updated in `check_upstream_abi.py` and converge incremental fields cleanly. |
| **`C0PP-GAP-004`** | `StackAllocPrep.lean`, `WireTransport.lean:280` | `C0/Cpp` scalar `&local` escape analysis | Passing scalar `&local` (e.g. `&ctype`) to an `extern "C"` helper taking struct/buffer pointers triggers a conservative dangling-pointer rejection in `StackAllocPrep`. **Retire:** Refine `StackAllocPrep` points-to escape analysis for non-retained scalar out-parameters. |
| **`C0PP-GAP-005`** | `Cert.lean` (`bsslStratActive`) | `moduleIndPostSigDisjoint` call-graph stratification | `bsslStratActive` currently excludes `9` 6-arg `[6×i64] -> [i32]` helpers because raw signature stratification collides. **Retire:** Replace raw-signature stratification in `Cert.lean` with indirect-target symbol-set stratification and certify all `9` excluded functions. |
| **`C0PP-GAP-006`** | `CertNative.lean`, `BoringSslStages/Common.lean` | Arm64 `RoCodeImage` `.data.rel.ro` (`R_AARCH64_ABS64`) | `bsslTls13ArmPureMod` strips `45` relocation-dependent C++0 functions on Arm64 until `Arm64` `RoCodeImage` supports `.data.rel.ro` relocations. **Retire:** Add Arm64 `.data.rel.ro` realization parity and retire `bsslTls13ArmPureMod`. |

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

*(Empty at Phase 0 initialization — entries move here from Section 1/2 upon fix & verification.)*
