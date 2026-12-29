# BSSL-DIFF-5: `tls-slim` & `bao-server` Crypto Primitives Boundary, Side-Channels, Secret Zeroization, Panic Freedom & Adversarial DoS Audit

**Auditor**: BSSL-DIFF-5 (Security Auditor — Read-Only Audit)
**Trusted Behavioral Reference**: BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`)
**Scope Inspected**:
- `crates/tls-slim/src/{lib.rs,handshake.rs,parse.rs,sha256.rs}` + `crates/tls-slim/Cargo.toml`
- `crates/bao-server/src/{lib.rs,conn.rs,config.rs,cert.rs,demux.rs}` (TLS driving boundary)
- `crates/bao-traits/src/lib.rs` (`ecdsa_raw64_to_der`, `AsyncX25519`, `AsyncP256Sign`, `SymCrypto`)
- Cross-checked backend/pool boundary semantics in `crates/bao-sim-host/src/{net_pool.rs,capped_alloc.rs,bio_sim_model.rs}`, `crates/bao1x-x25519-trng/src/engine.rs`, `crates/bao1x-zkne-sym/src/gcm.rs`, `crates/bao1x-p256-bio/src/engine.rs`
- BoringSSL reference: `ssl/{ssl_key_share.cc,tls13_both.cc,tls13_server.cc,tls_record.cc,tls13_enc.cc,ssl_aead_ctx.cc,extensions.cc,ssl_session.cc,s3_both.cc,s3_pkt.cc,handshake.cc,handshake_server.cc,ssl_privkey.cc}` and `crypto/{curve25519/curve25519.cc,ecdsa/ecdsa_asn1.cc,bytestring/cbs.cc,mem.cc}`

---

## Executive Summary

| Category | Count |
| --- | ---: |
| **REMOVE — CRITICAL** | 0 |
| **REMOVE — HIGH** | 7 |
| **REMOVE — MEDIUM** | 6 |
| **REMOVE — LOW** | 2 |
| **Total REMOVE (Fix to match BoringSSL / invariants)** | **15** |
| **JUSTIFIED DIFFERENCES** | **10** |

### Core Security Takeaways
1. **Wire-level slice panic freedom in `tls-slim` is solid**, and constant-time comparisons (`subtle::ConstantTimeEq` with `core_hint_black_box`) are consistently used on all secret MAC/binder/Finished/X25519-zero checks with zero `unsafe` code (`#![forbid(unsafe_code)]`).
2. **Remote firmware crash & single-core CPU DoS vectors exist at the parser and `bao-server` boundary**:
   - Infallible `Vec` allocations (`rx_tls`, `rx_http`, `TxStream::Dynamic`, `raw_tx`, `tx_pending`) can trigger `handle_alloc_error` OOM panics on Baochip-1x's 1.2 MiB capped heap (`DIFF-5-01`).
   - The `ClientHello` duplicate-extension scan is **$O(N^2)$** (~511k iterations on a single 4 KiB packet -> 45–70 ms CPU stall on 350 MHz RV32IMAC, `DIFF-5-02`).
   - The pre-crypto `on_client_hello` DoS/SNI hook is **trivially bypassed by 1-byte TLS record fragmentation** (`DIFF-5-03`).
3. **High-impact cryptographic & secret-hygiene gaps remain**:
   - `BaoServerConfig::default()` sets **`allow_psk_ke: true`** (contradicting `tls-slim`'s own `false` default and BoringSSL's complete rejection of non-forward-secret `psk_ke`) with no automatic ticket-key rotation (`DIFF-5-04`).
   - Mid-handshake certificate hot-reload (`install_cert_chain` / ACME renewal) across the async BIO yield causes `Certificate` wire bytes to diverge from the hashed `transcript` and signed `CertificateVerify` (`DIFF-5-05`).
   - Low-order X25519 points return `CryptoError::InvalidInput` on both Baochip-1x silicon (`bao1x-x25519-trng`) and `BioCryptoSim`, which `tls-slim` maps to `internal_error` (80) instead of BoringSSL's `illegal_parameter` (47) (`DIFF-5-06`).
   - Multiple secret/plaintext zeroization gaps affect `ServerConfig` (`Copy` by-value `ticket_key`), `BaoWebServer` (duplicate `ticket_key`, unzeroized rotation, `Debug` on `BaoServerConfig`), `HandshakeSlot::transcript`, `psk_selected` stack copies, shared `RecordScratch`, and `EstablishedState::rx_http` (`DIFF-5-07`).

---

## Part 1: REMOVE Findings (Fix to Match BoringSSL / Security Invariants)

### `DIFF-5-01` — [HIGH] [REMOVE] Remote OOM Firmware Panic via Infallible Per-Connection `Vec` Allocations in `bao-server`

- **Locations**:
  - `crates/bao-server/src/lib.rs:1380, 1438` (`state.rx_tls.extend_from_slice(...)`)
  - `crates/bao-server/src/lib.rs:1986, 2005, 2052` (`state.rx_http.extend_from_slice(...)`)
  - `crates/bao-server/src/lib.rs:2324-2325, 2400-2401` (`Vec::with_capacity` + `extend_from_slice` for `TxStream::Dynamic`)
  - `crates/bao-server/src/conn.rs:63, 287` (`tx_pending.extend_from_slice`, `raw_tx.extend_from_slice`)
- **BoringSSL Reference**:
  - `crypto/mem.cc:214-228` (`OPENSSL_malloc` returns `nullptr` on OOM)
  - `ssl/s3_both.cc:524-527`, `ssl/tls13_server.cc:181-185, 631-636` (every allocation failure aborts *only* the failing connection with `SSL_AD_INTERNAL_ERROR` / `ERR_R_MALLOC_FAILURE`, never aborting the process)
- **Concrete Failure / DoS Scenario**:
  On Baochip-1x, `CappedSlabArena` / `CappedAllocator` (`crates/bao-sim-host/src/capped_alloc.rs:126-128`) enforces a hard 1.2 MiB RAM limit and returns `null_mut()` when exhausted. The static baseline (`128` HTTPS sockets × ~6.5 KiB + `16` `HandshakeSlot`s × ~4.7 KiB + scratch buffers) consumes ~950 KiB, leaving only ~250 KiB of dynamic heap headroom. A remote attacker opening ~40–60 concurrent HTTPS connections (cheap via PSK resumption) and simultaneously holding a partial 4 KiB TLS record (`rx_tls`, up to 4 KiB) + an incomplete HTTP request (`rx_http`, up to 2.5 KiB / 4 KiB `Vec` capacity) + a stalled dynamic response (`TxStream::Dynamic`, up to 3 KiB) pushes dynamic allocations past 250 KiB, invoking `alloc::alloc::handle_alloc_error` and **panicking/rebooting the entire Baochip-1x device**.
- **Minimal Exact Fix**:
  1. Add a fallible append helper in `crates/bao-server/src/conn.rs`:
     ```rust
     pub fn try_extend_vec(dst: &mut Vec<u8>, src: &[u8]) -> bool {
         if dst.try_reserve_exact(src.len()).is_err() {
             return false;
         }
         dst.extend_from_slice(src);
         true
     }
     ```
  2. Replace every wire-driven `extend_from_slice` / `Vec::with_capacity` in `bao-server/src/{lib.rs,conn.rs}` (`rx_tls`, `rx_http`, `raw_tx`, `tx_pending`, `TxStream::Dynamic`) with `try_extend_vec` / `try_reserve_exact`, calling `self.abort_established(idx)` (or shedding/aborting the handshake) on `false`.
  3. Optionally cap aggregate concurrent `rx_tls` + `rx_http` allocations across the server (e.g., max 64 KiB total).

---

### `DIFF-5-02` — [HIGH] [REMOVE] $O(N^2)$ Duplicate-Extension Scan CPU DoS in `parse_client_hello`

- **Location**: `crates/tls-slim/src/parse.rs:181-190`
- **BoringSSL Reference**: `ssl/extensions.cc:60-107` (`tls1_check_duplicate_extensions` gathers extension IDs and runs `std::sort` in $O(N \log N)$ time)
- **Concrete Failure / DoS Scenario**:
  For every extension in `ClientHello`, `parse_client_hello` re-parses `&ext_slice[..cur_ext_offset]` from the start to detect duplicates. A single unauthenticated 4,096-byte `ClientHello` packed with ~1,012 distinct 4-byte unknown extensions (`type || 0x0000`) forces $\frac{1012 \times 1011}{2} = 511,566$ inner loop iterations (~15–25M cycles = **45–70 ms** single-core stall on 350 MHz RV32IMAC) per packet before rejecting the handshake with zero crypto. A burst of 16 such packets in one cooperative `poll_step` blocks the entire single-threaded server event loop for **~0.7–1.1 seconds**.
- **Minimal Exact Fix**:
  Bound the maximum number of `ClientHello` extensions (e.g., `const MAX_CH_EXTENSIONS: usize = 64;` — modern browsers send 12–20) and track seen extension IDs in a sorted fixed stack array `[u16; MAX_CH_EXTENSIONS]` (128 bytes) checked via binary search (`binary_search`), giving $O(N \log N)$ with $\le 64$ entries (~few microseconds worst-case). Return `Err(TlsError::DecodeError)` if a `ClientHello` exceeds 64 extensions, and remove the now-redundant `seen_mask` duplicate branches at `parse.rs:198, 213, 242, 257, 279, 352`.

---

### `DIFF-5-03` — [HIGH] [REMOVE] Pre-Crypto `on_client_hello` Inspection Hook Bypassed by 1-Byte Record Fragmentation (and Truncated on >2 KiB PQ `ClientHello`s)

- **Location**: `crates/bao-server/src/lib.rs:1056-1095`
- **BoringSSL Reference**: `ssl/handshake_server.cc:492-525` (`extract_sni` / `select_certificate_cb`) and `ssl/tls13_server.cc:770-776` (`dos_protection_cb`) execute strictly *after* complete TLS record defragmentation (`tls_open_handshake` / `tls_get_message`) and `SSL_parse_client_hello`.
- **Concrete Failure / DoS Scenario**:
  `drive_handshake` peeks only the *first* TLS record from `smoltcp`'s 2 KiB RX ring (`rx_cap = 2048`) before calling `HandshakeSlot::feed_wire`:
  1. **1-byte fragmentation bypass**: An attacker fragments a `ClientHello` into Record 1 = 1 byte (`[0x16, 0x03, 0x01, 0x00, 0x01, 0x01]`) + Record 2 = remaining `ClientHello`. Because `total = 6 <= rx_cap`, `on_client_hello` inspects only 6 bytes, sets `entry.hello_inspected = true`, misses SNI/ALPN, and allows the handshake to proceed into full X25519 + P-256 BIO crypto — completely defeating `OnDemandSniGuard` / SNI allowlisting / `acme-tls/1` probe interception.
  2. **PQ ClientHello truncation**: Legitimate Chrome `X25519MLKEM768` `ClientHello`s exceeding `rx_cap` (`2048` B) fail `total <= rx_cap`, causing `on_client_hello` to inspect only the first TCP segment (`~1460` B), missing SNI/ALPN extensions placed after the 1,216-byte ML-KEM key share.
- **Minimal Exact Fix**:
  1. Expose `pub fn reassembled_client_hello(&self) -> Option<&[u8]>` on `HandshakeSlot` returning `Some(&self.buf[..self.buf_len as usize])` once `HS_FLAG_CH_READY` is set (before `poll()` runs any crypto).
  2. In `bao-server/src/lib.rs`, run step 2 (`feed_wire` defragmentation into the 4 KiB `HandshakeSlot::buf`) *before* invoking `on_client_hello` on the complete defragmented `ClientHello` (adapting or wrapping with a 5-byte synthetic record header if callers expect record framing), and only invoke `entry.slot.poll(...)` if `on_client_hello` returns `ClientHelloAction::Continue`.

---

### `DIFF-5-04` — [HIGH] [REMOVE] `BaoServerConfig::default()` Enables `allow_psk_ke: true` Without Auto Ticket-Key Rotation (Breaks Forward Secrecy & Allows Silent Downgrade)

- **Locations**:
  - `crates/bao-server/src/config.rs:143` (`allow_psk_ke: true`, contradicting `crates/tls-slim/src/lib.rs:128, 140` `allow_psk_ke: false`)
  - `crates/tls-slim/src/handshake.rs:417-456` (falls back from `can_psk_dhe` to `can_psk_only` if client omits X25519 key share)
  - `crates/bao-server/src/lib.rs:105, 241-251` (no automatic ticket-key rotation)
- **BoringSSL Reference**:
  - `ssl/tls13_server.cc:521-524` & `ssl/extensions.cc:2285`: BoringSSL **unconditionally rejects `psk_ke` (`0x00`)** and only sets `hs->accept_psk_mode` when `SSL_PSK_DHE_KE` (`0x01`) is offered.
  - `ssl/ssl_session.cc:276-315` (`ssl_ctx_rotate_ticket_encryption_key`): automatically rotates ticket keys every `SSL_DEFAULT_TICKET_KEY_ROTATION_INTERVAL` (48 h) with dual current/previous keys and a 16-byte key name, ensuring forward secrecy of tickets and bounding per-key AEAD usage.
- **Concrete Failure / Exploit Scenario**:
  1. Because `BaoServerConfig::default()` sets `allow_psk_ke: true`, any client offering `psk_ke` (or offering both `psk_ke` + `psk_dhe_ke` with a PQ-only or omitted X25519 key share) silently resumes **with zero forward secrecy** (`shared_secret = [0u8; 32]`).
  2. Because `BaoWebServer` never rotates `ticket_key` automatically, any future compromise of the static RAM `ticket_key` (or reaching $2^{32}$ random-96-bit-nonce AES-128-GCM ticket encryptions under one key per NIST SP 800-38D §8.3) retroactively decrypts *all* recorded `psk_ke` resumed sessions over the entire device uptime.
- **Minimal Exact Fix**:
  1. Set `allow_psk_ke: false` in `BaoServerConfig::default()` (or remove `psk_ke` support in `tls-slim` altogether to match BoringSSL).
  2. Add automatic periodic ticket-key rotation in `BaoWebServer` (e.g., dual `(current, prev)` keys rotated every 24 h based on `now_unix_secs`, or after $2^{24}$ issued tickets, tagged with a 4–8 byte key ID in the ticket header/AAD, zeroizing expired keys on drop).

---

### `DIFF-5-05` — [HIGH] [REMOVE] Mid-Handshake Certificate Hot-Reload Race Corrupts Transcript & `CertificateVerify` Signature Binding

- **Locations**:
  - `crates/tls-slim/src/handshake.rs:515-524` (first `write_certificate_message` -> hashed into `transcript` and signed into `cv_digest`)
  - `crates/tls-slim/src/handshake.rs:720-741` (second `write_certificate_message` -> emitted onto wire *after* async BIO yield)
  - `crates/bao-server/src/lib.rs:221-238, 1140-1160` (`TlsServerConfig` reconstructed from live `self.certs` and `self.acme.challenges()` on every `poll()` tick)
- **BoringSSL Reference**: `ssl/tls13_server.cc:462` (`hs->credential = UpRef(cred);`) pins an immutable refcounted `SSLCredential` snapshot at `do_select_parameters` before hashing `Certificate` or invoking async `ssl_private_key_sign`.
- **Concrete Failure Scenario**:
  Between `process_client_hello` (Tick T1) and `emit_server_flight` (Tick T2, ~10 ms later while BIO X25519/P-256 jobs run), `poll_acme` completes renewal (`certs.set_chain(Cert_B)`) or `set_alpn01_cert_der` updates the ACME cert. On Tick T2, `emit_server_flight` serializes **`Cert_B`** onto the wire, whereas `self.transcript`, `CertificateVerify`, `ServerFinished`, and application traffic secrets were computed over **`Cert_A`** (the guard at `handshake.rs:972` only catches `acme_alpn_cert_der` becoming `None`, not replacement of `cert_chain` or `acme_alpn_cert_der`). Every in-flight handshake during a certificate rollover fails client verification / decrypts garbage.
- **Minimal Exact Fix**:
  Store `cert_hash: [u8; 32]` in `HandshakeSlot` computed via `sym.sha256(&scratch.buf[..cert_len])` at `handshake.rs:516`. In `emit_server_flight` (`handshake.rs:721`), re-hash `&scratch.buf[cert_start..cert_start + cert_len]` and verify equality with `self.cert_hash`; on mismatch, abort cleanly with `Err(TlsError::HandshakeFailure)` (or `CryptoFault`).

---

### `DIFF-5-06` — [HIGH] [REMOVE] Low-Order X25519 Peer Public Keys Map to `internal_error` (80) Instead of `illegal_parameter` (47) on Silicon & Simulator Backends

- **Locations**:
  - `crates/tls-slim/src/handshake.rs:559-562, 585-589`
  - `crates/tls-slim/src/lib.rs:105-113` (`From<CryptoError> for TlsError`)
  - Backend callers: `crates/bao1x-x25519-trng/src/engine.rs:325-327`, `crates/bao-sim-host/src/bio_sim_model.rs:404-406`
- **BoringSSL Reference**:
  - `ssl/ssl_key_share.cc:168-173` (`!X25519(...)` -> `*out_alert = SSL_AD_ILLEGAL_PARAMETER;`)
  - `crypto/curve25519/curve25519.cc:2256-2263` (`X25519` returns 0 on all-zero shared secret via `CRYPTO_memcmp`)
- **Concrete Failure Scenario**:
  Both Baochip-1x's silicon X25519 driver (`bao1x-x25519-trng`) and host simulator (`BioCryptoSim`) detect the all-zero X25519 shared secret in constant time and return `CryptoPoll::Ready(Err(CryptoError::InvalidInput))`. In `tls-slim/src/handshake.rs:588`, `e.into()` converts `CryptoError::InvalidInput` into `TlsError::CryptoFault` -> alert **`80` (`internal_error`)**, bypassing the `shared.ct_eq(&[0u8; 32])` check at line 595 entirely. Consequently, any peer sending a low-order X25519 point (e.g., `[0u8; 32]`) receives `internal_error` (80) instead of RFC 8446 / BoringSSL `illegal_parameter` (47).
- **Minimal Exact Fix**:
  In `HandshakeSlot::poll_waiting_crypto` (`handshake.rs:559` and `585`), explicitly match `CryptoError::InvalidInput`:
  ```rust
  Err(CryptoError::InvalidInput) => {
      self.cancel(x25519, p256);
      return Err(TlsError::IllegalParameter);
  }
  ```
  Retain the constant-time `bool::from(shared.ct_eq(&[0u8; 32]))` check at `handshake.rs:595` as defense-in-depth for any backend returning raw `[0u8; 32]`.

---

### `DIFF-5-07` — [HIGH] [REMOVE] Incomplete Secret & Plaintext Zeroization Across `ServerConfig`, `BaoWebServer`, `HandshakeSlot`, `RecordScratch`, `EstablishedState`, and Stack Temporaries

- **Locations**:
  1. **By-value `Copy` `ticket_key` copied onto stack every tick**: `crates/tls-slim/src/lib.rs:116-123` (`#[derive(Clone, Copy)] pub struct ServerConfig<'a> { pub ticket_key: Option<[u8; 16]>, ... }`) + `crates/bao-server/src/lib.rs:1145` (`ticket_key: self.ticket_key` copied to stack in `drive_handshake` without zeroization).
  2. **Duplicate unzeroized `ticket_key` & `Debug` exposure in `bao-server`**: `crates/bao-server/src/lib.rs:94, 105, 170, 241-251` (`BaoWebServer` keeps both `self.ticket_key` and `self.config.ticket_key`; `rotate_ticket_key` and `set_ticket_key` overwrite without volatile `zeroize`, leak stack `key`, and leave stale `self.config.ticket_key` forever in RAM; neither `BaoWebServer` nor `BaoServerConfig` implements `Drop`; `BaoServerConfig` at `crates/bao-server/src/config.rs:57` derives `Debug`, exposing `ticket_key` and `random_seed` in plaintext logs).
  3. **`HandshakeSlot::transcript` (`Sha256`) never zeroized**: `crates/tls-slim/src/handshake.rs:1017-1026` (`clear_secrets()` omits `self.transcript.zeroize()`, even though `Sha256::zeroize()` was implemented at `sha256.rs:71-76` specifically for `PRO-04-06`!). Also `trunc_hash: Sha256` at `handshake.rs:426-428` is never zeroized.
  4. **Unzeroized stack copies of `early_secret`, `psk`, and secret MACs**:
     - `crates/tls-slim/src/handshake.rs:419, 449-464`: `if let Some((idx, mut early, use_dhe)) = psk_selected` *copies* `[u8; 32]` out of `psk_selected`, so `zeroize(&mut early)` never scrubs the 32-byte `early_secret` still residing in `psk_selected` on the stack!
     - `crates/tls-slim/src/handshake.rs:1127-1129`: `try_open_ticket` returns `psk: [u8; 32]` by value, leaving the inner stack local unzeroized.
     - `crates/tls-slim/src/handshake.rs:441, 834`: secret expected PSK binder / ClientFinished MAC `expected` is not zeroized on mismatch.
     - `crates/tls-slim/src/handshake.rs:641, 776`: `self.early_secret` and `self.server_hs_secret` remain live in `HandshakeSlot` until `ClientFinished` instead of being zeroized immediately after their last use.
  5. **Server-wide `RecordScratch` retains decrypted plaintext across connections**:
     - `crates/tls-slim/src/handshake.rs:714-775` (`emit_server_flight` never zeroizes `scratch.buf[..pt_len]` on success or errors at lines 721, 728, 749, 774).
     - `crates/tls-slim/src/handshake.rs:811-873` (`process_client_finished` never zeroizes `scratch.buf[..ct_len]` on `strip_inner_plaintext` error, alert/length/MAC errors, or normal completion).
     - `crates/tls-slim/src/lib.rs:357-364, 373-409` (`EstablishedConn::decrypt_record` skips `zeroize(&mut scratch.buf[..ct_len])` on ALL `CT_HANDSHAKE`/`KeyUpdate` returns and on `CT_ALERT` `CloseNotify`/`PeerAlert`/`IllegalParameter`).
     - `crates/bao-server/src/lib.rs:1445-1477` (`bao-server` never scrubs `self.record_scratch.buf[..len]` after `handle_decrypted_http`, leaving Connection A's decrypted HTTP credentials/cookies/bodies resident in shared RAM indefinitely).
  6. **`EstablishedState` plaintext HTTP buffers unzeroized on drop/eviction**: `crates/bao-server/src/conn.rs:230-256` (`EstablishedState` has no `Drop` impl to zeroize `rx_http` or `TxStream::Dynamic { data, .. }` on close, abort, timeout, or LRU eviction).
- **BoringSSL Reference**: `crypto/mem.cc:247-262, 307-317` (`OPENSSL_free` calls `OPENSSL_cleanse` on every freed object, covering `TicketKey`, `SSL_HANDSHAKE`, `SSL3_STATE`, `SSLSession`, `EVP_MD_CTX`, `BUF_MEM`, and `Array<uint8_t>`).
- **Minimal Exact Fix**:
  1. Change `ServerConfig::ticket_key` to `Option<&'a [u8; 16]>`.
  2. In `BaoWebServer::new`, move/zeroize `config.ticket_key` so only `self.ticket_key` holds it; implement `Drop` for `BaoWebServer`, `BaoServerConfig`, and `EstablishedState` (using `tls_slim::sha256::zeroize`); zeroize previous key and stack `key` in `rotate_ticket_key`/`set_ticket_key`; replace `#[derive(Debug)]` on `BaoServerConfig` with a manual impl redacting `ticket_key` and `random_seed`.
  3. Call `self.transcript.zeroize()` in `HandshakeSlot::clear_secrets()`; zeroize `trunc_hash`, `expected` (lines 441, 834), `self.early_secret` (line 641), `self.server_hs_secret` (line 776); write `early` directly into `self.early_secret` instead of `psk_selected: Option<(u16, [u8; 32], bool)>`; pass `&mut [u8; 32]` out-param into `try_open_ticket`.
  4. Zeroize `scratch.buf[..pt_len]` / `scratch.buf[..ct_len]` on *all* exits of `emit_server_flight`, `process_client_finished`, non-`AppData` branches of `decrypt_record`, and immediately after `handle_decrypted_http` in `bao-server/src/lib.rs`.

---

### `DIFF-5-08` — [MEDIUM] [REMOVE] Parallel P-256 Launch Before X25519 Validation + Swallowed `CryptoError::QueueFull` Breaks Early Shedding & Amplifies BIO DoS

- **Locations**:
  - `crates/tls-slim/src/handshake.rs:512-579, 624-635`
  - `crates/bao-server/src/lib.rs:1217-1225`
- **BoringSSL Reference**: `ssl/tls13_server.cc:826, 1141` (BoringSSL completes `resolve_ecdhe_secret` / X25519 validation *before* `do_send_server_certificate_verify` invokes `ssl_private_key_sign`).
- **Concrete Failure / DoS Scenario**:
  1. **Low-order X25519 -> P-256 signing amplification**: Launching `p256.submit_p256_sign` in parallel with `x25519.submit_x25519` allows an unauthenticated attacker sending trivial low-order X25519 points (`[0u8; 32]`, etc.) to trigger full P-256 ECDSA signing operations using the long-term server private key on every bogus `ClientHello`, wasting BIO capacity and competing with legitimate handshakes.
  2. **Dead early-shedding path & `JobId(0)` aliasing**: `poll_waiting_crypto` catches `Err(CryptoError::QueueFull) => {}` (lines 558, 573) and returns `Ok(HandshakePoll::PendingX25519(JobId(0)))` / `PendingP256Sign(JobId(0))`. As a result, `bao-server`'s `Err(TlsError::CryptoBusy)` early-shedding handler (`bao-server/src/lib.rs:1217-1225`) is **never reached** when `submit_x25519` or `submit_p256_sign` saturates: excess handshakes pin `HandshakeSlot`s, hold unzeroized `server_sk` in RAM, and busy-retry every tick until the 3 s timeout (and `JobId(0)` conflates "not submitted" with a real `JobId`).
- **Minimal Exact Fix**:
  1. Propagate `Err(CryptoError::QueueFull)` as `Err(TlsError::CryptoBusy)` in `poll_waiting_crypto` (lines 558, 573) so `HandshakeSlot::poll` cancels any sibling job, zeroizes `server_sk`, and lets `bao-server` shed immediately.
  2. Either run X25519 before P-256 signing (matching BoringSSL) or, to safely retain Baochip-1x's X25519||P-256 latency overlap, reject all 12 RFC 7748 Curve25519 small-order `u`-coordinates (after masking bit 255) in constant time inside `process_client_hello` *before* generating keys or launching P-256 signing.

---

### `DIFF-5-09` — [MEDIUM] [REMOVE] Missing ECDSA `(r, s)` Range Validation at `AsyncP256Sign` Boundary & Missing Non-Empty Certificate Entry Check

- **Locations**:
  - `crates/tls-slim/src/handshake.rs:616-619, 723-740, 981-1013`
  - `crates/bao-traits/src/lib.rs:216-243` (`ecdsa_raw64_to_der`)
- **BoringSSL Reference**:
  - `crypto/ecdsa/ecdsa_asn1.cc:271-293` + `crypto/fipsmodule/ecdsa/ecdsa.cc.inc` (`1 <= r < n` and `1 <= s < n` guaranteed before DER encoding)
  - `ssl/ssl_privkey.cc:187-192` (verifies leaf credential key is EC P-256 matching `ecdsa_secp256r1_sha256`)
  - `ssl/tls13_both.cc:199` (forbids 0-length `CertificateEntry.cert_data`)
- **Concrete Failure Scenario**:
  1. While `ecdsa_raw64_to_der` produces strictly canonical ASN.1 DER (minimal leading zeros, `0x00` positive sign pad, single-byte length `<= 70 < 0x80`, bounded `<= 72` B), `tls-slim/src/handshake.rs:616` accepts *any* `[u8; 64]` returned by `AsyncP256Sign::poll_p256_sign` without checking `1 <= r < n` and `1 <= s < n` (where `n` is the P-256 group order). A fault-injected or defective hardware signer yielding `r == 0`, `s == 0`, or `>= n` causes `tls-slim` to emit an invalid `CertificateVerify` signature on the wire instead of failing closed with `TlsError::CryptoFault`.
  2. `write_certificate_message` (`handshake.rs:981`) checks `certs.is_empty()` but allows an individual empty slice (`cert.is_empty()`), which would emit an illegal 0-length `cert_data` entry violating RFC 8446 §4.4.2.
- **Minimal Exact Fix**:
  1. In `handshake.rs:616`, verify both 32-byte big-endian halves satisfy `1 <= x < P256_ORDER` (constant-time non-zero and `< n` check); on failure, cancel and return `Err(TlsError::CryptoFault)`.
  2. In `write_certificate_message` (`handshake.rs:985`), return `Err(TlsError::HandshakeFailure)` if any `cert.is_empty()` or `cert.len() > 0x00ff_ffff`.
  3. At certificate installation (`CertStore::set_chain` / `BaoWebServer::install_cert_chain`), verify the leaf X.509 SPKI matches `p256.public_key_sec1()`.

---

### `DIFF-5-10` — [MEDIUM] [REMOVE] Multi-PSK Trial Decryption Loop (`MAX_PSK_OFFERS = 4`) Causes 4× Symmetric CPU Amplification vs. BoringSSL

- **Locations**: `crates/tls-slim/src/handshake.rs:430-459`, `crates/tls-slim/src/parse.rs:20`
- **BoringSSL Reference**: `ssl/tls13_server.cc:532-537` (`// We only consider the first PSK for session resumption.`)
- **Concrete Failure / DoS Scenario**:
  BoringSSL only attempts stateless ticket decryption on PSK index `0`. `tls-slim` loops over up to `MAX_PSK_OFFERS = 4` PSK identities, executing `try_open_ticket` (which invokes `SymCrypto::aes128_gcm_decrypt_in_place` — performing a full AES-128 key schedule expansion + GHASH subkey `H` initialization + GCM tag check from scratch on every call) up to 4 times per unauthenticated `ClientHello`. An attacker stuffing 4 bogus 76-byte PSK identities amplifies per-packet symmetric crypto work 4× compared to BoringSSL.
- **Minimal Exact Fix**:
  Keep full syntax validation of all offered identities/binders in `parse_client_hello`, but in `process_client_hello` (`handshake.rs:430`), only attempt `try_open_ticket` on `parsed.psk_offers[0]` (index `0`), matching BoringSSL `tls13_server.cc:532-537`.

---

### `DIFF-5-11` — [MEDIUM] [REMOVE] Unauthenticated Plaintext `CT_ALERT` Accepted in `AwaitClientFinished`, `alert_to_send()` Ignored, and Missing Encrypted Fatal Alerts in `bao-server`

- **Locations**:
  - `crates/tls-slim/src/handshake.rs:280-286, 326-328, 812-817`
  - `crates/bao-server/src/lib.rs:1244-1268, 1517-1520`
- **BoringSSL Reference**:
  - `ssl/tls13_server.cc:1289-1293` + `ssl/tls_record.cc:182-193, 214-218` (once `client_handshake_secret` is active, plaintext alerts fail `Open` with `SSL_AD_BAD_RECORD_MAC`)
  - `ssl/tls_record.cc:79-82` (unencrypted pre-version-negotiation alerts use record version `0x0301`)
  - `ssl/tls_record.cc:462-499` (validates alert level strictly; `*out_alert = 0` on fatal `PeerAlert` so fatal alerts are never reflected)
  - `ssl/tls13_both.cc:431` (sends encrypted fatal alert before closing on `ClientFinished` / post-handshake errors)
- **Concrete Failure Scenario**:
  1. In `AwaitClientFinished`, `tls-slim` accepts unauthenticated plaintext 2-byte `CT_ALERT` records with *any* `(level, desc)` byte pair (even invalid `level = 0` or `level = 255`), and in `process_client_finished:813`, encrypted `CT_ALERT` records also skip validating `level == 1 || level == 2`.
  2. `bao-server/src/lib.rs:1256` calls `tls_err.alert_description()` instead of `tls_err.alert_to_send()` (ignoring `PRO-03-06` and risking reflecting fatal `internal_error` on `PeerAlert`) and writes record version `0x0303` before version negotiation instead of BoringSSL's `0x0301`.
  3. On `AwaitClientFinished` errors (`flight_sent == true`) and on *all* `EstablishedConn::decrypt_record` errors (`bao-server/src/lib.rs:1517-1520`), `bao-server` transmits **no encrypted fatal alert** and abruptly TCP-RSTs, diverging from RFC 8446 §6.2 and BoringSSL.
- **Minimal Exact Fix**:
  1. In `handshake.rs:280-286`, reject plaintext `CT_ALERT` in `AwaitClientFinished` with `BadRecordMac` (matching BoringSSL; or if preserving plaintext ServerHello-rejection tolerance, strictly require `buf[0] == 2`); in `handshake.rs:813`, validate `level == 1 || level == 2` (else `IllegalParameter`).
  2. In `bao-server/src/lib.rs:1248-1259`, gate alert transmission on `if let Some(desc) = tls_err.alert_to_send()` and use record version `[0x03, 0x01]` before `ServerHello`.
  3. Expose `EstablishedConn::encrypt_fatal_alert(&mut self, desc: u8, tx_out: &mut [u8], sym: &dyn SymCrypto)` (and a handshake-key equivalent on `HandshakeSlot`) and transmit encrypted fatal alerts when `tls_err.alert_to_send()` is `Some(desc)` before closing.

---

### `DIFF-5-12` — [MEDIUM] [REMOVE] `KeyUpdate` Reply Encryption Failure Silently Swallowed in `bao-server`

- **Location**: `crates/bao-server/src/lib.rs:1485-1505`
- **BoringSSL Reference**: `ssl/tls13_both.cc:733-736` (`if (key_update_request == SSL_KEY_UPDATE_REQUESTED && !tls13_add_key_update(...)) return false;` terminates the connection immediately on error)
- **Concrete Failure Scenario**:
  When a peer requests a `KeyUpdate` reply (`reply_requested == true`), `bao-server` executes `state.conn.encrypt_key_update(false, &mut self.record_scratch.buf, sym).ok()`. If `encrypt_key_update` returns `Err(SequenceOverflow | CryptoFault | UnexpectedMessage)`, the error is silently dropped: the server does not send the requested `KeyUpdate`, does not rotate its write traffic key, and leaves the connection open in violation of RFC 8446 §4.6.3.
- **Minimal Exact Fix**:
  Replace `.ok()` with explicit `match`: on `Err(_)`, immediately call `self.abort_established(idx)` and return.

---

### `DIFF-5-13` — [MEDIUM] [REMOVE] ~4.7 KiB Stack Frame Spike in `HandshakeEntry::reset()` on RV32IMAC

- **Location**: `crates/bao-server/src/conn.rs:38, 48` (`*self.slot = HandshakeSlot::new();`)
- **BoringSSL Reference**: N/A (Baochip-1x RV32IMAC bare-metal stack-safety invariant)
- **Concrete Failure Scenario**:
  `HandshakeSlot` is ~4,744 bytes and implements `Drop`. Evaluating `*self.slot = HandshakeSlot::new()` must materialize a 4.7 KiB temporary on the stack before running `drop_in_place` on the old slot and copying into the heap `Box`. Executed deep in `poll_step_inner -> step_https_slot -> drive_handshake -> abort_handshake_error -> cancel_and_free -> reset`, this spikes RV32IMAC stack depth by ~4.7 KiB on every handshake allocation and teardown, risking stack overflow on bare-metal 8–16 KiB stacks.
- **Minimal Exact Fix**:
  Add `pub fn reset(&mut self)` to `HandshakeSlot` (calling `self.clear_secrets()`, zeroing `self.buf` and state fields in place, and setting `self.state = HsState::AwaitClientHello`) and call `self.slot.reset()` in `HandshakeEntry::reset()`.

---

### `DIFF-5-14` — [LOW] [REMOVE] Short-Record Pre-MAC `DecryptError`, Record Alert Code, & TLS 1.3 Warning Alert Divergences vs. BoringSSL

- **Locations**:
  - `crates/tls-slim/src/lib.rs:283-285` (`rec_len < 17` -> `DecodeError` (50))
  - `crates/tls-slim/src/handshake.rs:292-294` (`rlen == 16` -> `DecryptError` (51) *before* AEAD tag verification)
  - `crates/tls-slim/src/lib.rs:541-543` (`strip_inner_plaintext` all-zero -> `UnexpectedMessage` (10))
  - `crates/tls-slim/src/lib.rs:362` (unknown TLS 1.3 warning alert `(1, desc != 0)` -> `PeerAlert`, `alert_to_send() == None`; `(1, 90)` `user_canceled` fatal)
  - `crates/tls-slim/src/handshake.rs:217, 232` (`ch_len > MAX_HANDSHAKE_BUF` -> `RecordOverflow` (22))
  - `crates/tls-slim/src/lib.rs:382-384` (`KeyUpdate` `req > 1` -> `IllegalParameter` (47))
- **BoringSSL References**:
  - `ssl/tls_record.cc:182-193, 220-228` & `ssl/ssl_aead_ctx.cc:239-245`: `rec_len < 16` -> `SSL_AD_BAD_RECORD_MAC` (20); `rec_len == 16` runs AEAD authentication *first* (forged tag -> `BAD_RECORD_MAC` (20); valid tag on 0-byte inner plaintext -> `DECRYPT_ERROR` (51)); all-zero inner plaintext -> `DECRYPT_ERROR` (51).
  - `ssl/tls_record.cc:462-488`: in TLS 1.3, `(1, 0)` is `close_notify`, `(1, 90)` (`user_canceled`) is discarded (up to `kMaxWarningAlerts = 4`), and any other `(1, desc)` sends `SSL_AD_DECODE_ERROR` (50).
  - `ssl/s3_both.cc:433-436`: oversized handshake message sends `SSL_AD_ILLEGAL_PARAMETER` (47).
  - `ssl/tls13_both.cc:721-725`: invalid `KeyUpdateRequest > 1` sends `SSL_AD_DECODE_ERROR` (50) (note: RFC 8446 §4.6.3 specifies `illegal_parameter` (47)).
- **Concrete Failure Scenario**:
  1. Pre-MAC `rlen == 16` -> `DecryptError` (`handshake.rs:292`) and `rec_len < 17` -> `DecodeError` (`lib.rs:283`) diverge from BoringSSL's AEAD-first verification order, allowing a peer/test suite (such as BoringSSL's `bogo` runner) to distinguish forged 16-byte records from forged 17-byte records without MAC verification.
  2. Non-`close_notify` TLS 1.3 warning alerts `(1, other)` suppress outgoing `decode_error` alerts because `PeerAlert` maps to `alert_to_send() == None`.
- **Minimal Exact Fix**:
  In both `lib.rs:283` and `handshake.rs:289`, reject only `rec_len < 16` with `BadRecordMac`, allow `rec_len == 16` (`ct_len == 0`) through `aes128_gcm_decrypt_in_place` so forged tags return `BadRecordMac` and only authenticated 0-byte plaintexts fail `strip_inner_plaintext`; map `(1, other)` warning alerts (except `close_notify`) to `DecodeError` (or discard up to 4 `user_canceled` alerts to match BoringSSL `tls_record.cc:475-487`). (For `strip_inner_plaintext` `UnexpectedMessage` and `KeyUpdate` `IllegalParameter`, note `tls-slim` follows RFC 8446 §5.4 / §4.6.3 verbatim, while BoringSSL sends `DECRYPT_ERROR` / `DECODE_ERROR` — align only if strict `bogo` compatibility is desired.)

---

### `DIFF-5-15` — [LOW] [REMOVE] Uncapped `ClientHello` Fragment Count (4,096 × 1-Byte Records), Unnecessary `NewSessionTicket` Issuance Without `psk_key_exchange_modes`, & Public `hkdf_expand_label` Panic/Overflow Guard

- **Locations**:
  - `crates/tls-slim/src/handshake.rs:183-249` (up to 4,096 1-byte TLS handshake records accepted for one `ClientHello`)
  - `crates/tls-slim/src/handshake.rs:856-869` (emits `NewSessionTicket` even when client never offered `psk_key_exchange_modes`)
  - `crates/tls-slim/src/sha256.rs:217-220` (`pub fn hkdf_expand_label` uses `assert!(label.len() + context.len() <= 85)` with unchecked 32-bit `usize` addition)
  - `crates/tls-slim/src/handshake.rs:985-987` (`entries_len += 3 + cert.len() + 2` unchecked `usize` addition)
- **BoringSSL Reference**:
  - `ssl/tls13_server.cc:161-172` (never emits `NewSessionTicket` if `!hs->accept_psk_mode`)
  - `ssl/tls13_enc.cc:101-120` (`hkdf_expand_label` returns `bool` failure instead of panicking)
- **Concrete Failure Scenario**:
  1. An attacker can split a 4 KiB `ClientHello` across 4,096 1-byte TLS records (24.5 KiB on wire), amplifying deframer loop overhead.
  2. Clients omitting `psk_key_exchange_modes` still trigger `build_new_session_ticket` (1 HKDF + 1 CSPRNG draw + 2 AES-GCM encryptions + 123 B TX) for tickets the client cannot use.
  3. External callers of `pub mod sha256::hkdf_expand_label` passing oversized slices hit a panic (or unchecked addition wrap on 32-bit `usize` if `label.len() + context.len()` wraps). Internal `tls-slim` callers only pass static labels (`<= 12` B) and contexts (`<= 32` B), so wire inputs cannot trigger this panic.
- **Minimal Exact Fix**:
  1. Add a `u8` fragment counter in `HandshakeSlot` capping `ClientHello` record fragments at e.g. `MAX_CH_FRAGMENTS = 16` (returning `UnexpectedMessage` if exceeded).
  2. Save `HS_FLAG_CLIENT_ACCEPTS_PSK_DHE` from `parsed.psk_dhe_ke` and gate `build_new_session_ticket` (`handshake.rs:856`) on it.
  3. Use `label.len().checked_add(context.len()).is_some_and(|n| n <= 85)` in `hkdf_expand_label` (or make `sha256` `pub(crate)` if only tests need it) and `checked_add` in `write_certificate_message`.

---

## Part 2: JUSTIFIED DIFFERENCES (Safe, Intentional Baochip-1x Choices)

| ID | Area | `tls-slim` / `bao-server` Behavior | BoringSSL Reference | Justification & Invariants Preserved |
| --- | --- | --- | --- | --- |
| **`JUST-5-01`** | Cipher/Group/Auth Scope | TLS 1.3-only, single suite `TLS_AES_128_GCM_SHA256`, `X25519`-only (skips PQ/unknown shares), `ecdsa_secp256r1_sha256`-only, no client auth (mTLS), no 0-RTT, no ECH, no HRR (`lib.rs:5-10`, `handshake.rs:474, 825`) | `ssl_key_share.cc:348-391`, `tls13_server.cc:427-897, 1356-1422` | Eliminates legacy TLS 1.0–1.2/CBC/RSA/0-RTT replay attack surface and fits Baochip-1x flash/RAM. Modern browsers always offer `X25519` alongside PQ. Unsolicited client `Certificate`/`CertificateVerify` messages are rejected with `UnexpectedMessage` (`handshake.rs:825`), matching `tls13_server.cc:1452`. |
| **`JUST-5-02`** | 4 KiB Handshake & Record Reassembly Caps | `MAX_HANDSHAKE_BUF = 4096` (`handshake.rs:27`), `MAX_TLS_RECORD_REASM = 4096` (`conn.rs:21`, `bao-server/src/lib.rs:1423`) | `handshake.cc:138` (16 KiB), `tls_record.cc:133` (16,640 B) | Necessary to fit 16 `HandshakeSlot`s (~74 KiB) + 128 HTTPS connections inside the 1.2 MiB hard RAM cap; holds PQ `X25519MLKEM768` ClientHellos (~1.5–2.5 KiB) and `MAX_HTTP_RX_BYTES = 2560`. `EstablishedConn::decrypt_record` itself supports full 16,640 B records. |
| **`JUST-5-03`** | Single-Record `ClientFinished` & Post-Handshake `KeyUpdate` | Requires 36-byte `ClientFinished` and 5-byte `KeyUpdate` to arrive unfragmented in single records; rejects 0-byte `CT_HANDSHAKE` records (`handshake.rs:822-830`, `lib.rs:373-409`) | `s3_both.cc:380-462`, `s3_pkt.cc:261-265` | Keeps `EstablishedConn` at 144 B with zero per-connection handshake reassembly buffer. All real TLS 1.3 clients emit 36 B `Finished` and 5 B `KeyUpdate` unfragmented; rejecting 0-byte `CT_HANDSHAKE` records strictly follows RFC 8446 §5.1. |
| **`JUST-5-04`** | Tighter Anti-DoS Limits | `MAX_PEER_KEY_UPDATES = 4` lifetime cap (`lib.rs:28, 385`), `MAX_CONSECUTIVE_EMPTY_TLS_RECORDS = 4` in `bao-server` (`config.rs:32`, `lib.rs:1454`), max 1 CCS (`handshake.rs:274`), non-resettable 3 s handshake & header timeouts (`net_pool.rs:63`, `config.rs:30`) | `tls13_both.cc:41` (32 consecutive KeyUpdates), `tls_record.cc:34, 158, 234` (32 empty/CCS records) | Protects the 350 MHz single-core RV32IMAC server from HKDF KeyUpdate floods, CCS floods, empty-record keep-active pinning, and slowloris attacks without breaking legitimate short-lived HTTP/1.1 clients. |
| **`JUST-5-05`** | Unexpanded 16 B Traffic Keys in `EstablishedConn` | Stores raw 16 B keys + 12 B IVs (144 B struct) and calls one-shot `SymCrypto::aes128_gcm_*` per record (`lib.rs:192-205`) | `ssl_aead_ctx.cc:116-123` (caches expanded AES round keys + GHASH tables) | Saves ~45–60 KiB RAM across 128 connections; `Zkne` AES-128 key expansion is fast on silicon, and `bao-server` bounds each slot to 1 decrypted record per round-robin tick. |
| **`JUST-5-06`** | Single AES-128-GCM Ticket Only on Full Handshakes | Issues 1 AEAD (`AES-128-GCM` + `TICKET_AAD`) ticket only on full handshakes (no renewal chaining); omits unused 0-RTT `ticket_age_skew` rejection (`handshake.rs:856, 1041-1133`) | `tls13_server.cc:180-261` (2 tickets, renewed on resumption), `ssl_session.cc:359-406` (AES-CBC + HMAC) | AEAD tickets eliminate CBC padding oracles and reuse hardware AES-128-GCM; suppressing NST on resumed handshakes prevents unbounded ticket-renewal chaining (`PRO-02-02`). BoringSSL likewise ignores `ticket_age_skew` for 1-RTT resumption (`tls13_server.cc:726`). *(Ticket-key rotation is tracked separately in `DIFF-5-04`.)* |
| **`JUST-5-07`** | `zeroize` + `subtle` (`core_hint_black_box`) with `#![forbid(unsafe_code)]` | Uses `zeroize 1.9` volatile writes + compiler fence and `subtle 2` with `core_hint_black_box` (`Cargo.toml:9-10`, `sha256.rs:273-281`) | `crypto/mem.cc:307-317, 333-343` (`OPENSSL_cleanse` inline asm + `CRYPTO_memcmp`) | Achieves equivalent anti-DSE and anti-branch-optimization guarantees on RV32IMAC while enforcing `#![forbid(unsafe_code)]` across `tls-slim` and `bao-server`. *(Missing call sites are tracked in `DIFF-5-07`.)* |
| **`JUST-5-08`** | Native Poll-Driven Async X25519 & P-256 Offload + Bounded `HandshakePool` | Non-blocking `HandshakePoll::{PendingX25519, PendingP256Sign}` with fixed 16-slot `HandshakePool` (`handshake.rs:41-56`, `conn.rs:78-151`) | `ssl_privkey.cc:258-284` (async signing only; synchronous X25519) | Required to run 4-core BIO X25519 (~10.4 ms/batch-4) and P-256 (~2.0 ms) without blocking the single-threaded `smoltcp` event loop; bounded pool prevents RAM exhaustion. *(Swallowed `QueueFull` & low-order P-256 launch are tracked in `DIFF-5-08`.)* |
| **`JUST-5-09`** | Post-AEAD Variable-Time Trailing-Zero Scan | `strip_inner_plaintext` (`lib.rs:536-545`) scans backwards until non-zero byte *after* AEAD tag succeeds | `tls_record.cc:220-228` (`do { ... } while (type == 0);`) | Matches BoringSSL's exact post-AEAD scan; because GCM authentication succeeds before scanning, no unauthenticated padding oracle exists. |
| **`JUST-5-10`** | Strict `PskBinderEntry` Length `>= 32` at Parse Time | `parse.rs:333-335` rejects binder length `< 32` with `DecodeError` | `extensions.cc:2115-2116` (checks `> 0` at parse, `== verify_data_len` at verify) | Enforces RFC 8446 §4.2.11 (`opaque PskBinderEntry<32..255>`) early before any crypto executes. |

---

## Part 3: Exhaustive Verification Matrices

### A. Constant-Time & Timing-Oracle Matrix
| Check / Primitive | Location | Implementation | Verdict |
| --- | --- | --- | --- |
| X25519 all-zero shared secret | `handshake.rs:595` | `bool::from(shared.ct_eq(&[0u8; 32]))` (`subtle` + `core_hint_black_box`) | **CT OK** (but see `DIFF-5-06` for `InvalidInput` mapping) |
| PSK binder verification | `handshake.rs:444` | `ct_eq(offer.binder, &expected)` (`subtle::ConstantTimeEq`) | **CT OK** (wire length public, matches `extensions.cc:2210`) |
| `ClientFinished` MAC verification | `handshake.rs:836` | `ct_eq(&scratch.buf[4..36], &expected)` (`subtle::ConstantTimeEq`) | **CT OK** (matches `tls13_both.cc:426` / `cbs.cc:80`) |
| AES-128-GCM record & ticket tag | `bao1x-zkne-sym/src/gcm.rs:128,158` | `ct_eq_16` (`subtle::ConstantTimeEq`), tag verified *before* CTR decrypt | **CT OK** (encrypt-then-MAC; no plaintext release on forgery) |
| Ticket version/expiry checks | `handshake.rs:1113-1126` | Run strictly *after* AES-128-GCM authentication succeeds | **No oracle** (but see `DIFF-5-10` 4× PSK loop) |
| TLS 1.3 inner zero padding | `lib.rs:536-545` | Run strictly *after* AES-128-GCM authentication succeeds | **Matches BoringSSL** (`tls_record.cc:220-228`; see `DIFF-5-14` for `rlen == 16`) |
| SHA-256 compression & HMAC | `sha256.rs:102-199` | Pure ARX (`rotate_right`, `^`, `&`, `wrapping_add`); public loop indices only | **CT OK** (branches only on public lengths) |
| ECDSA DER serialization | `bao-traits/src/lib.rs:216-243` | Variable-time leading-zero strip on *public* signature `(r, s)` | **OK** (public data; matches BoringSSL `BN_marshal_asn1`) |

### B. Secret Zeroization Lifecycle Matrix
| Lifecycle Path | `HandshakeSlot` secrets | `HandshakeSlot::transcript` | `EstablishedConn` keys/secrets | `RecordScratch` / `rx_http` / `TxStream::Dynamic` | `ticket_key` (`ServerConfig` / `BaoWebServer`) |
| --- | --- | --- | --- | --- | --- |
| Normal handshake completion | Cleared (`handshake.rs:872` + `Drop`), **GAP**: `psk_selected`, `trunc_hash` | **GAP** (`DIFF-5-07`) | Moved to `EstablishedState` | **GAP** (`emit_server_flight`, `process_client_finished`) | **GAP** (stack copy in `drive_handshake`) |
| Wire / protocol / crypto error | Cleared (`feed_wire:174`, `poll:372`, `cancel_and_free`) | **GAP** (`DIFF-5-07`) | Dropped -> zeroized (`lib.rs:524`) | Partial (**GAP** on `CT_ALERT`/`CT_HANDSHAKE`/`process_client_finished`) | **GAP** (stack copy in `drive_handshake`) |
| Handshake 3 s timeout / peer RST/FIN | Reconciled (`bao-server/src/lib.rs:896`) -> `cancel_and_free` (cancels BIO jobs + `clear_secrets`) | **GAP** (`DIFF-5-07`) | N/A | N/A | N/A |
| Established close / abort / timeout / LRU eviction | N/A | N/A | `reconcile_https_slots` / `abort_established` -> `EstablishedConn::drop` zeroizes all 6 arrays | **GAP** (`RecordScratch` after `AppData`, `EstablishedState` has no `Drop` for `rx_http`/`TxStream::Dynamic`) | N/A |
| Ticket key rotation / server drop | `HandshakePool` drop -> `HandshakeSlot::drop` | **GAP** (`DIFF-5-07`) | `https_slots` drop -> `EstablishedConn::drop` | `RecordScratch::drop` zeroizes on server drop | **GAP** (old key, stack local, `config.ticket_key`, no `Drop`, `Debug` leak) |

### C. Panic-Freedom & 32-bit `usize` Wire-Input Matrix
| Module / Function | Untrusted Wire Slice Bounds | 32-bit `usize` Arithmetic | `unwrap`/`expect`/`assert` | Verdict |
| --- | --- | --- | --- | --- |
| `tls-slim/src/lib.rs` (`decrypt_record`, `strip_inner_plaintext`, `encrypt_record_with_key`) | All bounded by `MAX_TLS_CIPHERTEXT = 16640 <= RECORD_SCRATCH_LEN = 16896` and `wire.len() >= total` | `5 + rec_len <= 16645`; `client_seq == u64::MAX` checked | None | **Zero-panic on wire inputs** |
| `tls-slim/src/parse.rs` (`Reader`, `parse_client_hello`) | Every `take(n)` checks `self.remaining() < n` before `self.pos + n` | `ext_start_in_msg + exts.pos <= ch_msg.len()`; no overflow | None | **Zero-panic** (but $O(N^2)$ CPU DoS: `DIFF-5-02`) |
| `tls-slim/src/handshake.rs` (`feed_wire_inner`, `poll`, encoders) | `bl + take <= MAX_HANDSHAKE_BUF (4096)`; `sid_len <= 32`; `sh_len <= 128 <= 144`; `ee_len <= 23 <= 32` | `write_certificate_message` `entries_len +=` unchecked (trusted config; `DIFF-5-15`) | None on wire paths | **Zero-panic on wire inputs** |
| `tls-slim/src/sha256.rs` (`Sha256`, `hmac_sha256`, `hkdf_expand_label`) | `buf_len < 64` invariant preserved; `msg.len() <= 128` fits `[0u8; 192]` | `hkdf_expand_label` `assert!(label.len() + context.len() <= 85)` (`pub` API only, `DIFF-5-15`) | `data[..64].try_into().unwrap()` guarded by `while data.len() >= 64` | **Zero-panic on wire inputs** |
| `bao-traits/src/lib.rs` (`ecdsa_raw64_to_der`) | Max `r_len = 35`, `s_len = 35`, `seq_len <= 70`, total `<= 72 = out.len()` | Bounded constants `<= 72` | None | **Zero-panic** (missing `1 <= r,s < n` check: `DIFF-5-09`) |
| `bao-server/src/{lib.rs,conn.rs}` | Slice lengths checked against `IO_SCRATCH_LEN` / `RECORD_SCRATCH_LEN` / `MAX_FRAME_LEN = 1536`; `SharedCrypto` `RefCell` never re-entrantly borrowed | `saturating_*` used for timers/budgets; `advance_tx`/`advance` bounded | **INDIRECT PANIC**: infallible `Vec` allocs on 1.2 MiB capped heap (`DIFF-5-01`); 4.7 KiB stack spike in `reset()` (`DIFF-5-13`) | **FAILS under OOM (`DIFF-5-01`)** |
| Baochip-1x Silicon / RV32IMAC Errata | `#![forbid(unsafe_code)]`; no MMIO, `WFI`, `RRC_CR`, or unaligned pointer casts; all wire integers decoded via `from_be_bytes` | See `DIFF-5-13` (4.7 KiB RV32 stack spike) & `DIFF-5-15` | N/A | **No unsafe/errata hazards; fix stack spike (`DIFF-5-13`)** |
