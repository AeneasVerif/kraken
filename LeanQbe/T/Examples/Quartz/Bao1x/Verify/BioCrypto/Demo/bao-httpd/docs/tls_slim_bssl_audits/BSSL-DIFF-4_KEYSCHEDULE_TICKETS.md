# BSSL-DIFF-4 Security Audit: Key Schedule, HKDF, SHA-256, Session Tickets & PSK Resumption

**Auditor**: BSSL-DIFF-4 (Cryptographic Security Auditor)
**Target Crate**: `crates/tls-slim` (`sha256.rs`, `handshake.rs`, `lib.rs`, `parse.rs`) — strictly READ-ONLY audit
**Trusted Behavioral Reference**: Google BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`)
**Target Platform**: Baochip-1x (`riscv32imac-unknown-none-elf`, `#![no_std]`, `#![forbid(unsafe_code)]`)

---

## 1. Executive Summary

A line-by-line behavioral and cryptographic diff of `crates/tls-slim` against BoringSSL across SHA-256, HMAC-SHA256, HKDF, the full TLS 1.3 key schedule, transcript hashing, PSK resumption, binder verification, stateless session tickets, and secret zeroization identified **25 distinct behavioral differences**:

- **13 `REMOVE (Fix to match BoringSSL)` findings**:
  - **CRITICAL**: 0
  - **HIGH**: 4 (`DIFF-01`..`DIFF-04`)
  - **MEDIUM**: 4 (`DIFF-05`..`DIFF-08`)
  - **LOW**: 5 (`DIFF-09`..`DIFF-13`)
- **12 `JUSTIFIED DIFFERENCE` items** (`JDIFF-01`..`JDIFF-12`)

### Core Cryptographic Verdict
- **SHA-256, HMAC-SHA256, HKDF-Extract, HKDF-Expand-Label, and all TLS 1.3 key schedule labels/inputs** (`0` PSK vs real PSK `early_secret`, `res binder`, `derived`, `handshake_secret`, `c hs traffic`, `s hs traffic`, `master_secret`, `c ap traffic`, `s ap traffic`, `res master`, `resumption`, `traffic upd`, `finished`, `key`, `iv`, `make_nonce`, and truncated `ClientHello` binder hash range) match BoringSSL **byte-for-byte** for 1-flight `TLS_AES_128_GCM_SHA256` handshakes.
- **Major Security & Conformance Divergences**:
  1. `tls-slim` implements non-forward-secret **`psk_ke`** (PSK-only without X25519 DHE) via `ServerConfig::allow_psk_ke`, and `bao-server` enables `allow_psk_ke: true` by default — BoringSSL strictly enforces `psk_dhe_ke` ONLY.
  2. `tls-slim` emits `NewSessionTicket` **even when the client did not advertise `psk_dhe_ke`** (violating RFC 8446 §4.2.9 and failing BoGo `TLS13-ExpectNoSessionTicketOnBadKEMode-Server`).
  3. Stateless session tickets use **a single static AES-128-GCM key with random 96-bit nonces**, no key ID, no `current`/`prev` key rotation overlap, no invocation limit (NIST SP 800-38D §8.3), no stored `cipher_suite` or `ticket_lifetime`, and discard `_tkt_alpn` on open.
  4. `parse_client_hello` fails `pre_shared_key` extension ordering vs missing `psk_key_exchange_modes` alert precedence (failing BoGo `Resume-Server-PSKBinderFirstExtension`), and `acme-tls/1`-only `ClientHello`s when `acme_alpn_cert_der` is `None` fall through to `SelectedAlpn::None` and accept/emit tickets.
  5. Multiple **secret zeroization gaps** leave `ticket_key` (via `#[derive(Copy)] ServerConfig`), `early_secret` (via `Copy` `psk_selected` tuple), raw PSK (by-value return from `try_open_ticket`), and application secrets (by-value args to `EstablishedConn::new`) unscrubbed on the stack, plus unscrubbed `RecordScratch` / `HandshakeSlot::transcript` paths.

---

## 2. Full TLS 1.3 Key Schedule & Cryptographic Primitives Verification Matrix

Every primitive and derivation step was verified line-by-line against BoringSSL:

| # | Derivation / Primitive | `tls-slim` Reference | BoringSSL Reference | Byte-for-Byte Match? |
|---|---|---|---|---|
| 1 | `EMPTY_SHA256` & SHA-256 IV / `K[64]` | `sha256.rs:7-21, 35-38` | `crypto/fipsmodule/sha/sha256.cc.inc:45-52, 130-143` | **EXACT MATCH** |
| 2 | Streaming SHA-256 padding & 64-bit bit-length | `sha256.rs:45-152` | `crypto/fipsmodule/digest/md32_common.h:78-161` | **EXACT MATCH** |
| 3 | `HMAC-SHA256(key, msg)` (`key.len() > 64` hashed, `0x36`/`0x5c` pads) | `sha256.rs:156-199` | `crypto/fipsmodule/hmac/hmac.cc.inc:30-186` | **EXACT MATCH** |
| 4 | `HKDF-Extract(salt, ikm)` = `HMAC(key=salt, msg=ikm)` | `sha256.rs:202-204` | `crypto/fipsmodule/hkdf/hkdf.cc.inc:44-60` | **EXACT MATCH** |
| 5 | `HKDF-Expand-Label` (`uint16(N) \|\| u8(6+len) \|\| "tls13 " \|\| label \|\| u8(ctx_len) \|\| ctx \|\| 0x01`) | `sha256.rs:207-242` | `crypto/fipsmodule/tls/kdf.cc.inc:144-180`, `hkdf.cc.inc:62-114` | **EXACT MATCH** for `1 <= N <= 32`, `label+ctx <= 85` (`JDIFF-01`) |
| 6 | `early_secret` (no PSK): `HKDF-Extract(0^32, 0^32)` | `handshake.rs:477` | `ssl/tls13_enc.cc:48-73`, `ssl/tls13_server.cc:788-791` | **EXACT MATCH** |
| 7 | `early_secret` (resumption PSK): `HKDF-Extract(0^32, psk)` | `handshake.rs:437` | `ssl/tls13_enc.cc:48-73, 557-558` | **EXACT MATCH** (`HMAC(salt=0^32) == HMAC(salt="")`) |
| 8 | `binder_key`: `Derive-Secret(early_secret, "res binder", "")` | `handshake.rs:439` | `ssl/tls13_enc.cc:542, 555-561` | **EXACT MATCH** |
| 9 | `binder_finished_key`: `HKDF-Expand-Label(binder_key, "finished", "", 32)` | `handshake.rs:440` | `ssl/tls13_enc.cc:429, 589` | **EXACT MATCH** |
| 10 | Truncated CH byte range for binder: `CH[0 .. binders_len_offset]` | `parse.rs:148, 192, 303-313`, `handshake.rs:426-428` | `ssl/extensions.cc:2183-2184`, `ssl/tls13_enc.cc:571-584` | **EXACT MATCH** for 1-flight CH (no HRR: `JDIFF-09`) |
| 11 | Constant-time binder verify (`subtle::ConstantTimeEq` -> `DecryptError`) | `sha256.rs:273-275`, `handshake.rs:444-447` | `ssl/extensions.cc:2210-2220`, `crypto/mem.cc:333-343` | **MATCH** (see `DIFF-09` for `1..=31` byte binder alert) |
| 12 | `derived_early`: `Derive-Secret(early_secret, "derived", "")` | `handshake.rs:638` | `ssl/tls13_enc.cc:137-149` | **EXACT MATCH** |
| 13 | `handshake_secret`: `HKDF-Extract(derived_early, ecdhe_shared)` | `handshake.rs:639` | `ssl/tls13_enc.cc:148`, `ssl/tls13_server.cc:143` | **DIVERGES** when `psk_ke` uses `0^32` (`DIFF-01`); exact for X25519 |
| 14 | `c hs traffic` / `s hs traffic`: `Derive-Secret(hs_secret, label, Hash(CH..SH))` | `handshake.rs:505, 642-643` | `ssl/tls13_enc.cc:340-341, 361-375` | **EXACT MATCH** |
| 15 | `derived_hs` & `master_secret`: `HKDF-Extract(Derive-Secret(hs_secret, "derived", ""), 0^32)` | `handshake.rs:644-645` | `ssl/tls13_enc.cc:139-149`, `ssl/tls13_server.cc:1168-1169` | **EXACT MATCH** (derived earlier: `JDIFF-08`) |
| 16 | `CertificateVerify` input: `0x20*64 \|\| "TLS 1.3, server CertificateVerify\0" \|\| Hash(CH..Cert)` | `handshake.rs:519-523` | `ssl/tls13_both.cc:59-103` | **EXACT MATCH** (watch cert hot-reload: `DIFF-11`) |
| 17 | `ServerFinished`: `HMAC(HKDF-Expand-Label(s_hs, "finished", "", 32), Hash(CH..CV or CH..EE))` | `handshake.rs:744-746` | `ssl/tls13_enc.cc:423-453`, `ssl/tls13_both.cc:658-678` | **EXACT MATCH** |
| 18 | `c ap traffic` / `s ap traffic`: `Derive-Secret(master_secret, label, Hash(CH..SF))` | `handshake.rs:758-760` | `ssl/tls13_enc.cc:342-343, 377-393` | **EXACT MATCH** (`exp master` omitted: `JDIFF-02`) |
| 19 | `ClientFinished`: `HMAC(HKDF-Expand-Label(c_hs, "finished", "", 32), Hash(CH..SF))` | `handshake.rs:832-838` | `ssl/tls13_enc.cc:423-453`, `ssl/tls13_both.cc:409-437` | **EXACT MATCH** |
| 20 | `res master`: `Derive-Secret(master_secret, "res master", Hash(CH..CF))` | `handshake.rs:840-841, 862` | `ssl/tls13_enc.cc:412-416`, `ssl/tls13_server.cc:1464-1465` | **EXACT MATCH** |
| 21 | Resumption PSK: `HKDF-Expand-Label(res_master, "resumption", ticket_nonce, 32)` | `handshake.rs:1058` | `ssl/tls13_enc.cc:455-465`, `ssl/tls13_server.cc:217` | **EXACT MATCH** |
| 22 | `KeyUpdate`: `HKDF-Expand-Label(app_secret, "traffic upd", "", 32)` + `seq = 0` | `lib.rs:390-402, 463-475` | `ssl/tls13_enc.cc:395-410`, `ssl/tls13_both.cc:704, 728` | **EXACT MATCH** (see `DIFF-10` on limits/alerts) |
| 23 | Traffic `key` (16 B), `iv` (12 B), & per-record XOR nonce `iv ^ u64_be(seq)` | `sha256.rs:255-269`, `lib.rs:286, 496` | `ssl/tls13_enc.cc:198-204`, `ssl/ssl_aead_ctx.cc:257-286`, `ssl/tls_record.cc:175` | **EXACT MATCH** (including `seq == u64::MAX` overflow guard) |

---

## 3. `REMOVE` Findings (Fix to Match BoringSSL)

### `DIFF-01` [HIGH — REMOVE]: `psk_ke` (PSK-only without DHE) Implemented and Enabled in `bao-server`

- **`tls-slim` location**:
  - `crates/tls-slim/src/lib.rs:128-129, 140` (`ServerConfig::allow_psk_ke: bool`)
  - `crates/tls-slim/src/parse.rs:37, 290` (`out.psk_ke = true`)
  - `crates/tls-slim/src/handshake.rs:417-422, 448-456, 467-469, 481-493, 529-535` (accepts `psk_ke` with `self.shared_secret = [0u8; 32]`, omits `key_share` in `ServerHello`)
  - *(Caller impact)* `crates/bao-server/src/config.rs:143` sets `allow_psk_ke: true` by default!
- **BoringSSL reference**:
  - `ssl/extensions.cc:2284-2286`: `hs->accept_psk_mode = OPENSSL_memchr(CBS_data(&ke_modes), SSL_PSK_DHE_KE, CBS_len(&ke_modes)) != nullptr;`
  - `ssl/tls13_server.cc:521-524`: refuses resumption if `!hs->accept_psk_mode`. BoringSSL never implements `psk_ke`.
  - `ssl/test/runner/resumption_tests.go:654-668` (`TLS13-SendBadKEModeSessionTicket-Server`).
- **Concrete exploit / failure scenario**:
  1. **Zero Forward Secrecy**: In `psk_ke` mode, `handshake_secret = HKDF-Extract(derived_early, [0u8; 32])` depends **solely** on the PSK inside the stateless ticket. Combined with `DIFF-03` (a single unrotated `ticket_key`), a later compromise of `ticket_key` (or RAM extraction on Baochip-1x) passively decrypts *every* recorded `psk_ke` session from the device's history.
  2. **Silent Downgrade**: If a client offers `psk_key_exchange_modes = [psk_dhe_ke, psk_ke]` without an X25519 `key_share` (e.g., only P-256 `key_share`), `can_psk_dhe` evaluates `false` and `can_psk_only` evaluates `true` (`handshake.rs:417-418, 448-456`), silently downgrading the client to non-FS `psk_ke` instead of declining resumption.
- **Minimal exact fix**:
  Remove `allow_psk_ke` from `ServerConfig` (and `BaoServerConfig`), delete `can_psk_only` and the `psk_ke` branch in `handshake.rs:417-460, 481-493, 529-535`, and require `parsed.psk_dhe_ke && parsed.x25519_key_share.is_some()` for all PSK resumptions so X25519 DHE is unconditionally performed on every handshake.

---

### `DIFF-02` [HIGH — REMOVE]: `NewSessionTicket` Emitted Even When Client Did Not Advertise `psk_dhe_ke`

- **`tls-slim` location**:
  - `crates/tls-slim/src/handshake.rs:83-112` (`HandshakeSlot` does not store `parsed.psk_dhe_ke`)
  - `crates/tls-slim/src/handshake.rs:855-869` (`process_client_finished` checks `HS_FLAG_PSK_RESUMED`, `alpn`, `now_unix_secs`, `ticket_lifetime_secs`, `ticket_key`, but never checks whether the client offered `psk_key_exchange_modes` containing `psk_dhe_ke`)
- **BoringSSL reference**:
  - `ssl/tls13_server.cc:161-163`: `if (!hs->accept_psk_mode || ...) { *out_sent_tickets = false; return true; }`
  - `ssl/extensions.cc:2284-2286`
  - `ssl/test/runner/resumption_tests.go:640-651` (`TLS13-ExpectNoSessionTicketOnBadKEMode-Server`)
- **Concrete failure scenario**:
  A client intentionally omits `psk_key_exchange_modes` (to disable session resumption) or sends only an unsupported mode such as `[0x00]` (`psk_ke`) or `[0x1a]`. BoringSSL emits 0 `NewSessionTicket` messages. `tls-slim` unconditionally mints and sends a 101-byte encrypted `NewSessionTicket`, violating RFC 8446 §4.2.9, wasting RNG/HKDF/AES-GCM cycles and TX bytes, and failing BoringSSL's `TLS13-ExpectNoSessionTicketOnBadKEMode-Server` test.
- **Minimal exact fix**:
  Add `const HS_FLAG_ACCEPT_PSK_DHE: u8 = 0x20;` to `handshake.rs:33-38`; in `process_client_hello` set `if parsed.psk_dhe_ke { self.flags |= HS_FLAG_ACCEPT_PSK_DHE; }`; and add `&& (self.flags & HS_FLAG_ACCEPT_PSK_DHE) != 0` to the `if` condition at `handshake.rs:856`.

---

### `DIFF-03` [HIGH — REMOVE]: Single Static AES-128-GCM Ticket Key Without Rotation, Key ID, Overlap Window, or Nonce-Reuse Mitigation

- **`tls-slim` location**:
  - `crates/tls-slim/src/lib.rs:122-123` (`pub ticket_key: Option<[u8; 16]>`)
  - `crates/tls-slim/src/handshake.rs:29-31, 1049-1073, 1095-1133` (random 96-bit `gcm_nonce`, fixed `TICKET_AAD = b"bao-tls13-tkt-v1"`, no `key_id`, no `prev` key, no encryption counter)
  - *(Caller context)* `crates/bao-server/src/lib.rs:241-246` (`rotate_ticket_key` overwrites the single key with zero overlap and has no automatic schedule)
- **BoringSSL reference**:
  - `ssl/internal.h:2774-2785, 4058-4063` (`TicketKey { name[16], hmac_key[16], aes_key[16], next_rotation_tv_sec }`, maintaining `ticket_key_current` + `ticket_key_prev`)
  - `ssl/ssl_session.cc:276-323` (`ssl_ctx_rotate_ticket_encryption_key`: rotates every `SSL_DEFAULT_TICKET_KEY_ROTATION_INTERVAL` = 48h, demotes old `current` to `prev` for one grace interval, then drops & cleanses `prev`)
  - `ssl/extensions.cc:4925-4948` (selects `current` or `prev` by 16-byte `key_name`)
- **Concrete exploit / failure scenario**:
  1. **Catastrophic AES-GCM nonce collision exposure**: Unlike BoringSSL's default AES-128-CBC + HMAC-SHA256 (which does not lose authentication security on an IV collision), AES-128-GCM with random 96-bit nonces catastrophically leaks the GHASH key `H` on a *single* nonce repeat — allowing an attacker to **forge arbitrary session tickets with attacker-chosen PSKs** and XOR-decrypt existing PSKs. NIST SP 800-38D §8.3 forbids > `2^32` random-nonce encryptions per key, and on an embedded MCU any TRNG stall/repeat or persisted key across a deterministic reboot causes instant total ticket forgery.
  2. **Long-term FS degradation**: Without time-bounded rotation (e.g. 48h), a static key compromises the secrecy of all recorded tickets indefinitely.
  3. **Zero-overlap rotation DoS**: Calling `rotate_ticket_key` immediately invalidates 100% of active client tickets, triggering a simultaneous full-handshake storm on the 383 ops/s Baochip-1x BIO cores.
- **Minimal exact fix**:
  1. Introduce a borrowed `TicketKeys<'a>` (e.g. `current: &'a TicketKey` and `prev: Option<&'a TicketKey>`, where `TicketKey { id: [u8; 8], key: [u8; 16] }` implements `ZeroizeOnDrop`).
  2. Prepend `key.id` (8 bytes) to the wire ticket AND include `key.id` in the AES-GCM AAD (`b"bao-tls13-tkt-v2" || key_id`), matching `current.id` / `prev.id` in `try_open_ticket`.
  3. To eliminate the 96-bit GCM random-nonce catastrophe completely while staying zero-alloc on SCE AES-128-GCM: generate a 16-byte random `salt`, derive a per-ticket key `subkey = HMAC-SHA256(key.key, salt)[..16]` (zeroized immediately), and encrypt with a fixed 12-byte zero nonce (DNDK-GCM / per-ticket subkey construction — `2^64` collision bound and zero global GHASH-key exposure!), **and** rotate `current -> prev` on a <= 48h timer (matching `SSL_DEFAULT_TICKET_KEY_ROTATION_INTERVAL`).

---

### `DIFF-04` [HIGH — REMOVE]: `pre_shared_key` Not-Last Check Runs After `psk_key_exchange_modes` Presence Check & Body Parse (Fails BoGo `Resume-Server-PSKBinderFirstExtension`)

- **`tls-slim` location**:
  - `crates/tls-slim/src/parse.rs:174-178, 296-313`
- **BoringSSL reference**:
  - `ssl/tls13_server.cc:374-381`, `ssl/extensions.cc:2128-2133`:
    ```cpp
    if (CBS_data(contents) + CBS_len(contents) !=
        client_hello->extensions + client_hello->extensions_len) {
      *out_alert = SSL_AD_ILLEGAL_PARAMETER;
      return std::nullopt;
    }
    ```
  - `ssl/test/runner/resumption_tests.go:561-575` (`Resume-Server-PSKBinderFirstExtension`)
- **Concrete failure scenario**:
  When a client sends `pre_shared_key` BEFORE `psk_key_exchange_modes` (e.g., `pre_shared_key` as the first extension, as in BoGo `Resume-Server-PSKBinderFirstExtension`), `parse.rs:299-301` hits `if (seen_mask & 0x10) == 0 { return Err(TlsError::MissingExtension); }` **before** the next loop iteration ever reaches `if seen_psk { return Err(TlsError::IllegalParameter); }` at line 175. `tls-slim` sends alert `109` (`missing_extension`) instead of BoringSSL's `47` (`illegal_parameter`). Similarly, if `pre_shared_key` is non-last AND has a malformed body, `tls-slim` sends `decode_error` (50) instead of `illegal_parameter` (47).
- **Minimal exact fix**:
  In `parse.rs:296` (`EXT_PRE_SHARED_KEY`), remove lines 299-301 (`if (seen_mask & 0x10) == 0`) and immediately check `if !exts.is_empty() { return Err(TlsError::IllegalParameter); }` **before** parsing `ids`/`binders`. Rely on `handshake.rs:410` (which already checks `parsed.psk_offer_count > 0 && !parsed.has_psk_key_exchange_modes -> Err(TlsError::MissingExtension)` after `has_tls13`!).

---

### `DIFF-05` [MEDIUM — REMOVE]: Ticket Plaintext Omits `cipher_suite` & `ticket_lifetime` and Ignores Stored `alpn` (`_tkt_alpn`)

- **`tls-slim` location**:
  - `crates/tls-slim/src/handshake.rs:434-436` (`if let Some((mut psk, _tkt_alpn)) = try_open_ticket(...)` — `_tkt_alpn` discarded!)
  - `crates/tls-slim/src/handshake.rs:1059-1064` (`pt[1] = alpn as u8`, `pt[2..4]` left `[0, 0]`, `lifetime` omitted)
  - `crates/tls-slim/src/handshake.rs:1101-1130` (`try_open_ticket` checks expiry against *current* `config.ticket_lifetime_secs` only, never validates `pt[1]` or `pt[2..4]`)
- **BoringSSL reference**:
  - `ssl/ssl_asn1.cc:165-166, 174-175, 529-558` (encodes `cipher->protocol_id`, `ssl_version`, `time`, `timeout`, `auth_timeout`, `sid_ctx`, `early_alpn`)
  - `ssl/ssl_session.cc:492, 495-522` (`ssl_session_is_resumable` enforces `hs->new_cipher == session->cipher`, `session->timeout > now.tv_sec - session->time`, `sid_ctx` match)
- **Concrete exploit / failure scenario**:
  1. **Retroactive ticket resurrection**: If a ticket was issued with `ticket_lifetime_secs = 60` (advertised as 60s on the wire) and server config is later raised to `3600` without rotating `ticket_key`, `try_open_ticket` accepts the expired 60s ticket for a full hour because `lifetime` was never stored in the ticket.
  2. **Missing cipher-suite binding**: `pt[2..4]` is 2 zero bytes today; adding any second cipher suite (e.g., ChaCha20-Poly1305 or AES-256-GCM-SHA384) without bumping ticket version would allow cross-cipher / cross-PRF ticket confusion.
  3. **Unvalidated ALPN tag**: `pt[1]` is written and returned, yet never validated — not even rejecting `pt[1] == SelectedAlpn::AcmeTls1 as u8` (2) or invalid values `>= 3`. Additionally, a ticket issued under `http/1.1` can resume under `SelectedAlpn::None` (note: BoringSSL permits 1-RTT ALPN renegotiation while enforcing `early_alpn` strictly for 0-RTT at `tls13_server.cc:718` and isolating security domains via `sid_ctx` at `ssl_session.cc:498`; for `tls-slim` with no `sid_ctx`, validating `pt[1] <= 1` and enforcing `tkt_alpn == self.alpn as u8` safely falls back to a full handshake on ALPN mismatch and guarantees `AcmeTls1` tickets can never be opened).
- **Minimal exact fix**:
  Encode `TLS_AES_128_GCM_SHA256.to_be_bytes()` in `pt[2..4]`, store `lifetime: u32` in the ticket plaintext (expanding `TICKET_PT_LEN` to 52 bytes or repurposing unused `age_add` slot if 0-RTT remains absent), and in `try_open_ticket` reject if:
  - `pt[2..4] != TLS_AES_128_GCM_SHA256.to_be_bytes()`
  - `pt[1] == SelectedAlpn::AcmeTls1 as u8 || pt[1] > 1` (and in `process_client_hello` check `tkt_alpn == self.alpn as u8`)
  - `ticket_lifetime == 0 || elapsed >= (ticket_lifetime.min(effective_lifetime) as u64)`

---

### `DIFF-06` [MEDIUM — REMOVE]: Ticket Expiry Off-by-One (`>` Instead of `>=`)

- **`tls-slim` location**: `crates/tls-slim/src/handshake.rs:1123` (`config.now_unix_secs - issued_at > effective_lifetime as u64`)
- **BoringSSL reference**: `ssl/ssl_session.cc:492` (`return session->timeout > now.tv_sec - session->time;` — expired when `now - time >= timeout`)
- **Concrete failure scenario**:
  A ticket issued at `t = 1_700_000_000` with `lifetime = 3600` (or the RFC 8446 7-day maximum `604_800`) is rejected by BoringSSL at `now = 1_700_003_600` (`elapsed == 3600`), but accepted by `tls-slim` for 1 extra second (`elapsed == 3600` passes `>`).
- **Minimal exact fix**:
  Change `>` to `>=` at `handshake.rs:1123`:
  `config.now_unix_secs - issued_at >= effective_lifetime as u64`

---

### `DIFF-07` [MEDIUM — REMOVE]: `acme-tls/1`-Only ClientHello Falls Through to `SelectedAlpn::None` When `acme_alpn_cert_der` Is `None`, Accepting & Issuing Tickets

- **`tls-slim` location**:
  - `crates/tls-slim/src/handshake.rs:397-403, 420, 857`
  - `crates/tls-slim/src/parse.rs:34-35, 256-277`
- **BoringSSL reference**:
  - `ssl/extensions.cc:1530-1610` (`ssl_negotiate_alpn` sends `SSL_AD_NO_APPLICATION_PROTOCOL` = 120 when callback returns `SSL_TLSEXT_ERR_ALERT_FATAL`), RFC 8737 §3 ("If the server does not support 'acme-tls/1', it MUST NOT proceed with the handshake and MUST send a 'no_application_protocol' alert"), RFC 7301 §3.2.
- **Concrete exploit / failure scenario**:
  When no ACME challenge is active (`config.acme_alpn_cert_der == None`), a client sending `ALPN = ["acme-tls/1"]` (without `"http/1.1"`) causes `self.alpn` to evaluate to `SelectedAlpn::None` (`handshake.rs:402`). Both `self.alpn != SelectedAlpn::AcmeTls1` guards (`handshake.rs:420, 857`) are bypassed! `tls-slim` completes the handshake with the primary HTTPS certificate, **accepts** offered PSK session tickets, **emits** a `NewSessionTicket`, and hands the connection to the HTTP server.
- **Minimal exact fix**:
  Add `TlsError::NoApplicationProtocol` (alert code `120` in `alert_description`) and reject in `handshake.rs:397` whenever `parsed.alpn_acme_tls1 && config.acme_alpn_cert_der.is_none() && !parsed.alpn_http11` (and more generally if the client sent `EXT_ALPN` with no mutually supported protocol!).

---

### `DIFF-08` [MEDIUM — REMOVE]: Secret Zeroization Gaps (`Copy` `ServerConfig.ticket_key`, `Copy` `psk_selected`, By-Value Secret Returns/Args, `RecordScratch` & `HandshakeSlot::transcript`)

- **`tls-slim` locations**:
  1. `crates/tls-slim/src/lib.rs:116-130`: `#[derive(Clone, Copy)] pub struct ServerConfig<'a>` owns `pub ticket_key: Option<[u8; 16]>` by value with no `Drop`. `bao-server/src/lib.rs:1142` copies `self.ticket_key` onto the stack on **every single handshake poll tick**, never zeroizing it.
  2. `crates/tls-slim/src/handshake.rs:419, 449-464`: `let mut psk_selected: Option<(u16, [u8; 32], bool)> = None;` is `Copy`. At line 462, `if let Some((idx, mut early, use_dhe)) = psk_selected` **copies** the 32-byte `early_secret` out into `early` and zeroizes only the local binding `early` — the original 32 bytes inside `psk_selected` remain live on the stack (and persist across early `?` returns at lines 487, 488, 494, 515).
  3. `crates/tls-slim/src/handshake.rs:434, 1095-1133`: `try_open_ticket` returns `Option<([u8; 32], u8)>` by value, leaving unzeroized copies of the raw 32-byte PSK in the inner closure's return slot and `result` stack slot.
  4. `crates/tls-slim/src/handshake.rs:843-849` & `lib.rs:208-231`: `EstablishedConn::new` takes `client_app_secret: [u8; 32]` and `server_app_secret: [u8; 32]` by value, leaving unzeroized stack argument copies in `process_client_finished`.
  5. `crates/tls-slim/src/handshake.rs:638-648, 774, 1017-1026` & `sha256.rs:24`: `HandshakeSlot::clear_secrets()` omits `self.transcript.zeroize()` and `zeroize(&mut self.buf)`; `self.early_secret` (unused after line 638) and `self.server_hs_secret` (unused after line 774) are not eagerly zeroized.
  6. `crates/tls-slim/src/handshake.rs:811-840` & `lib.rs:350-415`: shared `RecordScratch` (`scratch.buf[..ct_len]`) is not zeroized on `process_client_finished` post-decrypt errors/completion or on `decrypt_record` `CT_ALERT` (`CloseNotify`/`PeerAlert`/`IllegalParameter`) and `CT_HANDSHAKE` (`KeyUpdate` success/errors) paths.
- **BoringSSL reference**:
  - `crypto/mem.cc:247-274, 307-317` (`OPENSSL_free` calls `OPENSSL_cleanse` on every freed `SSL_HANDSHAKE`, `SSLSession`, `TicketKey`, `SSLTranscript`)
  - `crypto/fipsmodule/hmac/hmac.cc.inc:69-81` (`HMAC_CTX_cleanup` cleanses all internal hash contexts)
- **Concrete exploit / failure scenario**:
  On a single-address-space embedded MCU (Baochip-1x) without virtual memory isolation, residual stack frames and shared `RecordScratch` buffers retain `ticket_key`, raw PSKs, `early_secret`, and `client/server_app_secret` across connections and post-rotation, exposing them to any stack/RAM disclosure bug or physical debug/cold-boot extraction.
- **Minimal exact fix**:
  - Borrow `ticket_key: Option<&'a [u8; 16]>` (or `&'a TicketKeys<'a>`) in `ServerConfig<'a>`.
  - Change `try_open_ticket` to accept `out_psk: &mut [u8; 32]` and write the derived `early_secret` directly into `self.early_secret` (eliminating `psk_selected`'s `[u8; 32]` completely).
  - Pass `&[u8; 32]` references to `EstablishedConn::new` (or use `zeroize::Zeroizing<[u8; N]>`).
  - Eagerly zeroize `self.early_secret` at `handshake.rs:640` and `self.server_hs_secret` at `handshake.rs:774`; add `self.transcript.zeroize(); zeroize(&mut self.buf);` to `clear_secrets()`.
  - Zeroize `scratch.buf[..ct_len]` before every non-`AppData` and error return in `process_client_finished` and `decrypt_record`.

---

### `DIFF-09` [LOW — REMOVE (for BoringSSL/BoGo Parity)]: Short Non-Empty PSK Binder (`1 <= blen < 32`) Yields `DecodeError` (50) Instead of `DecryptError` (51)

- **`tls-slim` location**: `crates/tls-slim/src/parse.rs:333-335` (`if blen < 32 { return Err(TlsError::DecodeError); }`)
- **BoringSSL reference**:
  - `ssl/extensions.cc:2115-2116` (`CBS_len(&psk.binder) == 0` -> `SSL_AD_DECODE_ERROR`)
  - `ssl/extensions.cc:2210-2219` (`CBS_len(&offered_psk->binder) == verify_data_len` -> `SSL_AD_DECRYPT_ERROR`)
  - `ssl/test/runner/resumption_tests.go:476-490` & `handshake_client.go:2621-2622` (`Resume-Server-BinderWrongLength` sends a 31-byte binder and asserts `SSL_AD_DECRYPT_ERROR` = 51)
- **Concrete failure scenario**:
  BoGo's `Resume-Server-BinderWrongLength` test truncates a SHA-256 binder to 31 bytes and expects `decrypt_error` (51); `tls-slim` sends `decode_error` (50). Likewise, if a client sends a valid ticket at index 0 and an unselected 20-byte junk binder at index 1, BoringSSL ignores index 1 whereas `tls-slim` aborts with `decode_error`. *(Note: RFC 8446 §4.2.11 grammar defines `opaque PskBinderEntry<32..255>;`, so `tls-slim` is RFC-strict while BoringSSL intentionally defers `< 32` length checks to binder verification.)*
- **Minimal exact fix** (for exact BoringSSL/BoGo conformance):
  Change `if blen < 32` to `if blen == 0` in `parse.rs:333`. `ct_eq(offer.binder, &expected)` in `handshake.rs:444` already rejects any `offer.binder.len() != 32` with `TlsError::DecryptError` (51).

---

### `DIFF-10` [LOW — REMOVE]: `KeyUpdate` Limit Is Lifetime Total (`4`) Instead of Consecutive Reset-on-AppData (`32`)

- **`tls-slim` location**: `crates/tls-slim/src/lib.rs:28, 339-349, 381-388` (`MAX_PEER_KEY_UPDATES = 4`, never reset; `req > 1` -> `IllegalParameter` = 47)
- **BoringSSL reference**:
  - `ssl/tls13_both.cc:41, 746-757` (`kMaxKeyUpdates = 32` consecutive KeyUpdates)
  - `ssl/ssl_lib.cc:905` (`ssl->s3->key_update_count = 0;` on application data read)
  - `ssl/tls13_both.cc:719-725` (`key_update_request > 1` -> `SSL_AD_DECODE_ERROR` = 50, whereas RFC 8446 §4.6.3 specifies `illegal_parameter` = 47)
- **Concrete failure scenario**:
  A legitimate long-lived persistent HTTP/1.1 keep-alive connection that rotates traffic keys more than 4 times over hours/days is abruptly terminated with `UnexpectedMessage` by `tls-slim`. Resetting `self.key_updates_rx = 0` on non-empty `CT_APPLICATION_DATA` (matching `ssl_lib.cc:905`) and using `MAX_PEER_KEY_UPDATES = 32` preserves full consecutive-KeyUpdate DoS protection without breaking persistent connections. *(Note: On `req > 1`, `tls-slim`'s `IllegalParameter` matches RFC 8446 §4.6.3; only switch to `DecodeError` if strict BoGo shim compatibility requires it.)*
- **Minimal exact fix**:
  Set `pub const MAX_PEER_KEY_UPDATES: u8 = 32;` and reset `if pt_len > 0 { self.key_updates_rx = 0; }` inside `CT_APPLICATION_DATA` at `lib.rs:339-348`.

---

### `DIFF-11` [LOW — REMOVE]: Mid-Handshake Certificate Hot-Reload Desynchronizes Transcript Hash vs Wire `Certificate` Message

- **`tls-slim` location**:
  - `crates/tls-slim/src/handshake.rs:515-524` (serializes `config.cert_chain` into `self.transcript` and signs `th_cert` in `process_client_hello`)
  - `crates/tls-slim/src/handshake.rs:721` (re-serializes `config.cert_chain` ticks later in `emit_server_flight`!)
- **BoringSSL reference**: `ssl/tls13_server.cc:462, 1129` (pins refcounted `hs->credential = UpRef(cred)` in `do_select_parameters` and encodes `Certificate` once).
- **Concrete failure scenario**:
  If `BaoWebServer::install_cert_chain()` hot-reloads a newly renewed ACME certificate (or swaps `acme_alpn_cert_der`) while a handshake is in `HsState::WaitingCrypto`, `emit_server_flight` transmits the *new* certificate on the wire while `CertificateVerify`, `ServerFinished`, and the application secrets were computed over the *old* certificate. The peer aborts with `decrypt_error`.
- **Minimal exact fix**:
  Store a 32-byte `cert_msg_sha256: [u8; 32]` in `HandshakeSlot` at line 516 (or compare `sym.sha256` of the re-serialized `Certificate` message at line 721), returning `Err(TlsError::HandshakeFailure)` if it changed mid-handshake (and defer cert swap in `bao-server` while `handshakes_in_use > 0`).

---

### `DIFF-12` [LOW — REMOVE]: Extension `0x0029` Validated Before TLS 1.3 Version Check & Non-Lockstep Identities/Binders Count Check

- **`tls-slim` location**: `crates/tls-slim/src/parse.rs:296-350` vs `crates/tls-slim/src/handshake.rs:389-391`
- **BoringSSL reference**:
  - `ssl/tls13_server.cc:374-381` (only parses `pre_shared_key` after TLS 1.3 is negotiated in `handshake_server.cc`)
  - `ssl/extensions.cc:2147-2161` (iterates `identities` and `binders` in lockstep, yielding `SSL_AD_ILLEGAL_PARAMETER` on count mismatch before failing on malformed extra trailing entries)
- **Concrete failure scenario**:
  1. A TLS 1.2-only ClientHello containing extension `0x0029` fails with `MissingExtension`/`IllegalParameter`/`DecodeError` instead of `ProtocolVersion` (70).
  2. A ClientHello with 2 identities (2nd truncated) and 1 binder fails with `DecodeError` instead of BoringSSL's `IllegalParameter` (`PSK_IDENTITY_BINDER_COUNT_MISMATCH`).
- **Minimal exact fix**:
  Record raw `(psk_ext_data, psk_ext_offset_in_msg, psk_is_last)` during `parse_client_hello`, validate `EXT_PRE_SHARED_KEY` in `process_client_hello` only after `if !parsed.has_tls13 { return Err(TlsError::ProtocolVersion); }`, and parse `identities` and `binders` in lockstep matching `SSLOfferedPSKs::Next()`.

---

### `DIFF-13` [LOW — REMOVE]: `obfuscated_ticket_age` Discarded While `age_add` Is Dead Weight in Ticket Plaintext; Wall-Clock SNTP Rollback Exposure

- **`tls-slim` location**:
  - `crates/tls-slim/src/parse.rs:23-26, 323` (`let _obfuscated_age = ids.u32()?;`)
  - `crates/tls-slim/src/handshake.rs:1062` (`pt[4..8]` stores `age_add`, never read in `try_open_ticket`)
  - `crates/tls-slim/src/lib.rs:127` (`now_unix_secs: u64` driven by unauthenticated SNTP)
- **BoringSSL reference**:
  - `ssl/tls13_server.cc:559-583, 726-728` (recovers `client_ticket_age = (obfuscated_ticket_age - ticket_age_add) / 1000` with wrapping 32-bit subtraction, rejects `server_ticket_age > INT32_MAX`, computes `ticket_age_skew`; notably BoringSSL does **not** reject 1-RTT resumption on skew — only 0-RTT early data at `tls13_server.cc:726-728`)
- **Concrete failure / security scenario**:
  1. For 1-RTT-only resumption, ignoring `ticket_age_skew` matches BoringSSL's 1-RTT acceptance behavior; however, storing 4 bytes of `age_add` in `pt[4..8]` without ever reading it is dead code/plaintext waste.
  2. Because `tls-slim` tickets are RAM-only per boot on a single Baochip-1x node, expiring them via unauthenticated UDP SNTP wall clock (`now_unix_secs`) allows an on-path attacker who spoofs SNTP backward (while keeping `spoofed_now >= issued_at`) to extend expired tickets up to `ticket_lifetime_secs`.
- **Minimal exact fix**:
  Either read `pt[4..8]` and compute/expose `ticket_age_skew` (plus enforce `server_ticket_age <= i32::MAX as u64`, matching `tls13_server.cc:576`), OR reclaim `pt[4..8]` for `ticket_lifetime: u32` (needed by `DIFF-05`) while continuing to emit random `age_add` on the wire per RFC 8446 §4.6.1. For single-node Baochip-1x, consider passing monotonic uptime seconds (`Clock::now_ms() / 1000`, non-zero offset) or clamping `now_unix_secs` monotonically in `bao-server` so SNTP cannot rewind ticket expiry.

---

## 4. `JUSTIFIED DIFFERENCE` Items

| ID | Area | `tls-slim` Behavior | BoringSSL Behavior | Justification |
|---|---|---|---|---|
| **`JDIFF-01`** | `HKDF-Expand-Label` output & info bounds | `sha256.rs:207-242`: compile-time `N <= 32` (single block `0x01`), fixed 96-byte `info` (`label + context <= 85`), panics on misuse of `pub fn` | `kdf.cc.inc:144-180`, `hkdf.cc.inc:62-114`: multi-block up to `255*32 = 8160` B, `label <= 249`, `context <= 255`, returns `0` on error | Single cipher suite (`TLS_AES_128_GCM_SHA256`), no exporters, `#![no_std]` zero-alloc; all internal TLS 1.3 calls have `N in {12,16,32}` and `label+ctx <= 44`. *(Nit: use `saturating_add` or `Result` since `sha256` is `pub mod`.)* |
| **`JDIFF-02`** | `exp master` & 0-RTT (`c e traffic`, `early_data`) omitted | Not derived; never advertises `early_data` in NST (`handshake.rs:1088`); does not parse `0x002a` or skip rejected 0-RTT records | `tls13_enc.cc:337-359, 387`, `tls13_server.cc:704-740, 796-802`, `tls_record.cc:168-188` | Embedded HTTP/1.1 server has no exporter consumer and avoids 0-RTT replay risk entirely; saves 64 B per `EstablishedConn`. *(Caveat: client sending 0-RTT against a stale ticket from another 0-RTT server will hit `BadRecordMac`.)* |
| **`JDIFF-03`** | Single cipher suite & hybrid hardware/Rust SHA-256 | `TLS_AES_128_GCM_SHA256` only; `hmac_sha256` uses `sym.sha256` for `msg.len() <= 128` and pure-Rust `Sha256` for streaming/`> 128` (`sha256.rs:166-187`) | Multi-cipher (AES-128/256-GCM, ChaCha20, SHA-256/384) via `EVP_MD` | Matches Baochip-1x SCE hardware acceleration with 112 B streaming transcript state; both paths implement FIPS 180-4 SHA-256 identically. |
| **`JDIFF-04`** | Unsynced clock (`now_unix_secs == 0`) ticket refusal | `handshake.rs:423, 858, 1102, 1121`: refuses issuing and accepting tickets when `now_unix_secs == 0` or `issued_at == 0` | `ssl_lib.cc:235-269`: assumes valid OS wall clock | Essential embedded safety guard on Baochip-1x before SNTP/RTC sync, preventing epoch-0 or immortal tickets. |
| **`JDIFF-05`** | Ticket AEAD (`AES-128-GCM` + binary payload) | `handshake.rs:1041-1133`: 76-byte binary ticket using SCE `AES-128-GCM` | `ssl_session.cc:359-437`, `ssl_asn1.cc`: default AES-128-CBC + HMAC-SHA256 + ASN.1 DER (plus custom `SSL_TICKET_AEAD_METHOD`) | Ticket format is opaque per RFC 8446 §4.6.1; compact zero-alloc binary AEAD fits Baochip-1x hardware **once `DIFF-03` and `DIFF-05` are fixed**. |
| **`JDIFF-06`** | 1 NST on full handshake, 0 on resumed, 8 B random `ticket_nonce`, no GREASE, synchronous emit | `handshake.rs:856-869, 1052-1088` | `internal.h:3927` (2 NSTs), `tls13_server.cc:178-261, 639-640, 1491-1507` (renews on resumption up to 7-day `auth_timeout`, 1 B counter nonce, GREASE, deferred TCP flush) | RFC 8446 §4.6.1 compliant and prevents unbounded renewal chaining (`PRO-02-02`) without `auth_timeout` storage. *(Caveat: single-use clients like BoringSSL/Chrome alternate full/resumed handshakes; optional future upgrade is storing 8 B `auth_expires_at` to safely renew 1 ticket on resumption up to 7 days.)* |
| **`JDIFF-07`** | Up to `MAX_PSK_OFFERS = 4` PSK scan & no `sig_algs` required when PSK resumes | `parse.rs:20, 315-350`, `handshake.rs:430-479` | `tls13_server.cc:460-473, 532-537` (checks `sig_algs` before resumption; checks index `0` only for tickets) | Permitted by RFC 8446 §4.2.11 & §9.2; bounded to <= 4 × 48 B AES-GCM opens; improves multi-PSK client interop. |
| **`JDIFF-08`** | Early `SH`/`EE`/`Cert` hashing & early `master_secret` derivation for parallel X25519 \|\| P-256 | `handshake.rs:501-539, 638-648` | `tls13_server.cc:1079-1175` (sequential X25519 -> P-256 -> `master_secret`) | Mathematically identical per RFC 8446 §7.1 (`Cert` doesn't depend on ECDHE; `master_secret` doesn't depend on `SF`); doubles handshake throughput on Baochip-1x BIO cores (subject to `DIFF-11`). |
| **`JDIFF-09`** | No HRR (`message_hash`), no RFC 9258 external/imported PSK, no ECH, no DTLS/QUIC, no key logging | `handshake.rs:474-476` | `ssl_transcript.cc:121-139`, `tls13_enc.cc:127-130, 308-335, 354, 533-744` | Intentional scope reduction for zero-alloc TLS 1.3-over-TCP X25519 server (PQ clients still work because `parse.rs:229-239` extracts X25519 while skipping `X25519MLKEM768`). |
| **`JDIFF-10`** | Single-record `KeyUpdate` framing & sans-IO `reply_requested` event | `lib.rs:366-410, 451-477` | `tls13_both.cc:680-755` (post-handshake reassembly + automatic queued reply) | Zero-alloc sans-IO design avoids per-connection handshake reassembly buffers; 5-byte `KeyUpdate` is not fragmented by compliant peers. |
| **`JDIFF-11`** | Built-in RFC 8737 `acme-tls/1` isolation (blocks tickets, AppData, KeyUpdate) | `handshake.rs:420, 857`, `lib.rs:341, 368, 458, 490` | Delegated to application callbacks (`SSL_OP_NO_TICKET`, `sid_ctx`, ALPN cb) | Defense-in-depth enforcement directly inside `tls-slim` (must fix `DIFF-07` and `DIFF-05` to close the `acme_alpn_cert_der == None` and `pt[1]` gaps). |
| **`JDIFF-12`** | `#![forbid(unsafe_code)]` via `subtle` (`core_hint_black_box`) & `zeroize` | `Cargo.toml:9-10`, `sha256.rs:4-5, 273-281` | `crypto/mem.cc:261, 307-343` (`OPENSSL_cleanse` inline asm + `CRYPTO_memcmp`) | Idiomatic safe Rust equivalents targeting `riscv32imac-unknown-none-elf` without inline assembly (subject to fixing `DIFF-08` zeroization gaps). |

---

## 5. Baochip-1x Silicon Errata & RV32IMAC Platform Check

- **`BLEP-001`..`007`, `RRC_CR`, `WFI`**: `crates/tls-slim` is `#![no_std]` and `#![forbid(unsafe_code)]` with zero MMIO accesses, zero `WFI` instructions, and zero direct RRAM/SCE register manipulation.
- **RV32IMAC Alignment & Atomics**: All multi-byte wire decodings use `u16/u32/u64::from_be_bytes` on byte arrays (zero unaligned pointer casts); zero atomic operations; `subtle` uses `core_hint_black_box` (no architecture-specific inline asm); `zeroize` uses `core::ptr::write_volatile`.
- **Stack Budget**: Peak per-call stack frame in `process_client_hello` / `hmac_sha256` / `Sha256::compress` is ~1.5 KiB (`HandshakeSlot` and `RecordScratch` live outside call stacks).
- **Hardware Crypto Coupling Note**: `hmac_sha256` dispatches `msg.len() <= 128` to `SymCrypto::sha256` (`sha256.rs:166-175`) — verify in the Baochip-1x SCE HAL audit that the hardware SHA-256 FIFO/digest registers are scrubbed after keyed HMAC/HKDF operations.
