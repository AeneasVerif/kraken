# BSSL-DIFF-1 Security Audit: `tls-slim` ClientHello Parsing, Extensions & Negotiation vs BoringSSL

- **Auditor**: BSSL-DIFF-1 (Cryptographic Security Auditor)
- **Target (`tls-slim`)**:
  - `crates/tls-slim/src/parse.rs` (lines 1–377)
  - `crates/tls-slim/src/handshake.rs` (lines 1–1133; ClientHello deframing, negotiation, HRR/PSK/ALPN/ServerHello/NST interactions)
  - `crates/tls-slim/src/lib.rs` (lines 1–590; `SelectedAlpn`, `TlsError`, alert mapping, `ServerConfig`)
- **Trusted Behavioral Reference (BoringSSL, Google3 HEAD)**:
  - `third_party/openssl/boringssl/src/ssl/extensions.cc`
  - `third_party/openssl/boringssl/src/ssl/handshake_server.cc`
  - `third_party/openssl/boringssl/src/ssl/tls13_server.cc`
  - `third_party/openssl/boringssl/src/ssl/ssl_key_share.cc`
  - Supporting refs: `ssl/ssl_versions.cc`, `ssl/ssl_cipher.cc`, `ssl/s3_both.cc`, `ssl/tls_record.cc`, `ssl/handshake.cc`, `ssl/test/runner/{version,extension,signature_algorithm,tls13,resumption}_tests.go`
- **Target Platform**: Baochip-1x RV32IMAC (`#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocations, single-core cooperative non-blocking event loop)

---

## 1. Executive Summary

Every wire field, extension, negotiation decision, check order, and fatal alert path in `tls-slim`'s `ClientHello` pipeline was audited line-by-line against BoringSSL.

| Classification | Severity | Count |
| :--- | :--- | :---: |
| **REMOVE (Fix to match BoringSSL)** | **CRITICAL** | 0 |
| **REMOVE (Fix to match BoringSSL)** | **HIGH** | 4 |
| **REMOVE (Fix to match BoringSSL)** | **MEDIUM** | 7 |
| **REMOVE (Fix to match BoringSSL)** | **LOW** | 8 |
| **REMOVE Total** | — | **19** |
| **JUSTIFIED DIFFERENCE** | — | **13** |

### Top Risks Requiring Remediation (`HIGH`)
1. **`BSSL-DIFF-1-01` [HIGH] — Missing `HelloRetryRequest` (HRR)**: Standard TLS 1.3 clients that advertise `X25519` in `supported_groups` without predicting an `X25519` `key_share` in `ClientHello1` — including **OpenSSL 3.5+ default PQ clients** (sending only `X25519MLKEM768` initially), P-256-first clients (Java JSSE / FIPS configs), and RFC 8446 empty-`key_share` clients — fail immediately with `handshake_failure` (40).
2. **`BSSL-DIFF-1-02` [HIGH] — `supported_groups` (`0x000a`) Unparsed**: Malformed/empty/odd-length `supported_groups`, missing `supported_groups`, and `X25519` key shares not advertised in `supported_groups` are all silently accepted (violating RFC 8446 §§4.2.8, 9.2 and BoringSSL `extensions.cc:2794-2810`, `tls13_server.cc:683-693`).
3. **`BSSL-DIFF-1-03` [HIGH] — Unmatched ALPN Silently Serves Primary Cert (Breaks RFC 8737 & RFC 7301)**: Offering `ALPN = ["acme-tls/1"]` when unarmed (`acme_alpn_cert_der.is_none()`) or `ALPN = ["h2"]` falls through to `SelectedAlpn::None`, completing the handshake with the primary certificate and permitting HTTP app data instead of aborting with `no_application_protocol` (120).
4. **`BSSL-DIFF-1-04` [HIGH] — Quadratic $O(N^2)$ Duplicate-Extension Scan CPU DoS**: `parse.rs:182-190` rescans all previous extensions from offset 0 on each extension. A single crafted 4096-byte `ClientHello` with ~1,012 unique 0-length extensions triggers ~511,566 inner iterations (~15–20M RV32IMAC cycles), stalling Baochip-1x's cooperative single-threaded event loop for 50–200 ms per packet.

---

## 2. Exhaustive ClientHello Diff Matrix (`tls-slim` vs BoringSSL)

| Wire Component / Check | `tls-slim` Behavior | BoringSSL Behavior | Verdict |
| :--- | :--- | :--- | :--- |
| Handshake type `!= 0x01` | `UnexpectedMessage` (10) | `SSL_AD_UNEXPECTED_MESSAGE` (10) | **PARITY** |
| Body length `!= remaining` | `DecodeError` (50) | `SSL_AD_DECODE_ERROR` (50) | **PARITY** |
| Record `legacy_record_version` | `0x03xx` accepted; else `ProtocolVersion` (70) | `(ver >> 8) == 0x03`; else `SSL_AD_PROTOCOL_VERSION` (70) | **PARITY** |
| Zero-length handshake record | Immediate `UnexpectedMessage` (10) | Up to 32 empty records, then `UNEXPECTED_MESSAGE` (10) | **JUSTIFIED (`JD-10`)** |
| `ClientHello` > `4096` B cap | Rejects at 4096 B with `RecordOverflow` (22) | Rejects at 16384 B with `SSL_AD_ILLEGAL_PARAMETER` (47) | **JUSTIFIED cap (`JD-05`) / REMOVE alert (`BSSL-DIFF-1-16`)** |
| Pre-CH `CT_ALERT` record | Returns `UnexpectedMessage` (emits alert 10) | Processes alert; sends no alert on peer fatal alert | **REMOVE (`BSSL-DIFF-1-18`)** |
| SSLv2 `V2ClientHello` | Rejected (`ProtocolVersion` 70) | Parsed for TLS <= 1.2 (fails TLS 1.3-only with 70) | **JUSTIFIED (`JD-01`)** |
| `legacy_version` (with `supported_versions`) | Ignored (`_legacy_version`) | Ignored (`version_tests.go:227-240`) | **PARITY** |
| `client_random` (32 B) | Read 32 B, unconstrained | Read 32 B, unconstrained | **PARITY** |
| `legacy_session_id` len `> 32` | `DecodeError` (50) | `SSL_AD_DECODE_ERROR` (50) | **PARITY** |
| `legacy_session_id` echo | Exact 0..=32 B echo in `ServerHello` | Exact 0..=32 B echo in `ServerHello` | **PARITY** |
| Middlebox CCS on empty SID | Emitted only if `sid_len > 0` (RFC 8446 §D.4) | Always emitted over TCP (`tls13_server.cc:1073`) | **JUSTIFIED (`JD-09`)** |
| `cipher_suites` framing/parity/GREASE | `<2` or odd -> `DecodeError` (50); GREASE skipped | `<2` or odd -> `DECODE_ERROR` (50); GREASE skipped | **PARITY** |
| Cipher suite set | `TLS_AES_128_GCM_SHA256` (`0x1301`) only; miss -> 40 | `0x1301`, `0x1302`, `0x1303`; miss -> 40 | **JUSTIFIED (`JD-02`)** |
| `TLS_FALLBACK_SCSV` (`0x5600`) | Ignored (unreachable when TLS 1.3-only) | Checked only if negotiated `< max_version` (unreachable when min=max=1.3) | **PARITY** |
| `legacy_compression_methods` | `[]` -> 50; `!= [0x00]` -> 47 (**before** version check) | `[]` -> 50; `!= [0x00]` -> 47 (**after** version check) | **REMOVE ordering (`BSSL-DIFF-1-12`)** |
| Extensions omitted / 0-length / trailing | Omitted -> 70; `0x0000` -> 70; trailing -> 50 | Omitted -> 70; `0x0000` -> 70; trailing -> 50 | **PARITY** |
| Duplicate extensions | $O(N^2)$ scan; returns `IllegalParameter` (47) | $O(N \log N)$ sort; returns `SSL_AD_DECODE_ERROR` (50) upfront | **REMOVE (`BSSL-DIFF-1-04`, `BSSL-DIFF-1-10`)** |
| `supported_versions` (`0x002b`) | TLS 1.3-only; upfront parity check; checked **after** ext loop | TLS 1.3..1.0; early-return loop; checked **before** `tlsext` | **JUSTIFIED (`JD-01`, `JD-11`) / REMOVE order (`BSSL-DIFF-1-12`)** |
| `signature_algorithms` (`0x000d`) | `0x0403` only; miss on full HS -> 40; PSK skips check | Multi-sigalg; miss -> 40 (checked before ticket resumption) | **JUSTIFIED (`JD-04`, `JD-12`)** |
| `supported_groups` (`0x000a`) | **Completely ignored** | Parsed strictly; required with `key_share`; drives HRR | **REMOVE (`BSSL-DIFF-1-02`)** |
| `key_share` (`0x0033`) & PQ & HRR | `X25519` only; no HRR; absent -> 40; early len bailout | `X25519MLKEM768`+classical; HRR; absent -> 109; full scan first | **JUSTIFIED KX (`JD-03`) / REMOVE (`BSSL-DIFF-1-01`, `09`, `15`)** |
| `server_name` / SNI (`0x0000`) | Multi-entry allowed; ignores type/len>255/NUL; empty -> 50 | Strictly 1 `host_name`, `1..=255`, no NUL -> 50 / 112 | **REMOVE (`BSSL-DIFF-1-06`) / JUSTIFIED no-ack (`JD-13`)** |
| `alpn` (`0x0010`) & `acme-tls/1` | Unmatched -> `None`; mixed `acme-tls/1` allowed; priority ignores client order | Unmatched -> `NO_APPLICATION_PROTOCOL` (120); client order | **REMOVE (`BSSL-DIFF-1-03`, `BSSL-DIFF-1-05`)** |
| `pre_shared_key` (`0x0029`) | Last check after missing-modes; binder `<32` -> 50; up to 4 offers | Last check first -> 47; binder `==0` -> 50, wrong len -> 51; index 0 | **REMOVE (`BSSL-DIFF-1-13`, `14`) / JUSTIFIED cap (`JD-07`)** |
| `psk_key_exchange_modes` (`0x002d`) | `allow_psk_ke` option (default `true` in `bao-server`); NST emitted even without modes | `psk_dhe_ke` only; suppresses NST if `!accept_psk_mode` | **REMOVE (`BSSL-DIFF-1-07`, `BSSL-DIFF-1-11`)** |
| `early_data` (`0x002a`) | Unparsed (accepts non-empty); 0-RTT records fail w/ `BadRecordMac` | Body must be empty (else 50); skips <=16 KiB rejected 0-RTT | **REMOVE (`BSSL-DIFF-1-08`) / JUSTIFIED no-0RTT (`JD-08`)** |
| `quic_transport_parameters` (`0x0039`) | Silently ignored on TCP | Rejected on non-QUIC TCP w/ `UNSUPPORTED_EXTENSION` (110) | **REMOVE (`BSSL-DIFF-1-17`)** |
| Empty server `cert_chain` | `HandshakeFailure` (40) after ephemeral keygen | `SSL_AD_INTERNAL_ERROR` (80) before keygen | **REMOVE (`BSSL-DIFF-1-19`)** |
| Optional unimplemented extensions | Ignored per RFC 8446 §4.2 (ECH, OCSP, SCT, ALPS, RPK, etc.) | Parsed/negotiated when configured | **JUSTIFIED (`JD-06`)** |

---

## 3. `REMOVE` Findings (Fix to Match BoringSSL)

### HIGH Severity

---

#### [BSSL-DIFF-1-01] HIGH — Missing `HelloRetryRequest` (HRR) Breaks Standard TLS 1.3 Clients Without an Initial `X25519` Key Share

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **HIGH**
- **`tls-slim` Location**:
  - `crates/tls-slim/src/handshake.rs:417, 474-476, 484-493`
  - `crates/tls-slim/src/lib.rs:67, 85` (`TlsError::MissingX25519Share => 40`)
- **BoringSSL Reference**:
  - `ssl/tls13_server.cc:681-702` (`tls1_get_shared_group` + `ssl_ext_key_share_parse_clienthello` -> `need_hrr = !found_key_share`)
  - `ssl/tls13_server.cc:804-811` (`hs->transcript.UpdateForHelloRetryRequest()`)
  - `ssl/tls13_server.cc:837-1008` (`do_send_hello_retry_request` + `do_read_second_client_hello` + second PSK binder verification)
  - `ssl/extensions.cc:2508-2512` (empty `client_shares` permitted to force HRR)
- **Exploit / Interoperability Risk**:
  When a compliant TLS 1.3 client advertises `X25519` (`0x001d`) in `supported_groups` but does **not** include an `X25519` share in `ClientHello1`'s `key_share` extension, RFC 8446 §4.1.4 and BoringSSL require the server to respond with a `HelloRetryRequest` selecting `GROUP_X25519`, wait for `ClientHello2`, and complete the handshake. `tls-slim` instead immediately aborts with `MissingX25519Share` (`handshake_failure`, alert 40).
  This breaks **major real-world compliant TLS 1.3 clients**:
  1. **OpenSSL 3.5+ default PQ clients** (`X25519MLKEM768:X25519:...`): by default OpenSSL predicts only its *first* group (`X25519MLKEM768`, 1216 B) in `ClientHello1` and relies on `HelloRetryRequest(X25519)` to negotiate classical `X25519` with non-PQ servers.
  2. **P-256-first clients** (e.g., Java JSSE / FIPS-preferred stacks) that predict `secp256r1` in `key_share` while advertising `X25519` in `supported_groups`.
  3. **Empty-`key_share` clients** (RFC 8446 §4.2.8 permits `client_shares = []` to let the server choose via HRR; BoringSSL explicitly supports this at `extensions.cc:2508-2512`).
  4. **Combined with `allow_psk_ke: true` (`BSSL-DIFF-1-11`)**, a resuming client sending `key_share = [X25519MLKEM768]` + `psk_key_exchange_modes = [psk_dhe_ke, psk_ke]` is silently downgraded from forward-secret `psk_dhe_ke` to non-PFS `psk_ke` instead of receiving HRR.
- **Concrete Rust Fix**:
  Add `HsState::AwaitSecondClientHello` and a `HS_FLAG_HRR_SENT` bit to `HandshakeSlot` (zero extra RAM beyond existing `buf` and `transcript`!). When `parsed.has_supported_x25519 && parsed.has_key_share && parsed.x25519_key_share.is_none()` (and `HS_FLAG_HRR_SENT == 0`):
  1. If PSK-DHE resumption was selected on `ClientHello1`, verify CH1's PSK binder first (`tls13_server.cc:778-782`) and save the opened PSK/identity hash so CH2 can re-verify the second binder (`tls13_server.cc:978-984`).
  2. Replace transcript with RFC 8446 §4.4.1 synthetic `message_hash`:
     ```rust
     let ch1_hash = sym.sha256(&self.buf[..ch_len]);
     self.transcript = Sha256::new();
     self.transcript.update(&[0xfe, 0x00, 0x00, 0x20]);
     self.transcript.update(&ch1_hash);
     ```
  3. Encode `HelloRetryRequest` (`ServerHello` with RFC 8446 §4.1.3 SHA-256("HelloRetryRequest") magic `random`: `cf 21 ad 74 e5 9a 61 11 be 1d 8c 02 1e 65 b8 91 c2 a2 11 16 7a bb 8c 5e 07 9e 09 e2 c8 a8 33 9c`, echoed `legacy_session_id`, cipher `0x1301`, `supported_versions = 0x0304`, `key_share = 0x001d`), hash HRR into `self.transcript`, emit HRR (+ middlebox CCS if `legacy_session_id_len > 0`), set `HS_FLAG_HRR_SENT`, reset `buf_len = 0`, transition to `HsState::AwaitSecondClientHello`, and return `Ok(HandshakePoll::WriteOutput(written))`.
  4. In `AwaitSecondClientHello`, tolerate one optional middlebox `ChangeCipherSpec` (`0x01`) record before `ClientHello2` (RFC 8446 §D.4 / `tls_record.cc:151-164`), enforce `ClientHello2` contains a 32-byte `X25519` `key_share` (else `IllegalParameter` 47, `tls13_server.cc:105-108`), verify CH2's PSK binder over `TranscriptHash(message_hash || HRR || truncated_CH2)` if resuming, hash `ClientHello2`, and proceed to `WaitingCrypto` (never sending a second CCS, matching `tls13_server.cc:1073`).

---

#### [BSSL-DIFF-1-02] HIGH — `EXT_SUPPORTED_GROUPS` (`0x000a`) Completely Unparsed and Unvalidated

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **HIGH**
- **`tls-slim` Location**: `crates/tls-slim/src/parse.rs:12-18, 212-240, 370-372`, `crates/tls-slim/src/handshake.rs:474-479`
- **BoringSSL Reference**:
  - `ssl/extensions.cc:2794-2810` (`ext_supported_groups_parse_clienthello`: requires u16-prefixed, non-empty, even-length list, no trailing bytes -> `SSL_AD_DECODE_ERROR` 50)
  - `ssl/extensions.cc:209-258` (`tls1_get_shared_group`)
  - `ssl/tls13_server.cc:683-693`:
    ```cpp
    if (!tls1_get_shared_group(hs, &hs->new_session->group_id)) {
      ssl_send_alert(ssl, SSL3_AL_FATAL,
                     hs->peer_supported_group_list.empty()
                         ? SSL_AD_MISSING_EXTENSION
                         : SSL_AD_HANDSHAKE_FAILURE);
      return ssl_hs_error;
    }
    ```
- **Exploit / Interoperability Risk**:
  `EXT_SUPPORTED_GROUPS` (`0x000a`) falls through to `_ => {}` in `parse.rs:370`. Consequently:
  1. Malformed `supported_groups` extensions (empty list `00 00`, odd length `00 03`, truncated body, trailing garbage) are silently accepted instead of rejected with `DecodeError` (50).
  2. A `ClientHello` that omits `supported_groups` entirely while sending an `X25519` `key_share` is accepted instead of rejected with `MissingExtension` (109) per RFC 8446 §9.2.
  3. A `ClientHello` whose `supported_groups` explicitly excludes `X25519` (e.g., `[secp256r1]`) while carrying a stray `X25519` `key_share` is accepted instead of rejected with `HandshakeFailure` (40) per RFC 8446 §4.2.8 (*"Each KeyShareEntry value MUST correspond to a group offered in the 'supported_groups' extension"*).
- **Concrete Rust Fix**:
  Add `pub const EXT_SUPPORTED_GROUPS: u16 = 0x000a;` and fields `pub has_supported_groups: bool` and `pub has_supported_x25519: bool` to `ParsedClientHello`:
  ```rust
  EXT_SUPPORTED_GROUPS => {
      out.has_supported_groups = true;
      let mut gr = er.sub_u16()?;
      if gr.remaining() < 2 || (gr.remaining() & 1) != 0 || !er.is_empty() {
          return Err(TlsError::DecodeError);
      }
      while !gr.is_empty() {
          if gr.u16()? == GROUP_X25519 {
              out.has_supported_x25519 = true;
          }
      }
  }
  ```
  Then in `handshake.rs` (before key share selection):
  ```rust
  // RFC 8446 §9.2: supported_groups and key_share must either both be present or both absent.
  if parsed.has_supported_groups != parsed.has_key_share {
      return Err(TlsError::MissingExtension);
  }
  // When using ECDHE (all non-psk_ke handshakes):
  if !parsed.has_supported_groups {
      return Err(TlsError::MissingExtension); // alert 109 (tls13_server.cc:690)
  }
  if !parsed.has_supported_x25519 {
      return Err(TlsError::HandshakeFailure); // alert 40 (tls13_server.cc:691)
  }
  ```

---

#### [BSSL-DIFF-1-03] HIGH — Unmatched ALPN (Including Unarmed `acme-tls/1` and `h2`-Only Clients) Silently Completes Handshake With Primary Cert Instead of `no_application_protocol` (120)

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **HIGH**
- **`tls-slim` Location**:
  - `crates/tls-slim/src/parse.rs:34-35, 256-277`
  - `crates/tls-slim/src/handshake.rs:396-403`
  - `crates/tls-slim/src/lib.rs:60-93` (missing `NoApplicationProtocol => 120`)
- **BoringSSL Reference**:
  - `ssl/extensions.cc:1503-1528` (`default_alpn_select_cb` returns `SSL_TLSEXT_ERR_ALERT_FATAL` when no client protocol overlaps server's configured list)
  - `ssl/extensions.cc:1547-1556` (ignores ALPN only when client omitted the extension)
  - `ssl/extensions.cc:1597-1600`:
    ```cpp
    case SSL_TLSEXT_ERR_ALERT_FATAL:
      *out_alert = SSL_AD_NO_APPLICATION_PROTOCOL; // 120
      OPENSSL_PUT_ERROR(SSL, SSL_R_NO_APPLICATION_PROTOCOL);
      return false;
    ```
- **Exploit / Interoperability Risk**:
  `ParsedClientHello` tracks only `alpn_http11` and `alpn_acme_tls1`, not whether the client sent an `EXT_ALPN` extension (`has_alpn`). When a client sends `EXT_ALPN` with **no overlapping protocol**, `handshake.rs:402` silently falls back to `SelectedAlpn::None` and omits ALPN from `EncryptedExtensions`:
  1. **RFC 8737 ACME TLS-ALPN-01 cross-protocol / cert leakage risk**: When a client offers `ALPN = ["acme-tls/1"]` while no challenge is armed (`config.acme_alpn_cert_der.is_none()`), `tls-slim` completes the handshake using the **primary production certificate** and sets `self.alpn = SelectedAlpn::None` (which **permits HTTP application data** and **issues stateless session tickets** at `handshake.rs:857`, bypassing the `self.alpn == SelectedAlpn::AcmeTls1` guards in `lib.rs:341, 368, 458, 490`!). RFC 8737 §3/§6 and RFC 7301 §3.2 mandate aborting with `no_application_protocol` (120).
  2. **HTTP/2-only / gRPC / non-HTTP clients**: A client offering `ALPN = ["h2"]` receives no ALPN and no alert, causing protocol confusion as the client transmits an HTTP/2 preface (`PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n`) into `http-core`'s HTTP/1.1 parser instead of cleanly failing TLS negotiation with alert `120` per RFC 7301 §3.2.
- **Concrete Rust Fix**:
  1. Add `NoApplicationProtocol` to `TlsError` (`lib.rs`) mapping to alert **`120`** (`SSL_AD_NO_APPLICATION_PROTOCOL`).
  2. Track `pub has_alpn: bool` (and `pub alpn_proto_count: u8`, see `BSSL-DIFF-1-05`) in `ParsedClientHello`.
  3. Negotiate ALPN in `handshake.rs`:
     ```rust
     self.alpn = if !parsed.has_alpn {
         SelectedAlpn::None
     } else if parsed.alpn_acme_tls1 {
         // RFC 8737 §§3, 6: acme-tls/1 MUST be the sole ALPN and armed.
         if parsed.alpn_proto_count == 1 && config.acme_alpn_cert_der.is_some() {
             SelectedAlpn::AcmeTls1
         } else {
             return Err(TlsError::NoApplicationProtocol);
         }
     } else if parsed.alpn_http11 {
         SelectedAlpn::Http11
     } else {
         return Err(TlsError::NoApplicationProtocol);
     };
     ```

---

#### [BSSL-DIFF-1-04] HIGH — Quadratic $O(N^2)$ Extension Duplicate Scan Enables Single-Packet CPU DoS on Baochip-1x

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **HIGH**
- **`tls-slim` Location**: `crates/tls-slim/src/parse.rs:174-190`
- **BoringSSL Reference**:
  - `ssl/extensions.cc:60-107` (`tls1_check_duplicate_extensions` collects extension types in one $O(N)$ pass, sorts with $O(N \log N)$ `std::sort` at line 99, and checks adjacent pairs in $O(N)$)
  - Cf. `ssl/extensions.cc:3861` (explicitly noting BoringSSL avoids quadratic loops over untrusted extension elements)
- **Exploit / Failure Scenario**:
  `parse.rs:182-190` re-parses `&ext_slice[..cur_ext_offset]` from byte 0 on every extension:
  ```rust
  let mut prev = Reader::new(&ext_slice[..cur_ext_offset]);
  while !prev.is_empty() {
      let prev_type = prev.u16()?;
      let prev_len = prev.u16()? as usize;
      let _ = prev.take(prev_len)?;
      if prev_type == ext_type { return Err(TlsError::IllegalParameter); }
  }
  ```
  An unauthenticated attacker sends a single 4096-byte `ClientHello` containing `~1,012` unique 0-length unknown extensions (`0x0100..0x04f3`, 4 bytes each). The inner loop runs $\frac{1012 \times 1011}{2} = 511{,}566$ iterations (~15–20M cycles on Baochip-1x's single-core RV32IMAC). Because `BaoWebServer::poll_step` is cooperative and single-threaded, a handful of crafted 4 KiB packets per second stalls all active HTTPS/HTTP connections and triggers keep-alive / hygiene timeouts.
- **Concrete Rust Fix**:
  Perform an $O(N \log N)$ pre-pass using the already-available `scratch: &mut RecordScratch` (16.5 KiB, completely idle during `parse_client_hello`) — **zero extra RAM and zero stack growth**:
  1. Pass `&mut scratch.buf[..2048]` (capacity: 1024 `u16`s, covering the maximum possible `4096 / 4 = 1024` extensions in `MAX_HANDSHAKE_BUF`) into `parse_client_hello` (or a small helper `check_extensions_framing_and_dups(ext_slice, scratch_u16)`).
  2. Pass 1 ($O(N)$): iterate `ext_slice` once, validate every `(u16 type, u16 len, body)` framing (`DecodeError` 50 on truncation), store `ext_type` into the scratch buffer (using `u16::to_ne_bytes` / `[u16; ...]` or `bytemuck`-free byte pairs to remain `#![forbid(unsafe_code)]`), and verify count fits.
  3. Sort the `n` `u16` extension types in-place with an $O(N \log N)$ zero-alloc heapsort (~10,000 comparisons max vs 511,566 byte-parse iterations — **>50x speedup**).
  4. Pass 2 ($O(N)$): scan sorted array for `types[i - 1] == types[i]` -> return `Err(TlsError::DecodeError)` (50, also fixing `BSSL-DIFF-1-10`!).

---

### MEDIUM Severity

---

#### [BSSL-DIFF-1-05] MEDIUM — Mixed ALPN (`["http/1.1", "acme-tls/1"]` or `["acme-tls/1", "http/1.1"]`) Violates RFC 8737 §§3, 6 Isolation and Client Preference Order

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **MEDIUM**
- **`tls-slim` Location**: `crates/tls-slim/src/parse.rs:256-277`, `crates/tls-slim/src/handshake.rs:396-403`
- **BoringSSL Reference**: `ssl/extensions.cc:1503-1528` (`default_alpn_select_cb` iterates client list in client-preference order) + RFC 8737 §§3, 6 (strict isolation of `acme-tls/1` validation connections from application protocols)
- **Exploit / Interoperability Risk**:
  - When `config.acme_alpn_cert_der.is_some()` (during an ACME renewal window), a client sending `ALPN = ["http/1.1", "acme-tls/1"]` gets forced onto `SelectedAlpn::AcmeTls1` (receiving the self-signed ACME validation cert and having HTTP app data rejected) despite preferring `http/1.1`.
  - Conversely, when `acme_alpn_cert_der.is_none()`, a client sending `["acme-tls/1", "http/1.1"]` silently falls back to `SelectedAlpn::Http11` instead of treating mixed `acme-tls/1` as invalid per RFC 8737 §6 (*"clients MUST NOT mix `acme-tls/1` with application protocols"*).
- **Concrete Rust Fix**:
  Increment `out.alpn_proto_count = out.alpn_proto_count.saturating_add(1);` inside the `EXT_ALPN` loop (`parse.rs:265-276`), and enforce the strict isolation logic shown in `BSSL-DIFF-1-03` (`acme-tls/1` is negotiated **only** when `alpn_proto_count == 1 && config.acme_alpn_cert_der.is_some()`, and any mixed or unarmed `acme-tls/1` offer aborts with `TlsError::NoApplicationProtocol` (120)).

---

#### [BSSL-DIFF-1-06] MEDIUM — `EXT_SERVER_NAME` (SNI) Accepts Multiple/Duplicate `ServerName` Entries, Unknown `name_type`, `>255`-Byte Names, and NUL Bytes; Wrong Alert Code

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **MEDIUM**
- **`tls-slim` Location**: `crates/tls-slim/src/parse.rs:351-369`, `crates/tls-slim/src/lib.rs:60-93`
- **BoringSSL Reference**: `ssl/handshake_server.cc:428-477` (`extract_sni`):
  ```cpp
  if (!CBS_get_u16_length_prefixed(&sni, &server_name_list) ||
      !CBS_get_u8(&server_name_list, &name_type) ||
      !CBS_get_u16_length_prefixed(&server_name_list, &host_name) ||
      CBS_len(&server_name_list) != 0 ||
      CBS_len(&sni) != 0) {
    *out_alert = SSL_AD_DECODE_ERROR; // 50
    return false;
  }
  if (name_type != TLSEXT_NAMETYPE_host_name ||
      CBS_len(&host_name) == 0 ||
      CBS_len(&host_name) > TLSEXT_MAXLEN_host_name /* 255 */ ||
      CBS_contains_zero_byte(&host_name)) {
    *out_alert = SSL_AD_UNRECOGNIZED_NAME; // 112
    return false;
  }
  ```
- **Exploit / Interoperability Risk**:
  `parse.rs:361-368` loops `while !list.is_empty()`, discards `_name_type`, enforces no 255-byte cap, and permits embedded `0x00` bytes:
  1. **Duplicate `host_name` SNI smuggling (RFC 6066 §3 violation)**: A ClientHello with two `host_name` entries (`[good.example, evil.example]`) is accepted by `tls-slim`. If an upstream proxy or pre-crypto SNI guard (`OnDemandSniGuard`) reads the first entry while another layer reads the last (or vice versa), SNI routing/filtering can be bypassed.
  2. **Embedded NUL (`0x00`) truncation**: Hostnames like `b"allowed.example\0.evil.example"` pass `tls-slim` and can trigger C-string truncation differentials against middleboxes or external parsers.
  3. **Invalid `name_type` (`!= 0x00`) & `>255`-byte hostnames**: Silently accepted instead of rejected with `unrecognized_name` (112).
  4. **Empty `host_name` (`nlen == 0`) alert divergence**: `tls-slim` returns `DecodeError` (50), whereas BoringSSL returns `SSL_AD_UNRECOGNIZED_NAME` (112). (Note: BoringSSL intentionally does **not** reject non-ASCII bytes in `extract_sni`, leaving hostname policy to higher-level callbacks like `OnDemandSniGuard`.)
- **Concrete Rust Fix**:
  Add `UnrecognizedName => 112` to `TlsError` (`lib.rs`) and replace `parse.rs:351-369` with an exact match to `extract_sni`:
  ```rust
  EXT_SERVER_NAME => {
      let mut list = er.sub_u16()?;
      if !er.is_empty() {
          return Err(TlsError::DecodeError);
      }
      let name_type = list.u8()?;
      let host_name_len = list.u16()? as usize;
      let host_name = list.take(host_name_len)?;
      // BoringSSL handshake_server.cc:453: strictly one ServerName entry.
      if !list.is_empty() {
          return Err(TlsError::DecodeError);
      }
      // BoringSSL handshake_server.cc:460-466: type == host_name (0), 1..=255 bytes, no NUL.
      if name_type != 0x00
          || host_name.is_empty()
          || host_name.len() > 255
          || host_name.contains(&0x00)
      {
          return Err(TlsError::UnrecognizedName);
      }
  }
  ```

---

#### [BSSL-DIFF-1-07] MEDIUM — `NewSessionTicket` Emitted Even When Client Omitted `psk_key_exchange_modes` or Offered No Compatible Mode

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **MEDIUM**
- **`tls-slim` Location**: `crates/tls-slim/src/handshake.rs:33-37, 409-469, 856-869`
- **BoringSSL Reference**:
  - `ssl/extensions.cc:2284-2286` (`hs->accept_psk_mode`)
  - `ssl/tls13_server.cc:159-172` (`add_new_session_tickets`: `if (!hs->accept_psk_mode ...) { *out_sent_tickets = false; return true; }`)
  - BoGo test `TLS13-ExpectNoSessionTicketOnBadKEMode-Server` (`ssl/test/runner/resumption_tests.go:642-651`)
- **Exploit / Interoperability Risk**:
  RFC 8446 §4.2.9 explicitly mandates: *"The server MUST NOT send a NewSessionTicket message if the client did not send a 'psk_key_exchange_modes' extension"* (or advertised no compatible mode). `HandshakeSlot` discards `parsed.psk_dhe_ke` after `process_client_hello` and unconditionally emits `NewSessionTicket` at `handshake.rs:856-869`. Clients that omit `psk_key_exchange_modes` (e.g., intentionally disabling tickets, embedded clients without ticket storage, or PAKE clients) or send only unknown modes (`[0x1a]`) receive an unsolicited `NewSessionTicket` record, causing strict clients to abort the connection with `unexpected_message` and failing BoGo conformance.
- **Concrete Rust Fix**:
  Add `const HS_FLAG_ACCEPT_PSK_MODE: u8 = 0x20;` in `handshake.rs:38`. In `process_client_hello`:
  ```rust
  if parsed.psk_dhe_ke { // (or `|| (config.allow_psk_ke && parsed.psk_ke)` if kept)
      self.flags |= HS_FLAG_ACCEPT_PSK_MODE;
  }
  ```
  In `process_client_finished` (`handshake.rs:856`), add `&& (self.flags & HS_FLAG_ACCEPT_PSK_MODE) != 0` to the `NewSessionTicket` guard (0 extra bytes of RAM).

---

#### [BSSL-DIFF-1-08] MEDIUM — `EXT_EARLY_DATA` (`0x002a`) Unparsed (Accepts Non-Empty Body) and Rejected 0-RTT Records Cause Fatal `BadRecordMac`

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **MEDIUM**
- **`tls-slim` Location**: `crates/tls-slim/src/parse.rs:370-372`, `crates/tls-slim/src/handshake.rs:287-300, 779-810`
- **BoringSSL Reference**:
  - `ssl/extensions.cc:2362-2377` (`ext_early_data_parse_clienthello`: `if (CBS_len(contents) != 0) { *out_alert = SSL_AD_DECODE_ERROR; return false; } hs->early_data_offered = true;`)
  - `ssl/tls13_server.cc:800-802` (`else if (hs->early_data_offered) { ssl->s3->skip_early_data = true; }`)
  - `ssl/tls_record.cc:41, 62-76, 182-195` (when `skip_early_data` is true, AEAD decryption failures on `CT_APPLICATION_DATA` are discarded up to `kMaxEarlyDataSkipped = 16384` bytes; exceeding sends `SSL_AD_UNEXPECTED_MESSAGE` 10; first valid record clears `skip_early_data`)
- **Exploit / Interoperability Risk**:
  1. **Malformed `early_data` extension accepted**: RFC 8446 §4.2.10 defines `ClientHello`'s `early_data` body as `Empty` (0 bytes). Sending a 4-byte `max_early_data_size` (only legal in `NewSessionTicket`) or arbitrary payload in `ClientHello` is silently ignored instead of failing with `DecodeError` (50).
  2. **0-RTT rejection breaks clients holding stale 0-RTT tickets**: Even though `tls-slim` never advertises `early_data` in `NewSessionTicket`, a client holding a 0-RTT-capable ticket from another origin server / CDN / prior deployment that sends `early_data` + pipelined 0-RTT `CT_APPLICATION_DATA` records after `ClientHello` will have its first 0-RTT record fed into `process_client_finished` and aborted with `BadRecordMac` (20) instead of smoothly skipped per RFC 8446 §4.2.10!
- **Concrete Rust Fix**:
  1. In `parse.rs`: define `pub const EXT_EARLY_DATA: u16 = 0x002a;`, add `pub early_data_offered: bool` to `ParsedClientHello`, and handle:
     ```rust
     EXT_EARLY_DATA => {
         if !er.is_empty() {
             return Err(TlsError::DecodeError);
         }
         out.early_data_offered = true;
     }
     ```
  2. In `HandshakeSlot`: add `const HS_FLAG_SKIP_EARLY_DATA: u8 = 0x40;` and `early_data_skipped: u16` (2 bytes), initialized when `parsed.early_data_offered`.
  3. In `process_client_finished`: if `dec_res` returns `Err(CryptoError::AuthFailed)` while `(self.flags & HS_FLAG_SKIP_EARLY_DATA) != 0`, add `5 + rec_len` (saturating) to `self.early_data_skipped`; if `> 16_384`, return `Err(TlsError::UnexpectedMessage)` (`tls_record.cc:69-73`); otherwise clear `HS_FLAG_CF_READY`, reset `buf_len = 0`, and return `Ok(HandshakePoll::NeedInput)`! On first successful decryption, clear `HS_FLAG_SKIP_EARLY_DATA` (`tls_record.cc:195`). (Also skip records with `rlen > MAX_HANDSHAKE_BUF`? Keep `rlen <= MAX_TLS_CIPHERTEXT` accounted for or document the 4 KiB per-record skip cap.)

---

#### [BSSL-DIFF-1-09] MEDIUM — Absent `EXT_KEY_SHARE` Returns `HandshakeFailure` (40) Instead of `MissingExtension` (109)

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **MEDIUM**
- **`tls-slim` Location**: `crates/tls-slim/src/parse.rs:33, 212-240`, `crates/tls-slim/src/handshake.rs:474-476`, `crates/tls-slim/src/lib.rs:67, 85`
- **BoringSSL Reference**:
  - `ssl/extensions.cc:2570-2576`:
    ```cpp
    if (!ssl_client_hello_get_extension(client_hello, &contents, TLSEXT_TYPE_key_share)) {
      OPENSSL_PUT_ERROR(SSL, SSL_R_MISSING_KEY_SHARE);
      *out_alert = SSL_AD_MISSING_EXTENSION; // 109
      return false;
    }
    ```
  - `ssl/tls13_server.cc:688-691` (absent `supported_groups` -> `SSL_AD_MISSING_EXTENSION` 109)
- **Exploit / Interoperability Risk**:
  `ParsedClientHello` only exposes `x25519_key_share: Option<[u8; 32]>`, conflating "absent `key_share` extension" with "`key_share` present without `X25519`". Both return `TlsError::MissingX25519Share` -> alert **`40`** (`handshake_failure`), violating RFC 8446 §9.2 and failing BoringSSL/BoGo tests expecting `missing_extension` (**109**).
- **Concrete Rust Fix**:
  Add `pub has_key_share: bool` to `ParsedClientHello`, set `out.has_key_share = true` in `EXT_KEY_SHARE`, and return `Err(TlsError::MissingExtension)` (109) whenever `!parsed.has_key_share` (or `parsed.has_supported_groups != parsed.has_key_share`) in `handshake.rs` (see `BSSL-DIFF-1-02`).

---

#### [BSSL-DIFF-1-10] MEDIUM — Duplicate Extension Alert Mismatch (`IllegalParameter` 47 vs `DecodeError` 50) and Single-Pass Ordering Divergence

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **MEDIUM**
- **`tls-slim` Location**: `crates/tls-slim/src/parse.rs:170-195, 198-200, 213-215, 242-244, 257-259, 279-281, 352-354`
- **BoringSSL Reference**:
  - `ssl/extensions.cc:60-107, 173-176` (`tls1_check_duplicate_extensions` called inside `ssl_parse_client_hello_with_trailing_data`)
  - `ssl/handshake_server.cc:492-496`: `if (!SSL_parse_client_hello(...)) { ssl_send_alert(ssl, SSL3_AL_FATAL, SSL_AD_DECODE_ERROR); }` (**50**)
  - BoGo `DuplicateExtensionServer-*` (`ssl/test/runner/extension_tests.go:46-58`: asserts `remote error: error decoding message` = alert **50**)
- **Exploit / Interoperability Risk**:
  1. `parse.rs:188` returns `TlsError::IllegalParameter` (**47**) on duplicate extensions instead of BoringSSL's `SSL_AD_DECODE_ERROR` (**50**).
  2. Duplicate `pre_shared_key` (`[psk, psk]`) hits `if seen_psk` at `parse.rs:175` before duplicate detection and also returns `IllegalParameter` (47) instead of `DecodeError` (50).
  3. Because framing and duplicate checks are interleaved with per-extension semantic parsing, a malformed or duplicated *later* extension is masked by semantic errors in an *earlier* extension (e.g., `IllegalParameter` or `MissingExtension` emitted instead of `DecodeError`).
  4. The 6 `seen_mask` duplicate checks (`parse.rs:198, 213, 242, 257, 279, 352`) are now unreachable dead code.
- **Concrete Rust Fix**:
  Solved cleanly together with `BSSL-DIFF-1-04`: run the upfront $O(N \log N)$ framing + duplicate-extension pre-pass over all of `ext_slice` first, returning `Err(TlsError::DecodeError)` (50) on any framing error or duplicate `ext_type`, and delete the 6 redundant `seen_mask` duplicate branches.

---

#### [BSSL-DIFF-1-11] MEDIUM — Optional Non-PFS `psk_ke` Mode (`allow_psk_ke`, Enabled by Default in `bao-server`) Diverges From BoringSSL's PFS-Only Policy and Risks PFS Downgrade

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **MEDIUM**
- **`tls-slim` Location**: `crates/tls-slim/src/lib.rs:128-129`, `crates/tls-slim/src/handshake.rs:417-456, 529-535` (and production caller `crates/bao-server/src/config.rs:143` setting `allow_psk_ke: true` in `BaoServerConfig::default()`!)
- **BoringSSL Reference**:
  - `ssl/extensions.cc:2284-2286`:
    ```cpp
    // We only support tickets with PSK_DHE_KE.
    hs->accept_psk_mode = OPENSSL_memchr(CBS_data(&ke_modes), SSL_PSK_DHE_KE,
                                         CBS_len(&ke_modes)) != nullptr;
    ```
  - `ssl/tls13_server.cc:521-524` (ignores resumption if client did not offer `psk_dhe_ke`; never uses `psk_ke` = `0x00`)
- **Exploit / Security Risk**:
  1. **Loss of Forward Secrecy (PFS)**: Although `ServerConfig::new` defaults `allow_psk_ke: false`, `bao-server`'s `BaoServerConfig::default()` sets `allow_psk_ke: true` (`bao-server/src/config.rs:143`). Any client offering `psk_ke` (`0x00`) resumes with `shared_secret = [0u8; 32]` (`handshake.rs:533`). Compromise of the static 16-byte `ticket_key` (e.g., RAM readout or key rotation lag) retroactively decrypts every `psk_ke` session recorded under that ticket key!
  2. **Silent PFS Downgrade without HRR**: When `allow_psk_ke: true`, a client offering `[psk_dhe_ke, psk_ke]` with `supported_groups = [X25519MLKEM768, X25519]` and `key_share = [X25519MLKEM768]` (no initial `X25519` share) gets `can_psk_dhe == false` and `can_psk_only == true` (`handshake.rs:417-418`), silently downgrading the connection from forward-secret `psk_dhe_ke` to non-PFS `psk_ke` instead of issuing HRR for `X25519`.
- **Concrete Rust Fix**:
  Remove `psk_ke` (`0x00`) acceptance to match BoringSSL's PFS-only policy (always require `psk_dhe_ke` + ephemeral `X25519` DHE — via HRR if `X25519` share was not in CH1). If `allow_psk_ke` must be retained behind an explicit opt-in for specialized embedded tests, set `BaoServerConfig::default().allow_psk_ke = false` AND never fall back to `psk_ke` when `parsed.psk_dhe_ke && parsed.has_supported_x25519` can be satisfied via HRR.

---

### LOW Severity

---

#### [BSSL-DIFF-1-12] LOW — Check-Ordering Divergence: `legacy_compression_methods` and TLS 1.3 Extension Errors Fire Before `supported_versions` Negotiation

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **LOW**
- **`tls-slim` Location**: `crates/tls-slim/src/parse.rs:134-141, 174-374`, `crates/tls-slim/src/handshake.rs:389-391`
- **BoringSSL Reference**: `ssl/handshake_server.cc:492-611` -> `ssl/tls13_server.cc:374`:
  1. `SSL_parse_client_hello` (framing + `compression_methods_len >= 1` + duplicate extensions -> `DECODE_ERROR` 50)
  2. `extract_sni` (SNI validation -> `DECODE_ERROR` 50 / `UNRECOGNIZED_NAME` 112)
  3. `negotiate_version` (`supported_versions` -> `DECODE_ERROR` 50 / `PROTOCOL_VERSION` 70)
  4. `compression_methods == [0x00]` (`SSL_AD_ILLEGAL_PARAMETER` 47)
  5. `ssl_parse_clienthello_tlsext` (`supported_groups`, `signature_algorithms`, `psk_key_exchange_modes`, `early_data`, etc.)
  6. `tls13_server.cc:374` (`pre_shared_key` last-check + syntax) -> `tls13_server.cc:505` (`pre_shared_key` requires `psk_key_exchange_modes`)
- **Exploit / Interoperability Risk**:
  A legacy TLS 1.2 client (omitting `supported_versions` or offering only `[0x0303]`) that advertises `[0x00, 0x01]` compression (valid in TLS 1.2) or sends a malformed TLS 1.3 extension receives `illegal_parameter` (47) or `decode_error` (50) instead of `protocol_version` (70), confusing client version-fallback diagnostics and failing BoGo version-negotiation alert assertions.
- **Concrete Rust Fix**:
  In `parse_client_hello`, follow BoringSSL's exact phase order:
  1. Structural framing (`msg_type`, `body_len`, `sid <= 32`, `cipher_suites >= 2 && even`, `comp >= 1`, `ext_slice` framing + $O(N \log N)$ duplicate check).
  2. Locate and validate `EXT_SERVER_NAME` (if present).
  3. Locate and validate `EXT_SUPPORTED_VERSIONS`; if absent or `0x0304` not listed, return `Err(TlsError::ProtocolVersion)` (70) immediately!
  4. Enforce `comp == [0x00]` -> `Err(TlsError::IllegalParameter)` (47).
  5. Parse remaining TLS 1.3 extensions (`supported_groups`, `key_share`, `signature_algorithms`, `alpn`, `psk_key_exchange_modes`, `early_data`, `quic_transport_parameters`, `pre_shared_key`).

---

#### [BSSL-DIFF-1-13] LOW — `pre_shared_key` Position Check Runs After Missing `psk_key_exchange_modes` Check

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **LOW**
- **`tls-slim` Location**: `crates/tls-slim/src/parse.rs:175-178, 296-302`
- **BoringSSL Reference**:
  - `ssl/tls13_server.cc:374-382` calls `ssl_ext_pre_shared_key_parse_clienthello` (`ssl/extensions.cc:2128-2133`: `SSL_AD_ILLEGAL_PARAMETER` 47 if `pre_shared_key` is not last)
  - `ssl/tls13_server.cc:505-513` checks missing `psk_key_exchange_modes` (`SSL_AD_MISSING_EXTENSION` 109) afterward
- **Exploit / Interoperability Risk**:
  A ClientHello containing `[pre_shared_key, psk_key_exchange_modes]` (valid extensions, wrong order) or `[pre_shared_key, grease_ext]` without `psk_key_exchange_modes` hits `parse.rs:299` first and returns `MissingExtension` (109) instead of BoringSSL's `IllegalParameter` (47).
- **Concrete Rust Fix**:
  Check `if !exts.is_empty() { return Err(TlsError::IllegalParameter); }` as the **very first statement** in the `EXT_PRE_SHARED_KEY` match arm (before checking `psk_key_exchange_modes` or parsing identities/binders), and validate `has_psk_key_exchange_modes` after PSK syntax validation (in `handshake.rs:410` or after parsing `EXT_PRE_SHARED_KEY`).

---

#### [BSSL-DIFF-1-14] LOW — Short Non-Empty PSK Binder (`1..=31` Bytes) Returns `DecodeError` (50) Instead of BoringSSL's `DecryptError` (51)

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **LOW**
- **`tls-slim` Location**: `crates/tls-slim/src/parse.rs:332-336`, `crates/tls-slim/src/handshake.rs:444-447`
- **BoringSSL Reference**:
  - `ssl/extensions.cc:2115-2116` (`SSLOfferedPSKs::Next()` rejects only `CBS_len(&psk.binder) == 0` with `SSL_AD_DECODE_ERROR` 50)
  - `ssl/extensions.cc:2210-2219` (`ssl_verify_psk_binder` rejects `CBS_len(&offered_psk->binder) != verify_data_len` with `SSL_AD_DECRYPT_ERROR` 51)
  - BoGo test `Resume-Server-BinderWrongLength` (`ssl/test/runner/resumption_tests.go:477-490`, asserting `remote error: error decrypting message` = alert **51**)
- **Exploit / Interoperability Risk**:
  Although RFC 8446 §4.2.11 grammar writes `PskBinderEntry<32..255>`, BoringSSL deliberately checks `len == 0` at syntax decode and enforces exact hash length (`32`) during binder MAC verification so any wrong-length binder on a selected ticket emits `decrypt_error` (51) rather than `decode_error` (50). `tls-slim`'s `ct_eq(offer.binder, &expected)` at `handshake.rs:444` already rejects `offer.binder.len() != 32` with `TlsError::DecryptError` (51), so `parse.rs:333` (`if blen < 32`) only causes an alert-code divergence against BoringSSL/BoGo.
- **Concrete Rust Fix**:
  Change `parse.rs:333`:
  ```rust
  if blen == 0 {
      return Err(TlsError::DecodeError);
  }
  ```

---

#### [BSSL-DIFF-1-15] LOW — Early Bailout on Wrong `X25519` Key Share Length (`!= 32`) Skips Remaining `key_share` Syntax Checks

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **LOW**
- **`tls-slim` Location**: `crates/tls-slim/src/parse.rs:221-239`
- **BoringSSL Reference**:
  - `ssl/extensions.cc:2589-2609` (`ssl_ext_key_share_parse_clienthello` finishes scanning all `KeyShareEntry` items — checking `len > 0` -> `SSL_AD_DECODE_ERROR` 50 and duplicate selected group -> `SSL_AD_ILLEGAL_PARAMETER` 47 — before checking point length)
  - `ssl/ssl_key_share.cc:168-173` (`X25519KeyShare::Decap` checks `ciphertext.size() != 32` -> `SSL_AD_ILLEGAL_PARAMETER` 47)
- **Exploit / Interoperability Risk**:
  If `key_share` has `(X25519, len=31)` followed by a truncated entry or `key_len == 0` entry, `tls-slim` bails out early with `IllegalParameter` (47), whereas BoringSSL finishes parsing `key_shares` and returns `DecodeError` (50).
- **Concrete Rust Fix**:
  Store `x25519_key_share: Option<&'a [u8]>` during the `kr` loop (checking only `key_len == 0` -> `DecodeError` and `out.x25519_key_share.is_some()` -> `IllegalParameter` inside the loop), and validate `key_bytes.len() == 32` -> `IllegalParameter` after the loop (or in `handshake.rs` during X25519 setup).

---

#### [BSSL-DIFF-1-16] LOW — Oversized `ClientHello` (> `MAX_HANDSHAKE_BUF`) Returns `RecordOverflow` (22) Instead of `IllegalParameter` (47)

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **LOW**
- **`tls-slim` Location**: `crates/tls-slim/src/handshake.rs:216-218, 231-233`
- **BoringSSL Reference**: `ssl/s3_both.cc:433-436` (`tls_can_accept_handshake_data`: `if (bytes_needed > 4 + ssl_max_handshake_message_len(ssl)) { *out_alert = SSL_AD_ILLEGAL_PARAMETER; return false; }`)
- **Exploit / Interoperability Risk**:
  A 5000-byte `ClientHello` carried in a valid 5000-byte TLS record (`<= 16384` B) is **not** a TLS record overflow; RFC 8446 §6.2 reserves `record_overflow` (22) for records exceeding $2^{14}$ / $2^{14}+256$ bytes. BoringSSL sends `illegal_parameter` (47) when a handshake message exceeds the implementation's handshake message buffer cap.
- **Concrete Rust Fix**:
  Keep `rlen > MAX_TLS_PLAINTEXT` (`handshake.rs:208-210`) returning `TlsError::RecordOverflow` (22), and change `bl + take > MAX_HANDSHAKE_BUF` (line 217) and `ch_len > MAX_HANDSHAKE_BUF` (line 232) to return `Err(TlsError::IllegalParameter)` (47).

---

#### [BSSL-DIFF-1-17] LOW — IANA `quic_transport_parameters` (`0x0039`) Silently Ignored Over TCP Instead of `UnsupportedExtension` (110)

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **LOW**
- **`tls-slim` Location**: `crates/tls-slim/src/parse.rs:370-372`, `crates/tls-slim/src/lib.rs:60-93`
- **BoringSSL Reference**: `ssl/extensions.cc:3210-3220` (`if (!SSL_is_quic(ssl) && !used_legacy_codepoint) { *out_alert = SSL_AD_UNSUPPORTED_EXTENSION; return false; }`)
- **Exploit / Interoperability Risk**:
  RFC 9001 §8.2 prohibits sending IANA codepoint `0x0039` (`quic_transport_parameters`) outside QUIC, and BoringSSL explicitly aborts TCP handshakes containing `0x0039` with `unsupported_extension` (110) to prevent cross-transport confusion.
- **Concrete Rust Fix**:
  Add `UnsupportedExtension => 110` to `TlsError` (`lib.rs`), define `pub const EXT_QUIC_TRANSPORT_PARAMETERS: u16 = 0x0039;` in `parse.rs`, and reject it in `parse_client_hello` with `Err(TlsError::UnsupportedExtension)`.

---

#### [BSSL-DIFF-1-18] LOW — Plaintext `CT_ALERT` Received in `AwaitClientHello` Triggers Outgoing Fatal Alert

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **LOW**
- **`tls-slim` Location**: `crates/tls-slim/src/handshake.rs:201-203`, `crates/tls-slim/src/lib.rs:97-102`
- **BoringSSL Reference**: `ssl/s3_both.cc:512` -> `ssl/tls_record.cc:243-245, 445-500` (`ssl_process_alert`: on fatal peer alert sets `*out_alert = 0` so no fatal alert is sent back)
- **Exploit / Interoperability Risk**:
  If a peer sends a fatal `CT_ALERT` (e.g., `user_canceled` / `internal_error`) before `ClientHello`, `handshake.rs:201` returns `Err(TlsError::UnexpectedMessage)`. `TlsError::alert_to_send()` then returns `Some(10)`, causing `bao-server` to transmit a fatal alert back in response to a fatal alert (violating RFC 8446 §6.2 alert-loop avoidance).
- **Concrete Rust Fix**:
  In `AwaitClientHello` (`handshake.rs:201`), handle `CT_ALERT` similarly to `AwaitClientFinished` (require `rlen == 2` else `DecodeError`, read 2 bytes, and return `Err(TlsError::PeerAlert(level, desc))` for valid fatal/warning alerts — or `IllegalParameter` for invalid level — so `alert_to_send()` returns `None` on fatal peer alerts).

---

#### [BSSL-DIFF-1-19] LOW — Empty Server `cert_chain` Returns `HandshakeFailure` (40) After Ephemeral Keygen Instead of `InternalError` (80) Before Keygen (+ Ticket ALPN Defense-in-Depth)

- **Classification**: `REMOVE (Fix to match BoringSSL)` — **LOW**
- **`tls-slim` Location**: `crates/tls-slim/src/handshake.rs:434, 484-515, 963-983, 1115-1129`
- **BoringSSL Reference**: `ssl/tls13_server.cc:416-420` (`if (creds.empty()) { ssl_send_alert(ssl, SSL3_AL_FATAL, SSL_AD_INTERNAL_ERROR); return ssl_hs_error; }`)
- **Exploit / Failure Scenario**:
  1. When `config.cert_chain` is empty (e.g., unprovisioned boot before ACME completes) and a non-resumed, non-ACME `ClientHello` arrives, `tls-slim` runs `x25519.generate_ephemeral()` and `sym.fill_random()` before `write_certificate_message` fails with `TlsError::HandshakeFailure` (40) instead of BoringSSL's `SSL_AD_INTERNAL_ERROR` (80).
  2. In `try_open_ticket` (`handshake.rs:1115-1129`), `pt[1]` (`alpn`) is returned and discarded (`_tkt_alpn` at line 434) without rejecting `pt[1] == SelectedAlpn::AcmeTls1 as u8` as defense-in-depth.
- **Concrete Rust Fix**:
  1. Check certificate availability immediately after ALPN/PSK selection (before `x25519.generate_ephemeral()`), returning `Err(TlsError::CryptoFault)` (maps to `internal_error` 80) or a dedicated `TlsError::InternalError => 80` if the required cert slice is empty.
  2. In `try_open_ticket` (`handshake.rs:1115`), change `if pt[0] != 1` to `if pt[0] != 1 || pt[1] == SelectedAlpn::AcmeTls1 as u8 { return None; }`.

---

## 4. `JUSTIFIED DIFFERENCE` Catalog (Bare-Metal Baochip-1x Scope Narrowing)

All 13 items below are deliberate differences from BoringSSL that are **cryptographically sound** and **do not break standard RFC 8446 clients** (conditional on resolving the `REMOVE` findings above, specifically HRR `BSSL-DIFF-1-01`).

1. **`JD-01` — TLS 1.3-Only (No TLS 1.2/1.1/1.0, DTLS, QUIC, or SSLv2 `V2ClientHello`)**
   - `parse.rs:10, 207`, `handshake.rs:389-391` vs `handshake_server.cc:105-144`, `s3_both.cc:258-378`, `ssl_versions.cc:60-71`.
   - *Justification*: Matches BoringSSL configured with `min_proto_version = max_proto_version = TLS1_3_VERSION`. Eliminates all legacy CBC, RSA key transport, renegotiation, EMS, and SSLv2 attack surface and saves tens of KiB of RV32 flash. RFC 8446 §D.5 forbids SSLv2 `V2ClientHello` for TLS 1.3.

2. **`JD-02` — Single Cipher Suite `TLS_AES_128_GCM_SHA256` (`0x1301`) Only**
   - `parse.rs:7, 129`, `handshake.rs:392-394` vs `ssl_cipher.cc:1283-1322`.
   - *Justification*: RFC 8446 §9.1 mandates `TLS_AES_128_GCM_SHA256` as the sole MTI TLS 1.3 cipher suite for all clients. Leverages Baochip-1x's RISC-V `Zkne` AES-128 hardware acceleration while avoiding SHA-384 and ChaCha20-Poly1305 code/state overhead; provides full 128-bit AEAD security.

3. **`JD-03` — Single Classical Key Exchange Group `X25519` (`0x001d`) Only (Skipping `X25519MLKEM768`, `MLKEM1024`, P-256/384/521)**
   - `parse.rs:8, 229-238` vs `ssl_key_share.cc:196-391`.
   - *Justification*: Baochip-1x has dedicated BIO/PKE X25519 hardware offload and tight flash/SRAM limits; ML-KEM-768 adds ~15–30 KiB code + ~3 KiB transient state. `X25519` is universally supported by all modern TLS 1.3 clients (and RFC 8446 MTI alongside P-256). **Requires `BSSL-DIFF-1-01` (HRR)** so PQ-only-initial-share clients cleanly fall back to `X25519`.

4. **`JD-04` — Single Signature Algorithm `ecdsa_secp256r1_sha256` (`0x0403`) Only**
   - `parse.rs:9, 251`, `handshake.rs:471-473` vs `extensions.cc:305-331, 5138-5155`.
   - *Justification*: Matches Baochip-1x BIO P-256 ECDSA hardware signer and RRAM keyvault. RFC 8446 §9.1 designates `ecdsa_secp256r1_sha256` as mandatory-to-implement for all TLS 1.3 clients.

5. **`JD-05` — `ClientHello` Buffer Cap `MAX_HANDSHAKE_BUF = 4096` B (vs BoringSSL `16384` B)**
   - `handshake.rs:27` vs `handshake.cc:138`.
   - *Justification*: Fixed-pool SRAM constraint on Baochip-1x (saving 12 KiB per concurrent `HandshakeSlot`). Comfortably holds ~2.5 KiB Chrome/BoringSSL PQ (`X25519MLKEM768` + `X25519` + ticket + extensions) ClientHellos. Only exotic >4 KiB ClientHellos (e.g., dual PQ shares + large ECH + huge ticket) are rejected safely without panic/OOM (alert code fixed to `IllegalParameter` 47 via `BSSL-DIFF-1-16`).

6. **`JD-06` — Optional Unimplemented Extensions Cleanly Ignored per RFC 8446 §4.2**
   - `parse.rs:370-372` vs `extensions.cc:4096-4324`.
   - *Justification*: Covers ECH (`0xfe0d`, incl. ECH GREASE per RFC 9849 §6.2), OCSP `status_request` (`0x0005`), SCT (`0x0012`), `cert_compression` (`0x001b`), `delegated_credential` (`0x0022`), ALPS (`0x44cd`/`0x4469`), `certificate_authorities` (`0x002f`), PAKE, Trust Anchor IDs, RFC 7250 RPK (`0x0013`/`0x0014`), `server_padding`, `channel_id`, `srtp`, `cookie`, and `signature_algorithms_cert` (also unparsed by BoringSSL). RFC 8446 §4.2 explicitly permits ignoring unrecognized/unsupported ClientHello extensions; zero security or interop regression.

7. **`JD-07` — Multi-PSK Offer Storage Cap `MAX_PSK_OFFERS = 4` (vs BoringSSL Index-0-Only Session Tickets)**
   - `parse.rs:20, 324-349`, `handshake.rs:430-460` vs `tls13_server.cc:532-533`.
   - *Justification*: Zero-alloc fixed array `[Option<PskOffer>; 4]` while still syntactically validating *every* offered identity and binder. Checking indices `0..4` is a strict superset of BoringSSL's index-0-only resumption policy; constant-time binder verification with fatal `DecryptError` preserves full RFC 8446 §4.2.11.2 security.

8. **`JD-08` — 0-RTT Early Data Never Accepted or Advertised in `NewSessionTicket`**
   - `handshake.rs:1078-1088` vs `tls13_server.cc:193-240, 704-740`.
   - *Justification*: Eliminates 0-RTT replay attack surface and anti-replay bloom-filter SRAM; matches BoringSSL's own default (`enable_early_data == false`). (ClientHello `early_data` syntax validation and skipping of rejected 0-RTT records are tracked as `BSSL-DIFF-1-08`.)

9. **`JD-09` — Conditional Middlebox-Compatibility `ChangeCipherSpec` (`legacy_session_id_len > 0` per RFC 8446 §D.4)**
   - `handshake.rs:698` vs `tls13_server.cc:1073-1075` (and `tls13_tests.go:473-486`).
   - *Justification*: Strictly follows RFC 8446 §D.4 (identical to OpenSSL and rustls), saving 6 bytes on empty-SID handshakes. RFC 8446 §5 requires every TLS 1.3 client (including BoringSSL) to accept `ServerHello` with or without a dummy CCS. *(Note: if running BoringSSL's BoGo `EmptySessionID-TLS13` suite directly against `tls-slim`, removing `if self.legacy_session_id_len > 0` makes CCS unconditional in 1 line.)*

10. **`JD-10` — Immediate Rejection of Zero-Length Plaintext Handshake Records (`rlen == 0` -> `UnexpectedMessage`)**
    - `handshake.rs:205-207` vs `tls_record.cc:232-241` (which permits up to 32 empty fragments for legacy TLS 1.0–1.2 tolerance).
    - *Justification*: Strictly enforces RFC 8446 §5.1 (*"Implementations MUST NOT send zero-length fragments of Handshake types"*). Prevents empty-record spin loops during pre-auth handshakes without breaking any compliant TLS 1.3 client.

11. **`JD-11` — Upfront Even-Length Check on `supported_versions` (`(vr.remaining() & 1) != 0` -> `DecodeError`)**
    - `parse.rs:203` vs `ssl_versions.cc:327-339` (BoringSSL returns early upon matching `0x0304` before observing a trailing odd byte).
    - *Justification*: Strictly enforces RFC 8446 §4.2.1 (`ProtocolVersion versions<2..254>`). Rejects malformed odd-length vectors without breaking any valid client.

12. **`JD-12` — PSK Resumption Allowed Without `signature_algorithms` Extension (RFC 8446 §9.2)**
    - `handshake.rs:420-473` vs `tls13_server.cc:427-473` (BoringSSL selects an X.509 credential before checking session tickets).
    - *Justification*: RFC 8446 §9.2 explicitly requires `signature_algorithms` only when not authenticating via PSK. No certificate signature is produced during PSK resumption, so no security property is weakened; full handshakes still enforce `has_ecdsa_p256_sha256` (`HandshakeFailure` 40).

13. **`JD-13` — No Empty `server_name` Ack in `EncryptedExtensions` & External SNI Policy (`OnDemandSniGuard`)**
    - `handshake.rs:936-961` vs `extensions.cc:564-578, 4759-4783`.
    - *Justification*: Matches BoringSSL's default (`servername_callback == nullptr` -> `should_ack_sni = false`). Single-domain Baochip-1x hardware delegates SNI allowlisting/ACME-probe handling to `bao-server`'s pre-crypto hook while `tls-slim` enforces wire syntax (once `BSSL-DIFF-1-06` is applied).

---

## 5. Fatal Alert Table Parity (`crates/tls-slim/src/lib.rs:80-93` vs BoringSSL)

| Alert Name | RFC / BoringSSL Code | Currently in `TlsError`? | Required For |
| :--- | :---: | :---: | :--- |
| `unexpected_message` | 10 | Yes (`UnexpectedMessage`) | Wrong handshake msg type, excess handshake data, CCS before CH, >16 KiB skipped early data |
| `bad_record_mac` | 20 | Yes (`BadRecordMac`) | AEAD tag failure |
| `record_overflow` | 22 | Yes (`RecordOverflow`) | Plaintext record `> 16384` B / ciphertext `> 16640` B |
| `handshake_failure` | 40 | Yes (`HandshakeFailure`) | No shared cipher (`0x1301`), no shared sigalg (`0x0403`), no shared group (`X25519` not in `supported_groups`) |
| `illegal_parameter` | 47 | Yes (`IllegalParameter`) | `comp != [0x00]`, `pre_shared_key` not last, PSK id/binder count mismatch, duplicate `X25519` share or len `!= 32`, CH > `MAX_HANDSHAKE_BUF`, all-zero X25519 shared secret |
| `decode_error` | 50 | Yes (`DecodeError`) | Truncation, trailing bytes, **duplicate extensions (`BSSL-DIFF-1-10`)**, malformed extension lists, empty `key_exchange`, non-empty `early_data`, multi-entry SNI |
| `decrypt_error` | 51 | Yes (`DecryptError`) | PSK binder mismatch or **wrong non-zero binder length (`BSSL-DIFF-1-14`)** |
| `protocol_version` | 70 | Yes (`ProtocolVersion`) | Bad record major version (`!= 0x03`), absent `supported_versions` or `0x0304` unsupported |
| `internal_error` | 80 | Fallback `_ => 80` | **Empty server `cert_chain` (`BSSL-DIFF-1-19`)**, crypto faults |
| `missing_extension` | 109 | Yes (`MissingExtension`) | `pre_shared_key` without `psk_key_exchange_modes`, **absent `key_share` or `supported_groups` (`BSSL-DIFF-1-02`, `09`)** |
| **`unsupported_extension`** | **110** | **MISSING — ADD** | **`quic_transport_parameters` (`0x0039`) over TCP (`BSSL-DIFF-1-17`)** |
| **`unrecognized_name`** | **112** | **MISSING — ADD** | **Invalid SNI `name_type != 0`, `len == 0`, `len > 255`, or embedded NUL (`BSSL-DIFF-1-06`)** |
| **`no_application_protocol`** | **120** | **MISSING — ADD** | **Unmatched ALPN, unarmed `acme-tls/1`, or mixed `acme-tls/1` (`BSSL-DIFF-1-03`, `05`)** |

---

## 6. Verified Exact-Parity & RV32IMAC Safety Checks

- **Zero-panic bounds safety (`parse.rs:45-100`)**: `Reader` maintains `self.pos <= self.buf.len()` on all paths; no `unwrap()`/`expect()`/unchecked indexing; no 32-bit `usize` arithmetic overflows (`psk_binders_offset <= ch_msg.len()` holds unconditionally).
- **PSK binder truncation offset (`parse.rs:148, 192, 308`)**: `ext_data_offset_in_msg + er.pos` points to the exact 2-byte `binders` vector length prefix, matching BoringSSL `extensions.cc:2183-2184` byte-for-byte.
- **Constant-time verification & RV32IMAC errata**: `#![forbid(unsafe_code)]`, zero unaligned casts, zero atomics/`WFI`/`RRC_CR` hazards; binder check uses `ct_eq` (`black_box`) and X25519 all-zero secret rejection uses `subtle::ConstantTimeEq`.
- **`legacy_version` & `legacy_session_id` echo**: Exact parity with BoringSSL `version_tests.go:227-240` (`IgnoreLegacyVersion-TLS13`) and `tls13_server.cc:393-396, 1036-1038`.
