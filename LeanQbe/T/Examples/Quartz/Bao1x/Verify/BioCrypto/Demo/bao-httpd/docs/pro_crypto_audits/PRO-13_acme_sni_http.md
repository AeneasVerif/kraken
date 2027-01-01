# Cryptographic & Protocol Security Audit — Slice PRO-13

- **Scope**:
  - `crates/bao1x-acme-net/src/sni_guard.rs` (654 LOC)
  - `crates/bao1x-acme-net/src/http.rs` (457 LOC)
- **Total Audited**: 1,111 LOC
- **Trusted Reference**: Google BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`), RFC 8446 (TLS 1.3), RFC 6066 (SNI), RFC 7301 (ALPN), RFC 8555 (ACME), RFC 8737 (TLS-ALPN-01), RFC 9110 / RFC 9112 (HTTP/1.1), RFC 3986 (URI), RFC 6890 (IPv4 Special-Purpose Registry).
- **Baochip-1x / RV32IMAC Review**: Both files are pure safe Rust (`no_std` + `alloc`), containing no `unsafe`, no MMIO/RRC/WFI accesses, no unaligned pointer casts, and no 32-bit `usize` overflow/panic paths in `parse_client_hello_meta` or `HttpResponseParser`.

---

## Severity Summary

| Severity | Count | Finding IDs |
|---|---:|---|
| **CRITICAL** | 0 | — |
| **HIGH** | 1 | PRO13-01 |
| **MEDIUM** | 4 | PRO13-02, PRO13-03, PRO13-04, PRO13-05 |
| **LOW** | 3 | PRO13-06, PRO13-07, PRO13-08 |
| **INFO** | 1 | PRO13-09 |

---

## Findings

### [HIGH] PRO13-01: Fail-open `OnDemandSniConfig::default()` (`allowed_domains` empty) enables plaintext `ClientHello` nonce reflection and permanent TOFU domain hijacking

- **Location**: `crates/bao1x-acme-net/src/sni_guard.rs:46-73`, `165-174`, `178-200`, `319-329`
- **BoringSSL / RFC Reference**:
  - BoringSSL `ssl/handshake_server.cc:428-477` (`extract_sni`): SNI is untrusted client-supplied data and must be matched against an explicit server-configured identity before privileged actions.
  - RFC 8737 §3 & §6 (`TLS-ALPN-01` validation security considerations).
- **Vulnerability**:
  `OnDemandSniConfig::default()` sets `allowed_domains: Vec::new()`, and `OnDemandSniGuard::is_domain_allowed()` is **fail-open** when `allowed_domains` is empty:
  ```rust
  pub fn is_domain_allowed(&self, host: &str) -> bool {
      if self.config.allowed_domains.is_empty() {
          true
      } else { ... }
  }
  ```
  Additionally, `arm_selfcheck()` (lines 178–200) does not verify `self.locked_domain.is_none()` or `is_valid_public_fqdn(host)`.
- **Concrete Exploit / Failure Scenario**:
  1. Any deployment instantiated with `OnDemandSniConfig::default()` (before its first certificate is provisioned) accepts arbitrary public FQDNs.
  2. An attacker sends a `ClientHello` with `SNI = attacker.example` where `A(attacker.example)` resolves to an attacker-controlled public IPv4.
  3. The Baochip initiates an outbound plaintext TCP connection to `<A(attacker.example)>:443` carrying `client_random = nonce` (`build_selfcheck_client_hello`).
  4. The attacker reads `nonce` from the plaintext `ClientHello` and immediately reflects the identical `ClientHello` back to the Baochip's port 443. `on_incoming_client_hello` marks `probe.passed = true` and starts ACME issuance for `attacker.example`.
  5. By proxying Let's Encrypt's `TLS-ALPN-01` validation to the Baochip (or pointing `attacker.example` to the Baochip's IP under `Port443HairpinOrPublicIpMatch`), ACME succeeds and `on_acme_succeeded` calls `lock_domain("attacker.example")` (persisted to RRAM), permanently hijacking/DoS-ing the device's domain lock. Even if ACME fails, rotating subdomains bypasses the 16-slot negative cache and triggers ACME orders every `global_throttle_ms`.
- **Minimal Exact Fix**:
  Make empty `allowed_domains` **fail-closed** unless an explicit opt-in boolean (e.g. `pub allow_unrestricted_tofu: bool`, defaulting to `false`) is set, and guard `arm_selfcheck()` with `locked_domain.is_none()` and `is_valid_public_fqdn(host)`:
  ```rust
  pub fn is_domain_allowed(&self, host: &str) -> bool {
      if self.config.allowed_domains.is_empty() {
          self.config.allow_unrestricted_tofu
      } else {
          self.config
              .allowed_domains
              .iter()
              .any(|d| d.eq_ignore_ascii_case(host))
      }
  }
  ```
  And in `arm_selfcheck`:
  ```rust
  if self.locked_domain.is_some() || !is_valid_public_fqdn(host) || !self.is_domain_allowed(host) {
      return None;
  }
  ```

---

### [MEDIUM] PRO13-02: `parse_client_hello_meta` diverges from BoringSSL on duplicate extensions, trailing bytes, empty ALPN protocols, and ClientHello field bounds

- **Location**: `crates/bao1x-acme-net/src/sni_guard.rs:564-644`
- **BoringSSL Reference**:
  - `ssl/extensions.cc:60-95, 173-177` (`tls1_check_duplicate_extensions`, `ssl_parse_client_hello_with_trailing_data`): enforces `CBS_len(&session_id) <= 32`, `CBS_len(&cipher_suites) >= 2 && (len & 1) == 0`, `CBS_len(&compression_methods) >= 1`, exact extension block bounds, and rejects duplicate extension types (RFC 8446 §4.2).
  - `ssl/handshake_server.cc:441-467` (`extract_sni`): enforces `CBS_len(&server_name_list) == 0`, `CBS_len(&sni) == 0`, `host_name` non-empty and `<= 255`, and no NUL bytes.
  - `ssl/extensions.cc:1456-1470, 1561-1568` (`ssl_is_valid_alpn_list`, `ssl_negotiate_alpn`): enforces `CBS_len(&contents) == 0`, non-empty `protocol_name_list`, and rejects zero-length protocol names (`plen == 0`, RFC 7301 §3.1).
- **Vulnerability**:
  1. **Duplicate extension smuggling**: `parse_client_hello_meta` does not reject duplicate extension types. If two `server_name` (`0x0000`) extensions are sent, `sni` is overwritten by the **last** extension (or cleared to `None` if the second fails UTF-8 decoding), diverging from BoringSSL (which rejects duplicates) and any downstream TLS parser that inspects the first `server_name` extension.
  2. **Unchecked trailing data**: Silently ignores trailing bytes after `compression_methods` (when 1 byte remains), after `exts_len` (`pos + exts_len < ch.len()`), inside `exts` (1–3 trailing bytes), inside `server_name` (`2 + list_len < edata.len()` or `3 + nlen < list.len()`), and inside `alpn` (`2 + list_len < edata.len()`).
  3. **Invalid ALPN / SNI / ClientHello lengths**: Accepts `plen == 0` in ALPN (`first_alpn = Some(b"")`), silently `break`s on truncated ALPN entries instead of returning `None`, accepts `nlen == 0` in SNI, and skips `sid_len <= 32`, `cs_len >= 2 && cs_len % 2 == 0`, and `cm_len >= 1`.
- **Concrete Exploit / Failure Scenario**:
  A peer sends a `ClientHello` containing two `server_name` extensions (first `legit.example`, second `evil.example` or invalid UTF-8) or malformed ALPN (`plen == 0` followed by `acme-tls/1`). `OnDemandSniGuard` and the downstream TLS stack disagree on the extracted SNI/ALPN, bypassing or confusing `OnDemandSniGuard` routing decisions.
- **Minimal Exact Fix**:
  Enforce BoringSSL-equivalent strict framing in `parse_client_hello_meta`:
  - Check `sid_len <= 32`, `cs_len >= 2 && (cs_len & 1) == 0`, `cm_len >= 1`.
  - Require either `pos == ch.len()` (no extensions) or `pos + 2 + exts_len == ch.len()` and `epos == exts.len()`.
  - Track `seen_sni` / `seen_alpn` (and reject duplicates by returning `None`).
  - For `0x0000` (SNI): require `2 + list_len == edata.len()`, `3 + nlen == list.len()`, `nlen > 0`, and `!name_bytes.contains(&0)`.
  - For `0x0010` (ALPN): require `list_len > 0`, `2 + list_len == edata.len()`, and `plen > 0` for every entry; return `None` on truncation instead of `break`.

---

### [MEDIUM] PRO13-03: Compiler-optimizable `#[inline] fn ct_eq_32` without optimization barrier

- **Location**: `crates/bao1x-acme-net/src/sni_guard.rs:646-654`
- **BoringSSL Reference**: `crypto/mem.cc:333-343` (`CRYPTO_memcmp`, non-inlined in a separate translation unit) and `crypto/internal.h:281-286` (`value_barrier_u64` inline-asm compiler barrier).
- **Vulnerability**:
  ```rust
  #[inline]
  fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
      let mut diff = 0u8;
      for i in 0..32 {
          diff |= a[i] ^ b[i];
      }
      diff == 0
  }
  ```
  Marking `ct_eq_32` `#[inline]` without `core::hint::black_box` (or volatile/asm barrier) allows LLVM — especially when inlined directly into the `if` condition at `sni_guard.rs:230` on RV32IMAC — to optimize the XOR-OR loop into short-circuiting word/byte comparisons (`bcmp`/early-exit branch).
- **Concrete Exploit / Failure Scenario**:
  LLVM replaces the loop with an early-exit comparison; response timing between `CloseSelfCheckProbe` vs `ContinueNormalTls` leaks matching prefix bytes of the active 256-bit probe `nonce`, violating the documented constant-time invariant.
- **Minimal Exact Fix**:
  ```rust
  #[inline(never)]
  fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
      let mut diff = 0u8;
      for i in 0..32 {
          diff |= core::hint::black_box(a[i] ^ b[i]);
      }
      core::hint::black_box(diff) == 0
  }
  ```

---

### [MEDIUM] PRO13-04: `ParsedUrl::parse` authority/host parsing flaws (empty-host colon fallthrough, `?`/`#` in host, fragment in request-target, leading `+` in port/IPv4)

- **Location**: `crates/bao1x-acme-net/src/http.rs:38-107`
- **BoringSSL / RFC Reference**:
  - RFC 3986 §3.2 (`authority = [ userinfo "@" ] host [ ":" port ]`, `port = *DIGIT`)
  - RFC 9112 §3.2 (request-target MUST NOT include `#fragment`)
  - RFC 8555 §6.1 / `crates/bao1x-acme-net/src/lib.rs:506-510` (origin pinning depends on canonical `ParsedUrl::{use_tls, host, port}`)
- **Vulnerability**:
  1. **Colon fallthrough (lines 56–65)**:
     ```rust
     let (host, port) = match authority.rsplit_once(':') {
         Some((h, p)) if !h.is_empty() => { ... }
         _ => (authority, default_port),
     };
     ```
     For `"https://:443/"`, `rsplit_once(':')` yields `Some(("", "443"))`, fails the `if !h.is_empty()` guard, and falls through to `_`, returning `Ok(ParsedUrl { host: ":443", port: 443, .. })`. For `"https://a:b:443/"`, it returns `host = "a:b", port = 443`, emitting `Host: a:b\r\n`.
  2. **Missing `?`/`#` delimiters (lines 47–50, 70–75)**: `rest.find('/')` ignores `?` and `#`, so `"https://acme.org?q=1"` sets `host = "acme.org?q=1"`, and `"https://acme.org/dir#frag"` sends `GET /dir#frag HTTP/1.1` on the wire.
  3. **Permissive host charset (line 67)**: Only rejects `b <= b' ' || b == 0x7f`, allowing `:`, `?`, `#`, `\`, `[`, `]`, `%`, and non-ASCII bytes (`>= 0x80`) in `host`.
  4. **Leading `'+'` accepted in unsigned integer parses (lines 58, 103)**: Rust's `u16::from_str` and `u8::from_str` accept a leading `'+'`, so `"https://acme.org:+443/"` parses as `port = 443`, and `parse_ipv4_literal("+10.+77.+0.+1")` returns `Some([10, 77, 0, 1])`.
- **Concrete Exploit / Failure Scenario**:
  A compromised or buggy ACME directory / `Location` redirect URL containing non-canonical authority/port/fragment syntax (e.g., `https://acme.org:+443/order#x` or `https://:443/`) is accepted by `ParsedUrl::parse` and emitted into outbound HTTP/1.1 `Host:` / request-target headers or DNS queries, potentially causing proxy/origin desynchronization or invalid wire requests.
- **Minimal Exact Fix**:
  - Split `rest` on the earliest of `'/'`, `'?'`, or `'#'`; reject `'#'` anywhere in the URL (or strip fragment); if the delimiter is `'?'`, prepend `'/'` to form `path`.
  - In `authority`: if `authority.contains(':')`, split with `split_once(':')`, reject empty `h`, empty `p`, or any second `':'`, and require `p.bytes().all(|b| b.is_ascii_digit())`.
  - Require `host.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'-')` (and reject non-ASCII `>= 0x80` in `path`).
  - In `parse_ipv4_literal`, require `part.bytes().all(|b| b.is_ascii_digit())` before `part.parse::<u8>()`.

---

### [MEDIUM] PRO13-05: `HttpResponseParser::feed` bypasses `MAX_HTTP_HEADER_BYTES` (8 KiB) and `parse_headers` allows RFC 9112 §6.3 framing ambiguities / bare LF

- **Location**: `crates/bao1x-acme-net/src/http.rs:212-246`, `288-354`, `412-414`
- **RFC Reference**: RFC 9112 §4 (Status-Line), §5 (Field Syntax), §6.3 (Message Body Length), §7.1.1 (Chunk Size).
- **Vulnerability**:
  1. **Header size cap bypass (lines 220, 233–238)**:
     Before `headers_done`, `cap` is `MAX_HTTP_HEADER_BYTES + MAX_HTTP_BODY_BYTES + 1024` (41,984 B). When `find_crlf_crlf(&self.buf)` returns `Some(end)`, `end` is **not** compared against `MAX_HTTP_HEADER_BYTES`, and the `else if self.buf.len() > MAX_HTTP_HEADER_BYTES` check is skipped. A peer sending up to ~41 KiB of headers ending in `\r\n\r\n` bypasses the 8 KiB header cap by >5× on constrained Baochip SRAM.
  2. **Conflicting / duplicate framing headers (lines 328–351)**:
     - Duplicate `Content-Length` headers with differing values silently overwrite `content_len` (last-write-wins) instead of returning `HttpError::MalformedResponse` (RFC 9112 §6.3).
     - Responses containing *both* `Transfer-Encoding` and `Content-Length` are accepted instead of rejected.
     - `Transfer-Encoding` checks `val.to_ascii_lowercase().contains("chunked")`, matching bogus tokens like `"notchunked"` or `"chunked, gzip"` (RFC 9112 §6.3 requires `chunked` to be the final transfer-coding).
  3. **Bare `\r`/`\n` in header values & leading `'+'` in numeric fields (lines 291, 299, 318–331, 413)**:
     `head.split("\r\n")` does not reject bare `\r` or `\n` inside `Replay-Nonce`, `Location`, or `Date` header values; `parse::<u16>()`, `parse::<usize>()`, `parse::<u64>()`, and `usize::from_str_radix(..., 16)` accept a leading `'+'`.
- **Concrete Exploit / Failure Scenario**:
  A malicious or MITM HTTP peer (e.g., plain HTTP mock CA or compromised proxy) sends a 40 KiB header block to exceed the 8 KiB header budget, injects bare `\n` into `Replay-Nonce` / `Date`, or uses conflicting `Content-Length` / `Transfer-Encoding` headers to desynchronize framing with an intermediary.
- **Minimal Exact Fix**:
  - In `feed()`, immediately after `if let Some(end) = find_crlf_crlf(&self.buf)`:
    ```rust
    if end > MAX_HTTP_HEADER_BYTES {
        return Err(HttpError::HeadersTooLarge);
    }
    ```
  - In `parse_headers()`: reject any header line containing bare `\r` or `\n`; reject `status` unless `code_str.len() == 3 && code_str.bytes().all(|b| b.is_ascii_digit())`; reject duplicate `Content-Length` with a different value; reject responses with both `Transfer-Encoding` and `Content-Length`; check that the last comma-separated `Transfer-Encoding` token equals `"chunked"` (case-insensitive); require `is_ascii_digit()` / `is_ascii_hexdigit()` before integer parsing.

---

### [LOW] PRO13-06: `ActiveSelfCheck` nonce lacks zeroization on `Drop` and is exposed by `#[derive(Debug)]`

- **Location**: `crates/bao1x-acme-net/src/sni_guard.rs:97-104`, `113-122`
- **BoringSSL Reference**: `crypto/mem.cc:329-331` (`OPENSSL_cleanse` / `OPENSSL_clear_free`).
- **Vulnerability**: `ActiveSelfCheck` derives `Debug` and `Clone` and does not zeroize `pub nonce: [u8; 32]` on `Drop`.
- **Concrete Exploit / Failure Scenario**: Debug-formatting `OnDemandSniGuard` or `ActiveSelfCheck` into logs exposes an active probe nonce during its 5-second validity window; leaving the nonce in freed SRAM violates defense-in-depth zeroization hygiene.
- **Minimal Exact Fix**: Implement a manual `fmt::Debug` that redacts `nonce` (`"<redacted>"`) and implement `Drop` for `ActiveSelfCheck` using `core::ptr::write_volatile` to zero `self.nonce`.

---

### [LOW] PRO13-07: `format_acme_http1` does not defensively guard against CRLF injection when `ParsedUrl` is constructed directly

- **Location**: `crates/bao1x-acme-net/src/http.rs:30-35`, `110-139`
- **RFC Reference**: RFC 9112 §3 & §5 (HTTP/1.1 request splitting / CRLF injection).
- **Vulnerability**: `ParsedUrl` exposes `pub host: String` and `pub path: String`. While `ParsedUrl::parse` rejects `\r`/`\n`, `format_acme_http1` formats `url.path` and `url.host` directly without validating that they are free of `\r`/`\n`.
- **Concrete Exploit / Failure Scenario**: Any caller constructing or mutating `ParsedUrl` directly without going through `ParsedUrl::parse` can introduce HTTP header/request injection.
- **Minimal Exact Fix**: Make `ParsedUrl` fields private with read-only accessors (enforcing `ParsedUrl::parse` as the sole constructor), or validate `!contains(['\r', '\n'])` in `format_acme_http1`.

---

### [LOW] PRO13-08: `HttpResponseParser` terminates prematurely on `1xx` informational responses

- **Location**: `crates/bao1x-acme-net/src/http.rs:343-345`, `358-361`
- **RFC Reference**: RFC 9110 §15.2 (Informational `1xx` responses).
- **Vulnerability**: Receiving an interim `100 Continue` or `103 Early Hints` causes `parse_headers` to set `body_mode = BodyMode::None`, after which `consume_body` clears `self.buf` (discarding the subsequent `200 OK` response) and marks `self.done = true` with `status = 100`.
- **Concrete Exploit / Failure Scenario**: An ACME server or reverse proxy emitting `100 Continue` on `POST` causes ACME requests to fail with unexpected status `100`.
- **Minimal Exact Fix**: For `matches!(status, 100..=199)` (excluding `101`), keep `self.headers_done = false`, reset parsed header fields, and loop in `feed()` to parse the final response headers.

---

### [INFO] PRO13-09: Minor validation and hygiene items

1. **`build_selfcheck_client_hello` (`sni_guard.rs:501-515`)**: Silently truncates `host` to 253 bytes (`host_bytes.len().min(253)`) and emits an invalid zero-length SNI `HostName` if `host` is empty. Callers should only pass validated FQDNs (addressed by adding `is_valid_public_fqdn` in `arm_selfcheck`, PRO13-01).
2. **`is_valid_public_fqdn` (`sni_guard.rs:437-449`)**: Does not block `.onion` (RFC 7686), `.alt` (RFC 9476), or `.arpa` beyond `home.arpa`.
3. **`is_public_unicast_ipv4` (`sni_guard.rs:455-494`)**: Covers all major RFC 6890 private/reserved ranges accurately; only deprecated `192.88.99.0/24` (6to4 relay anycast, RFC 7526) is omitted.
