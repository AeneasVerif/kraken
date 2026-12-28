# Cryptographic Security Audit — Slice PRO-16: ACME v2 Client & Renewal Scheduler

- **Target Files**:
  - `crates/acme-min/src/client.rs` (950 LOC)
  - `crates/acme-min/src/renew.rs` (167 LOC)
- **Supporting Context Inspected (Read-Only)**: `crates/acme-min/src/{jws.rs,json.rs,der.rs,alpn01.rs,csr.rs,sntp.rs}`, `crates/bao-traits/src/lib.rs`
- **Trusted References**:
  - Google BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`)
  - RFC 8555 (ACME v2), RFC 8737 (TLS-ALPN-01), RFC 5280 (X.509)
- **Scope**: State transitions, `badNonce` retry caps, `Replay-Nonce` handling, challenge authorization binding, CSR finalization & certificate binding, renewal thresholds & backoff, `CryptoError::QueueFull` handling, constant-time/zeroization, and Baochip-1x embedded safety.

---

## Executive Summary

| Severity | Count |
| --- | --- |
| CRITICAL | 0 |
| HIGH | 2 |
| MEDIUM | 4 |
| LOW | 4 |
| INFO | 1 |

`AcmeClient` and `RenewalScheduler` cleanly keep private keys isolated behind `AsyncP256Sign` (no secret material is copied into client state, so no zeroization or timing side-channel gaps exist in these two files). `badNonce` retries are properly bounded at `MAX_BAD_NONCE_RETRIES = 3`, and `PreparePost` / `BuildCsr` handle `CryptoError::QueueFull` non-blockingly.

However, the audit identified **2 HIGH** and **4 MEDIUM** issues:
1. **No public-key binding check on downloaded leaf certificates** (and a `NewOrder` `status == "valid"` shortcut that bypasses CSR finalization), risking installation of a leaf certificate that does not match `leaf_signer`.
2. **Unvalidated server-supplied `identifier.value`** in `FetchAuthz`, turning `TlsAlpn01` into an arbitrary-domain self-signed X.509 signing oracle using the production `leaf_signer`.
3. **Unvalidated HTTP-01/ALPN-01 challenge `token`**, **unhandled `QueueFull` in `TlsAlpn01` signing**, **missing HTTPS downgrade & length protections on server-supplied URLs/arrays**, and **unclamped `Retry-After` delays**.

---

## Findings

### [HIGH-1] Missing Leaf Certificate Public-Key Binding Verification in `DownloadCert` (and `NewOrder` `status == "valid"` Shortcut)

- **Location**: `crates/acme-min/src/client.rs:842-869` and `crates/acme-min/src/client.rs:617-622`
- **BoringSSL Reference**:
  - `ssl/ssl_credential.cc:280-316` (`SSLCredential::SetLeafCert` parses the leaf certificate's SPKI via `ssl_cert_parse_pubkey` and enforces `ssl_compare_public_and_private_key(new_pubkey.get(), privkey.get())` before installing a leaf cert)
  - `ssl/ssl_cert.cc:179-184` (`ssl_parse_cert_chain` validates leaf SPKI extraction on chain load)
- **Exploit / Failure Scenario**:
  In `PostStep::DownloadCert`, `AcmeClient` parses the PEM chain and extracts `(not_before_unix, not_after_unix)` from `chain_der[0]`, then immediately emits `AcmeAction::Done(IssuedCertificate { ... })`. It never verifies that:
  1. `chain_der[0]`'s `SubjectPublicKeyInfo` matches `leaf_signer.public_key_sec1()`;
  2. `not_after_unix > not_before_unix`;
  3. Intermediate certificates `chain_der[1..]` are well-formed DER sequences.

  Furthermore, in `PostStep::NewOrder` (`client.rs:617-622`), if the ACME server deduplicates an order and returns an already-`"valid"` order with a `certificate` URL, `AcmeClient` skips `BuildCsr` and `FinalizeOrder` and downloads the previously issued certificate. If `leaf_signer` was rotated (or if a misbehaving/compromised server substitutes a certificate for a different key), `AcmeClient` blindly returns the mismatched certificate. Persisting it to `SlotId::CertBundle` bricks all subsequent TLS 1.3 handshakes because clients reject `CertificateVerify`.
- **Minimal Exact Fix**:
  Add a `parse_x509_spki_p256(&chain_der[0])` helper in `der.rs` and verify it equals `leaf_signer.public_key_sec1()` (and `not_after_unix > not_before_unix`) in `PostStep::DownloadCert` before transitioning to `State::Done`:
  ```rust
  let cert_pk = match parse_x509_spki_p256(&chain_der[0]) {
      Ok(pk) => pk,
      Err(e) => {
          self.fail(challenges, AcmeError::Der(e));
          return;
      }
  };
  if cert_pk != leaf_signer.public_key_sec1() || not_after_unix <= not_before_unix {
      self.fail(challenges, AcmeError::BadOrder);
      return;
  }
  ```

---

### [HIGH-2] Unvalidated Authorization `identifier.value` Creates Arbitrary-Domain `TLS-ALPN-01` Signing Oracle

- **Location**: `crates/acme-min/src/client.rs:685-705` (also `client.rs:629-684` for `Http01`)
- **RFC / BoringSSL Reference**:
  - RFC 8555 §7.1.4 (Authorization Objects — `identifier` and `wildcard` fields)
  - RFC 8737 §3 (`TLS-ALPN-01` MUST only be used for `dns` identifiers and MUST NOT be used for wildcard domains; SAN must match the requested identifier)
  - BoringSSL `ssl/ssl_credential.cc:280-316` (strict credential-to-identity binding before serving a certificate)
- **Exploit / Failure Scenario**:
  In `PostStep::FetchAuthz`, for `ChallengeKind::TlsAlpn01`:
  ```rust
  let domain = find_raw_field(resp.body, "identifier")
      .and_then(|id_obj| find_string_field(id_obj, "value"))
      .or_else(|| self.config.domains.get(idx).cloned())
      .unwrap_or_else(|| self.config.domains[0].clone());
  ```
  `AcmeClient` never checks that:
  1. `identifier.type == "dns"`;
  2. `wildcard` is not `true` (neither `http-01` nor `tls-alpn-01` can validate wildcards);
  3. `domain` actually matches an entry in `self.config.domains` (case-insensitively).

  A compromised/malicious ACME server or redirect can return `"identifier": {"type": "dns", "value": "victim.example.com"}` and cause `AcmeClient` to sign a self-signed X.509 certificate for `victim.example.com` using the production `leaf_signer` key and publish it on TLS ALPN `acme-tls/1`.
- **Minimal Exact Fix**:
  Require `identifier.type == "dns"`, reject `"wildcard": true`, and verify `domain` is in `self.config.domains` for both `Http01` and `TlsAlpn01`:
  ```rust
  let Some(id_obj) = find_raw_field(resp.body, "identifier") else {
      self.fail(challenges, AcmeError::BadAuthz);
      return;
  };
  let id_type = find_string_field(id_obj, "type");
  let id_val = find_string_field(id_obj, "value");
  if id_type.as_deref() != Some("dns")
      || find_raw_field(resp.body, "wildcard") == Some(b"true")
  {
      self.fail(challenges, AcmeError::BadAuthz);
      return;
  }
  let Some(domain) = id_val.filter(|d| {
      self.config.domains.iter().any(|cfg| cfg.eq_ignore_ascii_case(d))
  }) else {
      self.fail(challenges, AcmeError::BadAuthz);
      return;
  };
  ```

---

### [MEDIUM-1] Unvalidated Challenge `token` Violates RFC 8555 §8.3 (Path-Traversal / Injection Risk)

- **Location**: `crates/acme-min/src/client.rs:650-683`
- **RFC Reference**: RFC 8555 §8.3 ("Clients SHOULD verify that the token value contains only characters from the base64url alphabet"), RFC 8737 §3.
- **Exploit / Failure Scenario**:
  `token` is extracted from the challenge JSON object and passed directly into `key_authorization(&token, &thumbprint)` and `challenges.set_http01(token.as_bytes(), key_auth.as_bytes())` with zero validation. A malicious or buggy server can supply an empty token, a huge token (heap exhaustion on Baochip-1x), or characters like `/`, `..`, `\r\n`, or whitespace.
- **Minimal Exact Fix**:
  Validate `token` before computing `key_authorization`:
  ```rust
  fn is_valid_base64url_token(s: &str) -> bool {
      (16..=128).contains(&s.len())
          && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
  }
  ```
  Fail with `AcmeError::BadAuthz` if `!is_valid_base64url_token(&token)`.

---

### [MEDIUM-2] `CryptoError::QueueFull` Permanently Fails `TLS-ALPN-01` Issuance Instead of Retrying

- **Location**: `crates/acme-min/src/client.rs:704-716` (compare with `client.rs:322-326` and `client.rs:423`)
- **Exploit / Failure Scenario**:
  On Baochip-1x, `AsyncP256Sign` shares a bounded hardware signing queue with active TLS 1.3 handshakes. Both `State::PreparePost` (`line 322`) and `State::BuildCsr` (`line 423`) handle `Err(CryptoError::QueueFull)` by returning `AcmeAction::PendingCrypto` and retrying on the next `poll()` tick. However, `PostStep::FetchAuthz` calls `leaf_signer.submit_p256_sign(&tbs_digest)` directly inside `on_http_response` (`line 704`) and treats `Err(CryptoError::QueueFull)` identically to a fatal hardware error, aborting the entire ACME issuance and triggering exponential renewal backoff.
- **Minimal Exact Fix**:
  Introduce `State::BuildAlpnCert { idx, challenge_url, tbs, tbs_digest }` (transitioned to from `FetchAuthz`) and submit `leaf_signer.submit_p256_sign(&tbs_digest)` inside `poll()`, returning `AcmeAction::PendingCrypto` on `Err(CryptoError::QueueFull)`.

---

### [MEDIUM-3] Missing HTTPS Downgrade Protection and Bounds Checks on Server-Supplied URLs and `authorizations`

- **Location**: `crates/acme-min/src/client.rs:504-516, 592-596, 604-615, 653, 792, 819`
- **RFC Reference**: RFC 8555 §6.1 (HTTPS transport requirement), §7.4.
- **Exploit / Failure Scenario**:
  1. **HTTPS -> HTTP Downgrade**: None of the server-supplied URLs (`newNonce`, `newAccount`, `newOrder`, `Location`, `finalize`, `authorizations[*]`, `challenge_url`, `certificate`) are checked against the scheme of `config.directory_url`. If `directory_url` is `https://...`, a server-supplied `http://...` URL silently downgrades subsequent ACME calls to plaintext HTTP, enabling MITM interception or certificate substitution.
  2. **Empty `Location`**: In `NewAccount` (`line 592`), an empty `Location: ""` header is accepted and stored as `self.account_url = Some("")`.
  3. **Unbounded `authorizations` Array**: `NewOrder` (`line 611`) stores all strings from `"authorizations"` without any cap (e.g. `MAX_AUTHORIZATIONS = 32` or `self.config.domains.len().saturating_mul(2)`), allowing memory exhaustion on Baochip-1x.
- **Minimal Exact Fix**:
  Add a helper `validate_acme_url(&self, url: &str) -> bool` requiring `!url.is_empty()`, `url.len() <= 512`, and `url.starts_with("https://")` whenever `self.config.directory_url.starts_with("https://")` (or `http://` only when `directory_url` itself is `http://` for local tests). Cap `authzs.len() <= self.config.domains.len().max(1) * 2` (or `32`).

---

### [MEDIUM-4] Unclamped `Retry-After` Enables Indefinite Stall (Leaving Challenges Active) or Zero-Delay Spin-Poll

- **Location**: `crates/acme-min/src/client.rs:735-744, 771-780, 800-807, 831-838`
- **Exploit / Failure Scenario**:
  `delay_ms` is computed as `resp.retry_after_secs.map(|s| s.saturating_mul(1000)).unwrap_or(DEFAULT_POLL_INTERVAL_MS)`.
  - A malicious/buggy server sending `Retry-After: 86400` (or `u64::MAX`) stalls `WaitChallengePoll` / `WaitOrderPoll` indefinitely while keeping the HTTP-01 / TLS-ALPN-01 challenge installed in `AcmeChallengeStore` (since `clear_challenges` only runs on `"valid"` or `fail`).
  - Conversely, `Retry-After: 0` yields `delay_ms = 0`, causing 30 tight zero-delay polls and premature `AcmeError::PollTimeout`.
- **Minimal Exact Fix**:
  Clamp `delay_ms` to a safe range:
  ```rust
  const MIN_POLL_INTERVAL_MS: u64 = 250;
  const MAX_POLL_INTERVAL_MS: u64 = 30_000;
  let delay_ms = resp
      .retry_after_secs
      .map(|s| s.saturating_mul(1000).clamp(MIN_POLL_INTERVAL_MS, MAX_POLL_INTERVAL_MS))
      .unwrap_or(DEFAULT_POLL_INTERVAL_MS);
  ```

---

### [LOW-1] Unvalidated `Replay-Nonce` Syntax/Length and Opportunistic HTTP `Date` Sync on Error/Unexpected Responses

- **Location**: `crates/acme-min/src/client.rs:484-495` and `client.rs:519-527`
- **RFC Reference**: RFC 8555 §6.5.1 ("The value of the Replay-Nonce header field MUST be an octet string encoded according to the base64url encoding... Clients MUST ignore invalid Replay-Nonce values.")
- **Exploit / Failure Scenario**:
  1. Any non-empty `Replay-Nonce` string (including invalid characters or oversized headers) is accepted into `self.nonce`.
  2. `sync_clock_from_http_date` runs on *every* response before checking `resp.status` or `self.state`. A 4xx/5xx error page or captive portal with a bogus `Date:` header can permanently bootstrap the wall clock (since `clock.unix_time_secs().is_none()` becomes `false` afterward).
  3. `State::GetNonce` does not clear any stale `self.nonce` (e.g. from `AwaitDirectory`) before sending `HEAD newNonce`, so `AwaitNonce` could silently reuse an old nonce if `HEAD newNonce` omitted `Replay-Nonce`.
- **Minimal Exact Fix**:
  - Validate `n.len() <= 256 && n.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')` before setting `self.nonce`.
  - Clear `self.nonce = None` when entering `State::AwaitNonce`.
  - Only call `sync_clock_from_http_date` when `(200..300).contains(&resp.status)` and the state was an expected `Await*` state.

---

### [LOW-2] Incomplete ACME Status Handling & Missing Early `NewOrder` `Location` Check

- **Location**: `crates/acme-min/src/client.rs:587-642, 725-734, 789-809`
- **RFC Reference**: RFC 8555 §7.1.2, §7.1.3, §7.1.6, §7.4.
- **Exploit / Failure Scenario**:
  - `NewOrder`: Does not fail on `status == "invalid"`, does not poll on `status == "processing"`, and treats a missing/malformed `"authorizations"` array as empty (jumping straight to `BuildCsr` even when `status == "pending"`). Also allows missing `Location` header, deferring failure until `PollOrder`.
  - `FetchAuthz`: Does not reject `status == "deactivated"` (RFC 8555 §7.1.6) or unknown statuses.
  - `NewAccount`: Does not verify returned account `status == "valid"` (a deactivated/revoked account returns 200 with `"status": "deactivated"`).
  - `TriggerChallenge` / `PollChallenge` / `FinalizeOrder` / `PollOrder`: An empty or unexpected `"status"` hits `_ =>` and burns all 30 poll attempts instead of failing fast.
- **Minimal Exact Fix**:
  Match explicit valid states (`"pending"` / `"processing"` for polling; `"valid"` for `NewAccount`; require `Location` on `NewOrder` when `status != "valid"`; fail on `"deactivated"` and unknown statuses).

---

### [LOW-3] In-Flight `AsyncP256Sign` Job Not Cancelled on Unexpected HTTP Response

- **Location**: `crates/acme-min/src/client.rs:562-565`
- **Exploit / Failure Scenario**:
  If `on_http_response` is invoked while `self.state` is `SigningPost`, `SigningAlpnCert`, or `SigningCsr`, `self.fail(...)` overwrites `self.state` with `State::Failed(UnexpectedResponse)` without calling `cancel_p256_sign(job_id)` on `account_signer` or `leaf_signer`, leaking a hardware signing slot.
- **Minimal Exact Fix**:
  Change `account_signer: &A` to `&mut A` in `on_http_response` and cancel any in-flight `job_id` in the `other =>` arm before calling `self.fail(...)`.

---

### [LOW-4] `RenewalScheduler::renewal_threshold_unix` Silent `u64` Truncation When `num > den` and Deterministic Backoff Without Jitter

- **Location**: `crates/acme-min/src/renew.rs:64-67` and `crates/acme-min/src/renew.rs:113-123`
- **Exploit / Failure Scenario**:
  1. In `renewal_threshold_unix`, if a caller configures `lifetime_fraction_num > lifetime_fraction_den`, `((lifetime as u128) * (num as u128) / (den as u128)) as u64` can silently truncate the upper 64 bits or compute a `fraction_point > not_after` (delaying renewal past expiry for short-lived certs).
  2. `record_failure` computes purely deterministic exponential backoff (`60s, 120s, 240s, ..., 6h`) with no jitter, risking synchronized retry storms across fleets of devices after a CA outage.
- **Minimal Exact Fix**:
  Clamp `num` to `den` in `renewal_threshold_unix`:
  ```rust
  let den = self.policy.lifetime_fraction_den.max(1);
  let num = self.policy.lifetime_fraction_num.min(den);
  let frac_elapsed = ((lifetime as u128) * (num as u128) / (den as u128)) as u64;
  ```
  Optionally accept a caller-supplied PRNG byte in `record_failure` to add +/- 12.5% jitter.

---

### [INFO-1] `AcmeClient::poll` Returns `AcmeAction::PendingCrypto` While Awaiting HTTP Responses & Non-Idempotent `State::Done`

- **Location**: `crates/acme-min/src/client.rs:262-264` and `crates/acme-min/src/client.rs:455-462`
- **Details**:
  - Calling `poll()` while in `AwaitDirectory`, `AwaitNonce`, or `AwaitPost` returns `AcmeAction::PendingCrypto`, conflating HTTP I/O wait with hardware crypto wait. Adding an `AcmeAction::AwaitHttp` variant makes the caller state machine unambiguous.
  - Calling `poll()` a second time after `State::Done` has yielded `IssuedCertificate` returns `AcmeAction::Failed(AcmeError::UnexpectedResponse)`. Consider documenting that `poll()` must not be called after `Done` or returning a dedicated terminal state.

---

## Verified Clean Areas

- **Key Isolation & Constant-Time / Zeroization**: Neither `client.rs` nor `renew.rs` handles raw private keys; all signing is delegated to `AsyncP256Sign`. No secret-dependent branches or zeroization gaps exist in this slice.
- **`badNonce` Retry Cap**: Properly bounded at `MAX_BAD_NONCE_RETRIES = 3` (`client.rs:21, 546-559`) and reset on non-`badNonce` responses.
- **Nonce Restoration on `QueueFull` in `PreparePost`**: `client.rs:322-326` restores `self.nonce = Some(nonce)` before returning `PendingCrypto`.
- **Challenge Cleanup**: `self.clear_challenges(challenges)` is called on both `"valid"` challenge completion and every `self.fail(...)` path.
- **No Panics on `chain_der[0]`**: `parse_pem_cert_chain` (`der.rs:440-442`) guarantees non-empty `Vec` on `Ok`, and `AcmeClient::new` (`client.rs:209`) rejects empty `config.domains`.
- **Renewal Shift & Saturating Arithmetic**: `renew.rs:114-121` clamps `shift = consecutive_failures.min(20)` and uses `saturating_mul` / `saturating_add` throughout.
