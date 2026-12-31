# Cryptographic Security Audit — Slice PRO-12 (`bao1x-acme-net` TLS 1.3 Client & Custom `CryptoProvider`)

- **Scope**:
  - `crates/bao1x-acme-net/src/tls_provider.rs` (554 lines, ~497 non-test LOC)
  - `crates/bao1x-acme-net/src/tls_client.rs` (365 lines, 365 non-test LOC)
  - Companion verification: `crates/bao1x-acme-net/Cargo.toml`, `crates/bao1x-acme-net/certs/isrg_root_x2.der`
- **Trusted Reference**: BoringSSL (`third_party/openssl/boringssl/src/`)
- **Summary of Findings**: **0 CRITICAL, 1 HIGH, 3 MEDIUM, 2 LOW, 1 INFO**

| ID | Severity | Location | Title |
|---|---|---|---|
| PRO-12-01 | **HIGH** | `tls_provider.rs:328-362` (`Cargo.toml:31`) | X25519 ephemeral private key & DH shared secret never zeroized (`x25519-dalek` `zeroize` feature disabled) |
| PRO-12-02 | **MEDIUM** | `tls_provider.rs:189-200` (`Cargo.toml:29-30`) | `HmacSha256Key::sign_concat` leaves unzeroized HMAC `ipad`/`opad` state and HKDF/Finished output on stack |
| PRO-12-03 | **MEDIUM** | `tls_provider.rs:211-266` | `Aes128GcmCrypter` does not zeroize `iv`, stack key copies, or unencrypted plaintext buffer on encrypt error |
| PRO-12-04 | **MEDIUM** | `tls_client.rs:272-329` | `TlsClient::poll_io` skips `rx_cipher.drain(..discard)` on early error returns inside `match state` |
| PRO-12-05 | **LOW** | `tls_client.rs:259-268` | Fatal TLS alerts are never encoded into `tx_cipher` on handshake/record errors, and `close_notify` is never sent |
| PRO-12-06 | **LOW** | `tls_provider.rs:463-479`, `tls_client.rs:187-201` | `SnapshotTimeProvider` accepts `unix_secs == 0` instead of returning `None` (fail-closed clock check) |
| PRO-12-07 | **INFO** | `tls_provider.rs:227-233` | `Aes128GcmAlg::extract_keys` allows traffic secret extraction if `acme_crypto_provider()` is used outside `TlsClient` |

---

## Verified Security Properties (Matches BoringSSL)

1. **Pinned `ISRG Root X2` (`certs/isrg_root_x2.der`)**: Verified genuine 543-byte DER (`C=US, O=Internet Security Research Group, CN=ISRG Root X2`, ECDSA P-384, `ecdsa-with-SHA384`, valid `2020-09-04` to `2040-09-17`, SHA-256 `69:72:9B:8E:15:A8:6E:FC:17:7A:57:AF:B7:17:1D:FC:64:AD:D2:8C:2F:CA:8C:F1:50:7E:34:45:3C:CB:14:70`).
2. **Fail-Closed RNG & AEAD Routing**: `BaoSecureRandom::fill` (`tls_provider.rs:106-112`), `Aes128GcmCrypter::encrypt`/`decrypt` (`tls_provider.rs:260-264, 295-300`), and `TlsClient::new` (`tls_client.rs:192-194`) fail closed when no `bao_traits::SymCrypto` backend is registered. Zero local DRBG.
3. **TLS 1.3 Only, Minimal Attack Surface**: `TlsClient::new` (`tls_client.rs:208-219`) enforces `TLS13` only, `TLS13_AES_128_GCM_SHA256` only, `X25519` only, `Resumption::disabled()`, empty `cert_compressors`/`cert_decompressors` (blocks cert decompression bombs), `enable_secret_extraction = false`, zero RSA, zero SHA-1, zero `unsafe`.
4. **TLS 1.3 AEAD Framing & Nonce Construction**: `Aes128GcmCrypter::encrypt`/`decrypt` (`tls_provider.rs:247-305`) uses `Nonce::new(&self.iv, seq)` (`iv XOR seq_be64`), `make_tls13_aad(len)` (`[0x17, 0x03, 0x03, len_hi, len_lo]`), 16-byte GCM tag, and `into_tls13_unpadded_message()`, matching RFC 8446 §§5.2–5.4 and BoringSSL `ssl/tls_record.cc:191,236,411`.
5. **X25519 Low-Order Point Rejection**: `X25519ActiveKx::complete` (`tls_provider.rs:352-360`) enforces 32-byte peer key length and rejects non-contributory (all-zero) shared secrets via `shared.was_contributory()`, matching BoringSSL `ssl/ssl_key_share.cc:168-173` and `crypto/curve25519/curve25519.cc:2256`.
6. **Strict ECDSA DER & SEC1 Verification**: `EcdsaP384Sha384Verify` and `EcdsaP256Sha256Verify` (`tls_provider.rs:382-429`) use `ecdsa::der::Signature::from_bytes` (strict DER: minimal lengths, no trailing bytes, `r`/`s` bounded by field size) and `VerifyingKey::from_sec1_bytes` (rejects identity, validates on-curve point), matching BoringSSL `crypto/fipsmodule/ecdsa/ecdsa.cc.inc:62-110` and `pki/verify_signed_data.cc:151-169`. TLS 1.3 `SignatureScheme` mapping enforces curve/hash pairing (RFC 8446 §4.2.3).
7. **RV32IMAC & Embedded Safety**: No `AtomicU64` (`SnapshotTimeProvider` uses plain `u64`; `spin::Mutex`/`RwLock` use 32-bit atomics on RV32IMAC), no MMIO/`RRC_CR`/`WFI` errata exposure, and `BoundedChainServerVerifier` bounds chain length (`<= 5`) and cert DER size (`<= 8192` B) before P-384 verification.

---

## Detailed Findings

### [PRO-12-01] HIGH — X25519 Ephemeral Private Key & DH Shared Secret Never Zeroized

- **Location**:
  - `crates/bao1x-acme-net/src/tls_provider.rs:328-362`
  - `crates/bao1x-acme-net/Cargo.toml:31`
- **BoringSSL Reference**:
  - `ssl/ssl_key_share.cc:139-177` (`X25519KeyShare` ephemeral `private_key_` and `secret`)
  - `crypto/mem.cc` (`OPENSSL_cleanse` zeroization contract for key agreement secrets)
- **Details**:
  `Cargo.toml:31` declares:
  ```toml
  x25519-dalek = { version = "2", default-features = false, features = ["static_secrets"] }
  ```
  In `x25519-dalek` 2.0.1 (`src/x25519.rs:195-196, 273-274`), `#[derive(Zeroize)]` and `#[zeroize(drop)]` on both `StaticSecret` and `SharedSecret` are gated behind `#[cfg(feature = "zeroize")]`, which is only in `default` features. Because `default-features = false` omits `"zeroize"`, neither `X25519ActiveKx.secret` (`X25519StaticSecret`) nor `shared` (`x25519_dalek::SharedSecret`) in `complete()` is zeroized on drop. Although `tls_provider.rs:340` explicitly zeroizes the temporary `sk`, the key bytes are immediately copied into `X25519StaticSecret` and remain unzeroized on the heap (`Box<X25519ActiveKx>`) and stack (`shared`) after handshake completion or abort.
- **Exploit / Failure Scenario**:
  On an embedded Baochip-1x device without virtual memory isolation or heap scrubbing, a subsequent memory disclosure, crash dump, or heap reallocation exposes the ephemeral X25519 private key and raw DH shared secret from completed ACME TLS 1.3 sessions, breaking forward secrecy and allowing passive decryption of recorded ACME traffic (including account keys/nonces and issued certificates).
- **Minimal Exact Fix**:
  In `crates/bao1x-acme-net/Cargo.toml:31`, enable the `"zeroize"` feature on `x25519-dalek`:
  ```toml
  x25519-dalek = { version = "2", default-features = false, features = ["static_secrets", "zeroize"] }
  ```

---

### [PRO-12-02] MEDIUM — `HmacSha256Key::sign_concat` Leaves Unzeroized HMAC State & HKDF Output on Stack

- **Location**:
  - `crates/bao1x-acme-net/src/tls_provider.rs:189-200`
  - `crates/bao1x-acme-net/Cargo.toml:29-30`
- **BoringSSL Reference**:
  - `crypto/fipsmodule/hmac/hmac.cc.inc:73, 80` (`HMAC_CTX_cleanup` calls `OPENSSL_cleanse(ctx, sizeof(HMAC_CTX))`)
- **Details**:
  `HmacSha256Key` zeroizes `self.0` on `Drop` (`tls_provider.rs:183-187`), but `sign_concat` creates a local `RustCryptoHmac<Sha256>` (`mac`) containing the key-derived `ipad`/`opad` SHA-256 states and a local `out: [u8; 32]` holding the HKDF PRK / traffic secret / Finished MAC:
  ```rust
  let mut mac = <RustCryptoHmac<Sha256> as Mac>::new_from_slice(&self.0)
      .expect("HMAC accepts any key size");
  ...
  let out: [u8; 32] = mac.finalize().into_bytes().into();
  HmacTag::new(&out)
  ```
  Neither `hmac` nor `sha2` has the `zeroize` feature enabled in `Cargo.toml:29-30`, and `out` is not zeroized after `HmacTag::new(&out)`. Every TLS 1.3 HKDF-Extract and HKDF-Expand-Label call therefore leaves derived handshake/application traffic secrets and HMAC key schedules on the stack.
- **Exploit / Failure Scenario**:
  Stack memory inspection or uninitialized stack reuse after a handshake leaks TLS 1.3 `handshake_secret`, `master_secret`, and `client/server_application_traffic_secret_0`, enabling decryption of the session.
- **Minimal Exact Fix**:
  1. In `Cargo.toml:29-30`, enable `"zeroize"` on `sha2` and `hmac` (or `hmac/reset` + `zeroize` on `digest`):
     ```toml
     sha2 = { version = "0.10", default-features = false, features = ["zeroize"] }
     hmac = { version = "0.12", default-features = false, features = ["zeroize"] }
     ```
  2. In `tls_provider.rs:198-199`, zeroize `out` after constructing `HmacTag`:
     ```rust
     let mut out: [u8; 32] = mac.finalize().into_bytes().into();
     let tag = HmacTag::new(&out);
     out.zeroize();
     tag
     ```

---

### [PRO-12-03] MEDIUM — `Aes128GcmCrypter` Zeroization Gaps (`iv`, Stack Key Copy, Error-Path Plaintext)

- **Location**: `crates/bao1x-acme-net/src/tls_provider.rs:211-266`
- **BoringSSL Reference**:
  - `ssl/ssl_aead_ctx.cc:38` (`SSLAEADContext::~SSLAEADContext` cleanses AEAD key context and fixed nonce/IV state)
  - `ssl/tls_record.cc:411` (`tls_seal_record` seals directly without leaving orphaned plaintext copies on error)
- **Details**:
  Three secret-hygiene gaps exist in `Aes128GcmAlg` / `Aes128GcmCrypter`:
  1. `Drop for Aes128GcmCrypter` (`tls_provider.rs:241-245`) zeroizes `self.key`, but does **not** zeroize `self.iv` (`rustls::crypto::cipher::Iv` does not implement `Drop`/`Zeroize`, verified in `rustls-0.23.49/src/crypto/cipher.rs:175-205`).
  2. In `encrypter()` / `decrypter()` (`tls_provider.rs:212-221`), the traffic key is copied into a stack array `k` before being moved into `Box::new(...)`, potentially leaving a stack copy of the AES-128 key.
  3. In `encrypt()` (`tls_provider.rs:254-265`), `payload` is populated with the plaintext application data + content type. If `ACTIVE_SYM` is `None` (`line 261`) or `aes128_gcm_encrypt_in_place` returns `Err` (`line 264`), `payload` is dropped without zeroizing the plaintext bytes.
- **Exploit / Failure Scenario**:
  On an encryption failure (e.g., transient hardware fault or unregistered `SymCrypto`) or after connection teardown, AES-128 key material, TLS 1.3 traffic IVs, or unencrypted ACME HTTP request payloads remain in heap/stack RAM.
- **Minimal Exact Fix**:
  - Store `iv: [u8; 12]` (or zeroize `self.iv` via a wrapper) in `Aes128GcmCrypter` and zeroize both `self.key` and `self.iv` in `Drop`.
  - Allocate `Box::new(Aes128GcmCrypter { key: [0; 16], iv: [0; 12] })` first and copy `key` and `iv` directly into the boxed struct.
  - On `encrypt()` error (`lines 260-264`), zeroize `payload.as_mut()` before returning `Err(Error::EncryptError)`.

---

### [PRO-12-04] MEDIUM — `TlsClient::poll_io` Skips `rx_cipher.drain(..discard)` on Early Error Returns

- **Location**: `crates/bao1x-acme-net/src/tls_client.rs:272-329`
- **BoringSSL Reference**:
  - `ssl/tls_record.cc:91-260` (record framing always advances/consumes processed record bytes consistently before returning)
- **Details**:
  In `TlsClient::poll_io`, `self.conn.process_tls_records(rx_cipher.as_mut_slice())` returns `UnbufferedStatus { discard, state }`. Per `rustls-0.23.49/src/conn/unbuffered.rs:185-191`, `discard` bytes **MUST** be removed from the front of `rx_cipher` before any subsequent call.
  However, inside `match state`:
  - `EncodeTlsData` (`lines 277-284`) returns `Err(TlsClientError::RecordError)` early.
  - `ReadTraffic` (`lines 299-302`) returns `Err(TlsClientError::RecordError)` or `Err(TlsClientError::ResponseTooLarge)` early — potentially after `app_rx.extend_from_slice` has already consumed prior records and incremented `discard`.
  - `WriteTraffic` (`lines 315-322`) returns `Err(TlsClientError::RecordError)` early.
  All of these bypass the `rx_cipher.drain(..n)` at `lines 339-342`.
- **Exploit / Failure Scenario**:
  If a caller inspects `rx_cipher` after `Err(ResponseTooLarge)` or attempts to continue draining/closing the connection after an error, stale already-processed ciphertext bytes remain at the front of `rx_cipher`, violating `rustls`'s unbuffered contract and causing desynchronization or duplicate processing if re-entered.
- **Minimal Exact Fix**:
  Capture the `match state` result into a `Result<(), TlsClientError>` (instead of early-returning inside the `match`), always drain `discard.min(rx_cipher.len())` from `rx_cipher`, and then propagate any `Err(e)`.

---

### [PRO-12-05] LOW — Fatal TLS Alerts Not Emitted on Error & No `close_notify` Support

- **Location**: `crates/bao1x-acme-net/src/tls_client.rs:259-268, 330-333`
- **BoringSSL Reference**:
  - `ssl/tls13_both.cc:120-431` (`ssl_send_alert(ssl, SSL3_AL_FATAL, ...)` flushed on handshake/certificate/record errors)
  - `ssl/ssl_lib.cc` (`SSL_shutdown` transmits `close_notify` alert)
- **Details**:
  When `self.conn.process_tls_records(...)` returns `Err(err)` (e.g., `InvalidCertificate` or `DecryptError`), `rustls` enqueues the corresponding fatal TLS alert (`bad_certificate`, `bad_record_mac`, etc.) in `sendable_tls`. To serialize that alert into `tx_cipher`, the caller must invoke `process_tls_records(&mut [])` once more to handle `ConnectionState::EncodeTlsData`. `poll_io` immediately returns `Err(...)` at `line 266`, so fatal alerts are never emitted. Additionally, `TlsClient` exposes no method calling `WriteTraffic::queue_close_notify()` for graceful TLS shutdown.
- **Exploit / Failure Scenario**:
  Diverges from RFC 8446 §6.2 ("MUST send a fatal alert") and BoringSSL. Peer ACME servers observe abrupt TCP resets/EOF rather than TLS alerts, hindering server-side diagnostics and violating strict TLS alert semantics.
- **Minimal Exact Fix**:
  In the `Err(err)` arm (`tls_client.rs:261-267`), after draining `discard`, run a single non-failing `process_tls_records(&mut [])` pass to encode any queued `EncodeTlsData` alert into `tx_cipher` before returning `Err(map_rustls_err(err, self.handshake_done))`. Optionally add a `queue_close_notify(&mut self, tx_cipher: &mut Vec<u8>)` method on `TlsClient`.

---

### [PRO-12-06] LOW — `SnapshotTimeProvider` Does Not Reject `unix_secs == 0`

- **Location**:
  - `crates/bao1x-acme-net/src/tls_provider.rs:463-479`
  - `crates/bao1x-acme-net/src/tls_client.rs:187-201`
- **BoringSSL Reference**:
  - `pki/verify_certificate_chain.cc` (certificate validity verification requires a valid wall-clock `time`)
- **Details**:
  `SnapshotTimeProvider::current_time()` unconditionally returns `Some(UnixTime::since_unix_epoch(Duration::from_secs(self.unix_secs)))`, even when `unix_secs == 0`. While real-world certificates (`notBefore >= 2020`) will still fail with `NotValidYet`, returning `None` when `unix_secs == 0` causes `rustls` to fail closed explicitly with `Error::FailedToGetCurrentTime` rather than evaluating certificate validity against 1970-01-01 (which could accidentally pass against misconfigured test/mock certs with epoch-0 `notBefore`).
- **Minimal Exact Fix**:
  In `SnapshotTimeProvider::current_time()`:
  ```rust
  fn current_time(&self) -> Option<UnixTime> {
      if self.unix_secs == 0 {
          return None;
      }
      Some(UnixTime::since_unix_epoch(Duration::from_secs(self.unix_secs)))
  }
  ```

---

### [PRO-12-07] INFO — `Aes128GcmAlg::extract_keys` Permits Key Extraction Outside `TlsClient`

- **Location**: `crates/bao1x-acme-net/src/tls_provider.rs:227-233`
- **BoringSSL Reference**: `ssl/tls13_enc.cc` (traffic keys are internal to `SSLAEADContext` unless explicitly exported)
- **Details**:
  `TlsClient::new` explicitly sets `cfg.enable_secret_extraction = false` (`tls_client.rs:219`), so `extract_keys` is unreachable through `TlsClient`. However, `acme_crypto_provider()` is `pub`; returning `Err(UnsupportedOperationError)` from `Aes128GcmAlg::extract_keys` enforces non-extractability as defense-in-depth at the provider layer.
