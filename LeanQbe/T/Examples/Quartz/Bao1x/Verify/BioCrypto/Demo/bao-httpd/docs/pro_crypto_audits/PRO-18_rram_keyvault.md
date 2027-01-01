# Security Audit Report — Slice PRO-18: Baochip-1x Anti-Brick RRAM Driver, M-Mode Key-Vault & Combined NV Store

- **Audited Files (~700 non-test LOC)**:
  - `crates/bao1x-rram-vault/src/rram.rs` (857 lines)
  - `crates/bao1x-rram-vault/src/keyvault.rs` (464 lines)
  - `crates/bao1x-rram-vault/src/nv_store.rs` (147 lines)
- **Trusted References**:
  - BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`): `crypto/mem.cc`, `crypto/internal.h`, `ssl/tls13_both.cc`
  - Baochip-1x Silicon Errata (`docs/errata/BAO1X_ERRATA_AND_ISSUES.md`: `BLEP-001`–`BLEP-007`, P0-1/P0-2/P0-3/P0-9, P1-3)
  - Security Architecture (`docs/transport/TRANSPORT_AND_SECURITY.md` §4.1)
- **Summary**: **0 CRITICAL**, **1 HIGH**, **3 MEDIUM**, **2 LOW**, **1 INFO**

---

## Anti-Brick & Hardware Invariant Verification Matrix

| Hardware / Security Invariant | Status | Verified Location(s) |
| :--- | :---: | :--- |
| **Zero `RRC_CR` (`0x4000_0000`) reads** | PASS | `rram.rs:278, 304, 313` — write-only `sw` of full constants `0xFC00` / `0xFC02`; `RRC_AR` (`0x4000_00F0`) never referenced. |
| **I-cache prewarm (2-pass loop)** | PASS | `rram.rs:246-335` — Pass 1 warms ~102 instructions (≤ 408 B ≪ 4 KiB I-cache way) to SRAM scratch; Pass 2 runs 100% from I-cache. |
| **IRQ disable + cache flush** | PASS | `rram.rs:259-263, 337-344` — `csrrci mstatus, 0x8` before Pass 1; `fence.i` + `.word 0x500F` + 4×`nop` before restoring `MIE`. |
| **`BLEP-004` deprecated Key Slots (`0x603F_0000`) blocked** | PASS | `rram.rs:145-156, 458-461` — compile-time and runtime hard reject `>= 0x603D_A000`; Key-Vault placed at `0x603D_9000`. |
| **`[0x603B_0000..0x603D_A000)` partition guard** | PASS | `rram.rs:166-181, 466-485`, `nv_store.rs:35-43` — contiguous 4 KiB-aligned partitions; user-data ends strictly at `0x603D_9000`. |
| **Constant-time `"BKV1"` verification & secret zeroization** | **GAPS** | See **F-01 (HIGH)**, **F-02 (MEDIUM)**, **F-03 (MEDIUM)** below. |

---

## Findings

### [HIGH] F-01: Plaintext P-256 Private Scalar Leaks onto M-Mode Stack via Unzeroized `Sha256` State and By-Value `read_raw_record`

- **Location**:
  - `crates/bao1x-rram-vault/src/keyvault.rs:124-131` (`sha256_of_body`)
  - `crates/bao1x-rram-vault/src/keyvault.rs:156-162` (`read_raw_record`)
  - `crates/bao1x-rram-vault/src/keyvault.rs:164-179` (`verify_record`)
  - `crates/bao1x-rram-vault/Cargo.toml:11` (`sha2 = { version = "0.10", default-features = false }`)
- **BoringSSL Reference**:
  - `crypto/mem.cc:307-317` (`OPENSSL_cleanse` with compiler memory barrier)
  - `crypto/fipsmodule/digest/digest.cc.inc` (`EVP_MD_CTX_cleanup` cleanses hash context state after hashing secret material)
- **Vulnerability & Impact**:
  1. `verify_record()` (`keyvault.rs:177`) and `provision()` (`keyvault.rs:217`) pass `&raw[0..104]` — which directly embeds the 32-byte P-256 private scalar `d` at `raw[8..40]` — into `sha256_of_body()`. Because `Cargo.toml:11` does **not** enable `sha2`'s `zeroize` feature, `Sha256` does not implement `ZeroizeOnDrop`. Its internal 64-byte message block buffer and SHA-256 compression schedule on the M-mode stack retain the plaintext private key `d` after `finalize()` returns.
  2. `read_raw_record()` (`keyvault.rs:156-162`) returns `[u8; 136]` by value. Unless inlined, this leaves an unzeroized copy of the 136-byte record (including `d`) in `read_raw_record`'s stack frame; if `read_bytes()` fails after a partial read, `raw` is also not zeroized before `?` returns.
  3. Even non-signing calls (`status()`, `public_key_xy()`) trigger both `read_raw_record()` and `sha256_of_body()`, repeatedly depositing copies of the private scalar on the stack.
- **Minimal Exact Fix**:
  1. Enable `features = ["zeroize"]` on `sha2` in `crates/bao1x-rram-vault/Cargo.toml`.
  2. Wrap the 136-byte buffer in `zeroize::Zeroizing<[u8; BKV1_RECORD_LEN]>` and pass `&mut [u8; BKV1_RECORD_LEN]` into `read_raw_record()` so there is a single stack copy that is automatically scrubbed on every return path (including `?`).
  3. Zeroize `expected` (`keyvault.rs:177`) and `sum` (`keyvault.rs:217`) via `Zeroizing::new(...)`.

---

### [MEDIUM] F-02: `Sv32KeyVaultClient` Exposes Unrestricted Raw Hash Signing Oracle (`KEYVAULT_SIGN_HASH = 94`), Lacks `is_low_s` Check, and Omits `Drop` Zeroization

- **Location**:
  - `crates/bao1x-rram-vault/src/keyvault.rs:310-315` (`Sv32KeyVaultClient` struct)
  - `crates/bao1x-rram-vault/src/keyvault.rs:375-394` (`ecall_sign_hash`)
  - `crates/bao1x-rram-vault/src/keyvault.rs:406-430` (`submit_sign` / `poll_sign`)
- **BoringSSL Reference**:
  - `ssl/tls13_both.cc` (`tls13_add_certificate_verify` enforces RFC 8446 §4.4.3 `64*0x20 || "TLS 1.3, server CertificateVerify\0" || transcript_hash` domain separation)
  - `crypto/mem.cc:307-317` (`OPENSSL_cleanse`)
- **Vulnerability & Impact**:
  1. **Domain-separation bypass / signing oracle**: `TRANSPORT_AND_SECURITY.md` §4.1 (line 386) explicitly prohibits exposing an arbitrary-digest signing oracle across the S-mode/M-mode boundary. While `KeyVaultMMode::sign_tls13_cert_verify` (`keyvault.rs:278-284`) enforces RFC 8446 §4.4.3 context prefixing inside M-mode, `Sv32KeyVaultClient` only defines and invokes raw `KEYVAULT_SIGN_HASH` (`t0 = 94`). A compromised S-mode `httpd-tls` can sign arbitrary 32-byte digests with the TLS leaf key. Moreover, if invoked against stock `dabao-sdk`'s M-mode `t0 = 94` handler, that handler uses SCE PKE (`BLEP-006` non-constant-time leak + SCERAM AES key wipe).
  2. **Missing low-S validation**: `submit_sign()` (`keyvault.rs:411`) does not verify `is_low_s(&sig)` on the signature returned across `ecall`.
  3. **Missing `Drop` zeroization**: Unlike `SwP256Signer` (`signer.rs:171-180`), `Sv32KeyVaultClient` does not implement `Drop` to zeroize `self.pending_sig`, and the stack local `sig` (`keyvault.rs:410`) is not zeroized after being copied into `self.pending_sig`.
- **Minimal Exact Fix**:
  1. Add a domain-separated `ecall` ID (e.g., `KEYVAULT_SIGN_TLS13_CERT_VERIFY`) taking `transcript_sha256: &[u8; 32]` and routing to `KeyVaultMMode::sign_tls13_cert_verify` (backed by `SwP256Signer` / BIO P-256, never SCE PKE), and disable raw `KEYVAULT_SIGN_HASH` for untrusted S-mode callers.
  2. Validate `if !crate::signer::is_low_s(&sig) { sig.zeroize(); return Err(CryptoError::HardwareFault); }` in `submit_sign()`, zeroize local `sig` after copy, and implement `Drop for Sv32KeyVaultClient` to zeroize `self.pending_sig`.

---

### [MEDIUM] F-03: Early `?` Return Zeroization Gaps & Non-Constant-Time Secret Comparison in `RramRegion::write_word32` / `write_bytes`

- **Location**:
  - `crates/bao1x-rram-vault/src/rram.rs:564-583` (`RramRegion::write_word32`)
  - `crates/bao1x-rram-vault/src/rram.rs:594-628` (`RramRegion::write_bytes`)
- **BoringSSL Reference**:
  - `crypto/mem.cc:307-317` (`OPENSSL_cleanse`)
  - `crypto/mem.cc:333-343` (`CRYPTO_memcmp`)
- **Vulnerability & Impact**:
  1. `KeyVaultMMode::provision()` and `destroy()` write private key material through `RramRegion::write_bytes()` and `write_word32()`. In `write_word32()`:
     - If attempt 0 populates `verify_buf` with key material (e.g., 31 of 32 bytes matching) and attempt 1 returns `Err` via `?` at line 574 (`write_word32_raw`) or line 576 (`read_raw`), `verify_buf.zeroize()` at line 582 is **skipped**, leaving private key bytes on the stack.
     - Similarly, `existing` (line 565) and `page_buf` (`rram.rs:601, 623`) are not zeroized if `read_raw`/`read_bytes` returns `Err` after a partial read.
  2. Lines 566 (`existing == *data`) and 577 (`verify_buf == *data`) use short-circuiting slice equality (`memcmp`), leaking the first differing byte position of private key words during `provision`/`destroy`.
- **Minimal Exact Fix**:
  - Wrap `existing`, `verify_buf`, and `page_buf` in `zeroize::Zeroizing::new([0u8; RRAM_WORD_SIZE])` so every exit path (including `?`) scrubs them.
  - Replace `existing == *data` and `verify_buf == *data` with `bool::from(existing.ct_eq(data))` and `bool::from(verify_buf.ct_eq(data))` using `subtle::ConstantTimeEq`.

---

### [MEDIUM] F-04: Public `backend_mut()` / `region()` / `region_mut()` Accessors Bypass Compile-Time Partition and Key-Vault Boundaries

- **Location**:
  - `crates/bao1x-rram-vault/src/rram.rs:517-523` (`RramRegion::backend_mut`, `into_backend`)
  - `crates/bao1x-rram-vault/src/rram.rs:670-672` (`CheckedUserRram::backend_mut`)
  - `crates/bao1x-rram-vault/src/keyvault.rs:148-154` (`KeyVaultMMode::region`, `region_mut`)
- **BoringSSL Reference**:
  - Opaque key handle encapsulation (`EVP_PKEY` / `EC_KEY` prevent raw private-key byte extraction through normal operational handles)
- **Vulnerability & Impact**:
  1. Any code holding a confined `RramRegion<0x603B_0000, 0x4000, HardwareRram>` (or `CheckedUserRram`) can call `.backend_mut().write_word32_raw(0x603D_9000, ...)` or `write_word32_raw(0x6006_0000, ...)` to overwrite the M-mode Key-Vault or firmware XIP code, completely bypassing `VALIDATE_USER_DATA_BOUNDS` and `validate_user_data_range`.
  2. Any caller with `&KeyVaultMMode` can invoke `kv.region().read_bytes(8, &mut priv_d)` to extract the raw 32-byte private scalar `d`, or use `kv.region_mut().write_bytes(...)` to overwrite/destroy keys without `KEYVAULT_DESTROY_MAGIC`.
- **Minimal Exact Fix**:
  - Gate `backend_mut()`, `into_backend()`, `region()`, and `region_mut()` behind `#[cfg(test)]` (or `pub(crate)` / a read-only telemetry accessor for `SimRram` wear counters).

---

### [LOW] F-05: `KeyVaultMMode::provision` Preserves Trailing 24 Bytes (`136..160`) of the 5th RRAM Word & Leaves Partial Key on Write Fault

- **Location**:
  - `crates/bao1x-rram-vault/src/keyvault.rs:204, 212-227` (`KeyVaultMMode::provision`)
- **Vulnerability & Impact**:
  - `BKV1_RECORD_LEN` is 136 bytes, while `BKV1_RRAM_SPAN` is 160 bytes (5 × 32 B words). `provision()` writes 136 bytes via `write_bytes()`, which performs a read-modify-write on the 5th word (`128..160`), preserving any stale bytes in `136..160`. Meanwhile `status()` only inspects `0..136`.
  - If `write_bytes()` fails partway (e.g., `VerifyFailed` or power fault on word 2 after words 0–1 containing `secret_be` were committed), the raw private key remains in RRAM in a `Corrupt` slot until an explicit `destroy()` is called.
- **Minimal Exact Fix**:
  - Write a zero-padded `Zeroizing<[u8; BKV1_RRAM_SPAN]>` (160 bytes) via 5 aligned `write_word32` calls, and on error attempt best-effort zeroization of already-committed words.

---

### [LOW] F-06: Undocumented SRAM-Only Precondition on `commit_word32_icache` `words` Pointer & `Copy`/`Clone` `HardwareRram`

- **Location**:
  - `crates/bao1x-rram-vault/src/rram.rs:231-232, 246, 391`
- **Vulnerability & Impact**:
  - During Pass 2 of `commit_word32_icache` (`rram.rs:280-303`), `lw {tmp}, 0..28({src})` reads `words`. Because `write_word32_raw` (`rram.rs:391`) allocates `words` on the stack (Main SRAM), this is currently safe. However, if `commit_word32_icache` were ever called with a slice residing in RRAM (`.rodata`), the `lw` during Pass 2 would touch RRAM and corrupt the RRC's last-address-touched latch (`BAO1X_ERRATA_AND_ISSUES.md` P0-2).
  - Additionally, `HardwareRram` derives `Clone, Copy`, allowing multiple mutable `RramRegion` handles to alias the same physical RRAM range.
- **Minimal Exact Fix**:
  - Document the SRAM-only precondition on `words` in `commit_word32_icache`'s `# Safety` block, wrap `words` at line 391 in `Zeroizing::new([0u8; ...])`, and remove `Clone, Copy` from `HardwareRram` (or gate instantiation behind a single-owner token).

---

### [INFO] F-07: Minor Range-Classification & Simulator Edge Cases

- **Location**:
  - `crates/bao1x-rram-vault/src/rram.rs:139-144, 174-179, 786-802`
- **Notes**:
  - `validate_hardware_write_range(0x3FFF_FFF0, 32)` (straddling `RRC_CR_ADDR`) is safely rejected with `AddressOutOfRange` rather than `ControlRegisterForbidden`.
  - `validate_user_data_range(KEYVAULT_BASE_ADDR, 0)` returns `Ok(())` for zero-length slices (harmless because `write_bytes`/`read_bytes` short-circuit on `is_empty()`).
  - `SimRram::wear_min_max(addr, len)` returns `Some((u32::MAX, 0))` when `len < 32` (`word_count == 0`); returning `None` for empty ranges is cleaner.
  - `nv_store.rs` (`PART_ACME_AB_BASE..PART_RESERVED_USER_BASE + LEN`) and `BAO_ACME_LAYOUT_16K` are clean; `DualSlotNvStore` safely handles `app_counters.half_size = 0` and RRAM's no-op `erase_range` (note only that shorter overwrites leave stale trailing bytes in the overwritten A/B half, which is acceptable for public certs/metadata).
