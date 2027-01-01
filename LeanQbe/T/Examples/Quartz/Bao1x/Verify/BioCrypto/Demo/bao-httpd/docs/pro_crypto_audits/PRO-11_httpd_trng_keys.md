# Cryptographic Security Audit Report — Slice PRO-11 (`bao1x-httpd` TRNG, Leaf Keys, Boot Cert & Dev Reboot)

- **Scope**:
  - `bins/bao1x-httpd/src/crypto.rs` (lines 651–1268)
  - `bins/bao1x-httpd/src/key_persist.rs` (lines 1–225)
  - `bins/bao1x-httpd/src/cert.rs` (lines 1–148)
  - `bins/bao1x-httpd/src/ncm_reboot.rs` (lines 1–245)
- **Trusted Reference**: Google BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`) & Baochip-1x RTL (`trng.sv` / `lfsr129.v` / `data_buf.v`)
- **Severity Summary**:
  - **CRITICAL**: 0
  - **HIGH**: 2 (`PRO-11-01`, `PRO-11-02`)
  - **MEDIUM**: 3 (`PRO-11-03`, `PRO-11-04`, `PRO-11-05`)
  - **LOW**: 3 (`PRO-11-06`, `PRO-11-07`, `PRO-11-08`)
  - **INFO**: 1 (`PRO-11-09`)

---

## Findings

### [HIGH] PRO-11-01 — Raw SCE TRNG fallback polls wrong `TRNG_SR` bit (`1 << 30` instead of `SR_BUFREADY = 1 << 28`) and sets `TRNG_AR = 0x5A` racing `lfsr129` against CPU reads

- **Location**: `bins/bao1x-httpd/src/crypto.rs:1050,1058,1072`
- **BoringSSL / Hardware Reference**:
  - BoringSSL `crypto/fipsmodule/rand/rand.cc.inc:118-130` (entropy source must only consume validated, ready hardware samples and fail closed on persistent fault).
  - Baochip-1x SCE TRNG RTL layout documented in `crates/bao1x-x25519-trng/src/trng.rs:66-78,171-178`:
    - `SFR_SR[28]` = `sr_bufrdy` (`SR_BUFREADY = 1 << 28`)
    - `SFR_SR[30]` = `|buf_addr[1:0]`
    - `SFR_SR[31]` = `buf_addr[2]`
    - In raw `SFR_BUF` mode (`SFR_PP = 0x0002`, `POSTPROC_OPT = 0`), writing `SFR_AR_GEN = 0x5A` (`rngcore_en = 1`) causes `lfsr129` to assert `post_read_lfsr`, immediately draining `data_buf` and clearing `buf_ready` before CPU reads.
- **Concrete Failure / Exploit Scenario**:
  1. When `try_trng_fifo5_16w()` fails and `collect_trng_seed_512()` falls back to `try_trng_raw_buf_16w()`, line 1050 writes `TRNG_AR = 0x5A` with `TRNG_PP = 0x0002`, causing `lfsr129` to race against CPU `SFR_BUF` reads.
  2. Lines 1058 and 1072 poll `(read_volatile(TRNG_SR) & (1 << 30)) != 0` instead of `1 << 28`. Because bit 30 is `|buf_addr[1:0]`, it is `1` when `buf_addr ∈ {1, 2, 3}` even if `sr_bufrdy` is `0` (allowing reads of unready/stale words), and it is **`0`** when `buf_addr == 4` (`0b100`, buffer full), causing spurious timeouts or stale entropy reads during CSPRNG seeding.
  3. Additionally, `try_trng_raw_buf_16w` uses only `compiler_fence(Ordering::SeqCst)` without a RISC-V `fence iorw, iorw` after MMIO configuration writes.
- **Minimal Exact Fix**:
  - Keep `TRNG_AR = 0xA5` (remove line 1050 `write_volatile(TRNG_AR as *mut u32, 0x5A)` so `rngcore_en == 0` in raw `SFR_BUF` mode).
  - Issue `core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags))` on `riscv32` after configuring `TRNG_CHAIN0..3`.
  - Change bit mask on lines 1058 and 1072 from `(1 << 30)` to `(1 << 28)` (`SR_BUFREADY`).

---

### [HIGH] PRO-11-02 — Unwiped secret key material in `PkeEphemeralX25519` enum storage, stack copies, `?` error paths, and TRNG seed/conditioning buffers

- **Location**:
  - `bins/bao1x-httpd/src/crypto.rs:518-526` (`PkeJobSlot::clear`)
  - `bins/bao1x-httpd/src/crypto.rs:529-534` (`ActivePkeOp` derives `Copy`)
  - `bins/bao1x-httpd/src/crypto.rs:672-688,693-713,729-736` (`reap_or_timeout`, `complete_active_op`, `drain_active_blocking`)
  - `bins/bao1x-httpd/src/crypto.rs:745-746,796-801` (`dispatch_next`, `generate_ephemeral`)
  - `bins/bao1x-httpd/src/crypto.rs:901-906,1003-1006,1091-1104` (`collect_trng_seed_512`, `try_trng_fifo5_16w`, `condition_words_512`)
  - `bins/bao1x-httpd/src/crypto.rs:89-94` (`wipe_32` missing compiler fence)
- **BoringSSL Reference**: `crypto/mem.cc:307-317` (`OPENSSL_cleanse` with volatile memory barrier), `crypto/fipsmodule/rand/ctrdrbg.cc.inc` (cleanse all seed/entropy temporaries on all exit paths).
- **Concrete Failure / Exploit Scenario**:
  1. **Enum payload left unwiped in struct memory**: Both `PkeSlotState` (`Completed(Ok([u8; 32]))`) and `ActivePkeOp` (`PoolRefill { sk: [u8; 32], .. }`) derive `Copy`. In `PkeJobSlot::clear()` (lines 521–525), `if let PkeSlotState::Completed(Ok(mut ss)) = self.state` copies the 32-byte X25519 shared secret `ss` to the stack, wipes only the stack copy, and then `self.state = PkeSlotState::Empty` overwrites only the enum discriminant—leaving the 32-byte shared secret intact in `self.jobs[i].state`'s backing memory. The exact same bug occurs in `reap_or_timeout` (line 672) and `complete_active_op` (line 693) via `core::mem::replace(&mut self.active, ActivePkeOp::Idle)`, which leaves `PoolRefill.sk` intact in `self.active`.
  2. **Complete omission in `drain_active_blocking`**: Lines 729–735 only handle `ActivePkeOp::Handshake` and completely skip wiping `ActivePkeOp::PoolRefill { sk, .. }` on timeout.
  3. **Unwiped stack copies & early `?` return**: `dispatch_next` (line 745) copies `self.jobs[slot_idx].sk` by value onto the stack without wiping it; `generate_ephemeral` (lines 796–801) returns early via `?` on `run_blocking_once` failure without wiping `sk`.
  4. **Unwiped TRNG seed material**: `collect_trng_seed_512` never wipes `words: [u32; 16]`; `condition_words_512` never wipes `raw: [u8; 68]`, `h1`, or `h2`; `try_trng_fifo5_16w` never wipes SCERAM `RNG_BUF_B` (`0x4002_2300..0x4002_2340`) after reading the 16 words.
  5. **No `Drop` on `PkeEphemeralX25519`**: `pool_sk`, `jobs`, `active`, and `rng` are not zeroized if dropped.
- **Minimal Exact Fix**:
  - Remove `Copy` from `ActivePkeOp` and `PkeSlotState` (or wipe payload bytes *in place* via `if let PkeSlotState::Completed(Ok(ref mut ss)) = self.state { wipe_32(ss); }` and `if let ActivePkeOp::PoolRefill { ref mut sk, .. } = self.active { wipe_32(sk); }` *before* assigning `Empty`/`Idle`).
  - Wipe `PoolRefill.sk` in `drain_active_blocking` as well.
  - In `dispatch_next`, pass `&self.jobs[slot_idx].sk` and `&self.jobs[slot_idx].peer_pk` by reference (avoiding stack copies).
  - In `generate_ephemeral`, capture `let pk_res = Self::run_blocking_once(...);` and `wipe_32(&mut sk)` on `Err`.
  - Wipe `words`, `raw`, `h1`, `h2` in `collect_trng_seed_512` / `condition_words_512`, and overwrite `RNG_BUF_B` (`0..16` words) with `0` in `try_trng_fifo5_16w` before disabling `SCE_FIFOEN`.
  - Add `core::sync::atomic::compiler_fence(Ordering::SeqCst)` at the end of `wipe_32`.

---

### [MEDIUM] PRO-11-03 — `drain_active_blocking` permanently leaks `CancelledRunning` job slot on PKE timeout

- **Location**: `bins/bao1x-httpd/src/crypto.rs:730-735`
- **BoringSSL / State-Machine Reference**: Compare with `reap_or_timeout` (`crypto.rs:679-683`) and `complete_active_op` (`crypto.rs:701-705`), which both check `PkeSlotState::CancelledRunning`.
- **Concrete Failure / Exploit Scenario**:
  When a TLS handshake cancels an in-flight X25519 job (`cancel_x25519` transitions `Running -> CancelledRunning`) and another connection invokes `generate_ephemeral()` with an empty pool, `drain_active_blocking()` waits for the active op. If the PKE stalls and times out, line 734 unconditionally sets `slot.state = PkeSlotState::Completed(Err(CryptoError::HardwareFault))` without checking `CancelledRunning`. Because the cancelled caller will never call `poll_x25519(id)` again, that slot (1 of 24) is permanently leaked until reboot.
- **Minimal Exact Fix**:
  ```rust
  if let ActivePkeOp::Handshake { slot_idx, .. } = op {
      let slot = &mut self.jobs[slot_idx];
      wipe_32(&mut slot.sk);
      wipe_32(&mut slot.peer_pk);
      if slot.state == PkeSlotState::CancelledRunning {
          slot.clear();
      } else {
          slot.state = PkeSlotState::Completed(Err(CryptoError::HardwareFault));
      }
  }
  ```

---

### [MEDIUM] PRO-11-04 — Weak TRNG health test (`check_16w_health`), unchecked HW health-error counter, and 1:1 conditioning of raw RO bits

- **Location**: `bins/bao1x-httpd/src/crypto.rs:917-942,979,1043,1091-1104`
- **BoringSSL Reference**:
  - `crypto/fipsmodule/entropy/jitter.cc.inc:226-452` (NIST SP 800-90B Repetition Count Test + Adaptive Proportion Test over 1024 startup samples, conditioned with >=2× compression via HMAC-SHA384 into a 48-byte seed).
  - `crypto/fipsmodule/rand/rand.cc.inc:118-130` (retries transient health-test failures before failing closed).
- **Concrete Failure / Exploit Scenario**:
  1. `check_16w_health` only rejects all-zero, all-ones, or ≥4 identical consecutive 32-bit words. Degenerate ring-oscillator outputs such as alternating words (`0xAAAA_AAAA, 0x5555_5555, ...`), a stuck counter (`0, 1, 2, ...`), or `0, 0, 0, 1, 0, 0, 0, 1, ...` pass `check_16w_health` with near-zero entropy.
  2. Neither `try_trng_fifo5_16w` (`TRNG_POSTPROC = 0xF821`, bit 2 `PP_HEALTHTEST_EN = 0`) nor `try_trng_raw_buf_16w` (`TRNG_PP = 0x0002`) inspects `TRNG_SR[27:16]` (`sr_hlthtest_errcnt`).
  3. In raw fallback mode, only 512 raw RO bits are collected and hashed 1:1 into 512 output bits (`SHA256(raw || "TRN0") || SHA256(raw || "TRN1")`). Under NIST SP 800-90B §3.1.5.1.2, a vetted conditioning component requires input entropy `h_in >= n_out + 64` (typically ≥2× raw input bits for raw ROs with <1 bit/bit min-entropy). Furthermore, both 256-bit halves share the same 512-bit input.
- **Minimal Exact Fix**:
  - Collect at least 32 raw words (1024 bits) when conditioning into a 64-byte seed (or separate 16-word bursts per 32-byte half for ≥2:1 compression).
  - Add a byte-level Adaptive Proportion Test (APT) and bit-population / non-periodic check in `check_health`, and check `TRNG_SR[27:16]` when hardware health tests are enabled.
  - Retry `try_trng_fifo5_16w()` up to 3–4 times on transient health/timeout failure before falling back to raw `SFR_BUF`.

---

### [MEDIUM] PRO-11-05 — `cert_contains_pubkey` uses raw byte-substring matching instead of ASN.1/DER `SubjectPublicKeyInfo` parsing

- **Location**: `bins/bao1x-httpd/src/cert.rs:115-120`
- **BoringSSL Reference**: `pki/parse_certificate.cc:500-560` (strict DER `SubjectPublicKeyInfo` extraction), `crypto/x509/x509_cmp.cc` (`X509_check_private_key`), `ssl/ssl_x509.cc` (`ssl_cert_check_private_key`).
- **Concrete Failure / Exploit Scenario**:
  `cert_contains_pubkey` checks `cert_der.windows(pubkey_sec1.len()).any(|w| w == pubkey_sec1)`. This is the sole gate in `main.rs:568-573` determining whether a persisted NV `CertBundle` matches the hardware P-256 leaf key. A malformed or mismatched certificate whose actual `SubjectPublicKeyInfo` contains a different key (or different algorithm/curve) but happens to embed the 65-byte `pubkey_sec1` sequence inside an extension, DN attribute, or trailing data falsely returns `true`, causing the server to serve an unusable certificate chain that fails TLS 1.3 `CertificateVerify` on every client.
- **Minimal Exact Fix**:
  Parse `Certificate -> TBSCertificate -> [version] -> serialNumber -> signature -> issuer -> validity -> subject -> subjectPublicKeyInfo` via `acme_min::der`'s `DerReader`, verify the SPKI `AlgorithmIdentifier` equals `SEQUENCE { OID_EC_PUBLIC_KEY, OID_PRIME256V1 }`, and verify the `subjectPublicKey` BIT STRING equals `[0x00] || pubkey_sec1` with no trailing bytes in SPKI.

---

### [LOW] PRO-11-06 — `build_tbs_der` does not validate `dns_name` as ASCII `IA5String` / valid DNS name

- **Location**: `bins/bao1x-httpd/src/cert.rs:56-85`
- **BoringSSL Reference**: `pki/general_names.cc:129-137` (`ParseGeneralName` rejects any non-ASCII `dNSName [2]` with `kDnsNameNotAscii`).
- **Concrete Failure / Exploit Scenario**:
  `build_tbs_der` writes `dns_name.as_bytes()` directly into SAN `[2] dNSName` (`IA5String`) without calling `acme_min::der::validate_dns_name(dns_name)`. While current caller `main.rs` passes `DEFAULT_HOST = "bao.local"`, any future caller passing an empty or non-ASCII hostname will produce a malformed X.509 certificate rejected by BoringSSL.
- **Minimal Exact Fix**:
  Call `acme_min::der::validate_dns_name(dns_name)?;` at the top of `build_tbs_der`.

---

### [LOW] PRO-11-07 — `load_or_provision_leaf_secret` uses non-constant-time digest comparison, omits `raw` wipe on `read_bytes` error, and skips public-key consistency check

- **Location**: `bins/bao1x-httpd/src/key_persist.rs:31-36,64-91`
- **BoringSSL Reference**: `crypto/mem.cc:307-317,333-343` (`OPENSSL_cleanse`, `CRYPTO_memcmp`), `crypto/fipsmodule/ec/ec_key.cc.inc:283-304` (`EC_KEY_check_key` pairwise consistency check).
- **Concrete Failure / Exploit Scenario**:
  1. Line 78 compares `expected_sum != raw[OFF_SUM..OFF_SUM + 32]` with non-constant-time `!=` (unlike `KeyVaultMMode::verify_record` in `keyvault.rs:178`, which uses `subtle::ConstantTimeEq`).
  2. Lines 66–68 return early via `?` on `read_bytes` error without wiping `raw` (which may contain partial key bytes).
  3. Lines 83–90 validate `is_valid_scalar_be(&sk)` but never verify that the stored public key `raw[40..104]` equals `sk * G`.
  4. `wipe_bytes` (lines 31–36) omits `core::sync::atomic::compiler_fence(Ordering::SeqCst)`.
- **Minimal Exact Fix**:
  - Replace `expected_sum != raw[OFF_SUM..OFF_SUM + 32]` with a constant-time 32-byte XOR accumulator.
  - Wipe `raw` before returning on `read_bytes` error.
  - Add `core::sync::atomic::compiler_fence(Ordering::SeqCst)` to `wipe_bytes`.
  - Optionally verify `pub_xy == raw[40..104]` when loading from RRAM (or have `KeyVaultMMode` perform this check).

---

### [LOW] PRO-11-08 — `ncm_reboot.rs` omits Ethernet `dst_mac` and UDP checksum/exact-length checks and overstates unauthenticated magic as "strictly authenticated"

- **Location**: `bins/bao1x-httpd/src/ncm_reboot.rs:34-92` (and `Cargo.toml:27-30`)
- **Concrete Failure / Exploit Scenario**:
  - Although properly gated behind opt-in `--features dev-udp-reboot` (OFF in default/production builds), `is_udp_reboot_frame` does not check Ethernet `dst_mac` (`frame[0..6]`), does not validate non-zero UDP checksums (`udp[6..8]`), and allows trailing IPv4 payload bytes (`udp_len < udp.len()`).
  - Docstrings describe the trigger as *"strictly authenticated"*, but there is no cryptographic authentication (HMAC/signature/challenge). On a host attached to `bao0` with `dev-udp-reboot` enabled, any unprivileged local process can send a standard UDP datagram to `10.77.0.2:9999` (the host OS kernel automatically populates `src_mac = DEFAULT_HOST_MAC` and `src_ip = 10.77.0.1`) and force the device into `boot1`.
- **Minimal Exact Fix**:
  - Pass `expected_dst_mac` and verify `frame[0..6] == expected_dst_mac`.
  - Require `udp_len == udp.len()` and verify RFC 768 UDP checksum when `udp[6..8] != [0, 0]`.
  - Update docstrings to state *"dev-only header-filtered (unauthenticated) trigger — never enable in production"*.

---

### [INFO] PRO-11-09 — Self-signed boot certificate omits `BasicConstraints` / `KeyUsage` / `EKU` extensions and uses a 4-year validity window

- **Location**: `bins/bao1x-httpd/src/cert.rs:12-14,102-109`
- **BoringSSL Reference**: `pki/parse_certificate.cc:741-780`, `crypto/x509/x509_vfy.cc:160-180`, RFC 5280 §4.2.1.3 / §4.2.1.9 / §4.2.1.12.
- **Notes**:
  - `BOOT_CERT_NOT_BEFORE` (`1_767_225_600` = `2026-01-01T00:00:00Z`) and `BOOT_CERT_NOT_AFTER` (`1_893_456_000` = `2030-01-01T00:00:00Z`) are exact `UTCTime` values, and `serial` (`serial[0] &= 0x7f; serial[15] |= 0x01`) is guaranteed positive, non-zero, and ≤16 bytes, conforming to BoringSSL `pki/parse_certificate.cc:85-88`.
  - Adding `BasicConstraints(critical, cA=FALSE)`, `KeyUsage(critical, digitalSignature)`, and `ExtendedKeyUsage(id-kp-serverAuth)` is recommended so that if an operator manually imports the self-signed boot cert into a trust store, it cannot be abused as a CA and satisfies strict TLS verifiers.

---

## Verified Clean Areas

- **Fail-closed TRNG & P-256 keygen**: Zero `rdcycle` fallback seeds and zero hardcoded `d = 1` fallback scalars in `crypto.rs` and `key_persist.rs`.
- **Torn `"BKV1"` recovery (`key_persist.rs:100-113`)**: Correctly refuses to wipe a `Corrupt` key slot if `cert_bundle_empty == false`, and safely destroys + re-provisions when `cert_bundle_empty == true` (idempotent across mid-recovery power loss).
- **IPv4 bounds & checksum in `ncm_reboot.rs:20-88`**: `ipv4_header_checksum_valid` and all slice bounds in `is_udp_reboot_frame` are overflow-free and panic-free on arbitrary untrusted Ethernet frames; IPv4 fragmentation (`(flags_frag & 0x3FFF) != 0`) is properly rejected.
- **X.509 signature algorithm encoding (`cert.rs:34,94`)**: `ecdsa-with-SHA256` omits ASN.1 `NULL` parameters per RFC 5758 §3.2 and matches between `TBSCertificate.signature` and `Certificate.signatureAlgorithm`.
