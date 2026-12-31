# Pro Cryptographic & Security Audit — Slice PRO-17: `acme-min` NV A/B Persistence & SNTP

- **Target Files**:
  - `crates/acme-min/src/nv_ab.rs` (529 LOC)
  - `crates/acme-min/src/sntp.rs` (239 LOC)
- **Standards & References**:
  - RFC 4330 (SNTPv4) / RFC 5905 (NTPv4)
  - RFC 7231 §7.1.1.1 / RFC 9110 §5.6.7 (HTTP IMF-fixdate)
  - BoringSSL (`third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc`, `crypto/asn1/posix_time.cc`)
  - Baochip-1x target constraints (RV32IMAC 32-bit `usize`, byte/word-writable ReRAM with no-op `erase_range`)
- **Audit Mode**: Read-only line-by-line review

---

## Executive Summary

| Severity | Count | Findings |
| :--- | :---: | :--- |
| **CRITICAL** | 0 | — |
| **HIGH** | 4 | PRO-17-01, PRO-17-02, PRO-17-03, PRO-17-04 |
| **MEDIUM** | 4 | PRO-17-05, PRO-17-06, PRO-17-07, PRO-17-08 |
| **LOW** | 2 | PRO-17-09, PRO-17-10 |
| **INFO** | 1 | PRO-17-11 |

Neither file contains `unsafe` code, MMIO (`RRC_CR`), `WFI`, or private-key handling (private keys remain in the M-mode Sv32 Key-Vault). However, **four HIGH** and **four MEDIUM** issues were identified across RV32IMAC 32-bit integer arithmetic, A/B generation counter saturation, RRAM no-op erase torn-write semantics, NTP Year-2036 Era wraparound, and unauthenticated clock-manipulation bounds.

---

## Detailed Findings

### [HIGH] PRO-17-01: 32-bit RV32IMAC Integer Overflow & Panic in `StoredCertBundle::decode`

- **Location**: `crates/acme-min/src/nv_ab.rs:430-436`
- **BoringSSL Reference**: `crypto/bytestring/cbs.cc:32-41` (`cbs_get` validates `cbs->len < n` against remaining length, never computing `pos + n`, eliminating 32-bit pointer/index wraparound)
- **Vulnerable Code**:
  ```rust
  let len = u32::from_le_bytes(bytes[pos..pos + 4].try_into().unwrap()) as usize;
  pos += 4;
  if pos + len > bytes.len() {
      return Err(NvError::Corrupt);
  }
  chain_der.push(bytes[pos..pos + len].to_vec());
  pos += len;
  ```
- **Exploit / Failure Scenario**:
  On Baochip-1x (**RV32IMAC**, where `usize` is 32 bits), a corrupted or tampered `StoredCertBundle` with `len = 0xFFFF_FFF0` causes `pos + len` (`22 + 0xFFFF_FFF0`) to wrap to `6` in release builds (or panic on arithmetic overflow in debug builds). Because `6 > bytes.len()` is `false`, execution proceeds to `bytes[22..6]`, triggering an **unhandled panic** (DoS / crash loop on every boot when loading `SlotId::CertBundle`).
- **Minimal Fix**:
  ```rust
  let len = u32::from_le_bytes(bytes[pos..pos + 4].try_into().unwrap()) as usize;
  pos += 4;
  if len == 0 || len > bytes.len() - pos {
      return Err(NvError::Corrupt);
  }
  chain_der.push(bytes[pos..pos + len].to_vec());
  pos += len;
  ```
  Also check `if not_before_unix > not_after_unix { return Err(NvError::Corrupt); }` at line 420.

---

### [HIGH] PRO-17-02: Generation Counter Saturation (`saturating_add(1)`) Permanently Freezes `DualSlotNvStore` with Silent Data Loss

- **Location**: `crates/acme-min/src/nv_ab.rs:250-254`, `crates/acme-min/src/nv_ab.rs:285-293`
- **BoringSSL Reference**: N/A (A/B persistence state machine; cf. RFC 1982 serial-number arithmetic)
- **Vulnerable Code**:
  ```rust
  // load() line 250:
  if gb >= ga {
      Some((true, lb))
  } else {
      Some((false, la))
  }

  // store() line 285:
  (HalfStatus::Valid { generation: ga, .. }, HalfStatus::Valid { generation: gb, .. }) => {
      if gb >= ga {
          (false, gb.saturating_add(1))
      } else {
          (true, ga.saturating_add(1))
      }
  }
  ```
- **Exploit / Failure Scenario**:
  If either half reaches `generation == u64::MAX` (e.g., via storage corruption with recomputed CRC, host image tampering, or future rollover):
  1. Suppose Half B has `gb = u64::MAX`. `store()` sees `gb >= ga`, targets Half A (`false`), and writes the new payload with `next_gen = u64::MAX.saturating_add(1) = u64::MAX`, returning `Ok(())`.
  2. Now both halves are valid with `ga == gb == u64::MAX`.
  3. `load()` evaluates `gb >= ga` (`true`) and **returns the stale Half B payload**.
  4. Every subsequent `store()` again evaluates `gb >= ga` (`true`), overwrites Half A with `u64::MAX`, returns `Ok(())`, and `load()` continues returning stale Half B **permanently**.
  This violates the fundamental `NvStore` contract (`store` returns `Ok(())` while silently discarding the update).
- **Minimal Fix**:
  Either fail explicitly on exhaustion:
  ```rust
  let next_gen = active_gen.checked_add(1).ok_or(NvError::WriteFailed)?;
  ```
  Or implement RFC 1982 modular wraparound (skipping `0`):
  ```rust
  fn gen_is_newer(cand: u64, base: u64) -> bool {
      cand != base && cand.wrapping_sub(base) < (1u64 << 63)
  }
  fn next_generation(cur: u64) -> u64 {
      let n = cur.wrapping_add(1);
      if n == 0 { 1 } else { n }
  }
  ```
  (Using `gen_is_newer(gb, ga)` in both `load()` and `store()`, and rejecting `ga == gb` or breaking ties deterministically.)

---

### [HIGH] PRO-17-03: NTP Year-2036 Epoch Wraparound (Era 0 -> Era 1) Permanently Breaks SNTP Sync

- **Location**: `crates/acme-min/src/sntp.rs:80-87`
- **BoringSSL Reference**: `crypto/asn1/posix_time.cc:75-110` (64-bit POSIX time handles years 0000–9999 without 2036/2038 truncation)
- **RFC Reference**: RFC 4330 §3 ("NTP Timestamp Format") & §5 ("SNTP Client Operations")
- **Vulnerable Code**:
  ```rust
  let ntp_secs = u32::from_be_bytes([pkt[40], pkt[41], pkt[42], pkt[43]]) as u64;
  let ntp_frac = u32::from_be_bytes([pkt[44], pkt[45], pkt[46], pkt[47]]) as u64;

  if ntp_secs < NTP_UNIX_EPOCH_DELTA {
      return Err(SntpError::TimestampBeforeUnixEpoch);
  }

  let unix_secs = ntp_secs - NTP_UNIX_EPOCH_DELTA;
  ```
- **Exploit / Failure Scenario**:
  On **2036-02-07 06:28:16 UTC** (less than 10 years from 2026 — well within Baochip-1x's stated 19.5-year RRAM wear life), the 32-bit NTP seconds counter wraps from `0xFFFF_FFFF` to `0x0000_0000` (NTP Era 1). Because `ntp_secs < 2_208_988_800`, `parse_response` unconditionally returns `Err(SntpError::TimestampBeforeUnixEpoch)` for all valid NTP servers from 2036 onward, permanently breaking SNTP clock sync, TLS certificate validity checks, and ACME renewal.
- **Minimal Fix**:
  Implement the RFC 4330 §3 MSB-pivot convention (Era 0: 1968–2036 when MSB=1; Era 1: 2036–2104 when MSB=0) and explicitly reject an all-zero Transmit Timestamp per RFC 4330 §5:
  ```rust
  if pkt[40..48] == [0u8; 8] {
      return Err(SntpError::Unsynchronized);
  }
  let ntp_secs = u32::from_be_bytes([pkt[40], pkt[41], pkt[42], pkt[43]]) as u64;
  let ntp_frac = u32::from_be_bytes([pkt[44], pkt[45], pkt[46], pkt[47]]) as u64;

  let unix_secs = if (ntp_secs & 0x8000_0000) == 0 {
      // NTP Era 1 (2036-02-07 06:28:16 UTC .. 2104-02-26)
      ntp_secs + (1u64 << 32) - NTP_UNIX_EPOCH_DELTA
  } else {
      // NTP Era 0 (1968 .. 2036-02-07 06:28:15 UTC)
      if ntp_secs < NTP_UNIX_EPOCH_DELTA {
          return Err(SntpError::TimestampBeforeUnixEpoch);
      }
      ntp_secs - NTP_UNIX_EPOCH_DELTA
  };
  ```

---

### [HIGH] PRO-17-04: Unbounded Clock Manipulation via Unauthenticated SNTP / HTTP `Date:` & Optional Origin Cookie Bypass

- **Location**: `crates/acme-min/src/sntp.rs:45-78`, `crates/acme-min/src/sntp.rs:99-107`, `crates/acme-min/src/sntp.rs:162-166`
- **BoringSSL Reference**: `crypto/x509/x509_vfy.cc` (X.509 `notBefore`/`notAfter` enforcement relies entirely on trusted wall-clock time; clock rollback disables expiration enforcement)
- **RFC Reference**: RFC 4330 §5 (mandatory Originate Timestamp verification for unicast clients)
- **Vulnerable Code**:
  ```rust
  pub fn parse_response(
      pkt: &[u8],
      expected_origin: Option<[u8; 8]>,
  ) -> Result<SntpTimestamp, SntpError> {
      ...
      if let Some(expected) = expected_origin {
          if pkt[24..32] != expected {
              return Err(SntpError::OriginMismatch);
          }
      }
  ...
  pub fn sync_clock_from_sntp<C: Clock>(...) -> Result<SntpTimestamp, SntpError> {
      let ts = parse_response(pkt, expected_origin)?;
      clock.set_unix_time_secs(ts.unix_secs);
      Ok(ts)
  }
  pub fn sync_clock_from_http_date<C: Clock>(clock: &mut C, header_val: &str) -> Result<u64, SntpError> {
      let ts = parse_http_date(header_val)?;
      clock.set_unix_time_secs(ts);
      Ok(ts)
  }
  ```
- **Exploit / Failure Scenario**:
  1. `expected_origin: Option<[u8; 8]>` permits callers to pass `None` (bypassing RFC 4330 §5 anti-spoofing) or `Some([0u8; 8])` (which matches default/broadcast zeroed Originate Timestamps), enabling **off-path UDP spoofing**.
  2. Neither `sync_clock_from_sntp` nor `sync_clock_from_http_date` enforces any sanity floor (e.g., accepts `1970-01-01` = Unix `0`) or upper bound (e.g., `parse_http_date` accepts `9999-12-31`), nor prevents arbitrary backward jumps once synced.
  3. Because SNTPv4 is unauthenticated UDP and HTTP `Date:` fallback may arrive over plaintext HTTP (or a TLS connection prior to clock-based cert validation), an on-path attacker can:
     - **Roll the clock backward** (e.g., to 2020), causing the device to accept **expired/compromised TLS certificates** and fail to renew its own expired ACME certificate.
     - **Jump the clock far forward** (e.g., to 2099), causing all valid TLS certificates to fail `notAfter` validation (total outbound DoS) and triggering continuous ACME renewal rate-limit exhaustion.
- **Minimal Fix**:
  1. Make `expected_origin: [u8; 8]` mandatory in `parse_response` / `sync_clock_from_sntp` and reject `[0u8; 8]` (add a separate, explicitly named `parse_broadcast_response` only if broadcast mode is genuinely needed).
  2. Enforce a minimum sane epoch floor (e.g., `pub const MIN_SANE_UNIX_SECS: u64 = 1_735_689_600;` = 2025-01-01T00:00:00Z, or firmware build timestamp) and reasonable upper bound (e.g., `2100-01-01`) before calling `clock.set_unix_time_secs()`, and reject large backward clock steps if the clock is already above the floor.

---

### [MEDIUM] PRO-17-05: TOCTOU / Unverified Second Flash Read in `DualSlotNvStore::load`

- **Location**: `crates/acme-min/src/nv_ab.rs:236-271`
- **BoringSSL Reference**: `crypto/fipsmodule/cipher/e_aes.cc` (AEAD/integrity verification is performed on the exact output buffer returned to the caller, never via a separate unverified second read)
- **Vulnerable Code**:
  ```rust
  let a = self.inspect_half(slot, part, false);
  let b = self.inspect_half(slot, part, true);
  ...
  let data_off = part.half_offset(half_b) + RECORD_HEADER_LEN;
  self.flash.read(data_off, &mut out[..payload_len])?;
  Ok(Some(payload_len))
  ```
- **Exploit / Failure Scenario**:
  `inspect_half()` reads and CRC-verifies the payload into a stack chunk buffer, then `load()` performs a **second** `flash.read()` into `out[..payload_len]` without verifying the CRC of the bytes actually returned in `out`. On physical ReRAM subject to transient read-disturb/ECC glitches (or concurrent host-file modification), corrupted bytes can be silently returned to the caller as valid.
- **Minimal Fix**:
  Return `(generation, payload_len, hdr_crc_seed, stored_crc)` from `inspect_half`, then after `self.flash.read(data_off, &mut out[..payload_len])?`, verify:
  ```rust
  if crc32_update(hdr_crc_seed, &out[..payload_len]) != stored_crc {
      return Err(NvError::Corrupt);
  }
  ```

---

### [MEDIUM] PRO-17-06: Unchecked `NvLayout` / `SlotPartition` Arithmetic Overflow & Missing Partition Overlap Validation

- **Location**: `crates/acme-min/src/nv_ab.rs:53-63`, `104-110`, `135-140`, `301`
- **BoringSSL Reference**: `crypto/bytestring/cbs.cc:32-41` (all offset/length arithmetic is overflow-checked)
- **Vulnerable Code**:
  ```rust
  pub const fn total_size(&self) -> usize { self.half_size * 2 }
  pub const fn half_offset(&self, half_b: bool) -> usize {
      if half_b { self.offset + self.half_size } else { self.offset }
  }
  // DualSlotNvStore::new():
  if flash.total_len() < layout.total_bytes() {
      return Err(NvError::BufferTooSmall);
  }
  // store() line 301:
  hdr[16..20].copy_from_slice(&(data.len() as u32).to_le_bytes());
  ```
- **Exploit / Failure Scenario**:
  1. On 32-bit RV32IMAC, a misconfigured `NvLayout` with large `offset` or `half_size` overflows `half_size * 2` or `offset + total_size()`, wrapping to a small value that passes `flash.total_len() < layout.total_bytes()`.
  2. `DualSlotNvStore::new()` never checks that non-empty partitions (`cert_bundle`, `acme_account`, `app_counters`) are pairwise non-overlapping; overlapping partitions cause writes to one slot to silently corrupt another.
  3. On 64-bit hosts, `data.len() as u32` silently truncates if `data.len() > u32::MAX`.
- **Minimal Fix**:
  In `DualSlotNvStore::new()`, validate each partition with `checked_mul(2)` and `checked_add(offset)`, check pairwise non-overlap for all partitions with `half_size > 0` (preserving compatibility with zero-sized disabled partitions like `BAO_ACME_LAYOUT_16K.app_counters`), and in `store()` use `u32::try_from(data.len()).map_err(|_| NvError::BufferTooSmall)?`.

---

### [MEDIUM] PRO-17-07: Stale `COMMIT_MAGIC` on No-Op `erase_range` (Byte-Writable RRAM) Weakens Torn-Write Margin & NOR Sector Alignment Hazard

- **Location**: `crates/acme-min/src/nv_ab.rs:38-42`, `crates/acme-min/src/nv_ab.rs:308-317` (interacts with `crates/bao1x-rram-vault/src/rram.rs:649-652`)
- **BoringSSL Reference**: N/A (NV power-loss atomicity)
- **Vulnerable Code**:
  ```rust
  let base = part.half_offset(target_half_b);
  self.flash.erase_range(base, part.half_size)?;
  self.flash.write(base, &hdr)?;
  if !data.is_empty() {
      self.flash.write(base + RECORD_HEADER_LEN, data)?;
  }
  let crc_off = base + RECORD_HEADER_LEN + data.len();
  self.flash.write(crc_off, &total_crc.to_le_bytes())?;
  // Commit magic is written strictly LAST.
  self.flash.write(crc_off + 4, &COMMIT_MAGIC)?;
  ```
- **Exploit / Failure Scenario**:
  1. `FlashStorage::erase_range` explicitly documents an optional no-op on byte-writable RRAM, and `RramRegion::erase_range` is indeed a no-op. When overwriting an inactive half with a new record of the **same payload length** as the prior generation in that half, `COMMIT_MAGIC` (`b"OK!1"`) is **already present** at `crc_off + 4` before `write(base, &hdr)` executes. This violates the invariant that `COMMIT_MAGIC` is written strictly last and reduces accidental torn-write collision resistance from 64 bits (CRC-32 + 32-bit `COMMIT_MAGIC`) to 32 bits (CRC-32 only).
  2. Conversely, if `DualSlotNvStore` with `NvLayout::default_16k()` (`half_size = 6144` / `1024`) is ever used on real NOR flash (mentioned in `nv_ab.rs:33, 38`) with 4 KiB erase sectors, `erase_range` on the inactive half will erase the shared sector containing the **active** half, destroying power-loss atomicity.
- **Minimal Fix**:
  1. Before writing `hdr` on RRAM (or unconditionally after `erase_range`), invalidate the target commit magic (write `[0u8; 4]` at `crc_off + 4`, or invalidate the old header magic at `base` first, then write payload + CRC, then write `COMMIT_MAGIC` strictly last).
  2. Document clearly that on NOR flash, every `SlotPartition::offset` and `half_size` MUST be a multiple of the flash's erase sector size.

---

### [MEDIUM] PRO-17-08: RFC 4330 §5 Protocol Violations in `sntp::parse_response` (Mode 5 Broadcast Accepted; Missing Explicit Zero Transmit Timestamp Check)

- **Location**: `crates/acme-min/src/sntp.rs:64-66`, `crates/acme-min/src/sntp.rs:80-85`
- **RFC Reference**: RFC 4330 §5 ("SNTP Client Operations")
- **Vulnerable Code**:
  ```rust
  if mode != 4 && mode != 5 {
      return Err(SntpError::InvalidMode);
  }
  ```
- **Exploit / Failure Scenario**:
  1. RFC 4330 §5 states that a unicast SNTP client sends Mode 3 (Client) and MUST expect **Mode 4 (Server)** in the reply. Accepting Mode 5 (Broadcast) in a unicast parser allows unsolicited broadcast packets to pass mode validation (especially dangerous if `expected_origin` is `None` or `[0; 8]`).
  2. RFC 4330 §5 requires discarding any packet whose 64-bit Transmit Timestamp (`pkt[40..48]`) is zero. Currently, `pkt[40..48] == [0; 8]` is only accidentally rejected by `ntp_secs < NTP_UNIX_EPOCH_DELTA`, which will silently break once PRO-17-03 (Era 1 wraparound) is fixed!
- **Minimal Fix**:
  Change line 64 to `if mode != 4 { return Err(SntpError::InvalidMode); }` and explicitly reject `pkt[40..48] == [0u8; 8]` before parsing `ntp_secs`.

---

### [LOW] PRO-17-09: Silent Integer Truncation in `StoredCertBundle::encode` and `StoredAcmeAccount::encode`

- **Location**: `crates/acme-min/src/nv_ab.rs:406-408`, `crates/acme-min/src/nv_ab.rs:458`
- **BoringSSL Reference**: `crypto/bytestring/cbb.cc` (CBB writers fail cleanly on length overflow instead of truncating)
- **Failure Scenario**:
  - `self.chain_der.len() as u16` truncates if `> 65535`, and `encode()` allows `chain_der.len() == 0` or `> 8` even though `decode()` rejects them with `NvError::Corrupt`.
  - `cert.len() as u32` silently truncates on 64-bit targets if `> u32::MAX`.
  - `self.account_url.len() as u16` silently truncates if `> 65535`, producing a byte buffer that `StoredAcmeAccount::decode()` rejects as `NvError::Corrupt`.
- **Minimal Fix**:
  Return `Result<Vec<u8>, NvError>` from `encode()` (validating `1..=8` certs, non-empty certs, `u32::try_from(cert.len())`, and `u16::try_from(account_url.len())`), or document/assert the invariants.

---

### [LOW] PRO-17-10: Overly Permissive `parse_http_date` Accepts Trailing Garbage, Arbitrary Weekday Prefix, and Single-Digit Day

- **Location**: `crates/acme-min/src/sntp.rs:113-159`
- **BoringSSL Reference**: `crypto/asn1/posix_time.cc:67-73` (strict syntax and time bounds; note BoringSSL also rejects leap second `sec == 60`, whereas `der::unix_from_civil` clamps `60 -> 59` per RFC 7231)
- **RFC Reference**: RFC 7231 §7.1.1.1 / RFC 9110 §5.6.7 (IMF-fixdate)
- **Failure Scenario**:
  `parse_http_date` does not check `parts.next().is_none()` (accepting `"Sat, 26 Dec 2026 05:51:24 GMT <arbitrary trailing tokens>"`), does not validate the 3-letter weekday before `,` (accepting `", 26 Dec 2026 ..."` or arbitrary garbage before `,`), and accepts 1-digit days (`"6"` instead of `"06"`). (Note: UTF-8 slicing of `time_str` at lines 154-156 is verified panic-free because `len() == 8` and ASCII `':'` at byte indices 2 and 5 guarantee UTF-8 char boundaries.)
- **Minimal Fix**:
  Check `if parts.next().is_some() { return Err(SntpError::InvalidHttpDate); }`, validate the weekday prefix against `["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"]`, and require `day_str.len() == 2`.

---

### [INFO] PRO-17-11: Non-Cryptographic Integrity (CRC-32 Only) for `CertBundle` and `AcmeAccount`

- **Location**: `crates/acme-min/src/nv_ab.rs:14-31`, `180`, `207`
- **Observation**:
  `DualSlotNvStore` uses IEEE CRC-32 (`0xEDB88320`, verified correct against standard check vector `0xCBF43926`) for integrity. While CRC-32 is appropriate for power-loss torn-write and bit-rot detection, it provides **no cryptographic authenticity** against a storage-level adversary who can modify `not_after_unix` (suppressing cert renewal) or `account_url` (redirecting authenticated ACME requests) and recompute the CRC-32. Private keys are not stored here (they reside in the M-mode Sv32 Key-Vault), so confidentiality is unaffected. If user-data RRAM tampering is in-scope for the threat model, replace or augment CRC-32 with an HMAC-SHA256 tag keyed from the M-mode vault.
