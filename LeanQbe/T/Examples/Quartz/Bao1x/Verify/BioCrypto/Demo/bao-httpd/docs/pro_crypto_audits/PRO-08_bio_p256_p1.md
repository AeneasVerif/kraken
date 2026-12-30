# Cryptographic Security Audit — Slice PRO-08 (`bao1x-p256-bio`, Part 1)

- **Scope**:
  - `crates/bao1x-p256-bio/src/rfc6979.rs` (lines 1–251)
  - `crates/bao1x-p256-bio/src/blobs.rs` (lines 1–183)
  - `crates/bao1x-p256-bio/src/engine.rs` (lines 1–450)
- **Trusted Reference**: BoringSSL (`crypto/fipsmodule/ecdsa/ecdsa.cc.inc`, `crypto/fipsmodule/ec/p256.cc.inc`, `crypto/fipsmodule/ec/scalar.cc.inc`, `crypto/fipsmodule/hmac/hmac.cc.inc`, `crypto/mem.cc`)
- **Audit Mode**: Read-only line-by-line review + blob SHA-256/size verification

## Executive Summary

| Severity | Count |
|---|---:|
| CRITICAL | 0 |
| HIGH | 0 |
| MEDIUM | 4 |
| LOW | 3 |
| INFO | 1 |

**Core cryptographic correctness**:
- `P256_N_BE`, `P256_N_LE`, and `P256_HALF_N_LE` (`floor(n / 2)`) are bit-exact against NIST FIPS 186-5 P-256.
- `sub_u256_le`, `is_zero_u256_le`, `lt_u256_le`, `is_valid_scalar_be`, `reduce_mod_n_be`, and `normalize_low_s_be` are branchless and constant-time on RV32IMAC (no secret-dependent branches or indexing).
- RFC 6979 §3.2 (steps a–h) and §3.6 (`extra_entropy` hedging) match RFC 6979 and BoringSSL's `digest_to_scalar` single-subtraction reduction (`ecdsa.cc.inc:36-60`).
- All 9 embedded BIO firmware blobs in `crates/bao1x-p256-bio/blobs/*.bin` match their `P256_*_SHA256` constants byte-for-byte, are 4-byte aligned, and are `<= 3,804 B <= 4,096 B` per core (total `32,780 B`).
- Zero `unsafe` blocks, zero heap allocations, no `WFI` or `RRC_CR` hazards.

The 4 **MEDIUM** findings concern secret zeroization gaps (`Sha256` internal buffers holding `priv_be`/`extra_entropy` and `ActiveHwOp` lacking `Drop`), a queue-starvation bug in `pending_ring` on job cancellation, and a stale IMEM cache bug in `ensure_program_loaded` on partial load failure.

---

## Findings

### PRO-08-01 [MEDIUM] — Secret key (`priv_be`), hedging entropy, and DRBG outputs left unzeroized on stack in `hmac_sha256_slices` and `is_valid_scalar_be`

- **Location**:
  - `crates/bao1x-p256-bio/src/rfc6979.rs:142-167` (`hmac_sha256_slices`)
  - `crates/bao1x-p256-bio/src/rfc6979.rs:103-108` (`is_valid_scalar_be`)
  - `crates/bao1x-p256-bio/Cargo.toml:21` (`sha2` without `zeroize`)
- **BoringSSL Reference**:
  - `crypto/fipsmodule/hmac/hmac.cc.inc:69-81` (`HMAC_CTX_cleanup` / `HMAC_CTX_cleanse` invokes `EVP_MD_CTX_cleanse` on `i_ctx`, `o_ctx`, `md_ctx`, and `OPENSSL_cleanse(ctx, sizeof(HMAC_CTX))`)
  - `crypto/fipsmodule/ec/scalar.cc.inc:104, 112` (`OPENSSL_cleanse(tmp, sizeof(tmp))`)
- **Failure / Exploit Scenario**:
  `Rfc6979Drbg::new` passes the raw 32-byte P-256 private signing key `priv_be` and `extra_entropy` directly into `hmac_sha256_slices` (`rfc6979.rs:199-207`). Inside `hmac_sha256_slices`, `ipad` and `opad` are zeroized, but:
  1. `inner` (`Sha256`) absorbs `ipad`, `priv_be`, and `extra_entropy` into its 64-byte internal block buffer and 32-byte chaining state; `inner.finalize()` consumes `inner` by value without zeroizing its state (`sha2 = { version = "0.10", default-features = false }` does not wipe on drop).
  2. `outer` (`Sha256`) absorbs `opad` and `inner_hash` and is likewise never zeroized.
  3. `inner_hash` and `out_digest` (which directly holds `K`, `V`, or the ECDSA nonce `k`) are never zeroized on the stack.
  4. `is_valid_scalar_be` (`rfc6979.rs:104`) creates a local `[u32; 8]` copy `w` of `priv_be` (in `BioP256SignEngine::new`) or `k` (in `Rfc6979Drbg::next_k`) and returns without zeroizing `w`.
  On a single-address-space `#![no_std]` MCU like Baochip-1x, a subsequent stack-disclosure bug or crash dump can recover `priv_be` or `k` from residual stack frames.
- **Minimal Exact Fix**:
  1. In `hmac_sha256_slices`, use `finalize_into_reset` + `inner.zeroize()` / `outer.zeroize()` (or overwrite `Sha256` state via `Sha256::new()` + `core::ptr::write_volatile` / `zeroize` if `sha2` lacks `Zeroize`, or feed 64 zero bytes before drop and zeroize `inner_hash` and `out_digest`):
  ```rust
  let mut inner_hash = inner.finalize();
  // ...
  let mut out_digest = outer.finalize();
  let mut out = [0u8; 32];
  out.copy_from_slice(&out_digest);
  inner_hash.zeroize();
  out_digest.zeroize();
  ipad.zeroize();
  opad.zeroize();
  ```
  (And ideally use a local zeroizing SHA-256 wrapper or `Reset` + overwrite with zeros so the 64-byte `BlockBuffer` holding `priv_be` is overwritten before `inner` and `outer` drop.)
  2. In `is_valid_scalar_be`:
  ```rust
  let mut w = be_bytes_to_le_words(x_be);
  let non_zero = !is_zero_u256_le(&w);
  let lt_n = lt_u256_le(&w, &P256_N_LE);
  w.zeroize();
  bool::from(non_zero & lt_n)
  ```

---

### PRO-08-02 [MEDIUM] — `ActiveHwOp` holds raw ECDSA nonce `k_be` without implementing `Drop`

- **Location**: `crates/bao1x-p256-bio/src/engine.rs:97-137` (`ActiveHwOp`, `ActiveHwOp::wipe_secrets`)
- **BoringSSL Reference**: `crypto/fipsmodule/ecdsa/ecdsa.cc.inc:262-287` (nonce `k` is strictly scoped and never retained across async transitions without guaranteed cleanup); `crypto/mem.cc:85-88`
- **Failure / Exploit Scenario**:
  `ActiveHwOp::OneCoreMulBase` stores the secret ECDSA nonce `k_be: [u8; 32]` (`engine.rs:107`), yet `ActiveHwOp` does not implement `Drop`. Instead, it relies on callers remembering to invoke `wipe_secrets()` before replacing or dropping `self.active`. Any future code path, early error return, or panic unwind that overwrites or drops `ActiveHwOp` without manually calling `wipe_secrets()` leaves `k_be` unzeroized in SRAM (even though `drbg` inside `ActiveHwOp` implements `Drop`).
- **Minimal Exact Fix**:
  Implement `Drop` for `ActiveHwOp`:
  ```rust
  impl Drop for ActiveHwOp {
      fn drop(&mut self) {
          self.wipe_secrets();
      }
  }
  ```
  (Alternatively, store `k_be: zeroize::Zeroizing<[u8; 32]>`.)

---

### PRO-08-03 [MEDIUM] — Stale `pending_ring` entries on job cancellation cause spurious `QueueFull` DoS and duplicate slot dispatch indices

- **Location**: `crates/bao1x-p256-bio/src/engine.rs:153-156, 292-311, 347-361` (interacting with `cancel_sign` at `747-767`)
- **BoringSSL Reference**: N/A (Baochip non-blocking signing engine queue state machine)
- **Failure / Exploit Scenario**:
  When a `Queued` slot is cancelled, its `SignSlot` is wiped to `SlotState::Empty`, but its `slot_idx` remains in `pending_ring` and `pending_len` is not decremented. While 1 BIO operation is in flight (`2.05 ms` in 4-core mode, `6.09 ms` in 1-core mode), an attacker who triggers `MAX_JOBS` (default 16) rapid TLS 1.3 handshakes and immediately aborts them causes `pending_len` to reach `MAX_JOBS` even though `MAX_JOBS - 1` slots are `Empty`. `submit_sign_hedged` (`engine.rs:296-299`) then sheds all legitimate signing requests with `CryptoError::QueueFull` until the active BIO op finishes and drains `pending_ring`. Additionally, reusing a cancelled `Empty` slot pushes a duplicate `slot_idx` into `pending_ring`, enabling out-of-order dispatch if the slot completes and is reused again before the stale entry is popped.
- **Minimal Exact Fix**:
  When cancelling a `SlotState::Queued` slot (or when `pending_len >= MAX_JOBS` in `submit_sign_hedged`), compact `pending_ring` in place by removing entries whose slot is no longer `SlotState::Queued` (bounded by `MAX_JOBS <= 255`):
  ```rust
  fn compact_pending(&mut self) {
      let mut kept = 0usize;
      for i in 0..self.pending_len {
          let pos = (self.pending_head + i) % MAX_JOBS;
          let idx = self.pending_ring[pos] as usize;
          if self.slots[idx].state == SlotState::Queued {
              let dst = (self.pending_head + kept) % MAX_JOBS;
              self.pending_ring[dst] = idx as u8;
              kept += 1;
          }
      }
      self.pending_tail = (self.pending_head + kept) % MAX_JOBS;
      self.pending_len = kept;
  }
  ```
  Call `self.compact_pending()` in `cancel_sign` when cancelling a `Queued` slot.

---

### PRO-08-04 [MEDIUM] — `ensure_program_loaded` leaves stale `self.loaded` cache if `load_program` fails mid-transfer

- **Location**: `crates/bao1x-p256-bio/src/engine.rs:363-418`
- **BoringSSL Reference**: N/A (Baochip BIO IMEM loader state machine)
- **Failure / Exploit Scenario**:
  In `ensure_program_loaded`, `self.loaded` is only updated to `target` after `self.transport.load_program(...)` succeeds (`engine.rs:415`). If `self.loaded` was previously `LoadedBioP256Program::OneCoreMulBase` and `ensure_program_loaded(LoadedBioP256Program::OneCoreOnlineS)` fails partway through overwriting BIO Core 0 IMEM, `self.loaded` still reports `OneCoreMulBase`. On the next signature, `ensure_program_loaded(OneCoreMulBase)` sees `self.loaded == target` (`engine.rs:364`), skips reloading IMEM, and starts Core 0 on partially overwritten/corrupted instruction memory with secret nonce `k` in `FIFO0`.
- **Minimal Exact Fix**:
  Invalidate `self.loaded` before invoking `load_program`:
  ```rust
  if self.loaded == target {
      self.stats.same_prog_restarts = self.stats.same_prog_restarts.saturating_add(1);
      return Ok(());
  }
  self.loaded = LoadedBioP256Program::None;
  match target { ... }
  ```

---

### PRO-08-05 [LOW] — `#[derive(Clone)]` on `pub struct Rfc6979Drbg` permits accidental DRBG state duplication / nonce reuse

- **Location**: `crates/bao1x-p256-bio/src/rfc6979.rs:174-179`
- **BoringSSL Reference**: `crypto/fipsmodule/ecdsa/ecdsa.cc.inc:261-283` (ECDSA nonce generation state is single-use and non-cloneable)
- **Failure / Exploit Scenario**:
  `Rfc6979Drbg` is public and derives `Clone`. If any caller clones an `Rfc6979Drbg` instance, both copies hold identical `(k, v)` and will emit the same ECDSA nonce `k`. Reusing `k` across two distinct digests immediately leaks the P-256 private key `d`. Cloning also duplicates secret DRBG state in memory.
- **Minimal Exact Fix**:
  Remove `#[derive(Clone)]` from `Rfc6979Drbg` at `rfc6979.rs:174`.

---

### PRO-08-06 [LOW] — `launch_attempt` leaves BIO cores running with partial secrets in FIFOs on mid-push error

- **Location**: `crates/bao1x-p256-bio/src/engine.rs:431-450` (and `451-475`)
- **BoringSSL Reference**: `crypto/fipsmodule/ecdsa/ecdsa.cc.inc:261-287` (failed sign attempts immediately clean up state)
- **Failure / Exploit Scenario**:
  In `launch_attempt`, `self.transport.restart_cores(...)` starts the BIO cores before pushing `k_le` (`FIFO0`), `self.priv_le_words` (`FIFO1`), and `z_le` (`FIFO2`). If `push_fifo_words(1, ...)` or `push_fifo_words(2, ...)` returns `Err`, `self.active` remains `Idle`, but `self.transport.stop_cores(...)` is not called—leaving the BIO cores running/stalled with secret nonce `k` (and possibly `d`) still loaded in the hardware FIFOs.
- **Minimal Exact Fix**:
  Before returning `res` in `launch_attempt`:
  ```rust
  if res.is_err() {
      self.transport.stop_cores(self.mode.core_mask());
  }
  k_be.zeroize();
  k_le.zeroize();
  res
  ```

---

### PRO-08-07 [LOW] — `pub fn normalize_low_s_be` silently underflows if `s >= P256_N`, and `Rfc6979Drbg::new` does not validate `priv_be`

- **Location**: `crates/bao1x-p256-bio/src/rfc6979.rs:129-139, 191-217`
- **BoringSSL Reference**: `crypto/fipsmodule/ec/scalar.cc.inc:73-88` (`ec_scalar_from_bytes` rejects values `>= order`); `crypto/fipsmodule/ecdsa/ecdsa.cc.inc:74-78`
- **Failure / Exploit Scenario**:
  `engine.rs` checks `is_valid_scalar_be(&s_raw_be)` before calling `normalize_low_s_be`, so internal callers are safe. However, `normalize_low_s_be` is `pub fn`; if an external caller passes an unreduced `s >= P256_N`, `lt_u256_le(&P256_HALF_N_LE, &s)` evaluates to `true` and `sub_u256_le(&P256_N_LE, &s)` silently wraps modulo `2^256` (discarding the borrow), returning a corrupted scalar. Similarly, `pub fn Rfc6979Drbg::new` documents `1 <= d < n` but accepts `d == 0` or `d >= n` without validation.
- **Minimal Exact Fix**:
  In `normalize_low_s_be`, first reduce `s` via `reduce_mod_n_be(s_be)` (or document the precondition and return `Option<([u8; 32], bool)>` rejecting `s >= n`). In `Rfc6979Drbg::new`, add `debug_assert!(is_valid_scalar_be(priv_be))` or provide a checked constructor `try_new(...) -> Option<Self>`.

---

### PRO-08-08 [INFO] — `pub fn transport_mut` can desynchronize cached IMEM state; `SignSlot: Copy` copies `extra_entropy` via temporary struct

- **Location**: `crates/bao1x-p256-bio/src/engine.rs:66-73, 279-282, 302-308`
- **BoringSSL Reference**: N/A
- **Detail**:
  1. `pub fn transport_mut(&mut self) -> &mut T` (`engine.rs:280`) allows callers to mutate the underlying BIO hardware (e.g., load another program or stop cores) while `self.loaded` still caches the old `LoadedBioP256Program`. Consider resetting `self.loaded = LoadedBioP256Program::None` inside `transport_mut` or gating it to test harnesses.
  2. `SignSlot` derives `Copy` and `submit_sign_hedged` (`engine.rs:302-308`) constructs a temporary `SignSlot` on the stack containing `extra_entropy: extra_entropy.copied()` before assigning it into `self.slots[slot_idx]`, leaving a transient stack copy of `extra_entropy`. Writing fields directly into `self.slots[slot_idx]` avoids the temporary copy.

---

## Verification Checklist

- [x] P-256 constants (`P256_N_BE`, `P256_N_LE`, `P256_HALF_N_LE`) verified mathematically.
- [x] Constant-time limb arithmetic (`sub_u256_le`, `is_zero_u256_le`, `lt_u256_le`, `reduce_mod_n_be`, `normalize_low_s_be`) verified branchless for RV32IMAC.
- [x] RFC 6979 §3.2 (steps a–h) and §3.6 (`extra_entropy`) verified against RFC 6979 and BoringSSL `digest_to_scalar`.
- [x] All 9 BIO firmware blobs in `blobs/` verified against `P256_*_SHA256` constants and `<= 4096 B` / 4-byte alignment constraints.
- [x] Zero `unsafe`, zero heap allocations, no `WFI` or `RRC_CR` silicon errata hazards.
