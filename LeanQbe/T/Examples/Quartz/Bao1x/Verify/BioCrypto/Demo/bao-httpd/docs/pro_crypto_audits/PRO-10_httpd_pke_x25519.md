# Cryptographic Security Audit — Slice PRO-10 (`bao1x-httpd` SCE PKE X25519 Engine)

- **Audited File**: `bins/bao1x-httpd/src/crypto.rs` (lines 1–650)
- **Trusted Reference**: Google BoringSSL (`crypto/curve25519/curve25519.cc`, `crypto/curve25519/x25519_test.cc`, `third_party/fiat/curve25519_32.h`, `crypto/mem.cc`, `crypto/internal.h`), RFC 7748, and Baochip-1x Silicon Errata (`BLEP-005`, `BLEP-006`, `docs/errata/BAO1X_ERRATA_AND_ISSUES.md`).
- **Date**: 2026-12-26

---

## Executive Summary

| Severity | Count | Findings |
| :--- | :---: | :--- |
| **CRITICAL** | 0 | — |
| **HIGH** | 3 | `PRO-10-01` (`BLEP-006` SCE PKE violation), `PRO-10-02` (unreduced non-canonical `u >= p`), `PRO-10-03` (`PkeJobSlot::clear` wipes stack copy, leaving shared secret in RAM) |
| **MEDIUM** | 3 | `PRO-10-04` (SCERAM wipe skipped on `?` error paths + unchecked `PKE_FR` error bits), `PRO-10-05` (`PkeEphemeralX25519` zeroization gaps: missing `Drop`, `warm_pool` `?`, `push_pool` copy, `ActivePkeOp: Copy`), `PRO-10-06` (`pke_clock_init` `spin()` elidable by LLVM) |
| **LOW** | 1 | `PRO-10-07` (`is_all_zero_ct` lacks value barrier / `#[inline(never)]`) |
| **INFO** | 1 | `PRO-10-08` (`bits_of_bytes` footgun, `wipe_32` fence, global SCERAM wipe hazard, RFC 7748 §5.2 citation) |

### Verified Positive Controls
- **`BLEP-005` Mitigated**: `wr32(PKE_MIMMCR, 0)` (`crypto.rs:385`) disables 4-MAC advance mode (`MIMMCR[8]=0`), avoiding the `mimm_sub` silent-wrong-result bug.
- **Scalar Clamping**: `clamp_x25519_scalar` (`crypto.rs:83-87`) matches RFC 7748 §5 and BoringSSL `curve25519.cc:2137-2139` (`k[0] &= 248; k[31] &= 127; k[31] |= 64`).
- **RFC 7748 Test Vector 1 Bytes**: `RFC7748_V1_SK`, `RFC7748_V1_U`, `RFC7748_V1_EXP` (`crypto.rs:16-34`) match BoringSSL `x25519_test.cc:56-73` byte-for-byte.
- **No Forbidden MMIO**: `pke_clock_init` (`0x4004_0000`) and `mmio_pke` (`0x4002_0000..0x4002_C040`) do not touch `RRC_CR` (`0x4000_0000`), `EVC` (`0x4004_4000`), or `WFI`, and use 32-bit aligned volatile accesses.
- **Bounded Queue / Pool Indexing**: `X25519_QUEUE_CAP = 24` and `PKE_POOL_CAP = 16` bounds checks in `warm_pool`, `push_pool`, and `pop_pending` are overflow-free.

---

## Detailed Findings

### [HIGH] PRO-10-01 — Production TLS 1.3 X25519 Uses SCE PKE Hardware Engine in Violation of `BLEP-006` (Non-Constant-Time Modular/EC Arithmetic)

- **Location**: `bins/bao1x-httpd/src/crypto.rs:369-472` (`MmioPkeBackend`), `bins/bao1x-httpd/src/crypto.rs:538` (`PkeEphemeralX25519<B = MmioPkeBackend>`)
- **BoringSSL Reference**: `crypto/curve25519/curve25519.cc:2130-2211` (`x25519_scalar_mult_generic` using Fiat-Crypto constant-time field ops, branchless `fe_cswap`, and fixed-chain Fermat `fe_invert` at `curve25519.cc:328-390`); `crypto/curve25519/x25519_test.cc:32-52` (`CONSTTIME_SECRET` validation on both `scalar` and `point`).
- **Erratum Reference**: Official Baochip silicon erratum **`BLEP-006`** (*Non-Constant-Time Behavior in SCE PKE EC Engine*, `docs/errata/BAO1X_ERRATA_AND_ISSUES.md:25, 72, 78, 305`).

**Failure / Exploit Scenario**:
`MmioPkeBackend` is a direct Rust port of `dabao-sdk/src/bao1x/hardware_pke/pke_ecc.c:375-412` and is wired as the production TLS 1.3 X25519 engine (`main.rs:112, 348`). While `wr32(PKE_MIMMCR, 0)` (line 385) avoids `BLEP-005`, **`BLEP-006` still applies with `MIMMCR = 0`**: the SCE PKE hardware executes modular add/sub with conditional correction passes and modular inversion with a data-dependent step count, leaking private scalar bits via timing. Official Baochip guidance explicitly states: *"Do not use the PKE block. It is recommended to use formally verified, constant-time Rust crypto libraries for PKE operations. Do not use the Daric-SDK C reference implementation drivers, or derivatives thereof."* Because `PkeEphemeralX25519` is polled on the single-threaded HTTP/TLS loop, handshake completion latency exposes PKE execution time variations to network/local observers.

**Minimal Fix**:
Replace `MmioPkeBackend` in production TLS 1.3 with a constant-time software or 0-jitter Open-RTL BIO X25519 implementation (using Fiat-Crypto / `x25519-dalek` Montgomery ladder + fixed-chain Fermat inversion matching BoringSSL `curve25519.cc:2158-2211`), and remove `pke_clock_init()` from the production boot path.

---

### [HIGH] PRO-10-02 — Non-Canonical Peer Coordinates `u >= p` (`2^255 - 19 <= u < 2^255`) Are Not Reduced mod `p` Before `PKE_FN_EDI2MD`

- **Location**: `bins/bao1x-httpd/src/crypto.rs:378-379, 411-424`
- **BoringSSL Reference**: `crypto/curve25519/curve25519.cc:165-170` (`fe_frombytes`), `crypto/curve25519/curve25519.cc:2158`, `third_party/fiat/curve25519_32.h:1239-1247` (`fiat_25519_from_bytes` postcondition `eval out1 mod p = bytes_eval arg1 mod p`). Also RFC 7748 §5.

**Failure / Exploit Scenario**:
`start_x25519` clears only bit 255 (`um[31] &= 0x7F`, line 379) and writes `um` directly into `PKE_SEG_PIB` for `PKE_FN_EDI2MD` (Integer-to-Montgomery-Domain). RFC 7748 §5 mandates that implementations accept all 19 non-canonical encodings `u ∈ [2^255 - 19, 2^255 - 1]` (and their bit-255-set aliases `u ∈ [2^256 - 19, 2^256 - 1]`) and process them identically to `u mod p`. Hardware Montgomery domain conversion assumes operands `< p`; passing `u = p` (`0xed, 0xff, ..., 0x7f`) or `u = p + 1` (`0xee, 0xff, ..., 0x7f`) unreduced into `PKE_FN_EDI2MD` risks failing to map them to `0` and `1` (small-order points that MUST produce all-zero and be rejected) or computing a wrong shared secret, diverging from BoringSSL/RFC 7748 and enabling implementation fingerprinting. Neither `try_new_with_kat` (canonical `RFC7748_V1_U < p` only) nor the unit tests (`MockAsyncPke` backed by `x25519-dalek`) exercise this hardware path.

**Minimal Fix**:
Before writing `um` to `PKE_SEG_PIB` (between lines 379 and 408), perform a constant-time conditional subtraction of `p = 2^255 - 19`:
```rust
/// Constant-time reduce 255-bit little-endian `um` (< 2^255) modulo p = 2^255 - 19.
fn reduce_u255_mod_p_ct(um: &mut [u8; 32]) {
    // Compute t = um + 19; if t >= 2^255 (bit 7 of t[31] set), then um >= p and um - p = t & (2^255 - 1).
    let mut t = [0u8; 32];
    let mut carry: u16 = 19;
    for i in 0..32 {
        let sum = (um[i] as u16) + carry;
        t[i] = sum as u8;
        carry = sum >> 8;
    }
    let mask = 0u8.wrapping_sub(t[31] >> 7); // 0xFF if um >= p, else 0x00
    t[31] &= 0x7F;
    for i in 0..32 {
        um[i] = (um[i] & !mask) | (t[i] & mask);
    }
}
```
Additionally extend `try_new_with_kat` to verify `u = 2^255 - 19` is rejected with `CryptoError::InvalidInput`.

---

### [HIGH] PRO-10-03 — `PkeJobSlot::clear()` Wipes a By-Value Stack Copy, Leaving Completed 32-Byte X25519 Shared Secrets Unwiped in RAM

- **Location**: `bins/bao1x-httpd/src/crypto.rs:493-508, 518-526` (specifically lines 521–523)
- **BoringSSL Reference**: `crypto/mem.cc:261, 307-317` (`OPENSSL_cleanse` wiping in-place secret storage prior to reuse/free).

**Failure / Exploit Scenario**:
`PkeSlotState` derives `Clone, Copy` (line 493). In `PkeJobSlot::clear()`:
```rust
if let PkeSlotState::Completed(Ok(mut ss)) = self.state {
    wipe_32(&mut ss);
}
self.id = JobId(0);
self.state = PkeSlotState::Empty;
```
Matching `self.state` by value copies `[u8; 32]` onto the stack and calls `wipe_32(&mut ss)` on that temporary copy only. Setting `self.state = PkeSlotState::Empty` only overwrites the enum discriminant byte, leaving the **entire 32-byte X25519 shared secret plaintext resident in `self.jobs[i].state`** in RAM after `poll_x25519` or `cancel_x25519` clears the slot.

**Minimal Fix**:
Match `self.state` by mutable reference and remove `Copy` from `PkeSlotState` and `PkeJobSlot`:
```rust
if let PkeSlotState::Completed(Ok(ss)) = &mut self.state {
    wipe_32(ss);
}
```

---

### [MEDIUM] PRO-10-04 — SCERAM Wipe Skipped on Early `?` Error Paths and `PKE_FR` Error Bits (`0x0E`) Ignored

- **Location**: `bins/bao1x-httpd/src/crypto.rs:321-329, 413-425, 440-456, 587-591`
- **BoringSSL Reference**: `crypto/mem.cc:307-317` (`OPENSSL_cleanse` on all exit paths); `crypto/curve25519/curve25519.cc:2256-2263` (fail-closed error propagation).

**Failure / Exploit Scenario**:
1. **Unwiped SCERAM on error**: After writing the ephemeral private scalar `k` into `PKE_SEG_PKB` (line 413), early `?` returns from `pke_run_fast(PKE_FN_EDI2MD)?` (line 420) or `pob_to_pib(0, 32)?` (line 421) exit `start_x25519` without issuing `SCE_RESETRAM_CLEAR`. Likewise, in `finish_x25519`, early `?` returns from `pob_to_pib(0, 32)?` (line 444) or `pke_run_fast(PKE_FN_EDM2I)?` (line 446) skip lines 454–456, leaving both `k` (`PKE_SEG_PKB`) and the shared secret (`PKE_SEG_POB`) unwiped in SCERAM. `run_blocking_once` (lines 587, 590) also returns immediately on `?` without calling `hw.reset_and_wipe()`.
2. **Ignored `PKE_FR` error flags**: `pke_kick` clears `PKE_FR = 0x0F` (bits 0..3), yet `pke_run_fast` (lines 322–326) and `finish_x25519` (lines 440–442) only test `fr & 0x01` (`DONE`) and clear `fr | 0x01` without checking error/exception flags in `fr & 0x0E`. A PKE fault or invalid-operand condition signaled in `PKE_FR[3:1]` would silently return stale/corrupt `PKE_SEG_POB` bytes as a valid shared secret.

**Minimal Fix**:
Wrap SCERAM cleanup in a helper/guard so any error in `start_x25519` (after loading `PKE_SEG_PKB`) and every exit from `finish_x25519` unconditionally writes `SCE_RESETRAM = SCE_RESETRAM_CLEAR` + `wait_ramclr()`. In `pke_run_fast` and `finish_x25519`, check `if (fr & 0x0E) != 0 { wr32(PKE_FR, 0x0F); return Err(CryptoError::HardwareFault); }`.

---

### [MEDIUM] PRO-10-05 — Secret Zeroization Gaps in `PkeEphemeralX25519` (Missing `Drop`, `warm_pool` Early `?`, `push_pool` Value Copy, `ActivePkeOp: Copy`)

- **Location**: `bins/bao1x-httpd/src/crypto.rs:529-554, 606-611, 636-644`
- **BoringSSL Reference**: `crypto/mem.cc:261, 307-317` (`OPENSSL_cleanse` on teardown and temporary secret buffers).

**Failure / Exploit Scenario**:
1. `PkeEphemeralX25519` has no `Drop` implementation, leaving up to 16 pre-generated ephemeral private keys (`pool_sk`), 24 queued/completed job secrets (`jobs`), any in-flight `ActivePkeOp::PoolRefill { sk }`, and the `Aes128CtrDrbg` state unwiped when dropped.
2. In `warm_pool` (lines 606–611), if `Self::run_blocking_once(&mut self.hw, &sk, &X25519_BASEPOINT)?` returns `Err` (line 609), `?` exits before `wipe_32(&mut sk)` (line 611), leaving the freshly generated ephemeral key on the stack.
3. `push_pool(&mut self, sk: [u8; 32], pk: [u8; 32])` (line 636) takes `sk` by value, creating an unwiped copy in the callee frame (and silently discarding `sk` without wiping if `self.pool_len >= PKE_POOL_CAP`).
4. `ActivePkeOp` derives `Copy` (line 529), so replacing `ActivePkeOp::PoolRefill { sk, .. }` with `ActivePkeOp::Idle` overwrites only the discriminant and leaves `sk` in `self.active`'s backing storage.

**Minimal Fix**:
- Implement `Drop` for `PkeEphemeralX25519` to wipe `pool_sk`, `pool_pk`, all `jobs` slots, `active`, and `rng`.
- Remove `Copy` from `ActivePkeOp` and wipe `sk` in-place via `&mut self.active` before transitioning to `Idle`.
- Change `push_pool` to take `sk: &[u8; 32], pk: &[u8; 32]`.
- In `warm_pool`, capture `let res = Self::run_blocking_once(...);` and always call `wipe_32(&mut sk)` before returning `Err` (or use a `ZeroizeGuard`).

---

### [MEDIUM] PRO-10-06 — `pke_clock_init()` Delay Loop `spin()` Can Be Elided by LLVM on RV32IMAC

- **Location**: `bins/bao1x-httpd/src/crypto.rs:117-122, 131, 137, 147, 152`
- **BoringSSL Reference**: N/A (Baochip-1x RV32IMAC CGU/PLL1 hardware lock timing).

**Failure / Exploit Scenario**:
`spin(n)` executes `for _ in 0..n { core::hint::spin_loop(); }`. On `riscv32imac-unknown-none-elf` without `+zihintpause`, `core::hint::spin_loop()` expands to an empty `()`. Even with `#[inline(never)]`, LLVM is permitted to optimize the body of `spin()` to a bare `ret`, completely eliding the `spin(200_000)` PLL1 lock delay (line 147). Re-selecting `CGU_SEL0 = 1` (line 149) before PLL1 locks can hang the CPU or corrupt PKE clocking.

**Minimal Fix**:
Use a volatile inline assembly `nop` inside `spin`:
```rust
#[inline(never)]
fn spin(n: u32) {
    for _ in 0..n {
        unsafe { core::arch::asm!("nop", options(nomem, nostack)) };
    }
}
```

---

### [LOW] PRO-10-07 — `is_all_zero_ct()` Lacks Value Barrier / `#[inline(never)]`

- **Location**: `bins/bao1x-httpd/src/crypto.rs:73-80, 458`
- **BoringSSL Reference**: `crypto/mem.cc:333-343` (`CRYPTO_memcmp` out-of-line); `crypto/curve25519/curve25519.cc:2261-2262`.

**Failure / Exploit Scenario**:
`is_all_zero_ct` is `#[inline]` with a plain `acc |= b; acc == 0` loop and no `core::hint::black_box` / volatile barrier. When inlined into `if is_all_zero_ct(&out)` (line 458), LLVM is free to lower it into an early-exit loop that branches out on the first non-zero byte, leaking the index of the first non-zero byte of the X25519 shared secret via timing.

**Minimal Fix**:
```rust
#[inline(never)]
fn is_all_zero_ct(buf: &[u8; 32]) -> bool {
    let mut acc = 0u8;
    for &b in buf {
        acc |= core::hint::black_box(b);
    }
    core::hint::black_box(acc) == 0
}
```

---

### [INFO] PRO-10-08 — Minor Hygiene & Documentation Notes

- **Location**: `bins/bao1x-httpd/src/crypto.rs:15, 22, 29, 89-94, 285-305, 359-377, 557`
- **Notes**:
  1. **`bits_of_bytes(&k)` footgun (`crypto.rs:359-377`)**: Scans `k` in variable time for the highest set bit. It is not currently secret-dependent only because `clamp_x25519_scalar` forces `k[31] ∈ [0x40, 0x7F]` (so it always returns `255` on the first iteration, making `if kbits == 0` at line 374 dead code). Replace with `const X25519_SCALAR_BITS: u32 = 255;`.
  2. **`wipe_32` memory fence (`crypto.rs:90-94`)**: Add `core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst)` after the `write_volatile` loop (matching BoringSSL `OPENSSL_cleanse` in `crypto/mem.cc:315`).
  3. **Global SCERAM wipe hazard (`crypto.rs:292-303`)**: `pke_sce_prepare()` issues `SCE_RESETRAM = 0x5A / 0xA5`, which wipes all SCERAM (`BAO1X_ERRATA_AND_ISSUES.md:75`). Document/enforce mutual exclusion if any other SCE block (e.g., TRNG reseed) is ever invoked after boot.
  4. **RFC 7748 section citation (`crypto.rs:15, 22, 29, 557`)**: The KAT constants are **RFC 7748 §5.2 Test Vector 1** (`x25519_test.cc:55-73`), not §6.1.
