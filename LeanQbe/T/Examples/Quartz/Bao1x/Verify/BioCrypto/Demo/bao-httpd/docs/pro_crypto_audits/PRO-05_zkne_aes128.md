# PRO-05 Cryptographic Security Audit: `bao1x-zkne-sym/src/aes128.rs`

- **Target**: `crates/bao1x-zkne-sym/src/aes128.rs` (718 LOC; ~500 non-comment/blank LOC)
- **Trusted Reference**: BoringSSL `crypto/fipsmodule/aes/{aes.cc.inc, aes_nohw.cc.inc, ctr.cc.inc, gcm.cc.inc}` and `crypto/mem.cc`; RISC-V Cryptography Extensions Volume I (Scalar & Entropy Source Instructions, v1.0.1, `Zkne` — `aes32esi` / `aes32esmi`); FIPS 197; NIST SP 800-38D.
- **Hardware Context**: Baochip-1x VexRiscv (RV32IMAC + `AesZknPlugin` `Zkne`/`Zknd`), avoiding SCE AES erratum `BLEP-007`.

## Summary

| Severity | Count |
|----------|-------|
| CRITICAL | 0 |
| HIGH | 0 |
| MEDIUM | 0 |
| LOW | 4 |
| INFO | 1 |

**Overall Assessment**: **CLEAN (no CRITICAL / HIGH / MEDIUM findings)**.
Both the RV32 `Zkne` inline-assembly backend (`aes128_key_schedule_zkne`, `aes128_encrypt_words_zkne`) and the portable Boyar-Peralta bitsliced constant-time fallback (`aes128_key_schedule_sw`, `aes128_encrypt_words_sw`) are mathematically exact, free of secret-dependent branches or table lookups, free of OOB memory accesses or panics, and properly structured for RV32IMAC alignment and Baochip-1x `BLEP-007` avoidance. Four low-severity hardening/portability improvements and one informational note are documented below.

---

## Verification Checklist

1. **RISC-V `Zkne` Inline Assembly (`aes128.rs:251-415`)**:
   - `aes128_key_schedule_zkne`: Loop stores 11 round keys (`rk[0..44]`, 176 B) stopping at `rke = rkp + 160` (`beq {rkp}, {rke}, 3f`). `RotWord(k3) = ROR32(k3, 8)` is synthesized with RV32I `srli`/`slli`/`or` (no Zbb `rori`). `aes32esi {k0}, {k0}, {t0}, 0..3` applies FIPS 197 `SubWord` into little-endian bytes `0..3`. Branchless `xtime(rcon) mod 0x11b` produces exact FIPS 197 `Rcon[1..10]`. All 9 registers are distinct (`inout(reg)` + early-clobber `out(reg)`); `options(nostack)` without `readonly` accurately reflects writes to `rk`.
   - `aes128_encrypt_words_zkne`: Round 0 `AddRoundKey` (`rk[0..4]`), 5 loop iterations covering R1+R2, R3+R4, R5+R6, R7+R8, R9 -> branch to `3:` (`rke = rkp + 160`, max load offset `128 + 44 = 172..176`), and Round 10 final `aes32esi` without `MixColumns`. Column-major `ShiftRows` permutation (`col c` takes byte `bs` from column `(c + bs) % 4`) and `bs` immediates `0..3` match RV32 `Zkne` v1.0.1 exactly. All 10 registers are distinct; `options(readonly, nostack)` is sound.
   - Completely bypasses Baochip-1x SCE AES (erratum `BLEP-007`).
2. **Portable Constant-Time Fallback (`aes128.rs:424-718`)**:
   - Boyar-Peralta 115-gate bitsliced S-box (`ct_sbox_16`) uses zero lookup tables and zero secret-dependent branches.
   - `shift_rows_words`, `xtime4`, and `mix_column` match FIPS 197 column-major little-endian word layout with no inter-byte carry leakage.
3. **Unaligned Stream & Tail Handling (`aes128.rs:77-205, 223-245`)**:
   - `full_bytes = len & !15` cannot overflow `usize` (Rust slices are `<= isize::MAX`). Empty slices (`len == 0`) bypass both loops and tail without dereferencing pointers.
   - Aligned fast paths verify 4-byte alignment before `*const u32` / `*mut u32` access; unaligned paths use byte-level `u32::from_le_bytes` / `to_le_bytes`.

---

## Findings

### [LOW-01] Unchecked 32-bit CTR Counter Wraparound in Public `ctr_xor_in_place` / `ctr_xor_stream`

- **Location**: `crates/bao1x-zkne-sym/src/aes128.rs:77-132` (`ctr_xor_in_place`, lines 90, 110) and `crates/bao1x-zkne-sym/src/aes128.rs:142-205` (`ctr_xor_stream`, lines 164, 182)
- **BoringSSL Reference**:
  - `crypto/fipsmodule/aes/ctr.cc.inc:57-94` (`CRYPTO_ctr128_encrypt_ctr32` detects 32-bit counter wraparound and propagates carry into the upper 96 bits via `ctr96_inc(ivec)`).
  - `crypto/fipsmodule/aes/gcm.cc.inc:413-417` (`CRYPTO_gcm128_encrypt` enforces `mlen <= (1ULL << 36) - 32` before invoking `ctr32`, preventing counter wraparound back to `J0`).
- **Scenario**:
  `ctr_xor_in_place` and `ctr_xor_stream` implement NIST SP 800-38D `GCTR` (`inc_32`, wrapping modulo $2^{32}$ without carrying into the 96-bit nonce). While `gcm.rs` enforces `MAX_GCM_PAYLOAD_BYTES` (`(2^32 - 2) * 16`) before calling these methods, both methods are `pub` on `Aes128Key` and perform no length check. On 64-bit targets, a direct caller passing a buffer larger than $2^{36}$ bytes (64 GiB) will silently wrap `ctr` back onto already-used counter values and reuse the exact same AES-CTR keystream. (On 32-bit RV32, `usize::MAX < 2^32` bytes limits any single slice to `< 2^28` blocks, so single-call wraparound onto an already-used counter is impossible on Baochip-1x.)
- **Minimal Exact Fix**:
  Document the $2^{36}$-byte maximum single-call GCTR limit and reject oversized buffers on 64-bit targets (e.g., `assert!((buf.len() as u64) <= (1u64 << 36))` or return `bool`/`Result` on overflow in `ctr_xor_stream` and `ctr_xor_in_place`).

---

### [LOW-02] Native-Endian `u32` Fast Path Produces Wrong Ciphertext on Big-Endian Targets

- **Location**: `crates/bao1x-zkne-sym/src/aes128.rs:84-105` and `crates/bao1x-zkne-sym/src/aes128.rs:158-177`
- **BoringSSL Reference**: `crypto/fipsmodule/aes/aes_nohw.cc.inc:1160-1169` (`aes_nohw_xor_block` operates identically on raw bytes regardless of endianness/alignment) and `crypto/internal.h` (`CRYPTO_load_u32_le` / `CRYPTO_store_u32_le`).
- **Scenario**:
  `ks[0..4]` hold AES keystream words in little-endian lane order (byte 0 in LSB, byte 3 in MSB). The unaligned paths (`xor_word_unaligned` at lines 224-227, `xor_word_stream_unaligned` at lines 230-233) and tail (`words_to_bytes` at lines 236-245) explicitly convert via `from_le_bytes` / `to_le_bytes`. However, the 4-byte-aligned fast paths perform raw native-endian `p.read() ^ ks[i]` and `p.write(...)`. On a big-endian target, aligned full blocks would be XORed with byte-reversed keystream words while unaligned blocks and partial tails would be XORed correctly. (No impact on little-endian Baochip-1x RV32 or x86_64/aarch64-le hosts.)
- **Minimal Exact Fix**:
  Convert explicitly with `u32::from_le` / `u32::to_le` (compiles to zero instructions on little-endian targets), or gate `aligned` with `cfg!(target_endian = "little")`:
  ```rust
  let v0 = u32::from_le(p.read()) ^ ks[0];
  ...
  p.write(v0.to_le());
  ```

---

### [LOW-03] Unscrubbed Key-Recoverable Register Residue in `Zkne` Inline Assembly & `Aes128Key` Exposure

- **Location**:
  - `crates/bao1x-zkne-sym/src/aes128.rs:295-307` (`aes128_key_schedule_zkne` exits with Round 10 key in `{k0}..{k3}`)
  - `crates/bao1x-zkne-sym/src/aes128.rs:396-412` (`aes128_encrypt_words_zkne` exits with Round 9 state in `{t0}..{t3}`)
  - `crates/bao1x-zkne-sym/src/aes128.rs:12, 39-41` (`#[derive(Clone)]` and `pub const fn round_keys(&self)`)
- **BoringSSL Reference**: `crypto/fipsmodule/aes/aes.cc.inc:152` (`OPENSSL_cleanse(&bsaes, sizeof(bsaes))`) and `crypto/mem.cc` (`OPENSSL_cleanse`).
- **Scenario**:
  1. At exit label `3:` of `aes128_encrypt_words_zkne`, `{s0}..{s3}` holds the public ciphertext while `{t0}..{t3}` still holds the Round 9 state. Together, `rk[40..44] = s ^ ShiftRows(SubBytes(t))` directly recovers the Round 10 key, from which the AES-128 key schedule is trivially invertible to recover the master key. Similarly, `aes128_key_schedule_zkne` exits with the Round 10 key live in `{k0}..{k3}`. On a bare-metal RV32 MCU, an interrupt handler or debug/fault dump saving caller-saved registers immediately after return could capture this key-recoverable state in RAM.
  2. `Aes128Key::round_keys(&self)` publicly exposes raw expanded key material and `#[derive(Clone)]` allows silent duplication of key schedules (leaving unzeroized stack slots on value moves).
- **Minimal Exact Fix**:
  Scrub scratch registers before `.option pop` in both assembly blocks:
  - In `aes128_key_schedule_zkne` (before `.option pop`):
    ```asm
    "li {k0}, 0", "li {k1}, 0", "li {k2}, 0", "li {k3}, 0",
    "li {t0}, 0", "li {t1}, 0",
    ```
  - In `aes128_encrypt_words_zkne` (before `.option pop`):
    ```asm
    "li {t0}, 0", "li {t1}, 0", "li {t2}, 0", "li {t3}, 0",
    ```
  - Restrict `round_keys` to `pub(crate)` (or `#[cfg(test)]`) if external callers do not require direct round-key access.

---

### [LOW-04] Missing `#[must_use]` on `Aes128Key::ctr_xor_stream`

- **Location**: `crates/bao1x-zkne-sym/src/aes128.rs:142-151`
- **BoringSSL Reference**: `crypto/fipsmodule/aes/gcm.cc.inc:405-417` (explicit error propagation on invalid input parameters).
- **Scenario**:
  `ctr_xor_stream` returns `false` without writing `dst` when `src.len() != dst.len()`. Because the method is not annotated `#[must_use]`, a caller (e.g., streaming directly into an IFRAM USB TX ring) can silently discard the `bool` return value and transmit stale or unencrypted buffer contents. (Current internal callers in `gcm.rs:94,139` pre-validate lengths, so this only affects future/external callers.)
- **Minimal Exact Fix**:
  Add `#[must_use]` to `pub fn ctr_xor_stream(...) -> bool`.

---

### [INFO-01] Unconditional `Zkne` Assembly Under `#[cfg(target_arch = "riscv32")]`

- **Location**: `crates/bao1x-zkne-sym/src/aes128.rs:22, 62, 251, 311`
- **BoringSSL Reference**: `crypto/fipsmodule/aes/aes.cc.inc:30-36` (runtime/feature-gated dispatch between `hwaes`, `vpaes`, and `aes_nohw`).
- **Details**:
  On `target_arch = "riscv32"`, `aes128.rs` unconditionally emits `.option arch, +zkne` instructions (`aes32esi`/`aes32esmi`). This is intentional for Baochip-1x VexRiscv (`AesZknPlugin`), where `Zkne` is always present in hardware. If this crate is ever built for a generic RV32IMAC target lacking `Zkne` (e.g., an emulator or another MCU without `Zkne`), execution will trap with `Illegal Instruction`. If non-Zkne RV32 portability is ever needed, gate the assembly on `#[cfg(all(target_arch = "riscv32", target_feature = "zkne"))]` (or an explicit Cargo feature such as `zkne`).
