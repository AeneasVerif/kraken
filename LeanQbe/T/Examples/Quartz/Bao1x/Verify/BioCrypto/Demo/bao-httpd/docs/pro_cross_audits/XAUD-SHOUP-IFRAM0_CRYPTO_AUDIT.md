# XAUD-SHOUP-IFRAM0: Cryptographic, Constant-Time, Hardware-Safety & `unsafe` Audit

**Auditor**: XAUD-SHOUP-IFRAM0 (Crypto & `unsafe` Security Auditor)
**Scope (Strictly Read-Only on Source Code)**:
1. **Adaptive 4-bit/8-bit Uncached-`IFRAM0` Shoup GHASH (`OPT-3.2`)**:
   - `crates/bao1x-zkne-sym/src/ghash.rs` (`Ifram0ShoupGhash`, `AdaptiveShoupGhash`, `Shoup4BitGhash`, `Shoup8BitGhash`, `ShoupKey`, `VolatileTableGuard`, `gf128_xtime`, `gf128_mul_x4`, `gf128_mul_x8`, `build_shoup4_table`, `build_shoup8_table`, `shoup4_mul_in_place`, `shoup8_mul_in_place`, `scrub_ifram0_shoup_table`)
   - `crates/bao1x-zkne-sym/src/gcm.rs` (`Aes128GcmKey`, `DefaultGhash` wiring)
   - `crates/bao1x-zkne-sym/src/lib.rs` (exports, `ZkneSymCrypto`, unit/KAT/zeroization/reentrancy tests)
   - Cross-crate `IFRAM0` memory map & Sv32 / BIO / linker-script verification (`bao1x-bio-loader`, `bao1x-p256-bio`, `bao1x-x25519-trng`, `bao1x-usb-ncm`, `bao1x-usb-hs`, `bao1x-telemetry`, `bao1x-w5500`, `bao1x-sv32-vault`, `bao1x-boot-rt`, `bins/bao1x-{httpd,bench,bench-sram,sram-loader,ncm-probe}`)
2. **8-Way Unrolled 64-B-Stack `Drop`-Zeroizing Streaming `Sha256`**:
   - `crates/tls-slim/src/sha256.rs` (`Sha256`, `sha256_round!`, `sha256_schedule_step!`, `hmac_sha256`, `hkdf_expand_label`)
   - `crates/tls-slim/src/handshake.rs` (transcript `Sha256` lifecycle, `reset`, `clear_secrets`, `Drop`, PSK binder `trunc_hash`)
   - `crates/tls-slim/src/lib.rs` (`#![forbid(unsafe_code)]`, `TicketKey::from_raw_key`)

**Trusted Behavioral Reference**: BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`):
- `crypto/fipsmodule/aes/gcm.cc.inc` & `crypto/fipsmodule/aes/gcm_nohw.cc.inc`
- `crypto/fipsmodule/sha/sha256.cc.inc` & `crypto/fipsmodule/digest/md32_common.h`
- NIST SP 800-38D, FIPS 180-4, RFC 8446, Baochip-1x `GenCramSoC.scala:87-195`, `BLEP-001`..`007`.

---

## Executive Verdict

**STATUS: CONVERGED CLEAN (0 CRITICAL / 0 HIGH / 0 significant MEDIUM)**

Both newly added cryptographic optimizations are **mathematically exact**, **constant-time on Baochip-1x hardware**, **sound across all `unsafe` raw-pointer/volatile/atomic/fence boundaries**, **collision-free in `IFRAM0`**, and **properly zeroized on `Drop`**.

| Severity | Count | Finding IDs |
|---|---:|---|
| **CRITICAL** | 0 | — |
| **HIGH** | 0 | — |
| **MEDIUM** | 0 | — |
| **LOW** | 3 | `XAUD-SHOUP-L01`, `XAUD-SHOUP-L02`, `XAUD-SHOUP-L03` (defense-in-depth hardening, non-blocking) |
| **INFO** | 3 | `XAUD-SHOUP-I01`, `XAUD-SHOUP-I02`, `XAUD-SHOUP-I03` (hygiene notes) |

---

## Part 1: Uncached-`IFRAM0` Shoup GHASH (`bao1x-zkne-sym`) Audit

### 1.1 GF(2^128) Mathematical Correctness vs. NIST SP 800-38D & BoringSSL
- **Field & Bit Representation (`ghash.rs:696-725`)**: `block_to_be_words` / `slice16_to_be_words` / `be_words_to_block` map byte `b[0]` MSB to bit 31 of `w[0]` (coefficient of $x^0$) and byte `b[15]` LSB to bit 0 of `w[3]` (coefficient of $x^{127}$), matching NIST SP 800-38D §6.3 and BoringSSL `crypto/fipsmodule/aes/gcm.cc.inc:184-185`.
- **`gf128_xtime` (`ghash.rs:734-743`)**: Computes $x \cdot V(x) \pmod{x^{128} + x^7 + x^2 + x + 1}$ via 1-bit right shift across `[v0, v1, v2, v3]` and branchless conditional XOR of `0xe100_0000 & 0u32.wrapping_sub(v[3] & 1)` into `v[0]`. Bit-for-bit equivalent to BoringSSL `gcm_reduce_1bit` (`gcm.cc.inc:42-52`).
- **Tableless 4-bit Reduction `gf128_mul_x4` (`ghash.rs:747-756`)**: Shifts `[z0..z3]` right by 4 and reduces the 4 overflow bits $Z_{124..127}$ via `r = z[3] << 28; red = r ^ (r >> 1) ^ (r >> 2) ^ (r >> 7)`. Because `r` has non-zero bits only in positions `31..28` and $28 - 7 = 21 \ge 0$, zero bits are truncated and the reduced polynomial (degree $\le 10$) lies strictly inside `z[0]`. Verified against `R_4BIT_REF` (`ghash.rs:640-643`) for all 16 nibbles and `ghash_mul_ref`. Zero memory loads and zero D-cache accesses.
- **Tableless 8-bit Reduction `gf128_mul_x8` (`ghash.rs:760-769`)**: Shifts `[z0..z3]` right by 8 and reduces the 8 overflow bits $Z_{120..127}$ via `r = z[3] << 24; red = r ^ (r >> 1) ^ (r >> 2) ^ (r >> 7)`. Because `r` has non-zero bits only in positions `31..24` and $24 - 7 = 17 \ge 0$, zero bits are truncated and the reduced polynomial (degree $\le 14$) lies strictly inside `z[0]`. Verified across all 256 byte values. Zero memory loads and zero D-cache accesses.
- **4-bit & 8-bit Shoup Table Construction & Horner Multiplication (`ghash.rs:872-1022`)**:
  - `build_shoup4_table`: Sets `T[8]=H`, `T[4]=xH`, `T[2]=x^2H`, `T[1]=x^3H` and all 16 linear combinations, matching BoringSSL `gcm_init_ssse3` (`gcm.cc.inc:54-80`). `shoup4_mul_in_place` processes 32 nibbles from `a3 & 0xf` (LSN) up to `a0 >> 28` (MSN) with 31 `gf128_mul_x4` steps, yielding $Y(x) \cdot H(x) \pmod{R(x)}$.
  - `build_shoup8_table`: Sets `T[0]=0`, powers-of-two `T[128]=H .. T[1]=x^7H`, then fills `T[bit + j] = T[bit] ^ T[j]` for `bit = 2, 4, ..., 128`, `j = 1..bit` (all 256 entries populated strictly sequentially with zero secret-dependent addresses). `shoup8_mul_in_place` processes 16 bytes from `a3 & 0xff` up to `a0 >> 24` with 15 `gf128_mul_x8` steps, yielding $Y(x) \cdot H(x) \pmod{R(x)}$.
- **`gcm.rs` & `lib.rs` Integration**: `Aes128GcmKey::new` selects `DefaultGhash::DEFAULT` (`Ifram0ShoupGhash` on `riscv32`, `CtBmulGhash` on host). Enforces `MAX_GCM_PAYLOAD_BYTES` / `MAX_GCM_AAD_BYTES`, verifies tag in constant time via `ct_eq_16` (`subtle::ConstantTimeEq`) prior to decryption, and zeroizes `h` (`gcm.rs:52`) and `expected_tag` (`gcm.rs:162`).

### 1.2 `IFRAM0` Memory-Map Collision Audit (`0x5001_D000..0x5001_E000`, Page 29)
Exhaustive workspace-wide audit of all crates, binaries, and linker scripts confirms **ZERO address collisions**:

| Region (`IFRAM0`, 128 KiB) | Pages | Owner / Consumer | Status vs. Page 29 |
|---|---:|---|---|
| `0x5000_0000..0x5000_007F` | 0 | `bao1x-bio-loader` `IframMailbox` + `SFR_PERI_GUTTER` (`0x5000_004C`, armed by `bao1x-p256-bio` & `bao1x-x25519-trng`) | Disjoint |
| `0x5000_0080..0x5000_4FFF` | 0–4 | `bao1x-bio-loader` inline/bulk GHASH DMA buffers & `bins/bao1x-bench` `.ifram0_bench` (20 KiB) | Disjoint |
| `0x5000_2000..0x5000_5FFF` | 2–5 | `bins/bao1x-bench-sram` 16 KiB scratch buffer (standalone bench binary) | Disjoint |
| `0x5000_6000..0x5001_CFFF` | 6–28 | Free `IFRAM0` (92 KiB); `bao1x-telemetry` caller-supplied 4-byte ADC word (none hardcoded in Page 29) | Disjoint |
| **`0x5001_D000..0x5001_DFFF`** | **29** | **`bao1x-zkne-sym` `Ifram0ShoupGhash` (`IFRAM0_SHOUP_GHASH_ADDR`, 4 KiB)** | **Dedicated** |
| `0x5001_E000..0x5001_EFFF` | 30 | `bao1x-w5500` `SPIM2` DMA staging (`DEFAULT_SPIM2_IFRAM_BASE`, 4 KiB) | Disjoint |
| `0x5001_F000..0x5001_FFFF` | 31 | `boot1` console UART TX DMA (**FORBIDDEN**) | Disjoint |
| `0x5002_0000..0x5003_FFFF` | IFRAM1 | `bao1x-usb-hs` & `bao1x-usb-ncm` (both explicitly reject `IFRAM0`) | Disjoint |

- **Sv32 MMU Accessibility (`crates/bao1x-sv32-vault/src/sv32.rs:522-529`)**: Maps `IFRAM0_START` (`0x5000_0000`)..`IFRAM0_USABLE_END` (`0x5001_F000`) as `PteFlags::MAP_RW` (R+W, non-exec) in S-mode while keeping `0x5001_F000` unmapped. Page 29 (`0x5001_D000..0x5001_E000`) is mapped and usable in both M-mode and S-mode.
- **`.ifram0` Linker Sections**: Zero `.ifram0` statics exist in `bao1x-httpd`, `bao1x-sram-loader`, or `bao1x-ncm-probe`; only `bins/bao1x-bench` places 20 KiB (`0x5000_0000..0x5000_4FFF`) in `.ifram0_bench`.

### 1.3 Constant-Time, Hardware Safety, `unsafe` Soundness & Zeroization
- **Physically Uncached Single-Cycle SRAM**: Verified against `docs/bsp_recon/BSP_MATRIX.md:34-35` and `docs/errata/BAO1X_ERRATA_AND_ISSUES.md:159-160` (`baochip-1x/VexRiscv/GenCramSoC.scala:171-181`): `0x4000_0000..0x5FFF_FFFF` bypasses VexRiscv's 16 KiB 4-way D-cache completely. Table reads in `IFRAM0` incur strictly address-independent latency with zero D-cache side channels and zero cache evictions.
- **Public-Only Adaptive Threshold (`ghash.rs:634, 1418, 1433`)**: Switching between 4-bit (`< 16` blocks) and 8-bit (`>= 16` blocks) depends solely on `aad.len()` and `ciphertext.len()` (public on the wire in the unencrypted 5-byte TLS 1.3 record header; fixed 6 blocks for tickets). Leaks zero secret information.
- **Alignment & Bounds**: `IFRAM0_SHOUP_GHASH_ADDR = 0x5001_D000` is 4 KiB-aligned (`Shoup4BitScratch`/`Shoup8BitScratch` are `#[repr(C, align(16))]`). Every `table_write_entry` / `table_read_entry` / `VolatileTableGuard::drop` access is 4-byte aligned (`lw`/`sw` safe on RV32IMAC) and strictly bounded within `0..64` words (4-bit: `idx` masked `& 0x0f`) or `0..1024` words (8-bit: `idx` masked `& 0xff`).
- **Non-Aliasing & Rust Soundness**:
  - `Ifram0ShoupGhash` never creates `&`/`&mut` references to `IFRAM0` (raw `*mut u32`/`*const u32` volatile accesses only).
  - `Shoup4BitScratch` / `Shoup8BitScratch` wrap `[u32; N]` in `UnsafeCell` (`!Sync`); `Shoup4BitGhash`, `Shoup8BitGhash`, and `AdaptiveShoupGhash` hold `*mut u32` (`!Send + !Sync`) plus `PhantomData<&'a Shoup*Scratch>` preventing concurrent `&mut` borrows, and invoke zero user callbacks while holding the lock. Safe constructors cannot trigger aliasing UB or data races.
- **Fencing & IRQ Reentrancy (`ghash.rs:647, 772-778, 816-865`)**:
  - `IFRAM0_SHOUP_LOCK: AtomicBool` resides in cached `.bss` Main SRAM (supporting VexRiscv RV32IMAC `LR/SC` + `AMO`, `GenCramSoC.scala:87-195`).
  - `VolatileTableGuard::acquire` uses `compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)`; any reentrant ISR or concurrent caller immediately sees `Err` and transparently falls back to `CtBmulGhash` without touching `IFRAM0` or `IFRAM0_SHOUP_LOCK`.
  - `memory_fence_iorw()` emits `compiler_fence(Ordering::SeqCst)` + `asm!("fence iorw, iorw", options(nostack, preserves_flags))` (correctly omitting `nomem`/`readonly` so LLVM cannot reorder memory accesses across the hardware barrier) after table build and after volatile zeroization, prior to `lock.store(false, Ordering::Release)`.
- **Unconditional `Drop` Zeroization**: `VolatileTableGuard::drop` (`ghash.rs:841-865`) unconditionally volatile-zeroizes all 64 words (4-bit) or 1,024 words (8-bit), executes `memory_fence_iorw()`, and releases `lock`. `ShoupKey` is intentionally `!Copy`, redacts `Debug`, and zeroizes `h_words` on `Drop`.
- **Baochip-1x Errata**: Zero usage of SCE AES (`BLEP-007`), SCE PKE (`BLEP-005`/`006`), BIO SFRs (`BLEP-002`/`003`), `RRC_CR`, `WFI`, or `boot1` UART DMA (`0x5001_F000`).

---

## Part 2: 8-Way Unrolled 64-B-Stack `Drop`-Zeroizing `Sha256` (`tls-slim`) Audit

### 2.1 FIPS 180-4 & BoringSSL Correctness (`crates/tls-slim/src/sha256.rs`)
- **`#![forbid(unsafe_code)]`**: Enforced crate-wide at `crates/tls-slim/src/lib.rs:2`. Zero `unsafe` code anywhere in `tls-slim`.
- **Constants (`sha256.rs:8-30, 88-91`)**: `EMPTY_SHA256`, initial chaining values `H_0..H_7`, and all 64 round constants `K[0..64]` verified 100% bit-exact against FIPS 180-4 and BoringSSL `crypto/fipsmodule/sha/sha256.cc.inc:45-52, 130-143`.
- **Compression & Schedule Macros (`sha256.rs:32-60, 159-215`)**:
  - `sha256_round!`: `Sigma1(e)` (`ROTR 6/11/25`), `Ch(e,f,g) = g ^ (e & (f ^ g))` (exact bitwise identity to `(e & f) ^ (~e & g)`), `Sigma0(a)` (`ROTR 2/13/22`), `Maj(a,b,c) = (a & b) | (c & (a | b))` (exact bitwise identity to `(a & b) ^ (a & c) ^ (b & c)`), modular `wrapping_add`, and 8-way register rotation order across rounds `0..16` and `16..64`. Matches BoringSSL `sha256.cc.inc:146-262`.
  - `sha256_schedule_step!`: Rolling 16-word schedule (`w: [u32; 16]` = 64 B stack) indexing `(i+1)&15`, `(i+9)&15`, `(i+14)&15`, and `i&15` with `sigma0` (`ROTR 7/18, >> 3`) and `sigma1` (`ROTR 17/19, >> 10`). Matches FIPS 180-4 §6.2.2 and BoringSSL `sha256.cc.inc:168-176`.
- **Streaming `update` & `finalize_clone` (`sha256.rs:98-155`)**: Maintains invariant `buf_len < 64`, handles arbitrary chunk boundaries (including 55/56/63/64/65-byte boundaries verified in `crates/tls-slim/tests/openssl_interop.rs:772-796`), appends `0x80`, spills into a second block when `idx > 56`, writes 64-bit big-endian bit length at `buf[56..64]`, and serializes `state[0..8]` big-endian. Exact parity with BoringSSL `crypto/fipsmodule/digest/md32_common.h:78-161`.

### 2.2 Secret Zeroization Across All Paths & `Drop` (`sha256.rs`, `handshake.rs`, `lib.rs`)
- **`Sha256` Type Hygiene (`sha256.rs:64-83, 124-129`)**: Intentionally NOT `Copy`; `Drop` calls `self.zeroize()`, volatile-zeroizing `state`, `buf`, `total_len`, and `buf_len` via `zeroize::Zeroize`.
- **Per-Block Scrubbing (`sha256.rs:108, 214`)**:
  - `update()` volatile-zeroizes `self.buf` immediately after compressing a completed partial block (`sha256.rs:108`, matching BoringSSL `md32_common.h:102`).
  - `compress()` unconditionally calls `w.zeroize()` (`sha256.rs:214`) before returning, scrubbing the 64-byte rolling message schedule on the stack (preventing recovery of HMAC key blocks).
- **`finalize_clone()` (`sha256.rs:132-155`)**: Clones into `mut copy`, whose `Drop` runs unconditionally on return to zeroize `copy.state` and `copy.buf`.
- **`hmac_sha256()` & `hkdf_expand_label()` (`sha256.rs:219-308`)**: Zeroize `kh`, `buf`, `ipad`, `h`, `k_pad`, `inner`, `outer`, `info`, and `t1` on all paths.
- **`HandshakeSlot` Transcript Lifecycle (`crates/tls-slim/src/handshake.rs`)**: `self.transcript.zeroize()` is called in `clear_secrets()` (`1780`), `clear_secrets_keep_alert_tx()` (`1764`), `reset()` (`245-246`), and `Drop` (`1801`). Reassignments `self.transcript = Sha256::new()` (`246, 942, 998`) drop and zeroize the prior transcript. Temporary PSK binder clones `trunc_hash` (`848-851`, `880-883`) are both explicitly zeroized and `Drop`-zeroized. **CLEAN (0 findings).**

---

## Non-Blocking LOW / INFO Findings

### [LOW] `XAUD-SHOUP-L01`: `build_shoup4_table` Holds 33 Live `u32` Values Simultaneously, Forcing Unzeroized Stack Spills of `H`-Derived Subkey Words on RV32IMAC
- **Location**: `crates/bao1x-zkne-sym/src/ghash.rs:872-907`
- **BoringSSL Reference**: `crypto/fipsmodule/aes/gcm.cc.inc:54-80` & `crypto/mem.cc:247-262` (`OPENSSL_cleanse` discipline for key-derived tables).
- **Failure / Leakage Scenario**: At line `886`, `h8` + `t1..t7` (32 `u32` words) plus `base` (33 values total) are all live simultaneously across `table_write_entry(base, 0..=15)`. Because RV32IMAC has only 27 allocatable GPRs, LLVM must spill 6–12 words of `H`-derived multiples (from any one of which the GHASH authentication key `H` is linearly recoverable) onto the cached Main SRAM stack without zeroizing those spill slots. (Note: fixed stack-frame offsets introduce no timing side channel, and `build_shoup8_table` at lines `914-942` already stays within ~10 registers with zero stack spills.)
- **Minimal Exact Fix**: Emit paired `(T[i], T[i + 8])` entries using only `h8, h4, h2, h1` (16 words) + one temporary `[u32; 4]` (total 21 GPRs — fits 100% in RV32 registers with zero stack spills and faster short-record init):
  ```rust
  let h8 = h;
  let h4 = gf128_xtime(h8);
  let h2 = gf128_xtime(h4);
  let h1 = gf128_xtime(h2);
  unsafe {
      table_write_entry(base, 0, [0u32; 4]);
      table_write_entry(base, 8, h8);
      table_write_entry(base, 1, h1);
      table_write_entry(base, 9, xor4(h8, h1));
      table_write_entry(base, 2, h2);
      table_write_entry(base, 10, xor4(h8, h2));
      let t3 = xor4(h2, h1);
      table_write_entry(base, 3, t3);
      table_write_entry(base, 11, xor4(h8, t3));
      table_write_entry(base, 4, h4);
      table_write_entry(base, 12, xor4(h8, h4));
      let t5 = xor4(h4, h1);
      table_write_entry(base, 5, t5);
      table_write_entry(base, 13, xor4(h8, t5));
      let t6 = xor4(h4, h2);
      table_write_entry(base, 6, t6);
      table_write_entry(base, 14, xor4(h8, t6));
      let t7 = xor4(h4, t3);
      table_write_entry(base, 7, t7);
      table_write_entry(base, 15, xor4(h8, t7));
  }
  ```

### [LOW] `XAUD-SHOUP-L02`: `scrub_ifram0_shoup_table()` Silently Skips Scrub When `IFRAM0_SHOUP_LOCK == true` and Is Not Yet Wired into `scrub_crypto_state_for_reboot()`
- **Location**: `crates/bao1x-zkne-sym/src/ghash.rs:1510-1523` and `bins/bao1x-httpd/src/main.rs:224-309`
- **BoringSSL Reference**: `crypto/mem.cc:247-262` (unconditional scrubbing of secret buffers before teardown).
- **Failure Scenario**: Normal `Ifram0ShoupGhash` calls already zeroize Page 29 on `Drop`, so clean reboot paths leave Page 29 zeroed. However: (1) `scrub_crypto_state_for_reboot()` (`main.rs:224-309`) does not yet call `bao1x_zkne_sym::scrub_ifram0_shoup_table()` as belt-and-suspenders; and (2) if a fatal trap/panic/WDT-reboot handler ever interrupts an in-progress GHASH while `IFRAM0_SHOUP_LOCK == true`, `scrub_ifram0_shoup_table()` calls `VolatileTableGuard::acquire()` which returns `None` and silently skips scrubbing the live 4 KiB Shoup table in `IFRAM0`.
- **Minimal Exact Fix**: Call `bao1x_zkne_sym::scrub_ifram0_shoup_table()` inside `scrub_crypto_state_for_reboot()` (`main.rs:307`), and provide an `unsafe fn force_scrub_ifram0_shoup_table_for_reboot()` (for IRQs-disabled terminal reboot/trap paths that never return) that unconditionally volatile-zeroizes all 1,024 words at `IFRAM0_SHOUP_GHASH_ADDR` + `memory_fence_iorw()` regardless of `IFRAM0_SHOUP_LOCK`.

### [LOW] `XAUD-SHOUP-L03`: Linker Scripts Do Not Yet Assert `_eifram0 <= 0x5001_D000` to Reserve Pages 29–30 Against Future `.ifram0` Statics
- **Location**: `crates/bao1x-boot-rt/link/bao1x.x:37,161`, `crates/bao1x-boot-rt/link/bao1x_sram.x:22,127`, `crates/bao1x-sv32-vault/link/bao1x_sv32_vault.x:33`, `bins/bao1x-sram-loader/link/bao1x_sram_loader.x:37,166`
- **BoringSSL Reference**: N/A (embedded linker memory-map isolation invariant).
- **Failure Scenario**: Currently `_eifram0 == 0x5000_0000` in `bao1x-httpd` (zero collision today). However, because `IFRAM0` has `LENGTH = 0x0001F000`, if a future crate placed > 116 KiB of statics into `.ifram0`, the linker would silently overlap Page 29 (`0x5001_D000`, Shoup GHASH) and Page 30 (`0x5001_E000`, W5500 SPIM2) without failing the build.
- **Minimal Exact Fix**: Tighten the `.ifram0` assertion in `bao1x.x` / `bao1x_sram.x` / `bao1x_sv32_vault.x` to `ASSERT(_eifram0 <= 0x5001D000, "ERROR: .ifram0 overlaps 0x5001_D000 Shoup GHASH / 0x5001_E000 SPIM2 / 0x5001_F000 UART")`.

### [INFO] `XAUD-SHOUP-I01`: Defense-in-Depth BIO DMA Filter Window Includes Pages 29–30
- **Location**: `crates/bao1x-bio-loader/src/filter.rs:148-150`, `crates/bao1x-p256-bio/src/hal.rs:72-73`, `crates/bao1x-x25519-trng/src/bio_hal.rs:94-95`
- **Observation**: `DmaFilterWindow::SAFE_IFRAM0` whitelists `0x5000_0000..0x5001_EFFF` (Pages 0–30), which includes Page 29 (`0x5001_D000`). Production BIO P-256/X25519 firmware is immutable XIP RRAM using APB FIFOs only (zero DMA to Page 29), so there is no active collision, but narrowing the BIO DMA filter window to `0x5000_0000..0x5000_4FFF` (`DmaFilterShadow::ifram0_subrange`) would also hardware-isolate Page 29 and Page 30 from BIO DMA.

### [INFO] `XAUD-SHOUP-I02`: Minor Dead-Code Hygiene in `ghash.rs`
- **Location**: `crates/bao1x-zkne-sym/src/ghash.rs:811, 920-926`
- **Observation**: `VolatileTableGuard::lock` is `Option<&'a AtomicBool>` but is always `Some(lock)` (`acquire` is the sole constructor); simplifying to `lock: &'a AtomicBool` removes an unreachable branch in `Drop`. In `build_shoup8_table`, the `idx == 1` iteration executes one unused trailing `gf128_xtime(v)` (deterministic and secret-independent, negligible ~10 cycles).

### [INFO] `XAUD-SHOUP-I03`: Optional Consuming `Sha256::finalize(mut self)` in `tls-slim`
- **Location**: `crates/tls-slim/src/sha256.rs:132, 247` and `crates/tls-slim/src/lib.rs:150`
- **Observation**: `TicketKey::from_raw_key` (`lib.rs:150`) and the `msg.len() > 128` branch of `hmac_sha256` (`sha256.rs:247`) call `finalize_clone()` immediately before zeroizing and dropping the hasher. While the cloned `copy` is already unconditionally zeroized by `Sha256::drop`, adding a consuming `finalize(mut self) -> [u8; 32]` (matching `bao1x-zkne-sym/src/sha256.rs:104`) avoids an unnecessary 112-byte stack copy of key-derived hash state.
