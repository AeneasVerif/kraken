# XAUD-04: Cross-Boundary Audit — Asymmetric Math, Curve Edge Cases & Hardware/Software Boundary

**Auditor**: XAUD-04 (Cross-Boundary Crypto Auditor)
**Scope (Read-Only)**:
- `crates/bao1x-p256-bio/src/{lib,rfc6979,engine,hal}.rs`
- `crates/bao1x-p256-bio/asm/p256_4core_c0.S` (cross-checked against `p256_4core_c{1,2,3}.S`, `p256_3core_c{0,1,2}.S`)
- `bins/bao1x-httpd/src/crypto.rs` (cross-checked against `bins/bao1x-httpd/{Cargo.toml,src/main.rs}`)
- `crates/bao1x-x25519-trng/src/{lib,bio_hal,birational,csprng,engine,pke_bench,pool,trng}.rs`

**Trusted Behavioral Reference**: BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`)
**Hardware Errata Baseline**: Baochip-1x `BLEP-001`..`007`, `bio_bdma.sv`, `cdc_blinded.v`, `trng.sv`, `xous-core#1019`, `xous-core#1039`.

---

## Executive Summary

| Severity | Count | Findings |
|---|---:|---|
| **CRITICAL** | 0 | — |
| **HIGH** | 5 | `XAUD-04-01`, `XAUD-04-02`, `XAUD-04-03`, `XAUD-04-04`, `XAUD-04-05` |
| **MEDIUM** | 3 | `XAUD-04-06`, `XAUD-04-07`, `XAUD-04-08` |
| **LOW** | 2 | `XAUD-04-09`, `XAUD-04-10` |

### Verified Sound Areas (No Bugs Found)
- **P-256 curve constants & low-S canonicality** (`crates/bao1x-p256-bio/src/rfc6979.rs:14-41, 308-345`): `P256_N_BE`, `P256_N_LE`, and `P256_HALF_N_LE = floor(n/2)` are exact; `reduce_mod_n_be`, `is_valid_scalar_be`, and `normalize_low_s_be` are constant-time via `subtle` and handle boundary values (`0`, `floor(n/2)`, `floor(n/2)+1`, `n`, `2^256 - 1`) cleanly.
- **P-256 4-core BIO comb odd-adjustment & XYZZ root-merge doubling guard** (`crates/bao1x-p256-bio/asm/p256_4core_c0.S:80-113, 214-235`): Constant-time `k' = (k odd) ? k : n - k` preserves `x([k]G) = x([n-k]G)` while guaranteeing odd `k'`; `Q0 ± Q1 != O` and `Q2 ± Q3 != O` hold algebraically (`0 < |c0 ± c1*2^64| < 2^128 < n`), and `Q01 == Q23` (`ZZ_add == 0`) is handled in constant time via `c0_cmov8` selecting `(X_dbl, ZZ_dbl)`.
- **X25519 u-coordinate reduction & birational map** (`bins/bao1x-httpd/src/crypto.rs:92-111`, `crates/bao1x-x25519-trng/src/birational.rs:75-605`): `reduce_u25519_mod_p_ct` masks bit 255 and performs constant-time conditional subtraction of `p = 2^255 - 19` accurately across `p-1`, `p`, and `2^255 - 1`. `Fe25519` Ref10 radix-2^25.5 arithmetic, `invert()` addition chain (`2^255 - 21`), and `to_bytes()` double-reduction match RFC 7748 / BoringSSL `X25519_public_from_private`.

---

## Detailed Findings

### [HIGH] `XAUD-04-01`: `BLEP-006` Non-Constant-Time Hardware SCE PKE X25519 Used as Default Production Backend & Unsafe `pke_clock_init`

- **Locations**:
  - `bins/bao1x-httpd/Cargo.toml:11` (`default = ["transport-ncm", "pke-x25519"]`)
  - `bins/bao1x-httpd/src/crypto.rs:129-190` (`pke_clock_init`)
  - `bins/bao1x-httpd/src/crypto.rs:396-520` (`MmioPkeBackend` calling `PKE_FN_X25519`)
  - `bins/bao1x-httpd/src/main.rs:170, 464-493`
- **BoringSSL Reference**: `crypto/curve25519/curve25519.cc:2130-2263` (`X25519` executes strictly constant-time Montgomery ladder with `CONSTTIME_SECRET` scalar).
- **Description & Failure Scenario**:
  1. **`BLEP-006` violation in default production build**: As documented in `crates/bao1x-x25519-trng/src/lib.rs:5-6` and `crates/bao1x-x25519-trng/src/pke_bench.rs:3-10`, official Baochip-1x erratum `BLEP-006` disqualifies the SCE PKE block (`0x4002_C000`) for production ECC because PKE modular add/sub/inverse exhibit data-dependent timing. Although `MIMMCR = 0` avoids `BLEP-005` and ephemeral single-use scalars limit multi-trace remote timing attacks, `BLEP-006` still leaks ephemeral scalar bits to local/EM/single-trace side channels and violates the `BLEP-006` compliance invariant.
  2. **Interrupt/ordering hazard in `pke_clock_init()` (`crypto.rs:154-180`)**: Unlike `pke_bench.rs:167-207`, `crypto.rs:129-190` switches `CGU_SEL0 = 0`, powers down PLL1 (`CGU_LPEN |= 0x2`), reloads `CGU_PLLQ`, and re-locks PLL1 **without disabling M-mode interrupts (`csrrci mstatus, 8`)** and **without `fence iorw, iorw`** (using only `compiler_fence`). An interrupt firing during PLL power-down or reordered APB writes can wedge the SoC at boot.
  3. **Future SCERAM wipe hazard**: `pke_sce_prepare()` (`crypto.rs:319-330`) and `finish_x25519()` (`crypto.rs:507-509`) assert `SCE_RESETRAM = 0x5A / 0xA5`, wiping all SCERAM. (Currently `bao1x-zkne-sym` is software/Zkne-only so it is not corrupted today, but any future SCE SHA/AES use would be silently destroyed.)
- **Minimal Fix**:
  - Switch `bins/bao1x-httpd` default feature from `pke-x25519` to constant-time Open-RTL BIO X25519 (`bio-x25519`) or gate `pke-x25519` behind an explicit opt-in non-default feature with a `BLEP-006` warning.
  - In `bins/bao1x-httpd/src/crypto.rs:129-190`, disable M-mode interrupts around the PLL reconfiguration (`csrrci`/`csrs mstatus, 8`) and replace `compiler_fence` with `fence iorw, iorw` + `compiler_fence` matching `pke_bench.rs:122-129, 167-207`.

---

### [HIGH] `XAUD-04-02`: `BioP256SignEngine` Early-Trap Fault Detector Is Dead Code in 4-Core and 3-Core Modes (Permanent Hardware Hang)

- **Locations**:
  - `crates/bao1x-p256-bio/src/hal.rs:408-422` (`MmioBioP256Transport::is_early_trap_fault`)
  - `crates/bao1x-p256-bio/src/hal.rs:562-581` (`BioLoaderAdapter::is_early_trap_fault`)
  - `crates/bao1x-p256-bio/src/engine.rs:685-711` (`BioP256SignEngine::poll_active_hw`)
  - `crates/bao1x-p256-bio/asm/p256_4core_c{1,2,3}.S`, `crates/bao1x-p256-bio/asm/p256_3core_c{1,2}.S`
- **BoringSSL Reference**: `crypto/fipsmodule/ecdsa/ecdsa.cc.inc:254-283` (bounded failure/retry handling; signing must never hang indefinitely on faulted state).
- **Description & Failure Scenario**:
  - In both 4-core (`0x0F`) and 3-core (`0x07`) P-256 BIO kernels, **only Core 0** executes `.word 0x00000000` (setting `SFR_DBG0[12] = 1`). Secondary cores (Cores 1..3) terminate in infinite loops (`.Lc1_done: j .Lc1_done`, `.Lc2_done: j .Lc2_done`, `.Lc3_done: j .Lc3_done`) and **never set `SFR_DBG{1,2,3}[12]`**.
  - However, `is_early_trap_fault()` loops over all set bits in `core_mask` and returns `false` if *any* core has `(SFR_DBG{c} & SFR_DBG_TRAP_BIT) == 0`.
  - Consequently, if Core 0 traps early or finishes with mismatched FIFO levels (e.g., dropped FIFO word or fault injection), `is_op_complete()` returns `false` AND `is_early_trap_fault()` **always returns `false`** because Cores 1..3 are not trapped.
  - Because `BioP256SignEngine::poll_active_hw()` has no poll-count or time-based hang watchdog, the engine wedges permanently in `ActiveHwOp::FullMultiCore` (blocking all subsequent TLS 1.3 `CertificateVerify` signatures) until the caller explicitly cancels the stalled job.
- **Minimal Fix**:
  - Fix `is_early_trap_fault` in both `MmioBioP256Transport` (`hal.rs:408-422`) and `BioLoaderAdapter` (`hal.rs:562-581`):
    1. If any secondary core `c >= 1` in `core_mask` has `SFR_DBG{c}[12] == 1`, return `true` immediately (secondary cores must never trap).
    2. If Core 0 has `SFR_DBG0[12] == 1` and `!self.flevel_matches_exact(expected_levels)`, return `true`.
  - Add a bounded timeout / max-poll watchdog to `ActiveHwOp` in `BioP256SignEngine` (mirroring `PKE_OP_TIMEOUT_MS` in `crypto.rs:737`) so non-trapping inter-core deadlocks also recover via `stop_cores()` + `HardwareFault`.

---

### [HIGH] `XAUD-04-03`: `BioX25519Engine` `pending_ring` Overflow & Slot Orphaning on Cancel + Unbounded Spin-Waits (and `PkeEphemeralX25519` Stale Ring / Leak)

- **Locations**:
  - `crates/bao1x-x25519-trng/src/engine.rs:212-214, 240-241, 387-391, 433-443, 454-486, 508-523`
  - `bins/bao1x-httpd/src/crypto.rs:784-811, 884-899, 926-940`
- **BoringSSL Reference**: N/A (async HW/SW boundary queue & fault-recovery invariants).
- **Description & Failure Scenario**:
  1. **`pending_ring` overflow in `BioX25519Engine` (`bao1x-x25519-trng/src/engine.rs:387-391, 458-476, 513-516`)**: Cancelling a `Queued` job sets its `JobSlot` to `Empty` without removing its `slot_idx` from `pending_ring` or decrementing `pending_len`. `submit_x25519()` checks `alloc_job_slot()` but **never checks `self.pending_len >= QUEUE_CAPACITY`**. If 1 job is running and a peer triggers 16 submit+cancel cycles, `pending_len` exceeds `16` and `enqueue_slot()` overwrites `pending_ring[pending_head]`, permanently orphaning an active queued TLS handshake in `JobSlotState::Queued` forever.
  2. **Leaked slot with live `sk` on `start_x25519_op` error (`bao1x-x25519-trng/src/engine.rs:240-241, 480-482`)**: If `ensure_program_loaded()` or `restart_4cores()` returns `Err`, `?` returns immediately after `slot_idx` was popped from `pending_ring`, leaving `jobs[slot_idx]` stuck in `Queued` with unzeroized `sk` and `active_job_count` permanently incremented.
  3. **Unbounded spin-waits (`bao1x-x25519-trng/src/engine.rs:212-214, 433-435, 441-443`)**: `warm_pool()` and `generate_ephemeral()` spin in `while !self.bio.is_op_complete()` with no timeout or early-trap check, hanging the MCU permanently on a BIO fault.
  4. **Related bugs in `PkeEphemeralX25519` (`bins/bao1x-httpd/src/crypto.rs`)**:
     - `cancel_x25519()` (`crypto.rs:926-940`) does not compact `pending_ring`, allowing stale cancelled entries to fill `pending_len == 24` and cause spurious `QueueFull` DoS (`crypto.rs:884-886`).
     - `drain_active_blocking()` (`crypto.rs:800-805`) on timeout sets `slot.state = Completed(Err(HardwareFault))` even when `slot.state == CancelledRunning`, permanently leaking that slot (compare `reap_or_timeout` at `crypto.rs:747-751`).
- **Minimal Fix**:
  - Port `compact_pending()` from `crates/bao1x-p256-bio/src/engine.rs:506-519` into both `BioX25519Engine` and `PkeEphemeralX25519`, calling it on `Queued` cancel and before `pending_len >= CAP` checks.
  - In `BioX25519Engine`, wrap `start_x25519_op` errors to transition the popped slot to `Completed(Err(e))` (wiping `sk`), and add bounded poll limits to `warm_pool`/`generate_ephemeral` plus a timeout in `tick()`.
  - In `PkeEphemeralX25519::drain_active_blocking` (`crypto.rs:800-805`), check `if slot.state == PkeSlotState::CancelledRunning { slot.clear(); } else { ... }`.

---

### [HIGH] `XAUD-04-04`: `MmioBioP256Transport` Missing `cdc_blinded` / `fdout` Pacing on FIFO Push/Pop & Unverified `clear_fifos_and_events`

- **Locations**:
  - `crates/bao1x-p256-bio/src/hal.rs:243-247` (`clear_fifos_and_events`)
  - `crates/bao1x-p256-bio/src/hal.rs:379-397` (`push_fifo_words`)
  - `crates/bao1x-p256-bio/src/hal.rs:424-439` (`pop_fifo_words`)
  - Cross-reference: `crates/bao1x-x25519-trng/src/bio_hal.rs:218-286`
- **BoringSSL Reference**: N/A (Baochip-1x `bio_bdma.sv:433` & LiteX `cdc_blinded.v:79-97` silicon boundary).
- **Description & Failure Scenario**:
  - As verified against `bio_bdma.sv:433` and `cdc_blinded.v:79-97` in `bao1x-x25519-trng/src/bio_hal.rs:218-286`, consecutive APB accesses to `SFR_TXF{k}` / `SFR_RXF{k}` must be spaced by >= 4 `pclk` cycles so `cdc_blinded` (3-`pclk` blind window) never drops a push/pop pulse, and `SFR_RXF{k}` pops must wait for `SFR_FLEVEL` to decrement so the 1-`pclk` `fdout <= regfifo_rdata` stage latches the next word.
  - `MmioBioP256Transport::pop_fifo_words` (`hal.rs:435-437`) executes tight back-to-back `self.reg_read(off)` with zero CDC pacing and no `SFR_FLEVEL` decrement check — risking dropped pop pulses or duplicated words in signature `(r, s)`.
  - `push_fifo_words` (`hal.rs:389-394`) performs only a single `SFR_FLEVEL` read between `SFR_TXF` writes without `fence_io()`/`cdc_pace()`, risking a dropped word in `k`, `d`, or `z` (causing BIO deadlock).
  - `clear_fifos_and_events` (`hal.rs:243-247`) does not call `ctrl_settle()` or verify `SFR_FLEVEL == 0 && SFR_EVENT_STATUS[23:0] == 0`.
- **Minimal Fix**:
  - Adopt the `cdc_pace()` (2× `SFR_CFGINFO` reads + `fence_io()`), `SFR_FLEVEL` decrement confirmation on pop (with bounded timeout returning `Err(CryptoError::HardwareFault)`), and `SFR_FLEVEL == 0 && SFR_EVENT_STATUS[23:0] == 0` verification loop from `bao1x-x25519-trng/src/bio_hal.rs:218-286` into `MmioBioP256Transport`. (Also make `bio_hal.rs:254-286` return `Result<_, CryptoError>` on timeout rather than silently continuing.)

---

### [HIGH] `XAUD-04-05`: `BLEP-002` / `BIO-02` Missing DMA Filter/Gutter Lockdown & Partial IMEM Verification in `bao1x-x25519-trng`

- **Locations**:
  - `crates/bao1x-x25519-trng/src/bio_hal.rs:290-336` (`MmioBioTransport::init`, `load_4core_program`)
  - `crates/bao1x-x25519-trng/src/engine.rs:260-278` (`BioX25519Engine::ensure_program_loaded`)
  - Cross-reference: `crates/bao1x-p256-bio/src/hal.rs:281-295, 332-338`, `crates/bao1x-p256-bio/src/engine.rs:526-528`
- **BoringSSL Reference**: N/A (Baochip-1x `BLEP-002` / `BLEP-003` / `BIO-02` / `PRO-08-04` / `PRO-09-7` hardware boundary).
- **Description & Failure Scenario**:
  1. **Unprogrammed DMA filter windows & gutters**: `MmioBioTransport::init` (`bio_hal.rs:290-302`) sets `SFR_CONFIG = SFR_CONFIG_SAFE_ISOCHRONOUS` (enabling DMA filters per `BLEP-002`) but **never programs** the write-only `SFR_MEM_GUTTER_WO`, `SFR_PERI_GUTTER_WO`, or `SFR_FILTER_BASE/BOUNDS_{0..3}_WO` registers (unlike `MmioBioP256Transport::init` at `bao1x-p256-bio/src/hal.rs:285-294`). When `bao1x-httpd` is built with `--features bio-x25519`, `BioController::init()` is not called before `MmioBioTransport::init()`, leaving BIO DMA filter ranges and gutters at hardware reset defaults (`0x0000_0000`).
  2. **Incomplete IMEM readback & stale cache**: `load_4core_program` (`bio_hal.rs:322-332`) only verifies word `0` and `last_word_idx` (missing corruption in middle words), and `ensure_program_loaded` (`engine.rs:260-278`) does not set `self.loaded = LoadedProgram::None` before `load_4core_program()`, so a mid-load `HardwareFault` leaves `self.loaded` claiming the previous (now overwritten) program is still valid!
- **Minimal Fix**:
  - Program `SFR_MEM_GUTTER_WO`, `SFR_PERI_GUTTER_WO`, and `SFR_FILTER_BASE/BOUNDS_{0..3}_WO` (write-only, never read back per `BLEP-003`) in `MmioBioTransport::init()`, matching `bao1x-p256-bio/src/hal.rs:285-295`.
  - Verify every IMEM word in `load_4core_program()` (ending with a read of word `0` to preserve `dabao-sdk/bio.c:652` single-port SRAM latch), and set `self.loaded = LoadedProgram::None` before `load_4core_program()` in `ensure_program_loaded()`.

---

### [MEDIUM] `XAUD-04-06`: Fallback Hardware TRNG `try_trng_raw_buf_16w` Races with `lfsr129` (`TRNG_AR = 0x5A` with `POSTPROC_OPT = 0`)

- **Locations**:
  - `bins/bao1x-httpd/src/crypto.rs:1092-1163` (`try_trng_raw_buf_16w`, specifically line `1118` and `1125`)
  - `bins/bao1x-httpd/src/crypto.rs:1042-1088` (`try_trng_fifo5_16w` missing `fence iorw, iorw`)
  - Cross-reference: `crates/bao1x-x25519-trng/src/trng.rs:171-196`
- **BoringSSL Reference**: `crypto/fipsmodule/rand/ctrdrbg.cc.inc` (fail-closed hardware entropy collection must use a valid hardware polling protocol).
- **Description & Failure Scenario**:
  - As verified against `trng.sv:280`, `lfsr129.v:84,114`, and `data_buf.v:64,100` in `bao1x-x25519-trng/src/trng.rs:171-177`: in raw `SFR_BUF` mode (`POSTPROC_OPT = 0`), writing `TRNG_AR = 0x5A` (`rngcore_en = 1`) causes `lfsr129` to assert `post_read_lfsr`, immediately clearing `buf_ready` before the CPU can read `SFR_BUF`.
  - `bins/bao1x-httpd/src/crypto.rs:1118, 1125` writes `TRNG_PP = 0x0002` (`POSTPROC_OPT = 0`) AND `TRNG_AR = 0x5A`, recreating this exact race. If `try_trng_fifo5_16w()` ever fails, the fallback `try_trng_raw_buf_16w()` will time out on `TRNG_SR & (1 << 28)` and cause `collect_trng_seed_512()` to fail closed and reboot-loop.
  - Additionally, both `try_trng_fifo5_16w()` and `try_trng_raw_buf_16w()` omit RV32 `fence iorw, iorw` (only using `compiler_fence`).
- **Minimal Fix**:
  - Remove `write_volatile(TRNG_AR as *mut u32, 0x5A)` at `bins/bao1x-httpd/src/crypto.rs:1125` (keeping `TRNG_AR = 0xA5` as in `SceTrng::init_and_start`), and add `fence iorw, iorw` after MMIO writes in both TRNG functions.

---

### [MEDIUM] `XAUD-04-07`: Secret Zeroization Gaps (`Copy` Enum By-Value Wipe Bugs, Early `?` Returns, SHA-256 `blk`, BIO IMEM Stack Residue)

- **Locations**:
  - `crates/bao1x-x25519-trng/src/engine.rs:72-74` (`JobSlot::clear_all`: `Ok(mut ss)` copies `Copy` enum payload!)
  - `crates/bao1x-x25519-trng/src/engine.rs:540-542` (`BioX25519Engine::drop`: `Ed25519Refill { mut sk, .. }` copies `Copy` enum payload!)
  - `crates/bao1x-x25519-trng/src/engine.rs:283, 297-309` (unzeroized stack `sk` copies / `?` early return)
  - `crates/bao1x-x25519-trng/src/csprng.rs:160-164, 218-219, 253-270` (`sha256` `blk` buffer holding `self.key || raw_words` never wiped; `reseed`/`fill_random` `?` early return)
  - `bins/bao1x-httpd/src/crypto.rs:674-679, 871-876, 976-981, 1166-1179` (`warm_pool`/`generate_ephemeral` `?` skips `wipe_32(&mut sk)`; `collect_trng_seed_512`/`condition_words_512` leave raw TRNG words & hashes on stack)
  - `crates/bao1x-p256-bio/asm/p256_4core_c{0,2,3}.S` & `crates/bao1x-p256-bio/src/engine.rs:222-233` (BIO IMEM stack SRAM retains `d`, `k`, `k^-1`, `d*k^-1` after `stop_cores()` / `Drop`)
- **BoringSSL Reference**: `crypto/mem.cc` (`OPENSSL_cleanse` on all key/DRBG/hash buffers on every exit path).
- **Description & Failure Scenario**:
  - **Silent no-op zeroization on `Copy` enums**: In `bao1x-x25519-trng/src/engine.rs:72-74`:
    ```rust
    if let JobSlotState::Completed(Ok(mut ss)) = self.state {
        zeroize_volatile(&mut ss);
    }
    ```
    Because `JobSlotState` derives `Copy`, `mut ss` binds a **stack copy** of the 32-byte X25519 shared secret and wipes only that stack copy, leaving `self.state`'s 32-byte payload intact in SRAM! The exact same bug occurs in `BioX25519Engine::drop` at `engine.rs:540-542` (`if let HwActiveOp::Ed25519Refill { mut sk, .. } = self.hw_op`), leaving the ephemeral private key `sk` unzeroized in `self.hw_op`.
  - **SHA-256 CSPRNG conditioning buffer**: `csprng.rs:160-164` copies `self.key || raw_words[0..8]` into `let mut blk = [0u8; 64]` and never wipes `blk` (unlike `last` on line 183).
  - **Early `?` leaks**: `crypto.rs:677, 874` and `bao1x-x25519-trng/src/engine.rs:301-302` return via `?` without wiping local `sk`.
  - **BIO IMEM stack residue**: After signing completes or `BioP256SignEngine` is dropped, Core 2's stack (`320..351(sp)` = `d`, `0..63(sp)` = `k^-1`, `d*k^-1`) and Core 0/3's stack (`k`) remain in plaintext in BIO IMEM SRAM (`0x5012_5E80..0x5012_8FFF`).
- **Minimal Fix**:
  - Change `Ok(mut ss)` -> `Ok(ref mut ss)` (`engine.rs:72`) and `Ed25519Refill { mut sk, .. }` -> `Ed25519Refill { ref mut sk, .. }` (`engine.rs:540`).
  - Zeroize `blk` in `csprng.rs:163`, `raw_words` on error in `reseed()`, and `block0`/`next_key` on error in `fill_random()`.
  - Wipe `sk` before returning on error in `crypto.rs:677, 874` and `engine.rs:283, 301-302`, and wipe `words`/`raw`/`h1`/`h2` in `collect_trng_seed_512`/`condition_words_512`.
  - Wipe the top 384 bytes (stack region) of BIO IMEM0..3 in `BioP256SignEngine::drop` (or in `MmioBioP256Transport::stop_cores` after halting cores).

---

### [MEDIUM] `XAUD-04-08`: Optimizer-Elidable `is_all_zero_ct` Check on X25519 Shared Secret

- **Locations**:
  - `bins/bao1x-httpd/src/crypto.rs:74-80`
  - `crates/bao1x-x25519-trng/src/birational.rs:42-51`
- **BoringSSL Reference**: `crypto/curve25519/curve25519.cc:2261-2262` (`CRYPTO_memcmp(kZeros, out_shared_key, 32)` using `value_barrier_u8` in `crypto/internal.h` / `crypto/mem.cc`).
- **Description & Failure Scenario**:
  - `bins/bao1x-httpd/src/crypto.rs:74-80` implements `is_all_zero_ct` as an `#[inline]` loop `for &b in buf { acc |= b; } acc == 0` with no optimization barrier. Under `bao1x-httpd`'s release profile (`opt-level = "z"`, `lto = true`), LLVM is permitted to short-circuit the loop as soon as a non-zero byte is encountered, leaking the index of the first non-zero byte of the X25519 shared secret via timing.
  - `birational.rs:42-51` adds `#[inline(never)]` and `compiler_fence(Ordering::SeqCst)` after the loop, but `compiler_fence` only orders memory operations and does not prevent LLVM from transforming pure register accumulation into an early exit before the fence.
- **Minimal Fix**:
  - Use `subtle::ConstantTimeEq` (`buf.ct_eq(&[0u8; 32]).into()`) or accumulate via `core::hint::black_box(acc) == 0` with `core::hint::black_box(b)` inside the loop (or `read_volatile` on each byte).

---

### [LOW] `XAUD-04-09`: Silent Hedging Degradation on Software Fallback (`BioOrSwP256Engine` & `bio-x25519` Build) and Unreseeded `HedgeDrbg`

- **Locations**:
  - `crates/bao1x-p256-bio/src/engine.rs:1016-1027` (`BioOrSwP256Engine::try_bio_hedged_or_fallback`)
  - `bins/bao1x-httpd/src/main.rs:559-568` (`construct_p256_signer` under `feature = "bio-x25519"`)
  - `crates/bao1x-p256-bio/src/engine.rs:242-251, 303-308` (`HedgeDrbg` never reseeded in `bao1x-httpd`)
- **BoringSSL Reference**: `crypto/fipsmodule/ecdsa/ecdsa.cc.inc:240-265` (BoringSSL always mixes fresh CSPRNG entropy with `SHA512(priv_key || digest)` on every signature, never degrading to pure deterministic nonces).
- **Description & Failure Scenario**:
  - `try_bio_hedged_or_fallback` and `bao1x-httpd`'s `bio-x25519` configuration silently ignore `hedge_seed` when constructing `SwP256Signer`, degrading from RFC 6979 §3.6 hedged nonces to pure deterministic RFC 6979 (removing fault-injection defense-in-depth).
  - Additionally, `HedgeDrbg` in `bao1x-httpd` is seeded once at boot and `reseed_hedge()` is never called at runtime (only in unit tests). While `HedgeDrbg` ratchets its key per signature (backtracking-resistant), periodic reseeding from the TRNG/CSPRNG provides post-compromise recovery.
- **Minimal Fix**:
  - Add hedged RFC 6979 §3.6 support to `SwP256Signer` (or pass `hedge_seed` into it) so software fallback preserves hedging parity with `BioP256SignEngine::new_hedged`.
  - Periodically call `reseed_hedge()` in `bao1x-httpd`'s main loop using fresh entropy from the CSPRNG/TRNG.

---

### [LOW] `XAUD-04-10`: Minor Robustness & Parity Gaps (`Rfc6979Drbg::next_k` Unbounded Loop, `bio_mut` Stale Cache, `ChaCha20Csprng` Large-Buffer Reseed)

- **Locations**:
  - `crates/bao1x-p256-bio/src/rfc6979.rs:445-459` (`Rfc6979Drbg::next_k` unbounded `loop`)
  - `crates/bao1x-x25519-trng/src/engine.rs:193-195` (`BioX25519Engine::bio_mut` does not clear `self.loaded`)
  - `crates/bao1x-x25519-trng/src/csprng.rs:257-277` (`fill_random` comment claims 64 KiB mid-call rekeying, but only rekeys on 32-bit counter wrap at 256 GiB)
- **BoringSSL Reference**: `crypto/fipsmodule/ecdsa/ecdsa.cc.inc:258-283` (`kMaxIterations = 32` cap on scalar rejection sampling).
- **Minimal Fix**:
  - In `BioX25519Engine::bio_mut()`, set `self.loaded = LoadedProgram::None` (matching `bao1x-p256-bio/src/engine.rs:381`).
  - In `ChaCha20Csprng::fill_random()`, chunk requests > `RESEED_INTERVAL_BYTES` to enforce the 64 KiB reseed interval per call.
  - Consider adding a checked `try_next_k(&mut self, max_iters: u32) -> Option<[u8; 32]>` (e.g. `max_iters = 32`) for fault-hardened callers.
