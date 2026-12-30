# XAUD-01-03-04-R2: Wave-2 Re-Audit — Cross-Boundary Key Lifecycle, AEAD/DRBG & Asymmetric/HW Crypto

**Auditor**: XAUD-01-03-04-R2 (Wave-2 Cross-Boundary Crypto Re-Auditor)
**Scope (Strictly Read-Only)**:
- `crates/bao1x-zkne-sym/src/{lib,aes128,gcm,ghash,sha256}.rs` (post-`CLEAN-R2-CRYPTO`)
- `crates/bao1x-p256-bio/src/{lib,blobs,engine,hal,rfc6979}.rs` (post-`CLEAN-R2-CRYPTO`) + `crates/bao1x-bio-loader/src/regs.rs`
- `crates/bao1x-x25519-trng/src/{engine,bio_hal,birational,csprng,trng,pool,pke_bench}.rs`
- `bins/bao1x-httpd/src/{crypto,key_persist,main}.rs`
- Cross-boundary verification: `crates/tls-slim/src/{lib,handshake}.rs`, `crates/bao-server/src/{lib,config,conn}.rs`, `crates/bao1x-acme-net/src/tls_provider.rs`, `crates/bao1x-rram-vault/src/signer.rs`

**Trusted Behavioral Reference**: BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`), RFC 8446, RFC 7748, RFC 6979, NIST SP 800-38D, NIST SP 800-90Ar1, Baochip-1x `BLEP-001`..`007` & RTL (`bio_bdma.sv`, `cdc_blinded.v`, `trng.sv`, `lfsr129.v`).

**Accepted Architectural Choice**: User explicitly approved SCE PKE (`MIMMCR=0`) for single-use ephemeral X25519 while keeping long-term P-256 on 4-core Open-RTL BIO (`XAUD-04-01` PKE backend choice accepted; `pke_clock_init()` fence/IRQ safety audited below).

---

## Convergence Verdict

**STATUS: NOT CONVERGED** — **0 CRITICAL / 1 HIGH / 3 MEDIUM** remaining/new findings (+ 3 LOW, 1 INFO).

| Severity | Count | Finding IDs |
|---|---:|---|
| **CRITICAL** | 0 | — |
| **HIGH** | 1 | `XAUD-R2-01` (partial `XAUD-01-H02` heap zeroization gap on warm reboot) |
| **MEDIUM** | 3 | `XAUD-R2-02` (`pke_clock_init` missing `fence iorw, iorw` & MIE mask), `XAUD-R2-03` (unfixed `XAUD-04-06` fallback TRNG `lfsr129` race + missing `mmio_fence`), `XAUD-R2-04` (new `BioX25519Engine::poll_x25519` cross-job error misattribution & slot/secret leak) |
| **LOW** | 3 | `XAUD-R2-L01`, `XAUD-R2-L02`, `XAUD-R2-L03` |
| **INFO** | 1 | `XAUD-R2-I01` |

### `CLEAN-R2-CRYPTO` Refactoring Verification
- **`crates/bao1x-zkne-sym`**: Unified `Aes128Key::ctr_xor_raw` (`aes128.rs:112-183`), `gcm.rs` `compute_tag`/`verify_tag`/`ct_eq_16`, `ghash.rs`, and `sha256.rs` are **CLEAN** — zero alignment UB, proper Stacked/Tree Borrows provenance (`src == dst` from single `as_mut_ptr()`), strict verify-before-decrypt, constant-time tags/S-box/Karatsuba `bmul32`, and full key/temp zeroization.
- **`crates/bao1x-p256-bio`**: Refactored `blobs.rs`, `engine.rs` (`ActiveJob`/`HwStage`/`SecretScalar32`/`halt_and_scrub_full`/`scrub_loaded_stack_tails`), `hal.rs` (backed by `bao1x_bio_loader::MmioBioBus` enforcing `BLEP-002`/`BLEP-003` + `fence iorw, iorw` + `cdc_pace()` + `SFR_FLEVEL` decrement confirmation), and `rfc6979.rs` are **CLEAN** for production 4-core BIO P-256 signing!

---

## Wave-1 Finding Disposition Matrix

### XAUD-01 (Key Lifecycle & Zeroization)
| Wave-1 ID | Severity | Status | Verification Evidence |
|---|---|---|---|
| `XAUD-01-H01` | HIGH | **RESOLVED** | `allow_psk_ke` removed from `tls-slim` (PFS-only `psk_dhe_ke`); `BaoServerConfig` defaults `false`, redacts `Debug`, zeroes on `Drop`; `TicketKey` is non-`Copy` with `Drop` zeroization & borrowed `&'a TicketKey` in `ServerConfig`; `BaoWebServer` auto-rotates dual keys every 1 h or `MAX_TICKETS_PER_KEY` (`1<<20`) with per-ticket HMAC-SHA256 subkeys (`tls-slim/src/handshake.rs:1832-1838`, `bao-server/src/lib.rs:260-298, 657-675, 2828-2838`). |
| `XAUD-01-H02` | HIGH | **PARTIAL → `XAUD-R2-01` (HIGH)** | `scrub_crypto_state_for_reboot()` wipes inline `.bss` statics, halts/scrubs 16 KiB BIO SRAM, and clears SCERAM; `key_persist` & `main.rs` use `Zeroizing` and `drop(sym)`. **HOWEVER**, `wipe_slot(&mut SERVER_STORAGE)` never calls `drop_in_place`, leaving all heap-allocated `EstablishedConn` traffic keys (up to 128), `Box<HandshakeSlot>` secrets (up to 32), `RecordScratch`, and HTTP plaintext in `ALLOC` SRAM intact across warm reboot! |
| `XAUD-01-M01` | MEDIUM | **RESOLVED** | `PkeEphemeralX25519` wipes `PoolRefill.sk` in place before `Idle` (`crypto.rs:769-774, 809-816`), wipes cancelled `ss` (`823-827`), handles `CancelledRunning` in `drain_active_blocking` (`861-865`), and wipes `sk` on `Err` in `warm_pool` (`694`) and `generate_ephemeral` (`934`). |
| `XAUD-01-M02` | MEDIUM | **RESOLVED** | `early_secret` wiped at `handshake.rs:1161`, `server_hs_secret` at `1304`, direct write without `Copy` tuple at `901-902`, `transcript.zeroize()` in `clear_secrets*` (`1764, 1780`), `scratch.buf` zeroized on all `tls-slim` & `bao-server:1587` exits, `EstablishedState::drop` & `TxStream::drop` zeroize `rx_http` / `Dynamic` (`conn.rs:241, 252-258, 330-335`). |
| `XAUD-01-M03` | MEDIUM | **RESOLVED** | `BioP256SignEngine::drop` (`engine.rs:161`), active `cancel_sign` (`827`), and all fault paths call `halt_and_scrub_full()` (full 4×4 KiB BIO SRAM scrub + cache invalidation); normal completion calls `scrub_loaded_stack_tails()` (`567, 667`). |
| `XAUD-01-L01` | LOW | **RESOLVED** | `collect_trng_seed_512`, `try_trng_fifo5_16w`, `try_trng_raw_buf_16w`, and `condition_words_512` all zeroize `words`/`raw`/`h1`/`h2` on success & failure (`crypto.rs:1050, 1055, 1162, 1238, 1255-1260`). |
| `XAUD-01-L02` | LOW | **RESOLVED** | `key_persist.rs` adds `compiler_fence(SeqCst)` in `wipe_bytes` (`36`), wraps `raw` & `sk` in `Zeroizing` (`44, 65, 80`), and uses `subtle::ConstantTimeEq` for SHA-256 verification (`76`). |
| `XAUD-01-L03` | LOW | **RESOLVED (minor `XAUD-R2-L01`)** | `periodic_trng_reseed()` runs every 10 min (`main.rs:164, 1073-1110, 1181-1184, 1310-1313`), quiescing PKE and reseeding `sym`, `x25519`, and `p256` (`ACME_SYM_STORAGE` omitted — `XAUD-R2-L01`). |
| `XAUD-01-L04` | LOW | **RESOLVED** | `maybe_send_close_notify` immediately drops `EstablishedState` (`bao-server/src/lib.rs:1971, 2012`); `abort_handshake_error` gates alerts on `tls_err.alert_to_send()` (`1339`). |

### XAUD-03 (Symmetric AEAD, Nonce/Seq & DRBG)
| Wave-1 ID | Severity | Status | Verification Evidence |
|---|---|---|---|
| `XAUD-03-01` | HIGH | **RESOLVED** | `MAX_AES_GCM_RECORDS_PER_KEY = 1 << 23` and `KEY_UPDATE_SOFT_LIMIT = (1 << 23) - 1024` enforced in `tls-slim/src/lib.rs:39-41, 363-365, 445-447, 754-762`; `BaoWebServer::maybe_proactive_key_update` wired on all TX paths (`bao-server/src/lib.rs:1856, 2447, 2552, 2615-2660`). |
| `XAUD-03-02` | HIGH | **RESOLVED** | Auto dual-key ticket rotation (1 h / `MAX_TICKETS_PER_KEY = 1 << 20`) + per-ticket HMAC-SHA256 subkeys + `TicketKey` by-ref & `Drop` zeroization (`bao-server/src/lib.rs:657-675, 1227, 1283`, `tls-slim/src/handshake.rs:1832-1838`). |
| `XAUD-03-03` | MEDIUM | **MOSTLY RESOLVED → `XAUD-R2-L01` (LOW)** | Periodic 10 min TRNG reseed wired in `main.rs`; however `Aes128CtrDrbg::fill_bytes` (`bao1x-zkne-sym/src/lib.rs:212-215`) still omits `if self.needs_reseed() { return Err(...); }` and `ACME_SYM_STORAGE` is not reseeded (`XAUD-R2-L01`). |
| `XAUD-03-04` | MEDIUM | **RESOLVED** | `encrypt_key_update` error calls `abort_established_with_alert` (`bao-server/src/lib.rs:1603-1630`); `MAX_PEER_KEY_UPDATES = 32` reset on non-empty `AppData` (`tls-slim/src/lib.rs:29, 525`). |
| `XAUD-03-05` | LOW | **RESOLVED** | Both `EstablishedConn::decrypt_record_inner` (`tls-slim/src/lib.rs:442-444`) and `HandshakeSlot::decrypt_and_handle_hs_record_in_scratch` (`handshake.rs:1365-1370`) reject `rec_len < 16` with `BadRecordMac` and run AEAD-first on `rec_len == 16`. |
| `XAUD-03-06` | LOW | **RESOLVED** | All four stack/scratch zeroization sites fixed (`crypto.rs:1050-1260`, `handshake.rs:861, 892, 1493, 1564, 1780`, `tls_provider.rs:196`, `bao-server/src/lib.rs:1587`). |

### XAUD-04 (Asymmetric Math & HW/SW Boundary)
| Wave-1 ID | Severity | Status | Verification Evidence |
|---|---|---|---|
| `XAUD-04-01` | HIGH | **PKE ACCEPTED / `pke_clock_init` UNFIXED → `XAUD-R2-02` (MEDIUM)** | Ephemeral X25519 on SCE PKE (`MIMMCR=0`) explicitly accepted by user; **however**, `pke_clock_init()` (`crypto.rs:159-189`) still omits `mmio_fence()` (`fence iorw, iorw`) across the PLL1 power-down/re-lock sequence and omits MIE interrupt masking (`XAUD-R2-02`). |
| `XAUD-04-02` | HIGH | **RESOLVED** | `is_early_trap_fault` fixed for secondary cores 1..3 + CDC-paced Core 0 mismatch (`bao1x-p256-bio/src/hal.rs:405-429, 659-678`); bounded `BIO_OP_MAX_POLLS = 2_000_000` watchdog added (`engine.rs:38, 624-637`). |
| `XAUD-04-03` | HIGH | **FIXED, NEW REGRESSION → `XAUD-R2-04` (MEDIUM)** | `compact_pending()`, `start_x25519_op` error cleanup, bounded spin/tick watchdogs, and `CancelledRunning` recovery all fixed in both `BioX25519Engine` and `PkeEphemeralX25519`. **HOWEVER**, `BioX25519Engine::poll_x25519` (`engine.rs:707-726`) introduced a new cross-job fault misattribution & slot/secret leak (`XAUD-R2-04`). |
| `XAUD-04-04` | HIGH | **RESOLVED (minor `XAUD-R2-L02`)** | `MmioBioP256Transport` and `BioLoaderAdapter` now use `cdc_pace()`, verified `clear_fifos_and_events()`, and `SFR_FLEVEL` decrement confirmation on pop (`hal.rs:204-234, 375-398, 431-468, 633-714`). `bao1x-x25519-trng/src/bio_hal.rs` push/pop timeout return remains `LOW` (`XAUD-R2-L02`). |
| `XAUD-04-05` | HIGH | **RESOLVED** | `MmioBioTransport::init()` programs all 10 write-only DMA filter/gutter SFRs (`bio_hal.rs:328-338`); `load_4core_program()` verifies all IMEM words + trailing word-0 read (`367-378`); `ensure_program_loaded()` clears `self.loaded` before load (`engine.rs:349`). |
| `XAUD-04-06` | MEDIUM | **UNFIXED → `XAUD-R2-03` (MEDIUM)** | `bins/bao1x-httpd/src/crypto.rs:1196-1204` still writes `TRNG_AR = 0x5A` with `TRNG_PP = 0x0002` (`lfsr129` race), and `try_trng_fifo5_16w()` (`1118-1157`) still lacks `mmio_fence()`. |
| `XAUD-04-07` | MEDIUM | **RESOLVED** | All `Copy` enum by-value wipe bugs (`ref mut ss` / `ref mut sk`), CSPRNG `blk` / early-`?` leaks, `crypto.rs` leaks, and BIO P-256 IMEM stack residue are fixed. |
| `XAUD-04-08` | MEDIUM | **RESOLVED** | Both `crypto.rs:76-78` and `birational.rs:45-47` now use `subtle::ConstantTimeEq` (`ct_eq(&[0u8; 32])`). |
| `XAUD-04-09` | LOW | **PARTIAL → `XAUD-R2-L03` (LOW)** | Periodic `p256.reseed_hedge()` wired (`main.rs:1095`); `SwP256Signer` fallback still omits RFC 6979 §3.6 hedging. |
| `XAUD-04-10` | LOW | **MOSTLY RESOLVED → `XAUD-R2-I01` (INFO)** | `BioX25519Engine::bio_mut()` clears `self.loaded` (`engine.rs:213`); `ChaCha20Csprng::fill_random()` enforces 64 KiB mid-call chunking (`csprng.rs:249-268`); `Rfc6979Drbg::next_k()` remains an unbounded `loop`. |

---

## Remaining & Newly Identified Findings

### [HIGH] `XAUD-R2-01`: `scrub_crypto_state_for_reboot()` Leaves All Heap-Allocated TLS 1.3 Traffic Keys, Handshake Secrets, and HTTP Plaintext Unscrubbed in `ALLOC` SRAM Across Warm Reboot

- **Locations**:
  - `bins/bao1x-httpd/src/main.rs:220-240, 271-279` (`scrub_crypto_state_for_reboot`, line `234`: `wipe_slot(core::ptr::addr_of_mut!(SERVER_STORAGE))`)
  - `bins/bao1x-httpd/src/main.rs:838-841, 1135-1139, 1231-1235` (`SERVER_STORAGE` initialized via `MaybeUninit::write` and never dropped prior to `soft_reboot_to_boot1`)
  - `crates/bao-server/src/lib.rs:98-113, 2828-2838` (`BaoWebServer` stores `https_slots`, `handshakes`, `record_scratch`, `http_scratch`, `io_scratch`, `demux_*_buf` on the `CappedSlabArena` heap)
- **BoringSSL Reference**: `crypto/mem.cc:247-262, 307-316` (`OPENSSL_free` / `OPENSSL_cleanse` cleanses all heap-allocated cryptographic material before release/shutdown).
- **Concrete Failure Scenario**:
  `scrub_crypto_state_for_reboot()` zeroes only the inline `MaybeUninit<BaoWebServer>` struct in `.bss` via `wipe_slot` — zeroing `ticket_key`/`prev_ticket_key` and the `Vec`/`Box` pointers — without ever invoking `BaoWebServer::drop`. Because `BaoWebServer` owns heap-allocated `Vec<HttpsSlotState>` (up to 128 active `EstablishedConn` structs holding 6 traffic key/IV/secret arrays each, plus `rx_http` and `TxStream::Dynamic` decrypted HTTP plaintext), `Vec<HandshakeEntry>` (up to 32 `Box<HandshakeSlot>` structs holding `server_sk`, `shared_secret`, `client_hs_secret`, `master_secret`, `client_app_secret`, `server_app_secret`), `Box<RecordScratch>`, `http_scratch`, and `io_scratch` inside `ALLOC` (`CappedSlabArena` SRAM), **none of their `Drop` zeroizers execute before `SFR_RCURST0 = 0x55AA`**. Every active TLS 1.3 session key, in-flight handshake secret, and buffered HTTP plaintext survives warm reset into `boot1`. (Under `acme-staging`/`acme-prod`, `ACME_RUNNER_STORAGE`'s heap-allocated `rustls` TLS state is similarly skipped.) Additionally, line `272` writes `SCE_RESETRAM = 0xA5` without first writing `SCE_RESETRAM = 0x5A` + waiting for `SCE_BUSY_RAMCLR` to halt any stalled/in-flight PKE op.
- **Minimal Exact Fix**:
  1. Add `static SERVER_INITIALIZED: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);` (and `ACME_RUNNER_INITIALIZED` under ACME features), setting it to `true` immediately after `(*slot).write(...)` in `init_server` (`main.rs:840`) / `init_acme_stack` (`main.rs:974`).
  2. At the top of `scrub_crypto_state_for_reboot()` (`main.rs:231`), before `wipe_slot`:
     ```rust
     if SERVER_INITIALIZED.swap(false, core::sync::atomic::Ordering::SeqCst) {
         core::ptr::drop_in_place((*core::ptr::addr_of_mut!(SERVER_STORAGE)).as_mut_ptr());
     }
     #[cfg(any(feature = "acme-staging", feature = "acme-prod"))]
     {
         bao1x_acme_net::clear_sym_crypto();
         if ACME_RUNNER_INITIALIZED.swap(false, core::sync::atomic::Ordering::SeqCst) {
             core::ptr::drop_in_place((*core::ptr::addr_of_mut!(ACME_RUNNER_STORAGE)).as_mut_ptr());
         }
     }
     ```
  3. At `main.rs:272`, issue `SCE_RESETRAM = 0x5A` + `fence iorw, iorw` + bounded `SCE_BUSY_RAMCLR` wait before `SCE_RESETRAM = 0xA5` + `fence iorw, iorw` + bounded `SCE_BUSY_RAMCLR` wait.

---

### [MEDIUM] `XAUD-R2-02`: `pke_clock_init()` Still Missing `fence iorw, iorw` Across PLL1 Reconfiguration and M-Mode Interrupt Masking

- **Locations**:
  - `bins/bao1x-httpd/src/crypto.rs:134-195` (`pke_clock_init`, specifically lines `159-190` using `compiler_fence` instead of `mmio_fence()`, and omitting `csrrci`/`csrs mstatus, 8`)
  - Reference implementation in repo: `crates/bao1x-x25519-trng/src/pke_bench.rs:138-218`
- **BoringSSL / Hardware Reference**: `dabao-sdk/src/bao1x/hardware_pke/pke.c:104-164`; RV32I MMIO ordering (`fence iorw, iorw`).
- **Concrete Failure Scenario**:
  `pke_clock_init()` switches `CGU_SEL0 = 0`, powers down PLL1 (`CGU_LPEN |= 0x2`), reprograms `CGU_PLLQ`, re-enables PLL1, waits for VCO lock, re-selects `CGU_SEL0 = 1`, and clears `CGU_SEC[12]` with only `compiler_fence(Ordering::SeqCst)` — `mmio_fence()` was added only to the final two writes (`CGU_FDPKE` and `CGU_SET` at lines `191, 193`). Reordered/buffered APB writes across the PLL power-down transitions or an M-mode interrupt firing while PLL1 is powered down can wedge the SoC.
- **Minimal Exact Fix**:
  In `bins/bao1x-httpd/src/crypto.rs:148-194`:
  1. Replace every `compiler_fence(Ordering::SeqCst)` at lines `162, 168, 173, 178, 183, 189` with `mmio_fence()`.
  2. Disable and restore `mstatus.MIE` around the `if q != nq { ... }` PLL1 reconfiguration using `csrrci {0}, mstatus, 8` and `csrs mstatus, {0}` (matching `crates/bao1x-x25519-trng/src/pke_bench.rs:167-207`).
  3. In `spin()` (`crypto.rs:149-154`), use `read_volatile(&i)` for the increment and follow the loop with `mmio_fence()`.

---

### [MEDIUM] `XAUD-R2-03`: Unfixed Fallback Hardware TRNG `try_trng_raw_buf_16w()` Race with `lfsr129` & Missing `mmio_fence()` in `try_trng_fifo5_16w()`

- **Locations**:
  - `bins/bao1x-httpd/src/crypto.rs:1196-1204` (`try_trng_raw_buf_16w`: writes `TRNG_PP = 0x0002` AND `TRNG_AR = 0x5A`)
  - `bins/bao1x-httpd/src/crypto.rs:1118-1157` (`try_trng_fifo5_16w`: uses only `compiler_fence`, zero `mmio_fence()`)
  - Reference implementation in repo: `crates/bao1x-x25519-trng/src/trng.rs:171-196`
- **BoringSSL / Hardware Reference**: Baochip-1x RTL `trng.sv:280`, `lfsr129.v:84,114`, `data_buf.v:64,100`; BoringSSL `crypto/fipsmodule/rand/ctrdrbg.cc.inc`.
- **Concrete Failure Scenario**:
  Identical to Wave-1 `XAUD-04-06` (left unpatched): in raw `SFR_BUF` mode (`TRNG_PP = 0x0002`, `POSTPROC_OPT = 0`), writing `TRNG_AR = 0x5A` (`rngcore_en = 1`) enables `lfsr129`, which asserts `post_read_lfsr` and clears `buf_ready` before CPU reads `SFR_BUF`. If `try_trng_fifo5_16w()` ever fails, the fallback `try_trng_raw_buf_16w()` stalls waiting for `TRNG_SR & (1 << 28)` and returns `None`, causing a fail-closed boot reboot-loop or silently skipping 10-minute `periodic_trng_reseed()`. In addition, `try_trng_fifo5_16w()` omits hardware `fence iorw, iorw` (`mmio_fence()`) after SCE/TRNG MMIO writes.
- **Minimal Exact Fix**:
  1. In `bins/bao1x-httpd/src/crypto.rs:1203`, remove `write_volatile(TRNG_AR as *mut u32, 0x5A);` (keeping `TRNG_AR = 0xA5` written at line `1189`, and change `TRNG_OPT` at line `1197` to `0x0001_0000` matching `trng.rs:64`).
  2. Replace `compiler_fence(Ordering::SeqCst)` with `mmio_fence()` at lines `1125, 1133, 1136, 1157, 1192, 1233`.

---

### [MEDIUM] `XAUD-R2-04`: `BioX25519Engine::poll_x25519()` Misattributes Unrelated Hardware Faults to Healthy `Queued`/`Running` Jobs and Permanently Leaks Slots & Live `sk`/`ss`

- **Locations**:
  - `crates/bao1x-x25519-trng/src/engine.rs:706-731` (`poll_x25519`, specifically lines `707-711, 720-726`)
- **BoringSSL / Parity Reference**: Compare `PkeEphemeralX25519::poll_x25519` (`bins/bao1x-httpd/src/crypto.rs:971-990`) and `BioP256SignEngine::poll_sign` (`crates/bao1x-p256-bio/src/engine.rs:789-804`), which only report errors recorded on the polled job's own slot.
- **Concrete Failure Scenario**:
  Under `--features bio-x25519`, suppose Job A (`slot 0`) or a background `Ed25519Refill` is `Running`, and Job B (`slot 1`) is `Queued`. When the server calls `poll_x25519(job_B)`:
  1. Line `707` executes `let tick_err = self.tick_internal(None).err();`. Job A (or `Ed25519Refill`) hits a timeout/early-trap fault, setting Job A's slot to `Completed(Err(HardwareFault))` and returning `tick_err = Some(HardwareFault)`.
  2. Line `721` hits `JobSlotState::Queued | JobSlotState::Running => if let Some(e) = tick_err { CryptoPoll::Ready(Err(e)) }` — falsely returning a terminal `Err(HardwareFault)` for healthy Job B **without wiping/freeing `self.jobs[slot_idx]` or decrementing `self.active_job_count`**.
  3. `tls-slim` (`handshake.rs:1111-1114`) treats `CryptoPoll::Ready(Err(_))` as terminal and abandons Job B without calling `cancel_x25519(job_B)`.
  4. Job B remains `Queued` (with live `sk`) in `self.jobs` and `self.pending_ring`, subsequently executes on BIO, transitions to `Completed(Ok(ss))`, and **permanently leaks the queue slot, `active_job_count`, and the computed shared secret `ss`** (and 16 such events wedge the queue permanently).
  (Note: if the polled `id` *itself* faulted in `tick_internal`, `abort_active_hw_op` at line `440` or `tick_internal` at line `282` already set its state to `JobSlotState::Completed(Err(e))`, which is properly returned and wiped at lines `715-718`.)
- **Minimal Exact Fix**:
  In `crates/bao1x-x25519-trng/src/engine.rs:706-731`, drop `tick_err` and rely solely on `self.jobs[slot_idx].state`:
  ```rust
  fn poll_x25519(&mut self, id: JobId) -> CryptoPoll<[u8; 32]> {
      let _ = self.tick_internal(None);
      let Some(slot_idx) = self.find_job_slot(id) else {
          return CryptoPoll::Ready(Err(CryptoError::UnknownJob));
      };
      match self.jobs[slot_idx].state {
          JobSlotState::Completed(res) => {
              self.jobs[slot_idx].clear_all();
              self.active_job_count = self.active_job_count.saturating_sub(1);
              CryptoPoll::Ready(res)
          }
          JobSlotState::Queued | JobSlotState::Running => CryptoPoll::Pending,
          JobSlotState::Empty | JobSlotState::CancelledRunning => {
              CryptoPoll::Ready(Err(CryptoError::UnknownJob))
          }
      }
  }
  ```

---

## Remaining LOW / INFO Residuals

### [LOW] `XAUD-R2-L01`: `Aes128CtrDrbg::fill_bytes` Unenforced `MAX_RESEED_COUNT` & `ACME_SYM_STORAGE` Not Reseeded Periodically
- **Locations**: `crates/bao1x-zkne-sym/src/lib.rs:212-215`; `bins/bao1x-httpd/src/main.rs:1073-1110, 1310-1313`
- **BoringSSL Reference**: `crypto/fipsmodule/rand/ctrdrbg.cc.inc:330-332` (`if (drbg->reseed_counter > kMaxReseedCount) return 0;`).
- **Fix**: In `crates/bao1x-zkne-sym/src/lib.rs:212`, check `if self.needs_reseed() { return Err(CryptoError::HardwareFault); }`. Under `acme-staging`/`acme-prod`, also mix 64 fresh bytes derived from `sym` into `ACME_SYM_STORAGE`'s `Aes128CtrDrbg::reseed_512()` inside `periodic_trng_reseed()`.

### [LOW] `XAUD-R2-L02`: `bao1x-x25519-trng` `bio_hal.rs` Silent FIFO Timeout, Secondary-Core Trap Check & BIO IMEM Stack Scrub
- **Locations**: `crates/bao1x-x25519-trng/src/bio_hal.rs:284-316, 411-415, 449-457`
- **Description**: `MmioBioTransport::push_fifo_word` / `pop_fifo_word` still silently continue if `CDC_POLL_LIMIT` expires instead of returning `Result<_, CryptoError>`; `is_early_trap_fault()` checks only `SFR_DBG0` (not secondary cores `SFR_DBG1..3`, though bounded by `HW_OP_TIMEOUT_MS`); and `stop_all()` does not scrub BIO IMEM stack SRAM (ephemeral X25519 keys only; warm reboot in `main.rs:264-268` scrubs all 16 KiB).
- **Fix**: Return `Result<(), CryptoError>` / `Result<([u8; 32], u32), CryptoError>` from FIFO push/pop on `CDC_POLL_LIMIT` expiry, check `SFR_DBG1..3` in `is_early_trap_fault()`, and optionally add `scrub_bio_full_sram()` on `BioX25519Engine::drop`.

### [LOW] `XAUD-R2-L03`: Software P-256 Fallback (`SwP256Signer`) Still Omits RFC 6979 §3.6 Hedging
- **Locations**: `crates/bao1x-p256-bio/src/engine.rs:877-907`; `bins/bao1x-httpd/src/main.rs:644-652`
- **BoringSSL Reference**: `crypto/fipsmodule/ecdsa/ecdsa.cc.inc:240-265` (always mixes fresh CSPRNG entropy into nonce derivation).
- **Description**: Default production builds use 4-core BIO P-256 with active `HedgeDrbg` + 10-minute TRNG reseed, but `BioOrSwP256Engine::try_bio_hedged_or_fallback` and `--features bio-x25519` still discard `hedge_seed` when backed by `SwP256Signer`.
- **Fix**: Add optional RFC 6979 §3.6 `HedgeDrbg` support to `SwP256Signer` (or accept `hedge_seed` via `SigningKey::sign_prehash_with_rng` / hedged RFC 6979).

### [INFO] `XAUD-R2-I01`: Minor Parity / Hygiene Items
- `crates/bao1x-p256-bio/src/rfc6979.rs:456-470`: `Rfc6979Drbg::next_k()` remains an unbounded `loop` (BoringSSL `ecdsa.cc.inc:258` bounds retries with `kMaxIterations = 32`).
- `crates/bao1x-p256-bio/src/hal.rs:716-733`: `BioLoaderAdapter` (test/library adapter, not used by `bao1x-httpd`) relies on the default no-op `scrub_core_imem_tail` trait method rather than scrubbing the stack tail after normal signing.
- `bins/bao1x-httpd/src/crypto.rs:321-528`: `mmio_pke` uses `compiler_fence(Ordering::SeqCst)` rather than `mmio_fence()` (`fence iorw, iorw`) around SCE/PKE/SDMA MMIO kicks (safe on current in-order VexRiscv APB, but `mmio_fence()` matches `pke_bench.rs` and `MmioBioBus`).
