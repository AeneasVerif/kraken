# Wave-2 Security Audit: Supply Chain, Build Reproducibility, Bootchain & Binary Provenance (`SEC-W2-2`)

**Scope:** End-to-end **source → build → UF2 → silicon** trust chain for `bao.andres.systems` (a publicly self-hosted HTTPS/TLS 1.3 webserver on Baochip-1x `riscv32imac-unknown-none-elf`), covering:
1. Bootchain, linker scripts, UF2 signing/auditing, flashing safety gates, and Stage-1.5 SRAM-loader decommissioning (`crates/bao1x-boot-rt/`, `crates/bao1x-boot-rt/tools/mkuf2.py`, `tools/ravenna-deploy/bao_flash.py`, `bins/bao1x-sram-loader/`, `bins/bao1x-httpd/`).
2. Embedded binary blobs & certificate provenance (`crates/bao1x-p256-bio/blobs/`, `crates/bao1x-x25519-trng/blobs/`, `crates/bao1x-acme-net/certs/`, `crates/bao1x-outbound/certs/`, prebuilt host ELFs).
3. Supply chain, all 8 workspace `build.rs` scripts (including `crates/src-browser/build.rs`), 30 `Cargo.lock` files, `unsafe` audit of external crates, and empirical reproducibility experiments.

**Toolchain / Verification Baseline:** `rustc 1.100.1 (20ddd0171 2026-11-25)`, `cargo 1.100.1`, `LLD 23.1.5` (`rust-lld`), `clang 21.1.8`, `llvm-{size,objdump,objcopy,readelf,strings}-23`. All source code was audited **read-only**; all build experiments ran in an isolated external scratch directory.

---

## Executive Summary & Severity-Ranked Findings

| ID | Severity | Component(s) | Summary | Wave-1 Status |
| :--- | :--- | :--- | :--- | :--- |
| **SCB-01** | **CRITICAL** *(Build/Release Blocker)* | `crates/bao1x-boot-rt/tools/mkuf2.py` | Wave-1 `F-21` patch made all `LUI` in `0x4000_0000..0x4001_0000` and `0x603D_A000..0x6040_0400` **unsuppressibly fatal** — **`mkuf2.py` now hard-fails (`EXIT=2`) on production `bao1x-httpd` ELFs** (hits Rust `Vec` `1 << 30` check & `HardwareRram` itself), while still missing `AUIPC`/register-move `boot0`/`boot1` stores. | Regression from `F-21` fix |
| **SCB-02** | **HIGH** | `tools/ravenna-deploy/bao_flash.py`, `bins/bao1x-sram-loader/link/bao1x_sram_loader.x` | **`F-12` only half-fixed:** `bao1x.x` and `mkuf2.py` were lowered to `0x603B_0000`, but **`bao_flash.py` still defaults to `RRAM_SAFE_END = 0x603D_A000`** (and its test suite *asserts* overwriting `"BKV1"` `0x603D_9F00..0x603D_A000` must pass!), and performs no pre-flash Ed25519ph sigblock check. Urgent because `src-browser` pushes firmware past 1 MiB (`~2.32 MiB`). | **UNFIXED** in `bao_flash.py` & `bao1x_sram_loader.x` |
| **SCB-03** | **HIGH** | `crates/bao1x-p256-bio/blobs/`, `crates/bao1x-x25519-trng/blobs/`, prebuilt host ELFs | **Zero `.S` assembly sources or build scripts exist in `bao-httpd` for the 14,564 B of ECDSA P-256 BIO blobs (`p256_4core_c{0..3}.bin`)** that directly handle the TLS private key `d` and nonce `k` on silicon (plus 13 other unused `.bin` blobs & 5 prebuilt x86-64 ELFs totaling `27.98 MB`). Breaks public auditability. | New (Wave-2) |
| **SCB-04** | **HIGH** | `bins/bao1x-httpd` ELF/UF2, `crates/src-browser/build.rs`, `Cargo.lock` | **(a)** `49` absolute host paths (`5,171 B` of `/usr/local/google/home/andreser/...`) are baked into `.rodata` of the flashed `.uf2`, leaking host paths and breaking cross-machine reproducibility. **(b)** `/src.tar.gz` emitted by `src-browser/build.rs` **cannot build `bao1x-httpd`** (omits `Cargo.lock`, `bao-sim-host`, `src-browser`, `http-core/site/*`, P-256 `.bin`/`.S`, and `isrg_root_x2.der`). **(c)** No `rust-toolchain.toml` or unified workspace `Cargo.lock`. | New (Wave-2) |
| **SCB-05** | **MEDIUM** | `crates/bao1x-boot-rt/src/start.rs`, `mkuf2.py`, `bins/bao1x-httpd/target/` | **(a)** `bao1x.x`/`bao1x_sram.x` **already upgraded to 64 KiB main + 4 KiB trap stack** (`DEP-01`), but prebuilt ELFs on disk still have old `36 KiB` stack, and `_start` has **no stack watermark (`0xA5A5_A5A5`) or `_stack_bottom` guard canary**. **(b)** `mkuf2.py` hardcodes the public Baochip dev signing key with no `--key`/`--pubkey` option; document Dabao unlocked-dev-mode TCB explicitly. | Partial (`DEP-01` linker fixed; watermark missing) |
| **SCB-06** | **LOW** | `crates/http-core/build.rs`, `bins/bao1x-httpd/build.rs`, `subtle 2.6.1`, `Cargo.lock` drift | `defmt`/`syn` minor version drift across 30 standalone lockfiles; duplicate linker-script copy in `bao1x-httpd/build.rs`; `http-core/build.rs` missing `rerun-if-changed=build.rs`; `subtle/core_hint_black_box` still disabled (1 extra `unsafe` `read_volatile` on RV32). | Minor hygiene |

**Verified Clean / PASS Controls:**
- **Production `bao1x-sram-loader` removal:** Confirmed **100% clean replacement**. `bao1x-httpd` default features (`transport-ncm`, `pke-x25519`) contain **zero** `bao1x-sram-loader` / `BSRM` / `jump_to_sram` code and `dev-udp-reboot` is **OFF** by default. `bao1x_sram_loader.uf2` spans `0x6006_0000..0x6006_5500` (`21,760 B`), which is completely overwritten by `bao1x_httpd_ncm.uf2` (`0x6006_0000..0x6009_8000`, `229,376 B`, or `~2.32 MiB` with `acme-net` + `src-browser`).
- **Deterministic build pipeline proven empirically:** Adding `CARGO_INCREMENTAL=0` + `--remap-path-prefix` produces **0 host-path leaks** and **byte-for-byte identical ELF, Ed25519ph-signed UF2, and `src-browser` baked routes/tarball** across independent build directories.
- **Zero-`unsafe` external network/TLS/ECC stack on RV32:** Audited in `~/.cargo/registry/src/`: `smoltcp 0.12.0` (`0` RV32 `unsafe`; all `18` are `std`-only `phy/sys`), `rustls 0.23.49` (`0`), `rustls-webpki 0.103.17` (`0`), `p384 0.13.1` (`0`, `#![forbid(unsafe_code)]`), `p256 0.13.2` (`0`, `#![forbid(unsafe_code)]`).
- **ISRG Root DER provenance verified:** `isrg_root_x2.der` (`69729b8e15a86efc177a57afb7171dfc64add28c2fca8cf1507e34453ccb1470`) and `isrg_root_x1.der` (`96bcec06264976f37460779acf28c5a7cfe8a3c0aae11a8ffcee05c0bddf08c6`) match Let's Encrypt's canonical root certificates.

---

## Pillar 1: Bootchain, Anti-Brick Tooling & Stack Layout

### [SCB-01 / CRITICAL] `mkuf2.py` Wave-1 `F-21` Patch Hard-Breaks Production `bao1x-httpd` UF2 Packing (Plus Residual `AUIPC` Blind Spots)

**Location:** ``crates/bao1x-boot-rt/tools/mkuf2.py``

**Empirical Evidence:** Running `mkuf2.py` directly on the existing release ELF (`bins/bao1x-httpd/target/riscv32imac-unknown-none-elf/release/bao1x-httpd`) **fails with exit code 2 even when `--allow-literal-warnings` is passed**:

```text
FATAL ANTI-BRICK / ERRATA AUDIT FAILURE (cannot be suppressed):
  .text @ 0x60061d76: LUI 0x40000000 targets forbidden RRC (RRC_CR read bricks chip; 0xF0 wipes all RRAM)
  .text @ 0x60074162: LUI 0x40000000 targets forbidden RRC (RRC_CR read bricks chip; 0xF0 wipes all RRAM)
  .text @ 0x60074180: LUI 0x603f0000 targets forbidden RRAM OWC/ACL/Slots/IFR
  .text @ 0x60074196: LUI 0x603f0000 targets forbidden RRAM OWC/ACL/Slots/IFR
  .text @ 0x6007419e: LUI 0x603da000 targets forbidden RRAM OWC/ACL/Slots/IFR
  .text @ 0x600741c4: LUI 0x60400000 targets forbidden RRAM OWC/ACL/Slots/IFR
  .text @ 0x600744ca: LUI 0x40000000 targets forbidden RRC (RRC_CR read bricks chip; 0xF0 wipes all RRAM)
```

Disassembly via `llvm-objdump-23 -d --demangle` proves **all 7 sites are legitimate**:
1. **`0x60061d76`** in `TcpPool::new` (`bao_sim_host`): `lui a1, 0x40000; bltu a1, a0, ...` — standard Rust `alloc::vec::Vec` `isize::MAX / 2` (`1 << 30 = 0x4000_0000`) capacity check! **Every Rust binary using `Vec` emits `lui reg, 0x40000`.**
2. **`0x60074162..0x600741c4`** (5 sites) in `bao1x_rram_vault::rram::validate_hardware_write_range`: the anti-brick bounds checker itself comparing against `0x4000_0000`, `0x603D_A000`, `0x603F_0000`, and `0x6040_0400` (`bltu`/`beq`/`bne` only, zero memory ops).
3. **`0x600744ca`** in `HardwareRram::commit_word32_icache`: legitimate write-only `RRC_CR` (`0x4000_0000`) commit sequence.

**Residual Anti-Brick Blind Spots in `audit_elf_safety()`:**
- **Misses `AUIPC`-relative stores to `boot0`/`boot1` (`mkuf2.py:429-456`):** `.text` starts at `0x6006_0300` — only `768 B` above `boot1` (`0x6002_0000..0x6006_0000`). Any code using `AUIPC` + `ADDI` + `SW` reaches all of `boot0`/`boot1` without ever executing `LUI`, completely bypassing `mkuf2.py:437-456`.
- **Shallow 4-instruction lookahead (`mkuf2.py:439`):** Tracking only `insns[idx + 1 : idx + 5]` for `lrs1 == rd` misses `ADDI rd, rd, imm` followed by `MV`/`C.MV` or stores separated by `>= 5` instructions.
- **Signed 12-bit `ADDI` boundary hazard:** Referencing the upper half of Key-Vault (`0x603D_9800..0x603D_9FFF`) legitimately compiles to `LUI 0x603DA` + `ADDI -imm`, which a naive `LUI`-only check cannot distinguish from `0x603D_A000` (OWCs).
- **Misleading CLI summary (`mkuf2.py:699, 725`):** Always prints `"0 forbidden LUI/literals"` even when `--allow-literal-warnings` suppressed `N > 0` warnings.

**Concrete Fix:**
1. Keep **`WFI` (`0x1050_0073`)** and **PT_LOAD / section bounds (`< 0x6006_0300`, `>= 0x603B_0000`)** unconditionally fatal and non-suppressible.
2. Parse `.symtab`/`.strtab` in `parse_elf32()` and upgrade the `.text` instruction scanner from "ban `LUI`" to **effective-address memory-op auditing**:
   - Track simple per-basic-block constant register state across `LUI`, `AUIPC`, `ADDI`/`C.ADDI`, and `MV`/`C.MV` (invalidated on branches/calls/other writes to `rd`).
   - **Unconditionally fatal:** ANY **load** (`LB`/`LH`/`LW`/`LBU`/`LHU`/`C.LW`) from `0x4000_0000..0x4001_0000` (`RRC_CR` read bricks silicon!), ANY load/store/AMO to `0x4000_00F0` (`RRC_AR` wipe!), ANY load/store/AMO to `EVC` (`0x4004_4000..0x4004_5000`), ANY store/AMO to `boot0`/`boot1` (`0x6000_0000..0x6006_0000`), and ANY store/AMO to `OWC/ACL/Slots/IFR` (`0x603D_A000..0x6040_0400`).
   - **Allowlisted write-only RRC:** Permit `SW` to `0x4000_0000` (`RRC_CR`, offset `0` ONLY) strictly inside symbol `*HardwareRram*commit_word32_icache*` when `--allow-rram-driver` is passed (or by default only for that exact symbol name, never anywhere else).
   - Pure comparisons (`bltu`/`beq`/`bne`) against `0x4000_0000` or `0x603D_A000` produce **0 errors and 0 warnings**.
3. Fix lines `699` and `725` to print `{len(literal_warnings)} suppressed data literals`.

---

### [SCB-02 / HIGH] `F-12` Unfixed in `bao_flash.py` and `bao1x_sram_loader.x` (Flashing Can Silently Overwrite Persisted Vault & `"BKV1"` Private Key)

**Locations:**
- ``tools/ravenna-deploy/bao_flash.py`` (`RRAM_SAFE_END = 0x603D_A000`, lines `80, 192, 195, 250, 313, 1165, 1211`)
- ``tools/ravenna-deploy/test_bao_flash.py``
- ``bins/bao1x-sram-loader/link/bao1x_sram_loader.x``

**Current State of `F-12` Across All 4 Enforcement Layers:**

| Layer | File | Hard RRAM Ceiling | Status |
| :--- | :--- | :--- | :--- |
| Linker (prod) | `crates/bao1x-boot-rt/link/bao1x.x:31,43,155` | `0x603B_0000` | **FIXED** |
| Linker (loader) | `bins/bao1x-sram-loader/link/bao1x_sram_loader.x:30,43` | `0x603D_A000` | **STALE** (soft-capped by `0x6016_0000`) |
| UF2 packer | `crates/bao1x-boot-rt/tools/mkuf2.py:59,533,664` | `0x603B_0000` | **FIXED** |
| Flasher | `tools/ravenna-deploy/bao_flash.py:80,192,250,1211` | **`0x603D_A000`** | **VULNERABLE** |

**Why This Is Now Live Risk:**
- `crates/bao1x-rram-vault` persists ACME accounts & Let's Encrypt certificates at `0x603B_0000..0x603B_4000` (`PART_ACME_AB_BASE`), counter ring at `0x603B_4000..0x603C_4000`, and the `"BKV1"` TLS private key at `0x603D_9000..0x603D_A000` (`KEYVAULT_BASE_ADDR`).
- `test_bao_flash.py:253-254` explicitly asserts that flashing `0x603D_9F00..0x603D_A000` (**inside `"BKV1"`!**) MUST PASS.
- Enabling `crates/src-browser` (`embed-source`) adds **`1,767,483 B` (`1.686 MiB`)** of `.rodata` (measured directly in Test 3 below: `402,881 B` `/src.tar.gz` + `624,593 B` Brotli HTML + `740,009 B` Gzip HTML), pushing a combined `bao1x-httpd` (`223 KiB`) + `bao1x-acme-net` (`425 KiB`) + `src-browser` (`1,726 KiB`) image to **`~2.32 MiB` (`0x6006_0000..~0x602B_3000`)**. Operators MUST therefore raise `_bao1x_program_limit` / `--max-addr` above `0x6016_0000`, making `0x603B_0000` the active safety wall.
- Furthermore, `bao_flash.py:validate_uf2_bytes()` does **not** verify `min_addr == 0x6006_0000`, contiguous layout, or the Ed25519ph `SignatureInFlash` before writing to RRAM — a stray or crafted UF2 targeting `0x603B_0000..0x603D_A000` destroys the persisted key/cert vault before `boot1 audit` runs.

**Concrete Fix:**
1. In `tools/ravenna-deploy/bao_flash.py`:
   - Set `RRAM_VAULT_START = 0x603B_0000` and lower `RRAM_SAFE_END` (default `--max-addr` and hard ceiling) to `0x603B_0000` (keep `0x603D_A000` only behind an explicit `--allow-overwrite-vault` opt-in for intentional factory wipes, never bypassing `0x603D_A000`).
   - Update `test_bao_flash.py:248-254` so `0x603B_0000` and `0x603D_9F00` are rejected by default and `0x603A_FF00 + 256 == 0x603B_0000` is the exact upper boundary.
   - Add pre-flash `SignatureInFlash` header check (`min_addr == 0x6006_0000`, `magic == "yumyBao3"`, `function_code == 6`, contiguous blocks, valid Ed25519ph signature) in `validate_uf2_bytes()`.
2. In `bins/bao1x-sram-loader/link/bao1x_sram_loader.x:30,43`: align `RRAM LENGTH = 0x0034FD00` and `_bao1x_rram_hard_limit = 0x603B0000` with `bao1x.x`.

---

### Linker Script Stack Size (`DEP-01` Verification) & Stack Guarding (`SCB-05a`)

**Verification of Linker Scripts (`crates/bao1x-boot-rt/link/`):**
- Both ``bao1x.x:49-50`` and ``bao1x_sram.x:27-28`` **have already been updated** from `32 KiB` (`0x8000`) to **`64 KiB` (`0x10000`) main stack + `4 KiB` (`0x1000`) dedicated trap stack = `68 KiB` (`69,632 B`) `.stack` + `16 B` top gutter** (`_stack_bottom = 0x611E_EFF0`, `_main_stack_top = 0x611F_EFF0`, `_trap_stack_top = 0x611F_FFF0`).
- **Exact SRAM Budget Verification against Measured ELF Sections:**

| Build Mode | Measured `.text+.rodata` | Measured `.bss` (`HEAP_CAP`) | Old `.stack` (on-disk ELF) | New `.stack` (`bao1x.x`) | Remaining Free SRAM | Fits? |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `rram-xip` (current ELF, no `acme-net`) | `228,364 B` *(in RRAM)* | `1,810,896 B` (`1,800,000 B`) | `36,864 B` *(stale!)* | `69,632 B` (+16 B) | **`216,608 B` (`211.5 KiB`)** | **YES** (`_ebss = 0x611B_A1D0 <= 0x611E_EFF0`) |
| `rram-xip` + `bao1x-acme-net` + `src-browser` | `~2.32 MiB` *(in RRAM)* | `~1,815,000 B` | — | `69,632 B` (+16 B) | **`~212 KiB`** | **YES** (needs `_bao1x_program_limit >= 0x6030_0000`, `<= 0x603B_0000`) |
| `sram-boot` (current ELF, no `acme-net`) | `221,376 B` *(in SRAM)* | `1,230,912 B` (`1,220,000 B`) | `36,864 B` *(stale!)* | `69,632 B` (+16 B) | **`575,216 B` (`561.7 KiB`)** | **YES** (`221 KiB < 1,916 KiB` upload limit) |
| `sram-boot` + `bao1x-acme-net` (no `src-browser`) | `~646 KiB` *(in SRAM)* | `~1,235,000 B` | — | `69,632 B` (+16 B) | **`~132 KiB`** | **YES** (tight; `src-browser` must stay RRAM-XIP only!) |

- **Two Gaps Remaining:**
  1. The prebuilt ELFs currently sitting in `bins/bao1x-httpd/target/bao1x_httpd_ncm_{rram,sram}.elf` were linked **before** the `bao1x.x` update (measured `.stack = 36,864 B` via `llvm-size-23 -A`) and must be rebuilt once sibling compile edits and `SCB-01` are resolved.
  2. **`crates/bao1x-boot-rt/src/start.rs:72-101` performs NO stack watermark painting and NO stack-overflow canary check.** Because M-mode runs without a PMP guard page at `_stack_bottom`, a deep stack overflow (e.g., adversarial deep X.509 chain in `rustls-webpki` or accidental large stack frame) silently clobbers the free gap and then `CappedSlabArena` in `.bss`.
     - **Fix in `start.rs`:** Before setting `sp` / jumping to `bao1x_main`, paint `_stack_bottom .. _main_stack_top` with `0xA5A5_A5A5` (8 instructions in `_start`), expose `bao1x_boot_rt::stack_high_water_bytes() -> usize` + `stack_canary_intact() -> bool` (checks lowest 64 B at `_stack_bottom`), report peak stack bytes in `GET /stats`, and trigger `soft_reboot_to_boot1()` if the canary is ever corrupted.

---

### Production `bao1x-sram-loader` Decommissioning Audit (`0x6006_0000` RRAM) — VERIFIED CLEAN

- **Address-Space Overwrite Proof:**
  - `bins/bao1x-sram-loader/target/bao1x_sram_loader.uf2`: `85` UF2 blocks (`43,520 B` file), RRAM span **`0x6006_0000 .. 0x6006_5500`** (`21,760 B`, signed_len `21,416 B`).
  - `bins/bao1x-httpd/target/bao1x_httpd_ncm.uf2`: `896` UF2 blocks (`458,752 B` file), RRAM span **`0x6006_0000 .. 0x6009_8000`** (`229,376 B`, signed_len `229,004 B`; grows to `~2.32 MiB` with `acme-net` + `src-browser`).
  - Because `bao1x_httpd_ncm.uf2` starts at the exact same `BAREMETAL_START = 0x6006_0000` and is `>10×` larger than `bao1x_sram_loader.uf2`, flashing `bao1x_httpd_ncm.uf2` via `bao_flash.py` **overwrites 100% of `bao1x-sram-loader`'s `SignatureInFlash`, `.text`, `.rodata`, and `.data` LMA in RRAM**.
- **Zero Residual Loader / Dev Surface in Production `bao1x-httpd`:**
  - Verified via grep & `Cargo.toml` inspection: `bins/bao1x-httpd` default features (`default = ["transport-ncm", "pke-x25519"]`) compile **zero** references to `bao1x-sram-loader`, `BSRM`, `jump_to_sram`, `bao1x-usb-hs`, or `dev-udp-reboot`.
  - Release deployment checklist must enforce **exact feature flags** (`--locked --release` without `--features sram-boot` and without `--features dev-udp-reboot`) and verify `boot1 audit` post-flash `Next stage` matches the built `bao1x_httpd_ncm.uf2` (never a stale `bao1x_sram_loader.uf2`).

### Dev-Key Signing & Unlocked Dabao TCB (`SCB-05b`)

- ``crates/bao1x-boot-rt/tools/mkuf2.py:108`` hardcodes the public Baochip developer Ed25519 private key (`DEV_KEY_PKCS8_B64 = "MC4CAQAwBQYDK2VwBCIEIKindlyNoteThisIsADevKeyDontUseForProduction"`) with no `--signing-key` / `--verify-pubkey` CLI option.
- **Security Model Impact:** On Dabao hardware in unlocked developer mode (`BootWaitCoding == Enable`), `boot1` accepts `dev `-key-signed UF2 images over USB so remote recovery works without bricking. This means **any entity with write access to `/dev/bao-uf2` or `/dev/bao-cdc` on `ravenna` is inside the TCB** and can flash arbitrary dev-signed code, whereas **network attackers on port 443 cannot** touch `boot1` or RRAM code (`0x6006_0000..0x603B_0000` is blocked by `bao1x-rram-vault` runtime bounds).
- **Recommendations:** (1) Document this TCB boundary explicitly on `/status` and in `SECURITY.md` ("Dabao dev-mode signing — integrity is verified via reproducible UF2 SHA-256, not fused production secure boot"); (2) add optional `--signing-key <pkcs8_file>` and `--verify-pubkey <hex>` flags to `mkuf2.py` so custom key pairs are supported if a production-fused board is ever deployed.

---

## Pillar 2: Embedded Binary Blobs & Certificate Provenance

### [SCB-03 / HIGH] Opaque, Unreproducible BIO Crypto `.bin` Blobs (Missing `.S` Sources & Build Script)

An inventory of every non-source binary file outside `target/` in `bao-httpd` found **17 embedded cryptographic BIO `.bin` blobs**, **3 X.509 DER roots**, **28 exploratory `.bin`/`.o` blobs**, and **5 prebuilt x86-64 host ELFs**:

| Directory / File | Count | Total Bytes | Embedded in Prod `bao1x_httpd_ncm_rram.elf`? | Source in Repo? | SHA-256 Verified? |
| :--- | ---: | ---: | :--- | :--- | :--- |
| **`crates/bao1x-p256-bio/blobs/p256_4core_c{0..3}.bin`** | **4** | **`14,564 B`** | **YES (ALL 4 — ACTIVE TLS SIGNER!)** | **NO (0 `.S` files!)** | Matches `blobs.rs` `#[cfg(test)]` |
| `crates/bao1x-p256-bio/blobs/p256_{1core,3core}_*.bin` | 5 | `18,212 B` | No (`embed-4core` only) | **NO (0 `.S` files!)** | Matches `blobs.rs` |
| `crates/bao1x-x25519-trng/blobs/{x25519,ed25519}_4core_c*.bin` | 8 | `31,164 B` | No (`bio-x25519` feature OFF) | **NO (0 `.S` files!)** | Matches `blobs.rs` *(cites missing `bao1x_crypto_manifest.json`)* |
| `bins/bao1x-bench/bio_blobs/*.bin` | 10 | `35,180 B` | No (bench binary) | Only `bio_dma_probe.S` (1/10) | Duplicate of above |
| `crates/bao1x-acme-net/certs/isrg_root_x2.der` | 1 | `655 B` | Yes (when `acme-net` linked) | N/A (public CA root) | **PASS** (`69729b8e...`) |
| `crates/bao1x-outbound/certs/isrg_root_x{1,2}.der` | 2 | `2,038 B` | No (superseded crate) | N/A (public CA roots) | **PASS** (`96bcec06...`, `69729b8e...`) |
| Prebuilt host ELFs (`bio_sim`, `hn-loadgen` ×2, `bao-usb-bridge`, `bao-mock-ca`) | 5 | `27,977,371 B` | No (host tools) | Mixed (`bio_sim` external) | `bio_sim` (8) & `tools/hn-loadgen/hn-loadgen` (10) leak `/usr/local/google/home/andreser`! |

**Exact SHA-256 Inventory of Production Embedded Blobs (`crates/bao1x-p256-bio/blobs/`):**
- `p256_4core_c0.bin` (`3,716 B`): `113585216df04ccf12edc3dddbfdfc6c8bb333e9cde0f95d61b705d30052e0ab`
- `p256_4core_c1.bin` (`3,728 B`): `28a89a0f7cc9ad9a48242ecfe7cc99b0819364f93aaa76da7539f5ff6918e7ee`
- `p256_4core_c2.bin` (`3,608 B`): `9b55dfbbb70ee5cccaf3aa704f33a65698ca03541b4becebf93d69dc5d7a1022`
- `p256_4core_c3.bin` (`3,512 B`): `51c5340222a5c6dc0fe2d251bc8ddcff584a7b0f9425732bbd67e201b724a9e2`

**Why This Is HIGH Severity:**
- The 4 `p256_4core_c{0..3}.bin` blobs receive the **raw TLS leaf private key `d` (FIFO1)** and **RFC 6979 nonce `k` (FIFO0)** on every TLS 1.3 handshake (`crates/bao1x-p256-bio/src/blobs.rs:62-71`).
- Shipping them as opaque `.bin` blobs without `.S` assembly source makes it **impossible for an external visitor inspecting `bao.andres.systems` to verify** that the BIO firmware has no nonce bias, no key exfiltration, and 0 BIO-BDMA errata.
- Furthermore, `exploratory/bio-crypto/bio_harness.py:21` hardcodes an external private scratch path (`/usr/local/google/home/andreser/.gemini/jetski/brain/.../mldsa/ref`) rather than a self-contained assembler/auditor.

**Empirically Verified Deterministic BIO `.S → .bin` Reproduction Plan:**
We tested assembling `bins/bao1x-bench/bio_blobs/bio_dma_probe.S` with the local toolchain and achieved a **bit-for-bit identical 74-byte instruction stream** (plus 2 trailing zero-pad bytes to 4-byte BIO DMA word alignment = exact SHA-256 `4ee7230fa9a7ce895ea6a967b24917206829f27ac8eaa3d381c57de876efb937`):

```bash
# Deterministic BIO RV32IMC .S -> .bin recipe (zero timestamps, zero build-id, zero host paths)
clang --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -mno-relax \
  -c crates/bao1x-p256-bio/asm/p256_4core_c0.S -o p256_4core_c0.o
rust-lld -flavor gnu -m elf32lriscv --image-base=0x0 -Ttext=0x0 -e _start --build-id=none \
  p256_4core_c0.o -o p256_4core_c0.elf
llvm-objcopy -O binary p256_4core_c0.elf p256_4core_c0.bin
# Pad to 4-byte word boundary for BIO 32-bit DMA loader:
python3 -c 'import pathlib,sys; p=pathlib.Path(sys.argv[1]); b=p.read_bytes(); p.write_bytes(b + b"\x00"*((-len(b))%4))' p256_4core_c0.bin
```

**Concrete Fix:**
1. Copy the canonical `.S` (and `.inc`) assembly sources for `p256_4core_c{0..3}.bin` into `crates/bao1x-p256-bio/asm/`.
2. Add a self-contained `crates/bao1x-p256-bio/tools/build_bio_blobs.py` (zero external paths!) that:
   - Assembles each `.S` using the exact deterministic `clang` + `rust-lld` + `llvm-objcopy` + `pad4` recipe above.
   - Runs the BIO-BDMA errata scanner (`BUG1/2/3`, `BLEP-001`, `C-BUG2` shift-20, `fence`, `<= 4,096 B` SRAM fit).
   - Verifies exact SHA-256 match against `crates/bao1x-p256-bio/blobs/SHA256SUMS` (and `P256_4CORE_SHA256` in `blobs.rs`).
3. Include `crates/bao1x-p256-bio/asm/*.S` and `tools/build_bio_blobs.py` in `/src/` + `/src.tar.gz`, and delete unused `.bin` duplicates + prebuilt x86-64 ELFs (`27.98 MB`) from the public source tree.

---

## Pillar 3: Supply Chain, `build.rs`, `Cargo.lock`, `unsafe` & Reproducible Builds

### [SCB-04 / HIGH] Host Path Leaks in Silicon UF2 & Unbuildable Self-Hosted `/src.tar.gz`

#### 1. Host Path Leaks in Flashed Silicon Firmware (Breaks Reproducibility & Leaks Corporate Paths)
Inspecting `bins/bao1x-httpd/target/bao1x_httpd_ncm_rram.elf` and `bao1x_httpd_ncm.uf2` with `llvm-strings-23` revealed **`49` absolute host path strings (`5,171 bytes`)** embedded in `.rodata` (from `core::panic::Location` in `smoltcp`, `sha2`, `sec1`, `const-oid`, `heapless`, and local `crates/*`):
- `/usr/local/google/home/andreser/.gemini/jetski/scratch/bao-httpd/crates/bao1x-rram-vault/src/rram.rs`
- `/usr/local/google/home/andreser/.cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smoltcp-0.12.0/src/iface/route.rs`

Because these strings live in `.rodata` (part of the signed UF2 payload flashed to `0x6006_0000`), **any external verifier compiling from a different directory path gets a different ELF and UF2 SHA-256**, and panic output over DUART leaks `/usr/local/google/home/andreser`.

**Empirical Reproducibility Verification (Executed on `bao1x-sram-loader` + `mkuf2.py` + `src-browser`):**
*(Note: `bao1x-httpd` had a transient mid-edit compile error in `bao1x-usb-ncm`/`bao1x-zkne-sym` from parallel Wave-2 work during this read-only audit; the identical `bao1x-boot-rt` + `mkuf2.py` RV32IMAC pipeline was verified via `bao1x-sram-loader`, plus `src-browser` independently.)*

| Experiment | Build A SHA-256 | Build B SHA-256 | Match? | Host Path Leaks |
| :--- | :--- | :--- | :--- | ---: |
| Plain RV32 ELF (same checkout, diff `--target-dir`, no remap) | `2e7adb2c3ec68536...171d` | `2e7adb2c3ec68536...171d` | Same-dir only | **4** (`49` in `bao1x-httpd`) |
| Remapped RV32 ELF (`CARGO_INCREMENTAL=0` + `--remap-path-prefix`) | `086563b37de5e779...b633` | `086563b37de5e779...b633` | **100% BIT-EXACT** | **0** |
| Remapped Ed25519ph-signed UF2 (`mkuf2.py`) | `40694cea0ac8e300...0af9` | `40694cea0ac8e300...0af9` | **100% BIT-EXACT** | **0** |
| `src-browser` (`--features embed-source`, `src_routes.rs` + all baked `.http`) | `11914cdb78099d6e...1b79` | `11914cdb78099d6e...1b79` | **100% BIT-EXACT** (`0` diffs across all `.http` + `/src.tar.gz`) | **0** *(after sanitizing `bao1x-p256-bio/src/lib.rs:509-510`)* |

#### 2. Self-Hosted `/src.tar.gz` (`crates/src-browser/build.rs`) Cannot Compile `bao1x-httpd`
Auditing ``crates/src-browser/build.rs`` revealed **6 missing build inputs** that cause `cargo build` on an unpacked `/src.tar.gz` to fail immediately:
1. **`Cargo.lock` omitted:** `.lock` is not in `ALLOWED_EXTS = &["rs", "toml", "x", "S", "inc", "py"]` (line 30). Visitors cannot run `--locked`.
2. **`crates/bao-sim-host` omitted:** Missing from `ALLOWED_CRATES` (lines 11-26), yet `bins/bao1x-httpd/Cargo.toml:45` depends on `bao-sim-host` for `CappedSlabArena`.
3. **`crates/src-browser` itself omitted:** Missing from `ALLOWED_CRATES`, preventing reproduction of the `embed-source` firmware itself.
4. **`crates/http-core/site/*` omitted:** `.html`, `.svg`, `.txt` are excluded by `ALLOWED_EXTS`, breaking `crates/http-core/build.rs`.
5. **`crates/bao1x-p256-bio/blobs/p256_4core_c{0..3}.bin` (and `.S` sources) omitted:** `.bin` is excluded and `.S` sources do not yet exist in the repo, breaking `include_bytes!("../blobs/p256_4core_c0.bin")`.
6. **`crates/bao1x-acme-net/certs/isrg_root_x2.der` omitted:** `.der` is blanket-banned in `FORBIDDEN_EXTS` (line 32), even though `isrg_root_x2.der` is a public Let's Encrypt root certificate (not a private key!).
7. **Also remove hardcoded paths in `crates/bao1x-p256-bio/src/lib.rs:509-510`** (currently triggers `cargo:warning=src-browser: sanitized host path in crates/bao1x-p256-bio/src/lib.rs` on every build — replace with `option_env!("BIO_SIM_BIN")`).

---

### Complete Audit of All 8 Workspace `build.rs` Scripts

| File | Determinism | Findings / Risks |
| :--- | :--- | :--- |
| ``crates/src-browser/build.rs`` | **Deterministic** (`mtime=0`, `uid=0`, `gid=0`, `os=3`, sorted paths, verified 0 diffs) | **SCB-04:** Omits 6 required build inputs from `/src.tar.gz`; `sanitize_host_paths()` only matches `/usr/local/google/` (non-portable); `HARD_REFUSE_PATTERNS` silently drops files with only a warning instead of failing loudly. |
| ``crates/http-core/build.rs`` | **Deterministic** (`GzBuilder::mtime(0)` defaults OS byte to `255` in `flate2 1.1.11`, verified in source; Brotli q11 deterministic) | **SCB-06 (Low):** Missing explicit `cargo:rerun-if-changed=build.rs` and subdirectory watches under `site/`; sorts full `PathBuf` rather than normalized relative path; consider pinning `.operating_system(3)` explicitly to match `src-browser`. |
| ``crates/bao1x-boot-rt/build.rs`` | **Deterministic** | Clean. Copies `bao1x.x` / `bao1x_sram.x` to `OUT_DIR` with proper `rerun-if-changed` + `rerun-if-env-changed`. |
| ``bins/bao1x-httpd/build.rs`` | **Deterministic** | Clean, but duplicates `bao1x-boot-rt/build.rs` script-copy logic (`../../crates/bao1x-boot-rt/link`). |
| ``bins/bao1x-sram-loader/build.rs`` | **Deterministic** | Clean (`bao1x_sram_loader.x`). |
| ``bins/bao1x-ncm-probe/build.rs`` | **Deterministic** | Clean (dev probe). |
| ``bins/bao1x-bench/build.rs`` | **Deterministic** | Clean (bench only). |
| ``bins/bao1x-bench-sram/build.rs`` | **Deterministic** | Clean (bench only; references `exploratory/sym-opt/ghash_shoup22_1core.bin`). |

**External crates with `build.rs` in `bao1x-httpd` + `bao1x-acme-net` lockfiles:** `smoltcp 0.12.0`, `rustls 0.23.49`, `heapless 0.8.0`, `curve25519-dalek 4.1.3`, `generic-array 0.14.9`, `crc32fast 1.5.6` (plus host/test-only `proc-macro2`, `quote`, `thiserror`, `libc`, `ring`, `defmt`, `windows_*`). None embed timestamps or random values into RV32 target code.

---

### `Cargo.lock` Pinning & External Dependency `unsafe` Audit

**Lockfile Pinning Analysis (All 30 `Cargo.lock` Files):**
- `bins/bao1x-httpd/Cargo.lock`: `87` packages (`16` local path, `71` crates.io) — **0 non-crates.io sources, 0 missing SHA-256 checksums**.
- `crates/bao1x-acme-net/Cargo.lock`: `101` packages (`7` local path, `94` crates.io) — **0 non-crates.io sources, 0 missing SHA-256 checksums**.
- **Workspace Fragmentation (`SCB-04` / `SCB-06`):** There is **no root `Cargo.toml` workspace** and **no `rust-toolchain.toml`** — instead, 30 separate `Cargo.lock` files exist across `crates/`, `bins/`, and `tools/`, with version drift on 2 crates (`defmt`: `0.3.101` vs `1.2.0`; `syn`: `2.0.119` vs `3.0.10`). Consolidating production crates into a single root workspace `Cargo.toml` + single pinned `Cargo.lock` + `rust-toolchain.toml` is essential before public release.

**Verified External Crate `unsafe` Count (`~/.cargo/registry/src/` Direct Source Scan):**

| Crate | Version | Total `unsafe` kw | `unsafe {}` blocks | Active on RV32 `no_std`? | `#![forbid(unsafe_code)]` | Audit Notes |
| :--- | :--- | ---: | ---: | ---: | :---: | :--- |
| **`smoltcp`** | `0.12.0` | 18 | 18 | **0** | No | All 18 `unsafe {}` are in `src/phy/sys/{bpf,raw_socket,tuntap_interface,mod}.rs` (`#[cfg(feature = "std")]` ONLY — excluded on RV32). |
| **`rustls`** | `0.23.49` | 1 *(doc)* | **0** | **0** | No | Single regex hit is prose in `src/manual/features.rs:75`. Patched (`>=0.23.46`). |
| **`rustls-webpki`** | `0.103.17` | **0** | **0** | **0** | No | Zero `unsafe`. Patched (`>=0.103.12`). |
| **`p384`** | `0.13.1` | **0** | **0** | **0** | **Yes** | Pure safe Rust (`p384_32`). |
| **`p256`** | `0.13.2` | **0** | **0** | **0** | **Yes** | Pure safe Rust (plus `ecdsa 0.16.9`, `elliptic-curve 0.13.8`, `primeorder 0.13.6`, `der 0.7.10`, `sec1 0.7.3` all `forbid(unsafe_code)`). |
| **`zeroize`** | `1.9.2` | 18 | 16 | **14** | No | `write_volatile` + `asm!("")` compiler barrier; 2 of 16 (`src/x86.rs`, `src/aarch64.rs`) excluded on RV32. |
| **`subtle`** | `2.6.1` | 2 | 2 | **2** *(→1)* | No | `src/lib.rs:225` (`read_volatile` black-box fallback) + `:564` (`i8 -> Ordering`). Enable `core_hint_black_box` to drop to 1 & avoid stack spills (`DEP-02`). |
| `heapless` *(via `smoltcp`)* | `0.8.0` | 206 | 152 | ~152 | No | Fixed-capacity `Vec`/`LinearMap` backing `smoltcp`. |
| `crypto-bigint` *(via `p256`/`p384`)* | `0.5.5` | 4 | 4 | 4 | No | Checked limb conversions. |
| `brotli` / `flate2` | `7.0.0` / `1.1.11` | 81 / 36 | 34 / 26 | **0** | No | **Host `build-dependencies` ONLY** (never compiled into RV32 firmware!). |

---

## Verified Reproducible `bao1x-httpd` Build Specification

To enable any external visitor on `bao.andres.systems` to download `/src.tar.gz`, rebuild the exact firmware on any Linux/macOS machine, and verify bit-for-bit equality against the SHA-256 published at `/status`:

1. **Pin the toolchain** at repository root in `rust-toolchain.toml`:
   ```toml
   [toolchain]
   channel = "1.100.1"
   components = ["rust-src", "llvm-tools"]
   targets = ["riscv32imac-unknown-none-elf"]
   profile = "minimal"
   ```
2. **Pin the workspace** with a single root `Cargo.toml` + `Cargo.lock` (included in `/src.tar.gz`), and include `crates/bao-sim-host`, `crates/src-browser`, `crates/http-core/site/*`, `crates/bao1x-p256-bio/asm/*.S` + `tools/build_bio_blobs.py`, and allowlisted public CA root `crates/bao1x-acme-net/certs/isrg_root_x2.der` in `src-browser/build.rs`.
3. **Reproduce BIO blobs from `.S` assembly** and verify `SHA256SUMS`:
   ```bash
   python3 crates/bao1x-p256-bio/tools/build_bio_blobs.py --verify
   ```
4. **Build `bao1x-httpd` reproducibly with zero host-path leaks:**
   ```bash
   REPO="$(pwd)"
   CARGO_HOME_DIR="${CARGO_HOME:-$HOME/.cargo}"
   export CARGO_INCREMENTAL=0
   export RUSTFLAGS="--remap-path-prefix=${REPO}=/bao-httpd --remap-path-prefix=${CARGO_HOME_DIR}=/cargo -C strip=debuginfo"

   cargo build \
     --manifest-path bins/bao1x-httpd/Cargo.toml \
     --locked --release \
     --target riscv32imac-unknown-none-elf
   ```
   *(Already verified in `bins/bao1x-httpd/Cargo.toml:59-64`: `opt-level = "z"`, `lto = true`, `codegen-units = 1`, `panic = "abort"`, `debug = false`.)*
5. **Pack & verify deterministic Ed25519ph-signed UF2** (once `SCB-01` is fixed in `mkuf2.py`):
   ```bash
   python3 crates/bao1x-boot-rt/tools/mkuf2.py \
     --max-addr 0x603B0000 \
     bins/bao1x-httpd/target/riscv32imac-unknown-none-elf/release/bao1x-httpd \
     -o bao1x_httpd_ncm.uf2
   python3 crates/bao1x-boot-rt/tools/mkuf2.py --verify --max-addr 0x603B0000 bao1x_httpd_ncm.uf2
   sha256sum bao1x_httpd_ncm.uf2
   ```
6. **Flash cleanly to silicon** (once `SCB-02` is fixed in `bao_flash.py`), completely replacing `bao1x-sram-loader`:
   ```bash
   python3 tools/ravenna-deploy/bao_flash.py flash bao1x_httpd_ncm.uf2 \
     --method cdc --max-addr 0x603B0000 --boot
   ```

---

## Prioritized Pre-Launch Remediation Checklist

1. **P0 (Blocker — fix immediately):** Fix **SCB-01** in `crates/bao1x-boot-rt/tools/mkuf2.py` (replace blind `LUI` ban with load/store dataflow + `AUIPC` audit + `HardwareRram::commit_word32_icache` write-only `RRC_CR` allowlist) so production `bao1x-httpd` UF2s can actually be packed without weakening `WFI` or anti-brick guarantees.
2. **P0 (Vault Protection):** Fix **SCB-02** in `tools/ravenna-deploy/bao_flash.py` (lower `RRAM_SAFE_END` & default `--max-addr` to `0x603B_0000`, add pre-flash `SignatureInFlash` Ed25519ph verification, update `test_bao_flash.py`, and sync `bao1x_sram_loader.x`).
3. **P1 (Public Auditability):** Fix **SCB-03** by vendoring `p256_4core_c{0..3}.S` + deterministic `clang`/`rust-lld`/`llvm-objcopy` build & SHA-256 verification script into `crates/bao1x-p256-bio/`, and removing prebuilt host ELFs (`27.98 MB`) from any public repo snapshot.
4. **P1 (Reproducible Self-Hosting):** Fix **SCB-04**:
   - Add `rust-toolchain.toml` + `.cargo/config.toml` (or documented build wrapper) with `--remap-path-prefix` + `CARGO_INCREMENTAL=0` (eliminates all `49` host-path leaks / `5,171 B`).
   - Update `crates/src-browser/build.rs` to include `Cargo.lock`, `crates/bao-sim-host`, `crates/src-browser`, `crates/http-core/site/*`, `crates/bao1x-p256-bio/asm/*.S` (and/or verified `.bin`), and allowlist `isrg_root_x2.der` so `/src.tar.gz` actually compiles cleanly!
   - Remove hardcoded `/usr/local/google/home/andreser/...` paths from `crates/bao1x-p256-bio/src/lib.rs:509-510`.
5. **P2 (Stack Safety & Hygiene):** Add `0xA5A5_A5A5` stack watermark painting + `_stack_bottom` canary check in `crates/bao1x-boot-rt/src/start.rs`, rebuild production ELFs to pick up the `64 KiB` stack in `bao1x.x`, enable `subtle/core_hint_black_box`, and add `cargo:rerun-if-changed=build.rs` in `crates/http-core/build.rs`.
