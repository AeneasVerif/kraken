# `bao1x-boot-rt` — Bare-Metal Baochip-1x (Dabao) Startup Runtime & UF2 Packer

Rock-solid `#![no_std]` `riscv32imac-unknown-none-elf` startup runtime for Baochip-1x / Dabao with Instruction-#1 hardware watchdog auto-recovery, ASIC clocks, `TickTimer` (`bao_traits::Clock`), safe `soft_reboot_to_boot1()`, dual-entry RRAM + SRAM linker scripts, and a zero-dependency Ed25519ph UF2 packer/auditor.

## Verified Memory Map & Dual-Entry `boot1` Compatibility

| Address Range | Size | Purpose |
|---|---|---|
| `0x6000_0000 .. 0x6005_FFFF` | 384 KiB | `boot0` + `boot1` (**FORBIDDEN** — hard linker & packer `ASSERT`) |
| `0x6006_0000 .. 0x6006_02FF` | 768 B | `SignatureInFlash` (`jal x0, +0x300`, Ed25519ph dev signature, `SealedFields`, prepended by `tools/mkuf2.py`) |
| `0x6006_0300 .. 0x6006_03FF` | 256 B | `.text.entry`: `_entry` (`jal x0, +0x100` = `0x1000_006F`) — compatible with `jal +0x300` & legacy `boot1` |
| `0x6006_0400 .. _image_end` | ≤ 1 MiB (Day-1 cap `0x6016_0000`, hard cap `0x603B_0000`) | `.text.start`: `_start` — **exact jump target** of current `xous-core` `boot1` (`sigcheck.rs:478`, `HEADER_LEN = 0x400`) |
| `0x603B_0000 .. 0x603D_9FFF` | 168 KiB | Persistent ACME / Cert / Key-Vault RRAM (**PROTECTED** — firmware UF2 hard-capped `< 0x603B_0000`) |
| `0x603D_A000 .. 0x6040_03FF` | 153 KiB | OWC / ACL / Data Slots / deprecated Key Slots / IFR (**FORBIDDEN**) |
| `0x6100_0000 .. 0x611F_FFFF` | 2 MiB | Main cached SRAM (`.data`, `.bss`, `.heap`, 64 KiB main stack `0x611E_EFF0..0x611F_EFF0` + 4 KiB trap stack `0x611F_EFF0..0x611F_FFF0` — **NO `flip-link`**) |
| `0x5000_0000 .. 0x5001_EFFF` | 124 KiB | Uncached `IFRAM0` (top 4 KiB `0x5001_F000` reserved for console UART DMA) |
| `0x5002_0000 .. 0x5003_FFFF` | 128 KiB | Uncached `IFRAM1` (Corigine USB-HS / BIO DMA) |

Enable `--features sram-boot` to link with `link/bao1x_sram.x` (`_start @ 0x6100_0000`) for zero-RRAM-wear Stage-1.5 SRAM iteration.

## Remote-Safety & Anti-Brick Invariants

1. **Instruction-#1 Hardware WDT (`0x4004_1000`)**: Immediately at `_start` (before stack, `.data`, `.bss`, clocks, USB, or heap), masks IRQs and unlocks `0x4004_1C00 = 0x1ACCE551`, loads `0x4131_4CF0` (`1_093_750_000` = 25 s @ `PCLK = 43.75 MHz`, 2× expiry = 50 s hard `WDOGRES`), writes `INTCLR = 0x5A`, sets `CONTROL = 0b11`, and re-locks.
2. **Panic & Trap Auto-Recovery**: Neither `_trap_entry` nor `#[panic_handler]` ever feeds WDT; both emit bounded DUART diagnostics and call `soft_reboot_to_boot1()`, with WDT as an unconditional hardware fallback.
3. **Clean `soft_reboot_to_boot1()`**: Masks IRQs, clears `AOBUREG[1].warm_boot` (`0x4006_5004` bit 1, never touching AORAM erratum bytes `0x5030_0000..0x20` / `0x5030_2000..0x20`), halts Corigine UDC (`0x5020_2420`) if clocked, drives Dabao `PC13` (`SE0`) LOW for ~200 ms, and writes `SYSCTRL.SFR_RCURST0 (0x4004_0080) = 0x55AA`. Under Dabao's factory `BootWaitCoding == Enable`, the board always returns cleanly to `boot1` UF2 + USB CDC REPL.
4. **Zero `WFI` & Zero Forbidden MMIO**: Enforced at build time by `tools/mkuf2.py` (0 `WFI`, 0 `RRC`/`EVC`/`OWC`/`ACL`/`IFR` LUI or data literals, 0 OOB segments).

## Build, Test & UF2 Pack Commands

```bash
# Host unit tests (WDT constants, SRAM trims, PLL0/perclk solvers, Clock epoch math)
RUSTFLAGS="-D warnings" cargo test --lib

# Build Stage-0 WDT Canary for RRAM boot (0x6006_0000) & pack verified Ed25519ph UF2
RUSTFLAGS="-D warnings" cargo build --release --target riscv32imac-unknown-none-elf --example wdt_canary
python3 tools/mkuf2.py target/riscv32imac-unknown-none-elf/release/examples/wdt_canary -o target/wdt_canary.uf2
python3 tools/mkuf2.py --verify target/wdt_canary.uf2

# Build Stage-0 WDT Canary for Stage-1.5 SRAM boot (0x6100_0000, zero RRAM wear)
RUSTFLAGS="-D warnings" cargo build --release --target riscv32imac-unknown-none-elf --features sram-boot --example wdt_canary --target-dir target/sram-build
python3 tools/mkuf2.py --mode sram-bin target/sram-build/riscv32imac-unknown-none-elf/release/examples/wdt_canary -o target/wdt_canary_sram.bin
```
