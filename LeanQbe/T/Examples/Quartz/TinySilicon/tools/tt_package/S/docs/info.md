<!---
This file is used to generate your project datasheet.
-->

## How it works

TV0Bio-Harvard (`tt_um_tv0bio_harvard`) is a formally verified (Lean 4.38 Tier-1 JIT-attested Zero-Gap proof, `0` `sorry`/`axiom`) `RV32EMC + Zcb + Zba/Zbb/Zbs/Zbkb/Zbkc + Zicond + Zifencei` Harvard microcontroller SoC fabricated in IHP SG13CMOS5L (`4x2` tiles) with an integrated 1 KiB (`RM_IHPSG13_1P_256x32_c2_bm_bist`) single-port foundry SRAM macro (`512 B` `4×128 B` I-Cache + `512 B` byte-masked Data-TCM), 8-cycle hardware multiplier/divider/CLMUL (`FastMulDiv8Slim`), dual-mode BIO/PIO engine with external interrupts, hardware UART, windowed Watchdog Timer (WDT), and 10-bit Sigma-Delta DAC / PWM + 1-bit Sigma-Delta ADC assist peripherals.

### Variant A4 (`Config S`) — Word-0 Non-Aborting Early-Restart Toggle & Silicon-Hardened Architecture

- **Software-Gated Word-0 Non-Aborting Early-Restart (`QSPI_CFG[13]` = `earlyRestartEn`):**
  - **Mode 0 (`QSPI_CFG[13] = 0`, reset default on both cold & WDT warm reset):** Deterministic blocking Word-0 `128 B` line fill (`565` cyc Quad `0xEB` miss) with zero speculative line-abort thrashing, passing 100% unmodified e-reader firmware with `0` `epd_dc_errs` (`2,044,232` total cycles, `2.0×` fewer PSRAM reads via `STREAM_HOLD`).
  - **Mode 1 (`QSPI_CFG[13] = 1`, software opt-in via `qspi_set_early_restart(1)`):** Resumes instruction execution as soon as the demanded word arrives from QSPI Flash (`70` cyc Quad `0xEB` miss-to-resume, **`8.07×` faster**) while non-abortingly streaming words `0..31` into SRAM in the background so mid-line jumps, backward loops, RVC 32-bit straddles (`0x..7E`), and D-side Flash `.rodata` accesses commit cleanly with zero Flash thrashing.
- **Continuous Prefetch-on-Prefetch-Hit:** Speculatively chains sequential `128 B` I-Cache line prefetches across continuous linear code (`L0 → L1 → L2 → L3 → L4`) without stalling on back-to-back line crossings.
- **Byte-Accurate QSPI `STREAM_HOLD` & Posted PSRAM Stores:** Keeps `CS0#`/`CS1#` asserted across consecutive sequential Flash/PSRAM reads (`8.06×` faster `LBU`, `5.39×` faster `LHU`, `3.18×` faster `LW`), with hardware-enforced **APS6404L 1 KB page-boundary auto-exit**, **`t_CEM <= 8 µs` (`cemCnt`) auto-release** (`<= 128` cycles max CS1# low), and automatic `WFI` stream drain before clock-gated sleep.
- **Out-of-the-Box Stock TT Demo-Board UART (`IO_CFG.uartRxSel = 3`):** Hardware reset defaults to `UART_RX = ui_in[3]` and `UART_TX = uo_out[4]` (`IO_CFG.uoFunc[0] = 1`), matching the stock Tiny Tapeout RP2040/RP2350 USB-UART bridge out of the box with zero boot-strap collision on `ui_in[1]` or `ui_in[7:6]`. Systems using `ui_in[3]` for `BIO-Bus8 BCLK` can switch `IO_CFG.uartRxSel = 4` (`ui_in[4]`) in one register write.
- **Compact Pulsed-ICG Latch Stack (`A4_SPLIT686`):** `1,268` architectural FFs lowered to `686` `sg13cmos5l_dlhrq_1` latches + `658` DFFs + `56` ICGs (`31/31` reset-gated latch ICGs, `0` inverted latches, `0` cascaded ICGs) on a 4-metal (`Metal1`–`Metal4`, zero `TopMetal1`) floorplan (`10/10` continuous `VPWR==VGND` Metal4 BPins), formally proved `100%` equivalent (`1,403/1,403` POs `ABC cec -n`) to Lean 4.38 RTL.

## How to test

1. Select the desired boot mode via `ui_in[7:6]` before releasing `rst_n`:
   - `2'b00`: Stock QSPI Flash/PSRAM Pmod on `uio[7:0]` (recommended default)
   - `2'b01`: Split QSPI (`CS0#/SCK/CS1#` on `uo_out[2:0]`, `SD[3:0]` on `uio[3:0]`)
   - `2'b10`: 1-bit SPI Flash (`uo_out[3:0]` + `ui_in[0]`, freeing all `uio[7:0]` for `BIO-Bus8`)
   - `2'b11`: Safe-Boot (uncached 1-bit SPI, `u_sram` bypassed, `uio[7:0]` locked)
2. Hold `ui_in[3] = 1` (UART RX idle HIGH), `ui_in[5] = 0` (`FAULT_IN` inactive), and `ui_in[7:6]` static for `>= 10` clock cycles after releasing `rst_n`.
3. Apply a `50 MHz` clock on `clk`, assert `ena = 1`, hold `rst_n = 0` for `>= 12` cycles, then release `rst_n = 1`.
   - **Project-Selection Rule:** Always assert `rst_n = 0` when enabling `ena = 0 -> 1` (never raise `ena` without a reset pulse) so `bootPort` latches the intended `ui_in[7:6]` strap cleanly.
   - **Shared QSPI Pmod Sanitization:** If switching from another QSPI project without power-cycling, hold `rst_n = 0` (`uio_oe == 8'h00`) and send `0xFFFF` (16 clocks) + separate `0x66` -> `CS#` HIGH -> `0x99` reset frames on `CS0#`/`CS1#` (and `0xF5` QPI exit on `CS1#`) before releasing reset.
4. To benchmark or enable Word-0 early-restart in firmware, write `QSPI_CACHE_CFG |= QSPI_EARLY_RESTART` (`bit 13`, `0x00800020`). Both cold reset and WDT warm reset cleanly restore `QSPI_CFG[13] = 0`.

## External hardware

- **QSPI Flash + PSRAM Pmod (`W25Q128JV` + `APS6404L`):** Connect to `uio[7:0]` (stock boot mode `2'b00`). Ensure a weak pull-up (`10–100 kΩ`) on `uio[2]` (`MISO`) when running without a Pmod attached so unpopulated fetches fail-closed cleanly (`0` X-states).
- **USB-UART Bridge:** Works out-of-the-box with the stock Tiny Tapeout demo-board USB-UART (`uo_out[4]` = `UART_TX`, `ui_in[3]` = `UART_RX`, hardware default `uartRxSel = 3`, `115200` baud @ `50 MHz` with `baudDiv = 434`). Alternate `ui_in[4]` RX is selectable via `IO_CFG.uartRxSel = 4` (drive target pin idle HIGH before switching).
- **Board Decoupling (`50–70+ MHz` Operation):** Place `100 nF + 1 nF` MLCC bypass capacitors directly at the QFN-64 `VDD`/`GND` pins (`L_pkg <= 1.0 nH`) to suppress shuttle package resonance under burst switching.
- **Mixed-Signal ΣΔ-DAC / ΣΔ-ADC Carrier Note (TT Demo-Board 7-Segment LED Shunt):** On standard Tiny Tapeout demo boards, onboard 7-segment LEDs (`~330–470 Ω` to GND) are hardwired to `uo_out[7]` (10-bit ΣΔ-DAC) and `uo_out[6]` (1-bit ΣΔ-ADC feedback), which will shunt analog levels. Buffer `uo_out[7]` / `uo_out[6]` through a rail-to-rail CMOS gate (e.g., `74LVC1G17`) before attaching an analog RC filter/integrator, or use an unpopulated carrier.
- **Multi-Chip `BIO-Bus8` Wired-AND `BCLK`:** When chaining multiple chips on `BIO-Bus8`, connect an external Schottky diode or NMOS open-drain FET per chip on `uo_out[5]` with a shared `2.2–4.7 kΩ` pull-up resistor to `ui_in[3]`, and set `IO_CFG.uartRxSel = 4` if UART RX is used simultaneously.
