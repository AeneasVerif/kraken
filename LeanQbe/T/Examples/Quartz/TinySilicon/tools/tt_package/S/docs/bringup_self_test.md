# `TTIHP27a` Silicon Bench Bring-Up Self-Test ROM & Lab Checklist (`Patch 09 split685 + ui_in[3]`)

**Target Silicon:** `tt_um_tv0bio_harvard` (`TV0Bio-Harvard`, `4×2` Unified Fast-Memory `Patch 09 split685`, `ihp-sg13cmos5l`)
**Pre-Built Flashable ROM Artifacts (Verified in Gate-Level Simulation):**
- Stage 0 SRAM-Free Safe-Boot Heartbeat: `demos/bringup_self_test/bringup_stage0_safeboot.hex`
- Full 5-Stage Bring-Up Self-Test ROM: `demos/bringup_self_test/bringup_self_test.hex` (`Stage 3 Golden CRC32 = 0xA2293E31`)
- Generator: `demos/bringup_self_test/gen_bringup_rom.py`

---

## 1. Pinout, Boot Straps, & Bench Equipment Setup

### Tiny Tapeout Pin Map (`bootPort = 2'b00` Stock QSPI PMOD & `2'b11` Safe-Boot)

| TT Pin | Direction | `bootPort = 00` (Normal Bring-Up) | `bootPort = 11` (Safe-Boot, SRAM-Free) | Notes / Bench Probe |
|---|---|---|---|---|
| `clk` | In | `1 MHz → 50+ MHz` (sweepable duty `50/50`, `40/60`, `35/65%`) | `1 MHz → 10 MHz` | Use RP2040/RP2350 or bench pulse generator |
| `rst_n` | In | Active-LOW async assert (`2`-FF + `3`-FF `rstSync` release) | Active-LOW async assert | Hold LOW `>= 1 µs` while setting `ui_in[7:6]`; hold `ui_in[7:6]` stable `>= 10` clock cycles after release! |
| `ena` | In | `1` (project selected in TT mux) | `1` | Always pulse `rst_n = 0` when asserting `ena = 0 -> 1` |
| `ui_in[7:6]` | In | `2'b00` (`bootPort = 00`, Stock QSPI + Early-Restart I-Cache + DTCM) | `2'b11` (`bootPort = 11`, Uncached 1-bit SPI, `u_sram` bypassed) | Latched **5–6 clock cycles** after `rst_n` rises; hold stable **`>= 10` clock cycles** after release |
| `ui_in[5]` | In | `0` (SafeGuard external fault inactive) | `0` | Pull-down `10 kΩ` |
| `ui_in[4]` | In | `BIO_IN[4]` / Alternate `UART_RX` (`uartRxSel = 4`) | `0/1` | Use `uartRxSel = 4` on `BIO-Bus8` or carrier boards that assign `ui_in[3]` to `BCLK`/`WAKE#` |
| `ui_in[3]` | In | `1` (**Hardware default `UART_RX`, `uartRxSel = 3`**, stock TT Demo-Board USB-UART Option A!) | `1` | Zero boot-strap collision with `ui_in[1]`; hold idle HIGH (`1`) at reset |
| `ui_in[2]` | In | `ADC` comparator input (default) / `BIO_IN[2]` | `0` | `qAdcAssist` feedback sense |
| `ui_in[1]` | In | `BIO_IN[1]` / `EXTI` | `0` | Completely free (no UART RX collision) |
| `ui_in[0]` | In | `BIO_IN[0]` (`SPI MISO` in `bootPort = 10`) | `0` | — |
| `uo_out[7:0]` | Out | **Stage code LEDs / logic analyzer** (`uoFunc = 0`, `BIO-Light`); **`uo_out[4] = UART_TX`** (`uoFunc[0] = 1`); `uo_out[7]` = 10-bit ΣΔ-DAC/PWM, `uo_out[6]` = 1-bit ΣΔ-ADC fb, `uo_out[5]` = `BIO-Bus8` `BCLK` out | **Heartbeat pattern** (`0x55 → 0xAA → walking-1 → 0x8E`) | Probe with logic analyzer *(see ΣΔ buffer note below)* |
| `uio[0]` | Out | `CS0#` (Flash `W25Q128JV` chip select; held LOW across `STREAM_HOLD`) | `CS0#` | Hi-Z (`uio_oe=0`) while `rst_n=0` or `ena=0` |
| `uio[1]` | I/O | `SD0` / `MOSI` | `SD0` / `MOSI` | Stock TT QSPI PMOD |
| `uio[2]` | I/O | `SD1` / `MISO` | `SD1` / `MISO` | **Populate weak pull-up (`10–100 kΩ`) if Pmod unattached!** |
| `uio[3]` | Out | `SCK` (`clk/4` at boot `slowDiv=1`, `clk/2` when `slowDiv=0`) | `SCK` (`clk/4`) | Check clean edges, `0` glitches |
| `uio[4]` | I/O | `SD2` / `WP#` (driven HIGH during `0x03` read) | `SD2` / `WP#` | Stock TT QSPI PMOD |
| `uio[5]` | I/O | `SD3` / `HOLD#` (driven HIGH during `0x03` read) | `SD3` / `HOLD#` | Stock TT QSPI PMOD |
| `uio[6]` | I/O | `CS1#` (`APS6404L` PSRAM; auto-releases on 1 KB wrap & `t_CEM <= 8 µs`) / `BIO[6]` | Locked | Check R7 CS# mutex (`0` overlap with `CS0#`/`CS2#`) |
| `uio[7]` | I/O | `CS2#` (`RAW_SPI`) / `BIO[7]` | Locked | Check `rawCsHold=1` unbroken multi-byte frame |

### Hardware Interfacing Notes
- **TT Demo-Board 7-Segment LED Shunt (ΣΔ-DAC / ΣΔ-ADC):** Standard TT demo boards wire `uo_out[7:0]` directly to onboard 7-segment LEDs (`~330–470 Ω`), shunting analog current on `uo_out[7]` (10-bit ΣΔ-DAC) and `uo_out[6]` (1-bit ΣΔ-ADC feedback). Insert a clean rail-to-rail CMOS buffer (e.g., `74LVC1G17`) before the external RC filter/integrator, or use an unpopulated carrier.
- **`BIO-Bus8` Wired-AND `BCLK`:** Connect `uo_out[5]` to `ui_in[3]` via an external Schottky diode or open-drain NMOS wired-AND with a `2.2–4.7 kΩ` pull-up; set `IO_CFG.uartRxSel = 4` if UART RX is used alongside `BIO-Bus8`.
- **RP2350 ETR Demo Board:** Always use `ttboard` MicroPython abstractions (`tt.uio_in`, `tt.ui_in`, `tt.uo_out`) rather than hardcoded raw GPIO numbers (`uio[7:0]` shifts `+4` on RP2350 ETR).

---

## 2. Escalating Bring-Up Sequence & Pass/Fail Checklist

### Stage 0 — QSPI Pmod Sanitization, Slot-Differential Leakage, Reset Hi-Z, & SRAM-Free Safe-Boot
- [ ] **0.0 RP2040/RP2350 QSPI Pmod Sanitization Prelude (MANDATORY When Switching Projects Without Power-Cycle!):**
  While holding `rst_n = 0` (verify `uio_oe == 8'h00` Hi-Z):
  1. **`CS0#` (`uio[0]`, `W25Q128JV` Flash):** Drive `CS0# = 0`, clock **`0xFFFF`** (`16` clocks with `SD[3:0] = 4'hF`) to exit Continuous Read Mode, deassert `CS0# = 1`. Issue **`0x66`** in one `CS0#` frame, toggle `CS0#` HIGH (`>= t_SHSL`), issue **`0x99`** in a second separate `CS0#` frame, wait `>= 30 µs` (`t_RST`).
  2. **Verify `W25Q128JV` Quad Enable (`SR2.QE`):** Wait `>= 5 ms` (`t_PUW`) after power-up; read SR2 (`0x35`) and confirm `SR2.QE (bit 1) == 1`.
  3. **`CS1#` (`uio[6]`, `APS6404L` PSRAM) & `CS2#` (`uio[7]`):** Wait `>= 150 µs` (`t_PU`); clock **`0xF5`** (Exit QPI 4-4-4) in quad framing (`2` SCLKs: `0xF`, `0x5`), deassert `CS1# = 1`; issue separate `0x66` -> `CS#` HIGH -> `0x99` frames, wait `>= 30 µs`.
  4. Release host `uio[7:0]` drivers back to Hi-Z before asserting `rst_n = 1` (keep `ui_in[7:6]` stable `>= 10` cycles!).
- [ ] **0.1 Power-On Leakage (`IDDQ`, IHP `no_power_gating` Slot-Differential Check):**
  - `VDD = 1.20 V` (`20 mA` limit), `clk = 0 Hz`, `rst_n = 0`.
  - Pass: `I_VDD(our tile, 0 Hz) < 10 mA` AND `|I_VDD(our tile, 0 Hz) - I_VDD(factory-test slot, 0 Hz)| <= 50 µA`.
- [ ] **0.2 Async Reset Tri-State Safety (`clk` stopped):** Verify `uio_oe == 8'h00` (`CS0#/CS1#/CS2#` pulled HIGH).
- [ ] **0.3 Safe-Boot Heartbeat (`bootPort = 11`):** Flash `bringup_stage0_safeboot.hex`, set `ui_in[7:6] = 2'b11`, `f_clk = 1 MHz → 50 MHz`, release `rst_n = 1`. Verify exact `uo_out` sequence `0x55 → 0xAA → 0x01 → 0x02 → 0x04 → 0x08 → 0x10 → 0x20 → 0x40 → 0x80 → 0x8E`.

### Stage 1 — Full Self-Test Boot, CSRs, & Out-of-the-Box `ui_in[3]` UART (`0x01 → 0x10`)
- [ ] **1.1 Stage `0x01` (Early-Restart Cold Boot):** With `bootPort = 00`, single active-line Early-Restart `4×128 B` I-Cache begins executing instruction 0 in `~260` cycles (`8.13×` faster than full-line fill!). Verifies `mimpid == 0x54563048 ("TV0H")`, `misa == 0x40001014`, `QSPI_CACHE_CFG == 0x0002`, `IO_CFG[20:19] == 2'b00`, and hardware default `IO_CFG[5:3] == 3'b011` (`uartRxSel = 3` on `ui_in[3]`).
- [ ] **1.2 Stage `0x10` (UART Loopback & External `ui_in[3]` Async RX):** Exercises internal loopback at `baudDiv = 4 / 16 / 49`, then supports stock TT Demo-Board USB-UART (`ui_in[3]` = RX, `uo_out[4]` = TX) at `baudDiv = 434` (`115200` baud @ `50 MHz`) with **zero `IO_CFG` pinmux override required**.

### Stage 2 — `u_sram` March-C + Exhaustive `A_BM[0..31]` Byte-Mask Stress (`0x20`)
- [ ] Exercises full `512 B` DTCM (`u_sram[128..255]`) March-C + back-to-back `SB` lane-3 (`A_BM[31:24]`) ↔ lane-0 (`A_BM[7:0]`) + `SH`/`LB`/`LH` sign/zero-extension across `VDD = 1.05 V → 1.35 V` and `f_clk = 5 → 50+ MHz`.

### Stage 3 — `685`-Latch `dlhrq_1` Duty-Cycle Sweep + 8-Cycle MulDiv + Bitmanip/Zicond CRC (`0x30`)
- [ ] Hammers all `685` `dlhrq_1` latches (`480` GPR + `157` MMIO/BIO/IRQ/pinmux + `48` `icTag0..3`), `FastMulDiv8Slim`, and `Zba`/`Zbb`/`Zbs`/`Zbkb`/`Zbkc`/`Zicond` against **`Golden CRC32 = 0xA2293E31`**.
- [ ] Verify `0x8E` PASS at `50/50%`, `40/60%`, and `35/65%` asymmetric clock duty cycles.

### Stage 4 — Early-Restart `0xEB` + `STREAM_HOLD` + `WFE` + Hardware-Safe `WDT` (`0x40 → 0x8E`)
- [ ] Exercises Quad `0xEB` Early-Restart cross-128B-line jumps (`7.18×` miss resume: `83` cycles), `FENCE.I`, byte-accurate QSPI `STREAM_HOLD` (`8.06×` `LBU`, `5.39×` `LHU`, `3.18×` `LW`, APS6404L 1 KB page-wrap & `t_CEM <= 8 µs` auto-release), `WFE` sleep/wake retention, and WDT valid-pet + warm-reset safety.
- [ ] Final pass banner: `uo_out[7:0] == 0x8E` (`0xEE` = assertion fail).

---

## 3. Diagnostic Stage Code Decode Table (`uo_out[7:0]`)

| Code | Meaning | First Suspect if Stuck / Halted with `0xEE` |
|---|---|---|
| `0x00` | Never executed first instruction | Check `ena=1`, `rst_n=1`, `CS0#`/`SCK` toggling, Flash @ `0x000000`, try `bootPort=11` Safe-Boot |
| `0x01` | Entered Stage 0 (`CSR`/`bootPort`/`uartRxSel=3`) | Check `ui_in[7:6] == 2'b00` held `>= 10` cyc across `rst_n` release |
| `0x10` | Entered Stage 1 (Quad QSPI + UART loopback) | Check `W25Q128JV` `SR2.QE=1` or try `qRxLate=1` |
| `0x20` | Entered Stage 2 (`u_sram` March-C + `A_BM`) | `VDD` droop or Fast-corner hold (check `VDD` sweep) |
| `0x30` | Entered Stage 3 (`685`-latch + MulDiv/Bitmanip CRC) | Duty-cycle borrow or setup `Fmax` ceiling |
| `0x40` | Entered Stage 4 (I-Cache `FENCE.I` + `WFE` + `WDT`) | `WFE` wakeup or `icTag` retention |
| **`0x8E`** | **ALL STAGES PASSED!** | Silicon healthy at tested `(VDD, f_clk, duty)` point |
| `0xEE` | **Assertion failure (HALT)** | Check preceding `uo_out` stage code |

---

## 4. Lab Bring-Up & Hardware Guidelines (`Patch 09` Updated)

1. **`WDT_CFG.winHi = 0x00` Hardware-Safe (Bring-Up Caveat #4 Eliminated in `Patch 09`!):**
   - Thanks to single active-line Early-Restart (`~260` cycles to first instruction on cold 1-bit `0x03` boot vs `4,224` cycles previously), even the shortest possible watchdog window **`WDT_CFG.winHi = 0x00` (`4,080` cycles)** completes warm-reset boot, checks `CSR 0x7C0[0]`, and pets/disables the WDT with **`> 3,000` cycles to spare** (live-verified in `memory_turbo_uart3` Corner 9!).
2. **`ena = 0 -> 1` Project Selection MUST Include a `rst_n` Pulse:**
   - Always assert `rst_n = 0` when selecting `ena = 1` and hold `ui_in[7:6]` stable (`>= 10` cycles) across `rst_n: 0 -> 1` so `bootPort` never latches stale shuttle-bus values from a deselected cycle.
3. **Weak Pull-Up on QSPI `MISO` (`uio[2]`) When Unpopulated:**
   - Enable a weak pull-up (`10–100 kΩ`) on `uio[2]` whenever no QSPI Flash Pmod is attached so unpopulated fetches observe `0xFF` and fail-closed cleanly (`CS0# = 1`, `sram_men = 0`, `0` X-states).
4. **PCB Decoupling for `50–70+ MHz` Operation:**
   - Place **`100 nF + 1 nF` MLCC bypass capacitors** directly at the QFN-64 `VDD`/`GND` pins (`L_pkg <= 1.0 nH`) to stay well clear of the `79.6 MHz` shuttle package resonance under worst-case switching bursts.
5. **APS6404L PSRAM `t_CEM <= 8 µs` & 1 KB Wrap Hardware Safety:**
   - `Patch 09` `STREAM_HOLD` automatically deasserts `CS1#` on every 1 KB page boundary and whenever `cemCnt >= 127` (`<= 128` cycles max `CS1#` low = `2.56 µs` @ `50 MHz`), and drains cleanly before `WFI` sleep. Always enable `quadEn = 1` before issuing 32-bit PSRAM transfers at `f_clk <= 32 MHz`.
