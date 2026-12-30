# `TTIHP27a` (`tt_um_tv0bio_harvard`, Pass-5D `1,264`-FF) Hardware, Firmware SDK, & Lean 4 Proof Infrastructure Specification

**Target Silicon:** `tt_um_tv0bio_harvard` (`TV0Bio-Harvard`, Locked Pass-5D `A1+A2+B+C(bioHiEn)+F+D0+D1`, `1,264` Pure-FFs = `171` Always-On + `1,093` Clock-Gated, `0` Latches, `1× RM_IHPSG13_1P_256x32_c2_bm_bist` 1 KB 1P SRAM)
**Target Shuttle / PDK:** `TTIHP27a` (`ihp-sg13cmos5l`, 4-Metal `diet14_v2` PDN) & `ihp-sg13g2` (5-Metal)
**Primary Sources Verified (Read-Only):**
- `/usr/local/google/home/andreser/kraken/leanqbe/main` (commit `1d85b1e3f`) — `LeanQbe/T/Examples/Quartz/TinySilicon/Tv0BioHarvard/{PeriphsHarvard,QspiHarvard,MixedSigHarvard,WfePatAon,SocHarvard,CoreHarvard,ICacheHarvard,SpecHarvard,KrakenHarvardRefinement,SocHarvardTraceBridge}.lean`
- `demos/sdk/{tv0bio.h,tv0bio.ld,crt0.S,compiler_rt.c,build_fw.py}`, `demos/sim/{sim_cells.v,qspi_flash_model.sv,uart_rx_mon.sv}`, `demos/run_demo_suite.py`
- `tools/reports/{silicon_risk_s1_s5_summary.md,pass5d_dual_pdk_signoff_summary.md}`
- Prebuilt Lean `4.38.0-nightly-2026-12-07` `.olean` cache in `/usr/local/google/home/andreser/kraken/leanqbe/wt/feat-tv0bio-harvard-pass5d-l438` (commit `e78a987bb`, verified `diff -rq` bit-identical to `main` across all `Tv0BioHarvard/*.lean` RTL & proofs).

---

## 1. Top-Level Architecture, FF Budget, & Tiny Tapeout Port Interface

### 1.1 Physical Verilog Top-Level Signature (`tt_um_tv0bio_harvard`)

```verilog
module tt_um_tv0bio_harvard (
  input  wire [7:0] ui_in,    // 8 dedicated digital inputs (2-FF AON-synced in WfePatAon; raw ui_in[0] MISO in bootPort=10, raw ui_in[7:6] reset CS# guard)
  output wire [7:0] uo_out,   // 8 dedicated digital outputs (BIO / UART_TX / Status / QSPI split / BIO-9..11 / DAC-PWM / ADC-FB)
  input  wire [7:0] uio_in,   // 8 bidirectional inputs (2-FF AON inverted uioLowSync1/2 for BIO/EXTI/WFE; raw uio_in for QSPI RX)
  output wire [7:0] uio_out,  // 8 bidirectional outputs
  output wire [7:0] uio_oe,   // 8 bidirectional output-enables (1=drive, 0=Hi-Z; T2-gated to 0x00 on !rst_n || !ena || preStrap)
  input  wire       ena,      // Tiny Tapeout tile select (active-HIGH; never drop 1->0->1 without rst_n=0, see S4-VULN-1)
  input  wire       clk,      // Root clock (recommended 48.0 MHz off-notch; 49.152 MHz audio; 80.0 MHz sg13g2 high-speed)
  input  wire       rst_n     // Active-LOW async reset (3-FF AON release synchronizer rstSync; async clear on gated bank)
);
```

### 1.2 Locked `1,264` Pure-FF State Partition (`tv0HarvardSocStateTy`, Zero Padding, Zero Latches)

| Clock Bank | Submodule / Field | Pure-FFs | Bit Range | Role |
| :--- | :--- | :---: | :---: | :--- |
| **Always-On (`clk`)** | `wfe` (`qWfePatAon`) | `103` | `[1263:1161]` | 3-FF `rstSync`, WFE `sleepQ`/`clkEnQ`, 24b `wakeTarget`, 20b `deadlinePeriod`, `wakePinMask`, 2-FF `uiSync1/2`+`uiPrev`, inverted 2-FF `uioLowSync1/2`, 4b `wakeCause` |
| **Always-On (`clk`)** | `timer` (`qTimerWdtOnly`) | `68` | `[1160:1093]` | Pipelined `16b+16b` (`cntHi`/`cntLo`/`loWrapQ`) 32-bit cycle counter + 16b `wdtCnt` + T3 sticky windowed WDT |
| **Subtotal AON** | — | **`171`** | **`[1263:1093]`** | **13.5% Always-On (live during WFE sleep & reset release)** |
| **Gated (`gclk`)** | `core` (`qTv0CoreHarvardShared`) | `544` | `[1092:549]` | `15×32` GPRs (`x1..x15`), 31b `pcHi`, `halted`, 11b `bioOut` (`BIO-9..11`), 8b `bioDir`, 8b `bioMask`, `qwaitReq`/`qwaitMsk` |
| **Gated (`gclk`)** | `mul` (`qFastMulDiv8SlimPost`) | `110` | `[548:439]` | Adder-free 8-cycle radix-16 `MUL*`/`CLMUL*` + 32-cycle `DIV*`/`REM*` sharing Core's `qHcAdder36Cin` |
| **Gated (`gclk`)** | `qspi` (`qQspiHarvard`) | `92` | `[438:347]` | Hardened 1b/4b Flash+PSRAM+RawSPI (`sckOutQ`, `cs0/1/2ActQ`, 24b `addrReg`, 32b `dataReg`, 4b `state`, burst counters) |
| **Gated (`gclk`)** | `icache` (`qICacheHarvard`) | `70` | `[346:277]` | Split-1K `4×128B` I-Cache (`4×12b` tags + `4b` valid) + Prefetch-on-Miss-Only + `512 B` D-TCM arbiter |
| **Gated (`gclk`)** | `uart` (`qUartFifo12`) | `64` | `[276:213]` | 12b baud 8N1 TX/RX + `1×8` RX buffer + `rxPrev` falling-edge detector + internal TX→RX loopback |
| **Gated (`gclk`)** | `irq` (`qIrqSdtrigCtrl`) | `47` | `[212:166]` | Vectored M-mode IRQ (`15b mtvecBase`, `20b mepcHi`, `3b mie`, `3b mcause`, `MIE/MPIE`), SW `EBREAK` `dbgEn`, W1C `0x7C0` |
| **Gated (`gclk`)** | `pinmux` (`qPinmuxIoCfg`) | `29` | `[165:137]` | `bootPort[1:0]`, `bootSampled`, `bootReady`, `uoFunc`, `uartRxSel`, `faultInSel`, `uioBioEn`, `bioInSrc`, `ioLock`, `IO_CFG[27:21]` |
| **Gated (`gclk`)** | `fbuf` (`FetchBufState`) | `18` | `[136:119]` | 16b `hi16` upper-halfword buffer + `valid` + `pend` (reuses SRAM `A_DOUT` as free 32b next-word latch) |
| **Gated (`gclk`)** | Top pipeline & cfg regs | `65` | `[118:54]` | `fsm[2:0]`, `irStrad`, `mmioOffQ[3:0]`, `irWordHi[29:0]`, `irIsComp`, `irValid`, `uartBaud[11:0]`, `uartLoopback`, `qspiCfg[7:0]`, `cacheCfg[3:0]` |
| **Gated (`gclk`)** | `extiPend` | `8` | `[53:46]` | Sticky first-assertion freeze latch for masked active-low `uio` EXTI events |
| **Gated (`gclk`)** | `mixed` (`qMixedSigHarvard`) | `46` | `[45:0]` | `qDacPwm10` (`24` FFs) + `qAdcAssist` (`22` FFs) |
| **Subtotal Gated** | Behind `sg13cmos5l_lgcp_1` | **`1,093`** | **`[1092:0]`** | **86.5% Clock-Gated (stutters bit-exact when `clk_en = 0`)** |
| **Total** | **`tt_um_tv0bio_harvard`** | **`1,264`** | **`[1263:0]`** | **+ 1× `RM_IHPSG13_1P_256x32_c2_bm_bist` (`256×32` = `1 KB` SRAM)** |

### 1.3 ISA & Microarchitecture Summary
- **ISA (`-march=rv32emc_zcb_zba_zbb_zbs_zbkb_zbkc_zicond_zifencei -mabi=ilp32e`):**
  - `RV32EC` (`x0..x15` GPRs, 16-bit compressed `C`) + **all 11 ratified `Zcb` ops** (`c.lbu`, `c.lhu`, `c.lh`, `c.sb`, `c.sh`, `c.mul`, `c.zext.b`, `c.sext.b`, `c.zext.h`, `c.sext.h`, `c.not`)
  - Full `RV32M` (`8`-cycle `MUL/MULH/MULHSU/MULHU`, `32`-cycle non-trapping `DIV/DIVU/REM/REMU`)
  - Full `Zbb 1.0` (all 18 ops), `Zba` (`sh1add/sh2add/sh3add`), `Zbs` (`bset/bclr/binv/bext` + imm), `Zbkb` (`brev8`, zero-gate `zip`/`unzip`, `pack`/`packh`), `Zbkc` (`8`-cycle `clmul`/`clmulh`; `clmulr` intentionally excluded), `Zicond` (`czero.eqz/nez`), `Zifencei` (`fence`/`fence.i`)
  - M-mode `CSRRW/S/C[I]`, `MRET`, `WFI`, SW `EBREAK` debug trap, illegal-instruction fail-closed sticky `HALT`
  - Single-cycle `BIO-Light` (`x20..x25`) register-mapped programmable I/O
- **On-Chip SRAM (`1 KB` Split `RM_IHPSG13_1P_256x32_c2_bm_bist`):**
  - `SRAM[0..127]` (`512 B`): Direct-mapped **`4 × 128 B` I-Cache** (`4 × 12b` tags covering 2 MB XIP space; `icMode != 0` switches to hit-always I-TCM; `icFreeze = 1` pins lines and bypasses misses via 1-word uncached reads; Prefetch-on-Miss-Only next-line prefetcher).
  - `SRAM[128..255]` (`512 B`): Pure single-cycle **D-TCM** (`0x2000_0000 .. 0x2000_01FF`), supporting byte/halfword/word bit-masked writes (`A_BM`).
  - Foundry pin contract unconditionally proven: `A_DLY = 1'b1`, `A_BIST_{EN,MEN,WEN,REN} = 1'b0`, `A_MEN = icg_clk_en`.

---

## 2. Complete Pinout & Unified `IO_CFG` Pinmux Truth Table

### 2.1 Boot-Strap Sampling & Reset-Release Contention Protection (`qPinmuxIoCfg`)

1. **Strap Pins (`ui_in[7:6]`):** Sampled from 2-FF synchronized `uiSync2[7:6]` on the **first active clock cycle** after cold `rst_n` rises (`bootSampled: 0 -> 1`). Latched permanently into `bootPort[1:0]` until next cold `rst_n = 0` (survives WDT warm reset!). Read back at `IO_CFG[20:19]`.
2. **1-Cycle `bootReady` Settle Guard:** `bootReady` lags `bootSampled` by 1 cycle (`bootReadyN = bootSampled`), ensuring `bootPort` is 100% static before `uio_oe` can ever assert (eliminating `00 -> 11` Hamming-distance-2 CS# runt glitches).
3. **T2 Cold-Reset & Tile-Deselect Tri-State:** Whenever `!rst_n || !ena` (`padsOff`), `uio_oe = 8'h00` and `uio_out = 8'h00`. While `rst_n && ena && (!bootSampled || !bootReady)` (`preStrap`), `uio_oe = 8'h00` (Hi-Z) and `uio_out = 8'hC1`.
4. **R2 CRIT-3 Split/1-Bit Reset CS# Guard:** Driven from **raw** `ui_in[7:6]` (`rawStrap`): whenever `(!rst_n || !bootSampled || !bootReady)` AND `rawStrap ∈ {2'b01, 2'b10}`, `uo_out[2:0]` is forced to `3'b101` (`CS1#=1`, `SCK=0`, `CS0#=1`), preventing spurious Flash/PSRAM selects during reset!
5. **Safe-Boot `bootPort = 2'b11` Auto-Freeze:** When `uiSync2[7:6] == 2'b11` latches on reset release (and across WDT warm resets), `cacheCfg` is forced to `4'b0100` (`icFreeze = 1`), executing 1-word uncached XIP directly from Flash with zero SRAM dependency.

### 2.2 Complete Pinmux Truth Table by `bootPort` (`ui_in[7:6]`)

| Pin | `bootPort = 00` (Stock TT QSPI PMOD + Pass-5D `B`) | `bootPort = 01` (Split-Port Quad + 4b BIO) | `bootPort = 10` (1-Bit SPI + Full 8b BIO) | `bootPort = 11` (Safe-Boot SRAM-Free Stock QSPI) |
| :--- | :--- | :--- | :--- | :--- |
| **`uio[0]`** | **Flash `CS0#`** (T4-locked) | **QSPI `SD0`/MOSI** (locked) | **BIO[0]** (if `uioBioEn[0]=1`) | **Flash `CS0#`** (T4-locked) |
| **`uio[1]`** | **QSPI `SD0`/MOSI** (T4-locked) | **QSPI `SD1`/MISO** (locked) | **BIO[1]** (if `uioBioEn[1]=1`) | **QSPI `SD0`/MOSI** (T4-locked) |
| **`uio[2]`** | **QSPI `SD1`/MISO** (T4-locked) | **QSPI `SD2`/WP#** (locked) | **BIO[2]** (if `uioBioEn[2]=1`) | **QSPI `SD1`/MISO** (T4-locked) |
| **`uio[3]`** | **QSPI `SCK`** (T4-locked) | **QSPI `SD3`/HOLD#** (locked) | **BIO[3]** (if `uioBioEn[3]=1`) | **QSPI `SCK`** (T4-locked) |
| **`uio[4]`** | **QSPI `SD2`/WP#** (T4-locked) | **BIO[4]** (if `uioBioEn[4]=1`) | **BIO[4]** (if `uioBioEn[4]=1`) | **QSPI `SD2`/WP#** (T4-locked) |
| **`uio[5]`** | **QSPI `SD3`/HOLD#** (T4-locked) | **BIO[5]** (if `uioBioEn[5]=1`) | **BIO[5]** (if `uioBioEn[5]=1`) | **QSPI `SD3`/HOLD#** (T4-locked) |
| **`uio[6]`** | **`CS1#` (PSRAM_A / RawSPI)** — or **BIO[6]** iff `uioBioEn[6]=1 && qspiUioOut[6]=1` (`[R87-M1]`!) | **BIO[6]** (if `uioBioEn[6]=1`) | **BIO[6]** (if `uioBioEn[6]=1`) | **`CS1#` (PSRAM_A / RawSPI)** (T4-locked, `effUioBioEn=0`) |
| **`uio[7]`** | **`CS2#` (PSRAM_B / RawSPI)** — or **BIO[7]** iff `uioBioEn[7]=1 && qspiUioOut[7]=1` (`[R87-M1]`!) | **BIO[7]** (if `uioBioEn[7]=1`) | **BIO[7]** (if `uioBioEn[7]=1`) | **`CS2#` (PSRAM_B / RawSPI)** (T4-locked, `effUioBioEn=0`) |
| **`uo_out[0]`** | `baseUoLo4[0]` (`BIO[0]` or `status[0]`) | **Flash `CS0#`** (`1` in rst) | **Flash `CS0#`** (`1` in rst) | `baseUoLo4[0]` |
| **`uo_out[1]`** | `baseUoLo4[1]` (`BIO[1]` or `status[1]`) | **QSPI `SCK`** (`0` in rst) | **SPI `SCK`** (`0` in rst) | `baseUoLo4[1]` |
| **`uo_out[2]`** | `baseUoLo4[2]` (`BIO[2]` or `status[2]`) | **`CS1#` (PSRAM/Raw)** (`1` in rst) | **`CS1#` (PSRAM/Raw)** (`1` in rst) | `baseUoLo4[2]` |
| **`uo_out[3]`** | `baseUoLo4[3]` (`BIO[3]` or `status[3]`) | `baseUoLo4[3]` | **SPI `MOSI` (`SD0`)** | `baseUoLo4[3]` |
| **`uo_out[4]`** | `baseUo4` (**HW `UART_TX`** if `uoFunc[0]=1`) | `baseUo4` (**HW `UART_TX`** if `uoFunc[0]=1`) | `baseUo4` (**HW `UART_TX`** if `uoFunc[0]=1`) | `baseUo4` (**HW `UART_TX`** if `uoFunc[0]=1`) |
| **`uo_out[5]`** | **`BIO-9`** (`bioOut[8]` if `bio9En=1`) else `baseUoHi3[0]` | Same | Same | Same |
| **`uo_out[6]`** | **`adcFbOut`** (`adcFbEn=1`) > **`BIO-10`** (`bioOut[9]`, `bioHiEn=1`) > `baseUoHi3[1]` | Same | Same | Same |
| **`uo_out[7]`** | **`dacPwmOut && clkEn`** (`dacPwmEn=1`) > **`BIO-11`** (`bioOut[10]`, `bioHiEn=1`) > `baseUoHi3[2]` | Same | Same | Same |
| **`ui_in[0]`** | General input (2-FF synced) | General input (2-FF synced) | **SPI `MISO` (`SD1`)** (raw to QSPI + 2-FF synced) | General input (2-FF synced) |
| **`ui_in[1]`** | General input (resets `uiSync` HIGH!) | General input | General input | General input |
| **`ui_in[2]`** | Default **`qAdcAssist` input** (`pinSel=2`) | Default `qAdcAssist` input | Default `qAdcAssist` input | Default `qAdcAssist` input |
| **`ui_in[3]`** | General input (convention: `BIO-Bus8` `BCLK` in) | General input | General input (`BIO-Bus8` `BCLK` in) | General input |
| **`ui_in[4]`** | Default **HW `UART_RX`** (`uartRxSel=4`; resets `uiSync` HIGH) | Default HW `UART_RX` | Default HW `UART_RX` | Default HW `UART_RX` |
| **`ui_in[5]`** | Default **HW `faultIn`** (`faultInSel=5`; active-HIGH! Pull LOW if unused!) | Default HW `faultIn` | Default HW `faultIn` | Default HW `faultIn` |
| **`ui_in[7:6]`** | Boot strap **`2'b00`** (hold static across `rst_n` release; reusable after boot) | Boot strap **`2'b01`** | Boot strap **`2'b10`** | Boot strap **`2'b11`** |

> **Important Pinmux Notes for PCB Designers:**
> - **No `CS2#` in `bootPort = 01` or `10`:** Only `CS0#` (`uo_out[0]`) and `CS1#` (`uo_out[2]`) are routed out in Split-Quad (`01`) and 1-bit SPI (`10`) modes; `CS2#` (`uio[7]`) is only exposed in Stock QSPI (`00`) and Safe-Boot (`11`).
> - **`ui_in[5]` (`faultIn`) Default Active-HIGH:** At reset `faultInSel = 5`. Leaving `ui_in[5]` floating or HIGH immediately triggers `pinFaultIn`, waking WFE (`wakeCause[3]`), setting `0x7C0[1]` (`safeguardTripped`), and firing IRQ2 if `mie[2]=1`. Always tie/pull `ui_in[5]` LOW on the PCB unless used as an active-HIGH fault/E-stop input (or remap `faultInSel` in `IO_CFG`).
> - **`ui_in[4]` (`UART_RX`) Idle-HIGH:** Pull HIGH (or drive HIGH from host UART TX) when idle; `qUartFifo12` also includes an `rxPrev` falling-edge detector so a static LOW pin cannot continuously re-trigger `rxBusy` or stall `WFI`.
> - **`[R87-M1]` Board Rule for `bootPort = 00` Pass-5D `B` (`uioBioEn[7:6]`):** Enable `uioBioEn[6]` or `uioBioEn[7]` **ONLY** when no PSRAM/SPI slave is populated on `CS1#` (`uio[6]`) / `CS2#` (`uio[7]`), or when isolated via jumper/mux, because `stockEn6`/`stockEn7` do not gate on `flashCsN` and immediately return control to BIO-Light during `DESEL`.

### 2.3 `uoFunc[1:0]` Output Base Routing (`IO_CFG[1:0]`)

`statusBits[3:0] = {coreOut.halted, wfeOut.sleeping, timerOut.wdtTripped, uartOut.rxValid}`:

| `uoFunc` | `baseUoHi3` (`uo_out[7:5]` before `dac/adc/bioHi/bio9`) | `baseUo4` (`uo_out[4]`) | `baseUoLo4` (`uo_out[3:0]` before `bootPort=01/10`) |
| :---: | :--- | :--- | :--- |
| **`0`** (reset) | `bioOut[7:5]` | `bioOut[4]` | `bioOut[3:0]` |
| **`1`** (SDK default) | `bioOut[7:5]` | **HW `uartTx`** | `bioOut[3:0]` |
| **`2`** | `statusBits[3:1]` (`halted, sleeping, wdtTripped`) | `statusBits[0]` (`uartRxValid`) | `bioOut[3:0]` |
| **`3`** | `bioOut[7:5]` | **HW `uartTx`** | `statusBits[3:0]` |

---

## 3. Complete Address Space, MMIO Register Map, & CSR Map

### 3.1 Physical 32-Bit Memory Map (`SocHarvard.lean:935-948`)

| Region | Base Address | Size | Access | Backing Hardware / Behavior |
| :--- | :---: | :---: | :---: | :--- |
| **Flash XIP** | `0x0000_0000` | `2 MB` (`[23:21]=000`) | RX / RO | External SPI/QSPI Flash (`CS0#`, T4 hardware read-only!). Fetches cached in `4×128B` I-Cache (`SRAM[0..127]`); data loads perform uncached 1-word QSPI reads. Stores silently ignored. |
| **PSRAM_A** | `0x0040_0000` | `2 MB` (`[23:21]=010`) | RWX* | External SPI/QSPI PSRAM (`CS1#`, `0x03`/`0x02` 1-bit or `0xEB`/`0x38` Quad). 1-word uncached reads + zero-copy posted stores. (*No XIP fetch; data only.) |
| **MMIO** | `0x0080_0000` | `256 B` (`[23:21]=100`, `[20:8]=0`) | RW | 16 word-aligned registers at `+0x00..+0x3C` (decoded on `addr[5:2]`). |
| **D-TCM** | `0x2000_0000` | `512 B` (`[31:21]=0x100`, `[20:9]=0`) | RW | On-chip single-cycle `SRAM[128..255]` (byte/halfword/word masked writes via `A_BM`). Aliases across `[8:0]`. |
| **Unmapped** | All other | — | — | Loads return `0x0000_0000`; stores are no-ops. |

### 3.2 Complete MMIO Register Map (`MMIO_BASE = 0x0080_0000`)

| Offset | `mmioOff` | Name | Reset | Write Bitfields | Read Bitfields |
| :---: | :---: | :--- | :---: | :--- | :--- |
| `+0x00` | `0` | **`UART_DATA`** | `0x800` | `[7:0]` TX byte (launches 8N1 frame if `!txBusy`) | `[7:0]` RX byte (**POPS** `1×8` RX buf!), `[8]` `rxValid`, `[9]` `cnt`, `[10]` `rxOverrun`, `[11]` `txReady` |
| `+0x04` | `1` | **`UART_CTRL`** | `baud=8`, `lb=0` | `[11:0]` `baudDiv` (`0`→`1`; cycles/bit), `[12]` `loopback` (internal TX→RX), `[13]` `clrOverrun` (W1P) | Same 12-bit UART status as `+0x00` **WITHOUT popping RX!** |
| `+0x08` | `2` | **`CYCLE_CNT`** | `0` | Ignored | `[31:0]` Always-on 32-bit cycle counter (exact bit-for-bit match to `mcycle`/`x20`) |
| `+0x0C` | `3` | *(Reserved)* | `0` | Ignored | `0` |
| `+0x10` | `4` | **`WFE_CFG`** | `0` | `[0]` `sleepReq` (bounces to `MEM_WAIT` until `wfiReadyPre`!), `[1]` `wakeTimerEn`, `[2]` `deadlineWaitReq` (enables wrap-safe `lateArr` check), `[3]` `clearCause` (clears `wakeCause`+`deadlineMissed`), `[11:4]` `wakePinMask`, `[31:12]` `deadlinePeriod[19:0]` (`0`=one-shot) | `[0]` `sleeping`, `[1]` `wakeCause[0]` (timer/deadline), `[2]` `wakeCause[1]` (pinEdge/uioLow), `[3]` `wakeCause[2]` (WDT), `[4]` `wakeCause[3]` (fault), `[5]` `0`, `[6]` `deadlineMissed` |
| `+0x14` | `5` | **`WFE_TARGET`** | `0` | `[23:0]` 24-bit `wakeTarget` (compared vs `cycleCnt[23:0]`) | `0` |
| `+0x18`..`+0x1C` | `6..7` | *(Reserved)* | `0` | Ignored | `0` |
| `+0x20` | `8` | **`QSPI_CACHE_CFG`** | `0x0002` (`0x0102` if `bootPort=11`) | `[0]` `quadEn`, `[1]` `slowDiv` (`1`=`/4` SCK, `0`=`/2` SCK), `[2]` `rawSpiEn`, `[3]` `rawCs2Sel` (`0`=`CS1#`, `1`=`CS2#`), `[4]` `rawCpol`, `[5]` `rawCpha`, `[7:6]` `icMode` (`00`=I$, else I-TCM), `[8]` `icFreeze`, `[9]` `prefDis`, `[10]` *(RO)*, `[11]` `rxLate` (Flash/PSRAM + Pass-5D `F` `RAW_SPI CPHA=0`), `[12]` `rawCsHold` (Pass-5D `A1+A2`). *Write flushes `fbuf`.* | `[5:0]` `qspiCfg[5:0]`, `[9:6]` `cacheCfg[3:0]`, `[10]` `qspiBusyPre` (write or raw `DESEL`), `[11]` `rxLate`, `[12]` `rawCsHold` |
| `+0x24` | `9` | **`IO_CFG`** | `0x0160` (`uartRx=4`, `fault=5`) | **Cold-reset only (survives WDT warm reset!); frozen if `wdtLock \|\| ioLock`:** `[1:0]` `uoFunc`, `[2]` `0`, `[5:3]` `uartRxSel`, `[8:6]` `faultInSel`, `[16:9]` `uioBioEn[7:0]`, `[17]` `bioInSrc` (`0`=`uiSync2`, `1`=`uioSync2`), `[18]` `ioLock` (sticky!), `[20:19]` *(RO `bootPort`)*, `[21]` `adcFbEn`, `[22]` `dacPwmEn`, `[23]` `bio9En`, `[24]` `uioIrqEn`, `[25]` `uioWakeEn`, `[26]` `edgeSrcUio` (`D1`), `[27]` `bioHiEn` (`C`) | Exact readback of `[27:0]` (incl. RO `[20:19]` `bootPort`) |
| `+0x28` | `10` | **`RAW_SPI`** | `0` | Requires `rawSpiEn=1`. Launches SPI xfer on `CS1#`/`CS2#`, MSB-first from byte 0 (`wd[7:0]`). If `rawCsHold=0`: 8-bit (`sb/sh/sw`). If `rawCsHold=1`: width from store opcode (`sb`=8b, `sh`=16b LE, `sw`=32b LE)! | Blocks in `MEM_WAIT` until `qspi.state == IDLE`, returns LE byte-swapped RX data (`lbu`/`lhu`/`lw` matching `xferSize`) |
| `+0x2C` | `11` | **`WDT_CFG`** | `winHi=0xFF`, `en=0`, `lock=0` | **Always-On; `[23:0]` frozen once `wdtLock=1` (`wdtPet` stays active!):** `[0]` `wdtEnIn`, `[1]` `wdtLockIn` (sticky T3 lock; forces `wdtEn=1`, kills debug, freezes `IO_CFG`), `[15:8]` `wdtWinLoIn` (HW-clamped `<= winHi`), `[23:16]` `wdtWinHiIn`, `[24]` `wdtPet` (resets `wdtCnt`, or trips `earlyPet` if `wdtCnt < {winLo, 8'h00}`). Ticks every `16` sysclks (`cntLo[3:0]==0xF`). | `0` |
| `+0x30` | `12` | **`DAC_PWM_CFG`** | `0` | `[9:0]` `level` (`0..1023`), `[11:10]` `mode` (`00`=10b ΣΔ PDM, `01`=PWM `/1`, `10`=PWM `/16`, `11`=PWM `/256`), `[12]` `en` | `[9:0]` `level`, `[11:10]` `mode`, `[12]` `en`, `[15]` `outQ` (live output bit) |
| `+0x34` | `13` | **`ADC_CFG_RES`** | `pinSel=2` | `[0]` `go` (`1`=start `PREP0->PREP1->MEAS`, clr `res`/`done`; `0`=clean abort to `IDLE`, `fbOut=0`), `[1]` `divSel` (`0`=`/8`, `1`=`/16`), `[2]` `winSel` (`0`=`1024`, `1`=`4096`), `[5:3]` `pinSel` (`uiSync2[pinSel]`) | `[12:0]` `res` (`0..4096`), `[16]` `busy`, `[17]` `done`, `[18]` `fbOut`, `[19]` `divSel`, `[20]` `winSel`, `[23:21]` `pinSel` |
| `+0x38` | `14` | **`EXTI_PEND`** | `0` | `[7:0]` W1C clear mask on sticky first-assertion latch `extiPend` | `[7:0]` latched `extiPend`, `[15:8]` live `extiTrig = uioLowSync2 & effUioBioEn & bioMask` |
| `+0x3C` | `15` | **`SIM_ROI_CTRL`** | `0` | Silicon no-op (0 FFs); snooped by testbenches (`1`=ROI start, `2`=ROI stop, `0x8E`=PASS, `0xFF00\|err`=FAIL) | `0` |

### 3.3 Complete M-Mode CSR Map & Vectored Trap Table (`qIrqSdtrigCtrl`)

| CSR Addr | Name | Access | Reset | Bit Layout & Hardware Semantics |
| :---: | :--- | :---: | :---: | :--- |
| `0x300` | `mstatus` | RW | `0` | `[3]` `MIE`, `[7]` `MPIE`. Trap saves `MIE -> MPIE`, clears `MIE`; `MRET` restores `MPIE -> MIE`, sets `MPIE = 1`. |
| `0x301` | `misa` | RO | `0x4000_1014` | `RV32EC + M` (`MXL=1`, bits `M(12)`, `E(4)`, `C(2)`). |
| `0x304` | `mie` | RW | `0` | `[0]` timer/deadline (`wakeCause[0]`), `[1]` UART RX (`rxValid`), `[2]` fault/EXTI (`pinFaultIn \|\| (uioIrqEn && extiPend!=0)`). |
| `0x305` | `mtvec` | RW | `0` | `[20:6]` `mtvecBase` (64B-aligned in 2 MB XIP), `[0]` `mtvecVect` (`0`=direct, `1`=vectored `base + 4*cause`). |
| `0x341` | `mepc` | RW | `0` | `[20:1]` `mepcHi` (2-byte aligned in 2 MB XIP; `[0]=0`). |
| `0x342` | `mcause` | RW | `0` | `[2:0]` cause: **`0`**=Timer/Deadline, **`1`**=UART RX, **`3`**=Fault/EXTI, **`4`**=SW `EBREAK` Debug. |
| `0x344` | `mip` | RO | `0` | `[3:0]` `{sdtrigFire, pend2, pend1, pend0}` (priority: `4 > 3 > 1 > 0`). |
| `0x7A1` | `tdata1` | RW | `0` | `[4]` `dbgEn` (enables SW `EBREAK` trap; reads back `effDbgEn = rstN && !wdtLock && dbgEn`). **T3 Kill-Switch:** `wdtLock=1` unconditionally clears & blocks `dbgEn`! |
| `0x7C0` | `bringup_diag` | RW (W1C) | `0` (cold only) | **Survives WDT warm reset (`coldRstN` clear only)!** `[0]` `wdtFired`, `[1]` `safeguardTripped` (writing `1` to `[1]` also clears `WfePatAon.wakeCause[3]`). |
| `0xB00` / `0xC00` | `mcycle` / `cycle` | RO | `0` | Full 32-bit Always-On `timerCycleCnt`. |
| `0xF11`/`0xF12`/`0xF14` | `mvendorid`/`marchid`/`mhartid` | RO | `0` | Hardwired `0x0000_0000`. |
| `0xF13` | `mimpid` | RO | `0x5456_3048` | ASCII `"TV0H"` (`TV0Bio-Harvard`). |

*Standard SDK Vectored Table (`crt0.S` at `0x0040`, 64B-aligned):* `+0x00` `isr_timer_vec` (cause 0), `+0x04` `isr_uart_vec` (cause 1), `+0x08` `isr_default_vec` (cause 2), `+0x0C` `isr_fault_vec` (cause 3), `+0x10` `isr_sdtrig_vec` (cause 4).

---

## 4. Deep Dive: Pass-5D Subsystems (`BIO-Light`, `RAW_SPI`, `qwait`, Mixed-Signal, `WfePatAon`)

### 4.1 `BIO-Light` (`x20..x25`) & Dedicated Unmasked `BIO-9..11` (`CoreHarvard.lean:845-861`)

Accessed in a **single cycle** using normal RISC-V ALU instructions targeting architectural registers `x20..x25` (legal alongside `RV32E` `x0..x15`; registers `x16..x19` and `x26..x31` are illegal and trigger fail-closed `HALT`).

| Reg | Read Semantics (1 cycle) | Write Semantics (1 cycle) | SDK Helper / Raw `.word` (`a0=x10`) |
| :---: | :--- | :--- | :--- |
| **`x20`** | `cycleCnt[31:0]` (Always-On) | Sets `qwaitReq = 1`, `qwaitMsk = wbVal[3:0]` (stalls next `FETCH` until condition met!) | `bio_cycle()` (`0x000a0533`), `bio_qwait(m)` (`0x00050a33`) |
| **`x21`** | Atomic 24-bit **`{extiPend[7:0], uiSync2[7:0], pinBioIn[7:0]}`** (`pinBioIn` = `uioSync2` if `bioInSrc=1` else `uiSync2`) | **Masked write `[7:0]`:** `(bioOut[7:0] & ~bioMask) \| (wb[7:0] & bioMask)`<br>**UNMASKED write `[10:8]` (`BIO-9..11`):** `bioOut[10:8] <= wb[10:8]`! | `bio_read_in24()` (`0x000a8533`), `bio_write(v11)` (`0x00050ab3`) |
| **`x22`** | Zero-extended `bioOut[10:0]` | **Masked OR-set `[7:0]`:** `bioOut[7:0] \| (wb[7:0] & bioMask)`<br>**UNMASKED OR-set `[10:8]`:** `bioOut[10:8] \| wb[10:8]` | `bio_read_out()` (`0x000b0533`), `bio_set(m11)` (`0x00050b33`) |
| **`x23`** | Zero-extended `bioOut[10:0]` | **Masked AND-keep `[7:0]`:** `bioOut[7:0] & (wb[7:0] \| ~bioMask)`<br>**UNMASKED AND-keep `[10:8]`:** `bioOut[10:8] & wb[10:8]` | `bio_clr(keep11)` (`0x00050bb3`) — **`[R87-L2]`:** pass `BIO_HI_KEEP_MASK (0x700)` to avoid clearing `BIO-9..11`! |
| **`x24`** | Zero-extended `bioDir[7:0]` | `bioDir[7:0] <= wb[7:0]` (`1`=output, `0`=Hi-Z; open-drain invariant: keep `bioOut=0` and toggle `bioDir`!) | `bio_read_dir()` (`0x000c0533`), `bio_set_dir(d)` (`0x00050c33`) |
| **`x25`** | Zero-extended `bioMask[7:0]` (resets `0xFF`) | `bioMask[7:0] <= wb[7:0]` (masks `x21..x23` writes on `[7:0]`, AND gates `extiMask = effUioBioEn & bioMask` for `EXTI_PEND` / `WFE` / `qwait 0x7, 0xF`!) | `bio_set_mask(m)` (`0x00050cb3`) |

**`BIO-9 / BIO-10 / BIO-11` Mapping:**
- `BIO9_BIT = 1 << 8` (`bioOut[8]`) → `uo_out[5]` when `IO_CFG[23]` (`bio9En`) = `1`.
- `BIO10_BIT = 1 << 9` (`bioOut[9]`) → `uo_out[6]` when `IO_CFG[27]` (`bioHiEn`) = `1` and `IO_CFG[21]` (`adcFbEn`) = `0`.
- `BIO11_BIT = 1 << 10` (`bioOut[10]`) → `uo_out[7]` when `IO_CFG[27]` (`bioHiEn`) = `1` and `IO_CFG[22]` (`dacPwmEn`) = `0`.
- Enables **simultaneous 8-bit parallel data on `uio[7:0]` + 3 independent single-cycle control strobes** (e.g., Intel 8080 `WR#`/`RD#`/`A0`, HUB75 `CLK`/`LAT`/`OE#`, IEEE-488 GPIB `DAV#`/`NRFD#`/`NDAC#`, or E-Ink/display control signals) in `bootPort = 10`!

### 4.2 Hardened QSPI & Pass-5D `RAW_SPI` (`A1 + A2 + F`, `QspiHarvard.lean`)

- **Flash/PSRAM Protocol Compliance (R1/R6/R7/R8):**
  - Boots safely in 1-bit `0x03` SPI with `slowDiv = 1` (`/4` SCK) so any factory `W25Q128JV` (`QE=0`) boots out of the box.
  - Quad `0xEB` framing: 8 cmd clocks (`0xFB`) → 6 addr clocks (`0xFF`) → **2 `MODE_4B` clocks actively driving `SD[3:0] = 4'hF` (`M[7:0]=0xFF`, `uioOe=0xFF`, preventing Continuous Read lock-in)** → **4 `DUMMY_4B` Hi-Z clocks (`0xC9`)** = exact 6 turnaround clocks matching both `W25Q128JV` and `APS6404L-3SQR`.
  - Mandatory 4-cycle `DESEL` (`state=8`) enforces `t_SHSL >= 4 T_clk` (`83.3 ns @ 48 MHz`) with `SD[3:0]` Hi-Z (`0xC9`).
  - Registered glitch-free `sckOutQ` and `cs0ActQ`/`cs1ActQ`/`cs2ActQ` guarantee **T4 Flash Read-Only** (`CS0#` can never execute writes or `RAW_SPI`) and **R7 3-Way CS# Mutex**.
- **Pass-5D `RAW_SPI` (`A1 + A2 + F`):**
  - **`A1` (`QSPI_RAW_CS_HOLD`, bit 12):** On `DONE (6) -> IDLE (0)`, skips `DESEL`, preserves `dataReg` and `xferSize` for subsequent `RAW_SPI` load, and holds `CS1#` or `CS2#` LOW continuously across multi-byte bursts (e.g., 525-byte SDHC `CMD17` or E-Ink/display framebuffer bursts!).
  - **`A2` (Native 8/16/32-bit Widths):** When `rawCsHold = 1`, store instruction width selects `xferSize`: `sb` (`RAW_SPI8`) = 8-bit, `sh` (`RAW_SPI16`) = 16-bit LE, `sw` (`RAW_SPI32`) = 32-bit LE (byte 0 `[7:0]` sent first MSB-first on wire; RX readback returns matching LE byte-swapped value).
  - **`F` (`QSPI_RX_LATE`, bit 11):** Extends falling-edge MISO sampling to `RAW_SPI` `CPHA=0` (Modes 0 & 2), giving a full `2 * T_clk` round-trip budget (`41.67 ns` @ 48 MHz `/2` = `24.0 MHz` SCK, cleanly clearing `15 ns` TT-mux RT + `7 ns` SDHC `t_V` = `22 ns`!).
  - **Mandatory `[R84-H1]` Software Rule:** Keep `rawCsHold = 1` burst loops **I-Cache resident** (self-warming `.text.hot` ≤ `512 B`, `QSPI_PREF_DIS = 1`) so no Flash refill overwrites `dataReg` or forces `PRE_CS` (`state=7`) mid-burst; release `CS#` cleanly in `IDLE` (`raw_spi_cs_release()`) before changing `CPOL` or returning to cold Flash. On `CPOL = 1`, releasing `CS#` in `IDLE` guarantees hardware `t_CSH >= 1 T_clk` (`qspiHarvard_rawCsHold_cpol1_tCsh_safe`).

### 4.3 Generalized `x20` `qwait` & Pass-5D `D0 + D1` (`SocHarvard.lean:671-701`)

Writing `mode4` to `x20` sets `qwaitReq = 1`, holding instruction fetch until `qwaitHold == 0` (then auto-clears via `qwaitClr`):

| `mode4` | SDK Macro | Release Condition | Notes |
| :---: | :--- | :--- | :--- |
| `0x1` | `QWAIT_ALIGN16` | `cycleCnt[3:0] == 4'h0` | Deterministic 16-cycle phase alignment |
| `0x2` | `QWAIT_ALIGN256` | `cycleCnt[7:0] == 8'h00` | Deterministic 256-cycle phase alignment |
| `0x4` | `QWAIT_UART_TX_READY` | `warmRstN && !uart.txBusy` | Zero-polling HW UART TX stall |
| `0x8` | `QWAIT_UART_RX_VALID` | `warmRstN && uart.cnt` | Zero-polling HW UART RX stall |
| `0x3` | `QWAIT_UI_EDGE` | `((edgeCur ^ uiPrev) & wakePinMask) != 0 \|\| wakeCause[0]` | `edgeCur = edgeSrcUio ? uioSync2 : uiSync2` (`D1`) |
| `0x7` | `QWAIT_UIO_LOW` | `(uioLowSync2 & extiMask) != 0 \|\| wakeCause[0]` | `extiMask = effUioBioEn & bioMask` |
| `0xB` | `QWAIT_UI_RISE` | `((edgeCur & ~uiPrev) & wakePinMask) != 0 \|\| wakeCause[0]` | Rising-edge wait; follows `edgeSrcUio` (`D1`) |
| `0xF` | `QWAIT_UIO_HIGH` (`D0`) | `((~uioLowSync2) & extiMask) != 0 \|\| wakeCause[0]` | Active-HIGH wait directly on `uio` (e.g., I²C SCL clock-stretch release with 0 `ui_in` jumpers!) |

*All 4 pin-wait modes (`m[1:0] == 2'b11`) escape cleanly on `wakeCause[0]` (WFE timer deadline) for hardware-bounded timeouts (e.g., SMBus 25 ms SCL stuck-LOW timeout)!*
**Mandatory `[R87-M2]` Software Rule (`D1` `edgeSrcUio`):** Whenever toggling `IO_CFG[26]` (`edgeSrcUio`) with `wakePinMask != 0`, write `WFE_CFG |= WFE_CLEAR_CAUSE` ≥ 1 cycle afterward (or clear `wakePinMask` first) so the 1-cycle `ui`/`uio` bank switch (`edgeCur ^ uiPrev`) never latches a stale `wakeCause[1] = 1`.

### 4.4 Mixed-Signal Peripherals (`MixedSigHarvard.lean` + Track S2 Analog BOMs)

1. **`qDacPwm10` (`24` FFs, `DAC_PWM_CFG +0x30`, `uo_out[7]` via `IO_CFG[22]`):**
   - Shares ONE 11-bit adder for both `ΣΔ-DAC` (`acc + level`) and `HW PWM` (`~tap + level`, carry = `tap < level`).
   - Modes: `00` = 10-bit 1st-order PDM `ΣΔ-DAC`, `01` = PWM `/1` (`timer[9:0]`, **`46.875 kHz` @ 48 MHz**), `10` = PWM `/16` (`timer[13:4]`, `2.93 kHz`), `11` = PWM `/256` (`timer[17:8]`, `183 Hz`).
   - True 0% (`level=0` → `0`) and true 100% (`level=0x3FF` → `1` in PWM modes, zero low notch!).
   - Output is gated by `clkEn` (`dacPwmOut && clkEn` in `SocHarvard.lean:1099`), so `uo_out[7]` drives `0` during WFE sleep.
   - **Track S2a Silicon Recommendation:** Use **`DAC_MODE_PWM1` (`01`) + 2-pole RC filter (`2× 10 kΩ 0.1%` + `2× 47 nF C0G/NP0`, `f_c = 339 Hz`)** → **`9.84–9.85 ENOB`**, `0.06–0.53 LSB` INL, `0.17 mVpp` ripple (Mode `00` PDM suffers 32–176 LSB edge-asymmetry bowing at ≥ 48 MHz through the TT mux).
2. **`qAdcAssist` (`22` FFs, `ADC_CFG_RES +0x34`, `uo_out[6]` feedback via `IO_CFG[21]`, input `uiSync2[pinSel]` default `ui_in[2]`):**
   - Pure-digital 1-bit `ΣΔ` voltage ADC: updates registered `fbOut <= !syncIn` every `/8` (`divSel=0`) or `/16` (`divSel=1`) sysclks, runs `PREP0 (3) -> PREP1 (1)` (≥ 1 full warmup window) → `MEAS (2)` → `IDLE (0)`, decimating HIGH samples into 13-bit `res` over `1024` (`winSel=0`) or `4096` (`winSel=1`) samples.
   - **Sleep Guard:** While `adc.state != IDLE`, hardware suppresses `wfeIn.sleepReq = 0` (`tv0BioHarvard_adcBusy_blocks_sleep`) so WFE never freezes feedback mid-conversion.
   - **Track S2b Silicon Recommendation:** Use **`divSel=1 (/16)` + `winSel=1 (4096)`** (`65,536` cycles/window = `1.365 ms` @ 48 MHz; total `2–3` windows including warmup) with `R1 = R2 = 47 kΩ (0.1%)`, `C = 2.2 nF C0G/NP0` (`τ = 51.7 µs`). On `TTIHP27a` (`sg13cmos5l_IOPadIn`, crisp `V_th = 1.653 V` = `0.501 × IOVDD`), raw pad yields **`7.99–8.68 ENOB`** post-2pt-cal; adding an external **`TLV3501`** comparator yields **`6.6–12.0 mV` zero-cal accuracy** (`0.0059%` mid-rail dwell).

### 4.5 Always-On `WfePatAon` (`103` AON FFs, `WfePatAon.lean`)

- **3-FF Reset Release Synchronizer (`rstSync`):** Holds `clkEn = 0` for 3 full cycles after `rst_n` deasserts (`000 -> 001 -> 011 -> 111`) while `uiSync1/2` (reset `0x12` so `ui_in[4,1]` idle HIGH) and inverted `uioLowSync1/2` (reset `0x00` = all pins HIGH) settle.
- **Glitch-Free ICG Control:** `out.clkEn = rstDone && (st.clkEnQ || inp.wdtTripped)`. WDT trip forces `clkEn = 1`, clears `wakeTimerEn`/`wakePinMask`/`wakeCause`, and cleanly resets/unhalts the gated bank.
- **Zero-Drift Recurring `deadlinewait`:** Single shared 24-bit adder atomically computes `wakeTarget + zext(24, deadlinePeriod)` on `deadlineHit` and wrap-safe `deadlineMissed` on late arrival (`WFE_DEADLINE`).
- **Zero-Lost-Wakeup Priority:** Any wake (`timer/deadline`, `pinEdge`/`uioLow`, `wdt`, `fault`) or uncleared `wakeCause` unconditionally beats `sleepReq` on the same cycle; `WFI` acts as NOP if `(mip & mie) != 0`.
- **Mandatory Post-WFE Stagger (Track S1×S5):** Always place **≥ 1 `nop`** immediately after `wfi` or `WFE_CFG = WFE_SLEEP_REQ` (built into SDK `do_wfi()` and `wfe_deadline_sleep()`) before heavy SRAM writes (`−25 mV` peak PDN droop).

---

## 5. Silicon-Risk (`Tracks S1–S5`) PCB & Bring-Up Constraints

Extracted from `tools/reports/silicon_risk_s1_s5_summary.md` (`ngspice-47` PSP103.6, `816` PDN runs, `184` QSPI SOA runs, `6,400+` 6T SRAM MC runs):

| Risk Domain | Hard Silicon Metric / Floor | Mandatory PCB & Firmware Rule |
| :--- | :--- | :--- |
| **PDN & Core Supply (`S1` + `S5`)** | 6T SRAM `6σ` global write floor: **`0.95 V` safe / `0.90 V` hard**. At `85 MHz` peak GLS load (`cmos5l diet14_v2`, `50 pF` on-tile decap): `1.20 V` drops to `0.917 V` (`+17.2 mV` over hard floor); **`1.25 V` drops to `0.948 V` `VDD!` / `0.971 V` `VDDARRAY!`** (`+47.5 mV` over hard floor). | **Power core rail at `1.20 V` nominal or `1.25 V` (+50 mV trim, recommended on custom PCB!)** using a low-noise LDO with tight local decoupling (`10 µF + 100 nF + 10 nF` X7R/C0G right at QFN `VDD` pins) and minimal loop inductance. Never operate at `1.08 V` under heavy SRAM writes. |
| **Clock Frequency (`S1`)** | Package `L_pkg · C_ring` (`5 nH`, `250 pF` TT ring) resonance notches occur at **`50 / 62.5 / 75 MHz`** (`+37–51 mV` extra droop). | **Clock at `48.0 MHz`** (standard protocol clock across 17/21 tracks; `49.152 MHz` for audio; `25.0 MHz` safe fallback for extreme 28 ns TT-mux cold boot). Avoid `50 / 62.5 / 75 MHz`! |
| **QSPI Shuttle-Mux SOA (`S3a`)** | `cmos5l` Slow (`1.08 V, 125 °C`) internal RT = `9.475 ns`. With `10/10 ns` TT mux (`20 ns` RT): cold boot (`sd=1,rl=0`) ceiling **`48.2 MHz`**, post-boot (`sd=1,rl=1`) ceiling **`96.4 MHz`**. With extreme `28/28 ns` mux: cold boot **`25.8 MHz`**, post-boot **`51.6 MHz`** (verified Slow SDF PASS @ `25 MHz`). | Keep Flash/PSRAM traces short (`< 25 mm`, matched `SD[3:0]`/`SCK`), enable `QSPI_RX_LATE` (`rxLate=1`) immediately in `crt0.S`, and compile with `-DTV0BIO_SLOW_SPI` (`slowDiv=1` `/4`) if total TT-mux + PCB RT exceeds `20 ns` at `48 MHz`. |
| **`ena` / `rst_n` Sequencing (`S4-VULN-1`)** | Async `T2` release is glitch-free (`uio_oe=0x00`), but dropping `ena` mid-I-Cache prefetch leaves external Flash mid-`0xEB`. | **NEVER toggle `ena` `1 -> 0 -> 1` without asserting `rst_n = 0`!** Keep `ui_in[7:6]` straps rock-solid across `rst_n` rising edge. |
| **SRAM PUF / Boot TRNG (`S5`)** | 1 KB SRAM startup state yields `4,821–6,214` bits static PUF min-entropy (`> 9×` margin for 256b key) and `267–607` bits/KB reboot TRNG entropy, extractable via `Zbkc CLMUL/CLMULH` Toeplitz. | Optional security hook: read uninitialized `DTCM` before `crt0.S` `.bss` zeroing if deriving a per-chip device key. |

---

## 6. Proven Firmware Templates & Simulation Toolchain

### 6.1 Architectural Patterns from Proven Demo Templates

1. **`demos/demos/track14_storage_rawspi/sdcard_spi_rawspi.c` (Pass-5D `A1+A2+F` `RAW_SPI` + Streaming CRC):**
   - Runs in `bootPort = 00` (`48.0 MHz`, `24.0 MHz` SCK on `CS2# = uio[7]`, `44 B` static D-TCM, `444 B` `.text.hot`).
   - Calls `qspi_enter_realtime()` (`QSPI_PREF_DIS`) and polls `while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}` before asserting `QSPI_SD_HOLD_CFG`.
   - Uses a **self-warming 2-pass loop** (`for (pass = 0; pass < 2; pass++)` with `__asm__ volatile("" : "+r"(pass))` anti-peeling barrier) in `__attribute__((noinline, aligned(128), section(".text.hot")))` so Pass 0 loads every 128 B I-Cache line before Pass 1 holds `CS2#` LOW across 525 consecutive bytes (`sb` cmd + `sw` LE arg via `rv_rev8` + `128× sw` 32-bit stream + `sh` CRC-16 + `raw_spi_cs_release()`).
   - Computes on-the-fly **Zbkc `CLMUL` CRC-16-CCITT** with zero 512 B sector buffer (`44 B` D-TCM total!). **Directly reusable for e-reader SD card book/font streaming & SPI E-Ink/display DMA-like blits!**
2. **`demos/demos/track1_biopio/sw_i2c_master_slave.c` (Zero-Jumper Open-Drain I²C + Dual Clock-Stretching):**
   - Runs in `bootPort = 10` (`48.0 MHz`, `442 B` `.text.hot`, `48 B` D-TCM, ~400 kHz Fast-Mode I²C).
   - **Open-drain invariant:** `bio_write(0x00)` permanently; toggle `bio_set_dir()` (`1` pulls LOW, `0` releases to external pull-up).
   - Uses `IO_CFG_EDGE_SRC_UIO` (`D1`) + `bio_set_mask(I2C_SCL)` + `wfe_arm_pin_wait_timeout(0u, I2C_SCL_TIMEOUT_CYC)` + `bio_qwait(QWAIT_UIO_HIGH)` (`D0`) for **zero-jumper SMBus clock-stretch waiting with hardware timeout recovery** directly on `uio[0]`!
   - **Directly reusable for e-reader I²C PMIC / fuel-gauge / capacitive touch / RTC / temp-sensor bus!**
3. **`demos/demos/track2_timing_display/tft8080_bio9.c` (8-Bit Parallel Bus + `BIO-9` `WR#` + `BIO-11` `D/C#`):**
   - Runs in `bootPort = 10` (`48.0 MHz`, `124 B` Turbo / `34 B` Safe-Mux `.text.hot`, `32 B` D-TCM).
   - **Glitch-free init:** Pre-load `bio_write(BIO9_BIT)` (`WR#=1`, `D/C#=0`) while `bio_set_dir(0x00)`, enable `IO_CFG` with `bio9En=1` & `bioHiEn=1` (`dacPwmEn=0`), pre-warm `.text.hot` with `noctets=0`, THEN enable `bio_set_dir(0xFF)`.
   - Uses raw `ori x21, a{2..5}, 0x400` + `add x22, t0, zero` (`0x100`) inline asm to preserve `BIO11_BIT` (`D/C#=1`) while strobing `BIO9_BIT` (`WR#`) at `10.97 MB/s` Turbo or `4.00 MB/s` Safe-Mux (`>= 83.3 ns` `WR#` LOW clearing 15–28 ns TT-mux skew).
   - **Directly reusable for parallel E-Ink/TFT panel driving or Baochip-1x parallel bus!**
4. **`demos/demos/track6_biobus8/biobus8_common.h` (`BIO-Bus8` `8+1` Open-Drain Inter-Chip Link):**
   - Proven inter-chip protocol verified across `+4.26%` clock drift (`47` vs `49 MHz`), `15 ns` TT mux/chip (`30 ns` RT), `40 ns` open-drain RC pull-ups, wired-AND `BCLK` clock-stretching (`uo_out[5]` `BIO-9` out + `ui_in[3]` in), `WFI` + `EXTI_PEND` deep-sleep wake, collision arbitration (`0xFC`), and `Zbkc CLMUL` CRC-16 framed bursts.
   - Demonstrates **deterministic 4-line (`4 × 128 B`) direct-mapped I-Cache set placement** (`Set 0..3`, zero self-evictions). **Directly reusable as the Baochip-1x ↔ TTIHP27a inter-chip bus!**

### 6.2 Firmware Build, RTL Sim, & Dual-PDK Slow SDF GLS Commands (Host-Verified Paths)

**Critical Host Toolchain Discovery:**
- **RISC-V Compiler & Binutils:** `/usr/lib/llvm-21/bin/{clang,llvm-objcopy,llvm-objdump,llvm-size}` (Debian Clang `21.1.8`, supports full `-march=rv32emc_zcb_zba_zbb_zbs_zbkb_zbkc_zicond_zifencei`).
- **Linker (`ld.lld`):** Not in `/usr/lib/llvm-21/bin/`, but **LLD `23.1.5` IS installed** at `/usr/local/google/home/andreser/.rustup/toolchains/stable-x86_64-unknown-linux-gnu/lib/rustlib/x86_64-unknown-linux-gnu/bin/gcc-ld/ld.lld`!
  - To use `demos/sdk/build_fw.py` cleanly, create a scratch bin directory (e.g. `mkdir -p $SCRATCH/llvm_bin`) symlinking `clang`, `llvm-objcopy`, `llvm-objdump`, `llvm-size` from `/usr/lib/llvm-21/bin/` and `ld.lld` from rustup, then export `TV0BIO_CLANG_DIR=$SCRATCH/llvm_bin`!
- **RTL / GLS Simulators:** Bundled inside `~/.local/eda/librelane-devshell-x86_64.AppImage -- {iverilog,vvp,verilator}`.
- **Foundry PDKs:** `~/.local/eda/pdks/ihp-sg13cmos5l` (`TTIHP27a`) and `~/.local/eda/pdks/ihp-sg13g2`.

**Exact Firmware Compile & Link Flags (`demos/sdk/build_fw.py` + `tv0bio.ld`):**
```bash
MARCH="rv32emc_zcb_zba_zbb_zbs_zbkb_zbkc_zicond_zifencei"
CFLAGS="--target=riscv32 -march=$MARCH -mabi=ilp32e -Os -ffreestanding -nostdlib \
  -fno-builtin -fno-exceptions -fno-asynchronous-unwind-tables \
  -ffunction-sections -fdata-sections -mno-relax -I$SDK_DIR"

$CLANG $CFLAGS -c $SDK_DIR/crt0.S        -o crt0.o
$CLANG $CFLAGS -c $SDK_DIR/compiler_rt.c -o compiler_rt.o
$CLANG $CFLAGS -c my_fw.c                -o my_fw.o
$LLD -m elf32lriscv --gc-sections -T $SDK_DIR/tv0bio.ld crt0.o my_fw.o compiler_rt.o -o my_fw.elf
$OBJCOPY -O binary my_fw.elf my_fw.bin
# Linker script tv0bio.ld hard-asserts: SIZEOF(.text.hot) <= 512 B AND _dtcm_used <= 512 B!
```

**Exact RTL & Gate-Level Simulation Invocations (`demos/run_demo_suite.py`):**
```bash
APPIMAGE=~/.local/eda/librelane-devshell-x86_64.AppImage
SIM_DIR=/usr/local/google/home/andreser/kraken/leanqbe/main/LeanQbe/T/Examples/Quartz/TinySilicon/Tv0BioHarvard/demos/sim

# 1. Wire-Level RTL Simulation (strictly 8-port blackbox + sim_cells.v + qspi_flash_model.sv + uart_rx_mon.sv):
$APPIMAGE -- iverilog -g2012 -o sim_rtl.vvp \
  $SIM_DIR/sim_cells.v \
  $SIM_DIR/qspi_flash_model.sv \
  $SIM_DIR/uart_rx_mon.sv \
  /path/to/tt_um_tv0bio_harvard_p5d.v \
  my_tb.sv
$APPIMAGE -- vvp sim_rtl.vvp +HEX_FILE=my_fw.hex

# 2. Post-GRT Slow SDF Gate-Level Simulation (ihp-sg13cmos5l, 1.08V 125C, 5.44ns SRAM, SDF ERROR == 0):
PDK_C5=~/.local/eda/pdks/ihp-sg13cmos5l
$APPIMAGE -- iverilog -g2012 -gspecify -ginterconnect -Tmax -DUSE_SDF -o sim_gls.vvp \
  $PDK_C5/libs.ref/sg13cmos5l_stdcell/verilog/sg13cmos5l_udp.v \
  $PDK_C5/libs.ref/sg13cmos5l_stdcell/verilog/sg13cmos5l_stdcell.v \
  $PDK_C5/libs.ref/sg13cmos5l_sram/verilog/RM_IHPSG13_1P_core_behavioral_bm_bist.v \
  /path/to/sram_c5_slow.v \
  /path/to/cmos5l_postgrt.nl.v \
  $SIM_DIR/qspi_flash_model.sv \
  $SIM_DIR/uart_rx_mon.sv \
  my_tb.sv
$APPIMAGE -- vvp sim_gls.vvp +HEX_FILE=my_fw.hex +SDF_FILE=/path/to/c5_postgrt_slow.sdf
```
*(RTL can also be emitted directly from Lean via `SocHarvard.tv0BioHarvardCmos5lAsyncVerilog2001` or `SocHarvard.tv0BioHarvardIhpAsyncVerilog2001`.)*

---

## 7. Lean 4 Formal Verification Stack & Fast Read-Only Type-Checking

### 7.1 Complete Tier-0 (`<= std3`, `#assert_std3`, `0` `sorry`) Theorem Catalog

Every theorem below depends **strictly** on Lean's standard 3 axioms `[propext, Classical.choice, Quot.sound]` (`0` `bv_decide`, `0` `native_decide`, `0` `sorry`):

| Module | Key Public Theorems & Specs | Hardware / System Property Proven |
| :--- | :--- | :--- |
| **`SpecHarvard.lean`** | `clz32_eq_kraken`, `ctz32_eq_kraken`, `rev8_32_eq_kraken`, `orcB32_eq_kraken`, `brev8_32_eq_kraken`, `pack32_eq_kraken`, `packh32_eq_kraken`, `bset/bclr/binv/bext32_eq_kraken`, `tv0HarvardStep_halt_absorbing`, `tv0HarvardStep_ct_noninterference` | Complete RV32EMC + Zbb(18) + Zba(3) + Zbs(8) + Zbkb(5) + Zbkc(2) + Zicond(2) + Zifencei ISA equivalence to `Kraken.RISCV` + **T6** constant-time noninterference |
| **`QspiHarvard.lean`** | `qspiHarvard_rst_releases_uio` (**T2**), `qspiHarvard_flash_read_only` (**T4**), `qspiHarvard_cs_mutex` (**R7**), `qspiHarvard_mode_drives_ff` (**R1**), `qspiHarvard_turnaround_hiz` (**R6**), `qspiHarvard_cpol_cpha_never_affects_flash`, `qspiHarvard_cpol1_desel_and_setup_safe`, `qspiHarvard_rxLate_samples_on_falling`, `qspiHarvard_rawCsHold_safe_and_deadtime` (**A1**), `qspiHarvard_rawCsHold_cpol1_tCsh_safe` (**R83-H1**), `qspiHarvard_rawSpi_rxLate_cpha0` (**F**) | Cold/warm reset pin safety, structural Flash read-only on `CS0#`, 3-way `CS0#/CS1#/CS2#` mutex, `0xEB` `M=0xFF` mode byte, Hi-Z turnaround, `rxLate` falling-edge sampling, `rawCsHold` glitch-free hold + `PRE_CS` dead-time + `CPOL=1` `t_CSH >= 1 T_clk` |
| **`PeriphsHarvard.lean`** | `qUartFifo12_{rst_idle,cnt_le_1,pop_when_empty_safe,loopback_routes_tx,held_low_no_retrigger}`, `timerWdtOnly_{rst_cycleInv,cycleCnt_step_exact,cycleCnt_trace_exact,wdtLock_sticky}`, `irqSdtrig_{rst_disables_all,wdtLock_kills_dbg,mret_restores_mie,trapTarget_aligned,csr_aliases,wdt_safeguard_w1c}`, `pinmux_{rst_or_dis_releases_uio,unsampled_boot_tristates_uio,qspi_mode0_blocks_bio_uio,bootPort_latches_strap,wdtLock_freezes_faultSel,split_strap_reset_cs_high,bio9_compat_and_route,bioHi_compat_and_priority,stock_uio76_bio_unlock,mixedSig_uo_gating}` | UART edge-start immunity, pipelined `16b+16b` exact 32-bit timer equivalence, sticky T3 WDT lock & debug kill-switch, all Pass-5D `IO_CFG` pinmux safety/priority invariants |
| **`MixedSigHarvard.lean`** | `dacPwm10_{rst_or_dis_zero,sd_step_exact,sd_density_exact,pwm_exact}`, `adcAssist_{rst_idle,sd_step_exact,sd_decim_bound}`, `mixedSigHarvardStep_eq`, `mixedSigHarvard_rst_safe` | Exact 10b ΣΔ-DAC cumulative density (`1024*ones + acc_N = N*level + acc_0`), exact PWM comparator (`tap < level`, true 0%/100%), exact 1-bit ΣΔ ADC `!syncIn` feedback + `res <= 1024/4096` bound, zero DAC/ADC crosstalk |
| **`WfePatAon.lean`** | `wfePatAon_{rstSync_gates_clk,rst_clears_state,dis_gates_clk,halt_gates_clk,wdt_forces_clkEn,timer_wakes_and_rearms,icg_stutter_equiv,uioLow_wakes_sleep,edgeSrcUio_wake_and_compat}` | 3-FF reset-sync clock gating, ICG stutter equivalence, WDT wake/recovery override, zero-drift recurring `deadlinewait`, 2-FF `uioLow` & `edgeSrcUio` (`D1`) wake guarantees |
| **`SocHarvard.lean`** | `tv0BioHarvard_layout` (`1,264` FFs, zero padding), `qTv0BioHarvardSoc_wf`, `tv0BioHarvardModPkg_calleesOk`, `tv0BioHarvard_{rst_releases_uio,dis_releases_uio,unsampled_boot_tristates_uio,adcBusy_blocks_sleep,halt_absorbing,flash_read_only,sram_pins_ok,gated_stutters_when_asleep,fbuf_coherence_flush}`, `socExtiNext_freeze_and_w1c`, `socQwaitHold_pin_modes_and_compat` | Full 12-block SoC layout, modular W2AG callee soundness, top-level T2/T3/T4/SRAM/sleep/fetch-buffer/EXTI/qwait invariants |
| **`KrakenHarvardRefinement.lean`** | `qTv0HarvardSharedSlim_refines_kraken_exec`, `qTv0HarvardSharedSlim_refines_kraken_step1`, `qTv0HarvardSharedSlim_eventually_refines_kraken`, `zcbExpand_decodes_in_kraken`, `qTv0HarvardSharedSlim_zcb_refines_spec`, `zcb_all11_nonvacuous_in_kraken` | End-to-end refinement of shipped `qRvcZcbDecomp + qFastMulDiv8SlimPre/Post + qTv0CoreHarvardShared` directly to `Kraken.RISCV.byteStep1` (incl. all 11 `Zcb` opcodes non-vacuously) |
| **`SocHarvardTraceBridge.lean`** | `tv0BioHarvard_silicon_traceEquiv`, `tv0BioHarvard_silicon_sram_coupled_equiv`, `tv0BioHarvard_silicon_{rst_releases_uio,dis_releases_uio,sram_pins_ok,flash_read_only}`, `mkTv0BioHarvardSiliconCert`, `mkTv0BioHarvardIhpSiliconCert` | Multi-cycle `104`-bit post-P&R silicon trace bisimulation, closed-loop foundry SRAM transfer, and master Zero-Gap silicon certificate |

### 7.2 Exact Read-Only Lean 4 Type-Check Command (`3.8 seconds`, Zero Writes to `main`)

**Prebuilt `.olean` Cache Audit:**
- `/usr/local/google/home/andreser/kraken/leanqbe/main/lean-toolchain` specifies **`leanprover/lean4:nightly-2026-12-07`** (`4.38.0-nightly-2026-12-07`), whereas `main/.lake/build/lib/lean/` still contains older `4.37.0-nightly-2026-11-08` `.olean`s and does **not** include `TinySilicon/`.
- **`/usr/local/google/home/andreser/kraken/leanqbe/wt/feat-tv0bio-harvard-pass5d-l438/.lake/build/lib/lean/`** contains the **complete, freshly compiled `4.38.0-nightly-2026-12-07` `.olean` cache** for ALL 21 `Tv0BioHarvard` modules (plus `Quartz`, `Kraken`, `Cec`, `Std3Guard`), and its `Tv0BioHarvard/*.lean` sources are **100% bit-identical (`diff -rq` = 0 diffs)** to `main`!

**Verified Command (tested on `docs/test_lean_check.lean` importing 9 modules + `#assert_std3` — exited `0` in `3.832s`):**
```bash
LEAN_PATH=/usr/local/google/home/andreser/kraken/leanqbe/wt/feat-tv0bio-harvard-pass5d-l438/.lake/build/lib/lean \
  /usr/local/google/home/andreser/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-12-07/bin/lean \
  /path/to/your_board_or_fw_proof.lean
```
- **100% Read-Only:** Does NOT invoke `lake` inside `main` or `wt`, writes zero files to `main` or `wt`, and supports `#assert_std3` axiom-hygiene verification on every new PCB/board-integration theorem (e.g., proving `bootPort` bus isolation, Flash/PSRAM/E-Ink `CS#` non-contention, `qDacPwm10` frontlight/VCOM duty bounds, `qAdcAssist` battery-sense bounds, and `WfePatAon` wake liveness).

---

## 8. Tiny Tapeout `TTIHP27a` (`ihp-sg13cmos5l`) Physical Mounting & PCB Integration

### 8.1 Shuttle Chip Package, `tt_mux` Spine, & Power Domains

Every Tiny Tapeout IHP shuttle ASIC (`TTIHP27a` on `ihp-sg13cmos5l`) is packaged in a **QFN-64 (`9×9 mm`, `0.5 mm` pitch, exposed central thermal/GND pad)** housing a shared multi-project die behind the central **`tt_mux` / `tt_ctrl`** routing spine (`TinyTapeout/tt-multiplexer`):

- **Power Domains (`ihp-sg13cmos5l` — NOT 1.8V Sky130!):**
  - **`VDD` / `VCCD` (Core Digital + SRAM):** **`1.20 V` nominal**, **`1.25 V` recommended PCB trim** (Track S1×S5: gives `+47.5 mV` margin above the `0.90 V` 6σ SRAM write floor under peak switching droop; stay ≤ `1.32 V` absolute max). Use a dedicated low-noise LDO (e.g., `AP2112K` / `TPS7A20` adjustable/1.25 V or `TLV755P` with 0.1% feedback divider so 1.20 V / 1.25 V is selectable) + local `10 µF` + `100 nF` + `10 nF` decoupling directly adjacent to QFN power pins.
  - **`VDDIO` (I/O Pad Ring):** **`3.3 V`** (`sg13cmos5l_IOPadIn` crisp `V_th = 1.653 V`, directly compatible with `3.3 V` Flash, PSRAM, SD card, E-Ink logic, and Baochip-1x `3.3 V` I/O bank).
  - **`VSS` / `VSSIO` / `EPAD`:** Solid 4-layer ground plane; stitch QFN exposed pad with `3×3` or `4×4` thermal/ground vias.
- **Multiplexer Tile Selection (`tt_ctrl`):**
  - `ctrl_ena` (QFN-64 Pin 1 on standard IHP `tt_top`), `ctrl_sel_inc` (Pin 2), `ctrl_sel_rst_n` (Pin 3).
  - **Mandatory Startup Sequence (driven by Baochip-1x GPIOs on the e-reader PCB!):**
    1. Hold `tt_rst_n = 0` and `ctrl_ena = 0`, keep `ui_in[7:6]` at desired `bootPort` strap.
    2. Pulse `ctrl_sel_rst_n` LOW → HIGH (resets mux counter to slot `0`).
    3. Pulse `ctrl_sel_inc` exactly **`N` times** (where `N` is the assigned `TTIHP27a` shuttle tile index for `tt_um_tv0bio_harvard`).
    4. Assert `ctrl_ena = 1` (enables the tile and connects `ui_in`, `uo_out`, `uio`, `clk`, `rst_n`).
    5. Release `tt_rst_n = 1` (while `clk` is running and `ui_in[7:6]` is static!) — `WfePatAon` holds `clkEn = 0` for 3 cycles, latches `bootPort`, settles 1 cycle (`bootReady`), then boots from external Flash `CS0#`!
  - **S4-VULN-1 Rule:** Before ever deasserting `ctrl_ena` (e.g., to power-manage or re-select), assert `tt_rst_n = 0` first!
- **Clock Source (`48.0 MHz`):**
  - Drive `clk` from a dedicated **48.000 MHz CMOS oscillator** (3.3 V, `< 50 ps` jitter, series `22–33 Ω` damping resistor; optional clock-enable pin controlled by Baochip-1x for ultra-low standby power, or dual-option jumper/mux from a Baochip-1x PWM/clock output for debug shmoo at `24/32/48 MHz`). Strictly avoid `50 / 62.5 / 75 MHz` package LC PDN resonance notches!

### 8.2 Physical Mounting Options Comparison for the Baochip + TTIHP27a E-Reader PCB

| Criterion | **Option A: Official TT Breakout/Carrier Module (`TinyTapeout/breakout-pcb`, `breakout-ihp-qfn`)** | **Option B: Bare `TTIHP27a` QFN-64 Soldered Directly on Custom E-Reader PCB** |
| :--- | :--- | :--- |
| **Mechanical Interface** | Plugs into dual-row `0.1"` (`2.54 mm`) socket headers (`CON1`/`CON2` from `breakout-ihp-qfn`) on our e-reader mainboard (or removable carrier mezzanine). | Direct `9×9 mm` QFN-64 (`0.5 mm` pitch) SMD footprint + exposed thermal pad on our 4-layer mainboard (or Enplas `QFN-64BT-0.5-01` test socket for prototype bring-up). |
| **Pinout Verification Risk** | **LOWEST RISK:** Decouples our PCB from shuttle-to-shuttle QFN-64 bondout variations (`breakout-ihp-qfn` standardizes the carrier header pinout, includes on-board `24LC02` shuttle ID EEPROM & local decoupling/LDOs). | **MEDIUM-HIGH RISK prior to tapeout freeze:** Must lock exact 1..64 QFN pad map from the final `TTIHP27a` `tt-multiplexer` / `breakout-ihp-qfn` KiCad schematic before PCB fab. |
| **Core `1.25 V` Trim & PDN** | Official `breakout-ihp-qfn` uses fixed `1.2 V` LDO (`AP2112K-1.2`); verify whether board allows external `VCCD` override/jumper if `1.25 V` trim is desired. | **BEST ELECTRICAL CONTROL:** Direct `1.25 V` adjustable low-noise LDO + ultra-short `< 2 mm` 0402 decoupling + zero header inductance (`L_pkg` minimized!). |
| **Signal Integrity (`24–48 MHz` QSPI/SPI)** | Adds ~8–12 mm pin-header stub + ~1–2 pF; still well within `TV0Bio-Harvard` `rxLate=1` budget (`48 MHz` works up to `20–28 ns` TT-mux RT!). | **BEST SI & LOWEST PROFILE:** Shortest traces to W25Q128JV Flash, APS6404L PSRAM, and Baochip-1x; fits thin handheld e-reader enclosure (`< 8 mm` Z-height). |
| **Rework / Chip Swapping** | **Trivial:** Unplug one TT shuttle chip carrier and swap in another (`TTIHP27a` / `TTIHP26a` / spare die) with zero hot-air rework! | Requires hot-air QFN-64 reflow (and bare unmounted TT QFN-64 dies are harder to obtain individually than assembled TT carrier boards). |

**Recommended PCB Strategy:**
- **Rev A (Bring-Up / Handheld Prototype):** Design the mainboard to accept the **official Tiny Tapeout `breakout-ihp-qfn` carrier module** via low-profile machined female headers (so any shipped `TTIHP27a` carrier plugs straight in without desoldering a precious shuttle ASIC!), **AND** provide a jumper-selectable `1.25 V` low-noise core rail override + short `< 20 mm` routed traces to the onboard `W25Q128JV` QSPI Flash (`CS0#`), optional `APS6404L-3SQR` PSRAM (`CS1#`), and Baochip-1x `ctrl_*` + `BIO-Bus8` / `SPI` / `I2C` interconnect!
- **Rev B (Slim Production E-Reader):** Once `TTIHP27a` final QFN-64 bondout is frozen and bare QFN-64 dies are in hand, migrate directly to bare QFN-64 SMD with the proven Rev A `1.25 V` PDN and `48.0 MHz` clock tree.
- **Pre-Fab Verification Gate:** Before ordering Rev A/B Gerbers, cross-check every single pin of `CON1`/`CON2` (Option A) or QFN-64 pins 1–64 (Option B) directly against the published `TinyTapeout/breakout-pcb` (`breakout-ihp-qfn`) KiCad schematic and the `TTIHP27a` shuttle datasheet.
