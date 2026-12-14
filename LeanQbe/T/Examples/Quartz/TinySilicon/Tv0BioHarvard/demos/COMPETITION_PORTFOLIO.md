# TV0Bio-Harvard Programmable I/O Protocol Emulation Portfolio

**Competition Entry:** Jane Street x Tiny Tapeout Protocol Emulator ASIC Competition (`TTIHP27a`, `ihp-sg13cmos5l`)
**Target Silicon (LOCKED — ZERO RTL Edits):** `tt_um_tv0bio_harvard` (`2b7251cd7` / `e819a7517`), **`1,259` Pure-FFs** (`171` Always-On + `1,088` clock-gated behind `lgcp_1`, `0` latches)
**Verification Status:** **`24 / 24` RTL Protocol Configs across 13 Tracks PASS** (`iverilog 13.0`) · **Track 4 `12.000 ms` Real-Time NLP PASS** (`Verilator 5.044`) · **`8 / 8` Dual-PDK Post-GRT Slow SDF (`1.08 V 125 °C`, `5.44 ns` SRAM) Gate-Level Cross-Checks PASS (`SDF ERROR == 0`, `unexp_sdf_warnings == 0`)**

---

## 1. Executive Summary & Architectural Thesis

Conventional microcontrollers dedicate tens of thousands of flip-flops to single-purpose protocol blocks (USB SIE, Ethernet MAC, CAN controller, SDR baseband, VGA timing generator, S/PDIF/I²S audio, MIL-STD-1553B transceiver logic, SWD host) that sit idle most of the time. **`TV0Bio-Harvard`** proves a fundamentally different silicon thesis: invest a razor-tight **`1,259`-FF** budget into an ultra-deterministic **`RV32EMC`** programmable I/O engine with five hardware micro-primitives that make wire-speed software protocol emulation jitter-free, tiny, and composable across **13 distinct protocol domains (`24` verified configurations) on ONE locked chip with `<= 512 B` D-TCM and ZERO external PSRAM**:

1. **Single-Cycle Register-Mapped `BIO-Light` I/O (`x20..x25`) + `BIO-9` (`uo_out[5]`):** Direct ALU-register access to `cycleCnt` / `qwait` (`x20`), atomic 24-bit `{extiPend, uiSync2, bioIn}` readback and masked `bioOut` + unmasked `BIO-9` write (`x21`), atomic pin set/clear (`x22`/`x23`), live tri-state `bioDir` (`x24`) for zero-latency open-drain wired-AND buses (CAN, I²C, PS/2, `BIO-Bus8`, SWD, Bidir DShot), and `bioMask`/EXTI control (`x25`).
2. **Hardware Edge-Wait (`qwait`) & Zero-Jitter `deadlinewait` / `ALIGN256`:** Single-instruction stalls on `ui_in`/`uio_in` edges (`QWAIT_UI_EDGE`, `QWAIT_UI_RISE`, `QWAIT_UIO_LOW`) lock directly to USB `SYNC`, `10 Mbps` Ethernet RX preambles, CAN SOF, `12 Msps` Logic Analyzer triggers, and `1090 MHz` ADS-B bursts without polling jitter; `QWAIT_ALIGN256` locks `RGB332` VGA scanlines to exact `1,536..1,536` cycles (`0`-cycle jitter, `0` VSYNC glitches); clock-gated `WFE_DEADLINE` + `WFI` paces `12.000000 ms` IEEE 802.3 Ethernet NLP pulses with **`0.000 ns` jitter**.
3. **Bitmanip & Carry-Less Crypto/CRC Acceleration (`Zba` + `Zbb` + `Zbs` + `Zbkb` + `Zbkc` + `Zcb` + `Zicond`):**
   - **`Zbkb` `ZIP` / `UNZIP` / `PACK` / `PACKH`:** 1-cycle 16-bit Manchester/BMC/PPM codec (`10.000 Mbps` 10BASE-T TX & RX, `48 kHz` S/PDIF, `1 Mbps` MIL-STD-1553B, `1090 MHz` ADS-B PPM, `12 Msps` LA sample packing).
   - **`Zbb` `CPOP` / `CTZ` / `MIN` / `MAX`:** 2-instruction `XOR + CPOP` 32-sample quadrature IQ RF mixer & CIC decimator (`1.5 MHz` AM SDR & `3.072 MHz` PDM mic), `MIN/MAX` alpha-max-beta-min envelope detection, `CTZ` word-at-a-time edge-delta RLE (`4.57×` LA compression), and 1-cycle odd/even parity (PS/2, S/PDIF, MIL-STD-1553B, ARM SWD).
   - **`Zbkc` `CLMUL` / `CLMULH` (8-cycle):** Hardware Barrett reduction across **six distinct wire CRCs**: IEEE 802.3 CRC-32 (Ethernet TX/RX/Gateway), USB CRC-5 & CRC-16, CAN 2.0B/2.0A CRC-15 (live inside `48`/`80`-cyc RX bit loops!), ICAO Mode-S 24-bit CRC (`0x1FFF409`), HDLC/APRS CRC-16-CCITT (`0x11021`), and Dallas/Maxim 1-Wire CRC-8 (`0x131`).
4. **Pure-Digital Mixed-Signal Stretch Peripherals (`46` FFs):** `10b HW PWM /1` (`uo_out[7]`, `9.84 ENOB` @ `46.875 kHz`) drives live demodulated SDR AM audio & APRS Bell 202 sine waves; Mode-1 `1b ΣΔ AdcAssist` (`uo_out[6]`/`ui_in[2]`) measures live analog telemetry (`638/1024`).
5. **Deterministic Split-1 KB Foundry SRAM (`512 B` 4-Line I-Cache + `512 B` D-TCM) & All 3 `bootPort` Modes (`00`, `01`, `10`):** Every single one of the **24** firmware images passes mechanical linker `ASSERT(...)` gates enforcing `SIZEOF(.text.hot) <= 512 B` (`0` hot Flash misses verified by hardware `CS0#` counters!) and `_dtcm_used <= 512 B` (**ZERO external PSRAM**).

---

## 2. Master 24-Configuration Scoreboard Across All 13 Tracks (RTL Verified)

All 24 configurations were built from scratch and verified end-to-end in one command via `python3 run_demo_suite.py --workers 3` (persisted in [`results/demo_suite_results.json`](results/demo_suite_results.json), **`24/24 PASS`**, `all_passed: true`, wall `2487.79 s`).

| # | Trk | Demo ID | Clock / `bootPort` | `.text` | `.text.hot` (`<=512B`) | D-TCM (`<=512B`) | Flash | `CLMUL` / `ZIP` / `BM` | Hot Flash Misses | Verified Wire-Level Highlight |
| :-: | :-: | :--- | :---: | ---: | ---: | ---: | ---: | :---: | :---: | :--- |
| 1 | 1 | `t1_sw_uart` | `48.0 MHz` / `10` | `1,494 B` | `500 B` | `16 B` | `1,614 B` | `0 / 0 / 8` | `0` | `500 kbps` & `1.000 Mbps` auto-baud (`0.000%` avg & edge err), stop-bit err & idle timeout OK |
| 2 | 1 | `t1_sw_spi` | `48.0 MHz` / `10` | `1,492 B` | `428 B` | `8 B` | `1,716 B` | `0 / 0 / 11` | `0` | M (`1.5 MHz`) & S (`1.2 MHz`) all `4/4` modes, `28 ns` TT-mux MISO margin + Slave `CS#` abort OK |
| 3 | 1 | `t1_sw_i2c` | `48.0 MHz` / `10` | `1,604 B` | `442 B` | `48 B` | `1,782 B` | `0 / 0 / 11` | `0` | Open-drain M/S (`0` PP errs), `3` ext + `3` DUT stretches (`655` cyc), SMBus TO + dynamic `2B+SR+1B` |
| 4 | 2 | `t2_ws2812b` | `48.0 MHz` / `00` | `544 B` | `118 B` | `12 B` | `668 B` | `0 / 0 / 1` | `0` | `96/96` bits (`4` RGB LEDs): `T0H=416.7 ns`, `T1H=791.7 ns`, `0.0 ns` pulse jitter (**`cmos5l` SDF PASS**) |
| 5 | 2 | `t2_onewire_manch` | `48.0 MHz` / `00` | `1,262 B` | `312 B` | `0 B` | `1,370 B` | `4 / 2 / 9` | `0` | DS18B20 9B scratchpad + `CLMUL` CRC-8 `0xc8` (`480 µs` default) + `1.20 Mbps` `ZIP/UNZIP` Manch (`0`-cyc err) |
| 6 | 2 | `t2_dshot600` | `48.0 MHz` / `00` | `570 B` | `84 B` | `0 B` | `678 B` | `0 / 0 / 2` | `0` | `4/4` ESC frames + `4/4` CRC-4: exact `T0H=625.0 ns`, `T1H=1250.0 ns` (`0.00%` err) |
| 7 | 2 | `t2_tft8080_turbo` | `48.0 MHz` / `10` | `846 B` | `124 B` | `32 B` | `988 B` | `0 / 0 / 1` | `0` | `BIO-9` `WR#` `1` cyc (`20.8 ns`), `43/43` strobes, **`24.0 MHz` peak / `10.97 MB/s`** sustained |
| 8 | 2 | `t2_tft8080_safemux` | `48.0 MHz` / `10` | `822 B` | `34 B` | `32 B` | `964 B` | `0 / 0 / 1` | `0` | TT-mux SOA `5`-cyc `104.2 ns` `WR#`, `4.8 MHz` peak / `4.00 MB/s` (**`cmos5l` SDF PASS**) |
| 9 | 3 | `t3_usb11_hid` | `48.0 MHz` / `10` | `1,760 B` | `512 B` | `160 B` | `2,016 B` | `8 / 0 / 12` | `0` | `1.5 Mbps` LS USB 1.1 enum (`20/20` pkts) + HID `"JS"`+REL+NAK, `2.72–6.59b` turn, `6` TX / `1` RX stuffs |
| 10 | 4 | `t4_eth10baset` | `80.0 MHz` / `00` | `1,646 B` | `464 B` | `76 B` | `1,802 B` | `2 / 2 / 15` | `0` | **`50.000±0.000 ns`** (`1,152` hb) + `12.000 ms` `0`-jit NLP + Eth/IP/UDP/ITCH + CRC-32 (**`sg13g2` SDF PASS**) |
| 11 | 5 | `t5_can20b` | `48.0 MHz` / `10` | `3,636 B` | `508 B` | `356 B` | `3,756 B` | `12 / 0 / 57` | `0` | `1.000 Mbps` Ext 29b Arb Win/Loss -> RX -> `CLMUL` CRC-15 -> ACK + Retry + Passive 11b CAN 2.0A `0x321` ACK |
| 12 | 6 | `t6_biobus8` (A/B) | `47/49 MHz` / `10` | `2,966/2,882 B` | `344 B` | `0 B` | `3,114/3,030 B` | `4 / 0 / 18` | `0` | `2,518`-FF dual-chip (`+4.26%` drift, `15 ns` mux, `40 ns` RC): `48 B` (`20 B` burst), `0xFC` arb (**`2×cmos5l` SDF PASS**) |
| 13 | 7 | `t7_sdr_am` | `48.0 MHz` / `00` | `978 B` | `328 B` | `0 B` | `1,086 B` | `0 / 0 / 9` | `0` | `1.5 MHz` 1-bit `CPOP` IQ AM RX -> `PWM1` (`r=0.9945`, `3.0 kHz`, `19.79 dB` SNR) + NCO 2-FSK `0xA53C` (**`cmos5l` SDF PASS**) |
| 14 | 7 | `t7_sdr_adsb_aprs` | `48.0 MHz` / `00` | `1,908 B` | `478 B` | `240 B` | `2,052 B` | `4 / 1 / 21` | `0` | `1090 MHz` ADS-B DF17 (`0x4840d6`, CRC-24=0) + `qAdcAssist` (`638/1024`) + APRS HDLC/AFSK TX + Goertzel RX |
| 15 | 8 | `t8_eth10baset_rx_tx` | `80.0 MHz` / `00` | `1,992 B` | `344 B` | `292 B` | `2,110 B` | `8 / 5 / 40` | `0` | Full `10.000 Mbps` RX (`88 B` `20 Msps` loop, bad-CRC dropped) + RFC 826 ARP Reply `50.000±0.000 ns` (**`sg13g2` SDF PASS**) |
| 16 | 9 | `t9_ps2` | `48.0 MHz` / `01` | `1,776 B` | `382 B` | `0 B` | `1,886 B` | `0 / 0 / 14` | `0` | **`bootPort=01` Split Quad** (`qspi_eb=29`): PS/2 Mouse Host `[09,1A,EC]` + Kbd Device `[1C,F0,1C]`, `0` OD/par errs |
| 17 | 9 | `t9_kbd_usb` | `48.0 MHz` / `10` | `2,608 B` | `512 B` | `232 B` | `2,940 B` | `8 / 0 / 22` | `0` | `WFI`+`EXTI` wake -> `4×3` NKRO `[0x0D,0x16]` -> `33/33` USB pkts (63B Rpt Desc, `SET_IDLE`, `STALL`, Keep-Alive) |
| 18 | 10 | `t10_vga` | `48.0 MHz` / `10` | `938 B` | `448 B` | `80 B` | `1,128 B` | `0 / 0 / 1` | `0` | Direct `RGB332` VGA (`BIO-9` `HSYNC=1536..1536` `0`-jit, `0` blank errs, `256/256` colors, `12 MHz` px, **`cmos5l` SDF PASS**) |
| 19 | 10 | `t10_audio` | `49.152 MHz` / `00` | `1,386 B` | `458 B` | `104 B` | `1,528 B` | `2 / 2 / 9` | `0` | `48 kHz` S/PDIF BMC (`0`-jit `8/16/24` cyc) + `3.072 MHz` PDM Mic `CPOP` (`±16384`) + `48 kHz` Stereo I2S (`0`-jit) |
| 20 | 11 | `t11_mil1553` | `48.0 MHz` / `00` | `1,236 B` | `508 B` | `72 B` | `1,344 B` | `0 / 7 / 24` | `0` | `MIL-STD-1553B` `1.000 Mbps` BC TX + RT#5 `9.08 µs` reply, `24..24` cyc/hb (`0`-jit), `72..72` Sync, `0` diff errs |
| 21 | 11 | `t11_bidir_dshot` | `48.0 MHz` / `10` | `986 B` | `350 B` | `24 B` | `1,134 B` | `0 / 0 / 7` | `0` | Bidir `DShot600`: `600 kbps` inv-TX (`0.00%` err) + `28 µs` turn + `750 kbps` 21b GCR `5b/4b` eRPM `[596,421,232] µs` |
| 22 | 12 | `t12_swd` | `48.0 MHz` / `10` | `1,194 B` | `496 B` | `92 B` | `1,302 B` | `0 / 0 / 15` | `0` | ARM ADIv5.2 SWD Host (`2.142 MHz`, `0xE79E`, `IDCODE=0x2BA01477`, live `WAIT` retry, `MEM-AP 0xCAFE1234`, `0` cont) |
| 23 | 12 | `t12_logic_analyzer` | `48.0 MHz` / `10` | `788 B` | `72 B` | `392 B` | `896 B` | `2 / 0 / 13` | `0` | **`12.000 Msps`** (`4 cyc/samp`, `72 B` hot!) 8-ch capture + `Zbb CTZ` RLE (`4.57×`) + `CLMUL` CRC-8 -> `256/256` exact |
| 24 | 13 | `t13_can_eth_gw` | `80.0 MHz` / `00` | `1,812 B` | `508 B` | `100 B` | `1,920 B` | `4 / 2 / 20` | `0` | Wire-to-wire `1 Mbps` CAN 2.0B -> `10 Mbps` Eth/UDP ITCH (`0x0A1B2C3D` ACKed, `131.2 µs` lat, `50.000 ns` Eth, **`sg13g2` SDF PASS**) |

---

## 3. Cycle Budgets, Silicon Fmax Margins & Physical Bring-Up SOA

### 3.1 Silicon Fmax Targets vs. Protocol Clocks

| Target Process / Shuttle | Slow (`1.08 V`, `125 °C`, `5.44 ns` SRAM) | Typical (`1.20 V`, `25 °C`) | Fast (`1.32 V`, `-40 °C`) |
| :--- | :---: | :---: | :---: |
| **`TTIHP27a` (`ihp-sg13cmos5l`, 4M — `R18` / `K15`)** | **`62.08 – 65.04 MHz`** | **`102.35 MHz`** | **`153.8 MHz`** |
| **`ihp-sg13g2` (5M — `Run36` / `Run41`)** | **`81.00 – 87.33 MHz`** | **`~125 MHz`** | **`>160 MHz`** |

| Clock Family | Tracks Using This Clock | Real-Time Inner-Loop Budget | Margin vs. `TTIHP27a` Slow (`62 MHz`) | Margin vs. `TTIHP27a` Typ (`102 MHz`) | Margin vs. `ihp-sg13g2` Slow (`81 MHz`) |
| :--- | :--- | :--- | :---: | :---: | :---: |
| **`47.0 / 49.0 MHz`** | Track 6 (`BIO-Bus8` `+4.26%` drift) | Handshaked `BIO-9` `BCLK` stretching (`15 ns` mux, `40 ns` RC) | **`+26.7%`** | `+109%` | `+65.3%` |
| **`48.000 MHz`** | Tracks 1, 2, 3, 5, 7, 9, 10 (VGA), 11, 12 | `4 cyc` (`12 Msps` SDR/LA/VGA), `24 cyc` (1553B hb), `32 cyc` (USB 1.1), `48 cyc` (CAN 2.0B), `64 cyc` (`750k` GCR) | **`+29.3%`** | `+113%` | `+68.8%` |
| **`49.152 MHz`** | Track 10 (Digital Audio) | Exact integers for ALL 3: `8 cyc` (`6.144 Mbaud` S/PDIF), `16 cyc` (`3.072 MHz` PDM & I2S BCLK) | **`+26.3%`** | `+108%` | `+64.8%` |
| **`80.000 MHz`** | Tracks 4, 8, 13 (10BASE-T TX, RX+TX, CAN->Eth GW) | Exact integers for BOTH: `4 cyc` (`50.000 ns` 10BASE-T TX & RX half-bit) + `80 cyc` (`1 Mbps` CAN) | Typ corner (`+27.9%` @ `102 MHz` Typ) | **`+27.9%`** | **`+1.3% – +9.2%`** (3/3 verified Slow SDF!) |

### 3.2 Real-Silicon Bring-Up Hygiene Baked Into Every Firmware

- **Off-Notch PDN Clocking:** All 4 clock families (`47/49`, `48.0`, `49.152`, `80.0 MHz`) strictly avoid the `50 / 62.5 / 75 MHz` package `LC` PDN resonance notches.
- **Tiny Tapeout Shuttle-Mux SOA (`15–28 ns` pin delay):** `-DTV0BIO_SLOW_SPI` (`slowDiv=1` `/4` + `rxLate=1`) verified across all `80 MHz` designs and all **8/8** Dual-PDK Slow SDF runs; `-DTFT8080_SAFE_MUX` widens `BIO-9` `WR#` to `5` cyc (`104.2 ns`); Track 1 SPI Master samples MISO at end of active half-period (`28 ns` RT verified); Track 6 waits cleanly across `15 ns`/chip mux + `40 ns` RC rise.
- **Exact Real-Silicon Timebase Defaults:** `USB_RESET_CYC = 480000u` (`10.0 ms`), `NLP_PERIOD_CYC = 960000u` (`12.000 ms`), `OW_RESET_LOW_CYC = 23040u` (`480.0 µs`), `APRS_TIME_SCALE = 1` (`1200/2200 Hz` `1200 bps`), `VGA_ACTIVE_LINES = 480u` (`525` lines @ `59.52 Hz`), `PS2_INHIBIT_CYC = 4800u` (`100 µs`). Every default silicon build compiles identically within `<= 512 B` `.text.hot` and `<= 512 B` D-TCM.

---

## 4. Dual-PDK Post-GRT Slow SDF Gate-Level Cross-Verification (`8 / 8 PASS`)

Eight flagship protocols spanning **both foundry PDKs** (`ihp-sg13cmos5l` for `TTIHP27a` and `ihp-sg13g2`) were verified under **worst-case Post-GRT Slow SDF (`1.08 V`, `125 °C`, `5.44 ns` 1P SRAM, `-gspecify -ginterconnect -Tmax`, `-DTV0BIO_SLOW_SPI`)** on the unmodified locked `1,259`-FF routed netlists (mechanically audited in [`results/gls_crosscheck_summary.json`](results/gls_crosscheck_summary.json)):

| # | GLS Case ID | PDK & Routed Netlist | Verified FFs | Clock / `bootPort` | `SDF ERR` / Warns | Verified Gate-Level Result | Log |
| :-: | :--- | :--- | :---: | :---: | :---: | :--- | :--- |
| 1 | `gls_t2_ws2812b_cmos5l_slow` | `ihp-sg13cmos5l` (`R18`) | `1,259` | `48.0 MHz` / `00` | **`0 / 0`** | `96/96` bits, `T0H=416.7 ns`, `T1H=791.7 ns`, `cyc=16670` (**PASS**) | `results/logs/gls_t2_ws2812b_cmos5l_slow.log` |
| 2 | `gls_t2_tft8080_safemux_cmos5l_slow` | `ihp-sg13cmos5l` (`R18`) | `1,259` | `48.0 MHz` / `10` | **`0 / 0`** | `43/43` strobes, `104.2 ns` `WR#`, `4.00 MB/s`, `cyc=36963` (**PASS**) | `results/logs/gls_t2_tft8080_safemux_cmos5l_slow.log` |
| 3 | `gls_t4_eth10baset_sg13g2_slow` | `ihp-sg13g2` (`Run36`) | `1,259` | **`80.0 MHz`** / `00` | **`0 / 0`** | `50.000±0.000 ns`, `FCS=0xc9605b80`, `cyc=27511` (**0-cyc RTL identity! PASS**) | `results/logs/gls_t4_eth10baset_sg13g2_slow.log` |
| 4 | `gls_t6_biobus8_2chip_cmos5l_slow` | `ihp-sg13cmos5l` (`2 × R18`) | **`2,518`** | `47/49 MHz` / `10` | **`0 / 0`** | `48 B` (`20 B` burst), `12` col, `arb_fc=1`, `48` stretches, `err_x=(0,0)` (**PASS**) | `results/logs/gls_t6_biobus8_2chip_cmos5l_slow.log` |
| 5 | `gls_t7_sdr_am_cmos5l_slow` | `ihp-sg13cmos5l` (`R18`) | `1,259` | `48.0 MHz` / `00` | **`0 / 0`** | Direct-RF AM RX `r=0.9942`, `3000 Hz`, `19.48 dB` SNR + 2-FSK `0xa53c` (**PASS**) | `results/logs/gls_t7_sdr_am_cmos5l_slow.log` |
| 6 | `gls_t8_eth10baset_rx_tx_sg13g2_slow` | `ihp-sg13g2` (`Run36`) | `1,259` | **`80.0 MHz`** / `00` | **`0 / 0`** | Bad-CRC drop + RFC 826 ARP Reply `50.000±0.000 ns`, `cyc=63539` (**0-cyc RTL identity! PASS**) | `results/logs/gls_t8_eth10baset_rx_tx_sg13g2_slow.log` |
| 7 | `gls_t10_vga_cmos5l_slow` | `ihp-sg13cmos5l` (`R18`) | `1,259` | `48.0 MHz` / `10` | **`0 / 0`** | `RGB332` `256/256` colors, `hsync=1536..1536` (`0`-jit), `0` blank errs (**PASS**) | `results/logs/gls_t10_vga_cmos5l_slow.log` |
| 8 | `gls_t13_can_eth_gw_sg13g2_slow` | `ihp-sg13g2` (`Run36`) | `1,259` | **`80.0 MHz`** / `00` | **`0 / 0`** | CAN->Eth ITCH GW: `0x0a1b2c3d` ACKed, `131.225 µs` lat, `cyc=60261` (**0-cyc RTL identity! PASS**) | `results/logs/gls_t13_can_eth_gw_sg13g2_slow.log` |

---

## 5. Highlight Wire-Level Protocol Transcripts (Verbatim from Persisted Logs)

### Track 13 — Flagship Wire-to-Wire `1 Mbps` CAN 2.0B -> `10 Mbps` 10BASE-T Ethernet/UDP ITCH Gateway (`80.0 MHz` Slow SDF!)
Source: [`can_eth_gw.c`](demos/track13_can_eth_gw/can_eth_gw.c) (`508/512 B` `.text.hot` holding BOTH CAN RX+ACK `300 B` and Ethernet TX `208 B`, `100 B` D-TCM) · Log: `results/logs/gls_t13_can_eth_gw_sg13g2_slow.log`
```text
[L4 UDP]    SrcPort=9000 DstPort=9001 Len=26 WireCsum=0x70d4 CsumChk=0x0000
[L7 ITCH]   Msg='A' Side='B' CanID=0x0a1b2c3d Stock="TV0B" Shares=1500 Price=$125.90 (raw=1259) Tag="GW"
RESULT T13_CAN_ETH_GW PASS clk_mhz=80.0 can_bad_nacked=1 can_rx_id=0x0a1b2c3d can_dut_ack=1 can_stuff=4 eth_hb_min_ns=50.000 eth_hb_max_ns=50.000 eth_fcs=0x75e29f8c gw_lat_us=131.225 can_cs0=0 eth_cs0=0 cyc=60261
```

### Track 8 — Full `10.000 Mbps` 10BASE-T Ethernet RX + TX RFC 826 ARP Responder (`80.0 MHz` Slow SDF!)
Source: [`eth10baset_rx_tx.c`](demos/track8_eth10baset_rx/eth10baset_rx_tx.c) (`88 B` 1-cache-line `20 Msps` RX capture + `208 B` TX = `344 B` `.text.hot`, `292 B` D-TCM) · Log: `results/logs/gls_t8_eth10baset_rx_tx_sg13g2_slow.log`
```text
[L2 CRC-32] Wire FCS=0x41747780 Calc FCS=0x41747780 IEEE-802.3 Residue=0x2144df1c (expect 0x2144df1c)
RESULT T8_ETH10BASET_RX_TX PASS clk_mhz=80.0 rx_bad_crc_dropped=1 rx_arp_ok=1 rx_manch_errs=0 tx_hb_min_ns=50.000 tx_hb_max_ns=50.000 tx_arp_reply_ok=1 rx_cs0=0 tx_cs0=0 fcs=0x41747780 cyc=63539
```

### Track 7 — Direct-RF Software-Defined Radio (`AM IQ RX + 2-FSK TX` on `cmos5l` Slow SDF & `1090 MHz ADS-B + qAdcAssist + APRS`)
Sources: [`sdr_am_rx_tx.c`](demos/track7_sdr/sdr_am_rx_tx.c) (`328 B` `.text.hot`, `0 B` D-TCM) & [`sdr_adsb_aprs.c`](demos/track7_sdr/sdr_adsb_aprs.c) (`478 B` `.text.hot`, `240 B` D-TCM)
```text
[PART A AM-RX] pwm_periods=80 duty=[36..696]/1024 rx_corr=0.9942 peak_hz=3000.0 (exp=3000.0) snr_db=19.48
RESULT T7_SDR_AM PASS clk_mhz=48.0 rx_carrier_mhz=1.500 rx_corr=0.9942 rx_pwm_periods=80 tx_f0_mhz=1.4985 tx_f1_mhz=2.0000 tx_decoded=0xa53c hot_flash_txns=0 cyc=129963
RESULT T7_SDR_ADSB_APRS PASS clk_mhz=48.0 adsb_icao=0x4840d6 adsb_crc24_res=0x000000 adc_res=638 aprs_tx_bytes=10 aprs_fcs_ok=1 aprs_rx_tones=2/2 hot_flash_txns=0 cyc=587734
```

### Track 3 & Track 9 — Low-Speed USB 1.1 HID Keyboard + `WFI`/`EXTI` `4×3` NKRO Matrix Bridge + `bootPort=01` Split Quad PS/2
Sources: [`usb11_hid_kbd.c`](demos/track3_usb11_hid/usb11_hid_kbd.c), [`kbd_matrix_usb_bridge.c`](demos/track9_hid_ps2_kbd/kbd_matrix_usb_bridge.c), [`ps2_host_device.c`](demos/track9_hid_ps2_kbd/ps2_host_device.c)
```text
TRACK3_USB11_HID_PASS cyc=928059 pkts=20 hid="JS"+REL+NAK tx_stuffs=6 rx_stuffs=1 hot_flash_txns=0 turn_cyc=[87..211] turn_bits=[2.72..6.59] flash_03=274 errs=0
RESULT T9_KBD_MATRIX_USB PASS clk_mhz=48.0 wfi_exti_wake=1 nkro_keys=[0x0d,0x16] usb_pkts=33 hid_rpt_desc_len=63 set_idle=1 stall_ok=1 keepalive_ok=1 hot_flash_txns=0 cyc=1225599
RESULT T9_PS2_SPLITQUAD PASS clk_mhz=48.0 boot_port=01 qspi_eb=29 mouse_id=0x00 mouse_pkt=[09,1a,ec] kbd_led=0x02 kbd_scancodes=[1c,f0,1c] od_errs=0 parity_errs=0 cyc=68205
```

### Track 10, Track 11 & Track 12 — Direct `RGB332` VGA, `49.152 MHz` Digital Audio, Avionics (`MIL-STD-1553B` + Bidir `DShot600`), ARM SWD & `12 Msps` Logic Analyzer
```text
RESULT T10_VGA_RGB332 PASS clk_mhz=48.0 lines=22 hsync_cyc=1536..1536 hsync_jit=0 hsync_low=184 vsync_lines=2 blank_errs=0 active_colors=256 frame_crc32=0x73289dcc hot_flash_txns=0 cyc=90775
RESULT T10_AUDIO_SPDIF_PDM_I2S PASS clk_mhz=49.152 spdif_subframes=8/8 spdif_jit=0 pdm_pcm=[16384,-16384] i2s_frames=2/2 hot_flash_txns=0 cyc=22692
RESULT T11_MIL1553B PASS clk_mhz=48.0 bc_tx_words=3 rt_status_rx=0x2800 rt_cmd_rx=0x2c61 rt_reply_words=2 rt_resp_us=9.08 hb_cyc=24..24 sync_ok=1 parity_ok=1 diff_errs=0 hot_flash_txns=0 cyc=20391
RESULT T11_BIDIR_DSHOT600 PASS clk_mhz=48.0 tx_rate_kbps=600 rx_rate_kbps=750 frames=3/3 T0L=625.0..625.0ns T1L=1250.0..1250.0ns gcr_rx=3/3 erpm_us=[596,421,232] crc_ok=3/3 hot_flash_txns=0 cyc=38346
RESULT T12_ARM_SWD PASS clk_mhz=48.0 swclk_mhz=2.142 idcode=0x2ba01477 wait_retries=1 mem_rd=0xcafe1234 txns=7 contention_errs=0 parity_errs=0 hot_flash_txns=0 cyc=41002
RESULT T12_LOGIC_ANALYZER PASS clk_mhz=48.0 rate_msps=12.000 channels=8 samples=256/256 mismatches=0 rle_pairs=28 comp_ratio=4.57x ctz_used=1 hot_flash_txns=0 cyc=28858
```

### Track 4, Track 5 & Track 6 — `12.000 ms` Verilator NLP, Hardened CAN 2.0B/2.0A, and 5-Phase Coupled 2-Chip `2,518`-FF `BIO-Bus8`
```text
T4_ETH10BASET_PASS cyc=986311 clk_mhz=80.0 nlp=2 nlp_per=960000 nlp_jit=0 hb_min_ns=50.000 hb_max_ns=50.000 frame_cs0=0 fcs=0xc9605b80
T5_CAN20B_PASS clk=48.0MHz bitrate=1.000Mbps s1_id=0x0abc1234 s1_data=0xdeadbeef s1_stuff=5 s1_peer_arb_bit=28 s2_rx_id=0x12345600 s2_rx_data=0xcafebabe s2_dut_ack=1 s2_rx_stuff=4 s2_retry_id=0x12345678 s2_retry_data=0x11223344 s2_retry_stuff=2 hot_flash_txns=0 total_cyc=226900 s3_std_id=0x321 s3_std_data=0xcafe s3_dut_ack=1
T6_BIOBUS8_PASS f_a=47.00 f_b=49.00 drift_pct=+4.26 mux=15.0 rc_rise=40.0 cyc_a=334649 cyc_b=348916 wire_bytes=48 burst_bytes=20 col=12 arb_fc=1 stretch_ev=48 max_stretch_ns=4209.0 err_x=(a=0 b=0) fl03=(a=59 b=58) uart_a=[01,02,03,04,05,aa] uart_b=[01,02,03,04,05,aa]
```

---

## 6. Reproducibility & Audit Trail

- **Zero RTL Edits Verified:** Champion worktree (`feat/tv0bio-harvard-pass5bc-hardened`, `HEAD e819a7517`) verified clean (`git status --short` empty); all 24 RTL runs and all 8 Dual-PDK Slow SDF runs target the unmodified locked **`1,259`-FF** RTL/netlists.
- **One-Command Bounded Reproduction:**
  ```bash
  # Build & verify all 13 tracks (24 RTL configs + Track 4 12.000 ms Verilator):
  python3 run_demo_suite.py --workers 2

  # Run all 8 Dual-PDK Post-GRT Slow SDF (1.08V 125C, 5.44ns SRAM) GLS cross-checks:
  python3 run_demo_suite.py --gls-only --workers 2
  ```
- **Machine-Readable Scoreboards:**
  - `24/24` RTL + `12 ms` Verilator + ELF/ISA/footprint audit: [`results/demo_suite_results.json`](results/demo_suite_results.json)
  - `8/8` Dual-PDK Post-GRT Slow SDF GLS audit: [`results/gls_crosscheck_summary.json`](results/gls_crosscheck_summary.json)
  - Full wire-level transcript logs (generated locally by `run_demo_suite.py`): `results/logs/`
