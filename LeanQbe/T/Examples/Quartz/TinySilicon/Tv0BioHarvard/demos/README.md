# TV0Bio-Harvard Programmable I/O Protocol Emulation Demo Suite

Official bare-metal SDK, silicon bring-up demos, and **Jane Street x Tiny Tapeout Protocol Emulator ASIC Competition (`TTIHP27a`, `ihp-sg13cmos5l`)** showcase targeting the locked **`1,259`-FF `TV0Bio-Harvard`** (`tt_um_tv0bio_harvard`) ASIC (`2b7251cd7` / `e819a7517` — **ZERO RTL edits**).

> **Core Thesis:** Rather than burning silicon area on fixed-function USB, Ethernet, CAN, SDR, VGA, audio, avionics, debug, or parallel bus peripherals, **`TV0Bio-Harvard`** pairs a formally verified `1,259`-FF (`171` Always-On + `1,088` clock-gated) **`RV32EMC + Zcb + Zba + Zbb + Zbs + Zbkb + Zbkc + Zicond + Zifencei`** core with **single-cycle register-mapped `BIO-Light` I/O (`x20..x25`)**, **`BIO-9` (`uo_out[5]`)**, hardware edge-wait **`qwait` (`WAIT_UI_EDGE` / `WAIT_UI_RISE` / `WAIT_UIO_LOW` / `ALIGN256`)**, zero-jitter **`deadlinewait` + `WFI`**, pure-digital **`10b DAC/PWM` (`uo_out[7]`) + `1b ΣΔ AdcAssist` (`uo_out[6]`)**, and a **`1 KB` single-port foundry SRAM** split into **`512 B` (`4 × 128 B`) I-Cache / I-TCM** + **`512 B` D-TCM** — emulating **13 full protocol classes (`24` wire-verified configurations + `8/8` Dual-PDK Post-GRT Slow SDF gate-level cross-checks) purely in bare-metal C + inline assembly with `<= 512 B` D-TCM and ZERO external PSRAM.**

---

## Locked Hardware Envelope (`2b7251cd7` / `e819a7517`)

| Property | Locked Silicon Spec |
| :--- | :--- |
| **Flip-Flops / Latches** | **`1,259` Pure-FFs** (`171` Always-On + `1,088` clock-gated behind `lgcp_1`), **`0` latches** |
| **ISA & Microarchitecture** | `RV32EMC + Zcb + Zba (sh1add/sh2add) + Zbb (cpop/ctz/clz/min/max) + Zbs (bexti) + Zbkb (zip/unzip/pack/brev8) + Zbkc (8-cyc clmul/clmulh) + Zicond + Zifencei`; 2-stage overlapped `IF/EX` + `18`-FF fetch buffer + BTFNT |
| **On-Chip Memory** | Single foundry `RM_IHPSG13_1P_256x32_c2_bm_bist` (`1 KB` 1P SRAM) split into **`512 B` (`4 × 128 B`) I-Cache/I-TCM** + **`512 B` D-TCM** (**ZERO external PSRAM required**) |
| **Programmable I/O (`BIO-PIO`)** | Single-cycle `x20` (`cycleCnt`/`qwait`), `x21` (24-bit atomic `{extiPend, uiSync2, bioIn}` / masked `bioOut` + unmasked `BIO-9`), `x22`/`x23` (set/clear), `x24` (`bioDir`), `x25` (`bioMask`/EXTI) |
| **Mixed-Signal Peripherals** | `10b ΣΔ-DAC` / prescaled HW PWM (`+0x30`, `uo_out[7]`, Mode `01` `9.84 ENOB`) + Mode-1 pure-digital `1b ΣΔ` `AdcAssist` (`+0x34`, `uo_out[6]` feedback, `ui_in[2]` input) |
| **Dual-PDK Silicon Targets** | **`TTIHP27a` (`ihp-sg13cmos5l`, 4M):** `62–65 MHz` Slow (`1.08 V 125 °C`), `~102 MHz` Typ (`1.20 V 25 °C`)<br>**`ihp-sg13g2` (5M):** `81–87 MHz` Slow (`1.08 V 125 °C`), `~125 MHz` Typ |
| **PDN Bring-Up Discipline** | Protocol clocks set to **`48.0 MHz`** (`47/49 MHz` Track 6 drift, **`49.152 MHz`** Track 10 exact audio master, **`80.0 MHz`** Tracks 4/8/13 Ethernet/Gateway) — strictly avoiding `50 / 62.5 / 75 MHz` package `LC` PDN resonance notches |

---

## 13-Track Protocol Showcase Suite (`24/24` RTL + `12 ms` Verilator + `8/8` Dual-PDK Slow SDF PASS)

| Track | Demo ID | Protocol & Wire-Level Verification Scope | Clock / `bootPort` | `.text.hot` (`<=512B`) | D-TCM (`<=512B`) | GLS Slow SDF (`SDF ERR=0`) |
| :-: | :--- | :--- | :---: | :---: | :---: | :---: |
| **1** | `t1_sw_uart` | **SW UART TX + Auto-Baud RX:** `500 kbps` & `1.000 Mbps` (`0.000%` avg/edge err), stop-bit framing check + idle timeout | `48.0 MHz` / `10` | `500 B` | `16 B` | RTL |
| **1** | `t1_sw_spi` | **SW SPI M/S (All 4 Modes 0–3):** late MISO sample (`28 ns` TT-mux RT margin), Slave `CS#` abort recovery | `48.0 MHz` / `10` | `428 B` | `8 B` | RTL |
| **1** | `t1_sw_i2c` | **Open-Drain SW I²C M/S:** dual clock-stretching (`3` ext + `3` DUT), SMBus timeout escape, dynamic `2B+SR+1B+STOP` | `48.0 MHz` / `10` | `442 B` | `48 B` | RTL |
| **2** | `t2_ws2812b` | **WS2812B `800 kHz` NeoPixel:** `96/96` bits (`T0H=416.7 ns`, `T1H=791.7 ns`, `0.0 ns` pulse jitter) | `48.0 MHz` / `00` | `118 B` | `12 B` | **`cmos5l` PASS** |
| **2** | `t2_onewire_manch` | **1-Wire DS18B20 (9B + `CLMUL` CRC-8) + `Zbkb` Manchester:** `0xA55A`, `1.20 Mbps` `ZIP`/`UNZIP` (`0`-cyc err) | `48.0 MHz` / `00` | `312 B` | `0 B` | RTL |
| **2** | `t2_dshot600` | **DShot600 (`600 kbps` ESC):** `4/4` frames + CRC-4, exact `T0H=625.0 ns` / `T1H=1250.0 ns` (`0.00%` err) | `48.0 MHz` / `00` | `84 B` | `0 B` | RTL |
| **2** | `t2_tft8080_{turbo,safemux}` | **8-Bit Parallel `8080` TFT (`BIO-9` `WR#`):** `24.0 MHz` peak / `10.97 MB/s` Turbo; `104.2 ns` `WR#` / `4.00 MB/s` Safe TT-Mux | `48.0 MHz` / `10` | `124 B` / `34 B` | `32 B` | **`cmos5l` PASS** |
| **3** | `t3_usb11_hid` | **1.5 Mbps Low-Speed USB 1.1 HID Keyboard:** full enum (`20/20` pkts), `CLMUL` CRC-5/16, HID `"JS"`+REL+NAK, `2.72–6.59b` turn | `48.0 MHz` / `10` | `512 B` | `160 B` | RTL |
| **4** | `t4_eth10baset` | **10BASE-T Ethernet TX (`10.000 Mbps`):** `Zbkb ZIP` `50.000 ± 0.000 ns`, `12.000 ms` `0`-jit NLP, Eth/IP/UDP/ITCH + `CLMUL` CRC-32 | `80.0 MHz` / `00` | `464 B` | `76 B` | **`sg13g2` PASS** |
| **5** | `t5_can20b` | **1.000 Mbps CAN 2.0B + 2.0A:** open-drain wired-AND Arb Win/Loss -> RX -> `CLMUL` CRC-15 -> ACK + Retry + Passive 11b `0x321` | `48.0 MHz` / `10` | `508 B` | `356 B` | RTL |
| **6** | `t6_biobus8` | **2-Chip Coupled `BIO-Bus8` (`8+1`, `2,518` FFs):** `+4.26%` drift (`47/49 MHz`), `15 ns` mux, `40 ns` RC, `0xFC` arb, 5-phase burst | `47 / 49 MHz` / `10` | `344 B` | `0 B` | **`2×cmos5l` PASS** |
| **7** | `t7_sdr_am` | **Direct-RF SDR AM RX + NCO 2-FSK TX:** `1.5 MHz` 1-bit `Zbb CPOP` IQ AM -> `DAC_MODE_PWM1` (`r=0.9945`, `19.8 dB` SNR) + `0xA53C` FSK | `48.0 MHz` / `00` | `328 B` | `0 B` | **`cmos5l` PASS** |
| **7** | `t7_sdr_adsb_aprs` | **`1090 MHz` ADS-B DF17 + `qAdcAssist` + VHF APRS:** `KLM1023` (`CLMUL` CRC-24=0), `adc=638/1024`, Bell 202 HDLC/AFSK TX + Goertzel RX | `48.0 MHz` / `00` | `478 B` | `240 B` | RTL |
| **8** | `t8_eth10baset_rx_tx` | **Full `10.000 Mbps` 10BASE-T Ethernet RX + TX ARP Responder:** `88 B` `20 Msps` RX, drops bad-CRC, RFC 826 ARP Reply `50.000 ± 0.000 ns` | `80.0 MHz` / `00` | `344 B` | `292 B` | **`sg13g2` PASS** |
| **9** | `t9_ps2` | **Bidirectional PS/2 Mouse Host + Keyboard Device (`bootPort=01` Split Quad!):** `qspi_eb=29`, `[09,1A,EC]`, Set-2 `[1C,F0,1C]`, `0` OD/par errs | `48.0 MHz` / `01` | `382 B` | `0 B` | RTL |
| **9** | `t9_kbd_usb` | **Deep-Sleep `4×3` Matrix (`WFI`+`EXTI`+NKRO) -> USB 1.1 HID:** bounce-rejected `[0x0D,0x16]`, `33/33` pkts w/ 63B Rpt Desc, `SET_IDLE`, `STALL`, Keep-Alive | `48.0 MHz` / `10` | `512 B` | `232 B` | RTL |
| **10** | `t10_vga` | **Direct `RGB332` 256-Color VGA (`320×240 @ 60 Hz`):** `BIO-9` `HSYNC` `1536..1536` (`0`-jit), `0` blank errs, `256/256` colors, `12 MHz` px | `48.0 MHz` / `10` | `448 B` | `80 B` | **`cmos5l` PASS** |
| **10** | `t10_audio` | **Digital Audio Suite (`49.152 MHz` exact):** `48 kHz` S/PDIF BMC (`0`-jit) + `3.072 MHz` PDM Mic `CPOP` + `48 kHz` Stereo I2S loopback | `49.152 MHz` / `00` | `458 B` | `104 B` | RTL |
| **11** | `t11_mil1553` | **`MIL-STD-1553B` (`1.000 Mbps` Bi-Phase Manchester II):** BC TX + RT#5 `9.08 µs` reply, `24..24` cyc/hb (`0`-jit), `Zbkb ZIP/UNZIP` + `CPOP` | `48.0 MHz` / `00` | `508 B` | `72 B` | RTL |
| **11** | `t11_bidir_dshot` | **Bidirectional `DShot600` (Betaflight EDT):** `600 kbps` inv-DShot TX (`0.00%` err) + `28 µs` turn + `750 kbps` GCR `5b/4b` eRPM `[596,421,232] µs` | `48.0 MHz` / `10` | `350 B` | `24 B` | RTL |
| **12** | `t12_swd` | **Bidirectional ARM ADIv5.2 SWD Debug Probe:** `0xE79E` switch, `2.142 MHz` `SWCLK`, `IDCODE=0x2BA01477`, live `WAIT` retry, `MEM-AP 0xCAFE1234` | `48.0 MHz` / `10` | `496 B` | `92 B` | RTL |
| **12** | `t12_logic_analyzer` | **`12.000 Msps` 8-Channel Triggered Logic Analyzer:** `72 B` hot capture (`4 cyc/samp`) + `Zbb CTZ` RLE (`4.57×`) + `CLMUL` CRC-8 -> `256/256` exact | `48.0 MHz` / `10` | `72 B` | `392 B` | RTL |
| **13** | `t13_can_eth_gw` | **Flagship Wire-to-Wire `1 Mbps` CAN 2.0B -> `10 Mbps` 10BASE-T Ethernet/UDP ITCH Gateway:** NACKs bad CRC, ACKs `0x0A1B2C3D`, `131.2 µs` lat, `0.000 ns` Eth jit | `80.0 MHz` / `00` | `508 B` | `100 B` | **`sg13g2` PASS** |

---

## Quick Start (One-Command Reproducible Verification)

Every build and simulation command is automatically bounded via `systemd-run --user --scope --quiet -p MemoryMax=4G -p MemorySwapMax=0 -p CPUQuota=200% -- nice -n 10`.

```bash
# 1. Build & verify all 13 tracks (24 RTL runs + Track 4 12.000 ms Verilator NLP)
python3 run_demo_suite.py --workers 2
# (or: make rtl)

# 2. Run a single track (1..13) or single demo ID
python3 run_demo_suite.py --track 7
python3 run_demo_suite.py --only t13_can_eth_gw

# 3. Run all 8 Dual-PDK Post-GRT Slow SDF (1.08V 125C, 5.44ns SRAM) GLS cross-checks!
python3 run_demo_suite.py --gls-only --workers 2
# (or both RTL + GLS: make gls)
```

---

## Repository Layout

```text
tv0bio-harvard-demo-suite/
├── README.md                    # This guide
├── COMPETITION_PORTFOLIO.md     # Judge-ready 13-track technical portfolio: cycle budgets, Fmax margins, GLS SDF & transcripts
├── run_demo_suite.py            # Reproducible master build + 24 RTL + 12 ms Verilator + 8 Dual-PDK Slow SDF runner
├── Makefile                     # Convenience targets (rtl, gls, gls-only, track1..track13)
├── sdk/
│   ├── tv0bio.h                 # Pass-5BC 1,259-FF SDK header (BIO-Light, BIO-9, EXTI, WFE, DAC/ADC, Zba/Zbb/Zbkb/Zbkc CRCs)
│   ├── tv0bio.ld                # Linker script mechanically enforcing SIZEOF(.text.hot) <= 512 B & _dtcm_used <= 512 B
│   ├── crt0.S                   # Auto-bootPort startup (Quad 0xEB on 00/01, 1-bit SPI 0x03 on 10, rxLate, UART 0xAA status)
│   ├── compiler_rt.c            # Freestanding builtins + weak vectored ISR stubs
│   └── build_fw.py              # Bare-metal clang/ld.lld builder with ELF section & ISA telemetry audit
├── sim/
│   ├── sim_cells.v              # Behavioral sg13g2/sg13cmos5l ICG + 1P 256x32 SRAM models for RTL sim
│   ├── qspi_flash_model.sv      # Reusable W25Q128JV SPI/QSPI Flash model (0x03 + 0xEB, bootPort 00/01/10)
│   ├── uart_rx_mon.sv           # External-pin HW UART TX monitor (uo_out[4], baudDiv=8)
│   └── tb_t{1..13}_*.sv         # Strictly 8-port wire-level protocol-checker testbenches (RTL & SDF GLS compatible!)
├── demos/
│   ├── track1_biopio/           # SW UART Auto-Baud, SW SPI 4-Mode M/S, SW I2C M/S w/ Dual Clock-Stretching + SMBus TO
│   ├── track2_timing_display/   # WS2812B 800 kHz, 1-Wire 9B CRC-8 + Manchester, DShot600, 8-bit 8080 TFT w/ BIO-9
│   ├── track3_usb11_hid/        # 1.5 Mbps Low-Speed USB 1.1 HID Keyboard Device
│   ├── track4_eth10baset/       # 10.000 Mbps 10BASE-T Ethernet TX (ZIP Manchester + CLMUL CRC-32 + ITCH + 12 ms NLP)
│   ├── track5_can20b/           # 1.000 Mbps CAN 2.0B + 2.0A (Arb Win/Loss + Pipelined CLMUL CRC-15 + Passive RX/ACK)
│   ├── track6_biobus8/          # Reusable BIO-Bus8 (8+1) C SDK (incl. Fast Burst API) + Coupled 2-Chip Firmware
│   ├── track7_sdr/              # Direct-RF 1.5 MHz IQ AM RX + NCO 2-FSK TX; 1090 MHz ADS-B DF17 + qAdcAssist + APRS
│   ├── track8_eth10baset_rx/    # Full 10.000 Mbps 10BASE-T Ethernet RX + TX RFC 826 ARP Responder
│   ├── track9_hid_ps2_kbd/      # PS/2 Mouse/Keyboard (bootPort=01 Split Quad) + Deep-Sleep 4x3 Matrix->USB 1.1 HID
│   ├── track10_vga_audio/       # Direct RGB332 256-Color VGA (BIO-9) + 49.152 MHz S/PDIF BMC / PDM Mic / Stereo I2S
│   ├── track11_avionics/        # MIL-STD-1553B (BC+RT) + Bidirectional DShot600 (600k TX + 750k GCR eRPM RX)
│   ├── track12_debug_la/        # Bidirectional ARM ADIv5.2 SWD Host Probe + 12.000 Msps 8-Ch Zbb CTZ RLE Logic Analyzer
│   └── track13_can_eth_gw/      # Flagship Wire-to-Wire 1 Mbps CAN 2.0B -> 10 Mbps 10BASE-T Ethernet/UDP ITCH Gateway
└── results/
    ├── demo_suite_results.json      # Machine-readable 24/24 RTL + 12 ms Verilator + ELF/ISA telemetry scoreboard
    ├── gls_crosscheck_summary.json  # Dual-PDK Post-GRT Slow SDF (1.08V 125C) 8/8 GLS audit (SDF ERROR == 0)
    └── logs/                        # Full persisted RTL, Verilator & Slow SDF wire-protocol transcript logs
```

---

## Board Bring-Up & `bootPort` Wiring Summary

- **`bootPort = 2'b00` (Stock Tiny Tapeout QSPI PMOD on `uio[7:0]`):** Tracks 2 (WS2812B / 1-Wire / DShot600), 4 (10BASE-T TX), 7 (Direct-RF SDR AM/ADS-B/APRS), 8 (10BASE-T RX+TX), 10 (Digital Audio), 11 (`MIL-STD-1553B`), 13 (CAN->Ethernet Gateway). `uo_out[3:0]`, `uo_out[6:7]` (`AdcAssist`/`DAC_PWM`), and `ui_in[5:0]` are all free (`uo_out[4]` = HW UART TX). Compile with `-DTV0BIO_SLOW_SPI` (`slowDiv=1` `/4` + `rxLate=1`) for `80 MHz` / `28 ns` TT shuttle-mux SOA compliance.
- **`bootPort = 2'b01` (Split Quad Flash on `uio[3:0]` + `uo_out[2:0]`):** Track 9 (`t9_ps2`) — keeps `4×` Quad `0xEB` refills while freeing **`uio[7:4]`** for open-drain bidirectional `PS2_CLK`/`PS2_DATA`!
- **`bootPort = 2'b10` (1-bit SPI Flash on `uo_out[3:0]`/`ui_in[0]`):** Tracks 1 (UART/SPI/I²C), 2 (`8080` TFT), 3 (USB 1.1 HID), 5 (CAN 2.0B/2.0A), 6 (`BIO-Bus8`), 9 (`4×3` Matrix->USB HID), 10 (`RGB332` VGA), 11 (Bidir DShot600), 12 (ARM SWD & `12 Msps` LA) — frees **all 8 bidirectional `uio[7:0]` pins + `uo_out[5]` (`BIO-9`) + `uo_out[7]` (`DAC_PWM`) + `ui_in[3:1]`**!
- **Full Technical Analysis & Judge Portfolio:** See [COMPETITION_PORTFOLIO.md](COMPETITION_PORTFOLIO.md).
