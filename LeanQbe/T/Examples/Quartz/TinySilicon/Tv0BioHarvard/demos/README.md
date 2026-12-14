# TV0Bio-Harvard Programmable I/O Protocol Emulation Demo Suite

Official bare-metal SDK, silicon bring-up demos, and **Jane Street x Tiny Tapeout Protocol Emulator ASIC Competition (`TTIHP27a`, `ihp-sg13cmos5l`)** showcase targeting the locked **`1,264`-FF Pass-5D `TV0Bio-Harvard`** (`tt_um_tv0bio_harvard`) ASIC (**ZERO RTL edits**).

> **Core Thesis:** Rather than burning silicon area on fixed-function USB, Ethernet, CAN, crypto AEAD, SD/MMC, HUB75, GPIB, SENT/LIN, SDR, VGA, NTSC, IR, JTAG, NFC, MIDI, DMX512/RDM, ISO 7816-3, Joybus, audio, avionics, debug, or parallel bus peripherals, **`TV0Bio-Harvard`** pairs a formally verified `1,264`-FF (`171` Always-On + `1,093` clock-gated, Dual-PDK Tier-1 `ZeroGap` CEC verified) **`RV32EMC + Zcb + Zba + Zbb + Zbs + Zbkb + Zbkc + Zicond + Zifencei`** core with **single-cycle register-mapped `BIO-Light` I/O (`x20..x25`)**, **3 dedicated unmasked strobes (`BIO-9/10/11` on `uo_out[5:7]`)**, zero-jumper hardware edge/level-wait **`qwait` (`WAIT_UI_EDGE` / `WAIT_UI_RISE` / `WAIT_UIO_LOW` / `WAIT_UIO_HIGH` + `edgeSrcUio`)**, hardware **`RAW_SPI` (`CS#`-hold + `8/16/32b` + `rxLate`)**, zero-jitter **`deadlinewait` + `WFI`**, pure-digital **`10b DAC/PWM` (`uo_out[7]`) + `1b ΣΔ AdcAssist` (`uo_out[6]`)**, and a **`1 KB` single-port foundry SRAM** split into **`512 B` (`4 × 128 B`) I-Cache / I-TCM** + **`512 B` D-TCM** — emulating **21 full protocol domains (`40` wire-verified configurations + Track 4 `12.000 ms` Verilator + `14/14` Dual-PDK Post-GRT Slow SDF gate-level cross-checks) purely in bare-metal C + inline assembly with `<= 512 B` D-TCM and ZERO external PSRAM.**

---

## Locked Pass-5D Hardware Envelope (`1,264` Pure-FFs)

| Property | Locked Silicon Spec |
| :--- | :--- |
| **Flip-Flops / Latches** | **`1,264` Pure-FFs** (`171` Always-On + `1,093` clock-gated behind `lgcp_1`), **`0` latches** |
| **ISA & Microarchitecture** | `RV32EMC + Zcb + Zba (sh1add/sh2add) + Zbb (cpop/ctz/clz/min/max) + Zbs (bexti) + Zbkb (zip/unzip/pack/brev8) + Zbkc (8-cyc clmul/clmulh) + Zicond + Zifencei`; 2-stage overlapped `IF/EX` + `18`-FF fetch buffer + BTFNT |
| **On-Chip Memory** | Single foundry `RM_IHPSG13_1P_256x32_c2_bm_bist` (`1 KB` 1P SRAM) split into **`512 B` (`4 × 128 B`) I-Cache/I-TCM** + **`512 B` D-TCM** (**ZERO external PSRAM required**) |
| **Programmable I/O (`BIO-PIO`)** | Single-cycle `x20` (`cycleCnt`/`qwait`), `x21` (24-bit atomic `{extiPend, uiSync2, bioIn}` / masked `bioOut[7:0]` + unmasked `bioOut[10:8]` = **`BIO-9/10/11`** on `uo_out[5:7]` via `IO_CFG_BIO_HI_EN`), `x22`/`x23` (11-bit set/clear), `x24` (`bioDir`), `x25` (`bioMask`/EXTI) |
| **Pass-5D Hardware Upgrades (`+5` FFs)** | **A1+A2+F (`RAW_SPI`):** `QSPI_RAW_CS_HOLD` holds `CS1#/CS2#` LOW across `sb`/`sh`/`sw` (`8/16/32b` LE) bursts + `rxLate` on `RAW_SPI` Mode 0 (`24 MHz` SCK clearing `22 ns` delay)<br>**B (`bootPort=00` unlock):** `uioBioEn[7:6]` unlocks `uio[7:6]` alongside Stock TT Quad-XIP Flash on `uio[5:0]`<br>**C (`BIO-10/11`):** `IO_CFG[27]` (`bioHiEn`) routes unmasked `bioOut[9:10]` -> `uo_out[6:7]`<br>**D0+D1 (Zero-Jumper `qwait`):** `QWAIT_UIO_HIGH (0xF)` + `IO_CFG[26]` (`edgeSrcUio`) route `uio_in[7:0]` directly into `WfePatAon` edges & `qwait` with **0 external `ui_in` jumpers** |
| **Mixed-Signal Peripherals** | `10b ΣΔ-DAC` / prescaled HW PWM (`+0x30`, `uo_out[7]`, Mode `01` `9.84 ENOB` @ `46.875 kHz`) + Mode-1 pure-digital `1b ΣΔ` `AdcAssist` (`+0x34`, `uo_out[6]` feedback, `ui_in[2]` input) |
| **PDN Bring-Up Discipline** | Protocol clocks set to **`48.0 MHz`** (`47/49 MHz` Track 6 drift, **`49.152 MHz`** Tracks 10 & 20 exact audio master, **`80.0 MHz`** Tracks 4/8/13/18 Ethernet/Crypto/Gateway) — strictly avoiding `50 / 62.5 / 75 MHz` package `LC` PDN resonance notches |

---

## 21-Track Pass-5D Showcase Suite (`40/40` RTL + `12 ms` Verilator + `14/14` Dual-PDK Slow SDF PASS)

| Track | Demo ID | Protocol & Wire-Level Verification Scope | Clock / `bootPort` | `.text.hot` (`<=512B`) | D-TCM (`<=512B`) | GLS Slow SDF (`SDF ERR=0`) |
| :-: | :--- | :--- | :---: | :---: | :---: | :---: |
| **1** | `t1_sw_uart` | **SW UART TX + Auto-Baud RX:** `500 kbps` & `1.000 Mbps` (`0.000%` avg/edge err), stop-bit framing check + idle timeout | `48.0 MHz` / `10` | `500 B` | `16 B` | RTL |
| **1** | `t1_sw_spi` | **SW SPI M/S (All 4 Modes 0–3, 0 jumpers `D1`):** late MISO sample (`28 ns` TT-mux RT margin), Slave `CS#` abort recovery | `48.0 MHz` / `10` | `416 B` | `8 B` | RTL |
| **1** | `t1_sw_i2c` | **Open-Drain SW I²C M/S (0 jumpers `D0+D1`):** `QWAIT_UIO_HIGH`, dual clock-stretching (`3` ext + `3` DUT), SMBus TO, `2B+SR+1B` | `48.0 MHz` / `10` | `442 B` | `48 B` | RTL |
| **2** | `t2_ws2812b` | **WS2812B `800 kHz` NeoPixel:** `96/96` bits (`T0H=416.7 ns`, `T1H=791.7 ns`, `0.0 ns` pulse jitter) | `48.0 MHz` / `00` | `118 B` | `12 B` | **`cmos5l` PASS** |
| **2** | `t2_onewire_manch` | **1-Wire DS18B20 (9B + `CLMUL` CRC-8) + `Zbkb` Manchester:** `0xA55A`, `1.20 Mbps` `ZIP`/`UNZIP` (`0`-cyc err) | `48.0 MHz` / `00` | `312 B` | `0 B` | RTL |
| **2** | `t2_dshot600` | **DShot600 (`600 kbps` ESC):** `4/4` frames + CRC-4, exact `T0H=625.0 ns` / `T1H=1250.0 ns` (`0.00%` err) | `48.0 MHz` / `00` | `84 B` | `0 B` | RTL |
| **2** | `t2_tft8080_{turbo,safemux}` | **8-Bit Parallel `8080` TFT (`BIO-9` `WR#` + native `BIO-11` `D/C#`):** `10.97 MB/s` Turbo; `104.2 ns` `WR#` / `4.00 MB/s` Safe TT-Mux | `48.0 MHz` / `10` | `124 B` / `34 B` | `32 B` | **`cmos5l` PASS** |
| **3** | `t3_usb11_hid` | **1.5 Mbps Low-Speed USB 1.1 HID Keyboard (0 jumpers `D1`):** full enum (`20/20` pkts), `CLMUL` CRC-5/16, `"JS"`+REL+NAK | `48.0 MHz` / `10` | `512 B` | `160 B` | RTL |
| **4** | `t4_eth10baset` | **10BASE-T Ethernet TX (`10.000 Mbps`):** `Zbkb ZIP` `50.000±0.000 ns`, `12.000 ms` `0`-jit NLP (Verilator), Eth/IP/UDP/ITCH + CRC-32 | `80.0 MHz` / `00` | `464 B` | `76 B` | **`sg13g2` PASS** |
| **5** | `t5_can20b` | **1.000 Mbps CAN 2.0B + 2.0A:** open-drain wired-AND Arb Win/Loss -> RX -> `CLMUL` CRC-15 -> ACK + Retry + Passive 11b `0x321` | `48.0 MHz` / `10` | `508 B` | `356 B` | RTL |
| **6** | `t6_biobus8` | **2-Chip Coupled `BIO-Bus8` (`8+1`, `2,528` FFs):** `+4.26%` drift (`47/49 MHz`), `15 ns` mux, `40 ns` RC, `0xFC` arb, 5-phase burst | `47 / 49 MHz` / `10` | `344 B` | `0 B` | **`2×cmos5l` PASS** |
| **7** | `t7_sdr_am` | **Direct-RF SDR AM RX + NCO 2-FSK TX:** `1.5 MHz` 1-bit `Zbb CPOP` IQ AM -> `DAC_MODE_PWM1` (`r=0.9945`) + `0xA53C` FSK | `48.0 MHz` / `00` | `328 B` | `0 B` | **`cmos5l` PASS** |
| **7** | `t7_sdr_adsb_aprs` | **`1090 MHz` ADS-B DF17 + `qAdcAssist` + VHF APRS:** `KLM1023` (`CLMUL` CRC-24=0), `adc=638/1024`, Bell 202 HDLC/AFSK TX + Goertzel RX | `48.0 MHz` / `00` | `478 B` | `240 B` | RTL |
| **8** | `t8_eth10baset_rx_tx` | **Full `10.000 Mbps` 10BASE-T Ethernet RX + TX ARP Responder:** `88 B` `20 Msps` RX, drops bad-CRC, RFC 826 ARP Reply `50.000±0.000 ns` | `80.0 MHz` / `00` | `344 B` | `292 B` | **`sg13g2` PASS** |
| **9** | `t9_ps2` | **Bidirectional PS/2 Mouse Host + Kbd Device (`bootPort=01` Split Quad, 0 jumpers `D1`):** `qspi_eb=23`, `[09,1A,EC]`, Set-2 `[1C,F0,1C]` | `48.0 MHz` / `01` | `382 B` | `0 B` | RTL |
| **9** | `t9_kbd_usb` | **Deep-Sleep `4×3` Matrix (`WFI`+`EXTI`+NKRO) -> USB 1.1 HID (0 jumpers `D1`):** `[0x0D,0x16]`, `33/33` pkts, 63B Rpt Desc, `STALL`, Keep-Alive | `48.0 MHz` / `10` | `512 B` | `232 B` | RTL |
| **10** | `t10_vga` | **Direct `RGB332` 256-Color VGA (`BIO-9` `HSYNC` + native `BIO-11` `VSYNC`):** `hsync=1536..1536` (`0`-jit), `0` blank errs, `256/256` colors | `48.0 MHz` / `10` | `432 B` | `80 B` | **`cmos5l` PASS** |
| **10** | `t10_audio` | **Digital Audio Suite (`49.152 MHz` exact):** `48 kHz` S/PDIF BMC (`0`-jit) + `3.072 MHz` PDM Mic `CPOP` + `48 kHz` Stereo I2S loopback | `49.152 MHz` / `00` | `458 B` | `104 B` | RTL |
| **11** | `t11_mil1553` | **`MIL-STD-1553B` (`1.000 Mbps` Bi-Phase Manchester II):** BC TX + RT5 `9.08 µs` reply, `24..24` cyc/hb (`0`-jit), `Zbkb ZIP/UNZIP` + `CPOP` | `48.0 MHz` / `00` | `508 B` | `72 B` | RTL |
| **11** | `t11_bidir_dshot` | **Bidirectional `DShot600` (Betaflight EDT, 0 jumpers `D1`):** `600 kbps` inv-TX (`0.00%` err) + `28 µs` turn + `750 kbps` GCR eRPM `[596,421,232] µs` | `48.0 MHz` / `10` | `350 B` | `24 B` | RTL |
| **12** | `t12_swd` | **Bidirectional ARM ADIv5.2 SWD Debug Probe:** `0xE79E` switch, `2.142 MHz` `SWCLK`, `IDCODE=0x2BA01477`, live `WAIT` retry, `MEM-AP 0xCAFE1234` | `48.0 MHz` / `10` | `496 B` | `92 B` | RTL |
| **12** | `t12_logic_analyzer` | **`12.000 Msps` 8-Channel Triggered Logic Analyzer (0 jumpers `D1`):** `72 B` hot capture (`4 cyc/samp`) + `Zbb CTZ` RLE (`4.57×`) + `CLMUL` CRC-8 | `48.0 MHz` / `10` | `72 B` | `392 B` | RTL |
| **13** | `t13_can_eth_gw` | **Flagship Wire-to-Wire `1 Mbps` CAN 2.0B -> `10 Mbps` 10BASE-T Ethernet/UDP ITCH Gateway:** NACKs bad CRC, ACKs `0x0A1B2C3D`, `131.2 µs` lat | `80.0 MHz` / `00` | `508 B` | `100 B` | **`sg13g2` PASS** |
| **14** | `t14_sdcard_rawspi` | **`24.0 MHz` SDHC FAT32 Reader (`Pass-5D A1+A2+F`):** `RAW_SPI` `8/16/32b` + `525 B` glitch-free `CS2#`-hold + `rxLate=1` (`22 ns` MISO), `44 B` D-TCM, `CLMUL` CRC-16 `0x20dd` | `48.0 MHz` / `00` | `444 B` | `44 B` | **`cmos5l` PASS** |
| **14** | `t14_hub75` | **Dual-Scan `32×8` HUB75 RGB Matrix (`Pass-5D C`):** simultaneous `BIO-9=CLK (12.0 MHz)` / `BIO-10=LAT` / `BIO-11=OE#`, exact `1:2:4:8` BCM, `0` ghost errs, `256/256` px | `48.0 MHz` / `10` | `496 B` | `64 B` | **`cmos5l` PASS** |
| **15** | `t15_usb_quad` | **Stock-TT-PMOD Quad-XIP USB 1.1 HID Boot Mouse (`Pass-5D B+D1`):** `bootPort=00` `qspi_eb=257`, `0` jumpers on `uio[7:6]`, `19/19` pkts in `331k` cyc (**`2.8×` faster**!) | `48.0 MHz` / `00` | `510 B` | `160 B` | RTL |
| **15** | `t15_joybus` | **Bidirectional `250 kbps` N64 / GameCube Joybus (`Pass-5D B+D0+D1`):** `bootPort=00` single-wire OD `uio[6]`, `0` jumpers, Host + Emulated Controller, `od_errs=0` | `48.0 MHz` / `00` | `430 B` | `28 B` | RTL |
| **16** | `t16_bus8080_rw` | **Bidirectional 8-Bit Intel `8080` Read+Write Bus (`Pass-5D C`):** simultaneous `BIO-9=WR#` / `BIO-10=RD#` / `BIO-11=A0`, `10.38 MB/s` WR / `4.80 MB/s` RD, `CLMUL` CRC-16, `0` mutex/cont errs | `48.0 MHz` / `10` | `488 B` | `68 B` | RTL |
| **16** | `t16_iso7816` | **ISO/IEC 7816-3 `T=0` Smartcard Reader (`bootPort=01` Split Quad + `D0+D1`):** `qspi_eb=42`, `0` jumpers, ATR `0x3B "TV"`, `SELECT` + `GET CHALLENGE 0xdeadbeef`, live §7.3.1 parity-NACK retry | `48.0 MHz` / `01` | `472 B` | `56 B` | RTL |
| **17** | `t17_midi_synth` | **Real-Time 4-Voice Polyphonic MIDI Chiptune Synth (`Pass-5D B+D1`):** `uio[6]` MIDI RX -> `46.875 kHz` `PWM1` (25%/50% Pulse + Tri + LFSR Perc), C6/E6/G6 DFT peaks `+18..20 dB`, exact silence | `48.0 MHz` / `00` | `498 B` | `96 B` | RTL |
| **17** | `t17_dmx512` | **`250 kbps` RS-485 `DMX512-A` + Bidirectional `RDM` (ANSI E1.20, `Pass-5D B+D1`):** `uio[7:6]` DI/RO+DE, `16/16` slots (`0.189%` baud err), RDM Req + 45B Reply (`Model=0x1264`), `0` cont errs | `48.0 MHz` / `00` | `444 B` | `80 B` | RTL |
| **18** | `t18_ascon_eth10baset` | **NIST SP 800-232 `Ascon-128a` AEAD + `CLMUL` Toeplitz PUF `10BASE-T` NIC:** `48` `Zbkb ZIP/UNZIP` across L1 Manchester & L7 Ascon, drops tampered frame, encrypted ITCH Ack `50.000±0.000 ns` | `80.0 MHz` / `00` | `344 B` | `236 B` | **`sg13g2` PASS** |
| **18** | `t18_usb_fido_token` | **Stock-TT-PMOD Quad-XIP USB 1.1 `FIDO/U2F` Security Key (`Pass-5D B+D1`):** `qspi_eb=472`, `0` jumpers, Control OUT challenge -> 128-bit `Ascon-128a` attestation tag on EP1 IN + single-use `NAK` | `48.0 MHz` / `00` | `510 B` | `180 B` | RTL |
| **19** | `t19_ps2_to_usb_bridge` | **Live Active `PS/2 -> USB 1.1 HID` Converter (`bootPort=01` Split Quad + `D1`):** `qspi_eb=382`, `0` jumpers, live open-drain Set-2 (`Zbb CPOP` parity) -> USB HID `"[0d,00,16,00]+NAK"` | `48.0 MHz` / `01` | `510 B` | `160 B` | RTL |
| **19** | `t19_gpib_ieee488` | **IEEE-488 `GPIB` SCPI Lab Instrument (`Pass-5D C`):** `BIO-9/10/11` `DAV#/NRFD#/NDAC#` 3-wire interlocked handshake, `*IDN?` -> `"TV0BIO-HARVARD,1264FF"`, live listener & talker stretching | `48.0 MHz` / `10` | `508 B` | `48 B` | **`cmos5l` PASS** |
| **20** | `t20_sent_lin_auto` | **Automotive `SAE J2716 SENT` + Open-Drain `LIN 2.2` (`Pass-5D B+D1`):** `0` jumpers on `uio[7:6]`, exact `3.0 µs/tick` SENT TX + `+2.78%` auto-cal RX (`CLMUL` CRC-4) + `LIN 2.2` Master/Slave | `48.0 MHz` / `00` | `500 B` | `72 B` | RTL |
| **20** | `t20_pdm_fft_display` | **End-to-End Audio Spectrum Analyzer (`49.152 MHz`, `Pass-5D C`):** `3.072 MHz` PDM (`BIO-11`, `0`-jit) -> `Zbb CPOP` CIC -> `32`-pt Q15 FFT -> `8080` TFT bar-graph VRAM blit (`peak_bins=[4,11]`, `noise_max=0`) | `49.152 MHz` / `10` | `496 B` | `144 B` | **`cmos5l` PASS** |
| **21** | `t21_ntsc_ir_remote` | **Composite RS-170 `NTSC` Video + `38.0 kHz` `NEC` IR Transceiver (`Pass-5D C`):** `BIO-11` exact `38.00 kHz` IR TX + `QWAIT` IR RX rendered into `3050..3050`-cyc (`0`-jit) 4-level NTSC + VSYNC serration | `48.0 MHz` / `00` | `504 B` | `120 B` | RTL |
| **21** | `t21_jtag_nfc` | **IEEE 1149.1 4-Wire `JTAG` TAP Master + `106 kbps` `ISO 14443-A` NFC Reader (`D1`):** `IDCODE/BYPASS/EXTEST` + Modified Miller `REQA/AC/SELECT/SAK`, `848 kHz` subcarrier RX + `CLMUL CRC_A` | `48.0 MHz` / `10` | `396 B` | `276 B` | **`cmos5l` PASS** |

---

## Quick Start (One-Command Reproducible Verification)

Every build and simulation command is automatically bounded via `systemd-run --user --scope --quiet -p MemoryMax=4G -p MemorySwapMax=0 -p CPUQuota=200% -- nice -n 10`. Pass your exported Pass-5D RTL path via `TV0BIO_RTL` (or `--rtl`) and optional LLVM path via `TV0BIO_CLANG_DIR` (if `clang`/`ld.lld` are not already on `PATH`).

```bash
# 1. Build & verify all 21 tracks (40 RTL configs + Track 4 12.000 ms Verilator NLP)
TV0BIO_RTL=/path/to/tt_um_tv0bio_harvard_p5d.v python3 run_demo_suite.py --workers 2
# (or: TV0BIO_RTL=... make rtl)

# 2. Run a single track (1..21) or single demo ID
TV0BIO_RTL=/path/to/tt_um_tv0bio_harvard_p5d.v python3 run_demo_suite.py --track 18
TV0BIO_RTL=/path/to/tt_um_tv0bio_harvard_p5d.v python3 run_demo_suite.py --only t20_pdm_fft_display

# 3. Run all 14 Dual-PDK Post-GRT Slow SDF (1.08V 125C, 5.44ns SRAM) GLS cross-checks!
TV0BIO_NL_C5=/path/to/cmos5l.nl.v TV0BIO_SDF_C5=/path/to/cmos5l_slow.sdf \
TV0BIO_SRAM_C5=/path/to/sram_c5_slow.v \
TV0BIO_NL_G2=/path/to/sg13g2.nl.v TV0BIO_SDF_G2=/path/to/sg13g2_slow.sdf \
TV0BIO_SRAM_G2=/path/to/sram_g2_slow.v \
python3 run_demo_suite.py --gls-only --workers 2
```

---

## Repository Layout

```text
demos/
├── README.md                    # This guide
├── COMPETITION_PORTFOLIO.md     # Judge-ready 21-track technical portfolio: cycle budgets, Fmax margins, GLS SDF & transcripts
├── run_demo_suite.py            # Reproducible master build + 40 RTL + 12 ms Verilator + 14 Dual-PDK Slow SDF runner
├── Makefile                     # Convenience targets (rtl, gls, gls-only, track1..track21)
├── sdk/
│   ├── tv0bio.h                 # Pass-5D 1,264-FF SDK header (BIO-Light, BIO-9/10/11, RAW_SPI CS-hold, D0/D1 qwait, DAC/ADC, Zba/Zbb/Zbkb/Zbkc)
│   ├── tv0bio.ld                # Linker script mechanically enforcing SIZEOF(.text.hot) <= 512 B & _dtcm_used <= 512 B
│   ├── crt0.S                   # Auto-bootPort startup (Quad 0xEB on 00/01, 1-bit SPI 0x03 on 10, rxLate, UART 0xAA status)
│   ├── compiler_rt.c            # Freestanding builtins + weak vectored ISR stubs
│   └── build_fw.py              # Bare-metal clang/ld.lld builder with ELF section & ISA telemetry audit
├── sim/
│   ├── sim_cells.v              # Behavioral sg13g2/sg13cmos5l ICG + 1P 256x32 SRAM models for RTL sim
│   ├── qspi_flash_model.sv      # Reusable W25Q128JV SPI/QSPI Flash model (0x03 + 0xEB, bootPort 00/01/10)
│   ├── uart_rx_mon.sv           # External-pin HW UART TX monitor (uo_out[4], baudDiv=8)
│   └── tb_t{1..21}_*.sv         # Strictly 8-port wire-level protocol-checker testbenches (RTL & SDF GLS compatible!)
├── demos/
│   ├── track1_biopio/           # SW UART Auto-Baud, SW SPI 4-Mode M/S (D1), SW I2C M/S w/ Dual Clock-Stretching (D0+D1)
│   ├── track2_timing_display/   # WS2812B 800 kHz, 1-Wire 9B CRC-8 + Manchester, DShot600, 8-bit 8080 TFT (BIO-9 + BIO-11)
│   ├── track3_usb11_hid/        # 1.5 Mbps Low-Speed USB 1.1 HID Keyboard Device (D1 0-jumper)
│   ├── track4_eth10baset/       # 10.000 Mbps 10BASE-T Ethernet TX (ZIP Manchester + CLMUL CRC-32 + ITCH + 12 ms NLP)
│   ├── track5_can20b/           # 1.000 Mbps CAN 2.0B + 2.0A (Arb Win/Loss + Pipelined CLMUL CRC-15 + Passive RX/ACK)
│   ├── track6_biobus8/          # Reusable BIO-Bus8 (8+1) C SDK (incl. Fast Burst API) + Coupled 2-Chip Firmware
│   ├── track7_sdr/              # Direct-RF 1.5 MHz IQ AM RX + NCO 2-FSK TX; 1090 MHz ADS-B DF17 + qAdcAssist + APRS
│   ├── track8_eth10baset_rx/    # Full 10.000 Mbps 10BASE-T Ethernet RX + TX RFC 826 ARP Responder
│   ├── track9_hid_ps2_kbd/      # PS/2 Mouse/Keyboard (bootPort=01 Split Quad, D1) + Deep-Sleep 4x3 Matrix->USB 1.1 HID (D1)
│   ├── track10_vga_audio/       # Direct RGB332 256-Color VGA (BIO-9 + BIO-11) + 49.152 MHz S/PDIF BMC / PDM Mic / Stereo I2S
│   ├── track11_avionics/        # MIL-STD-1553B (BC+RT) + Bidirectional DShot600 (600k TX + 750k GCR eRPM RX, D1)
│   ├── track12_debug_la/        # Bidirectional ARM ADIv5.2 SWD Host Probe + 12.000 Msps 8-Ch Zbb CTZ RLE Logic Analyzer (D1)
│   ├── track13_can_eth_gw/      # Flagship Wire-to-Wire 1 Mbps CAN 2.0B -> 10 Mbps 10BASE-T Ethernet/UDP ITCH Gateway
│   ├── track14_storage_rawspi/  # 24 MHz SDHC FAT32 Reader (A1+A2+F RAW_SPI) + Dual-Scan 32x8 HUB75 RGB Matrix (BIO-9/10/11)
│   ├── track15_stock_pmod_bridges/ # Zero-Jumper Stock-PMOD Quad-XIP USB 1.1 Mouse + Bidirectional N64/GameCube Joybus
│   ├── track16_retro_smartcard/ # Bidirectional 8-Bit Intel 8080 R/W Bus (BIO-9/10/11) + ISO/IEC 7816-3 T=0 Smartcard Reader
│   ├── track17_midi_dmx/        # 4-Voice Polyphonic MIDI Chiptune Synth (PWM1) + 250 kbps RS-485 DMX512-A & RDM Controller
│   ├── track18_crypto_bridges/  # NIST SP 800-232 Ascon-128a + Toeplitz PUF 10BASE-T NIC & Stock-PMOD USB 1.1 FIDO/U2F Token
│   ├── track19_gpib_ps2usb/     # Live Active PS/2 -> USB 1.1 HID Converter (bootPort=01) & IEEE-488 GPIB SCPI Instrument
│   ├── track20_sent_fft_display/# Automotive SAE J2716 SENT + LIN 2.2 & End-to-End PDM Mic -> 32-pt FFT -> 8080 TFT Display
│   └── track21_ntsc_ir_jtag/    # Composite RS-170 NTSC Video + 38 kHz NEC IR & IEEE 1149.1 JTAG + ISO 14443-A NFC Reader
└── results/
    ├── demo_suite_results.json      # Machine-readable 40/40 RTL + 12 ms Verilator + ELF/ISA telemetry scoreboard
    ├── gls_crosscheck_summary.json  # Dual-PDK Post-GRT Slow SDF (1.08V 125C) 14/14 GLS audit (SDF ERROR == 0)
    └── logs/                        # Full persisted RTL, Verilator & Slow SDF wire-protocol transcript logs (gitignored)
```

---

## Board Bring-Up & `bootPort` Wiring Summary

- **`bootPort = 2'b00` (Stock Tiny Tapeout QSPI PMOD on `uio[5:0]` + Pass-5D `B` unlocked `uio[7:6]`):** Tracks 2 (WS2812B / 1-Wire / DShot600), 4 (10BASE-T TX), 7 (Direct-RF SDR AM/ADS-B/APRS), 8 (10BASE-T RX+TX), 10 (Digital Audio), 11 (`MIL-STD-1553B`), 13 (CAN->Ethernet Gateway), 14 (`24 MHz` SDHC `RAW_SPI` on `CS2#`), 15 (Stock-PMOD Quad-XIP USB 1.1 Mouse & N64/GameCube Joybus), 17 (MIDI 4-Voice Synth & RS-485 DMX512-A/RDM), 18 (`Ascon-128a` 10BASE-T NIC & USB 1.1 FIDO/U2F Token), 20 (`SAE J2716 SENT` + `LIN 2.2`), 21 (Composite `NTSC` + `38 kHz` `NEC` IR).
  > **Hardware Guard (`bootPort = 2'b00`):** On PMODs carrying optional PSRAM chips on `CS1#` (`uio[6]`) or `CS2#` (`uio[7]`), enable `IO_CFG.uioBioEn[6]` or `uioBioEn[7]` **only** when the corresponding PSRAM chip is unpopulated or jumper-disconnected so external pins never contend with `CS1#/CS2#`. Compile with `-DTV0BIO_SLOW_SPI` (`slowDiv=1` `/4` + `rxLate=1`) for `80 MHz` / `28 ns` TT shuttle-mux SOA compliance.
- **`bootPort = 2'b01` (Split Quad Flash on `uio[3:0]` + `uo_out[2:0]`):** Track 9 (`t9_ps2`), Track 16 (`t16_iso7816`), and Track 19 (`t19_ps2_to_usb_bridge`) — keeps `4×` Quad `0xEB` refills while freeing **`uio[7:4]`** for simultaneous PS/2 (`uio[5:4]`) + USB 1.1 (`uio[7:6]`) or ISO 7816-3 `IO`/`RST#` with **zero `ui_in` jumpers** (`edgeSrcUio=1`).
- **`bootPort = 2'b10` (1-bit SPI Flash on `uo_out[3:0]`/`ui_in[0]`):** Tracks 1 (UART/SPI/I²C), 2 (`8080` TFT), 3 (USB 1.1 HID), 5 (CAN 2.0B/2.0A), 6 (`BIO-Bus8`), 9 (`4×3` Matrix->USB HID), 10 (`RGB332` VGA), 11 (Bidir DShot600), 12 (ARM SWD & `12 Msps` LA), 14 (`32×8` HUB75 RGB Matrix), 16 (Bidirectional `8080` R/W Bus), 19 (IEEE-488 `GPIB`), 20 (`PDM->FFT->TFT`), 21 (`JTAG + ISO 14443-A NFC`) — frees **all 8 bidirectional `uio[7:0]` pins + all 3 dedicated `BIO-9/10/11` strobes (`uo_out[5:7]`)**!
- **Full Technical Analysis & Judge Portfolio:** See [COMPETITION_PORTFOLIO.md](COMPETITION_PORTFOLIO.md).
