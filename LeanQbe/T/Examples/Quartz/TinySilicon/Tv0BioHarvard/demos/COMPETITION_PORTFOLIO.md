# TV0Bio-Harvard Programmable I/O Protocol Emulation Portfolio

**Competition Entry:** Jane Street x Tiny Tapeout Protocol Emulator ASIC Competition (`TTIHP27a`, `ihp-sg13cmos5l`)
**Target Silicon (LOCKED — ZERO RTL Edits):** `tt_um_tv0bio_harvard` (Pass-5D), **`1,264` Pure-FFs** (`171` Always-On + `1,093` clock-gated behind `lgcp_1`, `0` latches; Dual-PDK Tier-1 `ZeroGap` CEC formally verified!)
**Verification Status:** **`40 / 40` RTL Protocol Configs across 21 Tracks PASS** (`iverilog 13.0`) · **Track 4 `12.000 ms` Real-Time NLP PASS** (`Verilator 5.044`) · **`14 / 14` Dual-PDK Post-GRT Slow SDF (`1.08 V 125 °C`, `5.44 ns` SRAM) Gate-Level Cross-Checks PASS (`SDF ERROR == 0`, `unexp_sdf_warnings == 0`, `vvp_stops == 0`)**

---

## 1. Executive Summary & Architectural Thesis

Conventional microcontrollers dedicate tens of thousands of flip-flops to single-purpose protocol blocks (USB SIE, Ethernet MAC, CAN controller, NIST AEAD crypto accelerator, SD/MMC SPI DMA, HUB75 scan engine, GPIB transceiver, automotive SENT/LIN, SDR baseband, VGA/NTSC timing generator, ISO 7816-3 smartcard UART, MIDI/DMX512, S/PDIF/I²S audio, MIL-STD-1553B, JTAG/SWD, NFC) that sit idle most of the time. **`TV0Bio-Harvard`** proves a fundamentally different silicon thesis: invest a razor-tight **`1,264`-FF** budget into an ultra-deterministic **`RV32EMC`** programmable I/O engine with six hardware micro-primitives that make wire-speed software protocol emulation jitter-free, zero-jumper, cryptographically authenticated, and composable across **21 distinct protocol domains (`40` verified configurations) on ONE locked chip with `<= 512 B` D-TCM and ZERO external PSRAM**:

1. **Single-Cycle Register-Mapped `BIO-Light` I/O (`x20..x25`) + Triple Unmasked Strobes `BIO-9/10/11` (`uo_out[5:7]`):** Direct ALU-register access to `cycleCnt` / `qwait` (`x20`), atomic 24-bit `{extiPend, uiSync2, bioIn}` readback and masked `bioOut[7:0]` + unmasked 3-bit `BIO-9/10/11` write (`x21`, Pass-5D `C` `IO_CFG_BIO_HI_EN`), atomic 11-bit set/clear (`x22`/`x23`), live tri-state `bioDir` (`x24`) for zero-latency open-drain wired-AND buses (CAN, I²C, PS/2, Joybus, ISO 7816-3, LIN 2.2, `BIO-Bus8`, SWD, Bidir DShot), and `bioMask`/EXTI control (`x25`). Drives `8+3` parallel buses natively (`HUB75` `CLK/LAT/OE#`, bidirectional `8080` `WR#/RD#/A0`, IEEE-488 `GPIB` `DAV#/NRFD#/NDAC#`, `PDM_CLK` + `8080` TFT `WR#/D/C#`, `RGB332` VGA `HSYNC/VSYNC`, `38.0 kHz` NEC IR carrier) in 1 cycle.
2. **Zero-Jumper Hardware Edge/Level-Wait (`qwait` + Pass-5D `D0+D1`) & Zero-Jitter `deadlinewait` / `ALIGN256`:** `IO_CFG_EDGE_SRC_UIO` (`D1`) routes `uio_in[7:0]` directly into `WfePatAon` edge detection (`QWAIT_UI_EDGE`, `QWAIT_UI_RISE`) while `QWAIT_UIO_HIGH (0xF)` (`D0`) complements `QWAIT_UIO_LOW (0x7)` — eliminating external `uio->ui_in` loopback jumpers across USB 1.1, FIDO/U2F, active `PS/2 -> USB 1.1` bridging, SPI, I²C, PS/2, Joybus, ISO 7816-3, SENT/LIN, MIDI, DMX512/RDM, Bidir DShot, NFC, and the `12 Msps` Logic Analyzer! `QWAIT_ALIGN256` and cycle-exact loops lock `RGB332` VGA (`1,536..1,536` cyc), composite RS-170 NTSC (`3,050..3,050` cyc), and `46.875 kHz` 4-voice MIDI synth (`1,024` cyc) with **`0`-cycle jitter**; `WFE_DEADLINE` + `WFI` paces `12.000000 ms` IEEE 802.3 Ethernet NLP pulses with **`0.000 ns` jitter**.
3. **Pass-5D `RAW_SPI` Multi-Byte Engine (`A1+A2+F`) & Stock-PMOD `uio[7:6]` Unlock (`B`):** `QSPI_RAW_CS_HOLD` holds `CS1#/CS2#` LOW across arbitrary `sb`/`sh`/`sw` (`8/16/32b` LE) hardware SPI transfers while `QSPI_RX_LATE` lets `24.0 MHz` Mode-0 SCK clear `22 ns` TT-mux + SD-card round-trip delay (`t14_sdcard_rawspi` verified on `cmos5l` Slow SDF in **`44 B` D-TCM**!). Pass-5D `B` unlocks `uio[7:6]` under `bootPort = 2'b00` alongside `4×` Quad `0xEB` Flash on `uio[5:0]` — running zero-jumper Stock-TT-PMOD USB 1.1 Mouse (`2.8×` faster!), USB 1.1 `FIDO/U2F` security key, N64/GameCube Joybus, `SAE J2716 SENT` + `LIN 2.2`, 4-voice MIDI synth, and RS-485 DMX512-A/RDM directly on a stock Tiny Tapeout PMOD!
4. **Bitmanip & Carry-Less Crypto/CRC Acceleration (`Zba` + `Zbb` + `Zbs` + `Zbkb` + `Zbkc` + `Zcb` + `Zicond`):**
   - **`Zbkb` `ZIP` / `UNZIP` / `PACK` / `BREV8`:** Dual-layer acceleration in `t18_ascon_eth10baset` (`48` `ZIP/UNZIP` insns across BOTH L1 `10.000 Mbps` Manchester AND L7 NIST SP 800-232 `Ascon-128a` AEAD!), plus `48 kHz` S/PDIF, `1 Mbps` MIL-STD-1553B, `1090 MHz` ADS-B PPM, and `32`-pt FFT bit-reversal (`BREV8`).
   - **`Zbb` `CPOP` / `CTZ` / `MIN` / `MAX`:** 2-instruction `XOR + CPOP` 32-sample quadrature IQ RF mixer & CIC decimator (`1.5 MHz` AM SDR & `3.072 MHz` PDM mic -> `32`-pt Q15 FFT -> TFT), `CTZ` word-at-a-time edge-delta RLE (`4.57×` LA compression), and 1-cycle odd/even parity (PS/2, ISO 7816-3, LIN 2.2 PID, S/PDIF, MIL-STD-1553B, ARM SWD, ISO 14443-A NFC).
   - **`Zbkc` `CLMUL` / `CLMULH` (8-cycle):** Hardware GF(2) **Toeplitz Universal Hash PUF Key Derivation** (`t18_ascon_eth10baset` & `t18_usb_fido_token`) plus Barrett reduction across **eight distinct wire CRCs**: IEEE 802.3 CRC-32, USB CRC-5 & CRC-16, CAN 2.0B/2.0A CRC-15, ICAO Mode-S CRC-24, SD/HDLC/8080/ISO7816 CRC-16-CCITT, ISO 14443-A `CRC_A`, SAE J2716 SENT CRC-4, and 1-Wire/LA CRC-8.
5. **Pure-Digital Mixed-Signal Stretch Peripherals (`46` FFs):** `10b HW PWM /1` (`uo_out[7]`, `9.84 ENOB` @ `46.875 kHz`) drives live demodulated SDR AM audio, APRS Bell 202 sine waves, and real-time 4-voice polyphonic MIDI chiptune audio; Mode-1 `1b ΣΔ AdcAssist` (`uo_out[6]`/`ui_in[2]`) measures live analog telemetry (`638/1024`).
6. **Deterministic Split-1 KB Foundry SRAM (`512 B` 4-Line I-Cache + `512 B` D-TCM) & All 3 `bootPort` Modes (`00`, `01`, `10`):** Every single one of the **40** firmware images passes mechanical linker `ASSERT(...)` gates enforcing `SIZEOF(.text.hot) <= 512 B` (`0` hot Flash misses verified by hardware `CS0#` counters!) and `_dtcm_used <= 512 B` (**ZERO external PSRAM**).

---

## 2. Master 40-Configuration Scoreboard Across All 21 Tracks (Pass-5D RTL Verified)

All 40 configurations were built from scratch and verified end-to-end in one reproducible run on the locked `1,264`-FF Pass-5D RTL via `run_demo_suite.py --workers 4` (persisted in [`results/demo_suite_results.json`](results/demo_suite_results.json), **`40/40 PASS`**, `all_passed: true`, wall `4057.37 s`, plus Track 4 `12.000 ms` Verilator PASS).

| # | Trk | Demo ID | Clock / `bootPort` | `.text` | `.text.hot` (`<=512B`) | D-TCM (`<=512B`) | Flash | `CLMUL` / `ZIP` / `BM` | Hot Flash Misses | Verified Wire-Level Highlight |
| :-: | :-: | :--- | :---: | ---: | ---: | ---: | ---: | :---: | :---: | :--- |
| 1 | 1 | `t1_sw_uart` | `48.0 MHz` / `10` | `1,494 B` | `500 B` | `16 B` | `1,614 B` | `0 / 0 / 12` | `0` | `500 kbps` & `1.000 Mbps` auto-baud (`0.000%` avg & edge err), stop-bit err & idle timeout OK |
| 2 | 1 | `t1_sw_spi` | `48.0 MHz` / `10` | `1,480 B` | `416 B` | `8 B` | `1,716 B` | `0 / 0 / 11` | `0` | M (`1.5 MHz`) & S (`1.2 MHz`) all `4/4` modes (**`0` jumpers `D1`**), `28 ns` mux margin + `CS#` abort |
| 3 | 1 | `t1_sw_i2c` | `48.0 MHz` / `10` | `1,588 B` | `442 B` | `48 B` | `1,766 B` | `0 / 0 / 11` | `0` | Open-drain M/S (**`0` jumpers `D0+D1`** `QWAIT_UIO_HIGH`), `3+3` stretches (`655` cyc), SMBus TO, `2B+SR+1B` |
| 4 | 2 | `t2_ws2812b` | `48.0 MHz` / `00` | `544 B` | `118 B` | `12 B` | `668 B` | `0 / 0 / 1` | `0` | `96/96` bits (`4` RGB LEDs): `T0H=416.7 ns`, `T1H=791.7 ns`, `0.0 ns` pulse jitter (**`cmos5l` SDF PASS**) |
| 5 | 2 | `t2_onewire_manch` | `48.0 MHz` / `00` | `1,262 B` | `312 B` | `0 B` | `1,370 B` | `4 / 2 / 9` | `0` | DS18B20 9B scratchpad + `CLMUL` CRC-8 `0xc8` + `1.20 Mbps` `ZIP/UNZIP` Manch (`0`-cyc err) |
| 6 | 2 | `t2_dshot600` | `48.0 MHz` / `00` | `570 B` | `84 B` | `0 B` | `678 B` | `0 / 0 / 2` | `0` | `4/4` ESC frames + `4/4` CRC-4: exact `T0H=625.0 ns`, `T1H=1250.0 ns` (`0.00%` err) |
| 7 | 2 | `t2_tft8080_turbo` | `48.0 MHz` / `10` | `860 B` | `124 B` | `32 B` | `1,000 B` | `0 / 0 / 1` | `0` | `BIO-9` `WR#` + native `BIO-11` `D/C#` (`Pass-5D C`), `43/43` strobes, **`24.0 MHz` / `10.97 MB/s`** |
| 8 | 2 | `t2_tft8080_safemux` | `48.0 MHz` / `10` | `836 B` | `34 B` | `32 B` | `980 B` | `0 / 0 / 1` | `0` | Native `BIO-11` `D/C#` + TT-mux SOA `5`-cyc `104.2 ns` `WR#`, `4.00 MB/s` (**`cmos5l` SDF PASS**) |
| 9 | 3 | `t3_usb11_hid` | `48.0 MHz` / `10` | `1,782 B` | `512 B` | `160 B` | `2,040 B` | `8 / 0 / 14` | `0` | `1.5 Mbps` LS USB 1.1 enum (**`0` jumpers `D1`**, `20/20` pkts) + HID `"JS"`+REL+NAK, `2.72–6.59b` turn |
| 10 | 4 | `t4_eth10baset` | `80.0 MHz` / `00` | `1,646 B` | `464 B` | `76 B` | `1,802 B` | `2 / 2 / 15` | `0` | **`50.000±0.000 ns`** (`1,152` hb) + `12.000 ms` `0`-jit NLP + Eth/IP/UDP/ITCH + CRC-32 (**`sg13g2` SDF PASS**) |
| 11 | 5 | `t5_can20b` | `48.0 MHz` / `10` | `3,636 B` | `508 B` | `356 B` | `3,756 B` | `12 / 0 / 60` | `0` | `1.000 Mbps` Ext 29b Arb Win/Loss -> RX -> `CLMUL` CRC-15 -> ACK + Retry + Passive 11b CAN 2.0A `0x321` |
| 12 | 6 | `t6_biobus8` (A/B) | `47/49 MHz` / `10` | `2,966/2,882 B` | `344 B` | `0 B` | `3,114/3,030 B` | `4 / 0 / 18` | `0` | `2,528`-FF dual-chip (`+4.26%` drift, `15 ns` mux, `40 ns` RC): `48 B` (`20 B` burst), `0xFC` arb (**`2×cmos5l` SDF PASS**) |
| 13 | 7 | `t7_sdr_am` | `48.0 MHz` / `00` | `978 B` | `328 B` | `0 B` | `1,086 B` | `0 / 0 / 14` | `0` | `1.5 MHz` 1-bit `CPOP` IQ AM RX -> `PWM1` (`r=0.9945`, `3.0 kHz`) + NCO 2-FSK `0xA53C` (**`cmos5l` SDF PASS**) |
| 14 | 7 | `t7_sdr_adsb_aprs` | `48.0 MHz` / `00` | `1,908 B` | `478 B` | `240 B` | `2,052 B` | `4 / 1 / 21` | `0` | `1090 MHz` ADS-B DF17 (`0x4840d6`, CRC-24=0) + `qAdcAssist` (`638/1024`) + APRS HDLC/AFSK TX + Goertzel RX |
| 15 | 8 | `t8_eth10baset_rx_tx` | `80.0 MHz` / `00` | `1,992 B` | `344 B` | `292 B` | `2,110 B` | `8 / 5 / 40` | `0` | Full `10.000 Mbps` RX (`88 B` `20 Msps` loop, bad-CRC dropped) + RFC 826 ARP Reply `50.000±0.000 ns` (**`sg13g2` SDF PASS**) |
| 16 | 9 | `t9_ps2` | `48.0 MHz` / `01` | `1,774 B` | `382 B` | `0 B` | `1,884 B` | `0 / 0 / 15` | `0` | **`bootPort=01` Split Quad (`0` jumpers `D1`, `qspi_eb=23`)**: PS/2 Mouse `[09,1A,EC]` + Kbd `[1C,F0,1C]` |
| 17 | 9 | `t9_kbd_usb` | `48.0 MHz` / `10` | `2,628 B` | `512 B` | `232 B` | `2,960 B` | `8 / 0 / 24` | `0` | `WFI`+`EXTI` wake -> `4×3` NKRO `[0x0D,0x16]` -> `33/33` USB pkts (**`0` jumpers `D1`**, 63B Rpt Desc, `STALL`, Keep-Alive) |
| 18 | 10 | `t10_vga` | `48.0 MHz` / `10` | `908 B` | `432 B` | `80 B` | `1,096 B` | `0 / 0 / 1` | `0` | Direct `RGB332` VGA (`BIO-9` `HSYNC=1536..1536` `0`-jit + native `BIO-11` `VSYNC`, `256/256` colors, **`cmos5l` SDF PASS**) |
| 19 | 10 | `t10_audio` | `49.152 MHz` / `00` | `1,386 B` | `458 B` | `104 B` | `1,528 B` | `2 / 2 / 9` | `0` | `48 kHz` S/PDIF BMC (`0`-jit `8/16/24` cyc) + `3.072 MHz` PDM Mic `CPOP` (`±16384`) + `48 kHz` Stereo I2S (`0`-jit) |
| 20 | 11 | `t11_mil1553` | `48.0 MHz` / `00` | `1,236 B` | `508 B` | `72 B` | `1,344 B` | `0 / 7 / 24` | `0` | `MIL-STD-1553B` `1.000 Mbps` BC TX + RT5 `9.08 µs` reply, `24..24` cyc/hb (`0`-jit), `72..72` Sync, `0` diff errs |
| 21 | 11 | `t11_bidir_dshot` | `48.0 MHz` / `10` | `1,008 B` | `350 B` | `24 B` | `1,158 B` | `0 / 0 / 7` | `0` | Bidir `DShot600` (**`0` jumpers `D1`**): `600k` inv-TX (`0.00%` err) + `28 µs` turn + `750k` GCR eRPM `[596,421,232] µs` |
| 22 | 12 | `t12_swd` | `48.0 MHz` / `10` | `1,194 B` | `496 B` | `92 B` | `1,302 B` | `0 / 0 / 15` | `0` | ARM ADIv5.2 SWD Host (`2.142 MHz`, `0xE79E`, `IDCODE=0x2BA01477`, live `WAIT` retry, `MEM-AP 0xCAFE1234`, `0` cont) |
| 23 | 12 | `t12_logic_analyzer` | `48.0 MHz` / `10` | `802 B` | `72 B` | `392 B` | `910 B` | `2 / 0 / 14` | `0` | **`12.000 Msps`** (`72 B` hot, **`0` jumpers `D1`**) 8-ch capture + `Zbb CTZ` RLE (`4.57×`) + `CLMUL` CRC-8 -> `256/256` exact |
| 24 | 13 | `t13_can_eth_gw` | `80.0 MHz` / `00` | `1,812 B` | `508 B` | `100 B` | `1,920 B` | `4 / 2 / 21` | `0` | Wire-to-wire `1 Mbps` CAN 2.0B -> `10 Mbps` Eth/UDP ITCH (`0x0A1B2C3D` ACKed, `131.2 µs` lat, **`sg13g2` SDF PASS**) |
| 25 | 14 | `t14_sdcard_rawspi` | `48.0 MHz` / `00` | `1,482 B` | `444 B` | `44 B` | `1,590 B` | `2 / 0 / 7` | `0` | **`24.0 MHz` SDHC FAT32 (`Pass-5D A1+A2+F`)**: `525 B` `CS2#`-hold, `rxLate=1` (`22 ns` MISO), `44 B` D-TCM (**`cmos5l` SDF PASS**) |
| 26 | 14 | `t14_hub75` | `48.0 MHz` / `10` | `956 B` | `496 B` | `64 B` | `1,096 B` | `0 / 0 / 14` | `0` | **`32×8` HUB75 RGB Matrix (`Pass-5D C`)**: `BIO-9=CLK (12.0 MHz)` / `BIO-10=LAT` / `BIO-11=OE#`, `1:2:4:8` BCM, `0` ghost (**`cmos5l` SDF PASS**) |
| 27 | 15 | `t15_usb_quad` | `48.0 MHz` / `00` | `1,798 B` | `510 B` | `160 B` | `2,056 B` | `8 / 0 / 15` | `0` | **Stock-TT-PMOD Quad-XIP USB 1.1 Mouse (`Pass-5D B+D1`)**: `qspi_eb=257`, `0` jumpers, `19/19` pkts in `331k` cyc (**`2.8×` faster!**) |
| 28 | 15 | `t15_joybus` | `48.0 MHz` / `00` | `892 B` | `430 B` | `28 B` | `1,032 B` | `0 / 0 / 7` | `0` | **N64/GameCube Joybus (`Pass-5D B+D0+D1`)**: `bootPort=00` `uio[6]` OD, `0` jumpers, Host + Controller (`1.31–1.44 µs` reply), `od_errs=0` |
| 29 | 16 | `t16_bus8080_rw` | `48.0 MHz` / `10` | `1,340 B` | `488 B` | `68 B` | `1,480 B` | `4 / 0 / 13` | `0` | **Bidirectional `8080` R/W Bus (`Pass-5D C`)**: `BIO-9=WR#/BIO-10=RD#/BIO-11=A0`, `dev_id=0x54565d`, `10.38`/`4.80 MB/s`, `0` mutex/cont errs |
| 30 | 16 | `t16_iso7816` | `48.0 MHz` / `01` | `1,488 B` | `472 B` | `56 B` | `1,619 B` | `2 / 0 / 16` | `0` | **ISO/IEC 7816-3 `T=0` Smartcard (`bootPort=01` + `D0+D1`)**: `qspi_eb=42`, `0` jumpers, ATR `0x3B "TV"`, `0xdeadbeef`, parity NACK retry |
| 31 | 17 | `t17_midi_synth` | `48.0 MHz` / `00` | `1,982 B` | `498 B` | `96 B` | `2,152 B` | `0 / 0 / 33` | `0` | **4-Voice MIDI Chiptune Synth (`Pass-5D B+D1`)**: `uio[6]` MIDI RX -> `46.875 kHz` `PWM1`, C6/E6/G6 peaks `+18..20 dB`, LFSR `9.29×` decay |
| 32 | 17 | `t17_dmx512` | `48.0 MHz` / `00` | `1,372 B` | `444 B` | `80 B` | `1,521 B` | `0 / 0 / 5` | `0` | **RS-485 `DMX512-A` + `RDM` (`Pass-5D B+D1`)**: `250 kbps` `16/16` slots (`0.189%` err) + RDM `0x0060` 45B Reply (`Model=0x1264`), `0` cont errs |
| 33 | 18 | `t18_ascon_eth10baset` | `80.0 MHz` / `00` | `4,870 B` | `344 B` | `236 B` | `5,066 B` | `14 / 48 / 186` | `0` | **NIST SP 800-232 `Ascon-128a` AEAD + `CLMUL` Toeplitz PUF `10BASE-T` NIC**: drops tamper, encrypted ITCH Ack `50.000±0.000 ns` (**`sg13g2` SDF PASS**) |
| 34 | 18 | `t18_usb_fido_token` | `48.0 MHz` / `00` | `3,500 B` | `510 B` | `180 B` | `3,852 B` | `10 / 27 / 101` | `0` | **Stock-TT-PMOD Quad-XIP USB 1.1 `FIDO/U2F` Key (`Pass-5D B+D1`)**: `qspi_eb=472`, `0` jumpers, Control OUT challenge -> 128b `Ascon-128a` tag + `NAK` |
| 35 | 19 | `t19_ps2_to_usb_bridge` | `48.0 MHz` / `01` | `2,282 B` | `510 B` | `160 B` | `2,596 B` | `8 / 0 / 17` | `0` | **Live `PS/2 -> USB 1.1 HID` Converter (`bootPort=01` Split Quad + `D1`)**: `qspi_eb=382`, `0` jumpers, Set-2 -> `"[0d,00,16,00]+NAK"`, `0` OD/par errs |
| 36 | 19 | `t19_gpib_ieee488` | `48.0 MHz` / `10` | `1,034 B` | `508 B` | `48 B` | `1,192 B` | `0 / 0 / 3` | `0` | **IEEE-488 `GPIB` SCPI (`Pass-5D C` `BIO-9/10/11`)**: `*IDN?` -> `"TV0BIO-HARVARD,1264FF"`, listener/talker `NRFD#/NDAC#` stretch (**`cmos5l` SDF PASS**) |
| 37 | 20 | `t20_sent_lin_auto` | `48.0 MHz` / `00` | `1,770 B` | `500 B` | `72 B` | `1,886 B` | `2 / 0 / 14` | `0` | **Automotive `SAE J2716 SENT` + `LIN 2.2` (`Pass-5D B+D1`)**: `0` jumpers, `3.0 µs/tick` TX + `+2.78%` auto-cal RX (`CLMUL` CRC-4) + OD `LIN 2.2` |
| 38 | 20 | `t20_pdm_fft_display` | `49.152 MHz` / `10` | `1,476 B` | `496 B` | `144 B` | `1,648 B` | `0 / 0 / 15` | `0` | **`3.072 MHz` PDM -> `32`-pt Q15 FFT -> `8080` TFT (`BIO-9/10/11`)**: `pdm_jit=0`, `peak_bins=[4,11]` (`[15,12]` px), `noise_max=0` (**`cmos5l` SDF PASS**) |
| 39 | 21 | `t21_ntsc_ir_remote` | `48.0 MHz` / `00` | `1,342 B` | `504 B` | `120 B` | `1,450 B` | `0 / 0 / 12` | `0` | **RS-170 `NTSC` Video + `38.00 kHz` `NEC` IR (`BIO-11`)**: IR TX `0x5412` + RX `0x645d` rendered live into `3050..3050` (`0`-jit) NTSC + VSYNC serration |
| 40 | 21 | `t21_jtag_nfc` | `48.0 MHz` / `10` | `2,158 B` | `396 B` | `276 B` | `2,266 B` | `4 / 0 / 24` | `0` | **IEEE 1149.1 `JTAG` + `106 kbps` `ISO 14443-A` NFC (`D1`)**: `IDCODE=0x12645456`, `BYPASS`, `EXTEST`, `ATQA/UID/SAK` + `CLMUL CRC_A` (**`cmos5l` SDF PASS**) |

---

## 3. Cycle Budgets, Silicon Fmax Margins & Physical Bring-Up SOA

### 3.1 Pass-5D Protocol Clocks & Real-Time Budgets

| Clock Family | Tracks Using This Clock | Real-Time Inner-Loop Budget | Target PDKs |
| :--- | :--- | :--- | :--- |
| **`47.0 / 49.0 MHz`** | Track 6 (`BIO-Bus8` `+4.26%` drift) | Handshaked `BIO-9` `BCLK` stretching (`15 ns` mux, `40 ns` RC) | `ihp-sg13cmos5l` (`2×1,264` FFs Slow SDF PASS) & `ihp-sg13g2` |
| **`48.000 MHz`** | Tracks 1, 2, 3, 5, 7, 9, 10 (VGA), 11, 12, 14, 15, 16, 17, 18 (FIDO), 19, 20 (SENT/LIN), 21 | `4 cyc` (`12 Msps` SDR/LA/VGA/HUB75), `2 cyc` (`24 MHz` `RAW_SPI` SDHC), `24 cyc` (1553B hb), `32 cyc` (USB 1.1), `48 cyc` (CAN / Joybus `1 µs`), `144 cyc` (`3 µs` SENT tick), `192 cyc` (DMX512), `453 cyc` (`106 kbps` NFC) | `ihp-sg13cmos5l` (9/9 Slow SDF PASS!) & `ihp-sg13g2` |
| **`49.152 MHz`** | Tracks 10 (Digital Audio) & 20 (`PDM->FFT->TFT`) | Exact integers for ALL audio/DSP rates: `8 cyc` (`6.144 Mbaud` S/PDIF), `16 cyc` (`3.072 MHz` PDM & I2S BCLK) | `ihp-sg13cmos5l` (Slow SDF PASS!) & `ihp-sg13g2` |
| **`80.000 MHz`** | Tracks 4, 8, 13, 18 (`10BASE-T` TX, RX+TX, CAN->Eth GW, `Ascon-128a` NIC) | Exact integers for BOTH: `4 cyc` (`50.000 ns` 10BASE-T TX & RX half-bit) + `80 cyc` (`1 Mbps` CAN) | `ihp-sg13g2` (`P5D_Run06` 4/4 Slow SDF PASS, 0-cyc RTL identity!) & `cmos5l` Typ (`~102 MHz`) |

### 3.2 Real-Silicon Bring-Up Hygiene Baked Into Every Firmware

- **Off-Notch PDN Clocking:** All 4 clock families (`47/49`, `48.0`, `49.152`, `80.0 MHz`) strictly avoid the `50 / 62.5 / 75 MHz` package `LC` PDN resonance notches.
- **Tiny Tapeout Shuttle-Mux SOA (`15–28 ns` pin delay):** `-DTV0BIO_SLOW_SPI` (`slowDiv=1` `/4` + `rxLate=1`) verified across all `80 MHz` designs and all **14/14** Dual-PDK Slow SDF runs; Pass-5D `F` (`QSPI_RX_LATE` on `RAW_SPI` Mode 0) enables `24.0 MHz` SCK (`t14_sdcard_rawspi`) to sample MISO cleanly across `22.0 ns` external delay on Slow SDF silicon; `-DTFT8080_SAFE_MUX` widens `BIO-9` `WR#` to `5` cyc (`104.2 ns`).
- **Exact Real-Silicon Timebase Defaults:** `USB_RESET_CYC = 480000u` (`10.0 ms`), `NLP_PERIOD_CYC = 960000u` (`12.000 ms`), `OW_RESET_LOW_CYC = 23040u` (`480.0 µs`), `APRS_TIME_SCALE = 1` (`1200/2200 Hz` `1200 bps`), `VGA_ACTIVE_LINES = 480u` (`525` lines @ `59.52 Hz`), `PS2_INHIBIT_CYC = 4800u` (`100 µs`), `ISO_ETU_CYC = 4464u` (`93.0 µs`), `MIDI_BAUD_DIV = 1536u` (`31.250 kbps`), `DMX_BREAK_CYC = 4416u` (`92.0 µs`), `LIN_BIT_CYC = 2500u` (`19.200 kbps`), `IR_TIME_SCALE = 1u` (`9.0 ms` AGC), `NTSC_ACTIVE_LINES = 240u` (262-line RS-170). Every default real-silicon build compiles identically within `<= 512 B` `.text.hot` and `<= 512 B` D-TCM.

---

## 4. Dual-PDK Post-GRT Slow SDF Gate-Level Cross-Verification (`14 / 14 PASS`)

Fourteen flagship protocols spanning **both foundry PDKs** (`ihp-sg13cmos5l` for `TTIHP27a` and `ihp-sg13g2` 22/22 Champion `P5D_Run06_Champ_22of22_R91H2`) were verified under **worst-case Post-GRT Slow SDF (`1.08 V`, `125 °C`, `5.44 ns` 1P SRAM, `-gspecify -ginterconnect -Tmax`, `-DTV0BIO_SLOW_SPI`)** on the locked **`1,264`-FF Pass-5D** routed netlists (mechanically audited in [`results/gls_crosscheck_summary.json`](results/gls_crosscheck_summary.json)):

| # | GLS Case ID | PDK & Pass-5D Routed Netlist | Verified FFs | Clock / `bootPort` | `SDF ERR` / Warns | Verified Gate-Level Result | Log |
| :-: | :--- | :--- | :---: | :---: | :---: | :--- | :--- |
| 1 | `gls_t2_ws2812b_cmos5l_slow` | `ihp-sg13cmos5l` (`P5D_2D_V2`) | `1,264` | `48.0 MHz` / `00` | **`0 / 0`** | `96/96` bits, `T0H=416.7 ns`, `T1H=791.7 ns`, `cyc=16670` (**PASS**) | `results/logs/gls_t2_ws2812b_cmos5l_slow.log` |
| 2 | `gls_t2_tft8080_safemux_cmos5l_slow` | `ihp-sg13cmos5l` (`P5D_2D_V2`) | `1,264` | `48.0 MHz` / `10` | **`0 / 0`** | Native `BIO-11` `D/C#` + `BIO-9` `104.2 ns` `WR#`, `43/43` strobes, `4.00 MB/s` (**PASS**) | `results/logs/gls_t2_tft8080_safemux_cmos5l_slow.log` |
| 3 | `gls_t4_eth10baset_sg13g2_slow` | `ihp-sg13g2` (`P5D_Run06`) | `1,264` | **`80.0 MHz`** / `00` | **`0 / 0`** | `50.000±0.000 ns`, `FCS=0xc9605b80`, `cyc=27511` (**0-cyc RTL identity! PASS**) | `results/logs/gls_t4_eth10baset_sg13g2_slow.log` |
| 4 | `gls_t6_biobus8_2chip_cmos5l_slow` | `ihp-sg13cmos5l` (`2 × P5D_2D_V2`) | **`2,528`** | `47/49 MHz` / `10` | **`0 / 0`** | `48 B` (`20 B` burst), `12` col, `arb_fc=1`, `48` stretches, `err_x=(0,0)` (**PASS**) | `results/logs/gls_t6_biobus8_2chip_cmos5l_slow.log` |
| 5 | `gls_t7_sdr_am_cmos5l_slow` | `ihp-sg13cmos5l` (`P5D_2D_V2`) | `1,264` | `48.0 MHz` / `00` | **`0 / 0`** | Direct-RF AM RX `r=0.9942`, `80` PWM periods + 2-FSK `0xa53c` (**PASS**) | `results/logs/gls_t7_sdr_am_cmos5l_slow.log` |
| 6 | `gls_t8_eth10baset_rx_tx_sg13g2_slow` | `ihp-sg13g2` (`P5D_Run06`) | `1,264` | **`80.0 MHz`** / `00` | **`0 / 0`** | Bad-CRC drop + RFC 826 ARP Reply `50.000±0.000 ns`, `cyc=63539` (**0-cyc RTL identity! PASS**) | `results/logs/gls_t8_eth10baset_rx_tx_sg13g2_slow.log` |
| 7 | `gls_t10_vga_cmos5l_slow` | `ihp-sg13cmos5l` (`P5D_2D_V2`) | `1,264` | `48.0 MHz` / `10` | **`0 / 0`** | Native `BIO-11` `VSYNC` + `BIO-9` `HSYNC=1536..1536` (`0`-jit), `256/256` colors (**PASS**) | `results/logs/gls_t10_vga_cmos5l_slow.log` |
| 8 | `gls_t13_can_eth_gw_sg13g2_slow` | `ihp-sg13g2` (`P5D_Run06`) | `1,264` | **`80.0 MHz`** / `00` | **`0 / 0`** | CAN->Eth ITCH GW: `0x0a1b2c3d` ACKed, `131.225 µs` lat, `cyc=60261` (**0-cyc RTL identity! PASS**) | `results/logs/gls_t13_can_eth_gw_sg13g2_slow.log` |
| 9 | `gls_t14_sdcard_rawspi_cmos5l_slow` | `ihp-sg13cmos5l` (`P5D_2D_V2`) | `1,264` | `48.0 MHz` / `00` | **`0 / 0`** | **`24.0 MHz` `RAW_SPI` + `525 B` `CS2#`-hold + `rxLate=1`**, `crc16=0x20dd`, `OEM="TV0BIO5D"` (**PASS**) | `results/logs/gls_t14_sdcard_rawspi_cmos5l_slow.log` |
| 10 | `gls_t14_hub75_cmos5l_slow` | `ihp-sg13cmos5l` (`P5D_2D_V2`) | `1,264` | `48.0 MHz` / `10` | **`0 / 0`** | **`BIO-9/10/11` `32×8` HUB75**, `12.0 MHz` CLK, `1:2:4:8` BCM, `0` ghost, `crc32=0x78966de9` (**PASS**) | `results/logs/gls_t14_hub75_cmos5l_slow.log` |
| 11 | `gls_t18_ascon_eth10baset_sg13g2_slow` | `ihp-sg13g2` (`P5D_Run06`) | `1,264` | **`80.0 MHz`** / `00` | **`0 / 0`** | **`Ascon-128a` AEAD + `10BASE-T` RX/TX**: `tamper_rejected=1`, `fcs=0x667c4e87`, `cyc=246684` (**0-cyc RTL identity! PASS**) | `results/logs/gls_t18_ascon_eth10baset_sg13g2_slow.log` |
| 12 | `gls_t19_gpib_ieee488_cmos5l_slow` | `ihp-sg13cmos5l` (`P5D_2D_V2`) | `1,264` | `48.0 MHz` / `10` | **`0 / 0`** | **IEEE-488 `GPIB` SCPI**: `*IDN?` -> `"TV0BIO-HARVARD,1264FF"`, `BIO-9/10/11` 3-wire stretch, `cyc=49146` (**PASS**) | `results/logs/gls_t19_gpib_ieee488_cmos5l_slow.log` |
| 13 | `gls_t20_pdm_fft_display_cmos5l_slow` | `ihp-sg13cmos5l` (`P5D_2D_V2`) | `1,264` | **`49.152 MHz`** / `10` | **`0 / 0`** | **`3.072 MHz` PDM -> `32`-pt FFT -> `8080` TFT**: `peak_bins=[4,11]` (`[15,12]` px), `noise_max=0`, `cyc=162459` (**PASS**) | `results/logs/gls_t20_pdm_fft_display_cmos5l_slow.log` |
| 14 | `gls_t21_jtag_nfc_cmos5l_slow` | `ihp-sg13cmos5l` (`P5D_2D_V2`) | `1,264` | `48.0 MHz` / `10` | **`0 / 0`** | **IEEE 1149.1 `JTAG` + `106k` `ISO 14443-A` NFC**: `IDCODE=0x12645456`, `UID=0x54561264`, `SAK=0x08`, `cyc=292086` (**PASS**) | `results/logs/gls_t21_jtag_nfc_cmos5l_slow.log` |

---

## 5. Highlight Wire-Level Protocol Transcripts (Verbatim from Verified Logs)

### Track 18 — `Ascon-128a` AEAD + `CLMUL` Toeplitz PUF `10BASE-T` NIC (`sg13g2` Slow SDF!) & Stock-PMOD USB 1.1 `FIDO/U2F` Key
Sources: [`ascon_eth10baset.c`](demos/track18_crypto_bridges/ascon_eth10baset.c), [`usb11_fido_token.c`](demos/track18_crypto_bridges/usb11_fido_token.c), [`t18_crypto.h`](demos/track18_crypto_bridges/t18_crypto.h)
```text
RESULT T18_ASCON_ETH10BASET PASS clk_mhz=80.0 tamper_rejected=1 rx_aead_ok=1 tx_aead_ok=1 tx_hb_min_ns=50.000 tx_hb_max_ns=50.000 rx_cs0=0 tx_cs0=0 fcs=0x667c4e87 tag_hi=0xda6ea7cd cyc=246684
RESULT T18_USB_FIDO_TOKEN PASS clk_mhz=48.0 boot_port=00 qspi_eb=472 jumpers=0 pkts=22 fido_tag_ok=1 tag_hi=0x52a9ea4a tag_lo=0x5c3623be hot_flash_txns=0 turn_bits=[2.78..7.03] errs=0 cyc=411090
```

### Track 19 & Track 20 — Live `PS/2 -> USB 1.1` Bridge, IEEE-488 `GPIB` (`cmos5l` SDF!), `SENT + LIN 2.2`, & `PDM -> FFT -> TFT` (`cmos5l` SDF!)
Sources: [`ps2_to_usb_bridge.c`](demos/track19_gpib_ps2usb/ps2_to_usb_bridge.c), [`gpib_ieee488_scpi.c`](demos/track19_gpib_ps2usb/gpib_ieee488_scpi.c), [`sent_lin_auto.c`](demos/track20_sent_fft_display/sent_lin_auto.c), [`pdm_fft_tft_display.c`](demos/track20_sent_fft_display/pdm_fft_tft_display.c)
```text
RESULT T19_PS2_TO_USB PASS clk_mhz=48.0 boot_port=01 qspi_eb=382 jumpers=0 ps2_bytes=6 od_errs=0 parity_errs=0 usb_pkts=22 hid_seq="[0d,00,16,00]+NAK" hot_flash_txns=0 turn_bits=[2.78..7.03] cyc=431146
RESULT T19_GPIB_IEEE488 PASS clk_mhz=48.0 addr=5 rx_cmd="*IDN?" tx_idn="TV0BIO-HARVARD,1264FF" listener_stretch=447 talker_nrfd_stretch=400 talker_ndac_stretch=400 proto_errs=0 cont_errs=0 hot_flash_txns=0 cyc=49146
RESULT T20_SENT_LIN_AUTO PASS clk_mhz=48.0 boot_port=00 qspi_eb=47 jumpers=0 sent_tx_ok=1 sent_rx_ch=[0x7b4,0x91d] sent_crc_ok=1 lin_rx_ok=1 lin_tx_ok=1 od_errs=0 hot_flash_txns=0 cyc=109969
RESULT T20_PDM_FFT_TFT PASS clk_mhz=49.152 pdm_mhz=3.072 pdm_jit=0 fft_pts=32 tft_pix=256/256 peak_bins=[4,11] peak_heights=[15,12] noise_max=0 hot_flash_txns=0 cyc=162459
```

### Track 21 & Track 14–17 — Composite `NTSC + NEC IR`, `JTAG + ISO 14443-A NFC` (`cmos5l` SDF!), `24 MHz` SDHC, `HUB75`, `USB Quad`, `MIDI` & `DMX512`
```text
RESULT T21_NTSC_IR_REMOTE PASS clk_mhz=48.0 ir_carrier_khz=38.00 ir_tx=0x5412 ir_rx=0x645d ntsc_lines=12 ntsc_line_cyc=3050..3050 ntsc_jit=0 vsync_serr=3 dac_levels=4/4 hot_flash_txns=0 cyc=451258
RESULT T21_JTAG_NFC PASS clk_mhz=48.0 jtag_idcode=0x12645456 jtag_bypass_ok=1 jtag_extest=0xcafe/0xbeef nfc_atqa=0x0400 nfc_uid=0x54561264 nfc_sak=0x08 nfc_crca_ok=1 hot_flash_txns=0 cyc=292086
RESULT T14_SDCARD_RAWSPI PASS clk_mhz=48.0 sck_mhz=24.0 rx_late=1 cs_hold_bytes=525 cmd17_bytes=512 crc16=0x20dd fat32_sig=0xaa55 oem="TV0BIO5D" dtcm_b=44 cyc=43961
RESULT T14_HUB75_BIO11 PASS clk_mhz=48.0 panel=32x8 bcm_bits=4 bcm_ratios=1:2:4:8 clk_mhz_peak=12.0 ghost_errs=0 pix_ok=256/256 frame_crc32=0x78966de9 hot_flash_txns=0 cyc=88882
RESULT T15_USB_QUAD_STOCK PASS clk_mhz=48.0 boot_port=00 qspi_eb=257 jumpers=0 pkts=19 mouse_rpts=2+NAK hot_flash_txns=0 turn_bits=[2.78..7.03] errs=0 cyc=331133
RESULT T16_ISO7816 PASS clk_mhz=48.0 boot_port=01 qspi_eb=42 jumpers=0 atr_ts=0x3b atr_hist="TV" apdu_sw=0x9000 challenge=0xdeadbeef par_retrans=1 od_errs=0 hot_flash_txns=0 cyc=52531
RESULT T17_MIDI_SYNTH PASS clk_mhz=48.0 boot_port=00 qspi_eb=51 midi_msgs=5 voices=4 pwm_frames=256 peaks_hz=[1050.0,1310.0,1570.0] silence_ok=1 hot_flash_txns=0 cyc=370779
RESULT T17_DMX512_RDM PASS clk_mhz=48.0 boot_port=00 qspi_eb=60 jumpers=0 dmx_slots=16/16 baud_err_pct=0.189 rdm_req_ok=1 rdm_model=0x1264 rs485_cont_errs=0 hot_flash_txns=0 cyc=210162
```

### Track 4, Track 5, Track 6, Track 7, Track 8 & Track 13 — `12.000 ms` Verilator NLP, CAN 2.0B, `2,528`-FF `BIO-Bus8`, SDR, ARP & CAN->Eth Gateway
```text
T4_ETH10BASET_PASS cyc=986311 clk_mhz=80.0 nlp=2 nlp_per=960000 nlp_jit=0 hb_min_ns=50.000 hb_max_ns=50.000 frame_cs0=0 fcs=0xc9605b80
T5_CAN20B_PASS clk=48.0MHz bitrate=1.000Mbps s1_id=0x0abc1234 s1_data=0xdeadbeef s1_stuff=5 s1_peer_arb_bit=28 s2_rx_id=0x12345600 s2_rx_data=0xcafebabe s2_dut_ack=1 s2_rx_stuff=4 s2_retry_id=0x12345678 s2_retry_data=0x11223344 s2_retry_stuff=2 hot_flash_txns=0 total_cyc=226900 s3_std_id=0x321 s3_std_data=0xcafe s3_dut_ack=1
T6_BIOBUS8_PASS f_a=47.00 f_b=49.00 drift_pct=+4.26 mux=15.0 rc_rise=40.0 cyc_a=334671 cyc_b=348939 wire_bytes=48 burst_bytes=20 col=12 arb_fc=1 stretch_ev=48 max_stretch_ns=4209.0 err_x=(a=0 b=0) fl03=(a=59 b=58) uart_a=[01,02,03,04,05,aa] uart_b=[01,02,03,04,05,aa]
RESULT T7_SDR_AM PASS clk_mhz=48.0 rx_carrier_mhz=1.500 rx_corr=0.9942 rx_pwm_periods=80 tx_f0_mhz=1.4985 tx_f1_mhz=2.0000 tx_decoded=0xa53c hot_flash_txns=0 cyc=129963
RESULT T8_ETH10BASET_RX_TX PASS clk_mhz=80.0 rx_bad_crc_dropped=1 rx_arp_ok=1 rx_manch_errs=0 tx_hb_min_ns=50.000 tx_hb_max_ns=50.000 tx_arp_reply_ok=1 rx_cs0=0 tx_cs0=0 fcs=0x41747780 cyc=63539
RESULT T13_CAN_ETH_GW PASS clk_mhz=80.0 can_bad_nacked=1 can_rx_id=0x0a1b2c3d can_dut_ack=1 can_stuff=4 eth_hb_min_ns=50.000 eth_hb_max_ns=50.000 eth_fcs=0x75e29f8c gw_lat_us=131.225 can_cs0=0 eth_cs0=0 cyc=60261
```

---

## 6. Reproducibility & Audit Trail

- **Zero RTL Edits Verified:** All 40 RTL runs, Track 4's `12.000 ms` Verilator run, and all 14 Dual-PDK Slow SDF gate-level runs target the unmodified locked **`1,264`-FF Pass-5D** `tt_um_tv0bio_harvard` RTL and Post-GRT netlists.
- **Zero Hardcoded Host Paths:** All asset paths are resolved strictly via environment variables (`TV0BIO_RTL`, `TV0BIO_CLANG_DIR`, `TV0BIO_NL_C5`, `TV0BIO_SDF_C5`, `TV0BIO_NL_G2`, `TV0BIO_SDF_G2`, etc.) or repo-relative paths.
- **Machine-Readable Scoreboards:**
  - `40/40` Pass-5D RTL + `12 ms` Verilator + ELF/ISA/footprint audit: [`results/demo_suite_results.json`](results/demo_suite_results.json)
  - `14/14` Dual-PDK Post-GRT Slow SDF GLS audit (`1,264` / `2,528` FFs, `SDF ERROR == 0`): [`results/gls_crosscheck_summary.json`](results/gls_crosscheck_summary.json)
  - Full wire-level transcript logs (generated locally by `run_demo_suite.py`): `results/logs/`
