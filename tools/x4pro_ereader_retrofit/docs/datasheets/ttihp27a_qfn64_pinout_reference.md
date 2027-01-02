# Official Upstream `TinyTapeout` IHP SG13CMOS5L QFN-64 (`QFN_TT_IHP_REV25A`) Pinout & Padring Reference

- **Target Shuttle & Silicon:** `TinyTapeout IHP 27a` (`tinytapeout-ihp-27a`, IHP `SG13CMOS5L` 130 nm CMOS, `4×2` tile `tt_um_tv0bio_harvard`)
- **Package & Footprint:** `QFN-64-1EP_9x9mm_P0.5mm_EP4.7x4.7mm` (`9.0 × 9.0 mm`, `0.50 mm` pitch, `4.70 × 4.70 mm` exposed substrate pad `Pin 65 = SUB = GND`)
- **Upstream Source Repositories (Fetched Verbatim 2026-12-24):**
  1. `https://raw.githubusercontent.com/TinyTapeout/tt-multiplexer/dev-ihp-sg13cmos5l/ol2/tt_top/tt_ihp_wrapper.v`
  2. `https://raw.githubusercontent.com/TinyTapeout/tt-multiplexer/dev-ihp-sg13cmos5l/rtl/tt_ihp_gpio.v`
  3. `https://raw.githubusercontent.com/TinyTapeout/tinytapeout-ihp-27a/main/verilog/dv/mux/test_mux_tb.v`
  4. `https://raw.githubusercontent.com/TinyTapeout/breakout-pcb/main/breakout-ihp-qfn/breakout-ihp-qfn.kicad_sch` (`TinyTapeout:QFN_TT_IHP_REV25A` symbol)
- **Upstream License:** `SPDX-License-Identifier: Apache-2.0` (`Copyright (c) 2024 Sylvain Munaut <tnt@246tNt.com>` / TinyTapeout contributors)
- **Purpose:** Authoritative primary-source 65-pin bondout oracle for Board 2 (`pcb_tt27a_c5/`, `TTInk-X4P Rev K`) `U_TT`, permanently closing `PRE-TAPEOUT_CHECKPOINT U_TT`.

---

## 1. Complete 65-Pin Cross-Reference Table (`QFN_TT_IHP_REV25A` ↔ `tt_ihp_wrapper.v` ↔ `TTInk-X4P Rev K`)

**Indexing Convention:** `pad_raw[0..63]` in `tt_ihp_wrapper.v` and `test_mux_tb.v` maps 1:1 to QFN-64 perimeter pins `1..64` (`Pin = i + 1`); `Pin 65` is the `4.70 × 4.70 mm` center exposed die paddle (`SUB` = substrate `GND`).

| QFN-64 Pin | Side | `pad_raw` | `QFN_TT_IHP_REV25A` Symbol Pin | `tt_ihp_wrapper.v` `CONFIG` | IHP `sg13cmos5l` Pad Macro | `TTInk-X4P Rev K` Net | Electrical Requirement |
| :---: | :---: | :---: | :--- | :--- | :--- | :--- | :--- |
| **1** | West | `pad_raw[0]` | `ctrl_ena` (`input`) | `8'd0, TT_PAD_IN` (`ctl[0]`) | `sg13cmos5l_IOPadIn` | `TT_CTRL_ENA` | Driven by `U_TTLATCH` (`SN74LVC74ABQAR` `1Q`) |
| **2** | West | `pad_raw[1]` | `ctrl_sel_inc` (`input`) | `8'd1, TT_PAD_IN` (`ctl[1]`) | `sg13cmos5l_IOPadIn` | `TT_SEL_INC` | Driven by `ESP32-C5` `GPIO6` (`Pin 15`) via `1 kΩ` `R_TT_SINC_ISO` + `100 kΩ` PD |
| **3** | West | `pad_raw[2]` | `ctrl_sel_rst_n` (`input`) | `8'd2, TT_PAD_IN` (`ctl[2]`) | `sg13cmos5l_IOPadIn` | `TT_SEL_RST_N` | Driven by `Q_SEL_RST` + `10 kΩ` `R_TT_SELRST_PU` |
| **4** | West | `pad_raw[3]` | `rsvd@4` (`no_connect` sym) | `8'd3, TT_PAD_IN` (`ctl[3]`) | `sg13cmos5l_IOPadIn` | **`GND`** | Live CMOS input (`ctl[3]`) — **MUST tie to `GND` (never float)** |
| **5** | West | `pad_raw[4]` | `rsvd@5` (`no_connect` sym) | `8'd4, TT_PAD_IN` (`ctl[4]`) | `sg13cmos5l_IOPadIn` | **`GND`** | Live CMOS input (`ctl[4]`) — **MUST tie to `GND` (never float)** |
| **6** | West | `pad_raw[5]` | `rsvd@6` (`no_connect` sym) | `8'd5, TT_PAD_IN` (`ctl[5]`) | `sg13cmos5l_IOPadIn` | **`GND`** | Live CMOS input (`ctl[5]`) — **MUST tie to `GND` (never float)** |
| **7** | West | `pad_raw[6]` | `rsvd@7` (`no_connect` sym) | `8'd0, TT_PAD_NC` (`MODE=0110`) | `sg13cmos5l_IOPadIOVss` | **`GND`** | Internal `IOVSS` tie — **MUST be `GND` (NEVER `VDD_3V3`)** |
| **8** | West | `pad_raw[7]` | `rsvd@8` (`no_connect` sym) | `8'd0, TT_PAD_NC` (`MODE=0110`) | `sg13cmos5l_IOPadIOVss` | **`GND`** | Internal `IOVSS` tie — **MUST be `GND` (NEVER `VDD_3V3`)** |
| **9** | West | `pad_raw[8]` | `uo[0]` (`output`) | `8'd24, TT_PAD_OUT` (`30 mA`) | `sg13cmos5l_IOPadOut30mA` | `TT_EPD_DC_N` | EPD data/command select (`U_EPD_ISO`) |
| **10** | West | `pad_raw[9]` | `uo[1]` (`output`) | `8'd25, TT_PAD_OUT` (`30 mA`) | `sg13cmos5l_IOPadOut30mA` | `TT_SLEEP_STROBE` | Deep-sleep clock-gate strobe (`453 kΩ` `R_SLP_PD` + `10 kΩ`/`100 pF` RC -> `U_YTT_BUF` -> `U_YTT_FF.1 CLK`) |
| **11** | West | `pad_raw[10]` | `uo[2]` (`output`) | `8'd26, TT_PAD_OUT` (`30 mA`) | `sg13cmos5l_IOPadOut30mA` | `TT_I2C_SCL_DRV` | Open-drain I2C0 SCL gate drive (`Q_I2C_TT`) |
| **12** | West | `pad_raw[11]` | `uo[3]` (`output`) | `8'd27, TT_PAD_OUT` (`30 mA`) | `sg13cmos5l_IOPadOut30mA` | `TT_I2C_SDA_DRV` | Open-drain I2C0 SDA gate drive (`Q_I2C_TT`) |
| **13** | West | `pad_raw[12]` | `uo[4]` (`output`) | `8'd28, TT_PAD_OUT` (`30 mA`) | `sg13cmos5l_IOPadOut30mA` | `TT_UART_TX` | `1.000 Mbps` UART TX (`U_WIFI_LVL.1 A1` `SN74AXC4T774RSVR` / `J_DBG.2`) |
| **14** | West | `pad_raw[13]` | `uo[5]` (`output`) | `8'd29, TT_PAD_OUT` (`30 mA`) | `sg13cmos5l_IOPadOut30mA` | `TT_SPI_DEV_SEL` | `U_CS_DEMUX.1 A` (`0=EPD`, `1=microSD`) |
| **15** | West | `pad_raw[14]` | `uo[6]` (`output`) | `8'd30, TT_PAD_OUT` (`30 mA`) | `sg13cmos5l_IOPadOut30mA` | `TT_UART_RTS_N` | Hardware UART `RTS#` flow control (`U_WIFI_LVL.3 A3` `SN74AXC4T774RSVR` -> `C5_UART0_CTS`) |
| **16** | West | `pad_raw[15]` | `uo[7]` (`output`) | `8'd31, TT_PAD_OUT` (`30 mA`) | `sg13cmos5l_IOPadOut30mA` | `TT_FL_DAC_PWM` | `46.875 kHz` frontlight digital PWM (`U_FL_MUX`) |
| **17** | South | `pad_raw[16]` | `VDD_IO` (`power_in`) | `8'd0, TT_PAD_PWR_IO` | `sg13cmos5l_IOPadIOVdd` | **`VDD_3V3`** | `3.3 V` I/O padring supply |
| **18** | South | `pad_raw[17]` | `GND_IO` (`power_in`) | `8'd0, TT_PAD_GND_IO` | `sg13cmos5l_IOPadIOVss` | **`GND`** | `3.3 V` I/O padring ground |
| **19** | South | `pad_raw[18]` | `analog[0]` (`bidirectional`) | `8'd32, TT_PAD_ANALOG` | `sg13cmos5l_IOPadAnalog` | `NC_UTT_19` | Isolated single-pin `NC` (`tt_ckt_ana`) |
| **20** | South | `pad_raw[19]` | `analog[1]` (`bidirectional`) | `8'd33, TT_PAD_ANALOG` | `sg13cmos5l_IOPadAnalog` | `NC_UTT_20` | Isolated single-pin `NC` (`tt_ckt_ana`) |
| **21** | South | `pad_raw[20]` | `analog[2]` (`bidirectional`) | `8'd34, TT_PAD_ANALOG` | `sg13cmos5l_IOPadAnalog` | `NC_UTT_21` | Isolated single-pin `NC` (`tt_ckt_ana`) |
| **22** | South | `pad_raw[21]` | `analog[3]` (`bidirectional`) | `8'd35, TT_PAD_ANALOG` | `sg13cmos5l_IOPadAnalog` | `NC_UTT_22` | Isolated single-pin `NC` (`tt_ckt_ana`) |
| **23** | South | `pad_raw[22]` | `VAA_Analog` (`power_in`) | `8'd0, TT_PAD_PWR_ANALOG` | `sg13cmos5l_IOPadAnalog` | **`VDD_3V3`** | Powers `tt_pg_3v3` `3.3 V` analog switch rail (local `100 nF`) |
| **24** | South | `pad_raw[23]` | `GND_Analog` (`power_in`) | `8'd0, TT_PAD_GND_ANALOG` | `sg13cmos5l_IOPadVss` | **`GND`** | Analog ground return |
| **25** | South | `pad_raw[24]` | `analog[4]` (`bidirectional`) | `8'd36, TT_PAD_ANALOG` | `sg13cmos5l_IOPadAnalog` | `NC_UTT_25` | Isolated single-pin `NC` (`tt_ckt_ana`) |
| **26** | South | `pad_raw[25]` | `analog[5]` (`bidirectional`) | `8'd37, TT_PAD_ANALOG` | `sg13cmos5l_IOPadAnalog` | `NC_UTT_26` | Isolated single-pin `NC` (`tt_ckt_ana`) |
| **27** | South | `pad_raw[26]` | `analog[6]` (`bidirectional`) | `8'd38, TT_PAD_ANALOG` | `sg13cmos5l_IOPadAnalog` | `NC_UTT_27` | Isolated single-pin `NC` (`tt_ckt_ana`) |
| **28** | South | `pad_raw[27]` | `analog[7]` (`bidirectional`) | `8'd39, TT_PAD_ANALOG` | `sg13cmos5l_IOPadAnalog` | `NC_UTT_28` | Isolated single-pin `NC` (`tt_ckt_ana`) |
| **29** | South | `pad_raw[28]` | `GND_Core` (`power_in`) | `8'd0, TT_PAD_GND_CORE` | `sg13cmos5l_IOPadVss` | **`GND`** | Digital core ground return |
| **30** | South | `pad_raw[29]` | `VDD_Core` (`power_in`) | `8'd0, TT_PAD_PWR_CORE` | `sg13cmos5l_IOPadVdd` | **`VDD_1V25_TT`** | `1.250 V` core rail (`TLV75801P`, local `100 nF` + `1 µF`) |
| **31** | South | `pad_raw[30]` | `GND_IO` (`power_in`) | `8'd0, TT_PAD_GND_IO` | `sg13cmos5l_IOPadIOVss` | **`GND`** | `3.3 V` I/O padring ground |
| **32** | South | `pad_raw[31]` | `VDD_IO` (`power_in`) | `8'd0, TT_PAD_PWR_IO` | `sg13cmos5l_IOPadIOVdd` | **`VDD_3V3`** | `3.3 V` I/O padring supply |
| **33** | East | `pad_raw[32]` | `uio[0]` (`bidirectional`) | `8'd16, TT_PAD_INOUT` (`30 mA`) | `sg13cmos5l_IOPadInOut30mA` | `TT_FLASH_CS0_N` | QSPI XIP Flash `CS0#` (`U_FLASH.1`) |
| **34** | East | `pad_raw[33]` | `uio[1]` (`bidirectional`) | `8'd17, TT_PAD_INOUT` (`30 mA`) | `sg13cmos5l_IOPadInOut30mA` | `TT_QSPI_SD0_IC` | QSPI `IO0/MOSI` via `22 Ω` `R_QSPI_SD0` |
| **35** | East | `pad_raw[34]` | `uio[2]` (`bidirectional`) | `8'd18, TT_PAD_INOUT` (`30 mA`) | `sg13cmos5l_IOPadInOut30mA` | `TT_QSPI_SD1_IC` | QSPI `IO1/MISO` via `22 Ω` `R_QSPI_SD1` |
| **36** | East | `pad_raw[35]` | `uio[3]` (`bidirectional`) | `8'd19, TT_PAD_INOUT` (`30 mA`) | `sg13cmos5l_IOPadInOut30mA` | `TT_QSPI_SCK_IC` | QSPI `SCK` (`48 MHz`) via `22 Ω` `R_QSPI_SCK` |
| **37** | East | `pad_raw[36]` | `uio[4]` (`bidirectional`) | `8'd20, TT_PAD_INOUT` (`30 mA`) | `sg13cmos5l_IOPadInOut30mA` | `TT_QSPI_SD2_IC` | QSPI `IO2/WP#` via `22 Ω` `R_QSPI_SD2` |
| **38** | East | `pad_raw[37]` | `uio[5]` (`bidirectional`) | `8'd21, TT_PAD_INOUT` (`30 mA`) | `sg13cmos5l_IOPadInOut30mA` | `TT_QSPI_SD3_IC` | QSPI `IO3/HOLD#` via `22 Ω` `R_QSPI_SD3` |
| **39** | East | `pad_raw[38]` | `uio[6]` (`bidirectional`) | `8'd22, TT_PAD_INOUT` (`30 mA`) | `sg13cmos5l_IOPadInOut30mA` | `TT_PSRAM_CS1_N` | QSPI PSRAM `CS1#` (`U_PSRAM.1`) |
| **40** | East | `pad_raw[39]` | `uio[7]` (`bidirectional`) | `8'd23, TT_PAD_INOUT` (`30 mA`) | `sg13cmos5l_IOPadInOut30mA` | `TT_RAW_CS2_N` | `RAW_SPI` `CS2#` (`U_CS_DEMUX.3 E#` + `10 kΩ` `R_CS2_PU`) |
| **41** | East | `pad_raw[40]` | `ui[0]` (`input`) | `8'd8, TT_PAD_IN` | `sg13cmos5l_IOPadIn` | `EPD_BUSY` | EPD `BUSY` status input (`J_EPD.9`) |
| **42** | East | `pad_raw[41]` | `ui[1]` (`input`) | `8'd9, TT_PAD_IN` | `sg13cmos5l_IOPadIn` | `I2C0_SDA` | Shared `400 kHz` `I2C0_SDA` readback |
| **43** | East | `pad_raw[42]` | `ui[2]` (`input`) | `8'd10, TT_PAD_IN` | `sg13cmos5l_IOPadIn` | `TOUCH_INT` | GT911 touch interrupt input (`47 kΩ` `R_TOUCH_IPD` to `GND` for `0x5D` strap & `0 V` sleep) |
| **44** | East | `pad_raw[43]` | `ui[3]` (`input`) | `8'd11, TT_PAD_IN` | `sg13cmos5l_IOPadIn` | `TT_WAKE_INT_N` | Wired-OR active-LOW wake interrupt |
| **45** | East | `pad_raw[44]` | `ui[4]` (`input`) | `8'd12, TT_PAD_IN` | `sg13cmos5l_IOPadIn` | `TT_UART_RX` | `1.000 Mbps` UART RX (via `U_WIFI_LVL.2 A2` `SN74AXC4T774RSVR` w/ `470 Ω` series isolation & `4.7 kΩ` PU / `J_DBG.3`) |
| **46** | East | `pad_raw[45]` | `ui[5]` (`input`) | `8'd13, TT_PAD_IN` | `sg13cmos5l_IOPadIn` | `TT_SYS_FAULT_IN` | SafeGuard fault input (`100 kΩ` `R_FAULT_PD` to `GND`) |
| **47** | East | `pad_raw[46]` | `ui[6]` (`input`) | `8'd14, TT_PAD_IN` | `sg13cmos5l_IOPadIn` | **`GND`** | `bootPort[0] = 0` strap (`ui[7:6] = 2'b00` stock QSPI boot) |
| **48** | East | `pad_raw[47]` | `ui[7]` (`input`) | `8'd15, TT_PAD_IN` | `sg13cmos5l_IOPadIn` | **`GND`** | `bootPort[1] = 0` strap (`ui[7:6] = 2'b00` stock QSPI boot) |
| **49** | North | `pad_raw[48]` | `u_rst_n` (`input`) | `8'd7, TT_PAD_IN` | `sg13cmos5l_IOPadIn` | **`TT_RST_N`** | Project reset from `U_TTLATCH` (`2Q`), synced on-die by `B2` |
| **50** | North | `pad_raw[49]` | `u_clk` (`input`) | `8'd6, TT_PAD_IN` | `sg13cmos5l_IOPadIn` | **`TT_CLK_48M`** | `48.000 MHz` clock from `Y_TT` (`SG-210STF` via `22 Ω` `R_TT_CLK`) |
| **51** | North | `pad_raw[50]` | `GND_IO` (`power_in`) | `8'd0, TT_PAD_GND_IO` | `sg13cmos5l_IOPadIOVss` | **`GND`** | `3.3 V` I/O padring ground |
| **52** | North | `pad_raw[51]` | `VDD_IO` (`power_in`) | `8'd0, TT_PAD_PWR_IO` | `sg13cmos5l_IOPadIOVdd` | **`VDD_3V3`** | `3.3 V` I/O padring supply |
| **53** | North | `pad_raw[52]` | `analog[8]` (`bidirectional`) | `8'd40, TT_PAD_ANALOG` | `sg13cmos5l_IOPadAnalog` | `NC_UTT_53` | Isolated single-pin `NC` (`tt_ckt_ana`) |
| **54** | North | `pad_raw[53]` | `analog[9]` (`bidirectional`) | `8'd41, TT_PAD_ANALOG` | `sg13cmos5l_IOPadAnalog` | `NC_UTT_54` | Isolated single-pin `NC` (`tt_ckt_ana`) |
| **55** | North | `pad_raw[54]` | `analog[10]` (`bidirectional`) | `8'd42, TT_PAD_ANALOG` | `sg13cmos5l_IOPadAnalog` | `NC_UTT_55` | Isolated single-pin `NC` (`tt_ckt_ana`) |
| **56** | North | `pad_raw[55]` | `analog[11]` (`bidirectional`) | `8'd43, TT_PAD_ANALOG` | `sg13cmos5l_IOPadAnalog` | `NC_UTT_56` | Isolated single-pin `NC` (`tt_ckt_ana`) |
| **57** | North | `pad_raw[56]` | `GND_Analog` (`power_in`) | `8'd0, TT_PAD_GND_ANALOG` | `sg13cmos5l_IOPadVss` | **`GND`** | Analog ground return |
| **58** | North | `pad_raw[57]` | `VAA_Analog` (`power_in`) | `8'd0, TT_PAD_PWR_ANALOG` | `sg13cmos5l_IOPadAnalog` | **`VDD_3V3`** | Powers `tt_pg_3v3` `3.3 V` analog switch rail (local `100 nF`) |
| **59** | North | `pad_raw[58]` | `analog[12]` (`bidirectional`) | `8'd44, TT_PAD_ANALOG` | `sg13cmos5l_IOPadAnalog` | `NC_UTT_59` | Isolated single-pin `NC` (`tt_ckt_ana`) |
| **60** | North | `pad_raw[59]` | `analog[13]` (`bidirectional`) | `8'd45, TT_PAD_ANALOG` | `sg13cmos5l_IOPadAnalog` | `NC_UTT_60` | Isolated single-pin `NC` (`tt_ckt_ana`) |
| **61** | North | `pad_raw[60]` | `analog[14]` (`bidirectional`) | `8'd46, TT_PAD_ANALOG` | `sg13cmos5l_IOPadAnalog` | `NC_UTT_61` | Isolated single-pin `NC` (`tt_ckt_ana`) |
| **62** | North | `pad_raw[61]` | `analog[15]` (`bidirectional`) | `8'd47, TT_PAD_ANALOG` | `sg13cmos5l_IOPadAnalog` | `NC_UTT_62` | Isolated single-pin `NC` (`tt_ckt_ana`) |
| **63** | North | `pad_raw[62]` | `GND_Core` (`power_in`) | `8'd0, TT_PAD_GND_CORE` | `sg13cmos5l_IOPadVss` | **`GND`** | Digital core ground return |
| **64** | North | `pad_raw[63]` | `VDD_Core` (`power_in`) | `8'd0, TT_PAD_PWR_CORE` | `sg13cmos5l_IOPadVdd` | **`VDD_1V25_TT`** | `1.250 V` core rail (`TLV75801P`, local `100 nF` + `1 µF`) |
| **65** | Center | — (`EPAD`) | `SUB` (`power_in`) | Die Substrate Paddle | `4.70 × 4.70 mm` EPAD | **`GND`** | `3×3` `60.0%` segmented paste, `0.000 mm²` paste-over-via |

---

## 2. Verbatim Upstream `tt_ihp_wrapper.v` (`TinyTapeout/tt-multiplexer`, `dev-ihp-sg13cmos5l`)

Source URL:
`https://raw.githubusercontent.com/TinyTapeout/tt-multiplexer/dev-ihp-sg13cmos5l/ol2/tt_top/tt_ihp_wrapper.v`

```verilog
/*
 * tt_ihp_wrapper.v
 *
 * Top level for TT on iHP SG13G2
 *
 * Copyright (c) 2024 Sylvain Munaut <tnt@246tNt.com>
 * SPDX-License-Identifier: Apache-2.0
 */

`default_nettype none

module tt_ihp_wrapper (
	inout wire [63:0] pad_raw
);

	// Signals
	// -------

	wire k_zero;
	wire k_one;

	wire [47:0] pad_in;
	wire [47:0] pad_out;
	wire [47:0] pad_oex;
	wire [47:0] pad_ana;


	// Main core
	// ---------

	tt_top top_I (
		.io_ana      (pad_ana),
		.io_in       (pad_in),
		.io_out      (pad_out),
		.io_oex      (pad_oex),
		.k_zero      (k_zero),
		.k_one       (k_one)
	);


	// GPIO configuration
	// ------------------

//	localparam [15:0] TT_PAD_NC         = 16'b0000000000_00_0000;
	localparam [15:0] TT_PAD_NC         = 16'b0000000000_00_0110;

	localparam [15:0] TT_PAD_CTRL       = 16'b0000000000_00_1010;
	localparam [15:0] TT_PAD_IN         = 16'b0000000000_00_1010;
	localparam [15:0] TT_PAD_OUT        = 16'b0000000000_10_1001;
	localparam [15:0] TT_PAD_INOUT      = 16'b0000000000_10_1011;
	localparam [15:0] TT_PAD_ANALOG     = 16'b0000000000_00_1100;
	localparam [15:0] TT_PAD_PWR_CORE   = 16'b0000000000_00_0101;
	localparam [15:0] TT_PAD_GND_CORE   = 16'b0000000000_00_0100;
	localparam [15:0] TT_PAD_PWR_IO     = 16'b0000000000_00_0111;
	localparam [15:0] TT_PAD_GND_IO     = 16'b0000000000_00_0110;
	localparam [15:0] TT_PAD_PWR_ANALOG = 16'b0000000000_00_1111;
	localparam [15:0] TT_PAD_GND_ANALOG = 16'b0000000000_00_1110;

	localparam [64*24-1:0] CONFIG = {
		 8'd0, TT_PAD_PWR_CORE,		// 64 - VDD Core
		 8'd0, TT_PAD_GND_CORE,		// 63 - GND Core
		8'd47, TT_PAD_ANALOG,		// 62 - ana[15]
		8'd46, TT_PAD_ANALOG,		// 61 - ana[14]
		8'd45, TT_PAD_ANALOG,		// 60 - ana[13]
		8'd44, TT_PAD_ANALOG,		// 59 - ana[12]
		 8'd0, TT_PAD_PWR_ANALOG,	// 58 - VDD Analog
		 8'd0, TT_PAD_GND_ANALOG,	// 57 - GND Analog
		8'd43, TT_PAD_ANALOG,		// 56 - ana[11]
		8'd42, TT_PAD_ANALOG,		// 55 - ana[10]
		8'd41, TT_PAD_ANALOG,		// 54 - ana[9]
		8'd40, TT_PAD_ANALOG,		// 53 - ana[8]
		 8'd0, TT_PAD_PWR_IO,		// 52 - VDD IO
		 8'd0, TT_PAD_GND_IO,		// 51 - GND IO
		 8'd6, TT_PAD_IN,			// 50 - u_clk
		 8'd7, TT_PAD_IN,			// 49 - u_rst_n
		8'd15, TT_PAD_IN,			// 48 - ui[7]
		8'd14, TT_PAD_IN,			// 47 - ui[6]
		8'd13, TT_PAD_IN,			// 46 - ui[5]
		8'd12, TT_PAD_IN,			// 45 - ui[4]
		8'd11, TT_PAD_IN,			// 44 - ui[3]
		8'd10, TT_PAD_IN,			// 43 - ui[2]
		 8'd9, TT_PAD_IN,			// 42 - ui[1]
		 8'd8, TT_PAD_IN,			// 41 - ui[0]
		8'd23, TT_PAD_INOUT,		// 40 - uio[7]
		8'd22, TT_PAD_INOUT,		// 39 - uio[6]
		8'd21, TT_PAD_INOUT,		// 38 - uio[5]
		8'd20, TT_PAD_INOUT,		// 37 - uio[4]
		8'd19, TT_PAD_INOUT,		// 36 - uio[3]
		8'd18, TT_PAD_INOUT,		// 35 - uio[2]
		8'd17, TT_PAD_INOUT,		// 34 - uio[1]
		8'd16, TT_PAD_INOUT,		// 33 - uio[0]
		 8'd0, TT_PAD_PWR_IO,		// 32 - VDD IO
		 8'd0, TT_PAD_GND_IO,		// 31 - GND IO
		 8'd0, TT_PAD_PWR_CORE,		// 30 - VDD Core
		 8'd0, TT_PAD_GND_CORE,		// 29 - GND Core
		8'd39, TT_PAD_ANALOG,		// 28 - ana[7]
		8'd38, TT_PAD_ANALOG,		// 27 - ana[6]
		8'd37, TT_PAD_ANALOG,		// 26 - ana[5]
		8'd36, TT_PAD_ANALOG,		// 25 - ana[4]
		 8'd0, TT_PAD_GND_ANALOG,	// 24 - GND Analog
		 8'd0, TT_PAD_PWR_ANALOG,	// 23 - VAA Analog
		8'd35, TT_PAD_ANALOG,		// 22 - ana[3]
		8'd34, TT_PAD_ANALOG,		// 21 - ana[2]
		8'd33, TT_PAD_ANALOG,		// 20 - ana[1]
		8'd32, TT_PAD_ANALOG,		// 19 - ana[0]
		 8'd0, TT_PAD_GND_IO,		// 18 - GND IO
		 8'd0, TT_PAD_PWR_IO,		// 17 - VDD IO
		8'd31, TT_PAD_OUT,			// 16 - uo[7]
		8'd30, TT_PAD_OUT,			// 15 - uo[6]
		8'd29, TT_PAD_OUT,			// 14 - uo[5]
		8'd28, TT_PAD_OUT,			// 13 - uo[4]
		8'd27, TT_PAD_OUT,			// 12 - uo[3]
		8'd26, TT_PAD_OUT,			// 11 - uo[2]
		8'd25, TT_PAD_OUT,			// 10 - uo[1]
		8'd24, TT_PAD_OUT,			// 9  - uo[0]
		 8'd0, TT_PAD_NC,			// 8  - nc
		 8'd0, TT_PAD_NC,			// 7  - nc
		 8'd5, TT_PAD_IN,			// 6  - ctl[5]
		 8'd4, TT_PAD_IN,			// 5  - ctl[4]
		 8'd3, TT_PAD_IN,			// 4  - ctl[3]
		 8'd2, TT_PAD_IN,			// 3  - ctl[2]
		 8'd1, TT_PAD_IN,			// 2  - ctl[1]
		 8'd0, TT_PAD_IN			// 1  - ctl[0]
	};

	genvar i;
	for (i=0; i<64; i=i+1)
	begin : gpio
		localparam [23:0] PAD_CFG = CONFIG[24*i+:24];

		tt_ihp_gpio #(
			.CONFIG(PAD_CFG[15:0])
		) gpio_I (
			.pad_ana (pad_ana[PAD_CFG[23:16]]),
			.pad_in  (pad_in[PAD_CFG[23:16]]),
			.pad_out (pad_out[PAD_CFG[23:16]]),
			.pad_oe  (pad_oex[PAD_CFG[23:16]]),
			.pad_raw (pad_raw[i])
		);
	end

endmodule	// tt_ihp_wrapper
```

---

## 3. Verbatim Upstream `tt_ihp_gpio.v` (`TinyTapeout/tt-multiplexer`, `dev-ihp-sg13cmos5l`)

Source URL:
`https://raw.githubusercontent.com/TinyTapeout/tt-multiplexer/dev-ihp-sg13cmos5l/rtl/tt_ihp_gpio.v`

```verilog
/*
 * tt_ihp_gpio.v
 *
 * GPIO block
 *
 * Handles the interface between the actual pad frame and
 * the controller
 *
 * Copyright (c) 2024 Sylvain Munaut <tnt@246tNt.com>
 * SPDX-License-Identifier: Apache-2.0
 */

`default_nettype none

module tt_ihp_gpio #(
	parameter [15:0] CONFIG = 16'h0000
	/*
	 *  [5:4] Drive Strength
	 *
	 *        10   30 mA
	 *        01   16 mA
	 *        00    4 mA
	 *
	 *  [3:0] Mode
	 *
	 *        1100 Analog
	 *        1111 VDD Analog
	 *        1110 GND Analog
	 *
	 *        1011 Digital IO
	 *        1010 Digital Input
	 *        1001 Digital Output
	 *
	 *        0111 IOPadIOVdd
	 *        0110 IOPadIOVss
	 *        0101 IOPadVdd
	 *        0100 IOPadVss
	 *
	 *        0000 nc
	 */

)(
	// Connection to controller
	inout  wire pad_ana,
	output wire pad_in,
	input  wire pad_out,
	input  wire pad_oe,

	// Actual pad
	inout  wire pad_raw
);

	parameter integer MODE = CONFIG & 15;
	parameter integer DRIVE_STRENGTH = (CONFIG >> 4) & 3;

	generate

		case (1)

		/* IOPadVss */
		(MODE == 4'b0100):
		begin
			(* keep *)
			sg13cmos5l_IOPadVss pad_I();
		end

		/* IOPadVdd */
		(MODE == 4'b0101):
		begin
			(* keep *)
			sg13cmos5l_IOPadVdd pad_I();
		end

		/* IOPadIOVss */
		(MODE == 4'b0110):
		begin
			(* keep *)
			sg13cmos5l_IOPadIOVss pad_I();
		end

		/* IOPadIOVdd */
		(MODE == 4'b0111):
		begin
			(* keep *)
			sg13cmos5l_IOPadIOVdd pad_I();
		end

		/* Digital Output */
			/* 4 mA */
		((MODE == 4'b1001) && (DRIVE_STRENGTH == 0)):
		begin
			(* keep *)
			sg13cmos5l_IOPadOut4mA pad_I (
				.c2p    (pad_out),
				.pad    (pad_raw)
			);
		end

			/* 16 mA */
		((MODE == 4'b1001) && (DRIVE_STRENGTH == 1)):
		begin
			(* keep *)
			sg13cmos5l_IOPadOut16mA pad_I (
				.c2p    (pad_out),
				.pad    (pad_raw)
			);
		end

			/* 30 mA */
		((MODE == 4'b1001) && (DRIVE_STRENGTH == 2)):
		begin
			(* keep *)
			sg13cmos5l_IOPadOut30mA pad_I (
				.c2p    (pad_out),
				.pad    (pad_raw)
			);
		end

		/* Digital Input */
		(MODE == 4'b1010):
		begin
			(* keep *)
			sg13cmos5l_IOPadIn pad_I (
				.p2c  (pad_in),
				.pad  (pad_raw)
			);
		end

		/* Digital IO */
			/* 4 mA */
		((MODE == 4'b1011) && (DRIVE_STRENGTH == 0)):
		begin
			(* keep *)
			sg13cmos5l_IOPadInOut4mA pad_I (
				.c2p    (pad_out),
				.c2p_en (pad_oe),
				.p2c    (pad_in),
				.pad    (pad_raw)
			);
		end

		/* 16 mA */
		((MODE == 4'b1011) && (DRIVE_STRENGTH == 1)):
		begin

			(* keep *)
			sg13cmos5l_IOPadInOut16mA pad_I (
				.c2p    (pad_out),
				.c2p_en (pad_oe),
				.p2c    (pad_in),
				.pad    (pad_raw)
			);
		end

		/* 30 mA */
		((MODE == 4'b1011) && (DRIVE_STRENGTH == 2)):
		begin
			(* keep *)
			sg13cmos5l_IOPadInOut30mA pad_I (
				.c2p    (pad_out),
				.c2p_en (pad_oe),
				.p2c    (pad_in),
				.pad    (pad_raw)
			);
		end

		/* Analog */
		(MODE == 4'b1100):
		begin
			(* keep *)
			sg13cmos5l_IOPadAnalog pad_I (
				.pad    (pad_raw),
				.padres ()
			);

			(* keep *)
			tt_ckt_ana ckt_I (
				.pad    (pad_raw),
				.analog (pad_ana)
			);
		end

		/* VDD Analog */
		(MODE == 4'b1111):
		begin
			(* keep *)
			sg13cmos5l_IOPadAnalog pad_I (
				.pad    (), /* Connected later */
				.padres ()
			);
		end

		/* GND Analog */
		(MODE == 4'b1110):
		begin
			(* keep *)
			sg13cmos5l_IOPadVss pad_I();
		end

		endcase

	endgenerate

endmodule // tt_ihp_gpio
```

---

## 4. Verbatim Upstream `test_mux_tb.v` (`TinyTapeout/tinytapeout-ihp-27a`, `main`)

Source URL:
`https://raw.githubusercontent.com/TinyTapeout/tinytapeout-ihp-27a/main/verilog/dv/mux/test_mux_tb.v`

```verilog
`default_nettype none

module test_mux_tb (
    // the user module's interface
    input wire clk,
    input wire rst_n,
    input wire [7:0] ui_in,
    output wire [7:0] uo_out,
    inout wire [7:0] uio_in,
    output wire [7:0] uio_out,

    // control interface
    input wire ctrl_sel_rst_n,
    input wire ctrl_sel_inc,
    input wire ctrl_ena
);

`ifdef SIM_ICARUS
  initial begin
    string f_name;
    $timeformat(-9, 2, " ns", 20);
    if ($value$plusargs("WAVE_FILE=%s", f_name)) begin
      $display("%0t: Capturing wave file %s", $time, f_name);
      $dumpfile(f_name);
      $dumpvars(0, test_mux_tb);
    end else begin
      $display("%0t: No filename provided - disabling wave capture", $time);
    end
  end
`endif

  wire [63:0] pad_raw;
  assign pad_raw[0] = ctrl_ena;
  assign pad_raw[1] = ctrl_sel_inc;
  assign pad_raw[2] = ctrl_sel_rst_n;
  assign uo_out = pad_raw[15:8];
  assign pad_raw[39:32] = uio_in;
  assign uio_out = pad_raw[39:32];
  assign pad_raw[47:40] = ui_in;
  assign pad_raw[48] = rst_n;
  assign pad_raw[49] = clk;

  tt_ihp_wrapper tt (.pad_raw(pad_raw));

endmodule
```

---

## 5. Verbatim `TinyTapeout:QFN_TT_IHP_REV25A` Symbol Pin Table (`TinyTapeout/breakout-pcb`, `main`)

Source URL:
`https://raw.githubusercontent.com/TinyTapeout/breakout-pcb/main/breakout-ihp-qfn/breakout-ihp-qfn.kicad_sch`

Extracted `65` pin definitions (`Pins 1..64` + `Pin 65 SUB`):

```text
Pin  1: name=ctrl_ena           type=input          at=(0,0,0)
Pin  2: name=ctrl_sel_inc       type=input          at=(0,-2.54,0)
Pin  3: name=ctrl_sel_rst_n     type=input          at=(0,-5.08,0)
Pin  4: name=rsvd@4             type=no_connect     at=(0,-12.7,0)
Pin  5: name=rsvd@5             type=no_connect     at=(0,-15.24,0)
Pin  6: name=rsvd@6             type=no_connect     at=(0,-17.78,0)
Pin  7: name=rsvd@7             type=no_connect     at=(0,-20.32,0)
Pin  8: name=rsvd@8             type=no_connect     at=(0,-22.86,0)
Pin  9: name=uo[0]              type=output         at=(0,-33.02,0)
Pin 10: name=uo[1]              type=output         at=(0,-35.56,0)
Pin 11: name=uo[2]              type=output         at=(0,-38.1,0)
Pin 12: name=uo[3]              type=output         at=(0,-40.64,0)
Pin 13: name=uo[4]              type=output         at=(0,-43.18,0)
Pin 14: name=uo[5]              type=output         at=(0,-45.72,0)
Pin 15: name=uo[6]              type=output         at=(0,-48.26,0)
Pin 16: name=uo[7]              type=output         at=(0,-50.8,0)
Pin 17: name=VDD_IO             type=power_in       at=(27.94,10.16,270)
Pin 18: name=GND_IO             type=power_in       at=(25.4,-96.52,90)
Pin 19: name=analog[0]          type=bidirectional  at=(0,-66.04,0)
Pin 20: name=analog[1]          type=bidirectional  at=(0,-68.58,0)
Pin 21: name=analog[2]          type=bidirectional  at=(0,-71.12,0)
Pin 22: name=analog[3]          type=bidirectional  at=(0,-73.66,0)
Pin 23: name=VAA_Analog         type=power_in       at=(38.1,10.16,270)
Pin 24: name=GND_Analog         type=power_in       at=(40.64,-96.52,90)
Pin 25: name=analog[4]          type=bidirectional  at=(0,-78.74,0)
Pin 26: name=analog[5]          type=bidirectional  at=(0,-81.28,0)
Pin 27: name=analog[6]          type=bidirectional  at=(0,-83.82,0)
Pin 28: name=analog[7]          type=bidirectional  at=(0,-86.36,0)
Pin 29: name=GND_Core           type=power_in       at=(17.78,-96.52,90)
Pin 30: name=VDD_Core           type=power_in       at=(20.32,10.16,270)
Pin 31: name=GND_IO             type=power_in       at=(27.94,-96.52,90)
Pin 32: name=VDD_IO             type=power_in       at=(30.48,10.16,270)
Pin 33: name=uio[0]             type=bidirectional  at=(60.96,-86.36,180)
Pin 34: name=uio[1]             type=bidirectional  at=(60.96,-83.82,180)
Pin 35: name=uio[2]             type=bidirectional  at=(60.96,-81.28,180)
Pin 36: name=uio[3]             type=bidirectional  at=(60.96,-78.74,180)
Pin 37: name=uio[4]             type=bidirectional  at=(60.96,-76.2,180)
Pin 38: name=uio[5]             type=bidirectional  at=(60.96,-73.66,180)
Pin 39: name=uio[6]             type=bidirectional  at=(60.96,-71.12,180)
Pin 40: name=uio[7]             type=bidirectional  at=(60.96,-68.58,180)
Pin 41: name=ui[0]              type=input          at=(60.96,-58.42,180)
Pin 42: name=ui[1]              type=input          at=(60.96,-55.88,180)
Pin 43: name=ui[2]              type=input          at=(60.96,-53.34,180)
Pin 44: name=ui[3]              type=input          at=(60.96,-50.8,180)
Pin 45: name=ui[4]              type=input          at=(60.96,-48.26,180)
Pin 46: name=ui[5]              type=input          at=(60.96,-45.72,180)
Pin 47: name=ui[6]              type=input          at=(60.96,-43.18,180)
Pin 48: name=ui[7]              type=input          at=(60.96,-40.64,180)
Pin 49: name=u_rst_n            type=input          at=(60.96,-33.02,180)
Pin 50: name=u_clk              type=input          at=(60.96,-30.48,180)
Pin 51: name=GND_IO             type=power_in       at=(30.48,-96.52,90)
Pin 52: name=VDD_IO             type=power_in       at=(33.02,10.16,270)
Pin 53: name=analog[8]          type=bidirectional  at=(60.96,-20.32,180)
Pin 54: name=analog[9]          type=bidirectional  at=(60.96,-17.78,180)
Pin 55: name=analog[10]         type=bidirectional  at=(60.96,-15.24,180)
Pin 56: name=analog[11]         type=bidirectional  at=(60.96,-12.7,180)
Pin 57: name=GND_Analog         type=power_in       at=(43.18,-96.52,90)
Pin 58: name=VAA_Analog         type=power_in       at=(40.64,10.16,270)
Pin 59: name=analog[12]         type=bidirectional  at=(60.96,-7.62,180)
Pin 60: name=analog[13]         type=bidirectional  at=(60.96,-5.08,180)
Pin 61: name=analog[14]         type=bidirectional  at=(60.96,-2.54,180)
Pin 62: name=analog[15]         type=bidirectional  at=(60.96,0,180)
Pin 63: name=GND_Core           type=power_in       at=(20.32,-96.52,90)
Pin 64: name=VDD_Core           type=power_in       at=(22.86,10.16,270)
Pin 65: name=SUB                type=power_in       at=(35.56,-96.52,90)
```
