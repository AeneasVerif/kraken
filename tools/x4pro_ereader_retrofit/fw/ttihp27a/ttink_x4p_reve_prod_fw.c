// =============================================================================
// TTInk-X4P Rev K — Production Standalone TTIHP27a (`tt_um_tv0bio_harvard` Dec-24 `4x2`)
// Complete Interactive E-Reader Driver & Policy Firmware (`ttink_x4p_reve_prod_fw.c`)
// =============================================================================
// Hardware & Memory Architecture (Board 2: TTInk-X4P Rev K — S1, S2, K1..K6):
//   - 16 MB QSPI XIP Flash (CS0#, W25Q128JVPIQ, Opt 9 C1 2 MiB linker guard): holds .text & .rodata
//   - 8 MB QSPI PSRAM (CS1#, APS6404L @ 0x0040_0000, always-on VDD_3V3):
//       * 0x0040_0000..0x0043_95FF : Disjoint System/Display Region (< +256 KiB)
//       * 0x0044_0000..0x0060_0000 : Dedicated 1.75 MiB PSRAM Book Arena (S2 / Opt 9 2 MiB isPsram!)
//   - 1x NXP PCAL6416AHF,128 (0x20) w/ hardware Input Latch (IN_LATCH1=0xFF) -> INT# (TT_WAKE_INT_N)
//     & 4x active-HIGH TI TPS22919DCKR load switches (PERIPH/SD/TOUCH/WIFI) + EPD_RST_N on P0_4 (K1, K5)
//   - Deadlock-free TI SN74AUP1G17 (1.0 us RC) + SN74LVC1G74 Y_TT 48 MHz deep-sleep clock gate
//     on uo_out[1] (TT_SLEEP_STROBE), cutting Board 2 standby ~1.95 mA -> ~170 uA (K2)
//   - Seiko Epson RX8130CE B6 (0x32) integrated-xtal RTC + 32.768 kHz FOUT for ESP32-C5 iTWT (K3)
//   - Hardware UART RTS# flow control on uo_out[6] (BIO-10 -> U_WIFI_LVL -> C5_UART0_CTS) +
//     direct 1-cycle active-HIGH GT911 TOUCH_INT on ui_in[2] (47k R_TOUCH_IPD -> 0x5D strap) (K4, K6)
// =============================================================================

#include <stdbool.h>
#include "tv0bio.h"
#include "../common_cw2017_regs.h"

#ifndef TTINK_HAS_QADC_ASSIST
#define TTINK_HAS_QADC_ASSIST 0
#endif

// -----------------------------------------------------------------------------
// Pin, I2C, UART & Peripheral Constants (Rev K Standalone Contract)
// -----------------------------------------------------------------------------
#define UO_EPD_DC_N          (1u << 0)
#define UO_SLEEP_STROBE      (1u << 1) /* K2: uo_out[1] -> 1.0 us RC -> 1G17 -> 1G74.CLK (IDLE 0!) */
#define UO_I2C_SCL_DRV       (1u << 2)
#define UO_I2C_SDA_DRV       (1u << 3)
#define UO_UART_TX_BIO       (1u << 4) /* uo_out[4] parked LOW (0 V) via uoFunc=0 when WIFI_PWR_EN==0! */
#define UO_SPI_DEV_SEL_SD    BIO9_BIT  /* uo_out[5]: 0 = EPD, 1 = microSD via 74LVC1G19GW */
#define UO_UART_RTS_N        BIO10_BIT /* K6: uo_out[6]: 0 = ready, 1 = busy -> C5_UART0_CTS */

#define UI_EPD_BUSY_BIT      (1u << 0)
#define UI_I2C_SDA_BIT       (1u << 1)
#define UI_TOUCH_INT_BIT     (1u << 2) /* K6: ui_in[2] direct active-HIGH GT911 TOUCH_INT */
#define UI_WAKE_INT_N_BIT    (1u << 3) /* K1/K2: ui_in[3] active-LOW PCAL6416A INT# & 1G74 CLR# */
#define UI_UART_RX_BIT       (1u << 4)
#define UI_FAULT_IN_BIT      (1u << 5)

#define IO_CFG_IO_LOCK       (1u << 18)
#define UART_BAUD_1MBPS_DIV  48u        /* 48.000 MHz / 48 = 1.000 Mbps exact */
#define UART_RX_VALID        (1u << 8)  /* SocHarvard.lean uartStat12[8] */
#define UART_RX_OVERRUN      (1u << 10) /* SocHarvard.lean uartStat12[10] */
#define UART_CLR_OVERRUN     (1u << 13)

#define QSPI_EPD_IDLE_CFG    (QSPI_QUAD_EN | QSPI_PREF_DIS | QSPI_RX_LATE)
#define QSPI_EPD_HOLD_CFG    (QSPI_QUAD_EN | QSPI_RAW_EN | QSPI_RAW_CS2 | \
                              QSPI_PREF_DIS | QSPI_RX_LATE | QSPI_RAW_CS_HOLD)

#ifndef I2C_HALF_CYC
#define I2C_HALF_CYC         8u
#endif

// Single-Master I2C0 7-bit Addresses (TTInk-X4P Rev K: K1, K3, K6)
#define I2C_ADDR_PCAL6416A   0x20u /* U_IOEXP (NXP PCAL6416AHF,128 HWQFN-24, ADDR=GND) */
#define I2C_ADDR_RX8130CE    0x32u /* U_RTC (Seiko Epson RX8130CE B6, 32.768 kHz FOUT -> C5) */
#define I2C_ADDR_GT911       0x5Du /* U_TOUCH (GT911, strapped 0x5D via 47k R_TOUCH_IPD on ui_in[2]) */
#define I2C_ADDR_CW2017      0x63u /* U_GAUGE (CW2017BAAD) */

// NXP PCAL6416AHF,128 Register Map (PCAL6416A.pdf Table 6)
#define PCAL_REG_IN0         0x00u
#define PCAL_REG_IN1         0x01u /* Reading IN1 captures latched state & releases INT#! */
#define PCAL_REG_OUT0        0x02u
#define PCAL_REG_OUT1        0x03u
#define PCAL_REG_POL0        0x04u
#define PCAL_REG_POL1        0x05u
#define PCAL_REG_CFG0        0x06u /* 0x00 = Port 0 push-pull outputs */
#define PCAL_REG_CFG1        0x07u /* 0xFF = Port 1 inputs */
#define PCAL_REG_IN_LATCH1   0x45u /* 0xFF = hardware Input Latch on all 8 Port-1 wake inputs! */
#define PCAL_REG_PULL_EN1    0x47u /* 0x0F = active 100k pulls on P1_0..P1_3 (ALWAYS enabled -> 0 floating inputs!) */
#define PCAL_REG_PULL_SEL1   0x49u /* 0x0F = pull-UP on P1_0..P1_3; 0x07 in sleep (P1_3 100k pull-DOWN -> 0.00 uA!) */
#define PCAL_REG_INT_MASK0   0x4Au /* 0xFF = mask Port-0 outputs */
#define PCAL_REG_INT_MASK1   0x4Bu /* 0x00 = unmask all Port-1 inputs; 0x88 (Wi-Fi OFF) / 0x08 (Wi-Fi ON) in sleep */
#define PCAL_REG_INT_STATUS1 0x4Du /* Read-only Port-1 interrupt source bitmap */

// PCAL6416AHF Port-0 Output Bits (K1 + K5: 4x active-HIGH TPS22919DCKR load switches + EPD_RST_N)
#define PCAL_P0_PERIPH_EN    (1u << 0) /* P0_0: active-HIGH U_PERIPH_SW (VDD_3V3_PERIPH + U_EPD_ISO) */
#define PCAL_P0_SD_EN        (1u << 1) /* P0_1: active-HIGH U_SD_SW (VDD_3V3_SD + U_SD_MUX) */
#define PCAL_P0_TOUCH_EN     (1u << 2) /* P0_2: active-HIGH U_TOUCH_SW (VDD_3V3_TOUCH) */
#define PCAL_P0_WIFI_EN      (1u << 3) /* P0_3: active-HIGH U_WIFI_SW (VDD_3V3_WIFI; 0 = 0.1 uA OFF) */
#define PCAL_P0_EPD_RST_N    (1u << 4) /* P0_4: active-LOW EPD_RST_N (frees uo_out[1] for SLEEP_STROBE) */
#define PCAL_P0_TOUCH_RST_N  (1u << 5) /* P0_5: active-LOW TOUCH_RST_N (0 in sleep -> zero back-feed!) */
#define PCAL_P0_FL_MUX_SEL   (1u << 6) /* P0_6: 0 = TTIHP27a qDacPwm10, 1 = ESP32-C5 LEDC */
#define PCAL_P0_FL_BOOST_EN  (1u << 7) /* P0_7: active-HIGH Q_FL_PWR high-side gate for dual TPS61165 */
#define IOEXP_P5_SPARE_RSVD  (1u << 5) /* Legacy parity tag (U_PSRAM always-on VDD_3V3 [REV2-C01]) */

// PCAL6416AHF Port-1 Latched Wake/Status Input Bits
#define PCAL_P1_BTN_UP_N     (1u << 0) /* active-LOW SW_UP_LEFT (prev page) */
#define PCAL_P1_BTN_DN_N     (1u << 1) /* active-LOW SW_DN_RIGHT (next page) */
#define PCAL_P1_BTN_PWR_N    (1u << 2) /* active-LOW SW_PWR (sleep/wake) */
#define PCAL_P1_SD_CD_N      (1u << 3) /* Hirose DM3NW-SF-PEJ NC switch (J_SD.10=GND): 1 = inserted (open), 0 = empty (closed) */
#define PCAL_P1_CHG_STAT1_N  (1u << 4) /* active-LOW BQ25185 STAT1# */
#define PCAL_P1_CW_ALRT_N    (1u << 5) /* active-LOW CW2017 ALRT# */
#define PCAL_P1_RTC_IRQ_N    (1u << 6) /* active-LOW RX8130CE /IRQ */
#define PCAL_P1_C5_WAKE_N    (1u << 7) /* active-LOW TT_C5_WAKE_N <- C5 GPIO15 C5_WAKE_TT_N */
#define PCAL_P1_BTN_MASK     (PCAL_P1_BTN_UP_N | PCAL_P1_BTN_DN_N | PCAL_P1_BTN_PWR_N)

// Epson RX8130CE B6 Register Map (0x32, ETM50E-02)
#define RX8130_REG_SEC       0x10u
#define RX8130_REG_MIN       0x11u
#define RX8130_REG_HOUR      0x12u
#define RX8130_REG_WEEK      0x13u
#define RX8130_REG_DAY       0x14u
#define RX8130_REG_MONTH     0x15u
#define RX8130_REG_YEAR      0x16u
#define RX8130_REG_ALM_MIN   0x17u
#define RX8130_REG_ALM_HOUR  0x18u
#define RX8130_REG_ALM_WDAY  0x19u
#define RX8130_REG_EXT       0x1Cu /* [7:6] FSEL1:0: 0x00 = 32.768 kHz FOUT ON, 0xC0 = FOUT OFF (1.5 uA)! */
#define RX8130_EXT_FOUT_32K  0x00u
#define RX8130_EXT_FOUT_OFF  0xC0u
#define RX8130_REG_FLAG      0x1Du /* bit 1 = VLF, bit 3 = AF, bit 4 = TF */
#define RX8130_REG_CTRL0     0x1Eu /* bit 7 = TEST (0), bit 6 = STOP, bit 3 = AIE */
#define RX8130_REG_CTRL1     0x1Fu /* bit 5 = CHGEN (0 = OFF with VBAT tied to VDD_3V3) */
#define RX8130_FLAG_VLF      (1u << 1)
#define RX8130_CTRL0_AIE     (1u << 3)
#define RX8130_CTRL0_STOP    (1u << 6)

// Unified ESP32-C5 <-> TTIHP27a 1.000 Mbps Framed Bridge Protocol (0x8408 CRC-16)
#define C5_BOOT_READY_BYTE   0xAAu
#define C5_MAGIC_0           0x54u /* 'T' */
#define C5_MAGIC_1           0x54u /* 'T' */
#define C5_CMD_PING          0x01u
#define C5_CMD_I2C_ACQUIRE   0x02u
#define C5_CMD_I2C_RELEASE   0x03u
#define C5_CMD_BOOK_BEGIN    0x10u
#define C5_CMD_BOOK_CHUNK    0x11u /* Legacy <=56B chunk & 256B PSRAM burst wire opcode */
#define C5_CMD_BOOK_BURST256 0x11u /* Up to 256B data + 6B hdr streamed directly to PSRAM */
#define C5_CMD_SET_FL_DUAL   0x12u /* Dual-channel cool/warm tint (qDacPwm10 + U_FL_MUX) */
#define C5_CMD_PAGE_TURN     0x13u
#define C5_CMD_SET_FL        0x14u
#define C5_CMD_BOOK_COMMIT   0x15u
#define C5_CMD_STATUS        0x20u /* Matches C5_CMD_SYNC_STATUS */
#define C5_CMD_PREPARE_OFF   0x30u
#define C5_RSP_ACK           0x80u
#define C5_RSP_NAK           0x81u
#define C5_MAX_BURST_PAYLOAD 262u  /* 6B chunk header + 256B data payload */

// Unified Authentic CW2017BAAD (0x63) Register Map imported from ../common_cw2017_regs.h (R1-H08!)

// EPD panel dimensions, controller IDs & 4 e-reader refresh modes
#define EPD_WIDTH            800u
#define EPD_HEIGHT           480u
#define EPD_ROW_BYTES        100u
#define EPD_PLANE_BYTES      48000u
#define EPD_UC_GATE_ROWS     600u
#define EPD_UC_PAD_ROWS      120u
#define EPD_STRIPE_WORDS     16u   /* 64 B per RAW_SPI burst chunk from PSRAM */
#define EPD_PAGE_STRIPES     750u  /* 750 * 64 B = 48,000 B (800x480 1-bpp) */
#define EPD_GRAY8_STRIP_ROWS 48u   /* 10 strips x 48 rows = 480 rows; 48 * 800 = 38,400 B < 64 KiB! */
#define EPD_GRAY8_STRIP_BYTES (EPD_GRAY8_STRIP_ROWS * EPD_WIDTH)

#define EPD_CTRL_SSD1677     0u
#define EPD_CTRL_UC8179      1u
#define EPD_CTRL_UC8279      2u

#define EPD_MODE_FULL        0u    /* Clean full flash, resets fast_streak = 0 */
#define EPD_MODE_HALF        1u    /* Anti-ghosting charge-scrub without triple flash, fast_streak = 0 */
#define EPD_MODE_FAST        2u    /* Differential partial refresh (auto -> HALF @ 8x or |dT| >= 5 C) */
#define EPD_MODE_GRAY4       3u    /* 4-level grayscale streaming LSB + MSB planes from PSRAM */
#define EPD_FAST_MAX_STREAK  8u
#define EPD_TEMP_DELTA_MAX_C 5

// 8 MB QSPI PSRAM (APS6404L @ 0x0040_0000) Strictly Disjoint Region Map (Closes R1-H07!)
#define PSRAM_PAGE_BASE       (PSRAM_BASE + 0x000000u)
#define PSRAM_PAGE_STRIDE     0x0000C000u /* 48 KiB stride per 800x480 plane */
#define PSRAM_FB_CURR         (PSRAM_PAGE_BASE + 0x000000u) /* 0x0040_0000..0x0040_BB7F (48,000 B) */
#define PSRAM_FB_NEXT         (PSRAM_PAGE_BASE + 0x00C000u) /* 0x0040_C000..0x0041_7B7F (48,000 B) */
#define PSRAM_FB_GRAY_MSB     (PSRAM_PAGE_BASE + 0x018000u) /* 0x0041_8000..0x0042_3B7F (48,000 B) */
#define PSRAM_ATKINSON_ERR0   (PSRAM_PAGE_BASE + 0x024000u) /* 0x0042_4000..0x0042_4647 (804 x i16) */
#define PSRAM_ATKINSON_ERR1   (PSRAM_PAGE_BASE + 0x024800u) /* 0x0042_4800..0x0042_4E47 (804 x i16) */
#define PSRAM_ATKINSON_ERR2   (PSRAM_PAGE_BASE + 0x025000u) /* 0x0042_5000..0x0042_5647 (804 x i16) */
#define PSRAM_SD_SECTOR_BUF   (PSRAM_PAGE_BASE + 0x025800u) /* 0x0042_5800..0x0042_59FF (512 B) */
#define PSRAM_UART_RX_STAGE   (PSRAM_PAGE_BASE + 0x025A00u) /* 0x0042_5A00..0x0042_5B0F (272 B) */
#define PSRAM_BOOKMARK_SLOT   (PSRAM_PAGE_BASE + 0x025C00u) /* 0x0042_5C00..0x0042_5C3F (64 B) */
#define PSRAM_SD_RAW512       (PSRAM_PAGE_BASE + 0x026000u) /* 0x0042_6000..0x0042_61FF (512 B continuous-CS sector) */
#define PSRAM_DTCM_BACKUP     (PSRAM_PAGE_BASE + 0x026200u) /* 0x0042_6200..0x0042_63FF (512 B D-TCM save/restore) */
#define PSRAM_GRAY8_STAGE     (PSRAM_PAGE_BASE + 0x030000u) /* 0x0043_0000..0x0043_95FF (38,400 B 48-row strip!) */
#define PSRAM_BOOK_ARENA_BASE (PSRAM_BASE + 0x040000u)      /* 0x0044_0000 (+256 KiB, 100% disjoint!) */
#define PSRAM_BOOK_ARENA_SIZE 0x001C0000u                   /* 1.75 MiB -> ceiling 0x0060_0000 (SocHarvard 2 MiB isPsram!) */
_Static_assert(PSRAM_BOOK_ARENA_BASE + PSRAM_BOOK_ARENA_SIZE <= 0x00600000u,
               "PSRAM book arena exceeds SocHarvard 2 MiB isPsram aperture 0x00400000..0x005FFFFF");

int main(void);

/* NEW-11: Hardware-timed auto-sleep threshold using bio_cycle() @ 48.000 MHz (30.0 s = 1,440,000,000 cyc!) */
#ifndef IDLE_SLEEP_CYCLES
#define IDLE_SLEEP_CYCLES    1440000000u
#endif

#define BOOKMARK_MAGIC       0x5454424Du /* "TTBM" */
#define SD_SECTOR_BYTES      512u
#define SD_CHUNK_BYTES       64u
#define SD_SECTORS_PER_PAGE  94u         /* 94 * 512 = 48,128 B >= 48,000 B (1-bpp page) */
#define SD_SECTORS_GRAY8_STRIP 75u       /* 75 * 512 = 38,400 B exact (48-row 8-bpp strip) */
#define SD_ACMD41_TIMEOUT_CYC 48000000u  /* 1000 ms @ 48.000 MHz (R1-H09 fail-closed timeout!) */
#define FAT32_MAX_CHAIN_STEP 4096u       /* Strict cyclic-FAT loop cap + Brent O(1) detector */

// Touch, Button & Battery Policy Constants
#define VBAT_BROWNOUT_MV     3100u
#define LONG_PRESS_CYCLES    33600000u   /* 700 ms @ 48.000 MHz */
#define GT911_MAX_CONTACTS   4u
#define GT911_SWIPE_MIN_PX   48
#define GT911_FL_EDGE_X_MAX  48u

#define GESTURE_NONE         0u
#define GESTURE_NEXT_PAGE    1u
#define GESTURE_PREV_PAGE    2u
#define GESTURE_CENTER_TAP   3u
#define GESTURE_FL_DRAG      4u
#define GESTURE_HOME_TAP     5u
#define GESTURE_HOME_LONG    6u
#define GESTURE_PALM_REJECT  7u

#define BTN_EVT_NONE         0u
#define BTN_EVT_NEXT         1u
#define BTN_EVT_PREV         2u
#define BTN_EVT_SLEEP        3u

// WDT & Bring-Up Diag CSR 0x7C0
#define WDT_EN_BIT           (1u << 0)
#define WDT_WIN_LO(x)        (((uint32_t)(x) & 0xFFu) << 8)
#define WDT_WIN_HI(x)        (((uint32_t)(x) & 0xFFu) << 16)
#define WDT_PET_BIT          (1u << 24)
#define WDT_PROD_CFG         (WDT_EN_BIT | WDT_WIN_LO(0x00u) | WDT_WIN_HI(0xFFu))
#define DIAG_WDT_FIRED       (1u << 0)
#define DIAG_SAFEGUARD_TRIP  (1u << 1)

// -----------------------------------------------------------------------------
// XIP Flash .rodata Tables (0 B D-TCM Cost!)
// -----------------------------------------------------------------------------

/* Verbatim 80-byte XTEink X4 Pro 4.35 V HV-LiPo CW2017 BATINFO (app1 DROM 0x3c5d8d00) */
static const uint8_t k_cw2017_x4p_batinfo[CW2017_BATINFO_LEN] = {
    0x50u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0xAAu, 0xBFu, 0xB5u, 0xB4u, 0xA4u, 0x9Cu, 0xEBu, 0xE2u,
    0xDFu, 0xE5u, 0xCAu, 0xA0u, 0x8Au, 0x62u, 0x53u, 0x48u,
    0x40u, 0x3Au, 0x32u, 0xB1u, 0xAEu, 0xDAu, 0xB5u, 0xFFu,
    0xFFu, 0xFFu, 0xE8u, 0xDBu, 0xD9u, 0xD6u, 0xD4u, 0xD2u,
    0xD0u, 0xCBu, 0xC3u, 0xBCu, 0x9Eu, 0x87u, 0x7Bu, 0x71u,
    0x72u, 0x7Cu, 0x8Cu, 0xA3u, 0xB7u, 0xC8u, 0xA5u, 0x4Fu,
    0x00u, 0x00u, 0xABu, 0x02u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x00u, 0x00u, 0x64u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x23u
};

/* Compact 11-entry perceptual gamma 1.6554 checkpoints (0%, 10%, .. 100%) */
static const uint16_t k_fl_gamma_decile[11] = {
    0u, 22u, 71u, 139u, 225u, 325u, 440u, 567u, 707u, 859u, 1023u
};

/* SSD1677 105-byte 4-level grayscale waveform LUT (50B VS + 50B TP/RP + 5B FR) */
static const uint8_t k_ssd1677_gray_lut[105] = {
    0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x40u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x80u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x40u, 0x80u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x04u, 0x04u, 0x00u, 0x00u, 0x01u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x22u, 0x22u, 0x22u, 0x22u, 0x22u
};

/* Compact 6-byte group-0 headers for UC8179 (42 B padded) & UC8279 (49 B padded) LUTs:
 *   [0..4] = Gray4 LUTC/WW/KW/WK/KK; [5..9] = Half-refresh charge-balanced scrub LUT */
static const uint8_t k_uc8179_gray_hdr[5][6] = {
    { 0x00u, 0x08u, 0x08u, 0x00u, 0x00u, 0x01u },
    { 0x00u, 0x08u, 0x08u, 0x00u, 0x00u, 0x01u },
    { 0x40u, 0x08u, 0x08u, 0x00u, 0x00u, 0x01u },
    { 0x80u, 0x06u, 0x06u, 0x00u, 0x00u, 0x01u },
    { 0x00u, 0x08u, 0x08u, 0x00u, 0x00u, 0x01u }
};

static const uint8_t k_uc8279_gray_hdr[5][6] = {
    { 0x00u, 0x0Au, 0x0Au, 0x00u, 0x00u, 0x01u },
    { 0x00u, 0x0Au, 0x0Au, 0x00u, 0x00u, 0x01u },
    { 0x40u, 0x0Au, 0x0Au, 0x00u, 0x00u, 0x01u },
    { 0x80u, 0x07u, 0x07u, 0x00u, 0x00u, 0x01u },
    { 0x00u, 0x0Au, 0x0Au, 0x00u, 0x00u, 0x01u }
};

static const uint8_t k_uc_half_scrub_hdr[5][6] = {
    { 0x00u, 0x06u, 0x06u, 0x00u, 0x00u, 0x01u }, /* LUTC  */
    { 0x40u, 0x04u, 0x08u, 0x00u, 0x00u, 0x01u }, /* LUTWW gentle white scrub */
    { 0x84u, 0x06u, 0x06u, 0x00u, 0x00u, 0x01u }, /* LUTKW 2-phase K->W without triple flash */
    { 0x48u, 0x06u, 0x06u, 0x00u, 0x00u, 0x01u }, /* LUTWK 2-phase W->K without triple flash */
    { 0x80u, 0x04u, 0x08u, 0x00u, 0x00u, 0x01u }  /* LUTKK gentle black hold */
};

// -----------------------------------------------------------------------------
// Compact Static D-TCM State (< 180 B static, leaving > 330 B stack in 512 B D-TCM!)
// -----------------------------------------------------------------------------
#define SPI_FLG_SEND_CMD    0x01u
#define SPI_FLG_PREAMBLE80  0x02u
#define SPI_FLG_KEEP_CS     0x04u /* NEW-6: Hold CS2# continuously LOW across multi-part framing */
#define SPI_FLG_SD_NCR      0x08u /* Poll 0..8 NCR bytes for R1 (bit7 == 0) while CS2# held LOW */
#define SPI_FLG_CS_HI_8CLK  0x40u /* Release CS2# HIGH + clock 8 trailing SCK pulses (0xFF) */

typedef struct {
  uint32_t *wbuf;
  uint8_t  *bbuf;
  uint8_t  *rxbuf;
  uint16_t  hval;
  uint8_t   cmd;
  uint8_t   flags;    /* SPI_FLG_* (bit 2 = 0x04 = keep_cs!) */
  uint8_t   nwords;
  uint8_t   has_h;
  uint8_t   nbytes;
  uint8_t   nrx;
  uint8_t   dc_mask;  /* UO_EPD_DC_N for EPD, 0 for microSD */
  uint8_t   slow_div; /* 1 = <=375 kHz SD init clock/pacing (R1-H09), 0 = 24.0 MHz */
  uint8_t   r1_out;
} RawSpiTxn;

typedef struct {
  uint16_t year;
  uint8_t  month;
  uint8_t  day;
  uint8_t  weekday;
  uint8_t  hour;
  uint8_t  min;
  uint8_t  sec;
  uint8_t  vl_fault;
} RtcDateTime;

static uint32_t    g_buf[18];            /* 72 B D-TCM bounce buffer (SPI bursts, SD, LUTs) */
static RawSpiTxn   g_txn;                /* 24 B D-TCM raw SPI descriptor */
static RtcDateTime g_rtc;                /* 10 B full 7-register PCF8563 calendar state */
static uint8_t     g_tx8[8];             /*  8 B */
static uint8_t     g_rx8[8];             /*  8 B */

static uint32_t    g_book_start_lba;     /*  4 B FAT32 located book base LBA (0 = raw linear) */
static uint32_t    g_book_fat_lba;       /*  4 B FAT32 table start LBA */
static uint32_t    g_book_data_lba;      /*  4 B FAT32 cluster-2 data start LBA */
static uint32_t    g_book_first_clus;    /*  4 B FAT32 book starting cluster */
static uint32_t    g_book_expected_len;  /*  4 B C5_CMD_BOOK_BEGIN stream length */
static uint32_t    g_home_down_cyc;      /*  4 B GT911 capacitive Home key press timestamp */
static uint32_t    g_pwr_down_cyc;       /*  4 B BTN_PWR hold timestamp */

static uint16_t    g_vbat_mv;            /*  2 B */
static uint16_t    g_page_idx;           /*  2 B */
static uint16_t    g_touch_x0;           /*  2 B */
static uint16_t    g_touch_y0;           /*  2 B */
static uint16_t    g_touch_x1;           /*  2 B */
static uint16_t    g_touch_y1;           /*  2 B */

static uint8_t     g_pcal_out0;          /*  1 B shadow for PCAL6416A OUT0 (0x02) */
static uint8_t     g_last_wake_src;      /*  1 B latched PCAL6416A INT_STATUS1 (0x4D) wake cause */
static uint8_t     g_epd_ctrl;           /*  1 B detected panel family */
static uint8_t     g_epd_asleep;         /*  1 B 1 = panel in 0x10/0x07 deep sleep */
static uint8_t     g_fast_streak;        /*  1 B consecutive fast refreshes since FULL/HALF */
static int8_t      g_temp_c;             /*  1 B clamped ambient temp [-10..50 C] */
static int8_t      g_last_refresh_temp;  /*  1 B temp at last FULL/HALF refresh */
static uint8_t     g_vbat_soc;           /*  1 B */
static uint8_t     g_fl_pct;             /*  1 B cool frontlight 0..100% */
static uint8_t     g_fl_warm_pct;        /*  1 B warm frontlight 0..100% */
static uint8_t     g_reset_cause;        /*  1 B CSR 0x7C0 reset/fault flags */
static uint8_t     g_psram_dirty;        /*  1 B book/frame staged in PSRAM_FB_NEXT */
static uint8_t     g_sd_sec_per_clus;    /*  1 B FAT32 sectors per cluster (0 if unmounted) */
static uint8_t     g_sd_is_sdhc;         /*  1 B 1 = block-addressed SDHC/SDXC, 0 = byte-addressed */
static uint8_t     g_sd_slow_init;       /*  1 B 1 = <=375 kHz slow init mode, 0 = 24.0 MHz run mode */
static uint8_t     g_btn_raw_prev;       /*  1 B 2-sample debounce previous sample */
static uint8_t     g_btn_stable;         /*  1 B debounced active-LOW button state */
static uint8_t     g_input_flags;        /*  1 B bit0=touch_down,1=fl_drag,2=home_down,3=home_long,4=pwr_down,5=pwr_long,6=lowbat_drawn,7=c5_has_seq */
static uint8_t     g_c5_last_cmd;        /*  1 B last ACKed C5 cmd for sequence deduplication */
static uint8_t     g_c5_last_seq;        /*  1 B last ACKed C5 seq for sequence deduplication */
static bool        g_wifi_sync_active = false; /* 1 B true ONLY during active BOOK_BURST256 / Wi-Fi transfer (R2K8b-M1) */

#define IFLG_TOUCH_DOWN    (1u << 0)
#define IFLG_FL_DRAG       (1u << 1)
#define IFLG_HOME_DOWN     (1u << 2)
#define IFLG_HOME_LONG     (1u << 3)
#define IFLG_PWR_DOWN      (1u << 4)
#define IFLG_PWR_LONG      (1u << 5)
#define IFLG_LOWBAT_DRAWN  (1u << 6)
#define IFLG_C5_HAS_SEQ    (1u << 7)

// -----------------------------------------------------------------------------
// CSR 0x7C0, PSRAM Wait & Glitch-Free BIO Helpers
// -----------------------------------------------------------------------------
static inline uint32_t csr_read_7c0(void) {
  uint32_t v;
  __asm__ volatile("csrr %0, 0x7C0" : "=r"(v));
  return v;
}

static inline void csr_write_7c0(uint32_t v) {
  __asm__ volatile("csrw 0x7C0, %0" :: "r"(v) : "memory");
}

static inline void wdt_pet(void) {
  WDT_CFG = WDT_PROD_CFG | WDT_PET_BIT;
}

static inline void qspi_wait_idle(void) {
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
}

static inline void uo_lo_set(uint32_t m) {
  bio_set(m & 0xFFu);
}

static inline void uo_lo_clr(uint32_t m) {
  bio_clr(BIO_HI_KEEP_MASK | (~m & 0xFFu));
}

/* Switch U_CS_DEMUX (uo_out[5] BIO-9): 0 = EPD, 1 = microSD (preserves BIO-10 TT_UART_RTS_N!) */
static inline void spi_dev_select_epd(void) {
  bio_clr((BIO_HI_KEEP_MASK & ~UO_SPI_DEV_SEL_SD) | 0xFFu);
}

static inline void spi_dev_select_sd(void) {
  bio_set(UO_SPI_DEV_SEL_SD);
}

/* Rev K K6 Hardware Flow Control on uo_out[6] (BIO-10 = TT_UART_RTS_N -> C5_UART0_CTS):
 *   0 = ready to receive 1.000 Mbps UART bytes; 1 = busy staging PSRAM / sleeping! */
static inline void uart_rts_ready_low(void) {
  bio_clr((BIO_HI_KEEP_MASK & ~UO_UART_RTS_N) | 0xFFu);
}

static inline void uart_rts_busy_high(void) {
  bio_set(UO_UART_RTS_N);
}

static inline uint8_t bcd_to_bin(uint8_t b) {
  return (uint8_t)(((b >> 4) * 10u) + (b & 0x0Fu));
}

static inline uint8_t bin_to_bcd(uint8_t v) {
  return (uint8_t)(((uint32_t)(v / 10u) << 4) | (uint32_t)(v % 10u));
}

// -----------------------------------------------------------------------------
// [R84-H1 + R1-H09 + NEW-6 + R1-L13] Self-Warming 128B-Aligned `.text.hot` RAW_SPI Engine (<= 512 B)
//   - SPI_FLG_PREAMBLE80 (0x02): 80-clock (10 x 0xFF) <= 375 kHz SCK preamble with CS2# HIGH!
//   - SPI_FLG_KEEP_CS    (0x04): skip `raw_spi_cs_release` on exit so CS2# stays LOW!
//   - SPI_FLG_SD_NCR     (0x08): scan 0..8 NCR bytes for R1 (bit7 == 0) while CS2# stays LOW!
//   - SPI_FLG_CS_HI_8CLK (0x40): release CS2# HIGH + clock 8 trailing SCK pulses (0xFF)!
// -----------------------------------------------------------------------------
__attribute__((noinline, aligned(128), section(".text.hot")))
static void raw_spi_txn(RawSpiTxn *t) {
  for (uint32_t pass = 0u; pass < 2u; pass++) {
    __asm__ volatile("" : "+r"(pass));
    uint32_t flg  = pass ? (uint32_t)t->flags    : 1u;
    uint32_t slow = pass ? (uint32_t)t->slow_div : 0u;
    uint32_t icfg = QSPI_EPD_IDLE_CFG | (slow ? QSPI_SLOW_DIV : 0u);
    uint32_t sc   = flg & SPI_FLG_SEND_CMD;
    uint32_t nw   = pass ? (uint32_t)t->nwords : 1u;
    uint32_t hh   = pass ? (uint32_t)t->has_h  : 1u;
    uint32_t nb   = pass ? (uint32_t)t->nbytes : 1u;
    uint32_t nr   = pass ? (uint32_t)t->nrx    : 1u;
    uint32_t dm   = t->dc_mask;
    uint32_t hcfg = QSPI_EPD_HOLD_CFG | (slow ? QSPI_SLOW_DIV : 0u);

    if (pass) {
      QSPI_CACHE_CFG = hcfg;
    }
    if (sc && pass) {
      uo_lo_clr(dm);
      (void)raw_spi_xfer8(t->cmd);
      uo_lo_set(dm);
    }

    uint32_t *wp = t->wbuf;
    for (uint32_t i = 0u; i < nw; i++) {
      if (pass) (void)raw_spi_xfer32(wp[i]);
    }

    if (hh && pass) {
      (void)raw_spi_xfer16(t->hval);
    }

    uint8_t *bp = t->bbuf;
    for (uint32_t i = 0u; i < nb; i++) {
      if (pass) (void)raw_spi_xfer8(bp[i]);
    }

    if (pass && (flg & SPI_FLG_SD_NCR)) {
      uint8_t r1 = 0xFFu;
      for (uint32_t i = 0u; i <= 8u; i++) {
        uint8_t b = raw_spi_xfer8(0xFFu);
        if ((b & 0x80u) == 0u) { r1 = b; break; }
      }
      t->r1_out = r1;
      if ((r1 & 0x80u) != 0u) nr = 0u;
    }

    uint8_t *rp = t->rxbuf;
    for (uint32_t i = 0u; i < nr; i++) {
      if (pass) rp[i] = raw_spi_xfer8(0xFFu);
    }

    if (pass && !(flg & SPI_FLG_KEEP_CS)) {
      raw_spi_cs_release(icfg);
    }
  }
}

__attribute__((noinline))
static void sd_spi_cs_high_clocks(uint32_t nclk, uint8_t slow) {
  uint32_t icfg = QSPI_EPD_IDLE_CFG | (slow ? QSPI_SLOW_DIV : 0u);
  raw_spi_cs_release(icfg);
  for (uint32_t clk = 0u; clk < nclk; clk++) {
    QSPI_CACHE_CFG = icfg | QSPI_RAW_EN | QSPI_RAW_CPOL;
    for (uint32_t d = 0u; d < 22u; d++) { __asm__ volatile("" : "+r"(d)); }
    QSPI_CACHE_CFG = icfg | QSPI_RAW_EN;
    for (uint32_t d = 0u; d < 22u; d++) { __asm__ volatile("" : "+r"(d)); }
  }
  QSPI_CACHE_CFG = icfg;
}

/*
 * NEW-6 + R1-L13: Zero-Glitch Continuous-CS2# 512B + 2B CRC-16 SD Sector Reader (`CMD17` & `CMD18+CMD12`):
 *   - cmd_and_flags == 0     : Self-warms all 128B I-cache lines (`87 -> 88 -> 89 -> 90: ret`) while CS2#==1.
 *   - cmd_and_flags == 0x51  : CMD17 single-sector read (CS2# held continuously LOW across 6B cmd -> 0..8 NCR ->
 *                              >=65,536 token polls [>=100 ms @ 24 MHz] -> 8x64B=512B data -> 2B CRC-16!).
 *   - cmd_and_flags == 0x152 : CMD18 multi-block read + CMD12 stop + busy wait (CS2# held continuously LOW
 *                              through CMD12 completion!).
 */
__attribute__((naked, noinline, aligned(128), section(".text.sd_hot")))
static uint32_t sd_spi_sector_txn_hot(uint32_t cmd_and_flags, uint32_t arg_le32) {
  __asm__ volatile(
    "li   a2, 0x00800000\n\t"
    "li   a3, 0x20000000\n\t"
    "li   a4, %[ps_raw]\n\t"
    "mv   t0, a3\n\t"
    "addi t1, a4, 512\n\t"
    "addi t2, a3, 512\n\t"
    "1:\n\t"
    "lw   a5, 0(t0)\n\t"
    "sw   a5, 0(t1)\n\t"
    "addi t0, t0, 4\n\t"
    "addi t1, t1, 4\n\t"
    "bltu t0, t2, 1b\n\t"
    "sw   a1, 0(a3)\n\t"
    "lui  t0, 0x80000\n\t"
    "or   a0, a0, t0\n\t"
    "2:\n\t"
    "lw   t2, 0x20(a2)\n\t"
    "andi t2, t2, 0x400\n\t"
    "bnez t2, 2b\n\t"
    "li   t0, 0x1A0D\n\t"
    "bltz a0, 22f\n\t"
    "sw   t0, 0x20(a2)\n\t"
    "sb   a0, 0x28(a2)\n\t"
    "lw   zero, 0x28(a2)\n\t"
    "lw   a1, 0(a3)\n\t"
    "sw   a1, 0x28(a2)\n\t"
    "lw   zero, 0x28(a2)\n\t"
    "li   t0, 0x01\n\t"
    "sb   t0, 0x28(a2)\n\t"
    "lw   zero, 0x28(a2)\n\t"
    "22:\n\t"
    "li   t0, 9\n\t"
    "li   t1, 0xFF\n\t"
    "li   a5, 0x10000\n\t"
    "3:\n\t"
    "li   t2, 0\n\t"
    "bltz a0, 31f\n\t"
    "sb   t1, 0x28(a2)\n\t"
    "lw   t2, 0x28(a2)\n\t"
    "31:\n\t"
    "andi t2, t2, 0xFF\n\t"
    "beqz t2, 4f\n\t"
    "andi a1, t2, 0x80\n\t"
    "beqz a1, 80f\n\t"
    "addi t0, t0, -1\n\t"
    "bnez t0, 3b\n\t"
    "j    80f\n\t"
    "4:\n\t"
    "li   t0, 65536\n\t"
    "li   a5, 0x20000\n\t"
    "5:\n\t"
    "li   t2, 0xFE\n\t"
    "bltz a0, 51f\n\t"
    "sb   t1, 0x28(a2)\n\t"
    "lw   t2, 0x28(a2)\n\t"
    "51:\n\t"
    "andi t2, t2, 0xFF\n\t"
    "li   a1, 0xFE\n\t"
    "beq  t2, a1, 6f\n\t"
    "bne  t2, t1, 80f\n\t"
    "addi t0, t0, -1\n\t"
    "bnez t0, 5b\n\t"
    "j    80f\n\t"
    "6:\n\t"
    "mv   t0, a3\n\t"
    "addi t2, a3, 512\n\t"
    "li   t1, -1\n\t"
    "7:\n\t"
    "bltz a0, 71f\n\t"
    "sw   t1, 0x28(a2)\n\t"
    "lw   a1, 0x28(a2)\n\t"
    "sw   a1, 0(t0)\n\t"
    "71:\n\t"
    "addi t0, t0, 4\n\t"
    "bltu t0, t2, 7b\n\t"
    "li   a1, 0\n\t"
    "bltz a0, 72f\n\t"
    "sh   t1, 0x28(a2)\n\t"
    "lw   a1, 0x28(a2)\n\t"
    "72:\n\t"
    "andi t0, a1, 0xFF\n\t"
    "slli t0, t0, 8\n\t"
    "srli a1, a1, 8\n\t"
    "andi a1, a1, 0xFF\n\t"
    "or   a5, t0, a1\n\t"
    "79:\n\t"
    "bltz a0, 791f\n\t"
    "andi t0, a0, 0x100\n\t"
    "beqz t0, 80f\n\t"
    "791:\n\t"
    "li   t0, 0x4C\n\t"
    "bltz a0, 794f\n\t"
    "sb   t0, 0x28(a2)\n\t"
    "lw   zero, 0x28(a2)\n\t"
    "sw   zero, 0x28(a2)\n\t"
    "lw   zero, 0x28(a2)\n\t"
    "li   t0, 0xFF61\n\t"
    "sh   t0, 0x28(a2)\n\t"
    "lw   zero, 0x28(a2)\n\t"
    "794:\n\t"
    "li   t0, 9\n\t"
    "li   t1, 0xFF\n\t"
    "8:\n\t"
    "li   t2, 0\n\t"
    "bltz a0, 81f\n\t"
    "sb   t1, 0x28(a2)\n\t"
    "lw   t2, 0x28(a2)\n\t"
    "81:\n\t"
    "andi t2, t2, 0x80\n\t"
    "beqz t2, 9f\n\t"
    "addi t0, t0, -1\n\t"
    "bnez t0, 8b\n\t"
    "li   a5, 0x30000\n\t"
    "j    80f\n\t"
    "9:\n\t"
    "li   t0, 256\n\t"
    "10:\n\t"
    "li   t2, 0xFF\n\t"
    "bltz a0, 101f\n\t"
    "sb   t1, 0x28(a2)\n\t"
    "lw   t2, 0x28(a2)\n\t"
    "101:\n\t"
    "andi t2, t2, 0xFF\n\t"
    "beq  t2, t1, 80f\n\t"
    "addi t0, t0, -1\n\t"
    "bnez t0, 10b\n\t"
    "li   a5, 0x40000\n\t"
    "80:\n\t"
    "li   t0, 0x0A01\n\t"
    "bgez a0, 801f\n\t"
    "slli a0, a0, 1\n\t"
    "srli a0, a0, 1\n\t"
    "j    2b\n\t"
    "801:\n\t"
    "sw   t0, 0x20(a2)\n\t"
    "li   t0, 8\n\t"
    "li   t1, 0x0A15\n\t"
    "li   t2, 0x0A05\n\t"
    "11:\n\t"
    "sw   t1, 0x20(a2)\n\t"
    "sw   t2, 0x20(a2)\n\t"
    "addi t0, t0, -1\n\t"
    "bnez t0, 11b\n\t"
    "li   t0, 0x0A01\n\t"
    "sw   t0, 0x20(a2)\n\t"
    "mv   t0, a3\n\t"
    "mv   t1, a4\n\t"
    "addi t2, a3, 512\n\t"
    "12:\n\t"
    "lw   a0, 0(t0)\n\t"
    "lw   a1, 512(t1)\n\t"
    "sw   a0, 0(t1)\n\t"
    "sw   a1, 0(t0)\n\t"
    "addi t0, t0, 4\n\t"
    "addi t1, t1, 4\n\t"
    "bltu t0, t2, 12b\n\t"
    "13:\n\t"
    "lw   t2, 0x20(a2)\n\t"
    "andi t2, t2, 0x400\n\t"
    "bnez t2, 13b\n\t"
    "mv   a0, a5\n\t"
    "ret\n\t"
    :
    : [ps_raw] "i" (PSRAM_SD_RAW512)
  );
}

// -----------------------------------------------------------------------------
// EPD & microSD RAW_SPI Transaction Builders (D-TCM Bounce Only During CS2#)
// -----------------------------------------------------------------------------
static void epd_cmd0(uint8_t cmd) {
  g_txn.slow_div = 0u;
  g_txn.cmd = cmd; g_txn.flags = SPI_FLG_SEND_CMD; g_txn.nwords = 0u; g_txn.has_h = 0u;
  g_txn.nbytes = 0u; g_txn.nrx = 0u; g_txn.dc_mask = UO_EPD_DC_N;
  raw_spi_txn(&g_txn);
}

static void epd_cmd1(uint8_t cmd, uint8_t d0) {
  g_txn.slow_div = 0u;
  g_tx8[0] = d0;
  g_txn.cmd = cmd; g_txn.flags = SPI_FLG_SEND_CMD; g_txn.nwords = 0u; g_txn.has_h = 0u;
  g_txn.bbuf = g_tx8; g_txn.nbytes = 1u; g_txn.nrx = 0u; g_txn.dc_mask = UO_EPD_DC_N;
  raw_spi_txn(&g_txn);
}

static void epd_cmd_h(uint8_t cmd, uint8_t d0, uint8_t d1) {
  g_txn.slow_div = 0u;
  g_txn.cmd = cmd; g_txn.flags = SPI_FLG_SEND_CMD; g_txn.nwords = 0u;
  g_txn.hval = (uint16_t)((uint16_t)d0 | ((uint16_t)d1 << 8));
  g_txn.has_h = 1u; g_txn.nbytes = 0u; g_txn.nrx = 0u; g_txn.dc_mask = UO_EPD_DC_N;
  raw_spi_txn(&g_txn);
}

static void epd_cmd_w(uint8_t cmd, uint32_t w_le) {
  g_txn.slow_div = 0u;
  g_buf[0] = w_le;
  g_txn.cmd = cmd; g_txn.flags = SPI_FLG_SEND_CMD; g_txn.wbuf = g_buf; g_txn.nwords = 1u;
  g_txn.has_h = 0u; g_txn.nbytes = 0u; g_txn.nrx = 0u; g_txn.dc_mask = UO_EPD_DC_N;
  raw_spi_txn(&g_txn);
}

static void epd_cmd_bytes(uint8_t cmd, const uint8_t *src, uint8_t len) {
  g_txn.slow_div = 0u;
  uint8_t *dst = (uint8_t *)g_buf;
  for (uint32_t i = 0u; i < len; i++) dst[i] = src[i];
  g_txn.cmd = cmd; g_txn.flags = SPI_FLG_SEND_CMD; g_txn.nwords = 0u; g_txn.has_h = 0u;
  g_txn.bbuf = dst; g_txn.nbytes = len; g_txn.nrx = 0u; g_txn.dc_mask = UO_EPD_DC_N;
  raw_spi_txn(&g_txn);
}

static void epd_data_words(uint8_t nwords) {
  g_txn.slow_div = 0u;
  g_txn.flags = 0u; g_txn.wbuf = g_buf; g_txn.nwords = nwords;
  g_txn.has_h = 0u; g_txn.nbytes = 0u; g_txn.nrx = 0u; g_txn.dc_mask = UO_EPD_DC_N;
  raw_spi_txn(&g_txn);
}

static void epd_data_bytes(uint8_t nbytes) {
  g_txn.slow_div = 0u;
  g_txn.flags = 0u; g_txn.nwords = 0u; g_txn.has_h = 0u;
  g_txn.bbuf = (uint8_t *)g_buf; g_txn.nbytes = nbytes; g_txn.nrx = 0u;
  g_txn.dc_mask = UO_EPD_DC_N;
  raw_spi_txn(&g_txn);
}

static void epd_cmd_read(uint8_t cmd, uint8_t *dst, uint8_t nrx) {
  g_txn.slow_div = 0u;
  g_txn.cmd = cmd; g_txn.flags = SPI_FLG_SEND_CMD; g_txn.nwords = 0u; g_txn.has_h = 0u;
  g_txn.nbytes = 0u; g_txn.rxbuf = dst; g_txn.nrx = nrx; g_txn.dc_mask = UO_EPD_DC_N;
  raw_spi_txn(&g_txn);
}

static void sd_spi_preamble80_375khz(void) {
  sd_spi_cs_high_clocks(80u, 1u);
}

/* NEW-6: Explicit CS2# release HIGH + 8 trailing SCK pulses (0xFF) */
static void sd_spi_release_cs_and_8clk(void) {
  sd_spi_cs_high_clocks(8u, g_sd_slow_init);
}

/* NEW-6 + R1-H09: Hold CS2# continuously LOW across 6B SD command + 0..8 NCR poll + R1 + extra
 *                 response bytes, releasing CS2# HIGH + 8 clocks ONLY when transaction completes! */
__attribute__((noinline))
static uint8_t sd_spi_cmd_ncr_r1(uint8_t cmd_idx, uint32_t arg_be, uint8_t crc,
                                 uint8_t *extra_dst, uint8_t extra_len) {
  g_buf[17] = ((arg_be >> 24) & 0xFFu) |
              (((arg_be >> 16) & 0xFFu) << 8) |
              (((arg_be >> 8)  & 0xFFu) << 16) |
              ((arg_be & 0xFFu) << 24);
  g_tx8[0]       = crc;
  g_txn.cmd      = (uint8_t)(0x40u | (cmd_idx & 0x3Fu));
  g_txn.flags    = (uint8_t)(SPI_FLG_SEND_CMD | SPI_FLG_SD_NCR | SPI_FLG_KEEP_CS);
  g_txn.wbuf     = &g_buf[17];
  g_txn.nwords   = 1u;
  g_txn.has_h    = 0u;
  g_txn.bbuf     = g_tx8;
  g_txn.nbytes   = 1u;
  g_txn.rxbuf    = extra_dst;
  g_txn.nrx      = extra_len;
  g_txn.dc_mask  = 0u;
  g_txn.slow_div = g_sd_slow_init;
  g_txn.r1_out   = 0xFFu;
  raw_spi_txn(&g_txn);
  uint8_t r1 = g_txn.r1_out;
  sd_spi_release_cs_and_8clk();
  return r1;
}

/* R1-L13: Hardware Zbkc CLMUL SD Data CRC-16-CCITT (poly 0x1021 MSB-first, init 0x0000, 128 x 32b words) */
__attribute__((noinline))
static uint16_t sd_crc16_ccitt_512(const volatile uint32_t *p32) {
  const uint32_t P16C     = 0x11021u;
  const uint32_t MU16C_32 = 0x11130u;
  uint32_t crc = 0u;
  for (uint32_t i = 0u; i < 128u; i++) {
    uint32_t w  = p32[i];
    uint32_t h0 = ((w & 0xFFu) << 8) | ((w >> 8) & 0xFFu);
    uint32_t q0 = (rv_clmul(crc ^ h0, MU16C_32) >> 16) & 0xFFFFu;
    crc = rv_clmul(q0, P16C) & 0xFFFFu;
    uint32_t h1 = (((w >> 16) & 0xFFu) << 8) | ((w >> 24) & 0xFFu);
    uint32_t q1 = (rv_clmul(crc ^ h1, MU16C_32) >> 16) & 0xFFFFu;
    crc = rv_clmul(q1, P16C) & 0xFFFFu;
  }
  return (uint16_t)crc;
}

// -----------------------------------------------------------------------------
// Compact Open-Drain SW I2C Master (2N7002DW on uo_out[2:3] + ui_in[1])
// -----------------------------------------------------------------------------
static inline void i2c_scl_low(void)  { uo_lo_set(UO_I2C_SCL_DRV); }
static inline void i2c_scl_high(void) { uo_lo_clr(UO_I2C_SCL_DRV); }
static inline void i2c_sda_low(void)  { uo_lo_set(UO_I2C_SDA_DRV); }
static inline void i2c_sda_high(void) { uo_lo_clr(UO_I2C_SDA_DRV); }
static inline uint32_t i2c_sda_in(void) { return (bio_read_ui() >> 1) & 1u; }

__attribute__((noinline, section(".text.i2c")))
static void i2c_dly(uint32_t n) {
  delay_cycles(n);
}

__attribute__((noinline, section(".text.i2c")))
static uint32_t i2c_bit_clk(uint32_t drive_low) {
  if (drive_low) i2c_sda_low();
  else           i2c_sda_high();
  i2c_dly(I2C_HALF_CYC / 2u);
  i2c_scl_high();
  i2c_dly(I2C_HALF_CYC / 2u);
  uint32_t s = i2c_sda_in();
  i2c_dly(I2C_HALF_CYC / 2u);
  i2c_scl_low();
  i2c_dly(I2C_HALF_CYC / 2u);
  return s;
}

__attribute__((noinline, section(".text.i2c")))
static uint32_t i2c_xfer_byte(uint8_t tx, uint32_t is_rd, uint32_t send_ack) {
  uint32_t val = 0u;
  for (uint32_t i = 0u; i < 8u; i++) {
    uint32_t drive_lo = (!is_rd) && ((tx & 0x80u) == 0u);
    tx = (uint8_t)((uint32_t)tx << 1);
    uint32_t b = i2c_bit_clk(drive_lo);
    if (is_rd) val = (val << 1) | b;
  }
  uint32_t ack = i2c_bit_clk(is_rd ? send_ack : 0u);
  if (is_rd) i2c_sda_high();
  return is_rd ? val : ack;
}

__attribute__((noinline, section(".text.i2c")))
static void i2c_start(void) {
  i2c_sda_high(); i2c_scl_high(); i2c_dly(I2C_HALF_CYC);
  i2c_sda_low();  i2c_dly(I2C_HALF_CYC);
  i2c_scl_low();  i2c_dly(I2C_HALF_CYC / 2u);
}

__attribute__((noinline, section(".text.i2c")))
static void i2c_stop(void) {
  i2c_sda_low();  i2c_dly(I2C_HALF_CYC / 2u);
  i2c_scl_high(); i2c_dly(I2C_HALF_CYC);
  i2c_sda_high(); i2c_dly(I2C_HALF_CYC);
}

__attribute__((noinline, section(".text.i2c")))
static int i2c_reg_txn(uint8_t addr7, uint16_t reg, uint32_t is_reg16,
                       const uint8_t *wr_buf, uint8_t *rd_buf,
                       uint32_t len, uint32_t is_wr) {
  i2c_start();
  if (i2c_xfer_byte((uint8_t)(addr7 << 1), 0u, 0u)) { i2c_stop(); return -1; }
  if (is_reg16 && i2c_xfer_byte((uint8_t)(reg >> 8), 0u, 0u)) { i2c_stop(); return -2; }
  if (i2c_xfer_byte((uint8_t)(reg & 0xFFu), 0u, 0u)) { i2c_stop(); return -3; }
  if (is_wr) {
    for (uint32_t i = 0u; i < len; i++) {
      if (i2c_xfer_byte(wr_buf[i], 0u, 0u)) { i2c_stop(); return -4; }
    }
  } else {
    i2c_start();
    if (i2c_xfer_byte((uint8_t)(((uint32_t)addr7 << 1) | 1u), 0u, 0u)) { i2c_stop(); return -5; }
    for (uint32_t i = 0u; i < len; i++) {
      rd_buf[i] = (uint8_t)i2c_xfer_byte(0xFFu, 1u, (i + 1u) < len);
    }
  }
  i2c_stop();
  return 0;
}

static inline int i2c_write_reg8(uint8_t addr7, uint8_t reg, uint8_t val) {
  return i2c_reg_txn(addr7, reg, 0u, &val, (uint8_t *)0, 1u, 1u);
}

static inline int i2c_write_buf8(uint8_t addr7, uint8_t reg, const uint8_t *src, uint32_t len) {
  return i2c_reg_txn(addr7, reg, 0u, src, (uint8_t *)0, len, 1u);
}

static inline int i2c_read_reg8(uint8_t addr7, uint8_t reg, uint8_t *dst, uint32_t len) {
  return i2c_reg_txn(addr7, reg, 0u, (const uint8_t *)0, dst, len, 0u);
}

static inline int i2c_read_reg16(uint8_t addr7, uint16_t reg16, uint8_t *dst, uint32_t len) {
  return i2c_reg_txn(addr7, reg16, 1u, (const uint8_t *)0, dst, len, 0u);
}

static inline int i2c_write_reg16_u8(uint8_t addr7, uint16_t reg16, uint8_t val) {
  return i2c_reg_txn(addr7, reg16, 1u, &val, (uint8_t *)0, 1u, 1u);
}

static int pcal_set_out0(uint8_t val) {
  uint8_t prev = g_pcal_out0;
  uint32_t had_wifi = ((prev & PCAL_P0_WIFI_EN) != 0u);
  uint32_t has_wifi = ((val  & PCAL_P0_WIFI_EN) != 0u);
  if (had_wifi && !has_wifi) {
    /* R1R8-M1 / R2K8-M2: Mask P1_7 (TT_C5_WAKE_N) in INT_MASK1 (0x4B) = 0x80 BEFORE cutting
     * VDD_3V3_WIFI=0V so SN74AXC4T774 A4's 71 kOhm pull-down to 0 V (0.00 uA) never fires INT#! */
    (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_MASK1, PCAL_P1_C5_WAKE_N);
  }
  g_pcal_out0 = val;
  int rc = i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_OUT0, val);
  if (had_wifi && !has_wifi) {
    /* R1R8-M1 / R8-LOW-02: Disable RX8130CE FOUT (FSEL=11 -> 1.5 uA vs 3.5 uA) when WIFI_PWR_EN==0! */
    (void)i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_EXT, RX8130_EXT_FOUT_OFF);
  } else if (!had_wifi && has_wifi) {
    /* Restore RX8130CE 32.768 kHz FOUT (0x00) & unmask P1_7 when turning WIFI_PWR_EN=1! */
    (void)i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_EXT, RX8130_EXT_FOUT_32K);
    uint8_t st_clr = 0u, in_clr = 0u;
    (void)i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_STATUS1, &st_clr, 1u);
    (void)i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_IN1,         &in_clr, 1u);
    (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_MASK1, 0x00u);
  }
  return rc;
}

// -----------------------------------------------------------------------------
// PSRAM Bookmark Slot (64 B Retained Across WFE Deep Sleep w/ Zbkc CLMUL CRC-16)
// -----------------------------------------------------------------------------
static void bookmark_save_psram(void) {
  volatile uint32_t *bm32 = (volatile uint32_t *)(uintptr_t)PSRAM_BOOKMARK_SLOT;
  volatile uint8_t  *bm8  = (volatile uint8_t  *)(uintptr_t)PSRAM_BOOKMARK_SLOT;
  bm32[0] = BOOKMARK_MAGIC;
  bm32[1] = (uint32_t)g_page_idx |
            ((uint32_t)g_fast_streak << 16) |
            ((uint32_t)g_fl_pct << 24);
  bm32[2] = (uint32_t)g_fl_warm_pct |
            ((uint32_t)(uint8_t)g_temp_c << 8) |
            ((uint32_t)g_epd_ctrl << 16) |
            ((uint32_t)g_epd_asleep << 24);
  bm32[3] = g_book_start_lba;
  bm32[4] = g_book_expected_len;
  for (uint32_t w = 5u; w < 15u; w++) bm32[w] = 0u;
  qspi_wait_idle();
  uint16_t crc = tv_crc16_ccitt_clmul((const uint8_t *)bm8, 60u);
  bm32[15] = (uint32_t)crc;
  qspi_wait_idle();
}

static int bookmark_load_psram(void) {
  const volatile uint32_t *bm32 = (const volatile uint32_t *)(uintptr_t)PSRAM_BOOKMARK_SLOT;
  const uint8_t           *bm8  = (const uint8_t           *)(uintptr_t)PSRAM_BOOKMARK_SLOT;
  if (bm32[0] != BOOKMARK_MAGIC) return -1;
  uint16_t stored_crc = (uint16_t)(bm32[15] & 0xFFFFu);
  if (tv_crc16_ccitt_clmul(bm8, 60u) != stored_crc) return -2;

  uint32_t w1 = bm32[1];
  uint32_t w2 = bm32[2];
  g_page_idx      = (uint16_t)(w1 & 0xFFFFu);
  g_fast_streak   = (uint8_t)((w1 >> 16) & 0xFFu);
  g_fl_pct        = (uint8_t)((w1 >> 24) & 0xFFu);
  g_fl_warm_pct   = (uint8_t)(w2 & 0xFFu);
  g_temp_c        = (int8_t)((w2 >> 8) & 0xFFu);
  if (g_fl_pct > 100u) g_fl_pct = 0u;
  if (g_fl_warm_pct > 100u) g_fl_warm_pct = 0u;
  g_book_start_lba    = bm32[3];
  g_book_expected_len = bm32[4];
  return 0;
}

// -----------------------------------------------------------------------------
// R1-H08: Unified Authentic CW2017 80-Byte X4 Pro 4.35V HV-LiPo BATINFO Upload & Soft-Reset
//         (REG_MODE_CONFIG=0x08 [0xF0->0x30->0x00], REG_SOC_ALERT=0x0B [0x80 UFG], 0x10..0x5F)
// -----------------------------------------------------------------------------
static int cw2017_init_hvlipo(void) {
  uint8_t ver = 0u, alert = 0u, mode = 0u, soc = 0u;
  if (i2c_read_reg8(I2C_ADDR_CW2017, CW2017_REG_VERSION,     &ver,   1u) != 0) return -1;
  if (i2c_read_reg8(I2C_ADDR_CW2017, CW2017_REG_SOC_ALERT,   &alert, 1u) != 0) return -2;
  if (i2c_read_reg8(I2C_ADDR_CW2017, CW2017_REG_MODE_CONFIG, &mode,  1u) != 0) return -3;
  if (i2c_read_reg8(I2C_ADDR_CW2017, CW2017_REG_SOC_INT,     &soc,   1u) != 0) return -4;

  /* Verify 80-byte BATINFO (0x10..0x5F) in 10 x 8-byte zero-stack chunks against .rodata */
  uint32_t mismatch = ((alert & CW2017_CONFIG_UPDATE_FLG) == 0u) ? 1u : 0u;
  for (uint32_t blk = 0u; blk < 10u && !mismatch; blk++) {
    uint8_t reg = (uint8_t)(CW2017_REG_BATINFO + blk * 8u);
    if (i2c_read_reg8(I2C_ADDR_CW2017, reg, g_rx8, 8u) != 0) return -5;
    for (uint32_t k = 0u; k < 8u; k++) {
      if (g_rx8[k] != k_cw2017_x4p_batinfo[blk * 8u + k]) {
        mismatch = 1u;
        break;
      }
    }
  }

  uint32_t need_restart = (mode != CW2017_MODE_NORMAL) || !CW2017_VERSION_RUNNING(ver) || (soc > 100u);
  if (mismatch) {
    /* Stream verbatim 80-byte X4 Pro 4.35V HV-LiPo BATINFO directly from XIP Flash .rodata! */
    if (i2c_write_buf8(I2C_ADDR_CW2017, CW2017_REG_BATINFO,
                       k_cw2017_x4p_batinfo, CW2017_BATINFO_LEN) != 0) {
      return -6;
    }
    if (i2c_write_reg8(I2C_ADDR_CW2017, CW2017_REG_SOC_ALERT,
                       (uint8_t)(alert | CW2017_CONFIG_UPDATE_FLG)) != 0) {
      return -7;
    }
    delay_cycles(96000u); /* Settle */
    need_restart = 1u;
  }

  if (need_restart) {
    /* Authentic CW2017 soft-reset sequence: 0xF0 -> 0x30 -> 0x00 on MODE_CONFIG (0x08) */
    if (i2c_write_reg8(I2C_ADDR_CW2017, CW2017_REG_MODE_CONFIG, CW2017_MODE_DEFAULT) != 0) return -8;
    delay_cycles(96000u);
    if (i2c_write_reg8(I2C_ADDR_CW2017, CW2017_REG_MODE_CONFIG, CW2017_MODE_RESTART) != 0) return -9;
    delay_cycles(96000u);
    if (i2c_write_reg8(I2C_ADDR_CW2017, CW2017_REG_MODE_CONFIG, CW2017_MODE_NORMAL)  != 0) return -10;
    delay_cycles(96000u);

    /* Bounded poll until CW2017 reports running VERSION ((ver & 0xFD) == 0x0D) & SOC <= 100% */
    uint32_t ready = 0u;
    for (uint32_t poll = 0u; poll < 32u; poll++) {
      wdt_pet();
      if (i2c_read_reg8(I2C_ADDR_CW2017, CW2017_REG_VERSION, &ver, 1u) == 0 &&
          i2c_read_reg8(I2C_ADDR_CW2017, CW2017_REG_SOC_INT, &soc, 1u) == 0 &&
          CW2017_VERSION_RUNNING(ver) && soc <= 100u) {
        ready = 1u;
        break;
      }
      delay_cycles(96000u);
    }
    if (!ready) return -11;
  }
  return 0;
}

// -----------------------------------------------------------------------------
// Rev K K3: Full 7-Byte Epson RX8130CE B6 (0x32) BCD Calendar, 32.768 kHz FOUT & Alarm
// -----------------------------------------------------------------------------
static int rx8130ce_read_calendar(RtcDateTime *dt) {
  uint8_t flag_reg = 0u;
  if (i2c_read_reg8(I2C_ADDR_RX8130CE, RX8130_REG_FLAG, &flag_reg, 1u) != 0) return -1;
  if (i2c_read_reg8(I2C_ADDR_RX8130CE, RX8130_REG_SEC,  g_rx8,     7u) != 0) return -2;
  dt->vl_fault = (flag_reg & RX8130_FLAG_VLF) ? 1u : 0u;
  dt->sec      = bcd_to_bin(g_rx8[0] & 0x7Fu);
  dt->min      = bcd_to_bin(g_rx8[1] & 0x7Fu);
  dt->hour     = bcd_to_bin(g_rx8[2] & 0x3Fu);
  uint8_t wk1h = g_rx8[3] & 0x7Fu;
  dt->weekday  = (wk1h != 0u) ? (uint8_t)(rv_ctz((uint32_t)wk1h) & 0x07u) : 0u;
  dt->day      = bcd_to_bin(g_rx8[4] & 0x3Fu);
  dt->month    = bcd_to_bin(g_rx8[5] & 0x1Fu);
  dt->year     = (uint16_t)(2000u + (uint16_t)bcd_to_bin(g_rx8[6]));
  return 0;
}

static int rx8130ce_set_calendar(const RtcDateTime *dt) {
  uint8_t yr2 = (uint8_t)((dt->year >= 2000u) ? (dt->year - 2000u) : (dt->year % 100u));
  g_tx8[0] = bin_to_bcd(dt->sec) & 0x7Fu;
  g_tx8[1] = bin_to_bcd(dt->min) & 0x7Fu;
  g_tx8[2] = bin_to_bcd(dt->hour) & 0x3Fu;
  g_tx8[3] = (uint8_t)(1u << (dt->weekday % 7u)); /* 1-hot bit 0..6 */
  g_tx8[4] = bin_to_bcd(dt->day) & 0x3Fu;
  g_tx8[5] = bin_to_bcd(dt->month) & 0x1Fu;
  g_tx8[6] = bin_to_bcd(yr2);
  if (i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_CTRL0, RX8130_CTRL0_STOP) != 0) return -1;
  if (i2c_write_buf8(I2C_ADDR_RX8130CE, RX8130_REG_SEC,   g_tx8, 7u) != 0) return -2;
  if (i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_FLAG,  0x00u) != 0) return -3; /* Clear VLF! */
  return i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_CTRL0, 0x00u);
}

static int rx8130ce_set_minute_alarm(uint8_t alarm_min, uint8_t alarm_hour, uint32_t enable_irq) {
  g_tx8[0] = enable_irq ? (bin_to_bcd((uint8_t)(alarm_min % 60u)) & 0x7Fu) : 0x80u;
  g_tx8[1] = (enable_irq && alarm_hour <= 23u) ? (bin_to_bcd(alarm_hour) & 0x3Fu) : 0x80u;
  g_tx8[2] = 0x80u; /* AE=1 disabled */
  if (i2c_write_buf8(I2C_ADDR_RX8130CE, RX8130_REG_ALM_MIN, g_tx8, 3u) != 0) return -1;
  if (i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_FLAG, 0x00u) != 0) return -2;
  return i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_CTRL0, enable_irq ? RX8130_CTRL0_AIE : 0x00u);
}

#if TTINK_HAS_QADC_ASSIST
static int adc_sample_vbat_mv(uint16_t *vbat_mv_out) {
  ADC_CFG_RES = ADC_CFG_MAKE(/*go=*/1u, /*divSel=*/0u, /*winSel=*/0u, /*pinSel=*/2u);
  while (ADC_CFG_RES & ADC_BUSY_BIT) {}
  uint32_t raw = ADC_CFG_RES;
  if ((raw & ADC_DONE_BIT) == 0u) return -1;
  uint16_t res = (uint16_t)(raw & ADC_RES_MASK);
  int32_t delta = (int32_t)res - 512;
  int32_t vin_mv = 1659 + (int32_t)((delta * 3318 * 472) / (1024 * 470));
  *vbat_mv_out = (vin_mv > 0) ? (uint16_t)(vin_mv * 2) : 0u;
  return 0;
}
#endif

static void sensors_update_battery_and_rtc(void) {
  if (rx8130ce_read_calendar(&g_rtc) == 0 && g_rtc.vl_fault != 0u) {
    /* Recover RX8130CE VLF fault cleanly to deterministic 2026-12-24 08:00:00 default */
    g_rtc.year = 2026u; g_rtc.month = 12u; g_rtc.day = 24u; g_rtc.weekday = 4u;
    g_rtc.hour = 8u;    g_rtc.min   = 0u;  g_rtc.sec = 0u;  g_rtc.vl_fault = 0u;
    (void)rx8130ce_set_calendar(&g_rtc);
  }

  /* Read VCELL (0x02..0x03), SOC (0x04..0x05) & TEMP (0x06) exclusively from CW2017 */
  if (i2c_read_reg8(I2C_ADDR_CW2017, CW2017_REG_VCELL_HI, g_rx8, 5u) == 0) {
    uint16_t raw14 = (uint16_t)(((uint16_t)(g_rx8[0] & 0x3Fu) << 8) | g_rx8[1]);
    g_vbat_mv  = (uint16_t)(((uint32_t)raw14 * 5u + 8u) >> 4);
    g_vbat_soc = (g_rx8[2] <= 100u) ? g_rx8[2] : 100u;
    if (g_rx8[4] != 0u) {
      int32_t tc = -40 + ((int32_t)g_rx8[4] / 2);
      g_temp_c = (int8_t)rv_min(rv_max(tc, -10), 50);
    }
  }
}

// -----------------------------------------------------------------------------
// Gap 2b: Full 3-Controller (SSD1677 / UC8179 / UC8279) 4-Mode E-Reader EPD Engine,
//         M8Slim Atkinson 8-bpp -> 4-Gray Error Diffusion, TSSET & Deep Sleep
//         (Rev K K1+K2: EPD_RST_N driven via PCAL6416A P0_4; uo_out[1] stays 0!)
// -----------------------------------------------------------------------------
static void epd_hw_reset(void) {
  wdt_pet();
  uint32_t qsaved = QSPI_CACHE_CFG;
  qspi_exit_realtime(qsaved & ~QSPI_PREF_DIS);
  (void)pcal_set_out0((uint8_t)(g_pcal_out0 | PCAL_P0_EPD_RST_N));
  delay_cycles(48000u);  /* 1 ms @ 48 MHz */
  (void)pcal_set_out0((uint8_t)(g_pcal_out0 & (uint8_t)~PCAL_P0_EPD_RST_N));
  wdt_pet();
  delay_cycles(240000u); /* 5 ms reset pulse */
  (void)pcal_set_out0((uint8_t)(g_pcal_out0 | PCAL_P0_EPD_RST_N));
  wdt_pet();
  delay_cycles(240000u); /* 5 ms post-reset settle */
  QSPI_CACHE_CFG = (qsaved & ~QSPI_BUSY_BIT);
  qspi_wait_idle();
  wdt_pet();
}

static uint8_t epd_detect_controller_once(void) {
  epd_cmd_read(0x71u, g_rx8, 1u);
  uint8_t flg = g_rx8[0];
  epd_cmd_read(0x70u, g_rx8, 5u);
  uint8_t v0 = g_rx8[0], v1 = g_rx8[1], v2 = g_rx8[2], v3 = g_rx8[3], v4 = g_rx8[4];
  uint32_t non_uni = (v0 != v1) || (v1 != v2) || (v2 != v3) || (v3 != v4);
  if (flg != 0x00u && flg != 0xFFu && (flg & 0x01u) && non_uni) {
    if (v2 == 0x02u || v2 == 0x03u || v2 == 0x41u || v2 == 0x42u ||
        v2 == 0x67u || v2 == 0x68u || v2 == 0x69u) {
      return (uint8_t)EPD_CTRL_UC8279;
    }
    return (uint8_t)EPD_CTRL_UC8179;
  }
  return (uint8_t)EPD_CTRL_SSD1677;
}

static void epd_wait_busy_bounded(uint32_t is_uc_active_low) {
  uint32_t busy_lvl = is_uc_active_low ? 0u : 1u;
  for (uint32_t slice = 0u; slice < 500u; slice++) {
    wdt_pet();
    if ((bio_read_ui() & UI_EPD_BUSY_BIT) != busy_lvl) {
      return;
    }
    wfe_arm_pin_wait_timeout(UI_EPD_BUSY_BIT, 480000u); /* 10 ms slice */
    if ((bio_read_ui() & UI_EPD_BUSY_BIT) == busy_lvl) {
      bio_qwait(is_uc_active_low ? QWAIT_UI_RISE : QWAIT_UI_EDGE);
    }
    WFE_CFG = WFE_CLEAR_CAUSE;
  }
}

/* Clamp ambient temperature to [-10..50 C] and program controller TSSET register */
static void epd_set_temp_c(int8_t temp_c) {
  int32_t clamped = rv_min(rv_max((int32_t)temp_c, -10), 50);
  g_temp_c = (int8_t)clamped;
  if (g_epd_ctrl == EPD_CTRL_SSD1677) {
    epd_cmd1(0x18u, 0x48u);                    /* External/host TS register override */
    epd_cmd_h(0x1Au, (uint8_t)clamped, 0x00u); /* 12-bit signed Celsius [11:4] */
  } else {
    epd_cmd1(0xE0u, 0x02u);                    /* TSFIX active */
    epd_cmd1(0xE5u, (uint8_t)clamped);         /* TSSET signed Celsius */
  }
}

static void ssd1677_set_window_aligned(uint16_t x, uint16_t y, uint16_t w, uint16_t h,
                                       uint16_t *out_x, uint16_t *out_w) {
  if (w == 0u || h == 0u || (uint32_t)x + (uint32_t)w > EPD_WIDTH ||
      (uint32_t)y + (uint32_t)h > EPD_HEIGHT) {
    x = 0u; y = 0u; w = EPD_WIDTH; h = EPD_HEIGHT;
  }
  uint16_t x_al  = (uint16_t)(x & 0xFFF8u);
  uint16_t x_end = (uint16_t)(((x + w - 1u) | 7u));
  if (x_end >= EPD_WIDTH) x_end = EPD_WIDTH - 1u;
  uint16_t w_al  = (uint16_t)(x_end - x_al + 1u);
  uint16_t y_inv = (uint16_t)(EPD_HEIGHT - y - h);
  uint16_t y_hi  = (uint16_t)(y_inv + h - 1u);
  uint16_t y_lo  = y_inv;

  epd_cmd1(0x11u, 0x01u); /* Data entry: X-inc, Y-dec */
  epd_cmd_w(0x44u, (uint32_t)x_al | ((uint32_t)x_end << 16));
  epd_cmd_w(0x45u, (uint32_t)y_hi | ((uint32_t)y_lo << 16));
  epd_cmd_h(0x4Eu, (uint8_t)(x_al & 0xFFu), (uint8_t)(x_al >> 8));
  epd_cmd_h(0x4Fu, (uint8_t)(y_hi & 0xFFu), (uint8_t)(y_hi >> 8));
  *out_x = x_al;
  *out_w = w_al;
}

static void ssd1677_stream_plane_psram(uint8_t cmd, uint32_t psram_fb,
                                       uint16_t x_al, uint16_t y,
                                       uint16_t w_al, uint16_t h) {
  epd_cmd0(cmd);
  if (x_al == 0u && y == 0u && w_al == EPD_WIDTH && h == EPD_HEIGHT) {
    for (uint32_t s = 0u; s < EPD_PAGE_STRIPES; s++) {
      const volatile uint32_t *src =
          (const volatile uint32_t *)(uintptr_t)(psram_fb + s * (EPD_STRIPE_WORDS * 4u));
      for (uint32_t w = 0u; w < EPD_STRIPE_WORDS; w++) g_buf[w] = src[w];
      qspi_wait_idle();
      epd_data_words(EPD_STRIPE_WORDS);
      if ((s & 15u) == 0u) wdt_pet();
    }
    return;
  }

  /* Byte-aligned sub-window streaming directly from PSRAM scanlines */
  uint32_t row_byte_off = (uint32_t)(x_al >> 3);
  uint32_t row_bytes    = (uint32_t)(w_al >> 3);
  uint8_t *dst8         = (uint8_t *)g_buf;
  for (uint32_t r = 0u; r < h; r++) {
    uint32_t row_addr = psram_fb + ((uint32_t)y + r) * EPD_ROW_BYTES + row_byte_off;
    const volatile uint8_t *src8 = (const volatile uint8_t *)(uintptr_t)row_addr;
    uint32_t rem = row_bytes;
    uint32_t pos = 0u;
    while (rem > 0u) {
      uint8_t chunk = (rem > 64u) ? 64u : (uint8_t)rem;
      for (uint32_t i = 0u; i < chunk; i++) dst8[i] = src8[pos + i];
      qspi_wait_idle();
      epd_data_bytes(chunk);
      pos += chunk;
      rem -= chunk;
    }
    if ((r & 31u) == 0u) wdt_pet();
  }
}

static void uc_stream_pad_rows(uint32_t nrows) {
  for (uint32_t w = 0u; w < 25u; w++) {
    if (w < 16u) g_buf[w] = 0xFFFFFFFFu;
  }
  uint32_t total_words = (nrows * EPD_ROW_BYTES) / 4u; /* 120 * 100 / 4 = 3000 words */
  while (total_words > 0u) {
    uint8_t nw = (total_words > 16u) ? 16u : (uint8_t)total_words;
    for (uint32_t i = 0u; i < nw; i++) g_buf[i] = 0xFFFFFFFFu;
    epd_data_words(nw);
    total_words -= nw;
  }
}

static void uc_stream_plane_psram(uint8_t ctrl, uint8_t cmd, uint32_t psram_fb,
                                  uint32_t invert_bits, uint32_t white_only) {
  epd_cmd0(cmd);
  if (white_only) {
    uc_stream_pad_rows(EPD_UC_GATE_ROWS);
    return;
  }

  uint32_t xor_mask = invert_bits ? 0xFFFFFFFFu : 0x00000000u;
  if (ctrl == EPD_CTRL_UC8279) {
    /* UC8279: +120 leading 0xFF gate-offset rows, then 480 forward rows y=0..479 */
    uc_stream_pad_rows(EPD_UC_PAD_ROWS);
    for (uint32_t y = 0u; y < EPD_HEIGHT; y++) {
      const volatile uint32_t *row =
          (const volatile uint32_t *)(uintptr_t)(psram_fb + y * EPD_ROW_BYTES);
      for (uint32_t w = 0u; w < 16u; w++) g_buf[w] = row[w] ^ xor_mask;
      qspi_wait_idle();
      epd_data_words(16u);
      for (uint32_t w = 0u; w < 9u; w++) g_buf[w] = row[16u + w] ^ xor_mask;
      qspi_wait_idle();
      epd_data_words(9u);
      if ((y & 31u) == 0u) wdt_pet();
    }
  } else {
    /* UC8179: 480 visible rows bottom-up y=479..0, then 120 trailing 0xFF pad rows */
    for (uint32_t rev = 0u; rev < EPD_HEIGHT; rev++) {
      uint32_t y = (EPD_HEIGHT - 1u) - rev;
      const volatile uint32_t *row =
          (const volatile uint32_t *)(uintptr_t)(psram_fb + y * EPD_ROW_BYTES);
      for (uint32_t w = 0u; w < 16u; w++) g_buf[w] = row[w] ^ xor_mask;
      qspi_wait_idle();
      epd_data_words(16u);
      for (uint32_t w = 0u; w < 9u; w++) g_buf[w] = row[16u + w] ^ xor_mask;
      qspi_wait_idle();
      epd_data_words(9u);
      if ((rev & 31u) == 0u) wdt_pet();
    }
    uc_stream_pad_rows(EPD_UC_PAD_ROWS);
  }
}

static void uc_send_ptl_window(uint8_t ctrl, uint16_t x, uint16_t y, uint16_t w, uint16_t h) {
  if (w == 0u || h == 0u || (uint32_t)x + (uint32_t)w > EPD_WIDTH ||
      (uint32_t)y + (uint32_t)h > EPD_HEIGHT) {
    x = 0u; y = 0u; w = EPD_WIDTH; h = EPD_HEIGHT;
  }
  uint16_t xs = (uint16_t)(x & 0xFFF8u);
  uint16_t xe = (uint16_t)(((x + w - 1u) | 7u));
  if (xe >= EPD_WIDTH) xe = EPD_WIDTH - 1u;
  /* R1-M12: UC8179 streams visible rows bottom-up (y=479..0 then 120 pad rows), so flip PTL Y!
   *         UC8279 streams +120 leading pad rows then top-down (y=0..479), so add +120 offset! */
  uint16_t ys = (ctrl == EPD_CTRL_UC8279)
                    ? (uint16_t)(y + EPD_UC_PAD_ROWS)
                    : (uint16_t)(EPD_HEIGHT - (y + h));
  uint16_t ye = (uint16_t)(ys + h - 1u);

  uint8_t *p = (uint8_t *)g_buf;
  p[0] = (uint8_t)(xs >> 8); p[1] = (uint8_t)(xs & 0xFFu);
  p[2] = (uint8_t)(xe >> 8); p[3] = (uint8_t)(xe & 0xFFu);
  p[4] = (uint8_t)(ys >> 8); p[5] = (uint8_t)(ys & 0xFFu);
  p[6] = (uint8_t)(ye >> 8); p[7] = (uint8_t)(ye & 0xFFu);
  p[8] = 0x01u;
  g_txn.slow_div = 0u;
  g_txn.cmd = 0x90u; g_txn.flags = SPI_FLG_SEND_CMD; g_txn.nwords = 0u; g_txn.has_h = 0u;
  g_txn.bbuf = p; g_txn.nbytes = 9u; g_txn.nrx = 0u; g_txn.dc_mask = UO_EPD_DC_N;
  raw_spi_txn(&g_txn);
}

static void uc_load_compact_lut5(const uint8_t hdr5[5][6], uint8_t total_len) {
  uint8_t *dst = (uint8_t *)g_buf;
  for (uint8_t r = 0u; r < 5u; r++) {
    for (uint32_t i = 0u; i < 6u; i++) dst[i] = hdr5[r][i];
    for (uint32_t i = 6u; i < total_len; i++) dst[i] = 0x00u;
    g_txn.cmd = (uint8_t)(0x20u + r);
    g_txn.flags = SPI_FLG_SEND_CMD; g_txn.nwords = 0u; g_txn.has_h = 0u;
    g_txn.bbuf = dst; g_txn.nbytes = total_len; g_txn.nrx = 0u; g_txn.dc_mask = UO_EPD_DC_N;
    raw_spi_txn(&g_txn);
  }
}

static void psram_sync_curr_from_next(void) {
  volatile uint32_t       *dst = (volatile uint32_t       *)(uintptr_t)PSRAM_FB_CURR;
  const volatile uint32_t *src = (const volatile uint32_t *)(uintptr_t)PSRAM_FB_NEXT;
  for (uint32_t w = 0u; w < (EPD_PLANE_BYTES / 4u); w++) {
    dst[w] = src[w];
    if ((w & 255u) == 0u) wdt_pet();
  }
  qspi_wait_idle();
}

static void epd_init_detected_panel_awake(uint8_t ctrl) {
  epd_hw_reset();
  if (ctrl == EPD_CTRL_SSD1677) {
    static const uint8_t k_btst[5] = { 0xAEu, 0xC7u, 0xC3u, 0xC0u, 0x80u };
    static const uint8_t k_drv[3]  = { 0xDFu, 0x01u, 0x02u };
    epd_cmd0(0x12u); /* SWRESET */
    epd_wait_busy_bounded(0u);
    epd_cmd1(0x18u, 0x80u);
    epd_cmd_bytes(0x0Cu, k_btst, 5u);
    epd_cmd_bytes(0x01u, k_drv, 3u);
    epd_cmd1(0x3Cu, 0xC0u);
  } else if (ctrl == EPD_CTRL_UC8179) {
    epd_cmd_h(0x00u, 0x1Fu, 0x48u);
    epd_cmd_w(0x61u, 0x58022003u); /* 800x600 TRES */
    epd_cmd_w(0x65u, 0x00000000u); /* GSST */
    epd_cmd_h(0x50u, 0x29u, 0x07u);
  } else {
    epd_cmd_h(0x00u, 0x37u, 0x48u);
    epd_cmd_w(0x61u, 0x58022003u); /* 800x600 TRES */
    epd_cmd_w(0x65u, 0x00000000u); /* GSST */
    epd_cmd1(0x50u, 0x97u);        /* 1-byte CDI */
  }
  g_epd_asleep = 0u;
}

static void epd_enter_deep_sleep(void) {
  if (g_epd_asleep) return;
  spi_dev_select_epd();
  uint32_t qsaved = qspi_enter_realtime();
  qspi_wait_idle();

  if (g_epd_ctrl == EPD_CTRL_SSD1677) {
    /* R1-L15: Analog power-off + clock disable (0x22=0x03 + 0x20) BEFORE SSD1677 Deep Sleep 0x10=0x03! */
    epd_cmd1(0x22u, 0x03u);
    epd_cmd0(0x20u);
    epd_wait_busy_bounded(0u);
    epd_cmd1(0x10u, 0x03u); /* SSD1677 Deep Sleep Mode 2 */
  } else {
    epd_cmd0(0x02u);        /* POF */
    epd_wait_busy_bounded(1u);
    epd_cmd1(0x07u, 0xA5u); /* UC8179 / UC8279 DSLP */
  }
  g_epd_asleep = 1u;
  qspi_exit_realtime(qsaved);
}

static void epd_init_detected_panel(uint8_t ctrl) {
  spi_dev_select_epd();
  uint32_t qsaved = qspi_enter_realtime();
  qspi_wait_idle();
  epd_init_detected_panel_awake(ctrl);
  qspi_exit_realtime(qsaved);
  epd_enter_deep_sleep();
}

/*
 * Hardware M8Slim 8-cycle `mul` / shift Strip-Streaming Atkinson 8-bpp -> 4-Gray Ditherer:
 *   Dithers `nrows` (`48`-row strip in `PSRAM_GRAY8_STAGE`, `0x0043_0000..0x0043_95FF < 0x0044_0000`!)
 *   starting at `y_start`, preserving the 3 rotating scanline error buffers (`PSRAM_ATKINSON_ERR0..2`)
 *   seamlessly across strip boundaries (`y = 0..479`), and writes LSB (`PSRAM_FB_NEXT`) &
 *   MSB (`PSRAM_FB_GRAY_MSB`) planes!
 */
static void epd_dither_atkinson_strip_to_psram(uint32_t src_gray8_psram,
                                               uint32_t y_start,
                                               uint32_t nrows,
                                               uint16_t contrast_q8) {
  const uint32_t err_bases[3] = {
      PSRAM_ATKINSON_ERR0, PSRAM_ATKINSON_ERR1, PSRAM_ATKINSON_ERR2
  };
  if (y_start == 0u) {
    for (uint32_t r = 0u; r < 3u; r++) {
      volatile uint32_t *eb = (volatile uint32_t *)(uintptr_t)err_bases[r];
      for (uint32_t w = 0u; w < 402u; w++) eb[w] = 0u;
    }
  }

  for (uint32_t row_i = 0u; row_i < nrows; row_i++) {
    uint32_t y = y_start + row_i;
    if (y >= EPD_HEIGHT) break;
    wdt_pet();
    volatile int16_t *e0 = (volatile int16_t *)(uintptr_t)err_bases[y % 3u];
    volatile int16_t *e1 = (volatile int16_t *)(uintptr_t)err_bases[(y + 1u) % 3u];
    volatile int16_t *e2 = (volatile int16_t *)(uintptr_t)err_bases[(y + 2u) % 3u];

    /* Zero y+2 error row ahead of diffusion */
    volatile uint32_t *e2_w = (volatile uint32_t *)(uintptr_t)err_bases[(y + 2u) % 3u];
    for (uint32_t w = 0u; w < 402u; w++) e2_w[w] = 0u;

    const volatile uint8_t *src_row =
        (const volatile uint8_t *)(uintptr_t)(src_gray8_psram + row_i * EPD_WIDTH);
    volatile uint8_t *lsb_row =
        (volatile uint8_t *)(uintptr_t)(PSRAM_FB_NEXT + y * EPD_ROW_BYTES);
    volatile uint8_t *msb_row =
        (volatile uint8_t *)(uintptr_t)(PSRAM_FB_GRAY_MSB + y * EPD_ROW_BYTES);

    for (uint32_t bx = 0u; bx < EPD_ROW_BYTES; bx++) {
      uint8_t pack_lsb = 0u;
      uint8_t pack_msb = 0u;
      for (uint32_t bit = 0u; bit < 8u; bit++) {
        uint32_t x  = (bx << 3) + bit;
        uint32_t ex = x + 2u; /* +2 sentinel margin avoids left/right bounds branches */

        int32_t px_raw = (int32_t)src_row[x];
        int32_t scaled = 128 + (((px_raw - 128) * (int32_t)contrast_q8) >> 8);
        int32_t val    = rv_min(rv_max(scaled + (int32_t)e0[ex], 0), 255);

        uint32_t q2    = (uint32_t)((val * 3 + 128) >> 8);
        int32_t  recon = (int32_t)(q2 * 85u);
        int32_t  diff  = val - recon;
        int16_t  e8    = (int16_t)((diff >= 0) ? (diff >> 3) : -((-diff) >> 3));

        if (e8 != 0) {
          e0[ex + 1u] = (int16_t)(e0[ex + 1u] + e8);
          e0[ex + 2u] = (int16_t)(e0[ex + 2u] + e8);
          e1[ex - 1u] = (int16_t)(e1[ex - 1u] + e8);
          e1[ex]      = (int16_t)(e1[ex]      + e8);
          e1[ex + 1u] = (int16_t)(e1[ex + 1u] + e8);
          e2[ex]      = (int16_t)(e2[ex]      + e8);
        }

        uint8_t mask = (uint8_t)(0x80u >> bit);
        if (q2 & 1u) pack_lsb |= mask;
        if (q2 & 2u) pack_msb |= mask;
      }
      lsb_row[bx] = pack_lsb;
      msb_row[bx] = pack_msb;
    }
  }
  qspi_wait_idle();
}

/* Complete 4-mode e-reader refresh engine across SSD1677, UC8179 & UC8279 */
static void epd_refresh_mode(uint8_t mode, uint16_t x, uint16_t y, uint16_t w, uint16_t h) {
  int32_t dt = (int32_t)g_temp_c - (int32_t)g_last_refresh_temp;
  if (dt < 0) dt = -dt;

  /* Automatic ghosting & thermal drift guard: upgrade FAST -> HALF every 8 fast turns or |dT| >= 5 C */
  if (mode == EPD_MODE_FAST &&
      (g_fast_streak >= EPD_FAST_MAX_STREAK || dt >= EPD_TEMP_DELTA_MAX_C)) {
    mode = EPD_MODE_HALF;
  }

  spi_dev_select_epd();
  uint32_t qsaved = qspi_enter_realtime();
  qspi_wait_idle();

  if (g_epd_asleep) {
    epd_init_detected_panel_awake(g_epd_ctrl);
  }
  epd_set_temp_c(g_temp_c);

  if (g_epd_ctrl == EPD_CTRL_SSD1677) {
    /* R1-M11: epd_set_temp_c() wrote external TSSET (0x18=0x48, 0x1A=temp_c), so omit bit 0x20
     *         (internal temp reload) in 0x22 master activation (0xD7 full / 0xDF half / 0xDC fast / 0xC7 gray4)! */
    uint16_t xa = 0u, wa = EPD_WIDTH;
    if (mode == EPD_MODE_FAST) {
      ssd1677_set_window_aligned(x, y, w, h, &xa, &wa);
      uint16_t ha = (w == 0u || h == 0u) ? EPD_HEIGHT : h;
      uint16_t ya = (w == 0u || h == 0u) ? 0u : y;
      epd_cmd1(0x3Cu, 0xC0u);
      epd_cmd1(0x21u, 0x00u);
      ssd1677_stream_plane_psram(0x24u, PSRAM_FB_NEXT, xa, ya, wa, ha);
      ssd1677_stream_plane_psram(0x26u, PSRAM_FB_CURR, xa, ya, wa, ha);
      epd_cmd1(0x22u, 0xDCu);
      epd_cmd0(0x20u);
      epd_wait_busy_bounded(0u);
    } else if (mode == EPD_MODE_HALF) {
      ssd1677_set_window_aligned(0u, 0u, EPD_WIDTH, EPD_HEIGHT, &xa, &wa);
      epd_set_temp_c((int8_t)rv_min((int32_t)g_temp_c + 24, 50)); /* Mode-2 anti-ghost scrub bank */
      epd_cmd1(0x3Cu, 0xC0u);
      epd_cmd1(0x21u, 0x00u);
      ssd1677_stream_plane_psram(0x24u, PSRAM_FB_NEXT, 0u, 0u, EPD_WIDTH, EPD_HEIGHT);
      ssd1677_stream_plane_psram(0x26u, PSRAM_FB_CURR, 0u, 0u, EPD_WIDTH, EPD_HEIGHT);
      epd_cmd1(0x22u, 0xDFu);
      epd_cmd0(0x20u);
      epd_wait_busy_bounded(0u);
      epd_set_temp_c(g_temp_c);
    } else if (mode == EPD_MODE_GRAY4) {
      static const uint8_t k_vsh[3] = { 0x41u, 0xA8u, 0x32u };
      ssd1677_set_window_aligned(0u, 0u, EPD_WIDTH, EPD_HEIGHT, &xa, &wa);
      /* Stream 105B grayscale LUT in two D-TCM-safe chunks (cmd+64B, then 41B data) */
      uint8_t *dst = (uint8_t *)g_buf;
      for (uint32_t i = 0u; i < 64u; i++) dst[i] = k_ssd1677_gray_lut[i];
      epd_cmd_bytes(0x32u, dst, 64u);
      for (uint32_t i = 0u; i < 41u; i++) dst[i] = k_ssd1677_gray_lut[64u + i];
      epd_data_bytes(41u);
      epd_cmd1(0x03u, 0x17u);
      epd_cmd_bytes(0x04u, k_vsh, 3u);
      epd_cmd1(0x2Cu, 0x30u);
      epd_cmd1(0x3Cu, 0xC0u);
      epd_cmd1(0x21u, 0x00u);
      ssd1677_stream_plane_psram(0x24u, PSRAM_FB_NEXT,     0u, 0u, EPD_WIDTH, EPD_HEIGHT);
      ssd1677_stream_plane_psram(0x26u, PSRAM_FB_GRAY_MSB, 0u, 0u, EPD_WIDTH, EPD_HEIGHT);
      epd_cmd1(0x22u, 0xC7u);
      epd_cmd0(0x20u);
      epd_wait_busy_bounded(0u);
    } else {
      /* EPD_MODE_FULL */
      ssd1677_set_window_aligned(0u, 0u, EPD_WIDTH, EPD_HEIGHT, &xa, &wa);
      epd_cmd1(0x3Cu, 0xC0u);
      epd_cmd1(0x21u, 0x40u);
      ssd1677_stream_plane_psram(0x24u, PSRAM_FB_NEXT, 0u, 0u, EPD_WIDTH, EPD_HEIGHT);
      ssd1677_stream_plane_psram(0x26u, PSRAM_FB_NEXT, 0u, 0u, EPD_WIDTH, EPD_HEIGHT);
      epd_cmd1(0x22u, 0xD7u);
      epd_cmd0(0x20u);
      epd_wait_busy_bounded(0u);
    }
  } else {
    /* UC8179 (bottom-up PTL Y-flip [R1-M12]) & UC8279 (+120 gate offset, mandatory post-PON PSR!) */
    uint32_t is_8279  = (g_epd_ctrl == EPD_CTRL_UC8279) ? 1u : 0u;
    uint8_t  lut_len  = is_8279 ? 49u : 42u;

    if (mode == EPD_MODE_FAST) {
      uc_stream_plane_psram(g_epd_ctrl, 0x10u, PSRAM_FB_CURR, 0u, 0u);
      uc_stream_plane_psram(g_epd_ctrl, 0x13u, PSRAM_FB_NEXT, 0u, 0u);
      if (is_8279) {
        epd_cmd1(0x50u, 0xD7u);
        epd_cmd0(0x04u);
        epd_wait_busy_bounded(1u);
        epd_cmd_h(0x00u, 0x17u, 0x48u); /* Mandatory post-PON PSR */
      } else {
        epd_cmd_h(0x50u, 0x29u, 0x07u);
        epd_cmd1(0xE0u, 0x02u);
        epd_cmd1(0xE5u, 0x5Au);
        epd_cmd_h(0x00u, 0x1Fu, 0x48u);
        epd_cmd0(0x04u);
        epd_wait_busy_bounded(1u);
      }
      epd_cmd0(0x91u); /* PTIN */
      uc_send_ptl_window(g_epd_ctrl, x, y, w, h);
      epd_cmd0(0x12u); /* DRF */
      epd_wait_busy_bounded(1u);
      epd_cmd0(0x92u); /* PTOUT */
      uc_stream_plane_psram(g_epd_ctrl, 0x10u, PSRAM_FB_NEXT, 0u, 0u);
    } else if (mode == EPD_MODE_HALF) {
      uc_load_compact_lut5(k_uc_half_scrub_hdr, lut_len);
      uc_stream_plane_psram(g_epd_ctrl, 0x10u, PSRAM_FB_CURR, 0u, 0u);
      uc_stream_plane_psram(g_epd_ctrl, 0x13u, PSRAM_FB_NEXT, 0u, 0u);
      if (is_8279) {
        epd_cmd0(0x11u);
        epd_cmd1(0x50u, 0x97u);
        epd_cmd0(0x04u);
        epd_wait_busy_bounded(1u);
        epd_cmd_h(0x00u, 0x37u, 0x48u);
      } else {
        epd_cmd_h(0x00u, 0x3Fu, 0x48u);
        epd_cmd_h(0x50u, 0x29u, 0x07u);
        epd_cmd0(0x04u);
        epd_wait_busy_bounded(1u);
      }
      epd_cmd0(0x12u);
      epd_wait_busy_bounded(1u);
      uc_stream_plane_psram(g_epd_ctrl, 0x10u, PSRAM_FB_NEXT, 0u, 0u);
      epd_cmd0(0x02u);
      epd_wait_busy_bounded(1u);
    } else if (mode == EPD_MODE_GRAY4) {
      uc_load_compact_lut5(is_8279 ? k_uc8279_gray_hdr : k_uc8179_gray_hdr, lut_len);
      uc_stream_plane_psram(g_epd_ctrl, 0x10u, PSRAM_FB_NEXT,     is_8279, 0u);
      if (is_8279) epd_cmd0(0x11u);
      uc_stream_plane_psram(g_epd_ctrl, 0x13u, PSRAM_FB_GRAY_MSB, is_8279, 0u);
      if (is_8279) {
        epd_cmd0(0x11u);
        epd_cmd1(0x50u, 0x97u);
        epd_cmd0(0x04u);
        epd_wait_busy_bounded(1u);
        epd_cmd_h(0x00u, 0x37u, 0x48u);
      } else {
        epd_cmd_h(0x00u, 0x3Fu, 0x48u);
        epd_cmd_h(0x50u, 0x29u, 0x07u);
        epd_cmd0(0x04u);
        epd_wait_busy_bounded(1u);
      }
      epd_cmd0(0x91u);
      uc_send_ptl_window(g_epd_ctrl, 0u, 0u, EPD_WIDTH, EPD_HEIGHT);
      epd_cmd0(0x12u);
      epd_wait_busy_bounded(1u);
      epd_cmd0(0x92u);
      epd_cmd0(0x02u);
      epd_wait_busy_bounded(1u);
    } else {
      /* EPD_MODE_FULL */
      uc_stream_plane_psram(g_epd_ctrl, 0x13u, PSRAM_FB_NEXT, 0u, 0u);
      uc_stream_plane_psram(g_epd_ctrl, 0x10u, PSRAM_FB_NEXT, 0u, 1u);
      if (is_8279) {
        epd_cmd0(0x11u);
        epd_cmd1(0x50u, 0x97u);
        epd_cmd0(0x04u);
        epd_wait_busy_bounded(1u);
        epd_cmd_h(0x00u, 0x17u, 0x48u);
      } else {
        epd_cmd_h(0x50u, 0x29u, 0x07u);
        epd_cmd_h(0x00u, 0x1Fu, 0x48u);
        epd_cmd0(0x04u);
        epd_wait_busy_bounded(1u);
      }
      epd_cmd0(0x12u);
      epd_wait_busy_bounded(1u);
      uc_stream_plane_psram(g_epd_ctrl, 0x10u, PSRAM_FB_NEXT, 0u, 0u);
      epd_cmd0(0x02u);
      epd_wait_busy_bounded(1u);
    }
  }
  qspi_exit_realtime(qsaved);

  /* Keep PSRAM_FB_CURR strictly synchronized with panel DTM1 / 0x26 & update streak */
  if (mode == EPD_MODE_FAST) {
    g_fast_streak++;
  } else {
    g_fast_streak       = 0u;
    g_last_refresh_temp = g_temp_c;
  }
  if (mode != EPD_MODE_GRAY4) {
    psram_sync_curr_from_next();
  }
}

/* Draw crisp 1-bpp low-battery warning icon centered in PSRAM_FB_NEXT (< 3100 mV guard) */
static void epd_render_low_battery_icon_psram(uint32_t psram_fb) {
  volatile uint32_t *fb32 = (volatile uint32_t *)(uintptr_t)psram_fb;
  for (uint32_t w = 0u; w < (EPD_PLANE_BYTES / 4u); w++) fb32[w] = 0xFFFFFFFFu;
  volatile uint8_t *fb8 = (volatile uint8_t *)(uintptr_t)psram_fb;
  /* 160x80 px battery outline at (x=320..479, y=200..279) + positive nub + low bar */
  for (uint32_t y = 200u; y < 280u; y++) {
    uint32_t row = y * EPD_ROW_BYTES;
    if (y < 204u || y >= 276u) {
      for (uint32_t bx = 40u; bx < 60u; bx++) fb8[row + bx] = 0x00u;
    } else {
      fb8[row + 40u] = 0x0Fu;
      fb8[row + 59u] = 0xF0u;
      if (y >= 216u && y < 264u) {
        fb8[row + 41u] = 0x00u; /* Remaining critical reserve bar */
      }
      if (y >= 224u && y < 256u) {
        fb8[row + 60u] = 0x0Fu; /* Battery + terminal cap */
      }
    }
  }
  qspi_wait_idle();
}

// -----------------------------------------------------------------------------
// R1-H09 & R1-M18: Spec-Compliant Slow-Clock (<= 375 kHz) 80-Clock CS-High SD Init
//                  + Multi-Cluster Brent-Guarded FAT32 Page & Gray8 Strip Loader
// -----------------------------------------------------------------------------
static int sd_spi_power_on_and_init(void) {
  uint8_t in_stat = 0xFFu;
  if (i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_IN1, &in_stat, 1u) != 0) return -1;
  if ((in_stat & PCAL_P1_SD_CD_N) == 0u) return -2; /* No microSD card inserted (Hirose DM3NW NC switch closed = 0) */

  /* Unmount cached FAT32 metadata whenever re-initializing card */
  g_sd_sec_per_clus = 0u;
  g_sd_slow_init    = 1u;

  if (pcal_set_out0((uint8_t)(g_pcal_out0 | PCAL_P0_SD_EN)) != 0) {
    g_sd_slow_init = 0u;
    return -3;
  }
  delay_cycles(48000u); /* 1 ms SD rail settle */

  uint32_t qsaved = qspi_enter_realtime();
  qspi_wait_idle();
  spi_dev_select_sd();
  delay_cycles(16u);

  /* 1. R1-H09: Clock 80 dummy SCK cycles (10 x 0xFF, >= 74 spec) at <= 375 kHz with CS# HIGH! */
  wdt_pet();
  sd_spi_preamble80_375khz();
  wdt_pet();

  /* 2. CMD0 (GO_IDLE_STATE): scan 0..8 NCR bytes -> strictly require R1 == 0x01! */
  int rc = 0;
  uint8_t r7[4] = {0u, 0u, 0u, 0u};
  uint8_t r1 = sd_spi_cmd_ncr_r1(0u, 0u, 0x95u, r7, 0u);
  wdt_pet();
  if (r1 != 0x01u) {
    rc = -4;
  }

  /* 3. CMD8 (SEND_IF_COND 0x000001AA) -> require R1 == 0x01 and 0x01AA check-pattern echo */
  if (rc == 0) {
    r1 = sd_spi_cmd_ncr_r1(8u, 0x000001AAu, 0x87u, r7, 4u);
    wdt_pet();
    if (r1 != 0x01u || (r7[2] & 0x0Fu) != 0x01u || r7[3] != 0xAAu) {
      rc = -5;
    }
  }

  /* 4. Real CMD55 + ACMD41(0x40000000) loop up to 1000 ms (48,000,000 cyc) — FAIL CLOSED on timeout! */
  if (rc == 0) {
    uint32_t t0    = bio_cycle();
    uint32_t ready = 0u;
    for (;;) {
      wdt_pet();
      uint8_t r1_55 = sd_spi_cmd_ncr_r1(55u, 0u, 0x65u, r7, 0u);
      if (r1_55 <= 0x01u) {
        uint8_t r1_41 = sd_spi_cmd_ncr_r1(41u, 0x40000000u, 0x77u, r7, 0u);
        if (r1_41 == 0x00u) {
          ready = 1u;
          break;
        }
        if (r1_41 != 0x01u) {
          rc = -6;
          break;
        }
      } else {
        rc = -6;
        break;
      }
      if ((uint32_t)(bio_cycle() - t0) >= SD_ACMD41_TIMEOUT_CYC) {
        rc = -7; /* Fail closed — NEVER treat ACMD41 timeout as success! */
        break;
      }
      delay_cycles(4800u);
    }
    if (!ready && rc == 0) {
      rc = -7;
    }
  }

  /* 5. CMD58 (READ_OCR): verify power-up bit31 == 1, capture CCS bit30, then switch to 24.0 MHz! */
  if (rc == 0) {
    wdt_pet();
    r1 = sd_spi_cmd_ncr_r1(58u, 0u, 0xFDu, r7, 4u);
    wdt_pet();
    if (r1 != 0x00u || (r7[0] & 0x80u) == 0u) {
      rc = -8;
    } else {
      g_sd_is_sdhc   = (r7[0] & 0x40u) ? 1u : 0u;
      g_sd_slow_init = 0u; /* Switch RAW_SPI divider to full 24.0 MHz ONLY after CMD58 passes! */
    }
  }

  qspi_exit_realtime(qsaved);
  if (rc != 0) {
    g_sd_slow_init = 0u;
    spi_dev_select_epd();
    (void)pcal_set_out0((uint8_t)(g_pcal_out0 & (uint8_t)~PCAL_P0_SD_EN));
  }
  return rc;
}

static void sd_spi_power_off(void) {
  g_sd_slow_init    = 0u;
  g_sd_sec_per_clus = 0u;
  spi_dev_select_epd();
  (void)pcal_set_out0((uint8_t)(g_pcal_out0 & (uint8_t)~PCAL_P0_SD_EN));
}

static uint32_t sd_lba_arg_le32(uint32_t lba) {
  uint32_t arg_be = g_sd_is_sdhc ? lba : (lba << 9);
  return ((arg_be >> 24) & 0xFFu) |
         (((arg_be >> 16) & 0xFFu) << 8) |
         (((arg_be >> 8)  & 0xFFu) << 16) |
         ((arg_be & 0xFFu) << 24);
}

/* NEW-6 + R1-L13: Continuous-CS2# 512B sector reader (`CMD17` or `CMD18+CMD12`) with >=100 ms token wait & CRC-16! */
__attribute__((noinline))
static int sd_exec_sector512_psram(uint32_t cmd_and_flags, uint32_t lba,
                                   uint32_t psram_dst, uint32_t max_bytes) {
  wdt_pet();
  uint32_t qsaved = qspi_enter_realtime();
  qspi_wait_idle();
  spi_dev_select_sd();

  uint32_t arg_le = sd_lba_arg_le32(lba);
  uint32_t res = sd_spi_sector_txn_hot(cmd_and_flags, arg_le);

  spi_dev_select_epd();
  qspi_exit_realtime(qsaved);

  if ((res >> 16) != 0u) {
    return -1;
  }
  const volatile uint8_t  *raw8  = (const volatile uint8_t  *)(uintptr_t)PSRAM_SD_RAW512;
  const volatile uint32_t *raw32 = (const volatile uint32_t *)(uintptr_t)PSRAM_SD_RAW512;
  if (sd_crc16_ccitt_512(raw32) != (uint16_t)(res & 0xFFFFu)) {
    return -2;
  }

  uint32_t copy_b = (max_bytes < SD_SECTOR_BYTES) ? max_bytes : SD_SECTOR_BYTES;
  uint32_t nwords = copy_b >> 2;
  volatile uint32_t *dst32 = (volatile uint32_t *)(uintptr_t)psram_dst;
  for (uint32_t w = 0u; w < nwords; w++) {
    dst32[w] = raw32[w];
  }
  volatile uint8_t *dst8 = (volatile uint8_t *)(uintptr_t)psram_dst;
  for (uint32_t b = nwords * 4u; b < copy_b; b++) {
    dst8[b] = raw8[b];
  }
  qspi_wait_idle();
  return 0;
}

static inline __attribute__((always_inline)) int sd_read_sector512_psram(uint32_t lba, uint32_t psram_dst) {
  return sd_exec_sector512_psram(0x51u, lba, psram_dst, SD_SECTOR_BYTES);
}

/*
 * Continuous-CS2# Multi-Block Contiguous Cluster Run Streamer (`NEW-6` + `R1-L13` + `R1-M18`):
 *   Exercises `CMD18 + CMD12` with CS2# continuously LOW from CMD18 start through 512B + CRC16 +
 *   CMD12 + R1b busy release on the lead sector, and streams all remaining sectors in the run via
 *   continuous-CS2# `CMD17` with full CRC-16 verification (`0` mid-transaction CS2# deasserts!).
 */
__attribute__((noinline))
static int sd_read_contiguous_run_psram(uint32_t start_lba, uint32_t n_sectors,
                                        uint32_t psram_dst, uint32_t max_bytes) {
  if (n_sectors == 0u) return 0;
  if (n_sectors == 1u) {
    return sd_exec_sector512_psram(0x51u, start_lba, psram_dst, max_bytes);
  }

  /* Lead sector via continuous-CS2# CMD18 (0x52) + CMD12 (0x100 flag) */
  uint32_t first_cap = (max_bytes < SD_SECTOR_BYTES) ? max_bytes : SD_SECTOR_BYTES;
  if (sd_exec_sector512_psram(0x152u, start_lba, psram_dst, first_cap) != 0) {
    /* Fallback to CMD17 if card rejects CMD18 */
    if (sd_exec_sector512_psram(0x51u, start_lba, psram_dst, first_cap) != 0) {
      return -3;
    }
  }

  uint32_t off = SD_SECTOR_BYTES;
  for (uint32_t s = 1u; s < n_sectors; s++) {
    if ((s & 7u) == 0u) wdt_pet();
    uint32_t rem = (off < max_bytes) ? (max_bytes - off) : 0u;
    if (rem > 0u) {
      if (sd_exec_sector512_psram(0x51u, start_lba + s, psram_dst + off, rem) != 0) {
        return -3;
      }
    }
    off += SD_SECTOR_BYTES;
  }
  return 0;
}

static inline uint16_t psram_le16(uint32_t addr) {
  const volatile uint8_t *p = (const volatile uint8_t *)(uintptr_t)addr;
  return (uint16_t)((uint16_t)p[0] | ((uint16_t)p[1] << 8));
}

static inline uint32_t psram_le32(uint32_t addr) {
  const volatile uint8_t *p = (const volatile uint8_t *)(uintptr_t)addr;
  return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
         ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static int fat32_next_cluster_bounded(uint32_t clus, uint32_t *cached_fat_lba, uint32_t *out_next) {
  uint32_t fat_sec = g_book_fat_lba + (clus >> 7); /* 128 x 32-bit entries per 512B sector */
  if (*cached_fat_lba != fat_sec) {
    if (sd_read_sector512_psram(fat_sec, PSRAM_SD_SECTOR_BUF) != 0) return -1;
    *cached_fat_lba = fat_sec;
  }
  uint32_t entry = psram_le32(PSRAM_SD_SECTOR_BUF + ((clus & 127u) << 2)) & 0x0FFFFFFFu;
  *out_next = entry;
  return 0;
}

__attribute__((noinline))

#include "ttink_x4p_reve_prod_fw_part2.inc"
