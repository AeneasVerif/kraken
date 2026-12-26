// =============================================================================
// TTInk-X4P Rev K — Standalone TTIHP27a (`tt_um_tv0bio_harvard` Dec-24 `4x2`
// `Opt 9 + B2 + P1-2`) Co-Simulation Self-Test Firmware (`ttink_x4p_reve_fw.c`)
// =============================================================================
// Target Board  : Board 2 (TTInk-X4P Rev K: TTIHP27a 4x2 QFN_TT_IHP_REV25A + ESP32-C5HF4)
// Pin Contract  : docs/rev_e_pin_contracts.json (Rev K: S1, S2, K1..K6)
// Target Silicon: tt_um_tv0bio_harvard Dec-24 4x2 (Opt 9 + B2 + P1-2, 657-latch Track B)
// Boot Strap    : bootPort = 2'b00 (ui_in[7:6] = GND)
// System Clock  : 48.000 MHz SG-210STF (ST# gated in deep sleep by SN74AUP1G17 + SN74LVC1G74!)
// UART Protocol : Unified 1.000 Mbps (baudDiv = 48 @ 48 MHz) + hardware RTS#/CTS# on uo_out[6]
//                 + 0xAA boot-ready at START of main() + 0x8408 reflected CRC-16 (Zbkc CLMUL!)
//
// Exact Rev K U_TT (`QFN_TT_IHP_REV25A`) Pinout:
//   ui_in[0]  (Pin 41) = EPD_BUSY        (SSD1677 active-HIGH / UC81xx active-LOW)
//   ui_in[1]  (Pin 42) = I2C0_SDA        (Single-master 2N7002DW open-drain I2C0_SDA readback)
//   ui_in[2]  (Pin 43) = TOUCH_INT       (K6: 1-cycle active-HIGH GT911 IRQ w/ 47k R_TOUCH_IPD -> 0x5D)
//   ui_in[3]  (Pin 44) = TT_WAKE_INT_N   (Active-LOW PCAL6416AHF.22 INT# -> WFE wake & 1G74.6 CLR#!)
//   ui_in[4]  (Pin 45) = TT_UART_RX      (uartRxSel = 4 <- U_WIFI_LVL Ch2 <- C5_UART0_TX)
//   ui_in[5]  (Pin 46) = TT_SYS_FAULT_IN (faultInSel = 5, 100k PD -> SafeGuard CSR 0x7C0[1])
//   ui_in[7:6](47..48) = 2'b00           (bootPort = 00)
//   uo_out[0] (Pin  9) = TT_EPD_DC_N     (BIO0 -> U_EPD_ISO)
//   uo_out[1] (Pin 10) = TT_SLEEP_STROBE (K2: BIO1 -> 10k+100pF 1.0 us RC -> SN74AUP1G17 -> SN74LVC1G74.CLK!)
//   uo_out[2] (Pin 11) = TT_I2C_SCL_DRV  (BIO2 -> 2N7002DW open-drain I2C0_SCL)
//   uo_out[3] (Pin 12) = TT_I2C_SDA_DRV  (BIO3 -> 2N7002DW open-drain I2C0_SDA)
//   uo_out[4] (Pin 13) = TT_UART_TX      (HW UART_TX, 1.000 Mbps -> U_WIFI_LVL Ch1 -> C5_UART0_RX)
//   uo_out[5] (Pin 14) = TT_SPI_DEV_SEL  (BIO-9: 0 = EPD, 1 = microSD via 74LVC1G19GW U_CS_DEMUX)
//   uo_out[6] (Pin 15) = TT_UART_RTS_N   (K6: BIO-10 [bioHiEn=1, adcFbEn=0]: 0=ready, 1=busy -> C5_UART0_CTS)
//   uo_out[7] (Pin 16) = TT_FL_DAC_PWM   (qDacPwm10 46.875 kHz digital PWM -> U_FL_MUX -> dual TPS61165DRVR)
//   uio[0]    (Pin 33) = TT_FLASH_CS0_N  (W25Q128JVPIQ 16 MB QSPI XIP Flash, Opt 9 C1 2 MiB guard)
//   uio[1..5] (34..38) = TT_QSPI_SD0..3 / SCK
//   uio[6]    (Pin 39) = TT_PSRAM_CS1_N  (APS6404L 8 MB QSPI PSRAM, 1.75 MiB arena <= 0x0060_0000)
//   uio[7]    (Pin 40) = TT_RAW_CS2_N    (RAW_SPI CS2# -> 74LVC1G19GW U_CS_DEMUX + 10k R_CS2_PU)
// =============================================================================

#include <stdbool.h>
#include "tv0bio.h"
#include "../common_cw2017_regs.h"

#ifndef TTINK_HAS_QADC_ASSIST
#define TTINK_HAS_QADC_ASSIST 0
#endif

#ifndef TTINK_COSIM_DIAG_PULSE
#define TTINK_COSIM_DIAG_PULSE 1
#endif

// -----------------------------------------------------------------------------
// Pin, I2C, UART & Peripheral Constants (Rev K Locked Contract)
// -----------------------------------------------------------------------------
#define UO_EPD_DC_N          (1u << 0)
#define UO_SLEEP_STROBE      (1u << 1) /* K2: uo_out[1] -> 1.0 us RC -> 1G17 -> 1G74.CLK (IDLE 0!) */
#define UO_I2C_SCL_DRV       (1u << 2)
#define UO_I2C_SDA_DRV       (1u << 3)
#define UO_UART_TX_BIO       (1u << 4) /* uo_out[4] parked LOW (0 V) via uoFunc=0 when WIFI_PWR_EN==0! */
#define UO_SPI_DEV_SEL_SD    BIO9_BIT  /* uo_out[5]: 0 = EPD, 1 = microSD via U_CS_DEMUX */
#define UO_UART_RTS_N        BIO10_BIT /* K6: uo_out[6]: 0 = ready, 1 = busy -> C5_UART0_CTS */

#define UI_EPD_BUSY_BIT      (1u << 0)
#define UI_I2C_SDA_BIT       (1u << 1)
#define UI_TOUCH_INT_BIT     (1u << 2) /* K6: ui_in[2] direct active-HIGH GT911 TOUCH_INT */
#define UI_WAKE_INT_N_BIT    (1u << 3) /* K1/K2: ui_in[3] active-LOW PCAL6416A INT# & 1G74 CLR# */
#define UI_FAULT_IN_BIT      (1u << 5)

#define IO_CFG_IO_LOCK       (1u << 18)
#define UART_BAUD_1MBPS_DIV  48u        /* 48.000 MHz / 48 = 1.000 Mbps exact! */
#define UART_RX_OVERRUN      (1u << 10)
#define UART_CLR_OVERRUN     (1u << 13)

#define QSPI_EPD_IDLE_CFG    (QSPI_QUAD_EN | QSPI_PREF_DIS | QSPI_RX_LATE)
#define QSPI_EPD_HOLD_CFG    (QSPI_QUAD_EN | QSPI_RAW_EN | QSPI_RAW_CS2 | \
                              QSPI_PREF_DIS | QSPI_RX_LATE | QSPI_RAW_CS_HOLD)

#ifndef I2C_HALF_CYC
#define I2C_HALF_CYC         8u
#endif

// Single-Master I2C0 7-bit Addresses (TTInk-X4P Rev K: K1, K3, K6)
#define I2C_ADDR_PCAL6416A   0x20u /* U_IOEXP (NXP PCAL6416AHF,128 HWQFN-24, ADDR=GND) */
#define I2C_ADDR_RX8130CE    0x32u /* U_RTC (Seiko Epson RX8130CE B6 SMD-10P, FOUT -> C5 GPIO0) */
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
#define PCAL_REG_IN_LATCH1   0x45u /* 0xFF = enable hardware Input Latch on all 8 Port-1 wake pins! */
#define PCAL_REG_PULL_EN1    0x47u /* 0x0F = active 100k pulls on P1_0..P1_3 (ALWAYS enabled -> 0 floating inputs!) */
#define PCAL_REG_PULL_SEL1   0x49u /* 0x0F = pull-UP on P1_0..P1_3; 0x07 in sleep (P1_3 100k pull-DOWN -> 0.00 uA!) */
#define PCAL_REG_INT_MASK0   0x4Au /* 0xFF = mask all Port-0 outputs */
#define PCAL_REG_INT_MASK1   0x4Bu /* 0x00 = unmask all Port-1 inputs; 0x88 (Wi-Fi OFF) / 0x08 (Wi-Fi ON) in sleep */
#define PCAL_REG_INT_STATUS1 0x4Du /* Read-only Port-1 interrupt source bitmap */

// PCAL6416AHF Port-0 Output Bits (K1 + K5: 4x active-HIGH TPS22919DCKR load switches + EPD_RST_N!)
#define PCAL_P0_PERIPH_EN    (1u << 0) /* P0_0: active-HIGH U_PERIPH_SW (VDD_3V3_PERIPH + U_EPD_ISO) */
#define PCAL_P0_SD_EN        (1u << 1) /* P0_1: active-HIGH U_SD_SW (VDD_3V3_SD + U_SD_MUX) */
#define PCAL_P0_TOUCH_EN     (1u << 2) /* P0_2: active-HIGH U_TOUCH_SW (VDD_3V3_TOUCH) */
#define PCAL_P0_WIFI_EN      (1u << 3) /* P0_3: active-HIGH U_WIFI_SW (VDD_3V3_WIFI; 0 = 0.1 uA OFF!) */
#define PCAL_P0_EPD_RST_N    (1u << 4) /* P0_4: active-LOW EPD_RST_N (frees uo_out[1] for TT_SLEEP_STROBE!) */
#define PCAL_P0_TOUCH_RST_N  (1u << 5) /* P0_5: active-LOW TOUCH_RST_N (0 in sleep -> zero back-feed!) */
#define PCAL_P0_FL_MUX_SEL   (1u << 6) /* P0_6: 0 = TTIHP27a qDacPwm10, 1 = ESP32-C5 LEDC */
#define PCAL_P0_FL_BOOST_EN  (1u << 7) /* P0_7: active-HIGH Q_FL_PWR high-side gate for dual TPS61165DRVR */

// PCAL6416AHF Port-1 Latched Wake/Status Input Bits
#define PCAL_P1_BTN_UP_N     (1u << 0)
#define PCAL_P1_BTN_DN_N     (1u << 1)
#define PCAL_P1_BTN_PWR_N    (1u << 2)
#define PCAL_P1_SD_CD_N      (1u << 3) /* Hirose DM3NW-SF-PEJ NC switch (J_SD.10=GND): 1 = inserted (open), 0 = empty (closed) */
#define PCAL_P1_CHG_STAT1_N  (1u << 4)
#define PCAL_P1_CW_ALRT_N    (1u << 5)
#define PCAL_P1_RTC_IRQ_N    (1u << 6) /* RX8130CE /IRQ */
#define PCAL_P1_C5_WAKE_N    (1u << 7) /* ESP32-C5 GPIO15 C5_WAKE_TT_N via U_WIFI_LVL Ch4 */

// Epson RX8130CE B6 Register Map (0x32, ETM50E-02)
#define RX8130_REG_SEC       0x10u
#define RX8130_REG_MIN       0x11u
#define RX8130_REG_HOUR      0x12u
#define RX8130_REG_WEEK      0x13u
#define RX8130_REG_DAY       0x14u
#define RX8130_REG_MONTH     0x15u
#define RX8130_REG_YEAR      0x16u
#define RX8130_REG_EXT       0x1Cu /* [7:6] FSEL1:0: 0x00 = 32.768 kHz FOUT ON, 0xC0 = FOUT OFF (1.5 uA)! */
#define RX8130_EXT_FOUT_32K  0x00u
#define RX8130_EXT_FOUT_OFF  0xC0u
#define RX8130_REG_FLAG      0x1Du /* bit 1 = VLF (oscillator voltage-low / stop flag) */
#define RX8130_REG_CTRL0     0x1Eu /* bit 7 = TEST (0), bit 6 = STOP */
#define RX8130_REG_CTRL1     0x1Fu /* bit 5 = CHGEN (0 = OFF with VBAT tied to VDD_3V3) */
#define RX8130_FLAG_VLF      (1u << 1)
#define RX8130_CTRL0_STOP    (1u << 6)

// Unified ESP32-C5 <-> TTIHP27a Bridge Protocol (matches c5_tt_boot_mux.h 1:1!)
#define C5_BOOT_READY_BYTE   0xAAu
#define C5_MAGIC_0           0x54u /* 'T' */
#define C5_MAGIC_1           0x54u /* 'T' */
#define C5_CMD_PING          0x01u
#define C5_CMD_BOOK_BEGIN    0x10u
#define C5_CMD_BOOK_CHUNK    0x11u
#define C5_CMD_BOOK_BURST256 0x11u
#define C5_RSP_ACK           0x80u
#define C5_RSP_NAK           0x81u

int main(void);

// EPD controller IDs
#define EPD_CTRL_SSD1677     0u
#define EPD_CTRL_UC8179      1u
#define EPD_CTRL_UC8279      2u

// PSRAM page layout (APS6404L @ 0x0040_0000, CS1#) & Dedicated 1.75 MiB Book Arena (S2!)
#define PSRAM_TILE_BW_ADDR    (PSRAM_BASE + 0x0000u)
#define PSRAM_TILE_C5_ADDR    (PSRAM_BASE + 0x0040u)
#define PSRAM_SD_SECTOR_ADDR  (PSRAM_BASE + 0x0080u)
#define PSRAM_UART_STAGE      (PSRAM_BASE + 0x0200u) /* 272B PSRAM staging for C5_CMD_BOOK_BURST256 */
#define PSRAM_BURST256_ADDR   (PSRAM_BASE + 0x0400u) /* 256B burst book mirror in low tile window */
#define PSRAM_SD_RAW512       (PSRAM_BASE + 0x0800u) /* 512B full continuous-CS SD sector buffer */
#define PSRAM_DTCM_BACKUP     (PSRAM_BASE + 0x0A00u) /* 512B D-TCM save/restore slot for SD sector read */
#define PSRAM_BOOK_ARENA_BASE (PSRAM_BASE + 0x040000u) /* 0x0044_0000 dedicated Book Arena (+256 KiB) */
#define PSRAM_BOOK_ARENA_SIZE 0x001C0000u              /* 1.75 MiB (ceiling 0x0060_0000 == SocHarvard 2 MiB isPsram!) */
_Static_assert(PSRAM_BOOK_ARENA_BASE + PSRAM_BOOK_ARENA_SIZE <= 0x00600000u,
               "PSRAM book arena exceeds SocHarvard 2 MiB isPsram aperture 0x00400000..0x005FFFFF");
#define TILE_WORDS           16u
#define TILE_BYTES           64u
#define C5_TILE_WORDS        4u
#define C5_TILE_BYTES        16u
#define C5_BURST256_BYTES    256u
#define SD_READ_BYTES        64u
#define UC8279_LUT_BYTES     49u

/* Verbatim 80-byte XTEink X4 Pro 4.35 V HV-LiPo CW2017 BATINFO in XIP Flash .rodata (0 B D-TCM!) */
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

#define FL_GAMMA_50PCT_U16   20804u

// WDT & Bring-Up Diag CSR 0x7C0
#define WDT_EN_BIT           (1u << 0)
#define WDT_WIN_LO(x)        (((uint32_t)(x) & 0xFFu) << 8)
#define WDT_WIN_HI(x)        (((uint32_t)(x) & 0xFFu) << 16)
#define WDT_PET_BIT          (1u << 24)
#define DIAG_WDT_FIRED       (1u << 0)
#define DIAG_SAFEGUARD_TRIP  (1u << 1)

// -----------------------------------------------------------------------------
// Compact Static D-TCM State (~117 B static, leaving ~395 B for stack in 512 B D-TCM!)
// -----------------------------------------------------------------------------
#define SPI_FLG_SEND_CMD    0x01u
#define SPI_FLG_PREAMBLE80  0x02u
#define SPI_FLG_KEEP_CS     0x04u
#define SPI_FLG_SD_NCR      0x08u
#define SPI_FLG_CS_HI_8CLK  0x40u

typedef struct {
  uint32_t *wbuf;
  uint8_t  *bbuf;
  uint8_t  *rxbuf;
  uint16_t  hval;
  uint8_t   cmd;
  uint8_t   flags;
  uint8_t   nwords;
  uint8_t   has_h;
  uint8_t   nbytes;
  uint8_t   nrx;
  uint8_t   dc_mask;
  uint8_t   slow_div;
  uint8_t   r1_out;
} RawSpiTxn;

static uint32_t  g_buf[18];    /* 72 B D-TCM bounce buffer (tiles, SD sector, C5 frame) */
static RawSpiTxn g_txn;        /* 24 B D-TCM raw SPI descriptor */
static uint32_t  g_c5_exp_len; /*  4 B expected book length for NEW-2 underflow check */
static uint8_t   g_tx8[8];     /*  8 B */
static uint8_t   g_rx8[8];     /*  8 B */
static uint8_t   g_pcal_out0;  /*  1 B shadow for PCAL6416A OUT0 (0x02) */
static bool      g_wifi_sync_active = false; /* 1 B true ONLY during active BOOK_BURST256 / Wi-Fi transfer (R2K8b-M1) */

extern char _dtcm_used[];

// -----------------------------------------------------------------------------
// CSR 0x7C0 & Glitch-Free BIO Helpers (Preserves BIO-9 SPI_DEV_SEL & BIO-10 UART_RTS_N!)
// -----------------------------------------------------------------------------
static inline uint32_t csr_read_7c0(void) {
  uint32_t v;
  __asm__ volatile("csrr %0, 0x7C0" : "=r"(v));
  return v;
}

static inline void csr_write_7c0(uint32_t v) {
  __asm__ volatile("csrw 0x7C0, %0" :: "r"(v) : "memory");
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

// -----------------------------------------------------------------------------
// [R84-H1 + NEW-6 + R1-L13] Self-Warming 128B-Aligned `.text.hot` RAW_SPI Engine (<= 512 B)
// -----------------------------------------------------------------------------
__attribute__((noinline, aligned(128), section(".text.hot")))
static void raw_spi_txn(RawSpiTxn *t) {
  for (uint32_t pass = 0u; pass < 2u; pass++) {
    __asm__ volatile("" : "+r"(pass));
    uint32_t flg  = pass ? (uint32_t)t->flags    : 1u;
    uint32_t slow = pass ? (uint32_t)t->slow_div : 0u;
    uint32_t icfg = QSPI_EPD_IDLE_CFG | (slow ? QSPI_SLOW_DIV : 0u);
    uint32_t nw   = pass ? (uint32_t)t->nwords : 1u;
    uint32_t hh   = pass ? (uint32_t)t->has_h  : 1u;
    uint32_t nb   = pass ? (uint32_t)t->nbytes : 1u;
    uint32_t nr   = pass ? (uint32_t)t->nrx    : 1u;
    uint32_t dm   = t->dc_mask;

    if (pass) {
      QSPI_CACHE_CFG = QSPI_EPD_HOLD_CFG | (slow ? QSPI_SLOW_DIV : 0u);
      if (flg & SPI_FLG_SEND_CMD) {
        uo_lo_clr(dm);
        (void)raw_spi_xfer8(t->cmd);
        uo_lo_set(dm);
      }
    }

    uint32_t *wp = t->wbuf;
    for (uint32_t i = 0u; i < nw; i++) {
      if (pass) (void)raw_spi_xfer32(wp[i]);
    }

    if (hh) {
      if (pass) (void)raw_spi_xfer16(t->hval);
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
    /* Mask P1_7 (TT_C5_WAKE_N) in INT_MASK1 (0x4B) = 0x80 BEFORE cutting VDD_3V3_WIFI=0V! */
    (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_MASK1, PCAL_P1_C5_WAKE_N);
  }
  g_pcal_out0 = val;
  int rc = i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_OUT0, val);
  if (had_wifi && !has_wifi) {
    (void)i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_EXT, RX8130_EXT_FOUT_OFF);
  } else if (!had_wifi && has_wifi) {
    (void)i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_EXT, RX8130_EXT_FOUT_32K);
    uint8_t st_clr = 0u, in_clr = 0u;
    (void)i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_STATUS1, &st_clr, 1u);
    (void)i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_IN1,         &in_clr, 1u);
    (void)i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_MASK1, 0x00u);
  }
  return rc;
}

// -----------------------------------------------------------------------------
// EPD & microSD RAW_SPI Wrappers (EPD_RST_N now driven via PCAL6416A P0_4!)
// -----------------------------------------------------------------------------
static void epd_cmd0(uint8_t cmd) {
  g_txn.slow_div = 0u; g_txn.flags = SPI_FLG_SEND_CMD;
  g_txn.cmd = cmd; g_txn.nwords = 0u; g_txn.has_h = 0u;
  g_txn.nbytes = 0u; g_txn.nrx = 0u; g_txn.dc_mask = UO_EPD_DC_N;
  raw_spi_txn(&g_txn);
}

static void epd_cmd1(uint8_t cmd, uint8_t d0) {
  g_txn.slow_div = 0u; g_txn.flags = SPI_FLG_SEND_CMD;
  g_tx8[0] = d0;
  g_txn.cmd = cmd; g_txn.nwords = 0u; g_txn.has_h = 0u;
  g_txn.bbuf = g_tx8; g_txn.nbytes = 1u; g_txn.nrx = 0u; g_txn.dc_mask = UO_EPD_DC_N;
  raw_spi_txn(&g_txn);
}

static void epd_cmd_h(uint8_t cmd, uint8_t d0, uint8_t d1) {
  g_txn.slow_div = 0u; g_txn.flags = SPI_FLG_SEND_CMD;
  g_txn.cmd = cmd; g_txn.nwords = 0u;
  g_txn.hval = (uint16_t)((uint16_t)d0 | ((uint16_t)d1 << 8));
  g_txn.has_h = 1u; g_txn.nbytes = 0u; g_txn.nrx = 0u; g_txn.dc_mask = UO_EPD_DC_N;
  raw_spi_txn(&g_txn);
}

static void epd_cmd_w(uint8_t cmd, uint32_t w_le) {
  g_txn.slow_div = 0u; g_txn.flags = SPI_FLG_SEND_CMD;
  g_buf[0] = w_le;
  g_txn.cmd = cmd; g_txn.wbuf = g_buf; g_txn.nwords = 1u;
  g_txn.has_h = 0u; g_txn.nbytes = 0u; g_txn.nrx = 0u; g_txn.dc_mask = UO_EPD_DC_N;
  raw_spi_txn(&g_txn);
}

static void epd_cmd_burst_words(uint8_t cmd, uint8_t nwords) {
  g_txn.slow_div = 0u; g_txn.flags = SPI_FLG_SEND_CMD;
  g_txn.cmd = cmd; g_txn.wbuf = g_buf; g_txn.nwords = nwords;
  g_txn.has_h = 0u; g_txn.nbytes = 0u; g_txn.nrx = 0u; g_txn.dc_mask = UO_EPD_DC_N;
  raw_spi_txn(&g_txn);
}

static void epd_cmd_burst_49(uint8_t cmd) {
  g_txn.slow_div = 0u; g_txn.flags = SPI_FLG_SEND_CMD;
  g_txn.cmd = cmd; g_txn.wbuf = g_buf; g_txn.nwords = 12u;
  g_txn.has_h = 0u; g_txn.bbuf = g_tx8; g_txn.nbytes = 1u;
  g_txn.nrx = 0u; g_txn.dc_mask = UO_EPD_DC_N;
  raw_spi_txn(&g_txn);
}

static void epd_cmd_read(uint8_t cmd, uint8_t *dst, uint8_t nrx) {
  g_txn.slow_div = 0u; g_txn.flags = SPI_FLG_SEND_CMD;
  g_txn.cmd = cmd; g_txn.nwords = 0u; g_txn.has_h = 0u;
  g_txn.nbytes = 0u; g_txn.rxbuf = dst; g_txn.nrx = nrx; g_txn.dc_mask = UO_EPD_DC_N;
  raw_spi_txn(&g_txn);
}

static void sd_spi_release_cs_and_8clk(uint8_t slow_init) {
  sd_spi_cs_high_clocks(8u, slow_init);
}

static uint8_t sd_spi_cmd_ncr_r1(uint8_t cmd_idx, uint32_t arg_be, uint8_t crc,
                                 uint8_t *extra_dst, uint8_t extra_len, uint8_t slow_init) {
  g_buf[17] = ((arg_be >> 24) & 0xFFu) |
              (((arg_be >> 16) & 0xFFu) << 8) |
              (((arg_be >> 8)  & 0xFFu) << 16) |
              ((arg_be & 0xFFu) << 24);
  g_tx8[0]       = crc;
  g_txn.flags    = (uint8_t)(SPI_FLG_SEND_CMD | SPI_FLG_SD_NCR | SPI_FLG_KEEP_CS);
  g_txn.slow_div = slow_init;
  g_txn.cmd      = (uint8_t)(0x40u | (cmd_idx & 0x3Fu));
  g_txn.wbuf     = &g_buf[17];
  g_txn.nwords   = 1u;
  g_txn.has_h    = 0u;
  g_txn.bbuf     = g_tx8;
  g_txn.nbytes   = 1u;
  g_txn.rxbuf    = extra_dst;
  g_txn.nrx      = extra_len;
  g_txn.dc_mask  = 0u;
  g_txn.r1_out   = 0xFFu;
  raw_spi_txn(&g_txn);
  uint8_t r1 = g_txn.r1_out;
  sd_spi_release_cs_and_8clk(slow_init);
  return r1;
}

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

/* Rev K K1+K2: EPD_RST_N driven via PCAL6416A P0_4 (uo_out[1] stays 0 = TT_SLEEP_STROBE idle!) */
static void epd_hw_reset(void) {
  uint32_t qsaved = QSPI_CACHE_CFG;
  qspi_exit_realtime(qsaved & ~QSPI_PREF_DIS);
  (void)pcal_set_out0((uint8_t)(g_pcal_out0 | PCAL_P0_EPD_RST_N));
  delay_cycles(16u);
  (void)pcal_set_out0((uint8_t)(g_pcal_out0 & (uint8_t)~PCAL_P0_EPD_RST_N));
  delay_cycles(32u);
  (void)pcal_set_out0((uint8_t)(g_pcal_out0 | PCAL_P0_EPD_RST_N));
  delay_cycles(32u);
  QSPI_CACHE_CFG = (qsaved & ~QSPI_BUSY_BIT);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
}

static uint32_t epd_detect_controller(void) {
  epd_cmd_read(0x71u, g_rx8, 1u);
  uint8_t flg = g_rx8[0];
  epd_cmd_read(0x70u, g_rx8, 5u);
  uint8_t v0 = g_rx8[0], v1 = g_rx8[1], v2 = g_rx8[2], v3 = g_rx8[3], v4 = g_rx8[4];
  uint32_t non_uni = (v0 != v1) || (v1 != v2) || (v2 != v3) || (v3 != v4);
  if (flg != 0x00u && flg != 0xFFu && (flg & 0x01u) && non_uni) {
    if (v2 == 0x02u || v2 == 0x03u || v2 == 0x41u || v2 == 0x42u ||
        v2 == 0x67u || v2 == 0x68u || v2 == 0x69u) {
      return EPD_CTRL_UC8279;
    }
    return EPD_CTRL_UC8179;
  }
  return EPD_CTRL_SSD1677;
}

__attribute__((noinline, aligned(128)))
static int epd_trigger_and_wait_busy(uint8_t trigger_cmd, uint32_t is_uc_active_low) {
  g_txn.slow_div = 0u; g_txn.flags = SPI_FLG_SEND_CMD;
  g_txn.cmd = trigger_cmd; g_txn.nwords = 0u; g_txn.has_h = 0u;
  g_txn.nbytes = 0u; g_txn.nrx = 0u; g_txn.dc_mask = UO_EPD_DC_N;
  raw_spi_txn(&g_txn);

  uint32_t busy_lvl = is_uc_active_low ? 0u : 1u;
  uint32_t idle_lvl = is_uc_active_low ? 1u : 0u;
  uint32_t seen_busy = 0u;
  for (uint32_t i = 0u; i < 200u; i++) {
    if ((bio_read_ui() & UI_EPD_BUSY_BIT) == busy_lvl) {
      seen_busy = 1u;
      break;
    }
  }
  if (!seen_busy) return -1;
  wfe_arm_pin_wait_timeout(UI_EPD_BUSY_BIT, 20000u);
  if ((bio_read_ui() & UI_EPD_BUSY_BIT) == busy_lvl) {
    bio_qwait(is_uc_active_low ? QWAIT_UI_RISE : QWAIT_UI_EDGE);
  }
  WFE_CFG = WFE_CLEAR_CAUSE;
  return ((bio_read_ui() & UI_EPD_BUSY_BIT) == idle_lvl) ? 0 : -2;
}

static inline uint8_t bcd_to_bin(uint8_t b) {
  return (uint8_t)(((b >> 4) * 10u) + (b & 0x0Fu));
}

static void uart_tx_str(const char *s) {
  while (*s) {
    uart_tx_byte((uint8_t)(*s++));
  }
}

static inline __attribute__((always_inline)) uint8_t uart_rx_byte_blocking(void) {
  bio_qwait(QWAIT_UART_RX_VALID);
  return (uint8_t)(UART_DATA & 0xFFu);
}

/*
 * Single-<256B `aligned(128)` Pre-Warmed Hardware-RTS#-Paced UART Frame Streamer:
 *   - Enters with `TT_UART_RTS_N = 1` (busy), self-warms its I-Cache lines on `pass == 0`
 *     with ZERO UART reads or PSRAM writes, then lowers `TT_UART_RTS_N = 0` (`ready`) on
 *     `pass == 1`, receives `[54, 54, cmd, seq, len_lo, len_hi, payload..., crc_lo, crc_hi]`
 *     with ZERO XIP cache misses (asserting a 200-cycle mid-burst `TT_UART_RTS_N = 1` pause
 *     at `i == 128` to exercise live C5 `UART0_CTS` stall/resume!), and raises `TT_UART_RTS_N = 1`
 *     immediately after the final CRC byte!
 */
__attribute__((noinline, aligned(128)))
static int c5_rx_raw_bytes_cached(uint16_t *out_plen) {
  volatile uint8_t *f = (volatile uint8_t *)(uintptr_t)PSRAM_UART_STAGE;
  uint16_t plen = 0u;
  for (uint32_t pass = 0u; pass < 2u; pass++) {
    __asm__ volatile("" : "+r"(pass));
    if (pass) {
      uart_rts_ready_low();
      uint8_t b0 = uart_rx_byte_blocking();
      f[0] = b0;
      uint8_t b1 = uart_rx_byte_blocking();
      f[1] = b1;
      if (b0 != C5_MAGIC_0 || b1 != C5_MAGIC_1) {
        uart_rts_busy_high();
        return -1;
      }
      f[2] = uart_rx_byte_blocking();
      f[3] = uart_rx_byte_blocking();
      uint8_t l0 = uart_rx_byte_blocking();
      f[4] = l0;
      uint8_t l1 = uart_rx_byte_blocking();
      f[5] = l1;
      plen = (uint16_t)((uint16_t)l0 | ((uint16_t)l1 << 8));
      if (plen > (6u + C5_BURST256_BYTES)) {
        uart_rts_busy_high();
        return -2;
      }
    }
    uint32_t lim = pass ? ((uint32_t)plen + 2u) : 1u;
    for (uint32_t i = 0u; i < lim; i++) {
      uint8_t rx = pass ? uart_rx_byte_blocking() : 0u;
      if (!pass || i == 128u) {
        if (pass) uart_rts_busy_high();
      }
      if (pass) f[6u + i] = rx;
      if (!pass || i == 128u) {
        if (pass) {
          while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
          delay_cycles(200u);
          uart_rts_ready_low();
        }
      }
    }
    if (pass) {
      uart_rts_busy_high();
    }
  }
  *out_plen = plen;
  return 0;
}

__attribute__((noinline))
static int c5_rx_frame_and_ack(uint8_t *out_cmd, uint8_t *out_seq, uint16_t *out_len) {
  uint16_t plen = 0u;
  int rx_rc = c5_rx_raw_bytes_cached(&plen);
  if (rx_rc != 0) return rx_rc;
  if (UART_CTRL & UART_RX_OVERRUN) return -3;

  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  volatile uint8_t *f = (volatile uint8_t *)(uintptr_t)PSRAM_UART_STAGE;
  uint8_t cmd = f[2];
  uint8_t seq = f[3];
  uint16_t rx_crc   = (uint16_t)((uint16_t)f[6u + plen] | ((uint16_t)f[7u + plen] << 8));
  uint16_t calc_crc = tv_crc16_ccitt_clmul((const uint8_t *)(uintptr_t)PSRAM_UART_STAGE,
                                           6u + (uint32_t)plen);
  uint8_t  rsp      = (rx_crc == calc_crc) ? C5_RSP_ACK : C5_RSP_NAK;
  if (rsp == C5_RSP_ACK && cmd == C5_CMD_BOOK_BEGIN) {
    if (plen >= 8u) {
      uint32_t exp_len = (uint32_t)f[10] | ((uint32_t)f[11] << 8) |
                         ((uint32_t)f[12] << 16) | ((uint32_t)f[13] << 24);
      if (exp_len > 0u && exp_len <= PSRAM_BOOK_ARENA_SIZE) {
        g_c5_exp_len = exp_len;
      } else {
        g_c5_exp_len = 0u;
        rsp = C5_RSP_NAK;
      }
    } else {
      rsp = C5_RSP_NAK;
    }
  } else if (rsp == C5_RSP_ACK && cmd == C5_CMD_BOOK_CHUNK) {
    if (plen <= 6u) {
      rsp = C5_RSP_NAK;
    } else {
      uint32_t off = (uint32_t)f[8] | ((uint32_t)f[9] << 8) |
                     ((uint32_t)f[10] << 16) | ((uint32_t)f[11] << 24);
      uint32_t nb  = (uint32_t)(plen - 6u);
      uint32_t cap = g_c5_exp_len;
      if (nb == 0u || nb > C5_BURST256_BYTES || cap > PSRAM_BOOK_ARENA_SIZE ||
          nb > PSRAM_BOOK_ARENA_SIZE || off > (PSRAM_BOOK_ARENA_SIZE - nb) ||
          nb > cap || off > (cap - nb)) {
        rsp = C5_RSP_NAK;
      } else {
        volatile uint8_t *arena_dst = (volatile uint8_t *)(uintptr_t)(PSRAM_BOOK_ARENA_BASE + off);
        for (uint32_t i = 0u; i < nb; i++) arena_dst[i] = f[12u + i];
        while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
      }
    }
  }

  /* Keep TT_UART_RTS_N = 1 (busy) while sending ACK so C5 waits until next c5_rx_raw_bytes_cached() warm-up! */
  uart_tx_byte(C5_MAGIC_0);
  uart_tx_byte(C5_MAGIC_1);
  uart_tx_byte(rsp);
  uart_tx_byte(cmd);
  uart_tx_byte(seq);
  uart_tx_flush();

  if (rsp != C5_RSP_ACK) return -4;
  *out_cmd = cmd;
  *out_seq = seq;
  *out_len = plen;
  return 0;
}

static void psram_load_words(uint32_t psram_addr, uint32_t nwords) {
  const volatile uint32_t *src = (const volatile uint32_t *)(uintptr_t)psram_addr;
  for (uint32_t i = 0u; i < nwords; i++) {
    g_buf[i] = src[i];
  }
}

#if TTINK_HAS_QADC_ASSIST
static int adc_sample_vbat_mv(uint16_t *raw_out, uint16_t *vbat_mv_out) {
  ADC_CFG_RES = ADC_CFG_MAKE(/*go=*/1u, /*divSel=*/0u, /*winSel=*/0u, /*pinSel=*/2u);
  while (ADC_CFG_RES & ADC_BUSY_BIT) {}
  uint32_t raw = ADC_CFG_RES;
  if ((raw & ADC_DONE_BIT) == 0u) return -1;
  uint16_t res = (uint16_t)(raw & ADC_RES_MASK);
  *raw_out = res;
  int32_t delta = (int32_t)res - 512;
  int32_t vin_mv = 1659 + (int32_t)((delta * 3318 * 472) / (1024 * 470));
  *vbat_mv_out = (vin_mv > 0) ? (uint16_t)(vin_mv * 2) : 0u;
  return 0;
}
#endif

// =============================================================================
// Main Rev K Standalone TTInk-X4P Co-Sim Lifecycle (w/ Full 512B D-TCM SRAM X-Scrub!)
// =============================================================================
__attribute__((noinline, used))
static int reve_main_body(void) {
  /* IMMEDIATELY unify UART to 1.000 Mbps (baudDiv=48 @ 48.0 MHz) on BOTH cold & warm boot! */
  UART_CTRL = UART_BAUD_1MBPS_DIV | UART_CLR_OVERRUN;

  const uint32_t io_cfg_val = io_cfg_make_p5d(
    /*uoFunc=*/1u,                            /* uo_out[4] = HW UART_TX, uo_out[3:0] = BIO[3:0] */
    /*uioBioEn=*/0x00u,                       /* [R87-M1] strictly 0 on bootPort=00 */
    /*bioInSrc=*/0u,                          /* uiSync2[7:0] */
    /*adcFbEn=*/(uint32_t)TTINK_HAS_QADC_ASSIST, /* 0: BIO-10 drives uo_out[6] TT_UART_RTS_N! */
    /*dacPwmEn=*/1u,                          /* uo_out[7] direct digital FL_COOL_PWM -> U_FL_MUX */
    /*bio9En=*/1u,                            /* uo_out[5] = TT_SPI_DEV_SEL (0=EPD, 1=microSD) */
    /*uioIrqEn=*/0u,
    /*uioWakeEn=*/0u,
    /*edgeSrcUio=*/0u,                        /* [R87-M2] */
    /*bioHiEn=*/1u                            /* Rev K K6: route BIO-10 -> uo_out[6] TT_UART_RTS_N! */
  );

  // ---------------------------------------------------------------------------
  // Warm-Reset Re-Entry Path: Sticky CSR 0x7C0[0] (wdtFired) Recovery!
  // ---------------------------------------------------------------------------
  uint32_t diag0 = csr_read_7c0();
  if (diag0 & DIAG_WDT_FIRED) {
    WDT_CFG = 0u;
    bio_set_mask(0xFFu);
    bio_write(UO_EPD_DC_N); /* uo_out[1]=TT_SLEEP_STROBE=0, uo_out[5]=0 (EPD), uo_out[6]=RTS#=0 */
    if ((IO_CFG & 0x0FFFFFFFu) != (io_cfg_val | IO_CFG_IO_LOCK)) return 14;
    if (DAC_PWM_CFG != 0u) return 14;
    csr_write_7c0(DIAG_WDT_FIRED);
    if (csr_read_7c0() != 0u) return 15;
    uart_tx_str("WDT_OK\nREVE_PASS\n");
    uart_tx_flush();
    return 0;
  }

  // ---------------------------------------------------------------------------
  // STAGE 0: Cold Boot, IO_CFG, PCAL6416AHF (0x20) Agile I/O Init & 0xAA Boot-Ready!
  // ---------------------------------------------------------------------------
  if (tv_boot_port() != 0u) return 1;
  if (diag0 != 0u) return 1;

  /* Pre-load BIO idle: uo_out[1]=TT_SLEEP_STROBE=0!, uo_out[5]=0 (EPD), uo_out[6]=RTS#=1 (busy until RX warm!), DC#=1 */
  bio_set_mask(0xFFu);
  bio_write(UO_EPD_DC_N | UO_UART_RTS_N);
  IO_CFG  = io_cfg_val;
  WFE_CFG = WFE_CLEAR_CAUSE;
  if ((IO_CFG & 0x0FF7FFFFu) != (io_cfg_val & 0x0FF7FFFFu)) return 2;

  g_c5_exp_len = PSRAM_BOOK_ARENA_SIZE;
  roi_start();

  /*
   * Rev K K1 + K5: Configure NXP PCAL6416AHF,128 (0x20) Agile I/O & 4x active-HIGH TPS22919DCKR:
   *   - PULL_SEL1 (0x49) = 0x0F, PULL_EN1 (0x47) = 0x0F (100k pull-ups on P1_0..P1_3)
   *   - IN_LATCH1 (0x45) = 0xFF (hardware Input Latch on all 8 Port-1 wake inputs!)
   *   - INT_MASK0 (0x4A) = 0xFF, INT_MASK1 (0x4B) = 0x00 (unmask all Port-1 inputs -> INT#)
   *   - Safe OUT0 (0x02) = PERIPH_EN(1) | TOUCH_EN(1) | WIFI_EN(1) | EPD_RST_N(1), TOUCH_RST_N=0
   *   - CFG0 (0x06) = 0x00 (Port 0 outputs), CFG1 (0x07) = 0xFF (Port 1 inputs)
   *   - Release TOUCH_RST_N=1 while passive 47k R_TOUCH_IPD holds TOUCH_INT (ui_in[2]) = 0 -> straps 0x5D!
   */
  if (i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_POL0,      0x00u) != 0) return 3;
  if (i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_POL1,      0x00u) != 0) return 3;
  if (i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_PULL_SEL1, 0x0Fu) != 0) return 3;
  if (i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_PULL_EN1,  0x0Fu) != 0) return 3;
  if (i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_IN_LATCH1, 0xFFu) != 0) return 3;
  if (i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_MASK0, 0xFFu) != 0) return 3;
  if (i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_MASK1, 0x00u) != 0) return 3;

  uint8_t init_out = (uint8_t)(PCAL_P0_PERIPH_EN | PCAL_P0_TOUCH_EN | PCAL_P0_WIFI_EN | PCAL_P0_EPD_RST_N);
  if (pcal_set_out0(init_out) != 0) return 3;
  if (i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_CFG0, 0x00u) != 0) return 3;
  if (i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_CFG1, 0xFFu) != 0) return 3;

  /* Verify passive 47k R_TOUCH_IPD holds ui_in[2] (TOUCH_INT) LOW during TOUCH_RST_N rising edge -> 0x5D! */
  if ((bio_read_ui() & UI_TOUCH_INT_BIT) != 0u) return 3;
  if (pcal_set_out0((uint8_t)(init_out | PCAL_P0_TOUCH_RST_N)) != 0) return 3;

  /* Baseline PCAL6416A Port-1 input latch & verify INT# (TT_WAKE_INT_N = ui_in[3]) is HIGH (1)! */
  uint8_t pcal_int_st = 0u, pcal_in1 = 0u;
  if (i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_STATUS1, &pcal_int_st, 1u) != 0) return 3;
  if (i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_IN1,         &pcal_in1,    1u) != 0) return 3;
  if ((bio_read_ui() & UI_WAKE_INT_N_BIT) == 0u) return 3;

  /* MANDATORY HANDSHAKE: Emit 0xAA boot-ready byte at START of main() @ 1.000 Mbps! */
  uart_tx_byte(C5_BOOT_READY_BYTE);
  uart_tx_flush();

  // ---------------------------------------------------------------------------
  // STAGE 1: ESP32-C5 BFM Framed 0x8408 Reflected CRC-16 Exchange @ 1.000 Mbps (w/ RTS#/CTS#!)
  // ---------------------------------------------------------------------------
  uint8_t  c5_cmd = 0u, c5_seq = 0u;
  uint16_t c5_len = 0u;

  /* Frame 1: C5_CMD_PING (0x01) */
  if (c5_rx_frame_and_ack(&c5_cmd, &c5_seq, &c5_len) != 0 || c5_cmd != C5_CMD_PING) return 4;

  /* Frame 2: Legacy C5_CMD_BOOK_CHUNK (0x11) carrying 6B header + 16B page tile -> store in PSRAM! */
  if (c5_rx_frame_and_ack(&c5_cmd, &c5_seq, &c5_len) != 0 ||
      c5_cmd != C5_CMD_BOOK_CHUNK || c5_len != (6u + C5_TILE_BYTES)) return 4;

  const volatile uint8_t *tile_src =
      ((const volatile uint8_t *)(uintptr_t)PSRAM_UART_STAGE) + 12u;
  volatile uint32_t *ps_dst = (volatile uint32_t *)(uintptr_t)PSRAM_TILE_C5_ADDR;
  for (uint32_t w = 0u; w < C5_TILE_WORDS; w++) {
    ps_dst[w] = (uint32_t)tile_src[w * 4u + 0u] |
                ((uint32_t)tile_src[w * 4u + 1u] << 8) |
                ((uint32_t)tile_src[w * 4u + 2u] << 16) |
                ((uint32_t)tile_src[w * 4u + 3u] << 24);
  }
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  /* Frame 3: High-throughput C5_CMD_BOOK_BURST256 (0x11) w/ mid-burst RTS#/CTS# handshake -> PSRAM! */
  g_wifi_sync_active = true;
  if (c5_rx_frame_and_ack(&c5_cmd, &c5_seq, &c5_len) != 0 ||
      c5_cmd != C5_CMD_BOOK_BURST256 || c5_len != (6u + C5_BURST256_BYTES)) return 4;
  g_wifi_sync_active = false;

  const volatile uint8_t *b256_src =
      ((const volatile uint8_t *)(uintptr_t)PSRAM_UART_STAGE) + 12u;
  volatile uint32_t *ps_b256 = (volatile uint32_t *)(uintptr_t)PSRAM_BURST256_ADDR;
  for (uint32_t w = 0u; w < (C5_BURST256_BYTES / 4u); w++) {
    ps_b256[w] = (uint32_t)b256_src[w * 4u + 0u] |
                 ((uint32_t)b256_src[w * 4u + 1u] << 8) |
                 ((uint32_t)b256_src[w * 4u + 2u] << 16) |
                 ((uint32_t)b256_src[w * 4u + 3u] << 24);
  }
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  // ---------------------------------------------------------------------------
  // STAGE 2A: U_CS_DEMUX uo_out[5] = 0 -> EPD (SSD1677 FULL + FAST DIFF + UC8179 + UC8279)
  // ---------------------------------------------------------------------------
  spi_dev_select_epd();
  uint32_t qsaved = qspi_enter_realtime();
  delay_cycles(8u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  /* 2A-1: SSD1677 detect + FULL refresh + EPD_MODE_FAST differential refresh */
  epd_hw_reset();
  if (epd_detect_controller() != EPD_CTRL_SSD1677) return 5;
  epd_cmd0(0x12u);
  delay_cycles(8u);
  epd_cmd1(0x3Cu, 0xC0u);
  epd_cmd1(0x21u, 0x40u);
  psram_load_words(PSRAM_TILE_C5_ADDR, C5_TILE_WORDS);
  uint16_t c5_tile_crc = tv_crc16_ccitt_clmul((const uint8_t *)g_buf, C5_TILE_BYTES);
  epd_cmd_burst_words(0x24u, C5_TILE_WORDS);
  epd_cmd1(0x22u, 0xF7u);
  if (epd_trigger_and_wait_busy(0x20u, 0u) != 0) return 5;

  epd_cmd1(0x11u, 0x01u);
  epd_cmd_w(0x44u, 0x007F0000u);
  epd_cmd_w(0x45u, 0x01CF01DFu);
  epd_cmd_h(0x4Eu, 0x00u, 0x00u);
  epd_cmd_h(0x4Fu, 0xDFu, 0x01u);
  epd_cmd1(0x3Cu, 0xC0u);
  epd_cmd1(0x21u, 0x00u);
  psram_load_words(PSRAM_BURST256_ADDR, C5_TILE_WORDS);
  epd_cmd_burst_words(0x24u, C5_TILE_WORDS);
  psram_load_words(PSRAM_TILE_C5_ADDR, C5_TILE_WORDS);
  epd_cmd_burst_words(0x26u, C5_TILE_WORDS);
  epd_cmd1(0x22u, 0xFCu);
  if (epd_trigger_and_wait_busy(0x20u, 0u) != 0) return 5;
  epd_cmd1(0x10u, 0x03u);

  /* 2A-2: UC8179 detect + refresh */
  epd_hw_reset();
  if (epd_detect_controller() != EPD_CTRL_UC8179) return 6;
  epd_cmd_h(0x00u, 0x1Fu, 0x48u);
  epd_cmd_w(0x61u, 0x58022003u);
  epd_cmd_h(0x50u, 0x29u, 0x07u);
  epd_cmd0(0x04u);
  delay_cycles(8u);
  psram_load_words(PSRAM_TILE_BW_ADDR, TILE_WORDS);
  epd_cmd_burst_words(0x13u, TILE_WORDS);
  if (epd_trigger_and_wait_busy(0x12u, 1u) != 0) return 6;
  epd_cmd0(0x02u);
  epd_cmd1(0x07u, 0xA5u);

  /* 2A-3: UC8279 detect + post-PON PSR + 49B LUT + DSP + DRF */
  epd_hw_reset();
  if (epd_detect_controller() != EPD_CTRL_UC8279) return 7;
  epd_cmd_w(0x61u, 0x58022003u);
  epd_cmd1(0x50u, 0x97u);
  epd_cmd0(0x04u);
  delay_cycles(8u);
  epd_cmd_h(0x00u, 0x37u, 0x48u);
  uint8_t *lut = (uint8_t *)g_buf;
  for (uint32_t k = 0u; k < 48u; k++) lut[k] = (uint8_t)(((k * 19u) ^ 0x5Au) & 0xFFu);
  g_tx8[0] = (uint8_t)(((48u * 19u) ^ 0x5Au) & 0xFFu);
  epd_cmd_burst_49(0x20u);
  psram_load_words(PSRAM_TILE_BW_ADDR, TILE_WORDS);
  epd_cmd_burst_words(0x13u, TILE_WORDS);
  epd_cmd0(0x11u);
  if (epd_trigger_and_wait_busy(0x12u, 1u) != 0) return 7;
  epd_cmd0(0x02u);
  epd_cmd1(0x07u, 0xA5u);

  qspi_exit_realtime(qsaved);

  // ---------------------------------------------------------------------------
  // STAGE 2B: U_CS_DEMUX uo_out[5] = 1 -> microSD 4-Wire SPI Sector Read (Active-HIGH P0_1!)
  //   R1R8b-H1: Hirose DM3NW-SF-PEJ NC switch (J_SD.10=GND): SD_CD_N == 1 iff card inserted!
  // ---------------------------------------------------------------------------
  if (i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_IN1, &pcal_in1, 1u) != 0) return 8;
  if ((pcal_in1 & PCAL_P1_SD_CD_N) == 0u) return 8;
  if (pcal_set_out0((uint8_t)(g_pcal_out0 | PCAL_P0_SD_EN)) != 0) return 8;

  qsaved = qspi_enter_realtime();
  delay_cycles(8u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  spi_dev_select_sd();
  delay_cycles(4u);

  sd_spi_cs_high_clocks(80u, 1u);
  if (sd_spi_cmd_ncr_r1(0u, 0u, 0x95u, g_rx8, 0u, 1u) != 0x01u) { spi_dev_select_epd(); return 8; }
  if (sd_spi_cmd_ncr_r1(8u, 0x000001AAu, 0x87u, g_rx8, 4u, 1u) != 0x01u ||
      (g_rx8[2] & 0x0Fu) != 0x01u || g_rx8[3] != 0xAAu) { spi_dev_select_epd(); return 8; }

  {
    uint32_t acmd_ok = 0u;
    for (uint32_t tries = 0u; tries < 16u; tries++) {
      if (sd_spi_cmd_ncr_r1(55u, 0u, 0x65u, g_rx8, 0u, 1u) > 0x01u) break;
      uint8_t r41 = sd_spi_cmd_ncr_r1(41u, 0x40000000u, 0x77u, g_rx8, 0u, 1u);
      if (r41 == 0x00u) { acmd_ok = 1u; break; }
      if (r41 != 0x01u) break;
    }
    if (!acmd_ok) { spi_dev_select_epd(); return 8; }
  }

  if (sd_spi_cmd_ncr_r1(58u, 0u, 0xFDu, g_rx8, 4u, 1u) != 0x00u ||
      (g_rx8[0] & 0x80u) == 0u) { spi_dev_select_epd(); return 8; }
  g_txn.slow_div = 0u;

  uint32_t sec_res = sd_spi_sector_txn_hot(0x51u, 0u);
  if ((sec_res >> 16) != 0u) {
    spi_dev_select_epd();
    return 8;
  }
  const volatile uint32_t *raw512_w = (const volatile uint32_t *)(uintptr_t)PSRAM_SD_RAW512;
  if (sd_crc16_ccitt_512(raw512_w) != (uint16_t)(sec_res & 0xFFFFu)) {
    spi_dev_select_epd();
    return 8;
  }
  for (uint32_t w = 0u; w < 16u; w++) g_buf[w] = raw512_w[w];
  uint8_t *sd_rx = (uint8_t *)g_buf;
  uint16_t sd_crc16 = tv_crc16_ccitt_clmul(sd_rx, SD_READ_BYTES);

  spi_dev_select_epd();
  qspi_exit_realtime(qsaved);

  volatile uint32_t *sd_ps = (volatile uint32_t *)(uintptr_t)PSRAM_SD_SECTOR_ADDR;
  for (uint32_t w = 0u; w < 16u; w++) {
    sd_ps[w] = (uint32_t)sd_rx[w * 4u + 0u] |
               ((uint32_t)sd_rx[w * 4u + 1u] << 8) |
               ((uint32_t)sd_rx[w * 4u + 2u] << 16) |
               ((uint32_t)sd_rx[w * 4u + 3u] << 24);
  }
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  /* Cut microSD TPS22919DCKR load switch (PCAL_P0_SD_EN = 0) */
  if (pcal_set_out0((uint8_t)(g_pcal_out0 & (uint8_t)~PCAL_P0_SD_EN)) != 0) return 8;

  // ---------------------------------------------------------------------------
  // STAGE 3: Single-Master I2C0 Sensors (RX8130CE 0x32, CW2017 0x63, GT911 0x5D + ui_in[2] TOUCH_INT!)
  // ---------------------------------------------------------------------------
  uint8_t i2c_b[8];
  /* 3a. Rev K K3: Epson RX8130CE B6 RTC (0x32): CTRL1 CHGEN=0, EXT FSEL=00 (32.768 kHz FOUT), VLF check & BCD read */
  if (i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_CTRL1, 0x00u) != 0) return 9;
  if (i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_EXT,   0x00u) != 0) return 9;
  uint8_t rtc_flag = 0u;
  if (i2c_read_reg8(I2C_ADDR_RX8130CE, RX8130_REG_FLAG, &rtc_flag, 1u) != 0) return 9;
  if (rtc_flag & RX8130_FLAG_VLF) {
    static const uint8_t k_rx8130_init_bcd[7] = { 0x45u, 0x32u, 0x14u, 0x10u, 0x24u, 0x12u, 0x26u };
    if (i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_CTRL0, RX8130_CTRL0_STOP) != 0) return 9;
    if (i2c_write_buf8(I2C_ADDR_RX8130CE, RX8130_REG_SEC, k_rx8130_init_bcd, 7u) != 0) return 9;
    if (i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_FLAG,  0x00u) != 0) return 9;
    if (i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_CTRL0, 0x00u) != 0) return 9;
  } else {
    if (i2c_write_reg8(I2C_ADDR_RX8130CE, RX8130_REG_CTRL0, 0x00u) != 0) return 9;
  }
  if (i2c_read_reg8(I2C_ADDR_RX8130CE, RX8130_REG_SEC, i2c_b, 7u) != 0) return 9;
  uint8_t rtc_sec = bcd_to_bin(i2c_b[0] & 0x7Fu);
  uint8_t rtc_min = bcd_to_bin(i2c_b[1] & 0x7Fu);
  uint8_t rtc_hr  = bcd_to_bin(i2c_b[2] & 0x3Fu);
  uint8_t rtc_day = bcd_to_bin(i2c_b[4] & 0x3Fu);
  uint8_t rtc_mon = bcd_to_bin(i2c_b[5] & 0x1Fu);
  if (rtc_sec > 59u || rtc_min > 59u || rtc_hr > 23u ||
      rtc_day == 0u || rtc_day > 31u || rtc_mon == 0u || rtc_mon > 12u) return 9;

  /* 3b. CW2017 Fuel Gauge (0x63) — Unified Authentic Register Map (common_cw2017_regs.h, R1-H08!) */
  uint8_t cw_alert = 0u, cw_mode = 0u;
  if (i2c_read_reg8(I2C_ADDR_CW2017, CW2017_REG_SOC_ALERT,   &cw_alert, 1u) != 0) return 10;
  if (i2c_read_reg8(I2C_ADDR_CW2017, CW2017_REG_MODE_CONFIG, &cw_mode,  1u) != 0) return 10;
  if (i2c_read_reg8(I2C_ADDR_CW2017, CW2017_REG_BATINFO, i2c_b, 8u) != 0) return 10;
  if (((cw_alert & CW2017_CONFIG_UPDATE_FLG) == 0u) || i2c_b[0] != k_cw2017_x4p_batinfo[0]) {
    if (i2c_write_buf8(I2C_ADDR_CW2017, CW2017_REG_BATINFO,
                       k_cw2017_x4p_batinfo, CW2017_BATINFO_LEN) != 0) return 10;
    if (i2c_write_reg8(I2C_ADDR_CW2017, CW2017_REG_SOC_ALERT,
                       (uint8_t)(cw_alert | CW2017_CONFIG_UPDATE_FLG)) != 0) return 10;
    if (i2c_write_reg8(I2C_ADDR_CW2017, CW2017_REG_MODE_CONFIG, CW2017_MODE_DEFAULT) != 0) return 10;
    if (i2c_write_reg8(I2C_ADDR_CW2017, CW2017_REG_MODE_CONFIG, CW2017_MODE_RESTART) != 0) return 10;
    if (i2c_write_reg8(I2C_ADDR_CW2017, CW2017_REG_MODE_CONFIG, CW2017_MODE_NORMAL)  != 0) return 10;
  }
  if (i2c_read_reg8(I2C_ADDR_CW2017, (uint8_t)(CW2017_REG_BATINFO + 72u), i2c_b, 8u) != 0) return 10;
  if (i2c_b[7] != 0x23u) return 10;

  if (i2c_read_reg8(I2C_ADDR_CW2017, CW2017_REG_VCELL_HI, i2c_b, 3u) != 0) return 10;
  uint16_t raw14   = (uint16_t)(((uint16_t)(i2c_b[0] & 0x3Fu) << 8) | i2c_b[1]);
  uint16_t vbat_cw = (uint16_t)(((uint32_t)raw14 * 5u + 8u) >> 4);
  if (vbat_cw != 4350u || i2c_b[2] != 100u) return 10;

  /* 3c. Rev K K6: GT911 Capacitive Touch (0x5D) w/ 1-cycle direct ui_in[2] (TOUCH_INT) active-HIGH check! */
  if ((bio_read_ui() & UI_TOUCH_INT_BIT) == 0u) return 11; /* GT911 buffer ready -> TOUCH_INT HIGH! */
  if (i2c_read_reg16(I2C_ADDR_GT911, 0x814Eu, i2c_b, 1u) != 0) return 11;
  if ((i2c_b[0] & 0x91u) != 0x91u) return 11;
  if (i2c_read_reg16(I2C_ADDR_GT911, 0x8150u, i2c_b, 6u) != 0) return 11;
  if (i2c_write_reg16_u8(I2C_ADDR_GT911, 0x814Eu, 0x00u) != 0) return 11;
  delay_cycles(8u);
  if ((bio_read_ui() & UI_TOUCH_INT_BIT) != 0u) return 11; /* Clearing 0x814E drops TOUCH_INT LOW! */

  /* 3d. Verify qAdcAssist stays idle */
  if ((ADC_CFG_RES & (ADC_BUSY_BIT | ADC_DONE_BIT | ADC_FB_BIT | ADC_RES_MASK)) != 0u) return 12;
  uint16_t vbat_telem_mv = vbat_cw;

  /* 3e. Frontlight qDacPwm10 (uo_out[7]; Gamma 1.6554 @ 50% -> 325/1023) */
  uint32_t fl_duty = (1023u * FL_GAMMA_50PCT_U16 + 32767u) / 65535u;
  DAC_PWM_CFG = DAC_PWM_MAKE(1u, DAC_MODE_PWM1, fl_duty);
  uint32_t seen_hi = 0u, seen_lo = 0u, t0 = bio_cycle();
  while ((bio_cycle() - t0) < 1200u) {
    if ((DAC_PWM_CFG >> 15) & 1u) seen_hi = 1u;
    else                          seen_lo = 1u;
    if (seen_hi && seen_lo) break;
  }
  if (!seen_hi || !seen_lo) return 12;

  /* Emit compact binary telemetry check packet to testbench: 0x52 0x45 + CRCs + vbat_cw_mv + dtcm */
  uart_tx_byte(0x52u); uart_tx_byte(0x45u);
  uart_tx_byte((uint8_t)(c5_tile_crc >> 8)); uart_tx_byte((uint8_t)(c5_tile_crc & 0xFFu));
  uart_tx_byte((uint8_t)(sd_crc16 >> 8));    uart_tx_byte((uint8_t)(sd_crc16 & 0xFFu));
  uart_tx_byte((uint8_t)(vbat_telem_mv >> 8)); uart_tx_byte((uint8_t)(vbat_telem_mv & 0xFFu));
  uart_tx_byte((uint8_t)(uintptr_t)_dtcm_used);
  uart_tx_flush();

  // ---------------------------------------------------------------------------
  // STAGE 4: Rev K K2 Deep-Sleep Clock-Gate (SN74AUP1G17 <0.4us Glitch Reject +
  //          SN74LVC1G74 Y_TT 48 MHz Shutdown -> PCAL6416A Latched Async Wake!) + WDT
  // ---------------------------------------------------------------------------
  DAC_PWM_CFG = DAC_PWM_MAKE(1u, DAC_MODE_PWM1, 0u);
  delay_cycles(4u);
  if ((DAC_PWM_CFG >> 15) & 1u) return 13;

  /* Cut ALL 4 TPS22919DCKR load switches & drive TOUCH_RST_N=0 + EPD_RST_N=0 (OUT0 = 0x00 -> 210.30 uA,
   * autonomously clearing WIFI_PWR_EN=0 when !g_wifi_sync_active, masking PCAL6416A P1_7+P1_3 INT_MASK1=0x88
   * [or 0x08 when Wi-Fi ON], switching P1_3 SD_CD_N to internal 100k pull-DOWN via PULL_SEL1=0x07u while keeping
   * PULL_EN1=0x0Fu permanently enabled [R1R8c-H1/R2K8c-M1 -> 0.00 uA & 0 floating inputs!], & gating RX8130CE FOUT=0xC0 OFF!) */
  uint8_t sleep_out = g_wifi_sync_active ? (uint8_t)(g_pcal_out0 & PCAL_P0_WIFI_EN) : 0x00u;
  if (pcal_set_out0(sleep_out) != 0) return 13;
  uint8_t sleep_int_mask1 = ((sleep_out & PCAL_P0_WIFI_EN) == 0u)
                            ? (uint8_t)(PCAL_P1_C5_WAKE_N | PCAL_P1_SD_CD_N)
                            : PCAL_P1_SD_CD_N;
  if (i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_MASK1, sleep_int_mask1) != 0) return 13;
  if (i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_PULL_SEL1, 0x07u) != 0) return 13;
  /* Re-read PCAL6416A IN1 so any rail-shutdown or P1_3 pull-down transition is cleared and TT_WAKE_INT_N == 1! */
  (void)i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_STATUS1, &pcal_int_st, 1u);
  (void)i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_IN1,         &pcal_in1,    1u);
  if ((bio_read_ui() & UI_WAKE_INT_N_BIT) == 0u) return 13;

  /* Assert TT_UART_RTS_N = 1 (busy) prior to sleep announcement */
  uart_rts_busy_high();

#ifdef TTINK_COSIM_DIAG_PULSE
  /*
   * Step 4A: Emit a short ~0.21 us (~10 cycles < 0.40 us) glitch pulse on uo_out[1] (TT_SLEEP_STROBE)
   *          and prove SN74AUP1G17's 1.0 us RC glitch filter rejects it (Y_TT 48 MHz keeps running)!
   */
  uo_lo_set(UO_SLEEP_STROBE);
  __asm__ volatile("nop\nnop\nnop\nnop\nnop\nnop" ::: "memory");
  uo_lo_clr(UO_SLEEP_STROBE);
  delay_cycles(96u); /* Let 1.0 us RC settle completely back to 0 V */
#endif

  uart_tx_str("SLP\n");
  uart_tx_flush();
  delay_cycles(16u);

  /*
   * Step 4B: With WIFI_PWR_EN == 0, park TT_UART_TX (uo_out[4] = 0 via uoFunc=0) & TT_UART_RTS_N
   *          (uo_out[6] = 0) so 0.00 V sits across SN74AXC4T774 A1..A4 (0.00 uA translator drain!),
   *          arm WFE_CFG = 0x88 -> 0x80 on ui_in[3] (TT_WAKE_INT_N), assert TT_SLEEP_STROBE = 1,
   *          and enter WFE (`do_wfi()`):
   *            - ~1.5 us later, 1G17 crosses V_T+ -> 1G74 latches Q# = TT_Y_OE = 0 -> Y_TT 48 MHz STOPS!
   *            - Transient SW_PWR wake pulse on PCAL6416A P1_2 latches INT# = TT_WAKE_INT_N = 0 ->
   *              asynchronously clears 1G74 CLR# -> TT_Y_OE = 1 -> Y_TT 48 MHz RESTARTS & wakes CPU!
   *            - Immediately drive uo_out[1] = 0, restore UART TX idle-HIGH, & wait >= 4 us so 1G17 Y
   *              discharges to 0 BEFORE reading PCAL6416A IN1 releases TT_WAKE_INT_N back to 1!
   */
  const uint32_t io_cfg_slp_tx0 = (io_cfg_val & ~3u);
  uo_lo_clr(UO_UART_TX_BIO);
  IO_CFG = io_cfg_slp_tx0;
  uart_rts_ready_low();

  WFE_CFG = WFE_PIN_MASK(UI_WAKE_INT_N_BIT) | WFE_CLEAR_CAUSE;
  WFE_CFG = WFE_PIN_MASK(UI_WAKE_INT_N_BIT);
  uint32_t ts0 = bio_cycle();
  if ((bio_read_ui() & UI_WAKE_INT_N_BIT) != 0u) {
    uo_lo_set(UO_SLEEP_STROBE);
    do_wfi();
    uo_lo_clr(UO_SLEEP_STROBE);
    IO_CFG = io_cfg_val;
    uart_rts_busy_high();
    delay_cycles(192u);
  } else {
    IO_CFG = io_cfg_val;
    uart_rts_busy_high();
  }
  uint32_t ts1 = bio_cycle();
  uint32_t wfe_st = WFE_CFG;
  WFE_CFG = WFE_CLEAR_CAUSE;
  if (((wfe_st & (1u << 2)) == 0u) || ((ts1 - ts0) < 40u)) return 13;

  /* Step 4C: Read latched SW_PWR (P1_2) wake cause from PCAL6416A INT_STATUS1 (0x4D) & IN1 (0x01) -> releases INT#! */
  if (i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_STATUS1, &pcal_int_st, 1u) != 0) return 13;
  if (i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_IN1,         &pcal_in1,    1u) != 0) return 13;
  if ((pcal_int_st & PCAL_P1_BTN_PWR_N) == 0u || (pcal_in1 & PCAL_P1_BTN_PWR_N) != 0u) return 13;
  /* R1R8c-H1 / R2K8c-M1: Restore PCAL6416A PULL_SEL1 = 0x0Fu (P1_3 100k pull-UP, keeping PULL_EN1 = 0x0Fu),
   * wait >= 15 us (>= 720 cycles @ 48 MHz, > 10 RC constants of 100 kOhm * 10 pF), flush IN1 to clear any
   * 0 -> 1 transition latched during pull-up recharge, and restore INT_MASK1 = 0x00u! */
  if (i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_PULL_SEL1, 0x0Fu) != 0) return 13;
  delay_cycles(768u);
  uint8_t p13_flush_in1 = 0u;
  if (i2c_read_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_IN1,        &p13_flush_in1, 1u) != 0) return 13;
  if (i2c_write_reg8(I2C_ADDR_PCAL6416A, PCAL_REG_INT_MASK1, 0x00u) != 0) return 13;
  delay_cycles(8u);
  if ((bio_read_ui() & UI_WAKE_INT_N_BIT) == 0u) return 13; /* INT# cleanly released back HIGH! */

  /* Re-assert PERIPH_PWR_EN=1, EPD_RST_N=1 & TT_UART_RTS_N=0 (leaving WIFI_PWR_EN=0 & FOUT=0 for SW_RST pinhole test!) */
  if (pcal_set_out0((uint8_t)(PCAL_P0_PERIPH_EN | PCAL_P0_EPD_RST_N)) != 0) return 13;
  uart_rts_ready_low();

  roi_stop();

  uart_tx_str("WDT\n");
  uart_tx_flush();
  delay_cycles(16u);

  IO_CFG = io_cfg_val | IO_CFG_IO_LOCK;
  uint32_t wdt_base = WDT_EN_BIT | WDT_WIN_LO(0x01u) | WDT_WIN_HI(0x02u);
  WDT_CFG = wdt_base;
  delay_cycles(4200u);
  WDT_CFG = wdt_base | WDT_PET_BIT;

  for (;;) {
    __asm__ volatile("nop");
  }
}

__attribute__((naked))
int main(void) {
  __asm__ volatile(
    "la   t0, _ebss\n\t"
    "addi t0, t0, 3\n\t"
    "andi t0, t0, -4\n\t"
    "1:\n\t"
    "bgeu t0, sp, 2f\n\t"
    "sw   zero, 0(t0)\n\t"
    "addi t0, t0, 4\n\t"
    "j    1b\n\t"
    "2:\n\t"
    "j    reve_main_body\n\t"
  );
}
