// =============================================================================
// BaoInk-X4P — TTIHP27a (`tt_um_tv0bio_harvard`, Pass-5D) Companion Firmware
// Wave-3 Full Closure Edition (Stages 1..7)
// =============================================================================
// Target Silicon: tt_um_tv0bio_harvard Pass-5D (1,264-FF ihp-sg13cmos5l)
// Boot Strap    : bootPort = 2'b00 (Stock TT QSPI PMOD, ui_in[7:6] = 2'b00)
// System Clock  : 48.0 MHz (QSPI / RAW_SPI SCK = 24.0 MHz w/ rxLate = 1)
// ABI Compliance: [R84-H1] (128B-aligned self-warming .text.hot <= 512 B,
//                 PREF_DIS + QSPI_BUSY drain, zero Flash/PSRAM reads during CS2#),
//                 [R87-M1] (uioBioEn = 0x00 with PSRAM CS1# + EPD CS2# populated),
//                 [R87-M2] (edgeSrcUio = 0 + WFE_CLEAR_CAUSE),
//                 [R87-L2] (BIO_HI_KEEP_MASK preserves BIO-9 TT_BAO_WAKE_N),
//                 Track S1xS5 (mandatory post-WFE nop stagger).
//
// Pin Contract (matches docs/master_pin_and_arch_contract.json pin-for-pin):
//   uio[0]   = TT_FLASH_CS0_N  (W25Q128JV Quad 0xEB + rxLate=1, T4 RO)
//   uio[1]   = TT_QSPI_SD0     (QSPI IO0 / RAW_SPI MOSI)
//   uio[2]   = TT_QSPI_SD1     (QSPI IO1 / RAW_SPI MISO / EPD half-duplex)
//   uio[3]   = TT_QSPI_SCK     (QSPI SCK / RAW_SPI SCLK @ 24.0 MHz)
//   uio[4:5] = TT_QSPI_SD2/SD3 (Flash + PSRAM Quad)
//   uio[6]   = TT_PSRAM_CS1_N  (APS6404L Quad 0xEB/0x38, uioBioEn[6]=0)
//   uio[7]   = TT_EPD_CS2_N    (RAW_SPI Mode 0 rawCsHold=1 sb/sh/sw, uioBioEn[7]=0)
//   uo_out[0]= TT_EPD_DC_N     (BIO0: 0=cmd, 1=data)
//   uo_out[1]= TT_EPD_RST_N    (BIO1: active-LOW EPD reset)
//   uo_out[2]= TT_I2C_SCL_DRV  (BIO2: active-HIGH -> 2N7002 pulls I2C0_SCL LOW)
//   uo_out[3]= TT_I2C_SDA_DRV  (BIO3: active-HIGH -> 2N7002 pulls I2C0_SDA LOW)
//   uo_out[4]= TT_TO_BAO_UART_RX (HW UART_TX, uoFunc=1, 8N1 baudDiv=8)
//   uo_out[5]= TT_BAO_WAKE_N   (BIO-9, bio9En=1, active-LOW wake to Baochip PF0)
//   uo_out[6]= TT_ADC_FB       (qAdcAssist 1b SD feedback, adcFbEn=1)
//   uo_out[7]= TT_FL_DAC_PWM   (qDacPwm10 DAC_MODE_PWM1 46.875kHz, dacPwmEn=1)
//   ui_in[0] = EPD_BUSY        (SSD1677 active-HIGH / UC8179 & UC8279 active-LOW)
//   ui_in[1] = I2C0_SDA        (Shared open-drain I2C0_SDA readback)
//   ui_in[2] = TT_ADC_IN       (qAdcAssist comparator/RC input, pinSel=2)
//   ui_in[3] = TT_WAKE_INT_N   (Active-LOW button/GT911 WFE wake)
//   ui_in[4] = BAO_TO_TT_UART_TX (HW UART_RX, uartRxSel=4, idle HIGH)
//   ui_in[5] = TT_SYS_FAULT_IN (HW faultIn, faultInSel=5, active-HIGH SafeGuard)
//   ui_in[7:6]= 2'b00          (bootPort = 00)
// =============================================================================

#include "tv0bio.h"

// -----------------------------------------------------------------------------
// Pin & Peripheral Constants
// -----------------------------------------------------------------------------
#define UO_EPD_DC_N        (1u << 0)
#define UO_EPD_RST_N       (1u << 1)
#define UO_I2C_SCL_DRV     (1u << 2)
#define UO_I2C_SDA_DRV     (1u << 3)
#define UO_BAO_WAKE_N      BIO9_BIT

#define UI_EPD_BUSY_BIT    (1u << 0)
#define UI_I2C_SDA_BIT     (1u << 1)
#define UI_WAKE_INT_N_BIT  (1u << 3)
#define UI_FAULT_IN_BIT    (1u << 5)

#define IO_CFG_IO_LOCK     (1u << 18)

#define UART_RX_OVERRUN    (1u << 10)

#define QSPI_EPD_IDLE_CFG  (QSPI_QUAD_EN | QSPI_PREF_DIS | QSPI_RX_LATE)
#define QSPI_EPD_HOLD_CFG  (QSPI_QUAD_EN | QSPI_RAW_EN | QSPI_RAW_CS2 | \
                            QSPI_PREF_DIS | QSPI_RX_LATE | QSPI_RAW_CS_HOLD)

// Fast-Mode Plus (~1 MHz) I2C half-period @ 48.0 MHz = 16 cycles (333 ns >> 40 ns RC rise)
// Override with -DI2C_HALF_CYC=60u for 400 kHz Standard Fast-Mode silicon bring-up.
#ifndef I2C_HALF_CYC
#define I2C_HALF_CYC       16u
#endif

// I2C 7-bit addresses (XTEink X4 Pro Ground Truth)
#define I2C_ADDR_BM8563    0x51u
#define I2C_ADDR_GT911     0x5Du
#define I2C_ADDR_CW2017    0x63u

// EPD panel controller IDs
#define EPD_CTRL_SSD1677   0u
#define EPD_CTRL_UC8179    1u
#define EPD_CTRL_UC8279    2u

// PSRAM page tile layout (APS6404L @ 0x0040_0000, CS1#)
#define PSRAM_TILE_BW_ADDR   (PSRAM_BASE + 0x0000u) // 64 B (16 x u32) NEW BW plane
#define PSRAM_TILE_OLD_ADDR  (PSRAM_BASE + 0x0040u) // 64 B (16 x u32) OLD RED/DTM1 + Stage 6 pushed tile
#define PSRAM_SCRATCH_ADDR   (PSRAM_BASE + 0x0100u) // 32-bit RW bookmark check (0x38/0xEB)
#define TILE_WORDS           16u
#define TILE_BYTES           64u
#define PUSH_TILE_WORDS      4u
#define PUSH_TILE_BYTES      16u
#define UC8279_LUT_BYTES     49u
#define UC8279_RMTP_BYTES    49u // 1 dummy byte + 48 OTP bytes

// Perceptual gamma 1.6554 LUT entry for 50% brightness:
//   GAMMA_TABLE[50] = round(65535 * 0.5^1.6554) = 20804
//   duty10 = (1023 * 20804 + 32767) / 65535 = 325 (~31.74% @ 46.875 kHz)
#define FL_GAMMA_50PCT_U16   20804u

// WDT_CFG (+0x2C) bit fields (Pass-5D Always-On qTimerWdtOnly)
#define WDT_EN_BIT           (1u << 0)
#define WDT_LOCK_BIT         (1u << 1)
#define WDT_WIN_LO(x)        (((uint32_t)(x) & 0xFFu) << 8)
#define WDT_WIN_HI(x)        (((uint32_t)(x) & 0xFFu) << 16)
#define WDT_PET_BIT          (1u << 24)

// Bring-up diagnostic CSR 0x7C0 bits (survive WDT warm reset, W1C!)
#define DIAG_WDT_FIRED       (1u << 0)
#define DIAG_SAFEGUARD_TRIP  (1u << 1)

// -----------------------------------------------------------------------------
// Compact Static D-TCM State (104 B static, leaving 408 B for stack in 512 B D-TCM!)
// -----------------------------------------------------------------------------
typedef struct {
  uint32_t *wbuf;    // 32-bit words in D-TCM (sent via sw / raw_spi_xfer32)
  uint8_t  *bbuf;    // trailing bytes in D-TCM (sent via sb / raw_spi_xfer8)
  uint8_t  *rxbuf;   // RX bytes in D-TCM (read via sb / raw_spi_xfer8)
  uint16_t  hval;    // optional 16-bit LE halfword (sent via sh / raw_spi_xfer16)
  uint8_t   cmd;     // 8-bit EPD command (sent with DC#=0 via sb)
  uint8_t   nwords;  // number of 32-bit words to send via sw
  uint8_t   has_h;   // 1 = send hval via sh (16-bit LE)
  uint8_t   nbytes;  // number of trailing bytes to send via sb
  uint8_t   nrx;     // number of bytes to read via sb with DC#=1
  uint8_t   pad;
} EpdTxn;

static uint32_t g_tile_buf[TILE_WORDS]; // 64 B D-TCM multi-use bounce buffer
static EpdTxn   g_txn;                  // 20 B D-TCM EPD transaction descriptor
static uint8_t  g_epd_tx[8];            //  8 B D-TCM command payload buffer
static uint8_t  g_epd_rx[8];            //  8 B D-TCM half-duplex RX buffer

extern char _dtcm_used[];

// -----------------------------------------------------------------------------
// CSR 0x7C0 (bringup_diag: [0]=wdtFired, [1]=safeguardTripped, W1C) Helpers
// -----------------------------------------------------------------------------
static inline uint32_t csr_read_7c0(void) {
  uint32_t v;
  __asm__ volatile("csrr %0, 0x7C0" : "=r"(v));
  return v;
}

static inline void csr_write_7c0(uint32_t v) {
  __asm__ volatile("csrw 0x7C0, %0" :: "r"(v) : "memory");
}

// -----------------------------------------------------------------------------
// Glitch-Free BIO Helpers ([R87-L2]: ALWAYS preserve BIO-9 TT_BAO_WAKE_N!)
// -----------------------------------------------------------------------------
static inline void uo_lo_set(uint32_t m) {
  bio_set(m & 0xFFu);
}

static inline void uo_lo_clr(uint32_t m) {
  bio_clr(BIO_HI_KEEP_MASK | (~m & 0xFFu));
}

static inline void bao_wake_assert_low(void) {
  bio_clr((BIO_HI_KEEP_MASK & ~UO_BAO_WAKE_N) | 0xFFu);
}

static inline void bao_wake_release_high(void) {
  bio_set(UO_BAO_WAKE_N);
}

// -----------------------------------------------------------------------------
// [R84-H1] Self-Warming 128B-Aligned `.text.hot` RAW_SPI EPD Engine (<= 512 B)
//   - Pass 0: dry-run touching EVERY basic block & cache line (0 CS2# activity)
//   - Pass 1: unbroken CS2# LOW hold across DC#=0 sb(cmd) -> DC#=1 sw/sh/sb/rx
//             reading ONLY from D-TCM (ZERO Flash .rodata or PSRAM fetches!)
// -----------------------------------------------------------------------------
__attribute__((noinline, aligned(128), section(".text.hot")))
static void epd_raw_txn(EpdTxn *t) {
  for (uint32_t pass = 0u; pass < 2u; pass++) {
    __asm__ volatile("" : "+r"(pass)); // anti-peeling barrier: Pass 0 warms all lines!
    uint32_t nw = pass ? (uint32_t)t->nwords : 1u;
    uint32_t hh = pass ? (uint32_t)t->has_h  : 1u;
    uint32_t nb = pass ? (uint32_t)t->nbytes : 1u;
    uint32_t nr = pass ? (uint32_t)t->nrx    : 1u;

    if (pass) {
      QSPI_CACHE_CFG = QSPI_EPD_HOLD_CFG;
      uo_lo_clr(UO_EPD_DC_N);             // D/C# = LOW (command)
      (void)raw_spi_xfer8(t->cmd);        // 8-bit command (sb)
      uo_lo_set(UO_EPD_DC_N);             // D/C# = HIGH (data)
    }

    uint32_t *wp = t->wbuf;
    for (uint32_t i = 0u; i < nw; i++) {
      if (pass) (void)raw_spi_xfer32(wp[i]);   // 32-bit LE burst (sw)
    }

    if (hh) {
      if (pass) (void)raw_spi_xfer16(t->hval); // 16-bit LE burst (sh)
    }

    uint8_t *bp = t->bbuf;
    for (uint32_t i = 0u; i < nb; i++) {
      if (pass) (void)raw_spi_xfer8(bp[i]);    // 8-bit burst (sb)
    }

    uint8_t *rp = t->rxbuf;
    for (uint32_t i = 0u; i < nr; i++) {
      if (pass) rp[i] = raw_spi_xfer8(0xFFu);  // 8-bit half-duplex RX (sb)
    }

    if (pass) {
      raw_spi_cs_release(QSPI_EPD_IDLE_CFG);
    }
  }
}

// -----------------------------------------------------------------------------
// EPD Convenience Wrappers (stage payloads in D-TCM, then call epd_raw_txn)
// -----------------------------------------------------------------------------
static void epd_cmd0(uint8_t cmd) {
  g_txn.cmd    = cmd;
  g_txn.nwords = 0u;
  g_txn.has_h  = 0u;
  g_txn.nbytes = 0u;
  g_txn.nrx    = 0u;
  epd_raw_txn(&g_txn);
}

static void epd_cmd1(uint8_t cmd, uint8_t d0) {
  g_epd_tx[0]  = d0;
  g_txn.cmd    = cmd;
  g_txn.nwords = 0u;
  g_txn.has_h  = 0u;
  g_txn.bbuf   = g_epd_tx;
  g_txn.nbytes = 1u;
  g_txn.nrx    = 0u;
  epd_raw_txn(&g_txn);
}

static void epd_cmd_h(uint8_t cmd, uint8_t d0, uint8_t d1) {
  // Uses Pass-5D A2 16-bit sh (raw_spi_xfer16): d0 sent first, then d1!
  g_txn.cmd    = cmd;
  g_txn.nwords = 0u;
  g_txn.hval   = (uint16_t)((uint16_t)d0 | ((uint16_t)d1 << 8));
  g_txn.has_h  = 1u;
  g_txn.nbytes = 0u;
  g_txn.nrx    = 0u;
  epd_raw_txn(&g_txn);
}

static void epd_cmd_h_b(uint8_t cmd, uint8_t d0, uint8_t d1, uint8_t d2) {
  // 16-bit sh (d0, d1) + 8-bit sb (d2)
  g_epd_tx[0]  = d2;
  g_txn.cmd    = cmd;
  g_txn.nwords = 0u;
  g_txn.hval   = (uint16_t)((uint16_t)d0 | ((uint16_t)d1 << 8));
  g_txn.has_h  = 1u;
  g_txn.bbuf   = g_epd_tx;
  g_txn.nbytes = 1u;
  g_txn.nrx    = 0u;
  epd_raw_txn(&g_txn);
}

static void epd_cmd_w(uint8_t cmd, uint32_t w_le) {
  g_tile_buf[0] = w_le;
  g_txn.cmd     = cmd;
  g_txn.wbuf    = g_tile_buf;
  g_txn.nwords  = 1u;
  g_txn.has_h   = 0u;
  g_txn.nbytes  = 0u;
  g_txn.nrx     = 0u;
  epd_raw_txn(&g_txn);
}

static void epd_cmd_w_b(uint8_t cmd, uint32_t w_le, uint8_t d4) {
  g_tile_buf[0] = w_le;
  g_epd_tx[0]   = d4;
  g_txn.cmd     = cmd;
  g_txn.wbuf    = g_tile_buf;
  g_txn.nwords  = 1u;
  g_txn.has_h   = 0u;
  g_txn.bbuf    = g_epd_tx;
  g_txn.nbytes  = 1u;
  g_txn.nrx     = 0u;
  epd_raw_txn(&g_txn);
}

static void epd_cmd_burst_words(uint8_t cmd, uint8_t nwords) {
  // Blasts nwords x 32-bit sw from D-TCM g_tile_buf in one unbroken CS2# frame!
  g_txn.cmd    = cmd;
  g_txn.wbuf   = g_tile_buf;
  g_txn.nwords = nwords;
  g_txn.has_h  = 0u;
  g_txn.nbytes = 0u;
  g_txn.nrx    = 0u;
  epd_raw_txn(&g_txn);
}

static void epd_cmd_burst_49(uint8_t cmd) {
  // Blasts 49 bytes (12 x 32-bit sw in g_tile_buf + 1 x 8-bit sb in g_epd_tx[0])
  // in ONE unbroken CS2# LOW frame (UC8279 49-byte LUT bank)!
  g_txn.cmd    = cmd;
  g_txn.wbuf   = g_tile_buf;
  g_txn.nwords = 12u;
  g_txn.has_h  = 0u;
  g_txn.bbuf   = g_epd_tx;
  g_txn.nbytes = 1u;
  g_txn.nrx    = 0u;
  epd_raw_txn(&g_txn);
}

static void epd_cmd_read_buf(uint8_t cmd, uint8_t *dst, uint8_t nrx) {
  g_txn.cmd    = cmd;
  g_txn.nwords = 0u;
  g_txn.has_h  = 0u;
  g_txn.nbytes = 0u;
  g_txn.rxbuf  = dst;
  g_txn.nrx    = nrx;
  epd_raw_txn(&g_txn);
}

static void epd_cmd_read(uint8_t cmd, uint8_t nrx) {
  epd_cmd_read_buf(cmd, g_epd_rx, nrx);
}

static void epd_hw_reset(void) {
  uo_lo_set(UO_EPD_RST_N);
  delay_cycles(16u);
  uo_lo_clr(UO_EPD_RST_N);
  delay_cycles(32u);
  uo_lo_set(UO_EPD_RST_N);
  delay_cycles(32u);
}

// Verify UC8279 48-byte RMTP (0xA2) OTP readback fallback:
// Reads 49 bytes (1 dummy byte + 48 MTP bytes [0x000..0x02F]) into D-TCM g_tile_buf,
// checks mtp[0] == 0xA5 (programmed MTP key), non-uniformity, and deterministic payload.
static int epd_verify_rmtp_48b(void) {
  uint8_t *rx = (uint8_t *)g_tile_buf;
  epd_cmd_read_buf(0xA2u, rx, UC8279_RMTP_BYTES);
  if (rx[1] != 0xA5u) return -1;
  uint32_t non_uniform = 0u;
  for (uint32_t k = 1u; k < 48u; k++) {
    uint8_t exp = (uint8_t)(((k * 29u) ^ 0x3Cu) & 0xFFu);
    if (rx[1u + k] != exp) return -2;
    if (rx[1u + k] != rx[1]) non_uniform = 1u;
  }
  return non_uniform ? 0 : -3;
}

// XteinkDetect panel auto-probe over RAW_SPI CS2# (FLG 0x71 + VER 0x70)
// Distinguishes SSD1677 vs UC8179 vs UC8279 per docs/x4pro_ground_truth.md §5.2
static uint32_t epd_detect_controller(void) {
  epd_cmd_read(0x71u, 1u); // FLG
  uint8_t flg = g_epd_rx[0];

  epd_cmd_read(0x70u, 5u); // VER[0..4]
  uint8_t v0 = g_epd_rx[0], v1 = g_epd_rx[1], v2 = g_epd_rx[2];
  uint8_t v3 = g_epd_rx[3], v4 = g_epd_rx[4];

  uint32_t non_uniform = (v0 != v1) || (v1 != v2) || (v2 != v3) || (v3 != v4);
  if (flg != 0x00u && flg != 0xFFu && (flg & 0x01u) && non_uniform) {
    // Dispatch table from XteinkDetect.cpp (VER[2] = LUT_VER)
    if (v2 == 0x02u || v2 == 0x03u || v2 == 0x41u || v2 == 0x42u ||
        v2 == 0x67u || v2 == 0x68u || v2 == 0x69u) {
      return EPD_CTRL_UC8279;
    }
    return EPD_CTRL_UC8179;
  }
  // Blank-VER fallback: if FLG is driven (valid non-00/FF) try 48-byte RMTP 0xA2
  if (flg != 0x00u && flg != 0xFFu && (flg & 0x01u)) {
    if (epd_verify_rmtp_48b() == 0) return EPD_CTRL_UC8279;
  }
  return EPD_CTRL_SSD1677;
}

// Hardware qwait on EPD_BUSY (ui_in[0]):
//   SSD1677: active-HIGH (wait busy==1, then qwait QWAIT_UI_EDGE for 1->0 idle!)
//   UC8179 / UC8279: active-LOW (wait busy==0, then qwait QWAIT_UI_RISE for 0->1 idle!)
static int epd_wait_busy_qwait(uint32_t is_uc_active_low) {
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

// -----------------------------------------------------------------------------
// Compact I-Cache-Friendly Open-Drain SW I2C Master on uo_out[2:3] + ui_in[1]
// Fits in <= 512 B (4 cache lines) -> zero direct-mapped I-Cache thrashing!
// -----------------------------------------------------------------------------
static inline void i2c_scl_low(void)  { uo_lo_set(UO_I2C_SCL_DRV); }
static inline void i2c_scl_high(void) { uo_lo_clr(UO_I2C_SCL_DRV); }
static inline void i2c_sda_low(void)  { uo_lo_set(UO_I2C_SDA_DRV); }
static inline void i2c_sda_high(void) { uo_lo_clr(UO_I2C_SDA_DRV); }
static inline uint32_t i2c_sda_in(void) { return (bio_read_ui() >> 1) & 1u; }

// Single unified byte-shift primitive: is_rd=0 writes tx & returns NACK (0=ACK),
// is_rd=1 reads 8 bits, sends ACK (if send_ack) or NACK, & returns read byte.
static uint32_t i2c_xfer_byte(uint8_t tx, uint32_t is_rd, uint32_t send_ack) {
  uint32_t val = 0u;
  if (is_rd) i2c_sda_high();
  for (uint32_t i = 0u; i < 8u; i++) {
    if (!is_rd) {
      if (tx & 0x80u) i2c_sda_high();
      else            i2c_sda_low();
      tx <<= 1;
    }
    delay_cycles(I2C_HALF_CYC / 2u);
    i2c_scl_high();
    delay_cycles(I2C_HALF_CYC / 2u);
    if (is_rd) val = (val << 1) | i2c_sda_in();
    delay_cycles(I2C_HALF_CYC / 2u);
    i2c_scl_low();
    delay_cycles(I2C_HALF_CYC / 2u);
  }
  if (is_rd) {
    if (send_ack) i2c_sda_low();
    else          i2c_sda_high();
  } else {
    i2c_sda_high();
  }
  delay_cycles(I2C_HALF_CYC / 2u);
  i2c_scl_high();
  delay_cycles(I2C_HALF_CYC / 2u);
  if (!is_rd) val = i2c_sda_in();
  delay_cycles(I2C_HALF_CYC / 2u);
  i2c_scl_low();
  if (is_rd) i2c_sda_high();
  delay_cycles(I2C_HALF_CYC / 2u);
  return val;
}

static void i2c_start(void) {
  i2c_sda_high();
  i2c_scl_high();
  delay_cycles(I2C_HALF_CYC);
  i2c_sda_low();
  delay_cycles(I2C_HALF_CYC);
  i2c_scl_low();
  delay_cycles(I2C_HALF_CYC / 2u);
}

static void i2c_stop(void) {
  i2c_sda_low();
  delay_cycles(I2C_HALF_CYC / 2u);
  i2c_scl_high();
  delay_cycles(I2C_HALF_CYC);
  i2c_sda_high();
  delay_cycles(I2C_HALF_CYC);
}

// Unified I2C register transaction (8-bit or 16-bit reg, read or 1-byte write)
__attribute__((noinline))
static int i2c_reg_txn(uint8_t addr7, uint16_t reg, uint32_t is_reg16,
                       uint8_t *buf, uint32_t len, uint32_t is_wr) {
  i2c_start();
  if (i2c_xfer_byte((uint8_t)(addr7 << 1), 0u, 0u)) { i2c_stop(); return -1; }
  if (is_reg16 && i2c_xfer_byte((uint8_t)(reg >> 8), 0u, 0u)) { i2c_stop(); return -2; }
  if (i2c_xfer_byte((uint8_t)(reg & 0xFFu), 0u, 0u)) { i2c_stop(); return -3; }
  if (is_wr) {
    for (uint32_t i = 0u; i < len; i++) {
      if (i2c_xfer_byte(buf[i], 0u, 0u)) { i2c_stop(); return -4; }
    }
  } else {
    i2c_start(); // Repeated START
    if (i2c_xfer_byte((uint8_t)((addr7 << 1) | 1u), 0u, 0u)) { i2c_stop(); return -5; }
    for (uint32_t i = 0u; i < len; i++) {
      buf[i] = (uint8_t)i2c_xfer_byte(0xFFu, 1u, (i + 1u) < len);
    }
  }
  i2c_stop();
  return 0;
}

static inline int i2c_read_reg8(uint8_t addr7, uint8_t reg, uint8_t *dst, uint32_t len) {
  return i2c_reg_txn(addr7, reg, 0u, dst, len, 0u);
}

static inline int i2c_read_reg16(uint8_t addr7, uint16_t reg16, uint8_t *dst, uint32_t len) {
  return i2c_reg_txn(addr7, reg16, 1u, dst, len, 0u);
}

static inline int i2c_write_reg16_u8(uint8_t addr7, uint16_t reg16, uint8_t val) {
  return i2c_reg_txn(addr7, reg16, 1u, &val, 1u, 1u);
}

static inline uint8_t bcd_to_bin(uint8_t b) {
  return (uint8_t)(((b >> 4) * 10u) + (b & 0x0Fu));
}

static void psram_load_words(uint32_t psram_addr, uint32_t nwords) {
  const volatile uint32_t *src = (const volatile uint32_t *)(uintptr_t)psram_addr;
  for (uint32_t i = 0u; i < nwords; i++) {
    g_tile_buf[i] = src[i];
  }
}

static void uart_tx_str(const char *s) {
  while (*s) {
    uart_tx_byte((uint8_t)(*s++));
  }
}

// Read CW2017 VCELL (0x02..0x03) + SOC (0x04)
static int cw2017_read_vcell_soc(uint16_t *vcell_out, uint8_t *soc_out) {
  uint8_t b[3];
  if (i2c_read_reg8(I2C_ADDR_CW2017, 0x02u, b, 3u) != 0) return -1;
  uint16_t raw14 = (uint16_t)(((uint16_t)(b[0] & 0x3Fu) << 8) | b[1]);
  *vcell_out = (uint16_t)(((uint32_t)raw14 * 5u + 8u) >> 4);
  *soc_out   = b[2];
  return 0;
}

// Launch one qAdcAssist conversion (divSel=0 /8 @ 6 MHz SD, winSel=0 1024 samples, pinSel=2)
static int adc_sample_once(uint16_t *res_out) {
  ADC_CFG_RES = ADC_CFG_MAKE(/*go=*/1u, /*divSel=*/0u, /*winSel=*/0u, /*pinSel=*/2u);
  while (ADC_CFG_RES & ADC_BUSY_BIT) {}
  uint32_t raw = ADC_CFG_RES;
  if ((raw & ADC_DONE_BIT) == 0u) return -1;
  *res_out = (uint16_t)(raw & ADC_RES_MASK);
  return 0;
}

// =============================================================================
// Main 7-Stage Autonomous E-Reader Companion Lifecycle
// =============================================================================
int main(void) {
  const uint32_t io_cfg_val = io_cfg_make_p5d(
    /*uoFunc=*/1u,      // uo_out[4] = HW UART_TX, uo_out[3:0] = BIO[3:0]
    /*uioBioEn=*/0x00u, // [R87-M1] strictly 0 on bootPort=00 w/ CS1# & CS2#
    /*bioInSrc=*/0u,    // uiSync2[7:0]
    /*adcFbEn=*/1u,     // uo_out[6] = qAdcAssist adcFbOut
    /*dacPwmEn=*/1u,    // uo_out[7] = qDacPwm10 frontlight PWM
    /*bio9En=*/1u,      // uo_out[5] = BIO-9 TT_BAO_WAKE_N
    /*uioIrqEn=*/0u,
    /*uioWakeEn=*/0u,
    /*edgeSrcUio=*/0u,  // [R87-M2]
    /*bioHiEn=*/0u
  );

  // ---------------------------------------------------------------------------
  // STAGE 7b Warm-Reset Re-Entry Path: Sticky CSR 0x7C0[0] (wdtFired) Recovery!
  // ---------------------------------------------------------------------------
  uint32_t diag0 = csr_read_7c0();
  if (diag0 & DIAG_WDT_FIRED) {
    // Immediately disable WDT (wdtLock=0, wdtPet=0) -> guarantees zero reset loops!
    WDT_CFG = 0u;
    // Restore safe BIO idle state (BIO-9=1, EPD_RST#=1, EPD_DC#=1, I2C released)
    bio_set_mask(0xFFu);
    bio_write(UO_BAO_WAKE_N | (1u << 5) | UO_EPD_RST_N | UO_EPD_DC_N);
    // Verify IO_CFG (with ioLock=1) survived WDT warm reset completely intact!
    if ((IO_CFG & 0x0FFFFFFFu) != (io_cfg_val | IO_CFG_IO_LOCK)) return 14;
    // Verify hardware WDT warm reset cleared DAC_PWM_CFG to 0 (uo_out[7] == 0 safe!)
    if (DAC_PWM_CFG != 0u) return 14;
    // Clear sticky CSR 0x7C0[0] via W1C and verify cleared!
    csr_write_7c0(DIAG_WDT_FIRED);
    if (csr_read_7c0() != 0u) return 15;
    uart_tx_str("WDT_OK\nPASS\n");
    uart_tx_flush();
    return 0;
  }

  // ---------------------------------------------------------------------------
  // STAGE 1: Cold Boot Verification, IO_CFG Init, & EPD Batch-0 Auto-Detect
  // ---------------------------------------------------------------------------
  if (tv_boot_port() != 0u) return 1;
  if (diag0 != 0u) return 1;

  // Glitch-free BIO pre-load before enabling IO_CFG
  bio_set_mask(0xFFu);
  bio_write(UO_BAO_WAKE_N | (1u << 5) | UO_EPD_RST_N | UO_EPD_DC_N);

  IO_CFG  = io_cfg_val;
  WFE_CFG = WFE_CLEAR_CAUSE;
  if ((IO_CFG & 0x0FF7FFFFu) != (io_cfg_val & 0x0FF7FFFFu)) return 2;

  roi_start();

  // Pause speculative prefetcher while running RAW_SPI EPD probe
  uint32_t qsaved = qspi_enter_realtime();
  delay_cycles(8u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  epd_hw_reset();
  uint32_t det1 = epd_detect_controller();
  if (det1 != EPD_CTRL_SSD1677) return 3;

  qspi_exit_realtime(qsaved);

  // ---------------------------------------------------------------------------
  // STAGE 2a & 3a: Nominal 3.85 V Battery, Shared I2C Sensors, Frontlight & ADC #1
  // ---------------------------------------------------------------------------
  // 2a. BM8563 RTC (0x51): read 0x02..0x04 (VL_seconds, Minutes, Hours)
  uint8_t i2c_buf[8];
  if (i2c_read_reg8(I2C_ADDR_BM8563, 0x02u, i2c_buf, 3u) != 0) return 4;
  if (i2c_buf[0] & 0x80u) return 4;
  uint8_t rtc_sec = bcd_to_bin(i2c_buf[0] & 0x7Fu);
  uint8_t rtc_min = bcd_to_bin(i2c_buf[1] & 0x7Fu);
  uint8_t rtc_hr  = bcd_to_bin(i2c_buf[2] & 0x3Fu);
  if (rtc_sec > 59u || rtc_min > 59u || rtc_hr > 23u) return 4;

  // 2b. CW2017 Fuel Gauge (0x63) — Nominal 3850 mV (raw14=12320, 78% SOC)
  uint16_t vcell_nom_mv = 0u;
  uint8_t  soc_nom      = 0u;
  if (cw2017_read_vcell_soc(&vcell_nom_mv, &soc_nom) != 0) return 5;
  if (vcell_nom_mv != 3850u || soc_nom != 78u) return 5;

  // 2c. GT911 Capacitive Touch (0x5D, 16-bit reg): 0x814E status + 0x8150 point + clear!
  if (i2c_read_reg16(I2C_ADDR_GT911, 0x814Eu, i2c_buf, 1u) != 0) return 6;
  uint8_t gt_stat = i2c_buf[0];
  if ((gt_stat & 0x80u) == 0u) return 6;
  uint8_t gt_home = (gt_stat & 0x10u) ? 1u : 0u;
  uint8_t gt_cnt  = gt_stat & 0x0Fu;
  if (gt_cnt == 0u || gt_home == 0u) return 6;

  if (i2c_read_reg16(I2C_ADDR_GT911, 0x8150u, i2c_buf, 6u) != 0) return 6;
  uint16_t raw_x = (uint16_t)((uint16_t)i2c_buf[0] | ((uint16_t)i2c_buf[1] << 8));
  uint16_t raw_y = (uint16_t)((uint16_t)i2c_buf[2] | ((uint16_t)i2c_buf[3] << 8));
  uint16_t touch_x = raw_y;
  uint16_t touch_y = (raw_x <= 479u) ? (uint16_t)(479u - raw_x) : 0u;
  if (i2c_write_reg16_u8(I2C_ADDR_GT911, 0x814Eu, 0x00u) != 0) return 6;

  // 3a. Frontlight qDacPwm10 (Gamma 1.6554 @ 50% -> duty = 325)
  uint32_t fl_duty = (1023u * FL_GAMMA_50PCT_U16 + 32767u) / 65535u;
  if (fl_duty == 0u) fl_duty = 1u;
  DAC_PWM_CFG = DAC_PWM_MAKE(1u, DAC_MODE_PWM1, fl_duty);

  uint32_t pwm_seen_hi = 0u, pwm_seen_lo = 0u;
  uint32_t t_pwm0 = bio_cycle();
  while ((bio_cycle() - t_pwm0) < 1200u) {
    if ((DAC_PWM_CFG >> 15) & 1u) pwm_seen_hi = 1u;
    else                          pwm_seen_lo = 1u;
    if (pwm_seen_hi && pwm_seen_lo) break;
  }
  if (!pwm_seen_hi || !pwm_seen_lo) return 7;

  // 3b. qAdcAssist #1 at nominal 3.85 V (V_IN = 1.925 V / 3.318 V * 1024 ≈ 594)
  uint16_t adc_res_nom = 0u;
  if (adc_sample_once(&adc_res_nom) != 0) return 8;
  if (adc_res_nom < 530u || adc_res_nom > 660u) return 8;

  // ---------------------------------------------------------------------------
  // STAGE 2b & 3b: Rev C 4.35 V HV-LiPo (TW 236257) Ceiling Verification!
  // ---------------------------------------------------------------------------
  uart_tx_str("HV\n");
  uart_tx_flush();
  delay_cycles(32u);

  // CW2017 at 4.35 V HV-LiPo ceiling: raw14 = 13920 -> 4350 mV, 100% SOC
  uint16_t vcell_hv_mv = 0u;
  uint8_t  soc_hv      = 0u;
  if (cw2017_read_vcell_soc(&vcell_hv_mv, &soc_hv) != 0) return 5;
  if (vcell_hv_mv != 4350u || soc_hv != 100u) return 5;

  // qAdcAssist #2 at 4.35 V HV-LiPo ceiling (V_IN = 2.175 V / 3.318 V * 1024 ≈ 671)
  uint16_t adc_res_hv = 0u;
  if (adc_sample_once(&adc_res_hv) != 0) return 8;
  if (adc_res_hv < 615u || adc_res_hv > 730u || adc_res_hv <= (uint16_t)(adc_res_nom + 45u)) return 8;

  // ---------------------------------------------------------------------------
  // STAGE 4: Autonomous PSRAM-to-EPD Full 3-Batch Verification (Zero Bao Wake)
  //          SSD1677 + UC8179 + UC8279 (VER[2]=0x42 + 48B RMTP 0xA2 + 49B LUT!)
  // ---------------------------------------------------------------------------
  // 4a. Verify QSPI PSRAM Quad Write (0x38) + Quad Read (0xEB) on CS1#
  REG32(PSRAM_SCRATCH_ADDR) = 0x58345052u; // "X4PR"
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  if (REG32(PSRAM_SCRATCH_ADDR) != 0x58345052u) return 9;

  // Read NEW BW page tile from PSRAM (0x0040_0000) into D-TCM & compute Zbkc CLMUL CRC-16!
  psram_load_words(PSRAM_TILE_BW_ADDR, TILE_WORDS);
  uint16_t tile_crc16 = tv_crc16_ccitt_clmul((const uint8_t *)g_tile_buf, TILE_BYTES);

  // Enter real-time RAW_SPI section (PREF_DIS=1, QSPI idle)
  qsaved = qspi_enter_realtime();
  delay_cycles(8u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  // 4b. SSD1677 Full Init + Window + 0x24 BW + 0x26 RED + 0x22 + 0x20 Master Activation
  epd_cmd0(0x12u); // SOFT_RESET
  delay_cycles(16u);
  epd_cmd1(0x18u, 0x80u);                                    // Internal temp sensor
  epd_cmd_w_b(0x0Cu, 0xC0C3C7AEu, 0x80u);                    // Booster soft-start (sw + sb)
  epd_cmd_h_b(0x01u, 0xDFu, 0x01u, 0x02u);                   // Driver output 480 gates (sh + sb)
  epd_cmd1(0x3Cu, 0xC0u);                                    // Border waveform
  epd_cmd1(0x11u, 0x01u);                                    // Data entry mode (X-inc, Y-dec)
  epd_cmd_w(0x44u, 0x031F0000u);                             // RAM X range 0..799 (sw)
  epd_cmd_w(0x45u, 0x000001DFu);                             // RAM Y range 479..0 (sw)
  epd_cmd_h(0x4Eu, 0x00u, 0x00u);                            // RAM X counter = 0 (sh)
  epd_cmd_h(0x4Fu, 0xDFu, 0x01u);                            // RAM Y counter = 479 (sh)

  psram_load_words(PSRAM_TILE_BW_ADDR, TILE_WORDS);
  epd_cmd_burst_words(0x24u, TILE_WORDS);                    // WRITE_RAM_BW (16 x sw)

  psram_load_words(PSRAM_TILE_OLD_ADDR, TILE_WORDS);
  epd_cmd_burst_words(0x26u, TILE_WORDS);                    // WRITE_RAM_RED (16 x sw)

  epd_cmd1(0x21u, 0x40u);                                    // CTRL1_BYPASS_RED
  epd_cmd1(0x22u, 0xF7u);                                    // Full GC sequence
  epd_cmd0(0x20u);                                           // MASTER_ACTIVATION
  if (epd_wait_busy_qwait(/*is_uc_active_low=*/0u) != 0) return 10;

  // 4c. Switch to Batch-1 UC8179 (VER[2] = 0x01)
  epd_cmd1(0x10u, 0x03u); // SSD1677 Deep Sleep Mode 2
  epd_hw_reset();
  uint32_t det2 = epd_detect_controller();
  if (det2 != EPD_CTRL_UC8179) return 11;

  epd_cmd_h(0x00u, 0x1Fu, 0x48u);                            // PSR (OTP B/W REG=0, sh)
  epd_cmd_w(0x61u, 0x58022003u);                             // TRES 800x600 BE (sw)
  epd_cmd_h(0x50u, 0x29u, 0x07u);                            // CDI active 2-byte (sh)
  epd_cmd0(0x04u);                                           // PON
  delay_cycles(8u);

  psram_load_words(PSRAM_TILE_OLD_ADDR, TILE_WORDS);
  epd_cmd_burst_words(0x10u, TILE_WORDS);                    // DTM1 (OLD plane, 16 x sw)

  psram_load_words(PSRAM_TILE_BW_ADDR, TILE_WORDS);
  epd_cmd_burst_words(0x13u, TILE_WORDS);                    // DTM2 (NEW plane, 16 x sw)

  epd_cmd0(0x12u);                                           // DRF (BUSY_N active-LOW!)
  if (epd_wait_busy_qwait(/*is_uc_active_low=*/1u) != 0) return 12;

  epd_cmd0(0x02u);                                           // POF
  epd_cmd1(0x07u, 0xA5u);                                    // DSLP

  // 4d. Switch to Batch-2 UC8279 (VER[2] = 0x42 + 48-byte RMTP 0xA2 + 49-byte 0x20 LUT!)
  epd_hw_reset();
  uint32_t det3 = epd_detect_controller();
  if (det3 != EPD_CTRL_UC8279) return 11;

  // Explicitly verify 48-byte RMTP (0xA2) OTP readback fallback
  if (epd_verify_rmtp_48b() != 0) return 11;

  // UC8279 X4 Pro protocol (Uc8279X4Driver.cpp): TRES -> PLL -> 1-byte CDI -> PON -> PSR AFTER PON!
  epd_cmd_w(0x61u, 0x58022003u);                             // TRES 800x600 BE (sw)
  epd_cmd1(0x30u, 0x09u);                                    // PLL (S3 stock 0x09)
  epd_cmd1(0x50u, 0x97u);                                    // CDI 1-byte ONLY (0x97)!
  epd_cmd0(0x04u);                                           // PON (reloads MTP defaults!)
  delay_cycles(8u);
  epd_cmd_h(0x00u, 0x37u, 0x48u);                            // PSR AFTER PON (REG=1 custom LUT, SHL=1)!

  // Load 49-byte UC8279 VCOM LUT bank (0x20) in ONE unbroken rawCsHold=1 CS2# burst!
  uint8_t *lut_dst = (uint8_t *)g_tile_buf;
  for (uint32_t k = 0u; k < 48u; k++) {
    lut_dst[k] = (uint8_t)(((k * 19u) ^ 0x5Au) & 0xFFu);
  }
  g_epd_tx[0] = (uint8_t)(((48u * 19u) ^ 0x5Au) & 0xFFu);
  epd_cmd_burst_49(0x20u);                                   // 0x20 VCOM LUT (49 B unbroken!)

  // Stream DTM1 (0x10) + DSP (0x11), then DTM2 (0x13) + DSP (0x11), then DRF (0x12)
  psram_load_words(PSRAM_TILE_OLD_ADDR, TILE_WORDS);
  epd_cmd_burst_words(0x10u, TILE_WORDS);                    // DTM1 (64 B)
  epd_cmd0(0x11u);                                           // DSP (Data Stop)

  psram_load_words(PSRAM_TILE_BW_ADDR, TILE_WORDS);
  epd_cmd_burst_words(0x13u, TILE_WORDS);                    // DTM2 (64 B)
  epd_cmd0(0x11u);                                           // DSP (Data Stop)

  epd_cmd0(0x12u);                                           // DRF (BUSY_N active-LOW!)
  if (epd_wait_busy_qwait(/*is_uc_active_low=*/1u) != 0) return 12;

  epd_cmd0(0x02u);                                           // POF
  epd_cmd1(0x07u, 0xA5u);                                    // DSLP
  qspi_exit_realtime(qsaved);

  // ---------------------------------------------------------------------------
  // STAGE 5: Deep-Sleep WFE (ADC_BUSY==0 drain) + Wake + Partial Refresh + Bao Handoff
  // ---------------------------------------------------------------------------
  // 5a. Verify qAdcAssist ADC_BUSY_BIT == 0 drain before sleep (tv0BioHarvard_adcBusy_blocks_sleep!)
  if (ADC_CFG_RES & ADC_BUSY_BIT) {
    ADC_CFG_RES = 0u; // clean abort
    while (ADC_CFG_RES & ADC_BUSY_BIT) {}
    return 8;
  }

  // Park frontlight PWM cleanly at level = 0 (uo_out[7] == 0!)
  DAC_PWM_CFG = DAC_PWM_MAKE(1u, DAC_MODE_PWM1, 0u);
  delay_cycles(4u);
  if ((DAC_PWM_CFG >> 15) & 1u) return 13;

  // Notify testbench we are entering clock-gated WFE sleep, then drain UART TX cleanly
  uart_tx_str("SLP\n");
  uart_tx_flush();
  delay_cycles(16u);

  // [R87-M2] Arm wakePinMask = (1 << 3) (ui_in[3] TT_WAKE_INT_N) and clear stale cause
  WFE_CFG = WFE_PIN_MASK(UI_WAKE_INT_N_BIT) | WFE_CLEAR_CAUSE;
  WFE_CFG = WFE_PIN_MASK(UI_WAKE_INT_N_BIT);

  uint32_t t_slp0 = bio_cycle();
  do_wfi(); // executes `wfi\nnop` (Track S1xS5 mandatory post-WFE stagger!)
  uint32_t t_slp1 = bio_cycle();
  uint32_t wfe_stat = WFE_CFG;
  WFE_CFG = WFE_CLEAR_CAUSE;

  uint32_t sleep_cyc = t_slp1 - t_slp0;
  if (((wfe_stat & (1u << 2)) == 0u) || (sleep_cyc < 40u)) return 14;

  // 5b. Post-wake fast partial refresh (SSD1677 differential DU!)
  DAC_PWM_CFG = DAC_PWM_MAKE(1u, DAC_MODE_PWM1, fl_duty);
  qsaved = qspi_enter_realtime();
  delay_cycles(8u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  epd_hw_reset(); // wakes back into SSD1677 mode
  epd_cmd0(0x12u);
  delay_cycles(8u);
  epd_cmd1(0x3Cu, 0xC0u);
  epd_cmd1(0x21u, 0x00u);                                    // CTRL1_NORMAL (differential!)
  // g_tile_buf still holds NEW BW tile from 4d!
  epd_cmd_burst_words(0x24u, TILE_WORDS);                    // WRITE_RAM_BW
  epd_cmd1(0x22u, 0xFCu);                                    // Fast partial DU
  epd_cmd0(0x20u);                                           // MASTER_ACTIVATION
  if (epd_wait_busy_qwait(/*is_uc_active_low=*/0u) != 0) return 14;

  qspi_exit_realtime(qsaved);
  roi_stop();

  // 5c. Pulse BIO-9 (uo_out[5] TT_BAO_WAKE_N) LOW to wake Baochip-1x PF0!
  bao_wake_assert_low();
  delay_cycles(24u);
  bao_wake_release_high();
  delay_cycles(8u);

  // 5d. Transmit structured telemetry packet over HW UART_TX (uo_out[4]) to Baochip-1x
  //     Reuses g_tile_buf (64 B in D-TCM) to keep stack usage minimal!
  //     Format (30 bytes total: 2 hdr + 27 payload + 1 XOR):
  //       [0..1]   = 0x5A, 0x4B ("ZK")
  //       [2]      = det_mask (bit0=SSD1677, bit1=UC8179, bit2=UC8279 -> 0x07)
  //       [3..5]   = rtc_hr, rtc_min, rtc_sec
  //       [6..7]   = vcell_nom_mv (BE16, 3850)
  //       [8]      = soc_nom (78)
  //       [9..10]  = touch_x (BE16)
  //       [11..12] = touch_y (BE16)
  //       [13]     = (gt_home << 4) | gt_cnt
  //       [14..15] = adc_res_nom (BE16)
  //       [16..17] = fl_duty (BE16)
  //       [18..19] = tile_crc16 (BE16)
  //       [20..21] = sleep_cyc[15:0] (BE16)
  //       [22]     = wfe_stat[7:0]
  //       [23]     = _dtcm_used[7:0]
  //       [24..25] = vcell_hv_mv (BE16, 4350)
  //       [26]     = soc_hv (100)
  //       [27..28] = adc_res_hv (BE16)
  //       [29]     = XOR checksum of payload bytes [2..28]
  uint8_t *pkt = (uint8_t *)g_tile_buf;
  pkt[0]  = (uint8_t)(((det1 == EPD_CTRL_SSD1677) ? 1u : 0u) |
                      ((det2 == EPD_CTRL_UC8179)  ? 2u : 0u) |
                      ((det3 == EPD_CTRL_UC8279)  ? 4u : 0u));
  pkt[1]  = rtc_hr;
  pkt[2]  = rtc_min;
  pkt[3]  = rtc_sec;
  pkt[4]  = (uint8_t)(vcell_nom_mv >> 8);
  pkt[5]  = (uint8_t)(vcell_nom_mv & 0xFFu);
  pkt[6]  = soc_nom;
  pkt[7]  = (uint8_t)(touch_x >> 8);
  pkt[8]  = (uint8_t)(touch_x & 0xFFu);
  pkt[9]  = (uint8_t)(touch_y >> 8);
  pkt[10] = (uint8_t)(touch_y & 0xFFu);
  pkt[11] = (uint8_t)((gt_home << 4) | (gt_cnt & 0x0Fu));
  pkt[12] = (uint8_t)(adc_res_nom >> 8);
  pkt[13] = (uint8_t)(adc_res_nom & 0xFFu);
  pkt[14] = (uint8_t)(fl_duty >> 8);
  pkt[15] = (uint8_t)(fl_duty & 0xFFu);
  pkt[16] = (uint8_t)(tile_crc16 >> 8);
  pkt[17] = (uint8_t)(tile_crc16 & 0xFFu);
  pkt[18] = (uint8_t)((sleep_cyc >> 8) & 0xFFu);
  pkt[19] = (uint8_t)(sleep_cyc & 0xFFu);
  pkt[20] = (uint8_t)(wfe_stat & 0xFFu);
  pkt[21] = (uint8_t)(uintptr_t)_dtcm_used;
  pkt[22] = (uint8_t)(vcell_hv_mv >> 8);
  pkt[23] = (uint8_t)(vcell_hv_mv & 0xFFu);
  pkt[24] = soc_hv;
  pkt[25] = (uint8_t)(adc_res_hv >> 8);
  pkt[26] = (uint8_t)(adc_res_hv & 0xFFu);

  uint8_t xsum = 0u;
  uart_tx_byte(0x5Au);
  uart_tx_byte(0x4Bu);
  for (uint32_t i = 0u; i < 27u; i++) {
    xsum ^= pkt[i];
    uart_tx_byte(pkt[i]);
  }
  uart_tx_byte(xsum);
  uart_tx_flush();

  // 5e. Wait for Baochip-1x BFM ACK byte (0xAC) on HW UART_RX (ui_in[4]) via qwait!
  bio_qwait(QWAIT_UART_RX_VALID);
  uint8_t bao_ack = (uint8_t)(UART_DATA & 0xFFu);
  if (bao_ack != 0xACu) return 15;

  // ---------------------------------------------------------------------------
  // STAGE 6: Active Dual-CPU PF5 TS3A5018 Handover + UART0 PSRAM Tile Push
  // ---------------------------------------------------------------------------
  // Signal Baochip-1x BFM to take EPD bus ownership (PF5 epd_bus_sel_bao = 1)
  // and stream an 18-byte tile packet (0x55 + 16 B tile + XOR) over UART0!
  uart_tx_str("S6\n");
  uart_tx_flush();

  uint8_t *rx_pkt = (uint8_t *)g_tile_buf;
  for (uint32_t i = 0u; i < 18u; i++) {
    bio_qwait(QWAIT_UART_RX_VALID);
    rx_pkt[i] = (uint8_t)(UART_DATA & 0xFFu);
  }
  if (UART_CTRL & UART_RX_OVERRUN) return 13;
  if (rx_pkt[0] != 0x55u) return 13;

  uint8_t rx_xor = 0u;
  for (uint32_t i = 0u; i < PUSH_TILE_BYTES; i++) {
    rx_xor ^= rx_pkt[1u + i];
  }
  if (rx_xor != rx_pkt[17]) return 13;

  // Store 16-byte pushed tile into APS6404L PSRAM @ 0x0040_0040 (CS1#)
  // while TS3A5018 (epd_bus_sel_bao = 1) keeps TTIHP27a isolated from EPD!
  volatile uint32_t *psram_dst = (volatile uint32_t *)(uintptr_t)PSRAM_TILE_OLD_ADDR;
  for (uint32_t w = 0u; w < PUSH_TILE_WORDS; w++) {
    uint32_t b0 = rx_pkt[1u + w * 4u + 0u];
    uint32_t b1 = rx_pkt[1u + w * 4u + 1u];
    uint32_t b2 = rx_pkt[1u + w * 4u + 2u];
    uint32_t b3 = rx_pkt[1u + w * 4u + 3u];
    psram_dst[w] = b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
  }
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  // Reply ACK (0x5A) on uo_out[4] -> Baochip BFM verifies PSRAM & releases PF5 = 0!
  uart_tx_byte(0x5Au);
  uart_tx_flush();

  // Clear D-TCM bounce buffer, read newly pushed tile back from PSRAM (0x0040_0040),
  // compute Zbkc CLMUL CRC-16, and autonomously blit to EPD (CS2#) once PF5 == 0!
  for (uint32_t w = 0u; w < PUSH_TILE_WORDS; w++) g_tile_buf[w] = 0u;
  psram_load_words(PSRAM_TILE_OLD_ADDR, PUSH_TILE_WORDS);
  uint16_t push_crc16 = tv_crc16_ccitt_clmul((const uint8_t *)g_tile_buf, PUSH_TILE_BYTES);

  qsaved = qspi_enter_realtime();
  delay_cycles(8u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  epd_cmd_burst_words(0x24u, PUSH_TILE_WORDS);               // WRITE_RAM_BW (16 B = 4 x sw)
  epd_cmd1(0x22u, 0xFCu);                                    // Fast partial DU
  epd_cmd0(0x20u);                                           // MASTER_ACTIVATION
  if (epd_wait_busy_qwait(/*is_uc_active_low=*/0u) != 0) return 14;
  qspi_exit_realtime(qsaved);

  // Report Stage 6 CLMUL CRC-16 to Baochip BFM: 0x53 0x36 crc_hi crc_lo xor
  uint8_t c_hi = (uint8_t)(push_crc16 >> 8);
  uint8_t c_lo = (uint8_t)(push_crc16 & 0xFFu);
  uart_tx_byte(0x53u);
  uart_tx_byte(0x36u);
  uart_tx_byte(c_hi);
  uart_tx_byte(c_lo);
  uart_tx_byte((uint8_t)(c_hi ^ c_lo));
  uart_tx_flush();

  // ---------------------------------------------------------------------------
  // STAGE 7a: SafeGuard Fault (ui_in[5] TT_SYS_FAULT_IN) & CSR 0x7C0[1] W1C
  // ---------------------------------------------------------------------------
  if ((csr_read_7c0() & (DIAG_WDT_FIRED | DIAG_SAFEGUARD_TRIP)) != 0u) return 15;
  uart_tx_str("FLT\n");
  uart_tx_flush();

  // Wait for hardware SafeGuard fault latch on CSR 0x7C0[1] (bounded timeout)
  uint32_t seen_flt = 0u;
  for (uint32_t i = 0u; i < 4000u; i++) {
    if (csr_read_7c0() & DIAG_SAFEGUARD_TRIP) {
      seen_flt = 1u;
      break;
    }
  }
  if (!seen_flt) return 15;

  // Immediately park frontlight PWM to 0 (uo_out[7] == 0!) and confirm CS2# idle
  DAC_PWM_CFG = DAC_PWM_MAKE(1u, DAC_MODE_PWM1, 0u);
  delay_cycles(4u);
  if ((DAC_PWM_CFG >> 15) & 1u) return 15;
  if (QSPI_CACHE_CFG & QSPI_RAW_EN) return 15;

  // Wait for ui_in[5] fault pulse to deassert, then clear CSR 0x7C0[1] (W1C)
  for (uint32_t i = 0u; i < 1000u; i++) {
    if ((bio_read_ui() & UI_FAULT_IN_BIT) == 0u) break;
  }
  csr_write_7c0(DIAG_SAFEGUARD_TRIP);
  if ((csr_read_7c0() & DIAG_SAFEGUARD_TRIP) != 0u) return 15;

  uart_tx_str("FLT_OK\n");
  uart_tx_flush();

  // ---------------------------------------------------------------------------
  // STAGE 7b: Windowed WDT Arm, Valid Pet, Intentional Timeout & Warm-Reset Recovery
  // ---------------------------------------------------------------------------
  uart_tx_str("WDT\n");
  uart_tx_flush();
  delay_cycles(16u);

  // Lock IO_CFG (ioLock=1) so full IO_CFG survives WDT warm reset even past crt0.S!
  IO_CFG = io_cfg_val | IO_CFG_IO_LOCK;

  // Arm windowed WDT: wdtEn=1, wdtLock=0, winLo=0x01 (4096 cyc), winHi=0x02 (12288 cyc)
  uint32_t wdt_base = WDT_EN_BIT | WDT_WIN_LO(0x01u) | WDT_WIN_HI(0x02u);
  WDT_CFG = wdt_base;

  // Verify valid in-window pet (~4200 cycles > 4096 winLo and < 12288 winHi) does NOT trip!
  delay_cycles(4200u);
  WDT_CFG = wdt_base | WDT_PET_BIT;

  // Intentionally let windowed WDT expire once (~12288 cycles) -> triggers hardware warm reset!
  // On re-entry at top of main(), CSR 0x7C0[0] (wdtFired == 1) takes the recovery exit path.
  for (;;) {
    __asm__ volatile("nop");
  }
}
