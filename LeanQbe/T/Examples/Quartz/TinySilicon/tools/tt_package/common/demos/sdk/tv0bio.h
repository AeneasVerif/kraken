#ifndef TV0BIO_H
#define TV0BIO_H

#include <stdint.h>
#include <stddef.h>

// =============================================================================
// TV0Bio-Harvard (Variant A4 / Config S — 1,268-FF Word-0 Early-Restart Toggle)
// Hardware Memory Map & MMIO
// =============================================================================
#define FLASH_BASE      0x00000000u
#define PSRAM_BASE      0x00400000u
#define MMIO_BASE       0x00800000u
#define DTCM_BASE       0x20000000u

#define REG32(addr)     (*(volatile uint32_t *)(addr))
#define REG16(addr)     (*(volatile uint16_t *)(addr))
#define REG8(addr)      (*(volatile uint8_t  *)(addr))

#define UART_DATA       REG32(MMIO_BASE + 0x00u)
#define UART_CTRL       REG32(MMIO_BASE + 0x04u)
#define CYCLE_CNT       REG32(MMIO_BASE + 0x08u)
#define WFE_CFG         REG32(MMIO_BASE + 0x10u)
#define WFE_TARGET      REG32(MMIO_BASE + 0x14u)
#define QSPI_CACHE_CFG  REG32(MMIO_BASE + 0x20u)
#define IO_CFG          REG32(MMIO_BASE + 0x24u)
#define RAW_SPI         REG32(MMIO_BASE + 0x28u)
#define RAW_SPI8        REG8(MMIO_BASE + 0x28u)   // Pass-5D A2: sb -> 8-bit RAW_SPI when rawCsHold=1
#define RAW_SPI16       REG16(MMIO_BASE + 0x28u)  // Pass-5D A2: sh -> 16-bit LE RAW_SPI when rawCsHold=1
#define RAW_SPI32       REG32(MMIO_BASE + 0x28u)  // Pass-5D A2: sw -> 32-bit LE RAW_SPI when rawCsHold=1
#define WDT_CFG         REG32(MMIO_BASE + 0x2Cu)
#define DAC_PWM_CFG     REG32(MMIO_BASE + 0x30u)
#define ADC_CFG_RES     REG32(MMIO_BASE + 0x34u)
#define EXTI_PEND       REG32(MMIO_BASE + 0x38u)
#define SIM_ROI_CTRL    REG32(MMIO_BASE + 0x3Cu)

// QSPI_CACHE_CFG bit fields:
//   bit 11 = rxLate (incl. RAW_SPI CPHA=0)
//   bit 12 = rawCsHold (hold CS1#/CS2# LOW + sb/sh/sw width select)
//   bit 13 = earlyRestartEn (Variant A4 / Config S: reset=0 blocking word-0 fill;
//            set to 1 for software opt-in Word-0 non-aborting early-restart, ~8x
//            faster Quad 0xEB miss resume; cleared to 0 on cold & WDT warm reset)
#define QSPI_QUAD_EN       (1u << 0)
#define QSPI_SLOW_DIV      (1u << 1)
#define QSPI_RAW_EN        (1u << 2)
#define QSPI_RAW_CS2       (1u << 3)
#define QSPI_RAW_CPOL      (1u << 4)
#define QSPI_RAW_CPHA      (1u << 5)
#define QSPI_IC_MODE(m)    (((uint32_t)(m) & 3u) << 6)
#define QSPI_IC_FREEZE     (1u << 8)
#define QSPI_PREF_DIS      (1u << 9)
#define QSPI_BUSY_BIT      (1u << 10)
#define QSPI_RX_LATE       (1u << 11)
#define QSPI_RAW_CS_HOLD   (1u << 12)
#define QSPI_EARLY_RESTART (1u << 13)  // Variant A4: Word-0 non-aborting early-restart toggle (default 0)

static inline void qspi_set_early_restart(int enable) {
  uint32_t cfg = QSPI_CACHE_CFG & ~QSPI_BUSY_BIT;
  if (enable) {
    QSPI_CACHE_CFG = cfg | QSPI_EARLY_RESTART;
  } else {
    QSPI_CACHE_CFG = cfg & ~QSPI_EARLY_RESTART;
  }
}

// WFE_CFG bit fields
#define WFE_SLEEP_REQ   (1u << 0)
#define WFE_TIMER_EN    (1u << 1)
#define WFE_DEADLINE    (1u << 2)
#define WFE_CLEAR_CAUSE (1u << 3)
#define WFE_PIN_MASK(m) (((uint32_t)(m) & 0xFFu) << 4)
#define WFE_PERIOD(p)   (((uint32_t)(p) & 0xFFFFFu) << 12)

// Generalized x20 qwait modes (Pass-5D: 0xF = WAIT_UIO_HIGH; 0x3/0xB follow edgeSrcUio!)
#define QWAIT_ALIGN16       0x1u
#define QWAIT_ALIGN256      0x2u
#define QWAIT_UART_TX_READY 0x4u
#define QWAIT_UART_RX_VALID 0x8u
#define QWAIT_UI_EDGE       0x3u  // waits for ((edgeCur ^ uiPrev) & wakePinMask) != 0 || wakeCause[0]
#define QWAIT_UIO_LOW       0x7u  // waits for (~uioSync2 & effUioBioEn & bioMask) != 0 || wakeCause[0]
#define QWAIT_UI_RISE       0xBu  // waits for ((edgeCur & ~uiPrev) & wakePinMask) != 0 || wakeCause[0]
#define QWAIT_UIO_HIGH      0xFu  // Pass-5D D0: waits for (uioSync2 & effUioBioEn & bioMask) != 0 || wakeCause[0]

// IO_CFG bit fields (Pass-5D: bit 26 = edgeSrcUio, bit 27 = bioHiEn for BIO-10/BIO-11)
#define IO_CFG_ADC_FB_EN    (1u << 21)
#define IO_CFG_DAC_PWM_EN   (1u << 22)
#define IO_CFG_BIO9_EN      (1u << 23)
#define IO_CFG_UIO_IRQ_EN   (1u << 24)
#define IO_CFG_UIO_WAKE_EN  (1u << 25)
#define IO_CFG_EDGE_SRC_UIO (1u << 26)  // Pass-5D D1: route uio_in[7:0] to WfePatAon edge & qwait
#define IO_CFG_BIO_HI_EN    (1u << 27)  // Pass-5D C: route bioOut[9]->uo_out[6], bioOut[10]->uo_out[7]

// Dedicated unmasked BIO-9 / BIO-10 / BIO-11 strobe bits in x21/x22/x23 (Pass-5D C)
#define BIO9_BIT            (1u << 8)   // uo_out[5] when IO_CFG_BIO9_EN=1
#define BIO10_BIT           (1u << 9)   // uo_out[6] when IO_CFG_BIO_HI_EN=1 && adcFbEn=0
#define BIO11_BIT           (1u << 10)  // uo_out[7] when IO_CFG_BIO_HI_EN=1 && dacPwmEn=0
#define BIO_HI_KEEP_MASK    0x700u      // preserve BIO-9..11 when clearing bioOut[7:0] via bio_clr()

// DAC_PWM_CFG (+0x30) & ADC_CFG_RES (+0x34) helpers
#define DAC_MODE_SD         0u  // 10b 1st-order Sigma-Delta PDM (best <= 12 MHz or RF carrier)
#define DAC_MODE_PWM1       1u  // 10b HW PWM /1 (9.84 ENOB @ 46.875 kHz on 48 MHz, true 0..100%)
#define DAC_MODE_PWM16      2u  // 10b HW PWM /16
#define DAC_MODE_PWM256     3u  // 10b HW PWM /256
#define DAC_PWM_MAKE(en, mode, level) \
  ((((uint32_t)(en) & 1u) << 12) | (((uint32_t)(mode) & 3u) << 10) | ((uint32_t)(level) & 0x3FFu))

#define ADC_BUSY_BIT        (1u << 16)
#define ADC_DONE_BIT        (1u << 17)
#define ADC_FB_BIT          (1u << 18)
#define ADC_RES_MASK        0x1FFFu
#define ADC_CFG_MAKE(go, divSel, winSel, pinSel) \
  (((uint32_t)(go) & 1u) | (((uint32_t)(divSel) & 1u) << 1) | \
   (((uint32_t)(winSel) & 1u) << 2) | (((uint32_t)(pinSel) & 7u) << 3))

// IO_CFG helper builder (Patch 09: hardware reset default uartRxSel = 3 on ui_in[3]!)
//   uoFunc:     0=BIO[7:0], 1=BIO+UART_TX(uo[4]), 2=Status+BIO, 3=UART_TX+Status
//   uartRxSel:  ui_in bit for HW UART RX (hw default 3 = stock TT demo-board USB-UART;
//               override to 4 via io_cfg_with_uart_rx(cfg, 4u) for BIO-Bus8 / TTInk-X4P!)
//   faultInSel: ui_in bit for HW faultIn (default 5)
//   uioBioEn:   bitmask enabling BIO-Light on uio[7:0] (subject to bootPort safety mask;
//               [R87-M1] on bootPort == 00, enable uioBioEn[6]/[7] ONLY when the corresponding
//               PSRAM chip on CS1#/CS2# is unpopulated or jumper-disconnected!)
//   bioInSrc:   0=ui_in[7:0], 1=uio_in[7:0] in x21[7:0] (x21[15:8] is ALWAYS uiSync2!)
//   adcFbEn:    1=route qAdcAssist fbOut onto uo_out[6] (priority over BIO-10)
//   dacPwmEn:   1=route qDacPwm10 outQ onto uo_out[7] (priority over BIO-11)
//   bio9En:     1=route bioOut[8] (BIO-9) onto uo_out[5]
//   uioIrqEn:   1=route EXTI_PEND!=0 onto IRQ2 (mie[2])
//   uioWakeEn:  1=route uioLowSync2&extiMask onto AON WFE wake
//   edgeSrcUio: 1=route uio_in[7:0] into WfePatAon edge & qwait ([R87-M2]: after toggling
//               edgeSrcUio with wakePinMask != 0, write WFE_CFG |= WFE_CLEAR_CAUSE >= 1 cycle
//               later so the 1-cycle ui/uio bank switch never latches sticky wakeCause[1]=1!)
//   bioHiEn:    1=route bioOut[9]->uo_out[6] (BIO-10) & bioOut[10]->uo_out[7] (BIO-11)
static inline uint32_t io_cfg_make_p5d(uint32_t uoFunc, uint32_t uioBioEn,
                                       uint32_t bioInSrc, uint32_t adcFbEn,
                                       uint32_t dacPwmEn, uint32_t bio9En,
                                       uint32_t uioIrqEn, uint32_t uioWakeEn,
                                       uint32_t edgeSrcUio, uint32_t bioHiEn) {
  return (uoFunc & 3u) | (3u << 3) | (5u << 6) |
         ((uioBioEn & 0xFFu) << 9) |
         ((bioInSrc & 1u) << 17) |
         ((adcFbEn & 1u) << 21) |
         ((dacPwmEn & 1u) << 22) |
         ((bio9En & 1u) << 23) |
         ((uioIrqEn & 1u) << 24) |
         ((uioWakeEn & 1u) << 25) |
         ((edgeSrcUio & 1u) << 26) |
         ((bioHiEn & 1u) << 27);
}

static inline uint32_t io_cfg_with_uart_rx(uint32_t cfg, uint32_t uartRxSel) {
  return (cfg & ~(7u << 3)) | ((uartRxSel & 7u) << 3);
}

static inline uint32_t io_cfg_make_ex(uint32_t uoFunc, uint32_t uioBioEn,
                                      uint32_t bioInSrc, uint32_t adcFbEn,
                                      uint32_t dacPwmEn, uint32_t bio9En,
                                      uint32_t uioIrqEn, uint32_t uioWakeEn) {
  return io_cfg_make_p5d(uoFunc, uioBioEn, bioInSrc, adcFbEn, dacPwmEn, bio9En,
                         uioIrqEn, uioWakeEn, 0u, 0u);
}

static inline uint32_t io_cfg_make(uint32_t uoFunc, uint32_t uioBioEn,
                                   uint32_t bioInSrc, uint32_t bio9En,
                                   uint32_t uioIrqEn, uint32_t uioWakeEn) {
  return io_cfg_make_p5d(uoFunc, uioBioEn, bioInSrc, 0u, 0u, bio9En,
                         uioIrqEn, uioWakeEn, 0u, 0u);
}

// Pass-5D A1+A2+F RAW_SPI CS#-hold helpers (call from cached .text.hot so no Flash refill
// overwrites qspi.dataReg between store and load!).
//   rawCsHold=1: sb -> 8-bit, sh -> 16-bit LE, sw -> 32-bit LE (byte 0 in [7:0] first on wire!)
static inline uint8_t raw_spi_xfer8(uint8_t b) {
  RAW_SPI8 = b;
  return (uint8_t)RAW_SPI32;
}

static inline uint16_t raw_spi_xfer16(uint16_t h) {
  RAW_SPI16 = h;
  return (uint16_t)RAW_SPI32;
}

static inline uint32_t raw_spi_xfer32(uint32_t w) {
  RAW_SPI32 = w;
  return RAW_SPI32;
}

static inline void raw_spi_cs_release(uint32_t base_qspi_cfg) {
  QSPI_CACHE_CFG = base_qspi_cfg & ~(QSPI_BUSY_BIT | QSPI_RAW_CS_HOLD);
}

// Pause next-line I-Cache prefetcher before cycle-exact real-time hot loops so Flash CS0#
// never fires speculatively; returns saved QSPI_CACHE_CFG for qspi_exit_realtime().
// Patch 09 Early-Restart note: to pre-warm a 128 B I-Cache line before a cycle-exact
// BIO-Bus8 / RAW_SPI loop, branch from word 0 to word 31 (+124 B) of the line before
// returning so words 0..31 complete into icValid without being aborted by the next call!
static inline uint32_t qspi_enter_realtime(void) {
  uint32_t saved = QSPI_CACHE_CFG;
  QSPI_CACHE_CFG = (saved & ~QSPI_BUSY_BIT) | QSPI_PREF_DIS;
  return saved;
}

static inline void qspi_exit_realtime(uint32_t saved) {
  QSPI_CACHE_CFG = saved & ~QSPI_BUSY_BIT;
}

static inline uint32_t tv_boot_port(void) {
  return (IO_CFG >> 19) & 3u;
}

// =============================================================================
// Simulation ROI & Status Instrumentation (no-op in silicon, tapped by TBs)
// =============================================================================
static inline void roi_start(void) {
  __asm__ volatile("" ::: "memory");
  SIM_ROI_CTRL = 1u;
  __asm__ volatile("" ::: "memory");
}

static inline void roi_stop(void) {
  __asm__ volatile("" ::: "memory");
  SIM_ROI_CTRL = 2u;
  __asm__ volatile("" ::: "memory");
}

static inline void roi_mark(uint16_t id) {
  SIM_ROI_CTRL = 0x00010000u | (uint32_t)id;
}

static inline void roi_val(uint16_t v) {
  SIM_ROI_CTRL = 0x00020000u | (uint32_t)v;
}

static inline void uart_tx_byte(uint8_t b) {
  register uint32_t m __asm__("a0") = QWAIT_UART_TX_READY;
  __asm__ volatile(".word 0x00050a33" :: "r"(m) : "memory");
  UART_DATA = (uint32_t)b;
}

static inline void uart_tx_flush(void) {
  register uint32_t m __asm__("a0") = QWAIT_UART_TX_READY;
  __asm__ volatile(".word 0x00050a33" :: "r"(m) : "memory");
}

// =============================================================================
// BIO-Light Single-Cycle Register Access (x20..x25, Pass-5D 11-bit bioOut[10:0])
//   x20 (20): R = cycleCnt[31:0], W = qwait(val[3:0])
//   x21 (21): R = {extiPend[7:0], uiSync2[7:0], pinBioIn[7:0]},
//             W = masked bioOut[7:0] + UNMASKED bioOut[10:8] (BIO-11/10/9)
//   x22 (22): R = bioOut[10:0], W = masked OR-set [7:0] + UNMASKED OR-set [10:8]
//   x23 (23): R = bioOut[10:0], W = masked AND-keep [7:0] + UNMASKED AND-keep [10:8]
//   x24 (24): R/W = bioDir[7:0]
//   x25 (25): R/W = bioMask[7:0] (also masks EXTI trigger bits)
// =============================================================================
static inline uint32_t bio_cycle(void) {
  register uint32_t out __asm__("a0");
  __asm__ volatile(".word 0x000a0533" : "=r"(out) ::);
  return out;
}

static inline void bio_qwait(uint32_t mode4) {
  register uint32_t v __asm__("a0") = mode4;
  __asm__ volatile(".word 0x00050a33" :: "r"(v) : "memory");
}

static inline void bio_write(uint32_t val11) {
  register uint32_t v __asm__("a0") = val11;
  __asm__ volatile(".word 0x00050ab3" :: "r"(v) : "memory");
}

static inline void bio_set(uint32_t mask11) {
  register uint32_t v __asm__("a0") = mask11;
  __asm__ volatile(".word 0x00050b33" :: "r"(v) : "memory");
}

// [R87-L2] Note: bioOut[10:8] (BIO-11/10/9) are UNMASKED and AND-kept by bits [10:8] of keep_mask11!
// Pass BIO_HI_KEEP_MASK | (~clr_lo8 & 0xFFu) to preserve BIO-9..11 while clearing low bits,
// or (BIO_HI_KEEP_MASK & ~clr_hi) | 0xFFu to clear specific BIO-9..11 bits while preserving [7:0]!
static inline void bio_clr(uint32_t keep_mask11) {
  register uint32_t v __asm__("a0") = keep_mask11;
  __asm__ volatile(".word 0x00050bb3" :: "r"(v) : "memory");
}

static inline uint32_t bio_read_in24(void) {
  register uint32_t out __asm__("a0");
  __asm__ volatile(".word 0x000a8533" : "=r"(out) ::);
  return out;
}

static inline uint32_t bio_read_in(void) {
  return bio_read_in24() & 0xFFu;
}

static inline uint32_t bio_read_ui(void) {
  return (bio_read_in24() >> 8) & 0xFFu;
}

static inline uint32_t bio_read_exti(void) {
  return (bio_read_in24() >> 16) & 0xFFu;
}

static inline uint32_t bio_read_out(void) {
  register uint32_t out __asm__("a0");
  __asm__ volatile(".word 0x000b0533" : "=r"(out) ::);
  return out;
}

static inline void bio_set_dir(uint32_t dir) {
  register uint32_t v __asm__("a0") = dir;
  __asm__ volatile(".word 0x00050c33" :: "r"(v) : "memory");
}

static inline uint32_t bio_read_dir(void) {
  register uint32_t out __asm__("a0");
  __asm__ volatile(".word 0x000c0533" : "=r"(out) ::);
  return out;
}

static inline void bio_set_mask(uint32_t mask) {
  register uint32_t v __asm__("a0") = mask;
  __asm__ volatile(".word 0x00050cb3" :: "r"(v) : "memory");
}

// Helper: safely arm WFE pin-edge mask and clear stale wakeCause before qwait!
static inline void wfe_arm_pin_wait(uint32_t ui_pin_mask) {
  uint32_t base = WFE_PIN_MASK(ui_pin_mask);
  WFE_CFG = base | WFE_CLEAR_CAUSE;
  WFE_CFG = base;
}

// Helper: arm WFE pin-edge mask + timeout deadline escape (for qwait timeout; omits WFE_DEADLINE
// because qwait normally exits via pin event before target — use wfe_deadline_wait() for periodic
// recurring deadlinewait with wrap-safe lateArr / deadlineMissed detection per WfePatAon.lean:184).
static inline void wfe_arm_pin_wait_timeout(uint32_t ui_pin_mask, uint32_t timeout_cycles) {
  uint32_t tgt = (bio_cycle() + timeout_cycles) & 0x00FFFFFFu;
  WFE_TARGET = tgt;
  uint32_t base = WFE_PIN_MASK(ui_pin_mask) | WFE_TIMER_EN;
  WFE_CFG = base | WFE_CLEAR_CAUSE;
  WFE_CFG = base;
}

// Helper: recurring hardware deadlinewait (asserts WFE_DEADLINE bit 2 for wrap-safe lateArr detection,
// clears wakeCause only on first arm, returns sticky deadlineMissed bit [6] observed BEFORE clear).
static inline uint32_t wfe_deadline_sleep(uint32_t period_cyc, int is_first_arm) {
  uint32_t missed = (WFE_CFG >> 6) & 1u;
  uint32_t cfg = WFE_SLEEP_REQ | WFE_TIMER_EN | WFE_DEADLINE | WFE_PERIOD(period_cyc);
  if (is_first_arm) cfg |= WFE_CLEAR_CAUSE;
  WFE_CFG = cfg;
  __asm__ volatile("nop" ::: "memory"); // Track S1xS5 mandatory >=1 idle cycle after WFE wake
  return missed | ((WFE_CFG >> 6) & 1u);
}

// =============================================================================
// CSR & System Instructions
// =============================================================================
static inline uint32_t csr_read_mcycle(void) {
  uint32_t v;
  __asm__ volatile("csrr %0, 0xB00" : "=r"(v));
  return v;
}
static inline void csr_write_mstatus(uint32_t v) { __asm__ volatile("csrw 0x300, %0" :: "r"(v)); }
static inline void csr_write_mie(uint32_t v)     { __asm__ volatile("csrw 0x304, %0" :: "r"(v)); }
static inline void csr_write_mtvec(uint32_t v)   { __asm__ volatile("csrw 0x305, %0" :: "r"(v)); }
static inline void do_wfi(void) {
  __asm__ volatile("wfi\nnop" ::: "memory"); // Track S1xS5 mandatory >=1 idle cycle after WFE wake!
}
static inline void do_fence_i(void)              { __asm__ volatile("fence.i" ::: "memory"); }

static inline void delay_cycles(uint32_t n) {
  uint32_t t0 = bio_cycle();
  while ((bio_cycle() - t0) < n) {}
}

// =============================================================================
// Bitmanip / Crypto / Zicond Intrinsics (Zba + Zbb + Zbs + Zbkb + Zbkc + Zicond)
// =============================================================================
static inline uint32_t rv_clmul(uint32_t a, uint32_t b) {
  uint32_t r;
  __asm__("clmul %0, %1, %2" : "=r"(r) : "r"(a), "r"(b));
  return r;
}

static inline uint32_t rv_clmulh(uint32_t a, uint32_t b) {
  uint32_t r;
  __asm__("clmulh %0, %1, %2" : "=r"(r) : "r"(a), "r"(b));
  return r;
}

static inline uint32_t rv_brev8(uint32_t a) {
  uint32_t r;
  __asm__("brev8 %0, %1" : "=r"(r) : "r"(a));
  return r;
}

static inline uint32_t rv_rev8(uint32_t a) {
  uint32_t r;
  __asm__("rev8 %0, %1" : "=r"(r) : "r"(a));
  return r;
}

static inline uint32_t rv_zip(uint32_t a) {
  uint32_t r;
  __asm__("zip %0, %1" : "=r"(r) : "r"(a));
  return r;
}

static inline uint32_t rv_unzip(uint32_t a) {
  uint32_t r;
  __asm__("unzip %0, %1" : "=r"(r) : "r"(a));
  return r;
}

static inline uint32_t rv_pack(uint32_t lo16, uint32_t hi16) {
  uint32_t r;
  __asm__("pack %0, %1, %2" : "=r"(r) : "r"(lo16), "r"(hi16));
  return r;
}

static inline uint32_t rv_packh(uint32_t lo8, uint32_t hi8) {
  uint32_t r;
  __asm__("packh %0, %1, %2" : "=r"(r) : "r"(lo8), "r"(hi8));
  return r;
}

static inline uint32_t rv_clz(uint32_t a) {
  uint32_t r;
  __asm__("clz %0, %1" : "=r"(r) : "r"(a));
  return r;
}

static inline uint32_t rv_ctz(uint32_t a) {
  uint32_t r;
  __asm__("ctz %0, %1" : "=r"(r) : "r"(a));
  return r;
}

static inline uint32_t rv_cpop(uint32_t a) {
  uint32_t r;
  __asm__("cpop %0, %1" : "=r"(r) : "r"(a));
  return r;
}

static inline int32_t rv_min(int32_t a, int32_t b) {
  int32_t r;
  __asm__("min %0, %1, %2" : "=r"(r) : "r"(a), "r"(b));
  return r;
}

static inline int32_t rv_max(int32_t a, int32_t b) {
  int32_t r;
  __asm__("max %0, %1, %2" : "=r"(r) : "r"(a), "r"(b));
  return r;
}

static inline uint32_t rv_minu(uint32_t a, uint32_t b) {
  uint32_t r;
  __asm__("minu %0, %1, %2" : "=r"(r) : "r"(a), "r"(b));
  return r;
}

static inline uint32_t rv_maxu(uint32_t a, uint32_t b) {
  uint32_t r;
  __asm__("maxu %0, %1, %2" : "=r"(r) : "r"(a), "r"(b));
  return r;
}

static inline uint32_t rv_sh1add(uint32_t a, uint32_t b) {
  uint32_t r;
  __asm__("sh1add %0, %1, %2" : "=r"(r) : "r"(a), "r"(b));
  return r;
}

static inline uint32_t rv_sh2add(uint32_t a, uint32_t b) {
  uint32_t r;
  __asm__("sh2add %0, %1, %2" : "=r"(r) : "r"(a), "r"(b));
  return r;
}

static inline uint32_t rv_bext(uint32_t a, uint32_t bit) {
  uint32_t r;
  __asm__("bext %0, %1, %2" : "=r"(r) : "r"(a), "r"(bit));
  return r;
}

static inline uint32_t rv_czero_eqz(uint32_t val, uint32_t cond) {
  uint32_t r;
  __asm__("czero.eqz %0, %1, %2" : "=r"(r) : "r"(val), "r"(cond));
  return r;
}

static inline uint32_t rv_czero_nez(uint32_t val, uint32_t cond) {
  uint32_t r;
  __asm__("czero.nez %0, %1, %2" : "=r"(r) : "r"(val), "r"(cond));
  return r;
}

// =============================================================================
// Zbkb 1-Cycle 16-Bit IEEE 802.3 Manchester Codec
//   bit 0 -> 1 then 0 (LSB-first: bit[2i]=1, bit[2i+1]=0)
//   bit 1 -> 0 then 1 (LSB-first: bit[2i]=0, bit[2i+1]=1)
// =============================================================================
static inline uint32_t manchester_encode16(uint16_t d) {
  return rv_zip(rv_pack((uint32_t)(uint16_t)(~d), (uint32_t)d));
}

static inline int manchester_decode16(uint32_t m, uint16_t *out) {
  uint32_t u = rv_unzip(m);
  uint16_t lo = (uint16_t)(u & 0xFFFFu);
  uint16_t hi = (uint16_t)(u >> 16);
  if ((uint16_t)(lo ^ hi) != 0xFFFFu) return -1;
  *out = hi;
  return 0;
}

// =============================================================================
// Zbkc 8-Cycle CLMUL CRC Accelerators
// =============================================================================

// IEEE 802.3 CRC-32 (Ethernet FCS): poly 0x04C11DB7 (reflected 0xEDB88320)
// Verified bit-exact against zlib.crc32 across 4B-aligned and arbitrary tail lengths.
static inline uint32_t tv_crc32_clmul(const uint8_t *buf, uint32_t len) {
  const uint32_t POLY = 0x04C11DB7u;
  const uint32_t MU   = 0x04D101DFu;
  uint32_t crc = 0xFFFFFFFFu;
  uint32_t i = 0;
  while (i + 4u <= len) {
    uint32_t w = (uint32_t)buf[i] | ((uint32_t)buf[i + 1u] << 8) |
                 ((uint32_t)buf[i + 2u] << 16) | ((uint32_t)buf[i + 3u] << 24);
    uint32_t a = rv_brev8(rv_rev8(crc ^ w));
    uint32_t q = rv_clmulh(a, MU) ^ a;
    uint32_t r = rv_clmul(q, POLY);
    crc = rv_rev8(rv_brev8(r));
    i += 4u;
  }
  while (i < len) {
    uint32_t b  = (crc ^ (uint32_t)buf[i++]) & 0xFFu;
    uint32_t a8 = rv_brev8(b) & 0xFFu;
    uint32_t q8 = ((rv_clmulh(a8 << 24, MU) ^ (a8 << 24)) >> 24) & 0xFFu;
    uint32_t r  = rv_clmul(q8, POLY);
    crc = (crc >> 8) ^ rv_rev8(rv_brev8(r));
  }
  return crc ^ 0xFFFFFFFFu;
}

// USB 1.1 CRC-16 (poly x^16 + x^15 + x^2 + 1 = 0x18005, reflected 0xA001, init 0xFFFF, xorout 0xFFFF)
// Processes 2 bytes per 2x 8-cycle Zbkc CLMUL ops (MU16_32 = floor(x^32/0x18005) = 0x1FFFB).
static inline uint16_t tv_usb_crc16_clmul(const uint8_t *buf, uint32_t len) {
  const uint32_t P16     = 0x18005u;
  const uint32_t MU16_32 = 0x1FFFBu;
  const uint32_t MU16_24 = 0x001FFu;
  uint32_t crc = 0xFFFFu;
  uint32_t i = 0;
  while (i + 2u <= len) {
    uint32_t w_rev = ((rv_brev8((uint32_t)buf[i]) & 0xFFu) << 8) |
                     (rv_brev8((uint32_t)buf[i + 1u]) & 0xFFu);
    uint32_t a = crc ^ w_rev;
    uint32_t q = rv_clmul(a, MU16_32) >> 16;
    crc = rv_clmul(q, P16) & 0xFFFFu;
    i += 2u;
  }
  if (i < len) {
    uint32_t a = ((crc >> 8) ^ (rv_brev8((uint32_t)buf[i]) & 0xFFu)) & 0xFFu;
    uint32_t q = rv_clmul(a, MU16_24) >> 8;
    crc = ((crc << 8) ^ (rv_clmul(q, P16) & 0xFFFFu)) & 0xFFFFu;
  }
  uint32_t inv = (~crc) & 0xFFFFu;
  uint32_t b0 = rv_brev8((inv >> 8) & 0xFFu) & 0xFFu;
  uint32_t b1 = rv_brev8(inv & 0xFFu) & 0xFFu;
  return (uint16_t)(b0 | (b1 << 8));
}

// USB 1.1 CRC-5 over 11-bit token {ENDP[3:0], ADDR[6:0]} (LSB-first wire order, verified 2048/2048!)
static inline uint8_t tv_usb_crc5_clmul(uint16_t data11) {
  uint32_t rev16 = ((rv_brev8((uint32_t)data11 & 0xFFu) & 0xFFu) << 8) |
                   (rv_brev8(((uint32_t)data11 >> 8) & 0xFFu) & 0xFFu);
  uint32_t a   = ((rev16 >> 5) & 0x7FFu) ^ (0x1Fu << 6);
  uint32_t q   = rv_clmul(a, 0x967u) >> 11;
  uint32_t r   = rv_clmul(q, 0x25u) & 0x1Fu;
  uint32_t inv = (~r) & 0x1Fu;
  return (uint8_t)((rv_brev8(inv) >> 3) & 0x1Fu);
}

// CAN 2.0B CRC-15 (poly 0xC599, 15-bit MSB-first) via Zbkc CLMUL (1..16 bits per step!)
// Exact MU15_31 = floor(x^31 / 0xC599) = 0x1F6F4 (verified across 100 random frames).
static inline uint16_t tv_can_crc15_step_clmul(uint16_t crc, uint16_t bits_val, uint32_t n) {
  const uint32_t P15     = 0xC599u;
  const uint32_t MU15_31 = 0x1F6F4u;
  if (n == 16u) {
    uint32_t a = (((uint32_t)crc << 1) ^ (uint32_t)bits_val) & 0xFFFFu;
    uint32_t q = rv_clmul(a, MU15_31) >> 16;
    return (uint16_t)(rv_clmul(q, P15) & 0x7FFFu);
  }
  uint32_t a = (((uint32_t)crc >> (15u - n)) ^ (uint32_t)bits_val) & 0xFFFFu;
  uint32_t q = rv_clmul(a, MU15_31) >> 16;
  uint32_t r = rv_clmul(q, P15) & 0x7FFFu;
  return (uint16_t)((((uint32_t)crc << n) ^ r) & 0x7FFFu);
}

// ADS-B Mode-S 24-bit CRC (poly 0x1FFF409, MSB-first, init 0, xorout 0) via Zbkc CLMUL
// Verified 200/200 + ICAO DF17 8D4840D6202CC371C32CE0576098 -> 0x576098 (residue 0).
static inline uint32_t tv_adsb_crc24_clmul(const uint8_t *buf, uint32_t len) {
  const uint32_t P24     = 0x1FFF409u;
  const uint32_t MU24_32 = 0x0000180u;
  uint32_t crc = 0u;
  for (uint32_t i = 0; i < len; i++) {
    uint32_t a = ((crc >> 16) ^ (uint32_t)buf[i]) & 0xFFu;
    uint32_t q = (rv_clmul(a, MU24_32) >> 8) & 0xFFu;
    uint32_t r = rv_clmul(q, P24) & 0xFFFFFFu;
    crc = ((crc << 8) ^ r) & 0xFFFFFFu;
  }
  return crc;
}

// HDLC / AX.25 / APRS CRC-16-CCITT (poly 0x1021, reflected 0x8408, init 0xFFFF, xorout 0xFFFF)
// Verified 200/200 + "123456789" == 0x906E (returns wire LSB-first FCS: lo byte first, hi byte second).
static inline uint16_t tv_crc16_ccitt_clmul(const uint8_t *buf, uint32_t len) {
  const uint32_t P16C     = 0x11021u;
  const uint32_t MU16C_32 = 0x11130u;
  const uint32_t MU16C_24 = 0x00111u;
  uint32_t crc = 0xFFFFu;
  uint32_t i = 0;
  while (i + 2u <= len) {
    uint32_t w_rev = ((rv_brev8((uint32_t)buf[i]) & 0xFFu) << 8) |
                     (rv_brev8((uint32_t)buf[i + 1u]) & 0xFFu);
    uint32_t a = crc ^ w_rev;
    uint32_t q = (rv_clmul(a, MU16C_32) >> 16) & 0xFFFFu;
    crc = rv_clmul(q, P16C) & 0xFFFFu;
    i += 2u;
  }
  if (i < len) {
    uint32_t a = ((crc >> 8) ^ (rv_brev8((uint32_t)buf[i]) & 0xFFu)) & 0xFFu;
    uint32_t q = (rv_clmul(a, MU16C_24) >> 8) & 0xFFu;
    crc = ((crc << 8) ^ (rv_clmul(q, P16C) & 0xFFFFu)) & 0xFFFFu;
  }
  uint32_t inv = (~crc) & 0xFFFFu;
  uint32_t b0 = rv_brev8((inv >> 8) & 0xFFu) & 0xFFu;
  uint32_t b1 = rv_brev8(inv & 0xFFu) & 0xFFu;
  return (uint16_t)(b0 | (b1 << 8));
}

// 1-Wire Dallas/Maxim CRC-8 (poly 0x131, reflected 0x8C, init 0, xorout 0) via Zbkc CLMUL
// Verified 200/200 + DS18B20 datasheet vector 021CB801000000 -> 0xA2.
static inline uint8_t tv_ow_crc8_clmul(const uint8_t *buf, uint32_t len) {
  const uint32_t P8     = 0x131u;
  const uint32_t MU8_16 = 0x134u;
  uint32_t crc = 0u;
  for (uint32_t i = 0; i < len; i++) {
    uint32_t a = (crc ^ (rv_brev8((uint32_t)buf[i]) & 0xFFu)) & 0xFFu;
    uint32_t q = (rv_clmul(a, MU8_16) >> 8) & 0xFFu;
    crc = rv_clmul(q, P8) & 0xFFu;
  }
  return (uint8_t)(rv_brev8(crc) & 0xFFu);
}

// =============================================================================
// Minimal Freestanding Helpers
// =============================================================================
static inline void tv_memset(void *dst, uint8_t v, size_t n) {
  uint8_t *p = (uint8_t *)dst;
  for (size_t i = 0; i < n; i++) p[i] = v;
}

static inline void tv_memcpy(void *dst, const void *src, size_t n) {
  uint8_t *d = (uint8_t *)dst;
  const uint8_t *s = (const uint8_t *)src;
  for (size_t i = 0; i < n; i++) d[i] = s[i];
}

#endif // TV0BIO_H
