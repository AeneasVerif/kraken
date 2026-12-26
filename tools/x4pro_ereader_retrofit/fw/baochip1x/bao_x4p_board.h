/*
 * bao_x4p_board.h — BaoInk-X4P Rev K Standalone WLCSP-71 47-Ball Pinout, INTCR0..7, Clocks & IOX API
 *
 * Matches BaoInk-X4P Rev K across all 47 physical GPIO balls (8 PA + 16 PB + 16 PC + 7 PF0..6)
 * and all 8/8 INTCR lines:
 *   - K5: Unified 4x TI TPS22919DCKR load switches (active-HIGH: 1=ON, 0=OFF, 150 Ohm QOD)
 *         with 4x 1.0 kOhm POR pulldowns (R_PERIPH_EN_PD on PA2, R_SD_EN_PD on PC9,
 *         R_TOUCH_EN_PD on PB0, R_WIFI_EN_PD on PB15) keeping V_ON <= 0.198 V < 0.35 V V_IL_max
 *         against U1 cold-POR GPIOPU=0xFFFF; FW explicitly clears GPIOPU=0 & drives 0 when OFF!
 *   - K4: 2x TI SN74AXC4T774RSVR true I_off (0.1 uA) Wi-Fi SPI & UART/control bus isolators.
 *   - K6 + K3: PF1 (U1.E4) active-LOW wired-OR AON wake (VBUS detect OR open-drain WIFI_DATA_READY
 *         via U_WIFI_LVL2 Ch4 -> Q_WIFI_ISO1 Ch2 -> PF1) for 32.768 kHz Y_C5_32K Wi-Fi 6 iTWT wake!
 *   - P14: Internal 32.768 kHz AO-RTC on Y2 (AO_CLK32K_SEL=1), PA6 spare/NC, PF0 direct BTN_PWR_SENSE_N.
 * ZERO obsolete Rev C TTIHP27a companion pins; PA5/PA6/PA7/PF0/PF1/PF4/PF5/PC6 are strictly INPUT ONLY!
 */

#ifndef BAO_X4P_BOARD_H
#define BAO_X4P_BOARD_H

#include "bao_x4p_regs.h"

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 1. Clock Constants (Baochip-1x @ 48 MHz XTAL)
 * ========================================================================= */
#define BAO_XOSC_HZ               48000000u
#define BAO_FCLK_BIO_HZ           700000000u /* 700 MHz BIO cores */
#define BAO_ACLK_CPU_HZ           350000000u /* 350 MHz VexRiscv + Timer0 */
#define BAO_PCLK_APB_HZ           43750000u  /* 43.75 MHz APB + PWM */
#define BAO_PERCLK_UDMA_HZ        99000000u  /* 99 MHz UDMA perclk (integer div only) */
#define BAO_SPI_MAX_HZ            25000000u  /* Silicon timing ceiling: T_clk >= 40 ns */
#define BAO_RTC_XTAL_HZ           32768u
#define BAO_RTC_CLK1HZ_FD_32K     0x3FFFu    /* 32768 / (2 * 16384) = 1.0000 Hz exact */
#define BAO_TICKTIMER_CLKS_1MS    (BAO_ACLK_CPU_HZ / 1000u) /* 350,000 ticks/ms */

/* Rev K Battery Spec: TW 236257 4.35 V HV-LiPo (1100 mAh / 4.18 Wh, BQ25185DLHR) */
#define BAO_BAT_NOMINAL_MV        3800u
#define BAO_BAT_FULL_MV           4350u      /* BQ25185DLHR R_ILIM_VSET=33.0k -> 4.35V */
#define BAO_BAT_EMPTY_MV          3000u      /* PA7 ADC3 divider 390k/100k: 0.612..0.888V */

/* Rev K Board 1 Hardware Feature Flags (K3 + K4 + K5 + K6 + P14) */
#define BAO_BOARD_REV_G                    1u /* Retained parity flag */
#define BAO_BOARD_REV_K                    1u /* BaoInk-X4P Rev K production spin */
#define BAO_BOARD_ALL_LOAD_SW_ACTIVE_HIGH  1u /* K5: All 4x TPS22919DCKR rails (PA2/PC9/PB0/PB15) active-HIGH 1=ON/0=OFF + 1.0k PD */
#define BAO_BOARD_PERIPH_PWR_ACTIVE_HIGH   1u /* K5: PA2 -> U_PERIPH_SW TPS22919DCKR (1=ON, 0=OFF, 1.0k PD, GPIOPU=0) */
#define BAO_BOARD_SD_PWR_ACTIVE_HIGH       1u /* K5: PC9 -> U_SD_SW TPS22919DCKR (1=ON, 0=OFF, 1.0k PD, GPIOPU=0) */
#define BAO_BOARD_TOUCH_PWR_ACTIVE_HIGH    1u /* K5: PB0 -> U_TOUCH_SW TPS22919DCKR (1=ON, 0=OFF, 1.0k PD, GPIOPU=0) */
#define BAO_BOARD_WIFI_PWR_ACTIVE_HIGH     1u /* K5: PB15 -> U_WIFI_SW TPS22919DCKR (1=ON, 0=OFF, 1.0k PD, GPIOPU=0) */
#define BAO_BOARD_WIFI_AXC4T774_IOFF_ISO   1u /* K4: 2x SN74AXC4T774RSVR true I_off (0.1 uA) Wi-Fi bus isolation */
#define BAO_BOARD_PF1_WIFI_ITWT_AON_WAKE   1u /* K6+K3: PF1 AON wake from VBUS OR WIFI_DATA_READY (32.768 kHz Y_C5_32K iTWT) */
#define BAO_BOARD_HAS_EXT_PCF8563          0u /* P14: External U_RTC dropped; internal 32.768 kHz AO-RTC (Y2) */

/* =========================================================================
 * 2. Error Codes
 * ========================================================================= */
#define BAO_OK                    0
#define BAO_ERR_INVAL            -1
#define BAO_ERR_TIMEOUT          -2
#define BAO_ERR_NACK             -3
#define BAO_ERR_TAMPER_ADDR      -4
#define BAO_ERR_DMA_UNSAFE       -5
#define BAO_ERR_NO_CARD          -6
#define BAO_ERR_IO               -7
#define BAO_ERR_ARB_DENIED       -8
#define BAO_ERR_S4_VULN_1        -9
#define BAO_ERR_CRC              -10
#define BAO_ERR_BUSY             -11
#define BAO_ERR_UNSUPPORTED      -12
#define BAO_ERR_CORRUPT          -13
#define BAO_ERR_NOT_FOUND        -14
#define BAO_ERR_LOCKED           -15
#define BAO_ERR_NOSPC            -16

/* =========================================================================
 * 3. GPIO Ports & Exact 47-Ball WLCSP-71 Standalone Rev K Pin Definitions
 * ========================================================================= */
typedef enum {
    BAO_PORT_A = 0, /* 8 balls: PA0..PA7 (PA0..PA2 share balls C6/F2/F8 with PF9..PF7) */
    BAO_PORT_B = 1, /* 16 balls: PB0..PB15 (BIO0..BIO15) */
    BAO_PORT_C = 2, /* 16 balls: PC0..PC15 (BIO16..BIO31) */
    BAO_PORT_D = 3, /* Unbonded on WLCSP-71 */
    BAO_PORT_E = 4, /* Unbonded on WLCSP-71 */
    BAO_PORT_F = 5  /* 7 dedicated AO balls: PF0..PF6 (PF7..PF9 ganged w/ PA2..PA0) */
} bao_port_t;

typedef struct {
    uint8_t port;
    uint8_t pin;
} bao_pin_t;

#define BAO_PIN(p, n) ((bao_pin_t){ (uint8_t)(p), (uint8_t)(n) })

/* Compute IOX INTCR intsel (0..81 across PA[0..7], PB[0..15], PC[0..15], PD, PE, PF[0..9]) */
static inline uint8_t bao_pin_to_intsel(bao_pin_t p) {
    switch (p.port) {
        case BAO_PORT_A: return (uint8_t)(0u  + p.pin);
        case BAO_PORT_B: return (uint8_t)(8u  + p.pin);
        case BAO_PORT_C: return (uint8_t)(24u + p.pin);
        case BAO_PORT_D: return (uint8_t)(40u + p.pin);
        case BAO_PORT_E: return (uint8_t)(56u + p.pin);
        case BAO_PORT_F: return (uint8_t)(72u + p.pin);
        default:         return 0u;
    }
}

/* Compute BIO channel index 0..31 for Port B (0..15) and Port C (16..31) */
static inline int bao_pin_to_bio(bao_pin_t p) {
    if (p.port == BAO_PORT_B && p.pin < 16u) {
        return (int)p.pin;
    }
    if (p.port == BAO_PORT_C && p.pin < 16u) {
        return (int)(16u + p.pin);
    }
    return -1;
}

/* --- Port C (16 balls: PC0..PC15 / BIO16..BIO31) --- */
#define PIN_BAO_EPD_SCLK       BAO_PIN(BAO_PORT_C, 0)  /* Ball F9: AF2 SPIM2_CLK_B / BIO16 */
#define PIN_BAO_EPD_MOSI       BAO_PIN(BAO_PORT_C, 1)  /* Ball G9: AF2 SPIM2_SD0_B / BIO17 */
#define PIN_BAO_EPD_MISO       BAO_PIN(BAO_PORT_C, 2)  /* Ball H9: AF2 SPIM2_SD1_B / BIO18 */
#define PIN_BAO_EPD_CS_N       BAO_PIN(BAO_PORT_C, 3)  /* Ball H8: AF2 SPIM2_CSN0_B / BIO19 */
#define PIN_BAO_EPD_DC_N       BAO_PIN(BAO_PORT_C, 4)  /* Ball E8: AF0 GPIO / BIO20 */
#define PIN_VBAT_SENSE_EN_N    BAO_PIN(BAO_PORT_C, 5)  /* Ball E3: AF0 GPIO active-LOW Q_VSENSE */
#define PIN_PC6_SPARE_NC       BAO_PIN(BAO_PORT_C, 6)  /* Ball F4: SPARE/NC INPUT ONLY (U_BUCK0V86.EN tied to BUCK_EN) */
#define PIN_BUCK0V86_SLEEP_EN  PIN_PC6_SPARE_NC        /* Legacy alias: non-AO PC6 MUST stay INPUT/PU=0 */
#define PIN_SD_MOSI            BAO_PIN(BAO_PORT_C, 7)  /* Ball H7: AF1 SPIM1_SD0_A */
#define PIN_SD_MISO            BAO_PIN(BAO_PORT_C, 8)  /* Ball H6: AF1 SPIM1_SD1_A */
#define PIN_SD_PWR_EN          BAO_PIN(BAO_PORT_C, 9)  /* Ball H3: Rev K K5 U_SD_SW TPS22919DCKR active-HIGH (1=ON, 0=OFF, 1.0k PD, PU=0) */
#define PIN_SD_PWR_EN_N        PIN_SD_PWR_EN           /* Legacy alias (Rev K K5: PC9 is active-HIGH SD_PWR_EN!) */
#define PIN_SD_CD_N            BAO_PIN(BAO_PORT_C, 10) /* Ball G1: AF0 GPIO — Hirose DM3NW-SF-PEJ Normally-Closed (NC) switch: 1 = card inserted, 0 = empty slot */
#define PIN_SD_CLK             BAO_PIN(BAO_PORT_C, 11) /* Ball F1: AF1 SPIM1_CLK_A */
#define PIN_SD_CS_N            BAO_PIN(BAO_PORT_C, 12) /* Ball E1: AF1 SPIM1_CSN0_A */
#define PIN_USB_SE0_PROG_N     BAO_PIN(BAO_PORT_C, 13) /* Ball D1: AF0 OPEN-DRAIN LOW / Hi-Z INPUT ONLY + EMS4000RSW.SEL + R_PROG_PU 100k */
#define PIN_BAO_EPD_RST_N      BAO_PIN(BAO_PORT_C, 14) /* Ball D2: AF0 GPIO / BIO30 */
#define PIN_EPD_BUSY           BAO_PIN(BAO_PORT_C, 15) /* Ball C2: AF0 GPIO + INTCR0 */

/* --- Port B (16 balls: PB0..PB15 / BIO0..BIO15) --- */
#define PIN_TOUCH_PWR_EN       BAO_PIN(BAO_PORT_B, 0)  /* Ball D6: Rev K K5 U_TOUCH_SW TPS22919DCKR active-HIGH (1=ON, 0=OFF, 1.0k PD, PU=0) */
#define PIN_TOUCH_PWR_EN_N     PIN_TOUCH_PWR_EN        /* Legacy alias (Rev K K5: PB0 is active-HIGH TOUCH_PWR_EN!) */
#define PIN_BAO_FL_COOL_PWM    BAO_PIN(BAO_PORT_B, 1)  /* Ball A9: AF3 PWM1[1] (2.2k PD) */
#define PIN_BAO_FL_WARM_PWM    BAO_PIN(BAO_PORT_B, 2)  /* Ball A8: AF3 PWM1[2] (2.2k PD) */
#define PIN_FL_BOOST_EN        BAO_PIN(BAO_PORT_B, 3)  /* Ball A7: AF0 GPIO dual TPS61165DRVR boost power gate EN (3.3k PD) */
#define PIN_BAO_WIFI_SPI_CLK   BAO_PIN(BAO_PORT_B, 4)  /* Ball A6: BIO4 -> U_WIFI_LVL1 Ch1 (SN74AXC4T774 A->B) -> C5 GPIO6 */
#define PIN_WIFI_SPI_CLK       PIN_BAO_WIFI_SPI_CLK    /* Short alias */
#define PIN_BAO_WIFI_SPI_MOSI  BAO_PIN(BAO_PORT_B, 5)  /* Ball A5: BIO5 -> U_WIFI_LVL1 Ch2 (SN74AXC4T774 A->B) -> C5 GPIO7 */
#define PIN_WIFI_SPI_MOSI      PIN_BAO_WIFI_SPI_MOSI   /* Short alias */
#define PIN_BAO_WIFI_SPI_MISO  BAO_PIN(BAO_PORT_B, 6)  /* Ball B5: BIO6 <- U_WIFI_LVL1 Ch3 (SN74AXC4T774 B->A) <- C5 GPIO8 */
#define PIN_WIFI_SPI_MISO      PIN_BAO_WIFI_SPI_MISO   /* Short alias */
#define PIN_BAO_WIFI_CS_N      BAO_PIN(BAO_PORT_B, 7)  /* Ball B6: BIO7 -> U_WIFI_LVL1 Ch4 (SN74AXC4T774 A->B) -> C5 GPIO10 */
#define PIN_WIFI_SPI_CS_N      PIN_BAO_WIFI_CS_N       /* Short alias */
#define PIN_BAO_WIFI_HANDSHAKE BAO_PIN(BAO_PORT_B, 8)  /* Ball B8: AF0 GPIO + INTCR1 <- U_WIFI_LVL2 Ch3 (B->A) <- C5 GPIO23 */
#define PIN_WIFI_HANDSHAKE     PIN_BAO_WIFI_HANDSHAKE  /* Short alias */
#define PIN_BAO_WIFI_DATA_READY BAO_PIN(BAO_PORT_B, 9) /* Ball C8: AF0 GPIO + INTCR2 <- U_WIFI_LVL2 Ch4 (B->A) <- C5 GPIO24 (+ Q_WIFI_ISO1 Ch2 OD -> PF1!) */
#define PIN_WIFI_DATA_READY    PIN_BAO_WIFI_DATA_READY /* Short alias */
#define PIN_BAO_WIFI_CHIP_PU   BAO_PIN(BAO_PORT_B, 10) /* Ball D8: AF0 GPIO -> Q_WIFI_ISO1 Ch1 -> C5 Pin 7 CHIP_PU */
#define PIN_WIFI_CHIP_PU       PIN_BAO_WIFI_CHIP_PU    /* Short alias */
#define PIN_I2C0_SCL           BAO_PIN(BAO_PORT_B, 11) /* Ball B9: AF1 I2C0_SCL_B 400kHz */
#define PIN_I2C0_SDA           BAO_PIN(BAO_PORT_B, 12) /* Ball C9: AF1 I2C0_SDA_B 400kHz */
#define PIN_DBG_UART2_RX       BAO_PIN(BAO_PORT_B, 13) /* Ball D9: AF1 UART2_RX_B */
#define PIN_DBG_UART2_TX       BAO_PIN(BAO_PORT_B, 14) /* Ball E9: AF1 UART2_TX_B */
#define PIN_WIFI_PWR_EN        BAO_PIN(BAO_PORT_B, 15) /* Ball G6: Rev K K5 U_WIFI_SW TPS22919DCKR active-HIGH (1=ON, 0=OFF, 1.0k PD, PU=0) */
#define PIN_WIFI_PWR_EN_N      PIN_WIFI_PWR_EN         /* Legacy alias (PB15 is active-HIGH WIFI_PWR_EN!) */

/* --- Port A (8 balls: PA0..PA7; KPC MUST stay disabled!) --- */
#define PIN_TOUCH_RST_N        BAO_PIN(BAO_PORT_A, 0)  /* Ball C6: AF0 GPIO (3.3k PD, PF9) */
#define PIN_TOUCH_INT_N        BAO_PIN(BAO_PORT_A, 1)  /* Ball F2: AF0 GPIO + INTCR3 (3.3k PD -> 0x5D) */
#define PIN_PERIPH_PWR_EN      BAO_PIN(BAO_PORT_A, 2)  /* Ball F8: Rev K K5 U_PERIPH_SW TPS22919DCKR active-HIGH (1=ON, 0=OFF, 1.0k PD, PU=0) */
#define PIN_PERIPH_RAIL_LATCH  PIN_PERIPH_PWR_EN       /* Legacy alias (Rev K K5: PA2 is active-HIGH PERIPH_PWR_EN!) */
#define PIN_BAO_ESP_UART_RX    BAO_PIN(BAO_PORT_A, 3)  /* Ball F3: AF1 UART0_RX_A <- U_WIFI_LVL2 Ch2 (B->A, 4.7k PU to VDD_3V3) */
#define PIN_ESP_UART_RX        PIN_BAO_ESP_UART_RX     /* Short alias */
#define PIN_BAO_ESP_UART_TX    BAO_PIN(BAO_PORT_A, 4)  /* Ball G3: AF1 UART0_TX_A -> U_WIFI_LVL2 Ch1 (A->B) -> C5 U0RXD */
#define PIN_ESP_UART_TX        PIN_BAO_ESP_UART_TX     /* Short alias */
#define PIN_CHG_STAT2_N        BAO_PIN(BAO_PORT_A, 5)  /* Ball C4: AF0 INPUT ONLY (BQ25185 STAT2#) */
#define PIN_PA6_SPARE_NC       BAO_PIN(BAO_PORT_A, 6)  /* Ball F6: SPARE/NC INPUT ONLY (keep INPUT/PU=0) */
#define PIN_RTC_INT_N          PIN_PA6_SPARE_NC        /* Legacy alias for PA6 */
#define PIN_VBAT_DIV_ADC       BAO_PIN(BAO_PORT_A, 7)  /* Ball D7: ADC3 (0.61-0.89V, PU off!) */

/* --- Port F (7 dedicated AO balls: PF0..PF6) --- */
#define PIN_AO_WAKE_N          BAO_PIN(BAO_PORT_F, 0)  /* Ball E2: Direct AO Wake active-LOW = BTN_PWR_SENSE_N (100k ext PU) */
#define PIN_USB_VBUS_WAKE_N    BAO_PIN(BAO_PORT_F, 1)  /* Ball E4: Rev K K6 AO Wake active-LOW wired-OR: VBUS detect (Q_PWR_NFET Ch2) OR Wi-Fi iTWT DATA_READY (Q_WIFI_ISO1 Ch2 OD, 100k ext PU) */
#define PIN_AON_VBUS_WIFI_WAKE_N PIN_USB_VBUS_WAKE_N   /* Rev K K6 descriptive alias for PF1 wired-OR VBUS + Wi-Fi iTWT wake */
#define PIN_BTN_UP_LEFT_N      BAO_PIN(BAO_PORT_F, 2)  /* Ball G4: AF0 GPIO + INTCR4 */
#define PIN_BTN_DN_RIGHT_N     BAO_PIN(BAO_PORT_F, 3)  /* Ball G2: AF0 GPIO + INTCR5 */
#define PIN_CHG_STAT1_N        BAO_PIN(BAO_PORT_F, 4)  /* Ball G5: AF0 INPUT ONLY + INTCR6 (STAT1#) */
#define PIN_CW_ALRT_N          BAO_PIN(BAO_PORT_F, 5)  /* Ball G7: AF0 INPUT ONLY (CW2017 INT_N) */
#define PIN_BTN_PWR_SENSE_N    BAO_PIN(BAO_PORT_F, 6)  /* Ball G8: AF0 GPIO + INTCR7 */

#define BAO_WLCSP71_GPIO_BALL_COUNT 47u

/* =========================================================================
 * 4. Exact 8/8 INTCR Line Assignments (IOX -> IRQ_ARRAY10 / NVIC 144)
 * ========================================================================= */
#define BAO_INTCR_EPD_BUSY         0u /* PC15 */
#define BAO_INTCR_WIFI_HANDSHAKE   1u /* PB8  */
#define BAO_INTCR_WIFI_DATA_READY  2u /* PB9  */
#define BAO_INTCR_TOUCH_INT_N      3u /* PA1  */
#define BAO_INTCR_BTN_UP_LEFT_N    4u /* PF2  */
#define BAO_INTCR_BTN_DN_RIGHT_N   5u /* PF3  */
#define BAO_INTCR_CHG_STAT1_N      6u /* PF4  */
#define BAO_INTCR_BTN_PWR_SENSE_N  7u /* PF6  */

/* =========================================================================
 * 5. IOX / GPIO Inline Helpers (With Rev E Open-Drain Input-Only Guard!)
 * ========================================================================= */

/*
 * Rev E/F/G Hardware Contention Guard (closes R3-CRIT-04 & R3-R2-CRIT-01):
 * PA5 (CHG_STAT2_N), PA6 (Rev G P14 spare/NC_PA6), PF4 (CHG_STAT1_N),
 * PF5 (CW_ALRT_N), PF0 (direct BTN_PWR_SENSE_N AO wake), PF1 (USB_VBUS_WAKE_N),
 * PA7 (ADC3), and spare non-AO PC6 (Q_B086_SLEEP removed) MUST NEVER be
 * configured as push-pull outputs!
 */
static inline bool bao_pin_is_input_only(bao_pin_t p) {
    if (p.port == BAO_PORT_A && (p.pin == 5u || p.pin == 6u || p.pin == 7u)) {
        return true;
    }
    if (p.port == BAO_PORT_F && (p.pin == 0u || p.pin == 1u || p.pin == 4u || p.pin == 5u)) {
        return true;
    }
    if (p.port == BAO_PORT_C && p.pin == 6u) {
        return true; /* Rev F R3-R2-CRIT-01: non-AO PC6 spare/NC, never drives 0.86 V buck EN */
    }
    return false;
}

/*
 * Rev F Open-Drain-Only Guard (closes REV2-C04 / R3-R2-HIGH-03b):
 * PC13 (USB_SE0_PROG_N) shares EMS4000RSW.SEL, external R_PROG_PU (100 kOhm),
 * and SW_PROG to GND. It MUST ONLY be driven LOW (OE=1, OUT=0) for timed SE0
 * or released to Hi-Z INPUT (OE=0, OUT=0, PU=0) — NEVER driven push-pull HIGH!
 */
static inline bool bao_pin_is_open_drain_only(bao_pin_t p) {
    return (p.port == BAO_PORT_C && p.pin == 13u);
}

static inline void bao_gpio_set_af(bao_pin_t p, uint32_t af) {
    uint32_t reg_idx = ((uint32_t)p.port * 2u) + ((uint32_t)p.pin >> 3);
    uint32_t shift   = ((uint32_t)p.pin & 7u) * 2u;
    uint32_t addr    = BAO_IOX_CRAFSEL(reg_idx);
    uint32_t v       = bao_mmio_read32(addr);
    v &= ~(0x3u << shift);
    v |= ((af & 0x3u) << shift);
    bao_mmio_write32(addr, v);
}

static inline void bao_gpio_set_dir(bao_pin_t p, bool is_output) {
    if (is_output && bao_pin_is_input_only(p)) {
        is_output = false; /* Hard guard against R3-CRIT-04 / R3-R2-CRIT-01 */
    }
    if (is_output && bao_pin_is_open_drain_only(p)) {
        /* REV2-C04 guard: pre-clear output latch before enabling OE so PC13 never glitches HIGH! */
        uint32_t oaddr = BAO_IOX_GPIOOUT(p.port);
        bao_mmio_write32(oaddr, bao_mmio_read32(oaddr) & ~(1u << p.pin));
    }
    uint32_t addr = BAO_IOX_GPIOOE(p.port);
    uint32_t v    = bao_mmio_read32(addr);
    if (is_output) {
        v |= (1u << p.pin);
    } else {
        v &= ~(1u << p.pin);
    }
    bao_mmio_write32(addr, v);
}

static inline void bao_gpio_write(bao_pin_t p, bool high) {
    if (bao_pin_is_input_only(p)) {
        return; /* Never drive open-drain alert/wake or spare PC6 inputs */
    }
    if (bao_pin_is_open_drain_only(p) && high) {
        /* REV2-C04 guard: NEVER drive PC13 push-pull HIGH! Release to Hi-Z input instead. */
        bao_gpio_set_dir(p, false);
        high = false;
    }
    uint32_t addr = BAO_IOX_GPIOOUT(p.port);
    uint32_t v    = bao_mmio_read32(addr);
    if (high) {
        v |= (1u << p.pin);
    } else {
        v &= ~(1u << p.pin);
    }
    bao_mmio_write32(addr, v);
}

static inline bool bao_gpio_read(bao_pin_t p) {
    uint32_t v = bao_mmio_read32(BAO_IOX_GPIOIN(p.port));
    return ((v >> p.pin) & 1u) != 0u;
}

static inline bool bao_gpio_read_out(bao_pin_t p) {
    uint32_t v = bao_mmio_read32(BAO_IOX_GPIOOUT(p.port));
    return ((v >> p.pin) & 1u) != 0u;
}

static inline void bao_gpio_set_pullup(bao_pin_t p, bool enable) {
    uint32_t addr = BAO_IOX_GPIOPU(p.port);
    uint32_t v    = bao_mmio_read32(addr);
    if (enable) {
        v |= (1u << p.pin);
    } else {
        v &= ~(1u << p.pin);
    }
    bao_mmio_write32(addr, v);
}

static inline void bao_gpio_set_schmitt(bao_pin_t p, bool enable) {
    uint32_t addr = BAO_IOX_SCHMITT(p.port);
    uint32_t v    = bao_mmio_read32(addr);
    if (enable) {
        v |= (1u << p.pin);
    } else {
        v &= ~(1u << p.pin);
    }
    bao_mmio_write32(addr, v);
}

static inline void bao_gpio_set_biosel(bao_pin_t p, bool enable) {
    int bio = bao_pin_to_bio(p);
    if (bio < 0) {
        return;
    }
    uint32_t v = bao_mmio_read32(BAO_IOX_BIOSEL);
    if (enable) {
        bao_gpio_set_af(p, BAO_IOX_AF1);
        v |= (1u << (uint32_t)bio);
    } else {
        v &= ~(1u << (uint32_t)bio);
    }
    bao_mmio_write32(BAO_IOX_BIOSEL, v);
}

static inline void bao_iox_intcr_config(uint32_t line, bao_pin_t p,
                                        uint32_t mode, bool inten, bool wkupe) {
    if (line >= 8u) {
        return;
    }
    uint32_t cfg = ((uint32_t)bao_pin_to_intsel(p) & 0x7Fu) |
                   ((mode & 0x3u) << 7) |
                   (inten ? BAO_INTCR_INTEN : 0u) |
                   (wkupe ? BAO_INTCR_WKUPE : 0u);
    bao_mmio_write32(BAO_IOX_INTCR(line), cfg);
}

static inline bool bao_iox_intfr_pending(uint32_t line) {
    if (line >= 8u) {
        return false;
    }
    /* Silicon quirk: INTFR bit order is reversed (bit0=IT7 .. bit7=IT0) */
    return (bao_mmio_read32(BAO_IOX_INTFR) & BAO_INTFR_BIT(line)) != 0u;
}

static inline void bao_iox_intfr_clear(uint32_t line) {
    if (line >= 8u) {
        return;
    }
    bao_mmio_write32(BAO_IOX_INTFR, BAO_INTFR_BIT(line));
}

/*
 * Rev K K5 Unified Active-HIGH `4x TI TPS22919DCKR` Load-Switch Driver:
 *   All 4 switched 3.3 V domains (`PA2` PERIPH_PWR_EN, `PC9` SD_PWR_EN, `PB0` TOUCH_PWR_EN,
 *   `PB15` WIFI_PWR_EN) have an external `1.0 kOhm` POR pulldown (`R_*_EN_PD`) to beat
 *   Baochip-1x's cold-reset `GPIOPU = 0xFFFF` (`<= 0.198 V < 0.35 V V_IL_max`).
 *   CRITICAL DEEP-SLEEP LEAKAGE RULE:
 *     Explicitly clears `IOX` internal pull-up (`GPIOPU = 0`) and drives push-pull `1` (ON)
 *     or `0` (OFF) so `0.00 uA` pull-up current leaks into the `1.0 kOhm` pulldown when OFF!
 */
static inline void bao_power_set_rail_tps22919(bao_pin_t rail_en_pin, bool enable_on) {
    bao_gpio_set_biosel(rail_en_pin, false);
    bao_gpio_set_af(rail_en_pin, BAO_IOX_AF0);
    bao_gpio_set_pullup(rail_en_pin, false);
    bao_gpio_write(rail_en_pin, enable_on);
    bao_gpio_set_dir(rail_en_pin, true);
}

static inline void bao_power_init_switched_rails_off(void) {
    bao_power_set_rail_tps22919(PIN_WIFI_PWR_EN,   false);
    bao_power_set_rail_tps22919(PIN_SD_PWR_EN,     false);
    bao_power_set_rail_tps22919(PIN_TOUCH_PWR_EN,  false);
    bao_power_set_rail_tps22919(PIN_PERIPH_PWR_EN, false);
}

/*
 * Rev K K4 (`2x SN74AXC4T774RSVR` True `I_off` Isolation):
 *   Parks all 9 `U1 <-> ESP32-C5` lines (`PA3/PA4` UART0 + `PB4..PB10` SPI/HANDSHAKE/DATA_READY/CHIP_PU)
 *   cleanly with `BIOSEL=0`, `AF0`, `GPIOOUT=0`, `GPIOOE=0`, `GPIOPU=0` whenever `WIFI_PWR_EN == 0`
 *   (`VCCB = VDD_3V3_WIFI = 0 V` -> `SN74AXC4T774` `I_off <= 0.1 uA` zero back-feed!).
 */
static inline void bao_wifi_park_isolated_pins_off(void) {
    const bao_pin_t wifi_pins[9] = {
        PIN_BAO_ESP_UART_RX, PIN_BAO_ESP_UART_TX,
        PIN_BAO_WIFI_SPI_CLK, PIN_BAO_WIFI_SPI_MOSI, PIN_BAO_WIFI_SPI_MISO, PIN_BAO_WIFI_CS_N,
        PIN_BAO_WIFI_HANDSHAKE, PIN_BAO_WIFI_DATA_READY, PIN_BAO_WIFI_CHIP_PU
    };
    for (size_t i = 0u; i < 9u; ++i) {
        bao_gpio_set_biosel(wifi_pins[i], false);
        bao_gpio_set_af(wifi_pins[i], BAO_IOX_AF0);
        bao_gpio_set_dir(wifi_pins[i], false);
        bao_gpio_write(wifi_pins[i], false);
        bao_gpio_set_pullup(wifi_pins[i], false);
    }
}

/*
 * Rev K K6 + K3 (`PF0` Power Button + `PF1` Wired-OR `VBUS` / `WIFI_DATA_READY` AON Wake):
 *   Configures `PF0` (`BTN_PWR_SENSE_N`, external `100 kOhm` PU) and `PF1` (`USB_VBUS_WAKE_N`,
 *   external `100 kOhm` PU, driven active-LOW by `Q_PWR_NFET` Ch2 on VBUS OR `Q_WIFI_ISO1` Ch2
 *   open-drain inverter on `BAO_WIFI_DATA_READY` during `32.768 kHz` `Y_C5_32K` Wi-Fi 6 `iTWT`!)
 *   as Schmitt-triggered Always-On wake inputs with `GPIOPU = 0` (`0.00 uA` internal pull-up draw).
 */
static inline void bao_aon_configure_wake_inputs(void) {
    bao_gpio_set_af(PIN_AO_WAKE_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_AO_WAKE_N, false);
    bao_gpio_set_pullup(PIN_AO_WAKE_N, false);
    bao_gpio_set_schmitt(PIN_AO_WAKE_N, true);

    bao_gpio_set_af(PIN_AON_VBUS_WIFI_WAKE_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_AON_VBUS_WIFI_WAKE_N, false);
    bao_gpio_set_pullup(PIN_AON_VBUS_WIFI_WAKE_N, false);
    bao_gpio_set_schmitt(PIN_AON_VBUS_WIFI_WAKE_N, true);
}

/* Compute safe UDMA SPIM divider enforcing f_sclk <= target_hz AND <= 25 MHz */
static inline uint8_t bao_spi_calc_clkdiv(uint32_t target_hz) {
    if (target_hz == 0u || target_hz > BAO_SPI_MAX_HZ) {
        target_hz = BAO_SPI_MAX_HZ;
    }
    uint32_t denom = 2u * target_hz;
    uint32_t div   = (BAO_PERCLK_UDMA_HZ + denom - 1u) / denom;
    if (div < 2u) {
        div = 2u; /* Hard silicon ceiling: 99 MHz / (2*2) = 24.75 MHz <= 25 MHz */
    }
    if (div > 255u) {
        div = 255u;
    }
    return (uint8_t)div;
}

#ifdef __cplusplus
}
#endif

#endif /* BAO_X4P_BOARD_H */
