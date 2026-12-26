/*
 * c5_tt_boot_mux.h — ESP32-C5HF4 Rev K Cold-Boot TTIHP27a Tile-Mux Selector, LP_CLKRST 32.768 kHz
 *                    iTWT Slow-Clock, Hardware UART0 CTS Flow Control, Host Wake, LEDC Frontlight,
 *                    Hardware Watchdog & Fail-Closed Wi-Fi 6 / ESP-Hosted Bridge
 *
 * Target Board : TTInk-X4P & BaoInk-X4P Rev K (ESP32-C5HF4-V1.2 QFN-48, 4 MB Flash, 384 KiB HP SRAM)
 * Pin Contract : Matches docs/rev_e_pin_contracts.json (Rev K) & VERIFIED_IC_PINOUT_ORACLE.md 1:1
 * Target Arch  : ESP32-C5 RISC-V RV32IMAC (240 MHz CPU, 48.000 MHz XTAL ONLY!)
 * Reg Map Ref  : docs/datasheets/esp32c5_soc_reg_reference.md (official esp-idf esp32c5/register/soc/)
 *
 * Rev K Hardware Architecture & Pin Contract Updates (S2, K1..K6):
 *   - GPIO0  (Pin 9) : C5_XTAL_32K_P (B2: 32.768 kHz external slow clock from Epson RX8130CE.FOUT
 *                      via I_off-isolated U_FOUT_BUF -> LP_CLKRST OSC_SLOW_CLK=3; B1: Y_C5_32K
 *                      2012 32.768 kHz crystal on GPIO0/GPIO1 -> LP_CLKRST XTAL32K_CLK=1).
 *   - GPIO1  (Pin 10): SD_BUS_SEL_C5 (0 = TTIHP27a owns U_SD_MUX default via 100k R_SDMUX_PD;
 *                      1 = ESP32-C5 owns microSD; strictly 0 whenever clocking U_TTLATCH!).
 *   - GPIO6  (Pin 15): C5_TT_SEL_INC (dedicated tile-mux increment pulse -> U_TT.2 TT_SEL_INC).
 *   - GPIO7  (Pin 16): C5_UART0_CTS (hardware UART0 CTS# input <- U_WIFI_LVL SN74AXC4T774RSVR Ch3
 *                      <- U_TT.15 uo_out[6] TT_UART_RTS_N; active-LOW: 0=ready, 1=stall TX!).
 *   - GPIO8..9       : C5_FL_COOL_PWM / C5_FL_WARM_PWM (LEDC 0x60007000 LEDC_LS_SIG_OUT0/1_IDX=0/1).
 *   - GPIO10..12     : C5_SD_CS_N (GPIO10), C5_UART0_TX (GPIO11, 1.000 Mbps), C5_UART0_RX (GPIO12).
 *   - GPIO13..14     : C5_USB_DN / C5_USB_DP (USB-Serial/JTAG).
 *   - GPIO15 (Pin 25): C5_WAKE_TT_N (WPU=1 + 4.7k PU; active-LOW wake pulse -> U_WIFI_LVL Ch4 ->
 *                      PCAL6416AHF.17 P1_7 latched IRQ -> INT# = TT_WAKE_INT_N = 0 -> asynchronously
 *                      clears SN74LVC1G74 CLR#, restarting Y_TT 48.000 MHz XO & waking TTIHP27a!).
 *   - GPIO23 (Pin 33): C5_TT_SEL_RST (NO WPU at reset! Active-HIGH -> Q_SEL_RST -> U_TT.3 TT_SEL_RST_N).
 *   - GPIO24 (Pin 34): C5_TT_LATCH_CLK (U_TTLATCH SN74LVC74ABQAR shared 1CLK/2CLK, 100k PD).
 *   - GPIO25 (Pin 35): C5_SD_CLK_ENA_D (U_TTLATCH 1D while SD_BUS_SEL_C5==0; SD_CLK when SD_BUS_SEL_C5==1).
 *   - GPIO26 (Pin 36): C5_SD_MOSI_RST_D (U_TTLATCH 2D while SD_BUS_SEL_C5==0; SD_MOSI when SD_BUS_SEL_C5==1).
 *   - GPIO27..28     : C5_SD_MISO (GPIO27), C5_BOOT_N (GPIO28).
 *   - K6 Single-Master I2C0: TTIHP27a is the sole I2C0 master on Board 2 (PCAL6416AHF 0x20,
 *     RX8130CE 0x32, GT911 0x5D, CW2017BAAD 0x63); ESP32-C5 never contends on I2C0!
 *   - S2 Book Arena  : C5_BOOK_ARENA_MAX_BYTES = 0x001C0000u (1.75 MiB, ceiling 0x0060_0000).
 */

#ifndef C5_TT_BOOT_MUX_H
#define C5_TT_BOOT_MUX_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 1. ESP32-C5HF4 Architecture Clocks, Official MMIO Bases & Rev K Pin Map
 * ========================================================================= */
#define C5_CPU_HZ                     240000000u /* ESP32-C5 RV32IMAC @ 240 MHz */
#define C5_XTAL_HZ                    48000000u  /* ESP32-C5 requires 48.000 MHz XTAL ONLY! */
#define C5_LP_SLOW_32K_HZ             32768u     /* RX8130CE.FOUT (B2) or Y_C5_32K (B1) iTWT slow clk */
#define C5_TT_CLK_HZ                  48000000u  /* TTIHP27a 48.000 MHz off-notch clock */
#define C5_CPU_CYC_PER_TT_CYC         (C5_CPU_HZ / C5_TT_CLK_HZ) /* Exact 5:1 ratio */
#define C5_CPU_CYC_PER_US             (C5_CPU_HZ / 1000000u)     /* Exact 240 cycles/us */

/* Official ESP32-C5 Peripheral MMIO Bases (esp-idf/components/soc/esp32c5/register/soc/reg_base.h) */
#define C5_MMIO_UART0_BASE            0x60000000u /* DR_REG_UART0_BASE (GPIO11 TX / GPIO12 RX / GPIO7 CTS) */
#define C5_MMIO_UART1_BASE            0x60001000u /* DR_REG_UART1_BASE */
#define C5_MMIO_SPIMEM0_BASE          0x60002000u /* DR_REG_SPIMEM0_BASE */
#define C5_MMIO_SPIMEM1_BASE          0x60003000u /* DR_REG_SPIMEM1_BASE */
#define C5_MMIO_I2C0_BASE             0x60004000u /* DR_REG_I2C_BASE */
#define C5_MMIO_LEDC_BASE             0x60007000u /* DR_REG_LEDC_BASE (official ESP32-C5 LEDC!) */
#define C5_MMIO_TIMG0_BASE            0x60008000u /* DR_REG_TIMERG0_BASE (MWDT0) */
#define C5_MMIO_TIMG1_BASE            0x60009000u /* DR_REG_TIMERG1_BASE (MWDT1) */
#define C5_MMIO_SYSTIMER_BASE         0x6000A000u /* DR_REG_SYSTIMER_BASE */
#define C5_MMIO_USB_JTAG_BASE         0x6000F000u /* DR_REG_USB_SERIAL_JTAG_BASE */
#define C5_MMIO_SPI2_BASE             0x60081000u /* DR_REG_SPI2_BASE (official ESP32-C5 GP-SPI2!) */
#define C5_MMIO_IO_MUX_BASE           0x60090000u /* DR_REG_IO_MUX_BASE */
#define C5_MMIO_GPIO_BASE             0x60091000u /* DR_REG_GPIO_BASE */
#define C5_MMIO_PCR_BASE              0x60096000u /* DR_REG_PCR_BASE */
#define C5_MMIO_PMU_BASE              0x600B0000u /* DR_REG_PMU_BASE */
#define C5_MMIO_LP_CLKRST_BASE        0x600B0400u /* DR_REG_LP_CLKRST_BASE (Rev K K3 32.768 kHz LP clock!) */
#define C5_MMIO_LP_AON_BASE           0x600B1000u /* DR_REG_LP_AON_BASE */
#define C5_MMIO_LP_WDT_BASE           0x600B1C00u /* DR_REG_LP_WDT_BASE (RWDT & SWD) */

/* Official ESP32-C5 3-Source LP_CLKRST Slow-Clock, PMU XTAL32K & LP_AON Registers
 * (Pinned esp-idf be3962c13405c525d8c5c5875ab1c0ef4b37b984: clk_tree_defs.h, lp_clkrst_reg.h,
 *  pmu_reg.h, lp_aon_reg.h, clk_tree_ll.h & rtc_clk.c — ESP32-C5 has 3 slow clocks {0, 1, 3};
 *  RC32K is omitted/unsupported; PCR_CTRL_32K_CONF_REG uses 1=XTAL32K, 2=OSC_SLOW, 3=RC_SLOW!) */
#define C5_LP_CLKRST_LP_CLK_CONF_REG     (C5_MMIO_LP_CLKRST_BASE + 0x0000u)
#define C5_LP_CLKRST_SLOW_CLK_SEL_S      0u
#define C5_LP_CLKRST_SLOW_CLK_SEL_M      0x00000003u
#define C5_LP_SLOW_CLK_SRC_RC_SLOW       0u /* SOC_RTC_SLOW_CLK_SRC_RC_SLOW = 0 (~136 kHz internal RC) */
#define C5_LP_SLOW_CLK_SRC_XTAL32K       1u /* SOC_RTC_SLOW_CLK_SRC_XTAL32K = 1 (B1 Y_C5_32K crystal) */
#define C5_LP_SLOW_CLK_SRC_OSC_SLOW      3u /* SOC_RTC_SLOW_CLK_SRC_OSC_SLOW = 3 (B2 RX8130CE.FOUT GPIO0) */
#define C5_LP_CLKRST_LP_CLK_PO_EN_REG    (C5_MMIO_LP_CLKRST_BASE + 0x0004u) /* Debug pad clock-out gate */
#define C5_LP_CLKRST_CLK_TO_HP_REG       (C5_MMIO_LP_CLKRST_BASE + 0x0020u)
#define C5_LP_CLKRST_ICG_HP_XTAL32K      (1u << 28)
#define C5_LP_CLKRST_XTAL32K_REG         (C5_MMIO_LP_CLKRST_BASE + 0x002Cu)
#define C5_LP_CLKRST_DRES_XTAL32K_S      22u
#define C5_LP_CLKRST_DGM_XTAL32K_S       25u
#define C5_LP_CLKRST_DBUF_XTAL32K        (1u << 28)
#define C5_LP_CLKRST_DAC_XTAL32K_S       29u
#define C5_LP_CLKRST_XTAL32K_DEFAULT     ((3u << C5_LP_CLKRST_DRES_XTAL32K_S) | \
                                          (3u << C5_LP_CLKRST_DGM_XTAL32K_S)  | \
                                          C5_LP_CLKRST_DBUF_XTAL32K           | \
                                          (3u << C5_LP_CLKRST_DAC_XTAL32K_S))
#define C5_PMU_HP_SLEEP_LP_CK_POWER_REG  (C5_MMIO_PMU_BASE + 0x00ACu)
#define C5_PMU_HP_SLEEP_XPD_XTAL32K      (1u << 28) /* PMU_HP_SLEEP_XPD_XTAL32K = BIT(28) */
#define C5_LP_AON_GPIO_HOLD0_REG         (C5_MMIO_LP_AON_BASE + 0x002Cu)
#define C5_PCR_CTRL_32K_CONF_REG         (C5_MMIO_PCR_BASE + 0x0130u)
#define C5_PCR_32K_SEL_MASK              0x00000007u
#define C5_PCR_32K_SEL_XTAL32K           1u /* CLK_CAL_32K_XTAL -> PCR_32K_SEL = 1 */
#define C5_PCR_32K_SEL_OSC_SLOW          2u /* CLK_CAL_32K_OSC_SLOW -> PCR_32K_SEL = 2 */
#define C5_PCR_32K_SEL_RC_SLOW           3u /* CLK_CAL_RC_SLOW -> PCR_32K_SEL = 3 */
#define C5_B2_FOUT_MIN_UPTIME_US         1200000ULL /* >= 1.20 s (> RX8130CE t_str max 1.0 s) */
#define C5_B2_FOUT_MIN_CLEAN_EDGES       8u         /* >= 8 clean 32.768 kHz edges on GPIO0 */
#define C5_B2_IDLE_AUTO_OFF_MS           5000u      /* R2K8b-M1: autonomous idle C5_CMD_PREPARE_OFF timeout */
#define C5_B1_XTAL32K_MIN_UPTIME_US      500000ULL  /* >= 500 ms crystal startup wait */
#define C5_TT_BOOT_MAX_ATTEMPTS          3u         /* Clean S4-VULN-1 0xAA handshake retries */
#define C5_TT_BOOT_RETRY_BACKOFF_MS      500u       /* R1R8b-L5: WDT-fed backoff before retrying after 3 misses */

/* Official ESP32-C5 PCR UART0, UART0 Registers & UART_REG_UPDATE (pcr_reg.h, uart_reg.h, uart_ll.h) */
#define C5_PCR_UART0_CONF_REG            (C5_MMIO_PCR_BASE + 0x0000u)
#define C5_PCR_UART0_CLK_EN              (1u << 0)
#define C5_PCR_UART0_RST_EN              (1u << 1)
#define C5_PCR_UART0_READY               (1u << 2)
#define C5_PCR_UART0_SCLK_CONF_REG       (C5_MMIO_PCR_BASE + 0x0004u)
#define C5_PCR_UART0_SCLK_DIV_MASK       0x000FFFFFu
#define C5_PCR_UART0_SCLK_SEL_S          20u
#define C5_PCR_UART0_SCLK_SEL_MASK       (0x3u << C5_PCR_UART0_SCLK_SEL_S)
#define C5_PCR_UART0_SCLK_SEL_XTAL       (0u << C5_PCR_UART0_SCLK_SEL_S) /* 0 = 48.000 MHz XTAL_CLK */
#define C5_PCR_UART0_SCLK_EN             (1u << 22)
#define C5_PCR_UART0_PD_CTRL_REG         (C5_MMIO_PCR_BASE + 0x0008u)
#define C5_PCR_UART0_MEM_FORCE_PU        (1u << 1)
#define C5_PCR_UART0_MEM_FORCE_PD        (1u << 2)

#define C5_UART0_FIFO_REG                (C5_MMIO_UART0_BASE + 0x0000u)
#define C5_UART0_CLKDIV_SYNC_REG         (C5_MMIO_UART0_BASE + 0x0014u)
#define C5_UART0_STATUS_REG              (C5_MMIO_UART0_BASE + 0x001Cu)
#define C5_UART_STATUS_CTSN              (1u << 14) /* 0 = CTS# asserted (ready), 1 = CTS# high (stall!) */
#define C5_UART0_CONF0_SYNC_REG          (C5_MMIO_UART0_BASE + 0x0020u)
#define C5_UART_CONF0_PARITY_EN          (1u << 1)
#define C5_UART_CONF0_8N1_BITS           ((3u << 2) | (1u << 4)) /* 8 data bits, 1 stop bit */
#define C5_UART_CONF0_FRAME_MASK         ((1u << 1) | (3u << 2) | (3u << 4))
#define C5_UART_CONF0_TX_FLOW_EN         (1u << 13) /* Hardware CTS# TX flow control enable */
#define C5_UART0_REG_UPDATE_REG          (C5_MMIO_UART0_BASE + 0x0098u) /* uart_ll_update() commit! */
#define C5_UART_REG_UPDATE_BIT           (1u << 0)
#define C5_U0RXD_IN_IDX                  6u
#define C5_U0TXD_OUT_IDX                 6u
#define C5_U0CTS_IN_IDX                  7u         /* GPIO Matrix input signal index for U0CTS_IN */

/* Official ESP32-C5 SYSTIMER UNIT0 (16 MHz = 16 ticks/us fixed from 48 MHz XTAL! systimer_reg.h) */
#define C5_PCR_SYSTIMER_CONF_REG         (C5_MMIO_PCR_BASE + 0x006Cu)
#define C5_PCR_SYSTIMER_CLK_EN           (1u << 0)
#define C5_PCR_SYSTIMER_RST_EN           (1u << 1)
#define C5_PCR_SYSTIMER_FUNC_CLK_CONF_REG (C5_MMIO_PCR_BASE + 0x0070u)
#define C5_PCR_SYSTIMER_FUNC_CLK_SEL_MASK (1u << 20)
#define C5_PCR_SYSTIMER_FUNC_CLK_EN      (1u << 22)
#define C5_SYSTIMER_CONF_REG             (C5_MMIO_SYSTIMER_BASE + 0x0000u)
#define C5_SYSTIMER_UNIT0_WORK_EN        (1u << 30)
#define C5_SYSTIMER_CLK_EN               (1u << 31)
#define C5_SYSTIMER_UNIT0_OP_REG         (C5_MMIO_SYSTIMER_BASE + 0x0004u)
#define C5_SYSTIMER_UNIT0_VALUE_VALID    (1u << 29)
#define C5_SYSTIMER_UNIT0_UPDATE         (1u << 30)
#define C5_SYSTIMER_UNIT0_VALUE_HI_REG   (C5_MMIO_SYSTIMER_BASE + 0x0040u)
#define C5_SYSTIMER_UNIT0_VALUE_LO_REG   (C5_MMIO_SYSTIMER_BASE + 0x0044u)
#define C5_SYSTIMER_TICKS_PER_US         16u

/* Official ESP32-C5 PCR LEDC Clock, Reset & Slow-Clock Registers (pcr_reg.h) */
#define C5_PCR_LEDC_CONF_REG          (C5_MMIO_PCR_BASE + 0x0048u)
#define C5_PCR_LEDC_CLK_EN            (1u << 0)
#define C5_PCR_LEDC_RST_EN            (1u << 1)
#define C5_PCR_LEDC_READY             (1u << 2)
#define C5_PCR_LEDC_SCLK_CONF_REG     (C5_MMIO_PCR_BASE + 0x004Cu)
#define C5_PCR_LEDC_SCLK_SEL_S        20u
#define C5_PCR_LEDC_SCLK_SEL_MASK     (0x3u << C5_PCR_LEDC_SCLK_SEL_S)
#define C5_PCR_LEDC_SCLK_SEL_XTAL     (0u << C5_PCR_LEDC_SCLK_SEL_S) /* 0 = 48 MHz XTAL_CLK */
#define C5_PCR_LEDC_SCLK_EN           (1u << 22)

/* Official ESP32-C5 LEDC PWM Channel 0 (GPIO8 Cool), Channel 1 (GPIO9 Warm) & Timer 0 (ledc_reg.h) */
#define C5_LEDC_CH0_CONF0_REG         (C5_MMIO_LEDC_BASE + 0x0000u)
#define C5_LEDC_CH0_HPOINT_REG        (C5_MMIO_LEDC_BASE + 0x0004u)
#define C5_LEDC_CH0_DUTY_REG          (C5_MMIO_LEDC_BASE + 0x0008u) /* duty_val << 4 (ledc_ll.h) */
#define C5_LEDC_CH0_CONF1_REG         (C5_MMIO_LEDC_BASE + 0x000Cu)
#define C5_LEDC_CH1_CONF0_REG         (C5_MMIO_LEDC_BASE + 0x0014u)
#define C5_LEDC_CH1_HPOINT_REG        (C5_MMIO_LEDC_BASE + 0x0018u)
#define C5_LEDC_CH1_DUTY_REG          (C5_MMIO_LEDC_BASE + 0x001Cu)
#define C5_LEDC_CH1_CONF1_REG         (C5_MMIO_LEDC_BASE + 0x0020u)
#define C5_LEDC_TIMER0_CONF_REG       (C5_MMIO_LEDC_BASE + 0x00A0u)
#define C5_LEDC_CH0_GAMMA_CONF_REG    (C5_MMIO_LEDC_BASE + 0x0100u)
#define C5_LEDC_CH1_GAMMA_CONF_REG    (C5_MMIO_LEDC_BASE + 0x0104u)
#define C5_LEDC_CONF_REG              (C5_MMIO_LEDC_BASE + 0x0170u)
#define C5_LEDC_CH0_GAMMA_RANGE0_REG  (C5_MMIO_LEDC_BASE + 0x0400u)
#define C5_LEDC_CH1_GAMMA_RANGE0_REG  (C5_MMIO_LEDC_BASE + 0x0440u)
#define C5_LEDC_CH_CONF0_SIG_OUT_EN   (1u << 2)
#define C5_LEDC_CH_CONF0_PARA_UP      (1u << 4)
#define C5_LEDC_CH_CONF1_DUTY_START   (1u << 31) /* LEDC_DUTY_START_CHn = BIT(31) */
#define C5_LEDC_TIMER0_DUTY_RES_S     0u
#define C5_LEDC_TIMER0_CLK_DIV_S      5u         /* LEDC_CLK_DIV_TIMER0 [22:5] Q10.8 */
#define C5_LEDC_TIMER_RST             (1u << 24) /* LEDC_TIMER0_RST = BIT(24) */
#define C5_LEDC_TIMER_PARA_UP         (1u << 26) /* LEDC_TIMER0_PARA_UP = BIT(26) */
#define C5_LEDC_CONF_GAMMA_RAM_CLK_CH0 (1u << 2)
#define C5_LEDC_CONF_GAMMA_RAM_CLK_CH1 (1u << 3)
#define C5_FL_PWM_HZ                  25000u
#define C5_FL_PWM_BITS                10u
#define C5_FL_PWM_MAX_DUTY10          1023u

extern const uint16_t C5_FL_GAMMA_LUT[101];

/* Official ESP32-C5 IO_MUX & GPIO Matrix Registers (io_mux_reg.h, gpio_reg.h, gpio_sig_map.h) */
#define C5_IO_MUX_GPIO_REG(n)         (C5_MMIO_IO_MUX_BASE + ((uint32_t)(n) * 4u))
#define C5_IO_MUX_FUN_IE              (1u << 9)
#define C5_IO_MUX_MCU_SEL_S           12u
#define C5_IO_MUX_MCU_SEL_MASK        (0x7u << C5_IO_MUX_MCU_SEL_S)
#define C5_IO_MUX_PIN_FUNC_GPIO       1u

#define C5_GPIO_OUT_W1TS_REG          (C5_MMIO_GPIO_BASE + 0x0008u)
#define C5_GPIO_OUT_W1TC_REG          (C5_MMIO_GPIO_BASE + 0x000Cu)
#define C5_GPIO_ENABLE_W1TS_REG       (C5_MMIO_GPIO_BASE + 0x0038u)
#define C5_GPIO_ENABLE_W1TC_REG       (C5_MMIO_GPIO_BASE + 0x003Cu)
#define C5_GPIO_IN_REG                (C5_MMIO_GPIO_BASE + 0x0064u)
#define C5_GPIO_PIN_REG(n)            (C5_MMIO_GPIO_BASE + 0x00D4u + ((uint32_t)(n) * 4u))
#define C5_GPIO_PIN_PAD_DRIVER_OD     (1u << 2)
#define C5_GPIO_FUNC_IN_SEL_CFG_REG(s)  (C5_MMIO_GPIO_BASE + 0x02D4u + ((uint32_t)(s) * 4u))
#define C5_GPIO_SIG_IN_SEL_BIT          (1u << 8)

#define C5_GPIO_FUNC_OUT_SEL_CFG_REG(n) (C5_MMIO_GPIO_BASE + 0x0AD4u + ((uint32_t)(n) * 4u))
#define C5_GPIO_FUNC8_OUT_SEL_CFG_REG   C5_GPIO_FUNC_OUT_SEL_CFG_REG(8u)
#define C5_GPIO_FUNC9_OUT_SEL_CFG_REG   C5_GPIO_FUNC_OUT_SEL_CFG_REG(9u)
#define C5_GPIO_FUNC_OUT_SEL_MASK       0x01FFu
#define C5_GPIO_FUNC_SIMPLE_GPIO_OUT    0x0100u /* SIG_GPIO_OUT_IDX = 256 */
#define C5_LEDC_LS_SIG_OUT0_IDX         0u      /* LEDC_LS_SIG_OUT0_IDX = 0 on ESP32-C5 */
#define C5_LEDC_LS_SIG_OUT1_IDX         1u      /* LEDC_LS_SIG_OUT1_IDX = 1 on ESP32-C5 */

/* Official ESP32-C5 GP-SPI2 Registers & Board-1 ESP-Hosted Handshake Pins (spi_reg.h) */
#define C5_SPI2_CMD_REG               (C5_MMIO_SPI2_BASE + 0x0000u)
#define C5_SPI2_CMD_USR_BIT           (1u << 24)
#define C5_SPI2_DMA_INT_ENA_REG       (C5_MMIO_SPI2_BASE + 0x0034u)
#define C5_SPI2_DMA_INT_CLR_REG       (C5_MMIO_SPI2_BASE + 0x0038u)
#define C5_SPI2_DMA_INT_RAW_REG       (C5_MMIO_SPI2_BASE + 0x003Cu)
#define C5_SPI2_W0_REG                (C5_MMIO_SPI2_BASE + 0x0098u)
#define C5_SPI2_SLAVE_REG             (C5_MMIO_SPI2_BASE + 0x00E0u)
#define C5_SPI2_SLAVE_MODE_BIT        (1u << 26)
#define C5_SPI2_TRANS_DONE_BIT        (1u << 12) /* SPI_TRANS_DONE_INT_RAW / _CLR = BIT(12) */
#define C5_B1_GPIO_HANDSHAKE          23u /* Board-1 C5 GPIO23 -> U_WIFI_LVL2 Ch3 -> Baochip-1x PB8 */
#define C5_B1_GPIO_DATA_READY         24u /* Board-1 C5 GPIO24 -> U_WIFI_LVL2 Ch4 -> Baochip-1x PB9 + PF1 */

/* Official ESP32-C5 USB-Serial-JTAG EP1 Registers (usb_serial_jtag_reg.h) */
#define C5_USB_JTAG_EP1_REG           (C5_MMIO_USB_JTAG_BASE + 0x0000u)
#define C5_USB_JTAG_EP1_CONF_REG      (C5_MMIO_USB_JTAG_BASE + 0x0004u)
#define C5_USB_JTAG_WR_DONE           (1u << 0)
#define C5_USB_JTAG_IN_EP_DATA_FREE   (1u << 1)
#define C5_USB_JTAG_OUT_EP_DATA_AVAIL (1u << 2)

/* Official ESP32-C5 Hardware Watchdog Registers: TIMG0/TIMG1 MWDT & LP_WDT RWDT/SWD */
#define C5_WDT_WKEY_VALUE             0x50D83AA1u
#define C5_LP_WDT_SWD_WKEY_VALUE      0x50D83AA1u
#define C5_TIMG_WDTCONFIG0_OFF        0x0048u
#define C5_TIMG_WDTFEED_OFF           0x0060u
#define C5_TIMG_WDTWPROTECT_OFF       0x0064u
#define C5_TIMG0_WDTCONFIG0_REG       (C5_MMIO_TIMG0_BASE + C5_TIMG_WDTCONFIG0_OFF)
#define C5_TIMG0_WDTFEED_REG          (C5_MMIO_TIMG0_BASE + C5_TIMG_WDTFEED_OFF)
#define C5_TIMG0_WDTWPROTECT_REG      (C5_MMIO_TIMG0_BASE + C5_TIMG_WDTWPROTECT_OFF)
#define C5_TIMG1_WDTCONFIG0_REG       (C5_MMIO_TIMG1_BASE + C5_TIMG_WDTCONFIG0_OFF)
#define C5_TIMG1_WDTFEED_REG          (C5_MMIO_TIMG1_BASE + C5_TIMG_WDTFEED_OFF)
#define C5_TIMG1_WDTWPROTECT_REG      (C5_MMIO_TIMG1_BASE + C5_TIMG_WDTWPROTECT_OFF)
#define C5_TIMG_WDT_FLASHBOOT_MOD_EN  (1u << 14)
#define C5_TIMG_WDT_CONF_UPDATE_EN    (1u << 22)
#define C5_TIMG_WDT_EN                (1u << 31)

#define C5_LP_WDT_CONFIG0_REG         (C5_MMIO_LP_WDT_BASE + 0x0000u)
#define C5_LP_WDT_FEED_REG            (C5_MMIO_LP_WDT_BASE + 0x0014u)
#define C5_LP_WDT_WPROTECT_REG        (C5_MMIO_LP_WDT_BASE + 0x0018u)
#define C5_LP_WDT_SWD_CONFIG_REG      (C5_MMIO_LP_WDT_BASE + 0x001Cu)
#define C5_LP_WDT_SWD_WPROTECT_REG    (C5_MMIO_LP_WDT_BASE + 0x0020u)
#define C5_LP_WDT_FLASHBOOT_MOD_EN    (1u << 12)
#define C5_LP_WDT_EN                  (1u << 31)
#define C5_LP_WDT_RTC_FEED_BIT        (1u << 31)
#define C5_LP_WDT_SWD_AUTO_FEED_EN    (1u << 18)
#define C5_LP_WDT_SWD_RST_FLAG_CLR    (1u << 19)
#define C5_LP_WDT_SWD_DISABLE         (1u << 30)
#define C5_LP_WDT_SWD_FEED_BIT        (1u << 31)

/* Official ESP32-C5 I2C0 Register Offsets (i2c_reg.h; unused on Board 2 Rev K single-master I2C0) */
#define C5_I2C_CTR_OFF                0x0004u
#define C5_I2C_SR_OFF                 0x0008u
#define C5_I2C_FIFO_CONF_OFF          0x0018u
#define C5_I2C_DATA_OFF               0x001Cu
#define C5_I2C_INT_RAW_OFF            0x0020u
#define C5_I2C_INT_CLR_OFF            0x0024u
#define C5_I2C_COMD0_OFF              0x0058u
#define C5_I2C_CTR_TRANS_START        (1u << 5)
#define C5_I2C_CTR_CONF_UPGATE        (1u << 11)
#define C5_I2C_CMD_RSTART             (6u << 11)
#define C5_I2C_CMD_WRITE(n)           ((1u << 11) | (1u << 8) | ((uint32_t)(n) & 0xFFu))
#define C5_I2C_CMD_READ(n, nack)      ((3u << 11) | (((uint32_t)(nack) & 1u) << 10) | ((uint32_t)(n) & 0xFFu))
#define C5_I2C_CMD_STOP               (2u << 11)
#define C5_I2C_CMD_END                (4u << 11)
#define C5_I2C_INT_ARB_LOST           (1u << 5)
#define C5_I2C_INT_TRANS_COMPLETE     (1u << 7)
#define C5_I2C_INT_TIME_OUT           (1u << 8)
#define C5_I2C_INT_NACK               (1u << 10)

/*
 * Exact TTInk-X4P Rev K Board-2 ESP32-C5HF4-V1.2 QFN-48 GPIO Map (docs/rev_e_pin_contracts.json):
 *   NOTE: GPIO2..5 (Pins 11..14) are DEDICATED JTAG ONLY — NEVER touched by this driver!
 *   NOTE: Pins 26..32 (GPIO16..22) are NC on ESP32-C5HF4 (internal 4 MB flash)!
 *   NOTE: GPIO25/GPIO26 share U_TTLATCH 1D/2D (when SD_BUS_SEL_C5==0) and SD_CLK/SD_MOSI
 *         (when SD_BUS_SEL_C5==1); C5_GPIO_TT_LATCH_CLK (GPIO24) MUST stay 0 whenever SD_BUS_SEL_C5==1!
 */
#define C5_GPIO_XTAL_32K_P            0u  /* Pin 9  : C5_XTAL_32K_P <- RX8130CE.FOUT via U_FOUT_BUF (B1: Y_C5_32K P) */
#define C5_GPIO_SD_BUS_SEL            1u  /* Pin 10 : SD_BUS_SEL_C5 -> U_SD_MUX.15 IN (0=TTIHP27a, 1=ESP32-C5; 100k PD) */
#define C5_GPIO_JTAG_TMS              2u  /* Pin 11 : RESERVED JTAG ONLY */
#define C5_GPIO_JTAG_TDI              3u  /* Pin 12 : RESERVED JTAG ONLY */
#define C5_GPIO_JTAG_TCK              4u  /* Pin 13 : RESERVED JTAG ONLY */
#define C5_GPIO_JTAG_TDO              5u  /* Pin 14 : RESERVED JTAG ONLY */
#define C5_GPIO_TT_SEL_INC            6u  /* Pin 15 : C5_TT_SEL_INC -> 1k R_TT_SINC_ISO -> U_TT.2 TT_SEL_INC */
#define C5_GPIO_UART0_CTS             7u  /* Pin 16 : C5_UART0_CTS <- U_WIFI_LVL Ch3 <- U_TT.15 uo_out[6] TT_UART_RTS_N */
#define C5_GPIO_FL_COOL_PWM           8u  /* Pin 17 : C5_FL_COOL_PWM (LEDC ch0) -> U_FL_MUX.1 NO1 */
#define C5_GPIO_FL_WARM_PWM           9u  /* Pin 18 : C5_FL_WARM_PWM (LEDC ch1) -> U_FL_MUX.4 NO2 */
#define C5_GPIO_SD_CS_N               10u /* Pin 19 : C5_SD_CS_N -> U_SD_MUX.11 NO4 */
#define C5_GPIO_UART0_TX              11u /* Pin 20 : U0TXD -> R_C5_TX_DAMP 470R -> U_WIFI_LVL Ch2 -> TT_UART_RX */
#define C5_GPIO_UART0_RX              12u /* Pin 21 : U0RXD <- U_WIFI_LVL Ch1 <- TT_UART_TX */
#define C5_GPIO_USB_DN                13u /* Pin 22 : USB_D- */
#define C5_GPIO_USB_DP                14u /* Pin 23 : USB_D+ */
#define C5_GPIO_WAKE_TT_N             15u /* Pin 25 : C5_WAKE_TT_N (WPU=1, active-LOW -> U_WIFI_LVL Ch4 -> PCAL6416A P1_7) */
#define C5_GPIO_TT_SEL_RST            23u /* Pin 33 : C5_TT_SEL_RST (NO WPU! Active-HIGH -> Q_SEL_RST -> U_TT.3 TT_SEL_RST_N) */
#define C5_GPIO_TT_LATCH_CLK          24u /* Pin 34 : C5_TT_LATCH_CLK -> SN74LVC74ABQAR shared 1CLK/2CLK (100k PD) */
#define C5_GPIO_SD_CLK_ENA_D          25u /* Pin 35 : U_TTLATCH 1D (SD_BUS_SEL=0) / C5_SD_CLK -> U_SD_MUX.1 NO1 (SD_BUS_SEL=1) */
#define C5_GPIO_SD_MOSI_RST_D         26u /* Pin 36 : U_TTLATCH 2D (SD_BUS_SEL=0) / C5_SD_MOSI -> U_SD_MUX.4 NO2 (SD_BUS_SEL=1) */
#define C5_GPIO_SD_MISO               27u /* Pin 37 : C5_SD_MISO <- U_SD_MUX.8 NO3 (WPU=1 safe) */
#define C5_GPIO_BOOT_N                28u /* Pin 38 : C5_BOOT_N (10k PU + SW_PROG via BAT54C) */

/* Functional aliases mapped 1:1 to Rev K pins */
#define C5_GPIO_TT_ENA_D              C5_GPIO_SD_CLK_ENA_D
#define C5_GPIO_TT_RST_D              C5_GPIO_SD_MOSI_RST_D
#define C5_GPIO_SD_CLK                C5_GPIO_SD_CLK_ENA_D
#define C5_GPIO_SD_MOSI               C5_GPIO_SD_MOSI_RST_D
#define C5_GPIO_TT_CTRL_ENA           C5_GPIO_TT_ENA_D
#define C5_GPIO_TT_RST_N              C5_GPIO_TT_RST_D
#define C5_GPIO_UART1_TX              C5_GPIO_UART0_TX
#define C5_GPIO_UART1_RX              C5_GPIO_UART0_RX
#define C5_GPIO_SPI_CS_N              C5_GPIO_SD_CS_N
#define C5_GPIO_SPI_CLK               C5_GPIO_SD_CLK
#define C5_GPIO_SPI_MOSI              C5_GPIO_SD_MOSI
#define C5_GPIO_SPI_MISO              C5_GPIO_SD_MISO

/* =========================================================================
 * 2. S4-VULN-1 Timing Invariants, Tile-Mux Bounds & Single-Master I2C0 (K1/K3/K6)
 * ========================================================================= */
#define C5_TT_MAX_TILE_INDEX          1023u /* 10-bit Tiny Tapeout QFN-64 mux address */
#define C5_TT_S4_HARD_MIN_48M_CYC     4u    /* Absolute silicon floor: >= 4 cycles @ 48 MHz */
#define C5_TT_S4_DEFAULT_48M_CYC      8u    /* Conservative default: >= 8 cycles @ 48 MHz */
#define C5_TT_MUX_PULSE_US            2u    /* >= 2 us SEL_RST / SEL_INC pulse width */
#define C5_TT_SEL_RST_RISE_US         5u    /* Q_SEL_RST open-drain RC pull-up rise margin */
#define C5_TT_BOOT_READY_BYTE         0xAAu /* Mandatory TTIHP27a UART0 boot-ready byte at main() start */
#define C5_TT_BOOT_TIMEOUT_MS         250u
#define C5_TT_UART_DEFAULT_BAUD       1000000u /* Unified 1.000 Mbps (TT baudDiv=48, C5 div=48) */
#define C5_UART_CTS_TIMEOUT_MS        250u     /* Max bounded wait when C5_UART0_CTS != 0 (TT busy) */
#define C5_WAKE_TT_MIN_PULSE_US       5u       /* Minimum active-LOW C5_WAKE_TT_N pulse width */
#define C5_WAKE_TT_DEFAULT_PULSE_US   10u      /* Default 10 us active-LOW wake pulse into PCAL6416A P1_7 */

/* Board-2 Single-Master I2C0 Addresses (owned exclusively by TTIHP27a in Rev K K6!) */
#define C5_PCAL6416A_ADDR             0x20u /* NXP PCAL6416AHF,128 (HWQFN-24, ADDR=GND, TTIHP27a sole master) */
#define C5_RX8130CE_ADDR              0x32u /* Epson RX8130CE B6 RTC (FOUT -> C5 GPIO0, TTIHP27a sole master) */
/* Legacy Rev J parity constants retained for historical proof-audit compatibility */
#define C5_TCA6408A_ADDR              0x20u
#define C5_TCA6408A_IN_ADDR           0x21u

/* =========================================================================
 * 3. Framed Bridge Protocol (1.000 Mbps UART0 w/ CTS# Flow Control & 0x8408 CRC-16)
 * ========================================================================= */
#define C5_BRIDGE_MAGIC_0             0x54u /* 'T' */
#define C5_BRIDGE_MAGIC_1             0x54u /* 'T' */
#define C5_BRIDGE_HDR_LEN             6u    /* [54,54,cmd,seq,len_lo,len_hi] */
#define C5_BRIDGE_CRC_LEN             2u
#define C5_BRIDGE_LEGACY_CHUNK_DATA   50u   /* Legacy 56B frame payload = 6B hdr + 50B data */
#define C5_BRIDGE_LEGACY_CHUNK_PAYLOAD (6u + C5_BRIDGE_LEGACY_CHUNK_DATA)
#define C5_BRIDGE_BURST256_BYTES      256u  /* High-throughput PSRAM-staged 256B data burst (4.5x speedup!) */
#define C5_BRIDGE_BURST256_PAYLOAD    (6u + C5_BRIDGE_BURST256_BYTES)
#define C5_BRIDGE_MAX_CHUNK_BYTES     512u
#define C5_BRIDGE_MAX_PAYLOAD         (C5_BRIDGE_MAX_CHUNK_BYTES + 8u)
#define C5_BRIDGE_MAX_FRAME_BYTES     (C5_BRIDGE_HDR_LEN + C5_BRIDGE_MAX_PAYLOAD + C5_BRIDGE_CRC_LEN)
#define C5_BRIDGE_MAX_RETRIES         3u

/* S2 / Opt 9: Dedicated TTIHP27a 1.75 MiB PSRAM Book Arena (strictly disjoint from 0x0040_0000..0x0043_FFFF
 * display/Atkinson/Gray8/SD buffers and strictly within SocHarvard 2.0 MiB isPsram 0x0040_0000..0x005F_FFFF!) */
#define C5_TT_PSRAM_BASE              0x00400000u
#define C5_TT_PSRAM_BOOK_ARENA_BASE   0x00440000u /* +256 KiB offset into 2.0 MiB SocHarvard isPsram window */
#define C5_TT_PSRAM_BOOK_ARENA_SIZE   0x001C0000u /* 1.75 MiB (ceiling 0x0060_0000 == SocHarvard 2 MiB isPsram end!) */
#define C5_BOOK_ARENA_MAX_BYTES       C5_TT_PSRAM_BOOK_ARENA_SIZE
#if !defined(__cplusplus) && defined(__STDC_VERSION__) && (__STDC_VERSION__ >= 201112L)
_Static_assert(C5_TT_PSRAM_BOOK_ARENA_BASE + C5_TT_PSRAM_BOOK_ARENA_SIZE <= 0x00600000u,
               "PSRAM book arena exceeds SocHarvard 2 MiB isPsram aperture 0x00400000..0x005FFFFF");
#endif

/* R1-M20 / R2J-M1: ESP-Hosted 12-byte SPI Frame & Fail-Closed IF_PRIV Book-Sync RPC Protocol */
#define C5_ESP_HOSTED_IF_STA            0u
#define C5_ESP_HOSTED_IF_PRIV           2u
#define C5_ESP_HOSTED_HDR_SIZE          12u
#define C5_ESP_HOSTED_MAX_PAYLOAD       256u
#define ESP_HOSTED_CMD_CONNECT_AP       0x10u
#define ESP_HOSTED_CMD_FETCH_BOOK_CHUNK 0x20u
#define ESP_HOSTED_STATUS_OK            0x00u
#define ESP_HOSTED_STATUS_ERR           0x01u
#define ESP_HOSTED_STATUS_NO_RADIO      0x13u /* Fail-closed when no 802.11/BLE driver bound */
#define C5_WIFI_RPC_OP_CONNECT_AP       ESP_HOSTED_CMD_CONNECT_AP
#define C5_WIFI_RPC_OP_FETCH_BOOK_CHUNK ESP_HOSTED_CMD_FETCH_BOOK_CHUNK
#define C5_WIFI_RPC_STATUS_OK           ESP_HOSTED_STATUS_OK
#define C5_WIFI_RPC_STATUS_ERR          ESP_HOSTED_STATUS_ERR
#define C5_WIFI_RPC_STATUS_NO_RADIO     ESP_HOSTED_STATUS_NO_RADIO
#define C5_WIFI_RPC_MAX_CHUNK_BYTES     240u

#define C5_CMD_PING                   0x01u
#define C5_CMD_I2C_ACQUIRE            0x02u /* Deprecated no-op on Rev K single-master I2C0 */
#define C5_CMD_I2C_RELEASE            0x03u /* Deprecated no-op on Rev K single-master I2C0 */
#define C5_CMD_BOOK_BEGIN             0x10u
#define C5_CMD_BOOK_CHUNK             0x11u /* Legacy <=56B chunk & 256B burst wire opcode */
#define C5_CMD_BOOK_BURST256          0x11u /* Up to 256B data + 6B hdr streamed directly into TT PSRAM */
#define C5_CMD_SET_FL_DUAL            0x12u /* Dual-channel cool/warm frontlight tint (TT drives PCAL6416A P0_6/P0_7) */
#define C5_CMD_PAGE_TURN              0x13u /* Remote page turn (-1/0/+1 + refresh mode) */
#define C5_CMD_SET_FL                 0x14u /* Single-channel cool frontlight brightness (0..100%) */
#define C5_CMD_BOOK_COMMIT            0x15u /* End-to-end 0x8408 CRC-16 book stream commit */
#define C5_CMD_SYNC_STATUS            0x20u
#define C5_CMD_PREPARE_C5_OFF         0x30u /* Requests TTIHP27a to cut PCAL6416A P0_3 WIFI_PWR_EN=0 (0.1 uA) */

#define C5_RSP_ACK                    0x80u
#define C5_RSP_NAK                    0x81u
#define C5_RSP_BUSY                   0x82u

/* =========================================================================
 * 4. Error Codes & Portable HAL Interface
 * ========================================================================= */
#define C5_OK                         0
#define C5_ERR_INVAL                 -1
#define C5_ERR_TIMEOUT               -2
#define C5_ERR_NACK                  -3
#define C5_ERR_CRC                   -4
#define C5_ERR_IO                    -5
#define C5_ERR_ARB_BUSY              -6
#define C5_ERR_S4_VULN_1             -9  /* Attempted < 4-cycle reset hold or ENA toggle w/ RST_N=1 */
#define C5_ERR_BOOT_TIMEOUT          -10 /* TTIHP27a did not emit 0xAA boot-ready byte */
#define C5_ERR_NOT_LATCHED           -11 /* Refused 0.1 uA power-down because U_TTLATCH not safely latched */
#define C5_ERR_SYNC_STATE            -12
#define C5_ERR_SD_MUX_CONFLICT       -13 /* Refused U_TTLATCH/SD op violating non-overlapping GPIO25/26 protocol */
#define C5_ERR_NO_RADIO              -19 /* Fail-closed: no ESP-IDF Wi-Fi 6 / BLE 5 stack bound */

typedef enum {
    C5_XPORT_UART1 = 0, /* Hardware UART0 (GPIO11 TX / GPIO12 RX / GPIO7 CTS#) @ 1.000 Mbps */
    C5_XPORT_SPI   = 1
} c5_bridge_transport_t;

typedef enum {
    C5_SYNC_IDLE            = 0,
    C5_SYNC_WIFI_CONNECTING = 1,
    C5_SYNC_WIFI_CONNECTED  = 2,
    C5_SYNC_TRANSFERRING    = 3,
    C5_SYNC_BLE_ADVERTISING = 4,
    C5_SYNC_COMPLETE        = 5,
    C5_SYNC_POWERING_OFF    = 6,
    C5_SYNC_ERROR           = 7
} c5_sync_state_t;

typedef struct {
    void     *user;
    /* GPIO */
    void    (*gpio_config)(void *user, uint8_t pin, bool is_output, bool open_drain);
    void    (*gpio_write)(void *user, uint8_t pin, bool high);
    bool    (*gpio_read)(void *user, uint8_t pin);
    /* Precise timing */
    void    (*delay_48m_cycles)(void *user, uint32_t cycles_48m);
    void    (*delay_us)(void *user, uint32_t us);
    void    (*delay_ms)(void *user, uint32_t ms);
    uint32_t(*millis)(void *user);
    /* UART0 (ESP32-C5 GPIO11/12 + GPIO7 CTS# <-> TTIHP27a ui_in[4]/uo_out[4]/uo_out[6] @ 1.000 Mbps) */
    int     (*uart1_init)(void *user, uint32_t baud);
    int     (*uart1_write)(void *user, const uint8_t *buf, size_t len);
    int     (*uart1_read_byte)(void *user, uint8_t *out_byte, uint32_t timeout_ms);
    void    (*uart1_flush)(void *user);
    /* Optional SPI Bridge */
    int     (*spi_xfer)(void *user, const uint8_t *tx, uint8_t *rx, size_t len);
    /* Optional I2C hooks (NOT used on Rev K Board 2 where TTIHP27a is sole I2C0 master!) */
    int     (*i2c_write)(void *user, uint8_t addr7, const uint8_t *tx, size_t len);
    int     (*i2c_write_read)(void *user, uint8_t addr7, const uint8_t *tx, size_t tx_len,
                              uint8_t *rx, size_t rx_len);
    /* Wi-Fi 6 STA & BLE 5 radio hooks (NULL in standalone bare-metal builds -> fail-closed!) */
    int     (*wifi_connect)(void *user, const char *ssid, const char *pass, uint8_t band_ghz);
    int     (*wifi_disconnect)(void *user);
    int     (*wifi_get_ipv4)(void *user, uint8_t out_ipv4[4]);
    int     (*ble_adv_start)(void *user, const char *device_name);
    int     (*ble_adv_stop)(void *user);
    /* USB-Serial/JTAG console output */
    void    (*console_write)(void *user, const char *str, size_t len);
    /* ESP32-C5 LEDC 10-bit hardware PWM output (ch 0 = GPIO8 Cool, ch 1 = GPIO9 Warm) */
    void    (*ledc_set_duty10)(void *user, uint8_t ch, uint8_t gpio_pin, uint16_t duty10, uint32_t freq_hz);
} c5_hal_t;

typedef struct {
    c5_hal_t              hal;
    c5_bridge_transport_t transport;

    /* TTIHP27a tile-mux & SN74LVC74ABQAR dual D-FF (U_TTLATCH, shared SYS_RST_N CLR#) state */
    uint16_t              selected_tile;
    uint32_t              last_inc_pulses;
    uint32_t              pre_ena_rst_hold_48m;
    uint32_t              post_ena_rst_hold_48m;
    bool                  pin_rst_n_high;
    bool                  pin_ctrl_ena_high;
    bool                  latched_rst_n_high;
    bool                  latched_ctrl_ena_high;
    bool                  tt_boot_ready;
    uint32_t              latch_clock_edges;

    /* Rev K non-overlapping SD_BUS_SEL_C5 (GPIO1), C5_WAKE_TT_N (GPIO15) & single-master I2C0 state */
    bool                  sd_bus_owned_by_c5;
    bool                  wake_tt_n_high;
    uint32_t              tt_wake_pulses_sent;
    uint32_t              lp_slow_clk_src;
    bool                  lp_slow_clk_promoted;
    bool                  fout_32k_prev_high;
    bool                  fout_32k_prev_valid;
    uint32_t              fout_32k_edges_seen;
    uint32_t              tt_boot_attempts;
    bool                  self_powered_off;
    uint32_t              b2_last_activity_ms;
    uint32_t              b2_last_frames_sent;
    bool                  b2_idle_timer_armed;
    bool                  b2_auto_idle_powered_off;

    /* Framed UART0 (w/ GPIO7 CTS# flow-control gating) & SPI bridge stats */
    uint8_t               tx_seq;
    uint32_t              frames_sent;
    uint32_t              frames_acked;
    uint32_t              frames_retried;
    uint32_t              chunks_pushed;
    uint32_t              burst256_chunks_pushed;
    uint32_t              bytes_pushed;
    uint32_t              uart_cts_stall_events;
    uint32_t              uart_cts_stall_us;

    /* Dual-channel cool/warm frontlight coordinator state (LEDC 10-bit PWM + TTIHP27a UART RPC) */
    uint8_t               fl_cool_pct;
    uint8_t               fl_warm_pct;
    uint16_t              fl_cool_duty10; /* 0..1023 gamma-mapped LEDC ch0 duty */
    uint16_t              fl_warm_duty10; /* 0..1023 gamma-mapped LEDC ch1 duty */
    bool                  fl_c5_mux_active;

    /* Wi-Fi 6 / BLE 5 sync FSM state (fail-closed when hal.wifi_connect == NULL) */
    c5_sync_state_t       sync_state;
    bool                  wifi_connected;
    uint8_t               wifi_band_ghz; /* 0 when disconnected, 2 or 5 when connected */
    uint32_t              sync_books_done;

    /* ESP-Hosted 2-Phase Split-Transaction SPI2 Slave Responder State (Board 1) */
    bool                  hosted_book_populated;
    uint32_t              hosted_book_id;
    const uint8_t        *hosted_book_data;
    uint32_t              hosted_book_len;
    uint8_t               hosted_sta_ipv4[4];
    uint16_t              hosted_tx_seq;
    uint32_t              hosted_rpc_connects;
    uint32_t              hosted_rpc_chunks_served;
    bool                  hosted_handshake_high;
    bool                  hosted_data_ready_high;
    uint16_t              hosted_tx_dma_len;
    uint8_t               hosted_tx_dma_buf[C5_ESP_HOSTED_HDR_SIZE + C5_ESP_HOSTED_MAX_PAYLOAD];
} c5_boot_ctx_t;

/* =========================================================================
 * 5. Public APIs
 * ========================================================================= */

#if !defined(__riscv)
typedef uint32_t (*c5_bm_host_mmio_read_fn_t)(void *user, uint32_t addr);
typedef void     (*c5_bm_host_mmio_write_fn_t)(void *user, uint32_t addr, uint32_t val);
void     c5_bm_set_host_mmio_hooks(c5_bm_host_mmio_read_fn_t rd_fn,
                                   c5_bm_host_mmio_write_fn_t wr_fn,
                                   void *user);
#endif

uint32_t c5_bm_mmio_read32(uint32_t addr);
void     c5_bm_mmio_write32(uint32_t addr, uint32_t val);

/* Early hardware watchdog disarm/auto-feed (TIMG0/1 MWDT, LP_WDT RWDT, SWD) & periodic feed */
void     c5_wdt_early_init(void);
void     c5_wdt_feed(void);

/* Deterministic 16 MHz (16 ticks/us) XTAL-derived ESP32-C5 SYSTIMER UNIT0 helpers */
void     c5_systimer_init(void);
bool     c5_systimer_read_ticks_16m(uint64_t *out_ticks);
uint64_t c5_systimer_us(void);

/* Rev K K3: Official ESP32-C5 LP_CLKRST (0x600B0400) & PMU (0x600B00AC) 32.768 kHz iTWT Slow-Clock APIs:
 *   - c5_lp_clk_init_32k_ext_or_xtal(true)  (B2): GPIO0 input + LP_AON hold + PCR_32K_SEL=2 + OSC_SLOW=3
 *   - c5_lp_clk_init_32k_ext_or_xtal(false) (B1): XTAL32K DRES/DGM/DBUF/DAC + PMU XPD_XTAL32K + XTAL32K=1
 *   - Non-blocking cold-boot helpers keep LP_CLKRST safely on RC_SLOW (0) until FOUT (>=1.2s & >=8 edges)
 *     on Board 2 or XTAL32K (>=500 ms) on Board 1 is stable, and revert to RC_SLOW (0) on power-off! */
int      c5_lp_clk_init_32k_ext_or_xtal(bool is_ext_32k_fout);
int      c5_lp_clk_revert_to_rc_slow(c5_boot_ctx_t *ctx);
int      c5_b2_lp_clk_arm_rc_slow_and_gpio0_input(c5_boot_ctx_t *ctx);
bool     c5_b2_lp_clk_poll_promote_osc_slow(c5_boot_ctx_t *ctx, uint64_t now_us);
int      c5_b1_xtal32k_start_nonblocking(c5_boot_ctx_t *ctx);
bool     c5_b1_xtal32k_poll_promote(c5_boot_ctx_t *ctx, uint64_t now_us);

/* Initialize default bare-metal RV32IMAC ESP32-C5 HAL callbacks (radio hooks stay NULL!) */
void     c5_hal_init_baremetal(c5_hal_t *hal);

/* Optional ESP-IDF radio adapter binder (`c5_hal_espidf_radio.c`, returns C5_ERR_NO_RADIO standalone) */
int      c5_hal_bind_espidf_radio(c5_hal_t *hal);

/* Exact 240 MHz microsecond delay (overflow-safe) */
void     c5_delay_us(uint32_t us);

/* Unified HDLC/X-25 CRC-16 (poly 0x8408 reflected, init 0xFFFF, xorout 0xFFFF —
 * bit-identical to TTIHP27a Zbkc CLMUL tv_crc16_ccitt_clmul(), "123456789" == 0x906E!) */
uint16_t c5_crc16_hdlc(const uint8_t *data, size_t len);
uint16_t c5_crc16_ccitt(const uint8_t *data, size_t len); /* Alias -> c5_crc16_hdlc */

/* Initialize ESP32-C5 boot & bridge context */
int      c5_boot_init(c5_boot_ctx_t *ctx, const c5_hal_t *hal_opt, c5_bridge_transport_t xport);

/* Cold-boot Tiny Tapeout QFN-64 tile-mux selection FSM (SN74LVC74ABQAR dual D-FF + Q_SEL_RST;
 * enforces SD_BUS_SEL_C5 == 0 before driving GPIO25/26 & clocking GPIO24!) */
int      c5_tt_cold_boot_select_tile(c5_boot_ctx_t *ctx,
                                     uint16_t tile_index,
                                     uint32_t post_ena_rst_hold_48m,
                                     uint32_t boot_ready_timeout_ms);

/* Safe S4-VULN-1 tile deselect/shutdown (enforces SD_BUS_SEL_C5 == 0, latches RST_N=0 >= 8 cyc before ENA=0) */
int      c5_tt_safe_deselect_tile(c5_boot_ctx_t *ctx);

/* Rev K non-overlapping SD_BUS_SEL_C5 (GPIO1) vs U_TTLATCH (GPIO24/25/26) bus ownership helpers */
int      c5_sd_bus_acquire_c5(c5_boot_ctx_t *ctx);
int      c5_sd_bus_release_to_tt(c5_boot_ctx_t *ctx);
int      c5_sd_bus_xfer_byte(c5_boot_ctx_t *ctx, uint8_t tx_byte, uint8_t *out_rx_byte);

/* Rev K K6: Active-LOW C5_WAKE_TT_N (GPIO15) wake pulse -> U_WIFI_LVL Ch4 -> PCAL6416A P1_7 ->
 *           INT# (TT_WAKE_INT_N = 0) -> async SN74LVC1G74 CLR# -> restarts Y_TT 48 MHz & wakes TTIHP27a! */
int      c5_wake_tt_pulse(c5_boot_ctx_t *ctx, uint32_t low_pulse_us);

/* Request clean 0.1 uA TPS22919DCKR power-down via TTIHP27a UART RPC (C5_CMD_PREPARE_C5_OFF)
 * after verifying U_TTLATCH holds (ENA=1, RST_N=1) and parking all cross-domain GPIOs! */
int      c5_power_down_zero_ua(c5_boot_ctx_t *ctx);

/* Framed UART0 (hardware CTS# gated on GPIO7!) / SPI CRC-16 bridge, 256B burst book sync & dual FL */
int      c5_bridge_send_frame_seq(c5_boot_ctx_t *ctx, uint8_t cmd, uint8_t seq,
                                  const uint8_t *payload, uint16_t payload_len);
int      c5_bridge_send_frame(c5_boot_ctx_t *ctx, uint8_t cmd,
                              const uint8_t *payload, uint16_t payload_len);
int      c5_bridge_push_book_stream_chunked(c5_boot_ctx_t *ctx, uint32_t book_id,
                                            const uint8_t *book_data, uint32_t total_len,
                                            uint16_t max_chunk_data_bytes);
int      c5_bridge_push_book_stream(c5_boot_ctx_t *ctx, uint32_t book_id,
                                    const uint8_t *book_data, uint32_t total_len);
int      c5_bridge_push_book_legacy56(c5_boot_ctx_t *ctx, uint32_t book_id,
                                      const uint8_t *book_data, uint32_t total_len);
int      c5_bridge_push_book_burst256(c5_boot_ctx_t *ctx, uint32_t book_id,
                                      const uint8_t *book_data, uint32_t total_len);
uint16_t c5_fl_pct_to_duty10(uint8_t pct);
int      c5_bridge_set_frontlight_dual(c5_boot_ctx_t *ctx, uint8_t cool_pct, uint8_t warm_pct);

/* ESP-Hosted 2-Phase Split-Transaction SPI2 Slave & Fail-Closed IF_PRIV RPC Responder (Board 1) */
uint16_t c5_esp_hosted_checksum(const uint8_t *buf, size_t len);
int      c5_esp_hosted_set_sta_ipv4(c5_boot_ctx_t *ctx, const uint8_t ipv4[4]);
int      c5_esp_hosted_register_book(c5_boot_ctx_t *ctx, uint32_t book_id,
                                     const uint8_t *book_data, uint32_t book_len);
int      c5_esp_hosted_slave_init(c5_boot_ctx_t *ctx);
int      c5_esp_hosted_slave_rx_req(c5_boot_ctx_t *ctx,
                                    const uint8_t *mosi_req,
                                    uint16_t req_frame_len);
int      c5_esp_hosted_slave_tx_rsp(c5_boot_ctx_t *ctx,
                                    uint8_t *miso_out,
                                    uint16_t max_len,
                                    uint16_t *out_tx_len);
int      c5_esp_hosted_handle_spi_frame(c5_boot_ctx_t *ctx,
                                        const uint8_t *mosi_frame,
                                        uint8_t *miso_frame,
                                        uint16_t frame_len);

/* ESP-Hosted Wi-Fi 6 (2.4/5 GHz STA) / BLE 5 sync state machine (fail-closed without radio HAL) */
int      c5_sync_start_wifi(c5_boot_ctx_t *ctx, const char *ssid, const char *pass, uint8_t band_ghz);
int      c5_sync_start_ble(c5_boot_ctx_t *ctx, const char *device_name);
int      c5_sync_push_book_and_finish(c5_boot_ctx_t *ctx, uint32_t book_id,
                                      const uint8_t *book_data, uint32_t total_len,
                                      bool power_off_after);
int      c5_sync_abort(c5_boot_ctx_t *ctx);

/* USB-Serial/JTAG console line command handler */
int      c5_console_handle_line(c5_boot_ctx_t *ctx, const char *line,
                                char *reply_buf, size_t reply_cap);

/* Per-board deterministic companion firmware entrypoints (`c5_app_main.c`, -DC5_TARGET_BOARD=1|2) */
int      c5_app_board2_cold_boot_init(c5_boot_ctx_t *ctx);
int      c5_app_board2_cold_boot_retry_loop(c5_boot_ctx_t *ctx, uint32_t max_rounds);
void     c5_app_board2_service_step(c5_boot_ctx_t *ctx, uint64_t now_us,
                                    size_t *io_line_len, size_t *io_frame_pos);
int      c5_app_board1_cold_boot_init(c5_boot_ctx_t *ctx);
void     c5_app_board1_service_step(c5_boot_ctx_t *ctx, uint64_t now_us);
int      c5_app_main(void);
uint32_t c5_trap_dispatch(uint32_t mcause, uint32_t mepc, uint32_t mtval);

#ifdef __cplusplus
}
#endif

#endif /* C5_TT_BOOT_MUX_H */
