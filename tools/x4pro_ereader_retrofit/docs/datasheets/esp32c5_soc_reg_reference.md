# ESP32-C5 Official Upstream SoC Register Map, ROM API & Flash Boot Image Reference

- **Target SoC:** Espressif `ESP32-C5` (`ESP32-C5HF4`, 4 MB internal SPI flash, 384 KiB unified HP SRAM, RV32IMAC @ 240 MHz / 48 MHz XTAL)
- **Upstream Source Repository:** `https://github.com/espressif/esp-idf`
- **Pinned Immutable Upstream Commit SHA:** `be3962c13405c525d8c5c5875ab1c0ef4b37b984` (`2026-12-24T10:34:40Z`)
- **Upstream License:** `SPDX-License-Identifier: Apache-2.0` (and `Apache-2.0 OR MIT` on generated SoC register headers; `Copyright 2015-2026 Espressif Systems (Shanghai) CO LTD`)
- **Purpose:** Authoritative pinned register-address, bit-field, clock-tree, `PMU`, `SYSTIMER`, `UART_REG_UPDATE`, mask-ROM symbol, partition-table, and `0xE9` bootable image format reference for `fw/esp32c5_boot/` (`R1-H14`, `R1-M20`, `R1-L24`, `R2J-M1`, `R1R8-H2`/`R2K8-H1`, `R1R8-H3`, `R3-M2`, `R1R8-L3`, `R2K8-L6`, `C5-IDF`).

---

## 1. Peripheral Base Address Map (`reg_base.h`)

Source URL (pinned commit `be3962c13405c525d8c5c5875ab1c0ef4b37b984`):
`https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/register/soc/reg_base.h`

```c
/* SPDX-FileCopyrightText: 2024-2025 Espressif Systems (Shanghai) CO LTD
 * SPDX-License-Identifier: Apache-2.0 OR MIT */

/* Peripheral 0 Modules */
#define DR_REG_UART0_BASE                         0x60000000
#define DR_REG_UART1_BASE                         0x60001000
#define DR_REG_SPIMEM0_BASE                       0x60002000
#define DR_REG_SPIMEM1_BASE                       0x60003000
#define DR_REG_I2C_BASE                           0x60004000
#define DR_REG_LEDC_BASE                          0x60007000
#define DR_REG_TIMERG0_BASE                       0x60008000
#define DR_REG_TIMERG1_BASE                       0x60009000
#define DR_REG_SYSTIMER_BASE                      0x6000A000
#define DR_REG_USB_SERIAL_JTAG_BASE               0x6000F000

/* Peripheral 1 Modules */
#define DR_REG_AHB_DMA_BASE                       0x60080000
#define DR_REG_SPI2_BASE                          0x60081000

/* HP Top Peripheral Modules */
#define DR_REG_IO_MUX_BASE                        0x60090000
#define DR_REG_GPIO_BASE                          0x60091000
#define DR_REG_GPIO_EXT_BASE                      0x60091e00
#define DR_REG_HP_SYSTEM_BASE                     0x60095000
#define DR_REG_PCR_BASE                           0x60096000

/* LP System (RTC) Modules */
#define DR_REG_PMU_BASE                           0x600B0000
#define DR_REG_LP_CLKRST_BASE                     0x600B0400
#define DR_REG_LP_TIMER_BASE                      0x600B0C00
#define DR_REG_LP_AON_BASE                        0x600B1000
#define DR_REG_LP_WDT_BASE                        0x600B1C00
#define DR_REG_EFUSE_BASE                         0x600B4800
```

---

## 2. Internal Unified IRAM/DRAM & Mask-ROM Stack Layout (`soc.h`)

Source URL (pinned commit `be3962c13405c525d8c5c5875ab1c0ef4b37b984`):
`https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/include/soc/soc.h`

```c
/* External Flash MMU Window */
#define SOC_IROM_LOW                0x42000000
#define SOC_IROM_HIGH               0x44000000
#define SOC_DROM_LOW                SOC_IROM_LOW
#define SOC_DROM_HIGH               SOC_IROM_HIGH

/* Mask ROM */
#define SOC_IROM_MASK_LOW           0x40000000
#define SOC_IROM_MASK_HIGH          0x40050000

/* Unified 384 KiB Internal HP SRAM (1:1 IRAM/DRAM mapping) */
#define SOC_IRAM_LOW                0x40800000
#define SOC_IRAM_HIGH               0x40860000
#define SOC_DRAM_LOW                0x40800000
#define SOC_DRAM_HIGH               0x40860000
#define SOC_DIRAM_IRAM_LOW          0x40800000
#define SOC_DIRAM_IRAM_HIGH         0x40860000
#define SOC_MEM_INTERNAL_LOW        0x40800000
#define SOC_MEM_INTERNAL_HIGH       0x40860000

/* ROM Bootloader Stack Ceiling (reserved during ROM / 2nd-stage boot) */
#define SOC_ROM_STACK_START         0x4085e5a0
#define SOC_ROM_STACK_SIZE          0x2000
```

`fw/esp32c5_boot/` Memory Partitioning (Zero Overlap):
- `0x4080_0000 .. 0x4084_FFFF` (`320 KiB`): Per-Board Companion Application (`c5_companion_firmware.elf` / `c5_companion_b2_ttink.elf` for Board 2 `-DC5_TARGET_BOARD=2`; `c5_companion_b1_baoink.elf` for Board 1 `-DC5_TARGET_BOARD=1`), entry `_c5_start = 0x40800000`.
- `0x4085_0000 .. 0x4085_7FFF` (`32 KiB`): 2nd-Stage Bootloader (`c5_2nd_stage_bootloader.elf`) during boot; reclaimed as Application downward runtime stack (`_c5_stack_top = 0x40858000`) after control transfers to `0x4080_0000`.
- `0x4085_8000 .. 0x4085_E59F`: Bootloader stack & safety guard strictly below `SOC_ROM_STACK_START` (`0x4085e5a0`) and ROM data tables (`rom_spiflash_legacy_data = 0x4085ffec`).

---

## 3. Peripheral Clock & Reset (`pcr_reg.h`) and LEDC PWM (`ledc_reg.h`, `ledc_ll.h`)

Source URLs (pinned commit `be3962c13405c525d8c5c5875ab1c0ef4b37b984`):
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/register/soc/pcr_reg.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/register/soc/ledc_reg.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/esp_hal_ledc/esp32c5/include/hal/ledc_ll.h`

### 3.1 `PCR` UART0, LEDC, SYSTIMER & 32K Clock Gating (`0x60096000`, Verbatim `pcr_reg.h`)
```c
/** PCR_UART0_CONF_REG register
 *  UART0 configuration register
 */
#define PCR_UART0_CONF_REG (DR_REG_PCR_BASE + 0x0)
/** PCR_UART0_CLK_EN : R/W; bitpos: [0]; default: 1;
 *  Set 1 to enable uart0 apb clock
 */
#define PCR_UART0_CLK_EN    (BIT(0))
#define PCR_UART0_CLK_EN_M  (PCR_UART0_CLK_EN_V << PCR_UART0_CLK_EN_S)
#define PCR_UART0_CLK_EN_V  0x00000001U
#define PCR_UART0_CLK_EN_S  0
/** PCR_UART0_RST_EN : R/W; bitpos: [1]; default: 0;
 *  Set 1 to reset uart0 module
 */
#define PCR_UART0_RST_EN    (BIT(1))
#define PCR_UART0_RST_EN_M  (PCR_UART0_RST_EN_V << PCR_UART0_RST_EN_S)
#define PCR_UART0_RST_EN_V  0x00000001U
#define PCR_UART0_RST_EN_S  1
/** PCR_UART0_READY : RO; bitpos: [2]; default: 1;
 *  Query this field after reset uart0 module
 */
#define PCR_UART0_READY    (BIT(2))
#define PCR_UART0_READY_M  (PCR_UART0_READY_V << PCR_UART0_READY_S)
#define PCR_UART0_READY_V  0x00000001U
#define PCR_UART0_READY_S  2

/** PCR_UART0_SCLK_CONF_REG register
 *  UART0_SCLK configuration register
 */
#define PCR_UART0_SCLK_CONF_REG (DR_REG_PCR_BASE + 0x4)
#define PCR_UART0_SCLK_DIV_A    0x0000003FU
#define PCR_UART0_SCLK_DIV_A_S  0
#define PCR_UART0_SCLK_DIV_B    0x0000003FU
#define PCR_UART0_SCLK_DIV_B_S  6
#define PCR_UART0_SCLK_DIV_NUM  0x000000FFU
#define PCR_UART0_SCLK_DIV_NUM_S 12
/** PCR_UART0_SCLK_SEL : R/W; bitpos: [21:20]; default: 0;
 *  Configures the clock source of UART0.
 *  0 (default): XTAL_CLK
 *  1: RC_FAST_CLK
 *  2: PLL_F80M_CLK
 */
#define PCR_UART0_SCLK_SEL    0x00000003U
#define PCR_UART0_SCLK_SEL_M  (PCR_UART0_SCLK_SEL_V << PCR_UART0_SCLK_SEL_S)
#define PCR_UART0_SCLK_SEL_V  0x00000003U
#define PCR_UART0_SCLK_SEL_S  20
/** PCR_UART0_SCLK_EN : R/W; bitpos: [22]; default: 1;
 *  Set 1 to enable uart0 function clock
 */
#define PCR_UART0_SCLK_EN    (BIT(22))

/** PCR_UART0_PD_CTRL_REG register
 *  UART0 power control register
 */
#define PCR_UART0_PD_CTRL_REG (DR_REG_PCR_BASE + 0x8)
#define PCR_UART0_MEM_FORCE_PU    (BIT(1))
#define PCR_UART0_MEM_FORCE_PD    (BIT(2))

/* LEDC PCR gating */
#define PCR_LEDC_CONF_REG           (DR_REG_PCR_BASE + 0x48)   /* 0x60096048 */
#define PCR_LEDC_CLK_EN             (BIT(0))
#define PCR_LEDC_RST_EN             (BIT(1))
#define PCR_LEDC_READY              (BIT(2))

#define PCR_LEDC_SCLK_CONF_REG      (DR_REG_PCR_BASE + 0x4c)   /* 0x6009604C */
#define PCR_LEDC_SCLK_SEL_V         0x00000003U
#define PCR_LEDC_SCLK_SEL_S         20  /* 0 = XTAL_CLK (48 MHz), 1 = RC_FAST, 2 = PLL_DIV */
#define PCR_LEDC_SCLK_EN            (BIT(22))

#define PCR_LEDC_PD_CTRL_REG        (DR_REG_PCR_BASE + 0x50)   /* 0x60096050 */
#define PCR_LEDC_MEM_FORCE_PU       (BIT(1))
#define PCR_LEDC_MEM_FORCE_PD       (BIT(2))

/* SYSTIMER PCR gating */
#define PCR_SYSTIMER_CONF_REG (DR_REG_PCR_BASE + 0x6c)
#define PCR_SYSTIMER_CLK_EN    (BIT(0))
#define PCR_SYSTIMER_RST_EN    (BIT(1))
#define PCR_SYSTIMER_READY     (BIT(2))

#define PCR_SYSTIMER_FUNC_CLK_CONF_REG (DR_REG_PCR_BASE + 0x70)
/** PCR_SYSTIMER_FUNC_CLK_SEL : R/W; bitpos: [20]; default: 0;
 *  Configures the clock source of System Timer.
 *  0 (default): XTAL_CLK
 *  1: RC_FAST_CLK
 */
#define PCR_SYSTIMER_FUNC_CLK_SEL    (BIT(20))
#define PCR_SYSTIMER_FUNC_CLK_EN     (BIT(22))

/** PCR_CTRL_32K_CONF_REG register
 *  32KHz clock configuration register
 */
#define PCR_CTRL_32K_CONF_REG (DR_REG_PCR_BASE + 0x130)
/** PCR_32K_SEL : R/W; bitpos: [2:0]; default: 0;
 *  Configures the 32KHz clock for TIMER_GROUP.
 *  0 (default): RC32K_CLK
 *  1: XTAL32K_CLK
 *  2: OSC_SLOW_CLK
 *  3: RC_SLOW_CLK
 *  4: RC_FAST_CLK
 */
#define PCR_32K_SEL    0x00000007U
#define PCR_32K_SEL_S  0
```

### 3.2 `LEDC` Channels, Timer 0, Gamma Fade RAM & Global Config (`0x60007000`)
```c
#define LEDC_CH0_CONF0_REG          (DR_REG_LEDC_BASE + 0x0)   /* 0x60007000 */
#define LEDC_TIMER_SEL_CH0_S        0                          /* [1:0] 0 = Timer 0 */
#define LEDC_SIG_OUT_EN_CH0         (BIT(2))
#define LEDC_PARA_UP_CH0            (BIT(4))
#define LEDC_CH0_HPOINT_REG         (DR_REG_LEDC_BASE + 0x4)   /* 0x60007004 */
#define LEDC_CH0_DUTY_REG           (DR_REG_LEDC_BASE + 0x8)   /* 0x60007008: duty_val << 4 */
#define LEDC_CH0_CONF1_REG          (DR_REG_LEDC_BASE + 0xc)   /* 0x6000700C */
#define LEDC_DUTY_START_CH0         (BIT(31))
#define LEDC_CH0_DUTY_R_REG         (DR_REG_LEDC_BASE + 0x10)

#define LEDC_CH1_CONF0_REG          (DR_REG_LEDC_BASE + 0x14)  /* 0x60007014 */
#define LEDC_SIG_OUT_EN_CH1         (BIT(2))
#define LEDC_PARA_UP_CH1            (BIT(4))
#define LEDC_CH1_HPOINT_REG         (DR_REG_LEDC_BASE + 0x18)  /* 0x60007018 */
#define LEDC_CH1_DUTY_REG           (DR_REG_LEDC_BASE + 0x1c)  /* 0x6000701C: duty_val << 4 */
#define LEDC_CH1_CONF1_REG          (DR_REG_LEDC_BASE + 0x20)  /* 0x60007020 */
#define LEDC_DUTY_START_CH1         (BIT(31))

#define LEDC_TIMER0_CONF_REG        (DR_REG_LEDC_BASE + 0xa0)  /* 0x600070A0 */
#define LEDC_TIMER0_DUTY_RES_V      0x0000001FU
#define LEDC_TIMER0_DUTY_RES_S      0                          /* [4:0] 1..20 bits */
#define LEDC_CLK_DIV_TIMER0_V       0x0003FFFFU
#define LEDC_CLK_DIV_TIMER0_S       5                          /* [22:5] Q10.8 fixed-point */
#define LEDC_TIMER0_PAUSE           (BIT(23))
#define LEDC_TIMER0_RST             (BIT(24))                  /* Default 1 at reset; clear to 0 */
#define LEDC_TIMER0_PARA_UP         (BIT(26))

#define LEDC_CH0_GAMMA_CONF_REG     (DR_REG_LEDC_BASE + 0x100) /* [4:0] GAMMA_ENTRY_NUM = 1 */
#define LEDC_CH1_GAMMA_CONF_REG     (DR_REG_LEDC_BASE + 0x104)
#define LEDC_CONF_REG               (DR_REG_LEDC_BASE + 0x170) /* 0x60007170 */
#define LEDC_CH0_GAMMA_RANGE0_REG   (DR_REG_LEDC_BASE + 0x400) /* 16 entries x 4B @ +0x400..+0x43C */
#define LEDC_CH1_GAMMA_RANGE0_REG   (DR_REG_LEDC_BASE + 0x440) /* 16 entries x 4B @ +0x440..+0x47C */
```

---

## 4. GPIO, IO_MUX & GPIO Matrix Signal Indices (`gpio_reg.h`, `io_mux_reg.h`, `gpio_sig_map.h`)

Source URLs (pinned commit `be3962c13405c525d8c5c5875ab1c0ef4b37b984`):
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/register/soc/gpio_reg.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/register/soc/io_mux_reg.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/include/soc/gpio_sig_map.h`

```c
/* DR_REG_GPIO_BASE = 0x60091000 */
#define GPIO_OUT_W1TS_REG           (DR_REG_GPIO_BASE + 0x8)   /* 0x60091008 */
#define GPIO_OUT_W1TC_REG           (DR_REG_GPIO_BASE + 0xc)   /* 0x6009100C */
#define GPIO_ENABLE_W1TS_REG        (DR_REG_GPIO_BASE + 0x38)  /* 0x60091038 */
#define GPIO_ENABLE_W1TC_REG        (DR_REG_GPIO_BASE + 0x3c)  /* 0x6009103C */
#define GPIO_IN_REG                 (DR_REG_GPIO_BASE + 0x64)  /* 0x60091064 */
#define GPIO_PIN0_REG               (DR_REG_GPIO_BASE + 0xd4)  /* + 4*n; BIT(2) = PAD_DRIVER (open-drain) */
#define GPIO_FUNC0_IN_SEL_CFG_REG   (DR_REG_GPIO_BASE + 0x2d4) /* 0x600912D4 + 4*s; BIT(8) = SIG_IN_SEL */
#define GPIO_FUNC0_OUT_SEL_CFG_REG  (DR_REG_GPIO_BASE + 0xad4) /* 0x60091AD4 + 4*n */
#define GPIO_FUNC0_OUT_SEL_V        0x000001FFU                /* 9-bit signal selector [8:0] */
#define GPIO_FUNC0_OUT_SEL_S        0

/* GPIO Matrix Peripheral Output/Input Signal Indices (gpio_sig_map.h) */
#define LEDC_LS_SIG_OUT0_IDX        0
#define LEDC_LS_SIG_OUT1_IDX        1
#define U0RXD_IN_IDX                6
#define U0TXD_OUT_IDX               6
#define U0CTS_IN_IDX                7
#define SIG_GPIO_OUT_IDX            256                        /* 0x100: direct GPIO_OUT_REG */

/* DR_REG_IO_MUX_BASE = 0x60090000 (linear 4*n pad registers for GPIO0..GPIO28) */
#define IO_MUX_GPIOn_REG(n)         (DR_REG_IO_MUX_BASE + 4U * (n))
#define FUN_IE                      (BIT(9))
#define MCU_SEL_V                   0x7
#define MCU_SEL_S                   12
#define PIN_FUNC_GPIO               1
```

---

## 5. SPI2 (`spi_reg.h`), I2C0 (`i2c_reg.h`), UART0 (`uart_reg.h`, `uart_ll.h`) & USB-Serial-JTAG (`usb_serial_jtag_reg.h`)

Source URLs (pinned commit `be3962c13405c525d8c5c5875ab1c0ef4b37b984`):
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/register/soc/spi_reg.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/register/soc/i2c_reg.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/register/soc/uart_reg.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/esp_hal_uart/esp32c5/include/hal/uart_ll.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/register/soc/usb_serial_jtag_reg.h`

### 5.1 `SPI2` General-Purpose Master/Slave (`DR_REG_SPI2_BASE = 0x60081000`)
```c
#define SPI_CMD_REG(i)              (REG_SPI_BASE(i) + 0x0)    /* 0x60081000 */
#define SPI_USR                     (BIT(24))
#define SPI_DMA_INT_ENA_REG(i)      (REG_SPI_BASE(i) + 0x34)   /* 0x60081034 */
#define SPI_DMA_INT_CLR_REG(i)      (REG_SPI_BASE(i) + 0x38)   /* 0x60081038 */
#define SPI_TRANS_DONE_INT_CLR      (BIT(12))
#define SPI_DMA_INT_RAW_REG(i)      (REG_SPI_BASE(i) + 0x3c)   /* 0x6008103C */
#define SPI_TRANS_DONE_INT_RAW      (BIT(12))
#define SPI_W0_REG(i)               (REG_SPI_BASE(i) + 0x98)   /* 0x60081098 (W0..W15 @ +0x98..+0xD4) */
#define SPI_SLAVE_REG(i)            (REG_SPI_BASE(i) + 0xe0)   /* 0x600810E0 */
#define SPI_SLAVE_MODE              (BIT(26))
```

### 5.2 `I2C0` Controller (`DR_REG_I2C_BASE = 0x60004000`)
```c
#define I2C_CTR_REG(i)              (REG_I2C_BASE(i) + 0x4)    /* BIT(5)=I2C_TRANS_START, BIT(11)=I2C_CONF_UPGATE */
#define I2C_SR_REG(i)               (REG_I2C_BASE(i) + 0x8)    /* [13:8]=I2C_RXFIFO_CNT, [23:18]=I2C_TXFIFO_CNT */
#define I2C_FIFO_CONF_REG(i)        (REG_I2C_BASE(i) + 0x18)   /* BIT(12)=I2C_RX_FIFO_RST, BIT(13)=I2C_TX_FIFO_RST */
#define I2C_DATA_REG(i)             (REG_I2C_BASE(i) + 0x1c)
#define I2C_INT_RAW_REG(i)          (REG_I2C_BASE(i) + 0x20)   /* BIT(5)=ARBITRATION_LOST, BIT(7)=TRANS_COMPLETE, BIT(8)=TIME_OUT, BIT(10)=NACK */
#define I2C_INT_CLR_REG(i)          (REG_I2C_BASE(i) + 0x24)
#define I2C_COMD0_REG(i)            (REG_I2C_BASE(i) + 0x58)   /* COMD0..COMD7 @ +0x58..+0x74; opcodes: 1=WRITE, 2=STOP, 3=READ, 4=END, 6=RSTART */
```

### 5.3 `UART0` (`0x60000000`, `UART_REG_UPDATE_REG` Commit!) & `USB_SERIAL_JTAG` (`0x6000F000`)

Verbatim `uart_reg.h` (`be3962c13405c525d8c5c5875ab1c0ef4b37b984`):
```c
#define UART_FIFO_REG(i)            (REG_UART_BASE(i) + 0x0)
#define UART_CLKDIV_SYNC_REG(i)     (REG_UART_BASE(i) + 0x14)  /* [11:0]=UART_CLKDIV, [23:20]=UART_CLKDIV_FRAG */
#define UART_STATUS_REG(i)          (REG_UART_BASE(i) + 0x1c)  /* [7:0]=UART_RXFIFO_CNT, BIT(14)=UART_CTSN, [23:16]=UART_TXFIFO_CNT */
#define UART_CONF0_SYNC_REG(i)      (REG_UART_BASE(i) + 0x20)
#define UART_PARITY_EN              (BIT(1))
#define UART_BIT_NUM                0x00000003U                /* [3:2] 3 = 8 bits */
#define UART_BIT_NUM_S              2
#define UART_STOP_BIT_NUM           0x00000003U                /* [5:4] 1 = 1 stop bit */
#define UART_STOP_BIT_NUM_S         4
#define UART_TX_FLOW_EN             (BIT(13))                  /* Hardware CTS# TX flow control enable */

/** UART_REG_UPDATE_REG register
 *  UART register configuration update
 */
#define UART_REG_UPDATE_REG(i) (REG_UART_BASE(i) + 0x98)
/** UART_REG_UPDATE : R/W/SC; bitpos: [0]; default: 0;
 *  Configures whether or not to synchronize registers.
 *  0: Not synchronize
 *  1: Synchronize
 */
#define UART_REG_UPDATE    (BIT(0))
#define UART_REG_UPDATE_M  (UART_REG_UPDATE_V << UART_REG_UPDATE_S)
#define UART_REG_UPDATE_V  0x00000001U
#define UART_REG_UPDATE_S  0
```

Verbatim `uart_ll.h` (`be3962c13405c525d8c5c5875ab1c0ef4b37b984`, `Closes R1R8-H3`):
```c
FORCE_INLINE_ATTR void uart_ll_update(uart_dev_t *hw)
{
    hw->reg_update.reg_update = 1;
    while (hw->reg_update.reg_update);
}

FORCE_INLINE_ATTR void uart_ll_set_hw_flow_ctrl(uart_dev_t *hw, uart_hw_flowcontrol_t flow_ctrl, uint32_t rx_thrs)
{
    //only when UART_HW_FLOWCTRL_RTS is set , will the rx_thresh value be set.
    if (flow_ctrl & UART_HW_FLOWCTRL_RTS) {
        HAL_FORCE_MODIFY_U32_REG_FIELD(hw->hwfc_conf_sync, rx_flow_thrhd, rx_thrs << UART_LL_REG_FIELD_BIT_SHIFT(hw));
        hw->hwfc_conf_sync.rx_flow_en = 1;
    } else {
        hw->hwfc_conf_sync.rx_flow_en = 0;
    }
    if (flow_ctrl & UART_HW_FLOWCTRL_CTS) {
        hw->conf0_sync.tx_flow_en = 1;
    } else {
        hw->conf0_sync.tx_flow_en = 0;
    }
    uart_ll_update(hw);
}
```

```c
#define USB_SERIAL_JTAG_EP1_REG                     (DR_REG_USB_SERIAL_JTAG_BASE + 0x0)
#define USB_SERIAL_JTAG_EP1_CONF_REG                (DR_REG_USB_SERIAL_JTAG_BASE + 0x4)
#define USB_SERIAL_JTAG_WR_DONE                     (BIT(0))
#define USB_SERIAL_JTAG_SERIAL_IN_EP_DATA_FREE      (BIT(1))
#define USB_SERIAL_JTAG_SERIAL_OUT_EP_DATA_AVAIL    (BIT(2))
```

---

## 6. Hardware Watchdog Timers (`TIMG0`/`TIMG1` MWDT & `LP_WDT` RWDT/SWD) & `SYSTIMER` (`16 MHz` XTAL Invariant)

Source URLs (pinned commit `be3962c13405c525d8c5c5875ab1c0ef4b37b984`):
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/register/soc/timer_group_reg.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/register/soc/lp_wdt_reg.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/esp_hal_wdt/esp32c5/include/hal/mwdt_ll.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/esp_hal_wdt/esp32c5/include/hal/lpwdt_ll.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/register/soc/systimer_reg.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/esp_hw_support/port/esp32c5/systimer.c`

### 6.1 `TIMG0`/`TIMG1` MWDT & `LP_WDT` RWDT/SWD
```c
/* Main System Watchdog Timers: TIMG0 (0x60008000) & TIMG1 (0x60009000) */
#define TIMG_WDTCONFIG0_REG(i)      (REG_TIMG_BASE(i) + 0x48)
#define TIMG_WDT_FLASHBOOT_MOD_EN   (BIT(14))
#define TIMG_WDT_CONF_UPDATE_EN     (BIT(22))
#define TIMG_WDT_EN                 (BIT(31))
#define TIMG_WDTFEED_REG(i)         (REG_TIMG_BASE(i) + 0x60)
#define TIMG_WDTWPROTECT_REG(i)     (REG_TIMG_BASE(i) + 0x64)
#define TIMG_WDT_WKEY_VALUE         0x50D83AA1U

/* Low-Power / RTC Watchdog (RWDT) & Super Watchdog (SWD): LP_WDT (0x600B1C00) */
#define LP_WDT_CONFIG0_REG          (DR_REG_LP_WDT_BASE + 0x0)  /* 0x600B1C00 */
#define LP_WDT_WDT_FLASHBOOT_MOD_EN (BIT(12))
#define LP_WDT_WDT_EN               (BIT(31))
#define LP_WDT_FEED_REG             (DR_REG_LP_WDT_BASE + 0x14) /* 0x600B1C14 */
#define LP_WDT_RTC_WDT_FEED         (BIT(31))
#define LP_WDT_WPROTECT_REG         (DR_REG_LP_WDT_BASE + 0x18) /* 0x600B1C18 */
#define LP_WDT_WKEY_VALUE           0x50D83AA1U

#define LP_WDT_SWD_CONFIG_REG       (DR_REG_LP_WDT_BASE + 0x1c) /* 0x600B1C1C */
#define LP_WDT_SWD_AUTO_FEED_EN     (BIT(18))
#define LP_WDT_SWD_RST_FLAG_CLR     (BIT(19))
#define LP_WDT_SWD_DISABLE          (BIT(30))
#define LP_WDT_SWD_FEED             (BIT(31))
#define LP_WDT_SWD_WPROTECT_REG     (DR_REG_LP_WDT_BASE + 0x20) /* 0x600B1C20 */
#define LP_WDT_SWD_WKEY_VALUE       0x50D83AA1U
```

### 6.2 `SYSTIMER` `UNIT0` (`DR_REG_SYSTIMER_BASE = 0x6000A000`, `16 ticks/µs` Fixed From XTAL — `Closes R1R8-H3 & R2K8-L6`)

Verbatim `systimer_reg.h` (`be3962c13405c525d8c5c5875ab1c0ef4b37b984`):
```c
#define SYSTIMER_CONF_REG (DR_REG_SYSTIMER_BASE + 0x0)
#define SYSTIMER_SYSTIMER_CLK_FO            (BIT(0))
#define SYSTIMER_TIMER_UNIT1_WORK_EN        (BIT(29))
#define SYSTIMER_TIMER_UNIT0_WORK_EN        (BIT(30))  /* default: 1 */
#define SYSTIMER_CLK_EN                     (BIT(31))

/** SYSTIMER_UNIT0_OP_REG register
 *  Read UNIT0 value to registers
 */
#define SYSTIMER_UNIT0_OP_REG (DR_REG_SYSTIMER_BASE + 0x4)
/** SYSTIMER_TIMER_UNIT0_VALUE_VALID : R/SS/WTC; bitpos: [29]; default: 0;
 *  Represents UNIT0 value is synchronized and valid.
 */
#define SYSTIMER_TIMER_UNIT0_VALUE_VALID    (BIT(29))
/** SYSTIMER_TIMER_UNIT0_UPDATE : WT; bitpos: [30]; default: 0;
 *  Configures whether or not to update timer UNIT0, i.e., reads the UNIT0 count value
 *  to SYSTIMER_TIMER_UNIT0_VALUE_HI and SYSTIMER_TIMER_UNIT0_VALUE_LO.
 */
#define SYSTIMER_TIMER_UNIT0_UPDATE         (BIT(30))

#define SYSTIMER_UNIT0_VALUE_HI_REG (DR_REG_SYSTIMER_BASE + 0x40) /* [19:0] high 20 bits */
#define SYSTIMER_TIMER_UNIT0_VALUE_HI       0x000FFFFFU
#define SYSTIMER_UNIT0_VALUE_LO_REG (DR_REG_SYSTIMER_BASE + 0x44) /* [31:0] low 32 bits */
#define SYSTIMER_TIMER_UNIT0_VALUE_LO       0xFFFFFFFFU
```

Verbatim `components/esp_hw_support/port/esp32c5/systimer.c` (`be3962c13405c525d8c5c5875ab1c0ef4b37b984`):
```c
/**
 * @brief systimer's clock source is fixed to XTAL, the fixed fractional divider is changed according to
 * EFUSE_XTAL_48M_SEL. No matter 48MHz or 40MHz XTAL, the resolution of the systimer is always 16MHz.
 */

uint64_t systimer_ticks_to_us(uint64_t ticks)
{
    return ticks / 16;
}

uint64_t systimer_us_to_ticks(uint64_t us)
{
    return us * 16;
}
```

---

## 7. `LP_CLKRST` (`0x600B0400`), `PMU` (`0x600B0000`), `LP_AON` (`0x600B1000`) & 3-Source Slow Clock (`Closes R3-M2 & R1R8-L3`)

Source URLs (pinned commit `be3962c13405c525d8c5c5875ab1c0ef4b37b984`):
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/include/soc/clk_tree_defs.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/register/soc/lp_clkrst_reg.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/register/soc/pmu_reg.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/soc/esp32c5/register/soc/lp_aon_reg.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/esp_hal_clock/esp32c5/include/hal/clk_tree_ll.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/esp_hw_support/port/esp32c5/rtc_clk.c`

### 7.1 `ESP32-C5` 3-Source `RTC_SLOW_CLK` Enum (`clk_tree_defs.h`, Verbatim)
Note: `ESP32-C5` exposes **only 3 slow-clock sources** (`RC_SLOW`, `XTAL32K`, `OSC_SLOW`; `RC32K` is intentionally omitted/unsupported on `ESP32-C5`). Upstream `clk_tree_defs.h` explicitly assigns `SOC_RTC_SLOW_CLK_SRC_OSC_SLOW = 3` (skipping `2`) so the enum matches the 2-bit `LP_CLKRST.lp_clk_conf.slow_clk_sel` hardware mux encoding `3: OSC_SLOW_CLK` 1:1, whereas `PCR_CTRL_32K_CONF_REG` (`0x60096130`) uses `PCR_32K_SEL = 2` for `CLK_CAL_32K_OSC_SLOW`:
```c
/**
 * @brief RTC_SLOW_CLK mux inputs, which are the supported clock sources for the RTC_SLOW_CLK
 * @note Enum values are matched with the register field values on purpose
 */
typedef enum {
    SOC_RTC_SLOW_CLK_SRC_RC_SLOW = 0,                 /*!< Select RC_SLOW_CLK as RTC_SLOW_CLK source */
    SOC_RTC_SLOW_CLK_SRC_XTAL32K = 1,                 /*!< Select XTAL32K_CLK as RTC_SLOW_CLK source */
    SOC_RTC_SLOW_CLK_SRC_OSC_SLOW = 3,                /*!< Select OSC_SLOW_CLK (external slow clock) as RTC_SLOW_CLK source */
    SOC_RTC_SLOW_CLK_SRC_INVALID,                     /*!< Invalid RTC_SLOW_CLK source */

    SOC_RTC_SLOW_CLK_SRC_DEFAULT = SOC_RTC_SLOW_CLK_SRC_RC_SLOW, /*!< RC_SLOW_CLK is the default clock source for RTC_SLOW_CLK */
} soc_rtc_slow_clk_src_t;
```

### 7.2 `lp_clkrst_reg.h`, `pmu_reg.h` & `lp_aon_reg.h` (Verbatim)
```c
/** LP_CLKRST_LP_CLK_CONF_REG register
 *  Configures the root clk of LP system
 */
#define LP_CLKRST_LP_CLK_CONF_REG (DR_REG_LP_CLKRST_BASE + 0x0)
/** LP_CLKRST_SLOW_CLK_SEL : R/W; bitpos: [1:0]; default: 0;
 *  Configures the source of LP_SLOW_CLK.
 *  0: RC_SLOW_CLK
 *  1: XTAL32K_CLK
 *  2: RC32K_CLK
 *  3:OSC_SLOW_CLK
 */
#define LP_CLKRST_SLOW_CLK_SEL    0x00000003U
#define LP_CLKRST_SLOW_CLK_SEL_M  (LP_CLKRST_SLOW_CLK_SEL_V << LP_CLKRST_SLOW_CLK_SEL_S)
#define LP_CLKRST_SLOW_CLK_SEL_V  0x00000003U
#define LP_CLKRST_SLOW_CLK_SEL_S  0

#define LP_CLKRST_LP_CLK_PO_EN_REG (DR_REG_LP_CLKRST_BASE + 0x4) /* Debug pad clock-out gate (not needed for input!) */
#define LP_CLKRST_CLK_TO_HP_REG    (DR_REG_LP_CLKRST_BASE + 0x20)
#define LP_CLKRST_ICG_HP_XTAL32K   (BIT(28))
#define LP_CLKRST_XTAL32K_REG      (DR_REG_LP_CLKRST_BASE + 0x2c)
#define LP_CLKRST_DRES_XTAL32K_S   22
#define LP_CLKRST_DGM_XTAL32K_S    25
#define LP_CLKRST_DBUF_XTAL32K     (BIT(28))
#define LP_CLKRST_DAC_XTAL32K_S    29

/* PMU_HP_SLEEP_LP_CK_POWER_REG (pmu_reg.h, 0x600B00AC) */
#define PMU_HP_SLEEP_LP_CK_POWER_REG (DR_REG_PMU_BASE + 0xac)
/** PMU_HP_SLEEP_XPD_XTAL32K : R/W; bitpos: [28]; default: 0; */
#define PMU_HP_SLEEP_XPD_XTAL32K    (BIT(28))

/* LP_AON_GPIO_HOLD0_REG (lp_aon_reg.h, 0x600B102C) */
#define LP_AON_GPIO_HOLD0_REG (DR_REG_LP_AON_BASE + 0x2c)
```

### 7.3 `clk_tree_ll.h` & `rtc_clk.c` (`XTAL32K` & External `OSC_SLOW` Enable Sequences, Verbatim)
```c
#define CLK_LL_XTAL32K_CONFIG_DEFAULT() { \
    .dac = 3, \
    .dres = 3, \
    .dgm = 3, \
    .dbuf = 1, \
}

static inline __attribute__((always_inline)) void clk_ll_xtal32k_enable(clk_ll_xtal32k_enable_mode_t mode)
{
    if (mode == CLK_LL_XTAL32K_ENABLE_MODE_EXTERNAL) {
        // No need to configure anything for OSC_SLOW_CLK
        return;
    }
    // Configure xtal32k
    clk_ll_xtal32k_config_t cfg = CLK_LL_XTAL32K_CONFIG_DEFAULT();
    LP_CLKRST.xtal32k.dac_xtal32k = cfg.dac;
    LP_CLKRST.xtal32k.dres_xtal32k = cfg.dres;
    LP_CLKRST.xtal32k.dgm_xtal32k = cfg.dgm;
    LP_CLKRST.xtal32k.dbuf_xtal32k = cfg.dbuf;
    // Enable xtal32k xpd
    SET_PERI_REG_MASK(PMU_HP_SLEEP_LP_CK_POWER_REG, PMU_HP_SLEEP_XPD_XTAL32K);
}

static inline __attribute__((always_inline)) void clk_ll_rtc_slow_set_src(soc_rtc_slow_clk_src_t in_sel)
{
    switch (in_sel) {
    case SOC_RTC_SLOW_CLK_SRC_RC_SLOW:
        LP_CLKRST.lp_clk_conf.slow_clk_sel = 0;
        break;
    case SOC_RTC_SLOW_CLK_SRC_XTAL32K:
        LP_CLKRST.lp_clk_conf.slow_clk_sel = 1;
        break;
    case SOC_RTC_SLOW_CLK_SRC_OSC_SLOW:
        LP_CLKRST.lp_clk_conf.slow_clk_sel = 3;
        break;
    default:
        // Unsupported RTC_SLOW_CLK mux input sel
        abort();
    }
}

/* rtc_clk.c: External 32.768 kHz CMOS clock on GPIO0 (SOC_EXT_OSC_SLOW_GPIO_NUM = 0) */
void rtc_clk_32k_enable_external(void)
{
    gpio_ll_input_enable(&GPIO, SOC_EXT_OSC_SLOW_GPIO_NUM);
    REG_SET_BIT(LP_AON_GPIO_HOLD0_REG, BIT(SOC_EXT_OSC_SLOW_GPIO_NUM));
    clk_ll_xtal32k_enable(CLK_LL_XTAL32K_ENABLE_MODE_EXTERNAL);
}
```

---

## 8. Official `ESP32-C5` Bootable Flash Layout, `0xE9` Image Header, Partition Table & Mask-ROM API

Source URLs (pinned commit `be3962c13405c525d8c5c5875ab1c0ef4b37b984`):
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/bootloader_support/include/esp_app_format.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/bootloader_support/include/esp_flash_partitions.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/esp_rom/esp32c5/esp_rom_caps.h`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/esp_rom/esp32c5/ld/esp32c5.rom.ld`
- `https://raw.githubusercontent.com/espressif/esp-idf/be3962c13405c525d8c5c5875ab1c0ef4b37b984/components/esp_rom/include/esp_rom_spiflash.h`

### 8.1 Fixed Flash Offsets (`esp_rom_caps.h`, `esp_flash_partitions.h`)
- **`0x2000`** (`ESP_ROM_BOOTLOADER_OFFSET_FLASH`): Primary 2nd-stage bootloader (`c5_2nd_stage_bootloader.bin`) loaded directly by `ESP32-C5` mask ROM.
- **`0x8000`** (`ESP_PRIMARY_PARTITION_TABLE_OFFSET`): Binary partition table (`partition_table.bin`, `3,072 B` / `0xC00` max table bytes inside a `4 KiB` sector).
  - `0x9000` (`24 KiB`): `nvs` (`type=0x01, subtype=0x02`)
  - `0xF000` (`4 KiB`): `phy_init` (`type=0x01, subtype=0x01`)
  - **`0x10000`** (`1 MiB`): `factory` application (`type=0x00, subtype=0x00`, deterministic per-board `0xE9` images: `c5_companion_firmware.bin` / `c5_companion_b2_ttink.bin` for Board 2 `-DC5_TARGET_BOARD=2`; `c5_companion_b1_baoink.bin` for Board 1 `-DC5_TARGET_BOARD=1`).

### 8.2 `esp_image_header_t` (24 Bytes) & Segment Checksum / SHA-256 (`esp_app_format.h`)
```c
#define ESP_IMAGE_HEADER_MAGIC      0xE9
#define ESP_CHIP_ID_ESP32C5         0x0017  /* Decimal 23 */
#define ESP_IMAGE_SPI_MODE_DIO      0x02
#define ESP_IMAGE_SPI_SPEED_DIV_2   0x0     /* 40 MHz safe boot */
#define ESP_IMAGE_FLASH_SIZE_4MB    0x2     /* Packed speed_size byte = 0x20 */

typedef struct {
    uint8_t  magic;             /* 0xE9 */
    uint8_t  segment_count;     /* 1..16 */
    uint8_t  spi_mode;          /* 0x02 (DIO) */
    uint8_t  spi_speed: 4;      /* 0x0 (DIV_2 = 40 MHz) */
    uint8_t  spi_size: 4;       /* 0x2 (4 MB on ESP32-C5HF4) */
    uint32_t entry_addr;        /* 0x40850000 (2nd-stage) or 0x40800000 (factory app) */
    uint8_t  wp_pin;            /* 0xEE (WP disabled) */
    uint8_t  spi_pin_drv[3];    /* {0, 0, 0} */
    uint16_t chip_id;           /* 0x0017 (ESP_CHIP_ID_ESP32C5, little-endian: 17 00) */
    uint8_t  min_chip_rev;      /* 0x00 */
    uint16_t min_chip_rev_full; /* 0x0000 */
    uint16_t max_chip_rev_full; /* 0xFFFF */
    uint8_t  reserved[4];       /* {0, 0, 0, 0} */
    uint8_t  hash_appended;     /* 0x01 (32-byte SHA-256 appended) */
} __attribute__((packed)) esp_image_header_t; /* sizeof == 24 */

typedef struct {
    uint32_t load_addr;
    uint32_t data_len;          /* Multiple of 4 bytes */
} esp_image_segment_header_t;   /* sizeof == 8 */
```

Image Trailer Rules:
1. All segment payload bytes (excluding headers) are XORed into an 8-bit accumulator initialized to **`0xEF`**.
2. Zero padding (`0x00`) is appended after the final segment so that `(file_offset_after_checksum_byte % 16) == 0`, with the single `0xEF` XOR checksum byte placed at offset `(aligned_len - 1)`.
3. Because `hash_appended == 1`, a **32-byte SHA-256** digest computed over `[0 .. aligned_len - 1]` is appended immediately after the checksum byte.

### 8.3 Partition Table Binary Format (`esp_flash_partitions.h`)
- Each partition record is 32 bytes (`esp_partition_info_t`):
  - `uint16_t magic = 0x50AA` (wire bytes `0xAA, 0x50`)
  - `uint8_t type`, `uint8_t subtype`
  - `uint32_t offset`, `uint32_t size`
  - `uint8_t label[16]` (NUL-padded ASCII)
  - `uint32_t flags` (`0`)
- Followed immediately by a 32-byte MD5 record:
  - Bytes `0..1`: `0xEB, 0xEB` (`ESP_PARTITION_MAGIC_MD5 = 0xEBEB`)
  - Bytes `2..15`: `14 x 0xFF`
  - Bytes `16..31` (`ESP_PARTITION_MD5_OFFSET = 16`): 16-byte MD5 digest over all preceding 32-byte partition entries.
- Remaining bytes up to `0xC00` (`3,072 B`) filled with `0xFF`.

### 8.4 `ESP32-C5` Mask-ROM Function Entry Addresses (`esp32c5.rom.ld`)
```ld
ets_printf               = 0x40000024;
PROVIDE ( ets_delay_us   = 0x4000003c );
esp_rom_spiflash_read    = 0x40000160; /* esp_rom_spiflash_result_t (0=OK) (uint32_t src_addr, uint32_t *dest, int32_t len) */
MD5Init                  = 0x40000798;
MD5Update                = 0x4000079c;
MD5Final                 = 0x400007a0;
```
