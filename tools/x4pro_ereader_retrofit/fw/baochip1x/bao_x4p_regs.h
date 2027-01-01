/*
 * bao_x4p_regs.h — Baochip-1x (Daric WLCSP-71) SoC Register & Memory Map
 *
 * Target: BaoInk-X4P (Baochip-1x VexRiscv RV32IMAC + 4x 700 MHz BIO PicoRV32)
 * Drop-in verified e-reader mainboard for XTEink X4 Pro.
 *
 * All addresses verified against Dabao SDK (addressmap.h / bao1x.ld / irq.c /
 * dcd_corigine_udc.c) and LeanQbe/Quartz/Bao1x/Arch/Soc/AddrMap.lean.
 */

#ifndef BAO_X4P_REGS_H
#define BAO_X4P_REGS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#if defined(BAO_HOST_MOCK)
#include <string.h>
#else
void *memcpy(void *dst, const void *src, size_t n);
void *memset(void *dst, int c, size_t n);
int   memcmp(const void *a, const void *b, size_t n);
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 1. SoC Memory Map & Board-Killing Tamper Guard Regions
 * ========================================================================= */

/* M0 Aperture (0x4000_0000 .. 0x5FFF_FFFF, PMA = IO) */
#define BAO_RRC_BASE              0x40000000u /* FORBIDDEN: tamper trap even on read! */
#define BAO_RRC_END               0x4000FFFFu
#define BAO_SCE_BASE              0x40020000u
#define BAO_CGU_BASE              0x40040000u
#define BAO_RCU_BASE              0x40040080u
#define BAO_WDT_BASE              0x40041000u
#define BAO_ATIMER_BASE           0x40043000u
#define BAO_EVC_BASE              0x40044000u /* FORBIDDEN: maps events to RRAM one-way counters! */
#define BAO_EVC_END               0x40044FFFu

#define BAO_AON_PMU_BASE          0x40060000u
#define BAO_RTC_BASE              0x40061000u
#define BAO_ATIMER_AO_BASE        0x40063000u
#define BAO_KPC_BASE              0x40064000u
#define BAO_AOBUREG_BASE          0x40065000u

/* IFRAM0 (128 KiB total; TOP 4 KiB 0x5001_F000..0x5001_FFFF reserved for boot1 console!) */
#define BAO_IFRAM0_BASE           0x50000000u
#define BAO_IFRAM0_USABLE_SIZE    0x0001F000u /* 124 KiB safe for app .dma_buffers */
#define BAO_IFRAM0_USABLE_END     0x5001EFFFu
#define BAO_IFRAM0_BOOT1_BASE     0x5001F000u /* RESERVED: boot1 UART TX buffer */
#define BAO_IFRAM0_BOOT1_END      0x5001FFFFu

/* IFRAM1 (128 KiB DMA-accessible SRAM for UDMA + Corigine USB UDC) */
#define BAO_IFRAM1_BASE           0x50020000u
#define BAO_IFRAM1_SIZE           0x00020000u
#define BAO_IFRAM1_END            0x5003FFFFu

/* UDMA Subsystem */
#define BAO_UDMA_CTRL_BASE        0x50100000u
#define BAO_UDMA_UART0_BASE       0x50101000u
#define BAO_UDMA_UART1_BASE       0x50102000u /* Unbonded on WLCSP-71 */
#define BAO_UDMA_UART2_BASE       0x50103000u /* Console PB13/PB14 */
#define BAO_UDMA_UART3_BASE       0x50104000u /* Unbonded on WLCSP-71 */
#define BAO_UDMA_SPIM0_BASE       0x50105000u /* Unbonded on WLCSP-71 */
#define BAO_UDMA_SPIM1_BASE       0x50106000u /* microSD SPI PC7/8/11/12 */
#define BAO_UDMA_SPIM2_BASE       0x50107000u /* EPD SPI PC0..PC3 */
#define BAO_UDMA_SPIM3_BASE       0x50108000u /* Unbonded on WLCSP-71 */
#define BAO_UDMA_I2C0_BASE        0x50109000u /* Shared 400kHz I2C0 PB11/PB12 */
#define BAO_UDMA_I2C1_BASE        0x5010A000u
#define BAO_UDMA_I2C2_BASE        0x5010B000u /* Unbonded on WLCSP-71 */
#define BAO_UDMA_I2C3_BASE        0x5010C000u
#define BAO_UDMA_SDIO_BASE        0x5010D000u /* BROKEN IN SILICON (3 RTL bugs) — DO NOT USE! */
#define BAO_UDMA_SDIO_END         0x5010DFFFu
#define BAO_UDMA_ADC_BASE         0x50114000u

/* APB Peripherals: PWM, BIO_BDMA, IOX */
#define BAO_PWM_BASE              0x50120000u
#define BAO_PWM_SLICE_STRIDE      0x00000040u
#define BAO_PWM0_BASE             (BAO_PWM_BASE + 0u * BAO_PWM_SLICE_STRIDE)
#define BAO_PWM1_BASE             (BAO_PWM_BASE + 1u * BAO_PWM_SLICE_STRIDE)
#define BAO_PWM2_BASE             (BAO_PWM_BASE + 2u * BAO_PWM_SLICE_STRIDE)

#define BAO_BIO_BDMA_BASE         0x50124000u
#define BAO_BIO_IMEM0_BASE        0x50125000u
#define BAO_BIO_IMEM1_BASE        0x50126000u
#define BAO_BIO_IMEM2_BASE        0x50127000u
#define BAO_BIO_IMEM3_BASE        0x50128000u
#define BAO_BIO_IMEM_BASE(core)   (BAO_BIO_IMEM0_BASE + ((uint32_t)(core) * 0x1000u))
#define BAO_BIO_FIFO0_BASE        0x50129000u
#define BAO_BIO_FIFO_BASE(f)      (BAO_BIO_FIFO0_BASE + ((uint32_t)(f) * 0x1000u))

#define BAO_IOX_BASE              0x5012F000u

/* Corigine USB 2.0 HS UDC */
#define BAO_UDC_BASE              0x50202000u
#define BAO_UDC_DEV_BASE          0x50202400u
#define BAO_UDC_UICR_BASE         0x50202500u

/* Always-On SRAM (16 KiB; Erratum: NEVER store persistent data at +0x0000 or +0x2000!) */
#define BAO_AORAM_BASE            0x50300000u
#define BAO_AORAM_SIZE            0x00004000u
#define BAO_AORAM_ERRATUM_WORD0   0x50300000u
#define BAO_AORAM_ERRATUM_WORD1   0x50302000u
#define BAO_AORAM_SAFE_CTX_BASE   0x50300010u

/* M2 Aperture (0x6000_0000 .. 0x7FFF_FFFF, PMA = Cacheable Memory) */
#define BAO_RRAM_BOOT0_BASE       0x60000000u /* FORBIDDEN (factory write-locked vendor boot0) */
#define BAO_RRAM_BOOT1_BASE       0x60020000u /* FORBIDDEN (factory write-locked vendor boot1) */
#define BAO_RRAM_BOOT_END         0x6005FFFFu /* Vendor boot1 validates SignatureInFlash @ 0x6006_0000! */
#define BAO_RRAM_PROG_BASE        0x60060000u /* 1 MiB User RRAM Program Aperture (0x6006_0000..0x6015_FFFF) */
#define BAO_RRAM_PROG_SIZE        0x00100000u
#define BAO_RRAM_STAGE_A_BASE     0x60060000u /* 32 KiB Stage-A Verifier (0x6006_0000..0x6006_7FFF, boot1-verified!) */
#define BAO_RRAM_STAGE_A_SIZE     0x00008000u
#define BAO_RRAM_STAGE_A_END      0x60067FFFu
#define BAO_RRAM_APP_SLOT_BASE    0x60068000u /* Stage-B Signed E-Reader App (SignatureInFlash @ 0x6006_8000) */
#define BAO_STAGE_B_MAX_BYTES     0x000F8000u /* Full Stage-B partition 0x6006_8000..0x6015_FFFF (992 KiB) */
#define BAO_RRAM_DFU_LIMIT        0x60160000u /* Stage-B DFU RRAM ceiling (0x6006_8000..0x6015_FFFF) */
#define BAO_RRAM_STORAGE_BASE     0x60160000u /* Runtime storage 0x6016_0000..0x603D_9FFF (32B staged commits!) */
#define BAO_NV_ANTIROLLBACK_ADDR        0x60160000u /* Dual-copy A/B 32B staged NV anti-rollback journal base */
#define BAO_NV_ANTIROLLBACK_SLOT_A_ADDR 0x60160000u /* Slot A: 0x6016_0000..0x6016_001F (32 B) */
#define BAO_NV_ANTIROLLBACK_SLOT_B_ADDR 0x60160020u /* Slot B: 0x6016_0020..0x6016_003F (32 B) */
#define BAO_NV_ANTIROLLBACK_JOURNAL_LEN 64u         /* 2 x 32 B redundant journal (0x6016_0000..0x6016_003F) */
#define BAO_RRAM_STORAGE_END      0x603D9FFFu
#define BAO_RRAM_WRITABLE_LIMIT   0x603DA000u /* Exclusive upper bound of writable RRAM (< 0x603D_A000) */
#define BAO_RRAM_SEC_BASE         0x603DA000u /* FORBIDDEN: one-way counters, key slots, ACLs */
#define BAO_RRAM_UUID_BASE        0x603E0000u /* Only readable public SERIAL/UUID slot */
#define BAO_RRAM_UUID_END         0x603E003Fu
#define BAO_RRAM_END              0x603FFFFFu

/*
 * Vendor 32-Byte (256-bit / 8 x u32) Staged RRAM Commit Constants
 * (`betrusted-io/xous-core`: `libs/bao1x-hal/src/rram.rs` & `utralib` `utra::rrc`):
 *   WARNING (`docs/baochip1x_hw_and_proof_spec.md:382`): NEVER *read* `0x4000_0000..0x4000_0FFF`!
 *   `BAO_RRC_SFR_RRCCR_WO` (`0x4000_0000`) is written strictly via write-only 32-bit `sw` stores
 *   inside interrupt-masked `bao_rram_write_32b_staged()`!
 */
#define BAO_RRAM_ALIGNMENT        32u
#define BAO_RRAM_STAGE_WORDS      8u
#define BAO_RRC_SFR_RRCCR_WO      0x40000000u /* Write-only utra::rrc::SFR_RRCCR (offset +0x00) */
#define BAO_RRC_SECURITY_MODE     0x0000FC00u /* 0b1111_1100_0000_0000 */
#define BAO_RRC_CR_NORMAL         0x00000000u
#define BAO_RRC_CR_WRITE_CMD      0x00000002u
#define BAO_RRC_LOAD_BUFFER       0x00005200u
#define BAO_RRC_WRITE_BUFFER      0x00009528u

/*
 * Honest Stage-A -> Stage-B Protection on Taped-Out Baochip-1x `VexRiscvAxi4`
 * (`LeanQbe/T/Examples/Quartz/Bao1x/Arch/VexRiscv/CsrTrap.lean`, `CsrId.all`):
 *   `VexRiscvAxi4` implements 37 CSRs (Sv32 `satp=0x180`, M/S trap & counter CSRs,
 *   VexRiscv `0x9C0/0xBC0/0xCC0/0xDC0/0xFC0`) and ZERO RISC-V PMP CSRs (`0x3A0..0x3BF`).
 *   Any `Zicsr` access to `0x3A0..0x3BF` raises `mcause = 2` (illegal instruction).
 *   Stage-A protection relies strictly on:
 *     1. Factory `boot0`/`boot1` (`0x6000_0000..0x6005_FFFF`) re-verifying Stage-A's
 *        768 B `SignatureInFlash` (`Ed25519ph`) at `0x6006_0000` on every reset,
 *     2. `bao_rram_write_32b_staged()` enforcing `[0x6006_8000, 0x603D_A000)` bounds
 *        AND being completely excluded (unlinked) from Stage-B `bao_x4p_firmware.elf`,
 *     3. Build-time 37-CSR `VexRiscvAxi4` disassembly whitelist verification (`0` PMP CSRs).
 */

#define BAO_SRAM_BASE             0x61000000u /* 2 MiB Main SRAM (NOT UDMA/UDC accessible!) */
#define BAO_SRAM_SIZE             0x00200000u
#define BAO_SRAM_END              0x611FFFFFu
#define BAO_SRAM_DFU_STAGE_BASE   0x61020000u /* Stage-A USB DFU Main SRAM staging arena */

/* M1 Aperture (0xE000_0000 .. 0xEFFF_FFFF, LiteX/CramSoC CSR Bridge) */
#define BAO_D11CTIME_BASE         0xE0000000u
#define BAO_TICKTIMER_BASE        0xE001B000u
#define BAO_TIMER0_BASE           0xE001C000u

/* Non-Contiguous IRQARRAY0..19 Bases (matches irq.c & AddrMap.lean) */
#define BAO_IRQARRAY0_BASE        0xE0004000u /* MDMA, BIO */
#define BAO_IRQARRAY1_BASE        0xE0005000u /* USB UDC (bit0=USBC, bit1=SW) */
#define BAO_IRQARRAY2_BASE        0xE0010000u /* QFC, MDMA, Mailbox, AO wakeup */
#define BAO_IRQARRAY3_BASE        0xE0011000u /* Crypto */
#define BAO_IRQARRAY4_BASE        0xE0012000u /* Crypto dupes */
#define BAO_IRQARRAY5_BASE        0xE0013000u /* UART0..3 */
#define BAO_IRQARRAY6_BASE        0xE0014000u /* SPIM0..3 */
#define BAO_IRQARRAY7_BASE        0xE0015000u /* I2C0..3 */
#define BAO_IRQARRAY8_BASE        0xE0016000u /* SDIO, I2S, Cam, ADC */
#define BAO_IRQARRAY9_BASE        0xE0017000u /* SCIF, SPIS, PWM */
#define BAO_IRQARRAY10_BASE       0xE0006000u /* IOX GPIO INTCR0..7 (NVIC 144), USB, BIO */
#define BAO_IRQARRAY11_BASE       0xE0007000u
#define BAO_IRQARRAY12_BASE       0xE0008000u /* I2C NACK [11:8] & BUSY_RISE [15:12] */
#define BAO_IRQARRAY13_BASE       0xE0009000u
#define BAO_IRQARRAY14_BASE       0xE000A000u
#define BAO_IRQARRAY15_BASE       0xE000B000u
#define BAO_IRQARRAY16_BASE       0xE000C000u
#define BAO_IRQARRAY17_BASE       0xE000D000u
#define BAO_IRQARRAY18_BASE       0xE000E000u
#define BAO_IRQARRAY19_BASE       0xE000F000u

#define BAO_IRQARRAY_EV_PENDING   0x10u /* W1C */
#define BAO_IRQARRAY_EV_ENABLE    0x14u /* R/W */

/* VexRiscv Custom External IRQ CSRs */
#define BAO_CSR_MIM               0xBC0u
#define BAO_CSR_MIP_VEX           0xFC0u
#define BAO_CPU_IRQ_USB_UDC       1u  /* IRQ_ARRAY1 (also NVIC 145 in legacy naming) */
#define BAO_CPU_IRQ_UART          5u
#define BAO_CPU_IRQ_SPI           6u
#define BAO_CPU_IRQ_I2C           7u
#define BAO_CPU_IRQ_IOX           10u /* IRQ_ARRAY10 (NVIC 144) */
#define BAO_CPU_IRQ_I2C_ERR       12u /* IRQ_ARRAY12 (latched without MIM enable) */
#define BAO_CPU_IRQ_TICKTIMER     20u
#define BAO_CPU_IRQ_TIMER0        30u

static inline uint32_t bao_irqarray_base(uint32_t idx) {
    if (idx <= 1u) {
        return BAO_IRQARRAY0_BASE + (idx * 0x1000u);
    }
    if (idx <= 9u) {
        return BAO_IRQARRAY2_BASE + ((idx - 2u) * 0x1000u);
    }
    if (idx <= 19u) {
        return BAO_IRQARRAY10_BASE + ((idx - 10u) * 0x1000u);
    }
    return 0u;
}

/* =========================================================================
 * 2. Peripheral Register Offsets & Bit Definitions
 * ========================================================================= */

/* --- IOX (0x5012_F000) --- */
#define BAO_IOX_CRAFSEL(idx)      (BAO_IOX_BASE + 0x000u + ((uint32_t)(idx) * 4u))
#define BAO_IOX_INTCR(line)       (BAO_IOX_BASE + 0x100u + ((uint32_t)(line) * 4u))
#define BAO_IOX_INTFR             (BAO_IOX_BASE + 0x120u) /* W1C REVERSED: bit0=IT7..bit7=IT0! */
#define BAO_IOX_GPIOOUT(port)     (BAO_IOX_BASE + 0x130u + ((uint32_t)(port) * 4u))
#define BAO_IOX_GPIOOE(port)      (BAO_IOX_BASE + 0x148u + ((uint32_t)(port) * 4u))
#define BAO_IOX_GPIOPU(port)      (BAO_IOX_BASE + 0x160u + ((uint32_t)(port) * 4u))
#define BAO_IOX_GPIOIN(port)      (BAO_IOX_BASE + 0x178u + ((uint32_t)(port) * 4u))
#define BAO_IOX_BIOSEL            (BAO_IOX_BASE + 0x200u)
#define BAO_IOX_SCHMITT(port)     (BAO_IOX_BASE + 0x230u + ((uint32_t)(port) * 4u))
#define BAO_IOX_RATCLR(port)      (BAO_IOX_BASE + 0x248u + ((uint32_t)(port) * 4u))
#define BAO_IOX_DRVSEL(port)      (BAO_IOX_BASE + 0x260u + ((uint32_t)(port) * 4u))

#define BAO_IOX_AF0               0u
#define BAO_IOX_AF1               1u
#define BAO_IOX_AF2               2u
#define BAO_IOX_AF3               3u

#define BAO_INTCR_MODE_RISE       0u
#define BAO_INTCR_MODE_FALL       1u
#define BAO_INTCR_MODE_HIGH       2u
#define BAO_INTCR_MODE_LOW        3u
#define BAO_INTCR_INTEN           (1u << 9)
#define BAO_INTCR_WKUPE           (1u << 10)
/* Reversed INTFR bit for INTCR line 0..7 */
#define BAO_INTFR_BIT(line)       (1u << (7u - ((uint32_t)(line) & 7u)))

/* --- UDMA Common (0x5010_0000) --- */
#define BAO_UDMA_CTRL_CG          (BAO_UDMA_CTRL_BASE + 0x000u)
#define BAO_UDMA_CG_UART0         (1u << 0)
#define BAO_UDMA_CG_UART2         (1u << 2)
#define BAO_UDMA_CG_SPIM1         (1u << 5)
#define BAO_UDMA_CG_SPIM2         (1u << 6)
#define BAO_UDMA_CG_I2C0          (1u << 8)
#define BAO_UDMA_CG_ADC           (1u << 19)

#define BAO_UDMA_RX_SADDR         0x00u
#define BAO_UDMA_RX_SIZE          0x04u
#define BAO_UDMA_RX_CFG           0x08u
#define BAO_UDMA_TX_SADDR         0x10u
#define BAO_UDMA_TX_SIZE          0x14u
#define BAO_UDMA_TX_CFG           0x18u
#define BAO_UDMA_CMD_SADDR        0x20u
#define BAO_UDMA_CMD_SIZE         0x24u
#define BAO_UDMA_CMD_CFG          0x28u

#define BAO_UDMA_CFG_CONT         (1u << 0)
#define BAO_UDMA_CFG_SIZE_8       (0u << 1)
#define BAO_UDMA_CFG_SIZE_16      (1u << 1)
#define BAO_UDMA_CFG_SIZE_32      (2u << 1)
#define BAO_UDMA_CFG_EN           (1u << 4)
#define BAO_UDMA_CFG_PENDING      (1u << 5)
#define BAO_UDMA_CFG_CLR          (1u << 6)

/* --- UDMA UART Extra Regs --- */
#define BAO_UART_STATUS           0x20u
#define BAO_UART_SETUP            0x24u
#define BAO_UART_ERROR            0x28u
#define BAO_UART_IRQ_EN           0x2Cu
#define BAO_UART_VALID            0x30u
#define BAO_UART_DATA             0x34u
#define BAO_UART_STATUS_TX_BUSY   (1u << 0)
#define BAO_UART_STATUS_RX_BUSY   (1u << 1)
#define BAO_UART_SETUP_BITS_8     (3u << 1)
#define BAO_UART_SETUP_TX_EN      (1u << 8)
#define BAO_UART_SETUP_RX_EN      (1u << 9)
#define BAO_UART_SETUP_DIV(d)     (((uint32_t)(d) & 0xFFFFu) << 16)

/* --- UDMA SPIM Command Words (32-bit, written to IFRAM CMD buffer) --- */
#define BAO_SPI_CMD_CFG(cpol, cpha, div) \
    ((0x0u << 28) | (((uint32_t)(cpol) & 1u) << 9) | (((uint32_t)(cpha) & 1u) << 8) | ((uint32_t)(div) & 0xFFu))
#define BAO_SPI_CMD_SOT(cs) \
    ((0x1u << 28) | ((uint32_t)(cs) & 0x3u))
#define BAO_SPI_CMD_SEND_CMD(quad, nbits, val) \
    ((0x2u << 28) | (((uint32_t)(quad) & 1u) << 27) | ((((uint32_t)(nbits) - 1u) & 0x1Fu) << 16) | ((uint32_t)(val) & 0xFFFFu))
#define BAO_SPI_CMD_DUMMY(cycles) \
    ((0x4u << 28) | ((((uint32_t)(cycles) - 1u) & 0x1Fu) << 16))
#define BAO_SPI_CMD_TX_DATA(quad, lsb, bitsword, words) \
    ((0x6u << 28) | (((uint32_t)(quad) & 1u) << 27) | (((uint32_t)(lsb) & 1u) << 26) | \
     ((((uint32_t)(bitsword) - 1u) & 0x1Fu) << 16) | ((((uint32_t)(words) - 1u) & 0xFFFFu)))
#define BAO_SPI_CMD_RX_DATA(quad, lsb, bitsword, words) \
    ((0x7u << 28) | (((uint32_t)(quad) & 1u) << 27) | (((uint32_t)(lsb) & 1u) << 26) | \
     ((((uint32_t)(bitsword) - 1u) & 0x1Fu) << 16) | ((((uint32_t)(words) - 1u) & 0xFFFFu)))
/* ANTI-TAMPER RULE: EOT evt MUST ALWAYS be 0! (evt=1 trips RRC one-way counters via evc.sv!) */
#define BAO_SPI_CMD_EOT(cs_keep) \
    ((0x9u << 28) | (((uint32_t)(cs_keep) & 1u) << 1) | 0u)
/* Silicon Erratum: FULL_DUPLEX opcode is 0xC, NOT 0x8 (0x8 is RPT)! */
#define BAO_SPI_CMD_FULL_DUPLEX(lsb, bitsword, words) \
    ((0xCu << 28) | (((uint32_t)(lsb) & 1u) << 26) | \
     ((((uint32_t)(bitsword) - 1u) & 0x1Fu) << 16) | ((((uint32_t)(words) - 1u) & 0xFFFFu)))

/* --- UDMA I2C Extra Regs & Command Opcodes --- */
#define BAO_I2C_STATUS            0x30u
#define BAO_I2C_SETUP             0x34u
#define BAO_I2C_STATUS_BUSY       (1u << 0)
#define BAO_I2C_SETUP_RESET       (1u << 0)

#define BAO_I2C_CMD_START         (0x0u << 28)
#define BAO_I2C_CMD_STOP          (0x2u << 28)
#define BAO_I2C_CMD_RD_ACK        (0x4u << 28)
#define BAO_I2C_CMD_RD_NACK       (0x6u << 28)
#define BAO_I2C_CMD_WRB(byte)     ((0x7u << 28) | ((uint32_t)(byte) & 0xFFu))
#define BAO_I2C_CMD_WR            (0x8u << 28)
#define BAO_I2C_CMD_EOT           (0x9u << 28)
#define BAO_I2C_CMD_REPEAT(n)     ((0xCu << 28) | ((uint32_t)(n) & 0xFFFFu))
#define BAO_I2C_CMD_CFG(div)      ((0xEu << 28) | ((uint32_t)(div) & 0xFFFFu))

#define BAO_IRQ12_I2C_NACK(inst)  (1u << (8u + (uint32_t)(inst)))
#define BAO_IRQ12_I2C_BUSY(inst)  (1u << (12u + (uint32_t)(inst)))

/* --- PWM (0x5012_0000) --- */
#define BAO_PWM_CMD               0x00u
#define BAO_PWM_CONFIG            0x04u
#define BAO_PWM_THRESHOLD         0x08u
#define BAO_PWM_TH_CH(ch)         (0x0Cu + ((uint32_t)(ch) * 4u))
#define BAO_PWM_COUNTER           0x2Cu
#define BAO_PWM_EVENT_CFG         (BAO_PWM_BASE + 0x100u)
#define BAO_PWM_CG                (BAO_PWM_BASE + 0x104u)
#define BAO_PWM_PREFD(s)          (BAO_PWM_BASE + 0x140u + ((uint32_t)(s) * 4u))

#define BAO_PWM_CMD_START         (1u << 0)
#define BAO_PWM_CMD_STOP          (1u << 1)
#define BAO_PWM_CMD_UPDATE        (1u << 2)
#define BAO_PWM_CMD_RESET         (1u << 3)
#define BAO_PWM_CMD_ARM           (1u << 4)
#define BAO_PWM_CFG_CLKSEL_PCLK   (0u << 11)
#define BAO_PWM_CFG_SAWTOOTH      (1u << 12)
#define BAO_PWM_CFG_PRESC(p)      (((uint32_t)(p) & 0xFFu) << 16)
#define BAO_PWM_TH_MODE_SET       (0u << 16)
#define BAO_PWM_TH_MODE_CLEAR     (4u << 16)
#define BAO_PWM_TH_MODE_CLR_SET   (3u << 16)

/* --- BIO_BDMA SFR Bank (0x5012_4000) --- */
#define BAO_BIO_CTRL              (BAO_BIO_BDMA_BASE + 0x00u)
#define BAO_BIO_CFGINFO           (BAO_BIO_BDMA_BASE + 0x04u)
#define BAO_BIO_CONFIG            (BAO_BIO_BDMA_BASE + 0x08u)
#define BAO_BIO_FLEVEL            (BAO_BIO_BDMA_BASE + 0x0Cu)
#define BAO_BIO_TXF(f)            (BAO_BIO_BDMA_BASE + 0x10u + ((uint32_t)(f) * 4u))
#define BAO_BIO_RXF(f)            (BAO_BIO_BDMA_BASE + 0x20u + ((uint32_t)(f) * 4u))
#define BAO_BIO_EVENT_SET         (BAO_BIO_BDMA_BASE + 0x38u)
#define BAO_BIO_EVENT_CLR         (BAO_BIO_BDMA_BASE + 0x3Cu)
#define BAO_BIO_EVENT_STATUS      (BAO_BIO_BDMA_BASE + 0x40u)
#define BAO_BIO_EXTCLOCK          (BAO_BIO_BDMA_BASE + 0x44u)
#define BAO_BIO_FIFO_CLR          (BAO_BIO_BDMA_BASE + 0x48u)
#define BAO_BIO_QDIV(c)           (BAO_BIO_BDMA_BASE + 0x50u + ((uint32_t)(c) * 4u))
#define BAO_BIO_DBG(c)            (BAO_BIO_BDMA_BASE + 0x84u + ((uint32_t)(c) * 4u))
#define BAO_BIO_MEM_GUTTER        (BAO_BIO_BDMA_BASE + 0xA0u) /* Write-only (E11) */
#define BAO_BIO_PERI_GUTTER       (BAO_BIO_BDMA_BASE + 0xA4u) /* Write-only (E11) */
#define BAO_BIO_FILTER_BASE(w)    (BAO_BIO_BDMA_BASE + 0xE0u + ((uint32_t)(w) * 8u))
#define BAO_BIO_FILTER_BOUNDS(w)  (BAO_BIO_BDMA_BASE + 0xE4u + ((uint32_t)(w) * 8u))

#define BAO_BIO_CFG_DISABLE_FILTER_PERI (1u << 6) /* Unconnected in silicon (E11) */
#define BAO_BIO_CFG_DISABLE_FILTER_MEM  (1u << 7) /* Disables BOTH mem & peri filters (MUST be 0!) */
#define BAO_BIO_E15_PARK_EBREAK_INSN    0x00100073u /* RV32I ebreak sentinel for BIO Erratum E15 */

#define BAO_BIO_CTRL_EN(c)        (1u << (uint32_t)(c))
#define BAO_BIO_CTRL_RESTART(c)   (1u << (4u + (uint32_t)(c)))
#define BAO_BIO_CTRL_CLKDIV_RST(c) (1u << (8u + (uint32_t)(c)))

/* --- CGU (0x4004_0000), RCU (0x4004_0080), WDT (0x4004_1000), KPC & AOBUREG --- */
#define BAO_CGU_OSC_CTRL          (BAO_CGU_BASE + 0x00u)
#define BAO_CGU_PLL_CTRL          (BAO_CGU_BASE + 0x04u)
#define BAO_CGU_PLL_MN            (BAO_CGU_BASE + 0x08u)
#define BAO_CGU_FD_FCLK           (BAO_CGU_BASE + 0x10u)
#define BAO_CGU_FD_ACLK           (BAO_CGU_BASE + 0x14u)
#define BAO_CGU_FD_PCLK           (BAO_CGU_BASE + 0x18u)
#define BAO_CGU_FD_PERCLK         (BAO_CGU_BASE + 0x1Cu)
#define BAO_CGU_SET               (BAO_CGU_BASE + 0x3Cu)

#define BAO_CGU_XOSC_EN           (1u << 0)
#define BAO_CGU_XOSC_RDY          (1u << 1)
#define BAO_CGU_PLL_EN            (1u << 0)
#define BAO_CGU_PLL_BYPASS        (1u << 1)
#define BAO_CGU_PLL_LOCK          (1u << 31)
#define BAO_CGU_FD_FCLK_700M_FAST 0x070001FFu /* Verified Dabao SDK fast-mode 700 MHz BIO */
#define BAO_CGU_FD_ACLK_DIV2      0x00000002u /* 700 MHz / 2 = 350 MHz VexRiscv ACLK */
#define BAO_CGU_FD_PCLK_DIV8      0x00000008u /* 350 MHz / 8 = 43.75 MHz APB PCLK */
#define BAO_CGU_FD_PERCLK_INT7    0x00000007u /* Integer-only div (frac broken): ~99 MHz perclk */
#define BAO_CGU_SET_COMMIT        0x00000032u /* Mandatory magic commit value for CGU */

#define BAO_RCU_RST_STAT          (BAO_RCU_BASE + 0x00u)
#define BAO_RCU_SW_RST            (BAO_RCU_BASE + 0x04u)
#define BAO_RCU_STAT_POR          (1u << 0)
#define BAO_RCU_STAT_AORSTN       (1u << 1)
#define BAO_RCU_STAT_WDT          (1u << 2)
#define BAO_RCU_STAT_PMU_WAKE     (1u << 3)
#define BAO_RCU_STAT_SW           (1u << 4)

#define BAO_WDT_LOAD              (BAO_WDT_BASE + 0x000u)
#define BAO_WDT_VALUE             (BAO_WDT_BASE + 0x004u)
#define BAO_WDT_CONTROL           (BAO_WDT_BASE + 0x008u)
#define BAO_WDT_INTCLR            (BAO_WDT_BASE + 0x00Cu)
#define BAO_WDT_RIS               (BAO_WDT_BASE + 0x010u)
#define BAO_WDT_MIS               (BAO_WDT_BASE + 0x014u)
#define BAO_WDT_LOCKCR            (BAO_WDT_BASE + 0xC00u)
#define BAO_WDT_CTRL_INTEN        (1u << 0)
#define BAO_WDT_CTRL_RESEN        (1u << 1)
#define BAO_WDT_UNLOCK_KEY        0x1ACCE551u
#define BAO_WDT_LOCK_VAL          0x00000001u

#define BAO_KPC_CTRL              (BAO_KPC_BASE + 0x00u)
#define BAO_AOBUREG(idx)          (BAO_AOBUREG_BASE + (((uint32_t)(idx) & 7u) * 4u))

/* --- UDMA ADC (0x5011_4000) --- */
#define BAO_ADC_CR_CFG            (BAO_UDMA_ADC_BASE + 0x10u)
#define BAO_ADC_DATA_RAW          (BAO_UDMA_ADC_BASE + 0x14u)
#define BAO_ADC_STATUS            (BAO_UDMA_ADC_BASE + 0x18u)
#define BAO_ADC_CR_START          (1u << 8)
#define BAO_ADC_STATUS_EOC        (1u << 0)

/* --- AON / PMU (0x4006_0000) & Internal RTC (0x4006_1000) --- */
#define BAO_AON_CLK32K_SEL        (BAO_AON_PMU_BASE + 0x00u)
#define BAO_AON_CLK1HZ_FD         (BAO_AON_PMU_BASE + 0x04u)
#define BAO_PMU_WKUPMASK          (BAO_AON_PMU_BASE + 0x08u)
#define BAO_PMU_WKUPSTAT          (BAO_AON_PMU_BASE + 0x0Cu)
#define BAO_PMU_CR                (BAO_AON_PMU_BASE + 0x10u)
#define BAO_PMU_CRLP              (BAO_AON_PMU_BASE + 0x14u)
#define BAO_PMU_CRPD              (BAO_AON_PMU_BASE + 0x18u)
#define BAO_PMU_PDAR              (BAO_AON_PMU_BASE + 0x1Cu)

#define BAO_PMU_WAKE_RTC          (1u << 1)
#define BAO_PMU_WAKE_PF0          (1u << 8)  /* maps to bit 16 in PMU_WKUPMASK (0=unmasked) */
#define BAO_PMU_WAKE_PF1          (1u << 9)  /* maps to bit 17 in PMU_WKUPMASK (0=unmasked) */
#define BAO_PMU_CRPD_DEFAULT      0x0Cu      /* Keeps POC+IOUT, disables VR25 & VR85A/D */
#define BAO_PMU_PDAR_ENTER        0x5Au

#define BAO_RTC_DR                (BAO_RTC_BASE + 0x00u)
#define BAO_RTC_MR                (BAO_RTC_BASE + 0x04u)
#define BAO_RTC_LR                (BAO_RTC_BASE + 0x08u)
#define BAO_RTC_CR                (BAO_RTC_BASE + 0x0Cu)
#define BAO_RTC_IMSC              (BAO_RTC_BASE + 0x10u)
#define BAO_RTC_RIS               (BAO_RTC_BASE + 0x14u)
#define BAO_RTC_MIS               (BAO_RTC_BASE + 0x18u)
#define BAO_RTC_ICR               (BAO_RTC_BASE + 0x1Cu)

/* --- TickTimer (0xE001_B000) & Timer0 (0xE001_C000) --- */
#define BAO_TICKTIMER_CONTROL         (BAO_TICKTIMER_BASE + 0x00u)
#define BAO_TICKTIMER_TIME1           (BAO_TICKTIMER_BASE + 0x04u)
#define BAO_TICKTIMER_TIME0           (BAO_TICKTIMER_BASE + 0x08u)
#define BAO_TICKTIMER_MSLEEP1         (BAO_TICKTIMER_BASE + 0x0Cu)
#define BAO_TICKTIMER_MSLEEP0         (BAO_TICKTIMER_BASE + 0x10u)
#define BAO_TICKTIMER_EV_STATUS       (BAO_TICKTIMER_BASE + 0x14u)
#define BAO_TICKTIMER_EV_PENDING      (BAO_TICKTIMER_BASE + 0x18u)
#define BAO_TICKTIMER_EV_ENABLE       (BAO_TICKTIMER_BASE + 0x1Cu)
#define BAO_TICKTIMER_CLOCKS_PER_TICK (BAO_TICKTIMER_BASE + 0x20u)
#define BAO_TICKTIMER_CTRL_RESET      (1u << 0)

#define BAO_TIMER0_LOAD           (BAO_TIMER0_BASE + 0x00u)
#define BAO_TIMER0_RELOAD         (BAO_TIMER0_BASE + 0x04u)
#define BAO_TIMER0_EN             (BAO_TIMER0_BASE + 0x08u)
#define BAO_TIMER0_UPDATE_VALUE   (BAO_TIMER0_BASE + 0x0Cu)
#define BAO_TIMER0_VALUE          (BAO_TIMER0_BASE + 0x10u)
#define BAO_TIMER0_EV_PENDING     (BAO_TIMER0_BASE + 0x18u)

/* --- Corigine USB 2.0 HS UDC (0x5020_2000) --- */
#define BAO_UDC_DEVCAP            (BAO_UDC_DEV_BASE + 0x00u)
#define BAO_UDC_DEVCONFIG         (BAO_UDC_DEV_BASE + 0x10u)
#define BAO_UDC_EVENTCONFIG       (BAO_UDC_DEV_BASE + 0x14u)
#define BAO_UDC_USBCMD            (BAO_UDC_DEV_BASE + 0x20u)
#define BAO_UDC_USBSTS            (BAO_UDC_DEV_BASE + 0x24u)
#define BAO_UDC_DCBAPLO           (BAO_UDC_DEV_BASE + 0x28u)
#define BAO_UDC_DCBAPHI           (BAO_UDC_DEV_BASE + 0x2Cu)
#define BAO_UDC_PORTSC            (BAO_UDC_DEV_BASE + 0x30u)
#define BAO_UDC_DOORBELL          (BAO_UDC_DEV_BASE + 0x40u)
#define BAO_UDC_EPENABLE          (BAO_UDC_DEV_BASE + 0x60u)
#define BAO_UDC_EPRUNNING         (BAO_UDC_DEV_BASE + 0x64u)
#define BAO_UDC_CMDPARA0          (BAO_UDC_DEV_BASE + 0x70u)
#define BAO_UDC_CMDPARA1          (BAO_UDC_DEV_BASE + 0x74u)
#define BAO_UDC_CMDCTRL           (BAO_UDC_DEV_BASE + 0x78u)

#define BAO_UDC_IMAN              (BAO_UDC_UICR_BASE + 0x00u)
#define BAO_UDC_IMOD              (BAO_UDC_UICR_BASE + 0x04u)
#define BAO_UDC_ERSTSZ            (BAO_UDC_UICR_BASE + 0x08u)
#define BAO_UDC_ERSTBALO          (BAO_UDC_UICR_BASE + 0x10u)
#define BAO_UDC_ERSTBAHI          (BAO_UDC_UICR_BASE + 0x14u)
#define BAO_UDC_ERDPLO            (BAO_UDC_UICR_BASE + 0x18u)
#define BAO_UDC_ERDPHI            (BAO_UDC_UICR_BASE + 0x1Cu)

#define BAO_UDC_SPEED_FS          1u
#define BAO_UDC_SPEED_HS          3u
#define BAO_UDC_EV_CSC            (1u << 0)
#define BAO_UDC_EV_PEC            (1u << 1)
#define BAO_UDC_EV_PPC            (1u << 2)
#define BAO_UDC_EV_PRC            (1u << 3)
#define BAO_UDC_EV_PLC            (1u << 4)
#define BAO_UDC_EV_CEC            (1u << 5)
#define BAO_UDC_EV_SETUP          (1u << 16)
#define BAO_UDC_EV_DEFAULT_MASK   (BAO_UDC_EV_CSC | BAO_UDC_EV_PEC | BAO_UDC_EV_PPC | \
                                   BAO_UDC_EV_PRC | BAO_UDC_EV_PLC | BAO_UDC_EV_CEC | \
                                   BAO_UDC_EV_SETUP)

#define BAO_UDC_CMD_RUN_STOP      (1u << 0)
#define BAO_UDC_CMD_SOFT_RESET    (1u << 1)
#define BAO_UDC_CMD_INT_ENABLE    (1u << 2)
#define BAO_UDC_CMD_SYS_ERR_EN    (1u << 3)
#define BAO_UDC_CMD_FORCE_TERM    (1u << 11)

#define BAO_UDC_STS_HALTED        (1u << 0)
#define BAO_UDC_STS_SYS_ERR       (1u << 2)
#define BAO_UDC_STS_EINT          (1u << 3)
#define BAO_UDC_STS_IDLE          (1u << 12)

#define BAO_UDC_PORTSC_CCS        (1u << 0)
#define BAO_UDC_PORTSC_PR         (1u << 4)
#define BAO_UDC_PORTSC_SPEED_MASK (0xFu << 10)
#define BAO_UDC_PORTSC_SPEED_SH   10u
#define BAO_UDC_PORTSC_W1C_MASK   (0x7Fu << 17)

#define BAO_UDC_CMDCTRL_ACTIVE    (1u << 0)
#define BAO_UDC_CMDCTRL_TYPE(t)   (((uint32_t)(t) & 0xFu) << 4)
#define BAO_UDC_CMD_INIT_EP0      0u
#define BAO_UDC_CMD_UPD_EP0_MPS   1u
#define BAO_UDC_CMD_SET_ADDR      2u
#define BAO_UDC_CMD_CONFIG_EP     4u
#define BAO_UDC_CMD_SET_HALT      5u
#define BAO_UDC_CMD_CLEAR_HALT    6u
#define BAO_UDC_CMD_RESET_EP      7u
#define BAO_UDC_CMD_STOP_EP       8u

#define BAO_UDC_IMAN_IP           (1u << 0)
#define BAO_UDC_IMAN_IE           (1u << 1)
#define BAO_UDC_ERDP_EHB          (1u << 3)

/* =========================================================================
 * 3. Tamper-Address & DMA Safety Guards (Compile/Runtime Enforced)
 * ========================================================================= */

static inline bool bao_range_overlaps(uint32_t a_start, uint32_t a_end,
                                      uint32_t b_start, uint32_t b_end) {
    return (a_start <= b_end) && (b_start <= a_end);
}

/* Returns true iff [addr, addr+len-1] lies strictly within the public RO UUID slot */
static inline bool bao_addr_is_public_uuid(uint32_t addr, uint32_t len) {
    if (len == 0u) {
        return false;
    }
    uint32_t end = addr + (len - 1u);
    if (end < addr) {
        return false;
    }
    return (addr >= BAO_RRAM_UUID_BASE) && (end <= BAO_RRAM_UUID_END);
}

/*
 * Returns true if [addr, addr+len-1] touches ANY board-bricking tamper region,
 * broken SDIO RTL, or boot1 reserved console buffer (for WRITE accesses: blocks
 * the entire security RRAM including the read-only public UUID slot!).
 */
static inline bool bao_addr_is_tamper_write_forbidden(uint32_t addr, uint32_t len) {
    if (len == 0u) {
        return true;
    }
    uint32_t end = addr + (len - 1u);
    if (end < addr) {
        return true; /* 32-bit address wraparound */
    }
    /* RRC config registers (0x4000_0000..0x4000_FFFF): even a read bricks chip */
    if (bao_range_overlaps(addr, end, BAO_RRC_BASE, BAO_RRC_END)) {
        return true;
    }
    /* EVC event controller (0x4004_4000..0x4004_4FFF): RRAM one-way counters */
    if (bao_range_overlaps(addr, end, BAO_EVC_BASE, BAO_EVC_END)) {
        return true;
    }
    /* Broken SDIO host RTL (0x5010_D000..0x5010_DFFF) */
    if (bao_range_overlaps(addr, end, BAO_UDMA_SDIO_BASE, BAO_UDMA_SDIO_END)) {
        return true;
    }
    /* Top 4 KiB of IFRAM0 (0x5001_F000..0x5001_FFFF): boot1 console TX */
    if (bao_range_overlaps(addr, end, BAO_IFRAM0_BOOT1_BASE, BAO_IFRAM0_BOOT1_END)) {
        return true;
    }
    /* Immutable boot0/boot1 RRAM (0x6000_0000..0x6005_FFFF) */
    if (bao_range_overlaps(addr, end, BAO_RRAM_BOOT0_BASE, BAO_RRAM_BOOT_END)) {
        return true;
    }
    /* Security RRAM & one-way counters (0x603D_A000..0x603F_FFFF) */
    if (bao_range_overlaps(addr, end, BAO_RRAM_SEC_BASE, BAO_RRAM_END)) {
        return true;
    }
    return false;
}

/*
 * Returns true if [addr, addr+len-1] is tamper-forbidden for READ accesses.
 * Per R3-MED-04 / docs/baochip1x_hw_and_proof_spec.md, carves out ONLY the
 * 64-byte non-tamper public device UUID slot [0x603E_0000, 0x603E_003F] for
 * read-only access while still blocking all surrounding security RRAM!
 */
static inline bool bao_addr_is_tamper_forbidden(uint32_t addr, uint32_t len) {
    if (bao_addr_is_public_uuid(addr, len)) {
        return false;
    }
    return bao_addr_is_tamper_write_forbidden(addr, len);
}

/*
 * Returns true ONLY if [addr, addr+len-1] is strictly valid for UDMA or
 * Corigine USB UDC DMA (must reside in usable IFRAM0 or IFRAM1 — NEVER Main
 * SRAM 0x6100_0000, NEVER boot1 top 4 KiB 0x5001_F000, NEVER tamper regions!).
 */
static inline bool bao_addr_is_safe_dma(uint32_t addr, uint32_t len) {
    if (len == 0u) {
        return false;
    }
    uint32_t end = addr + (len - 1u);
    if (end < addr) {
        return false;
    }
    if (bao_addr_is_tamper_forbidden(addr, len)) {
        return false;
    }
    bool in_ifram0 = (addr >= BAO_IFRAM0_BASE) && (end <= BAO_IFRAM0_USABLE_END);
    bool in_ifram1 = (addr >= BAO_IFRAM1_BASE) && (end <= BAO_IFRAM1_END);
    return in_ifram0 || in_ifram1;
}

/*
 * Returns true ONLY if [addr, addr+len-1] is word-aligned, tamper-free, and
 * permitted for BIO Core 3 BDMA mem2mem copy (Main SRAM, usable IFRAM0/IFRAM1,
 * or read-only user RRAM program/storage).
 */
static inline bool bao_addr_is_safe_bio_dma(uint32_t addr, uint32_t len, bool is_write) {
    if (len == 0u || ((addr & 3u) != 0u) || ((len & 3u) != 0u)) {
        return false;
    }
    uint32_t end = addr + (len - 1u);
    if (end < addr) {
        return false;
    }
    if (bao_addr_is_tamper_forbidden(addr, len)) {
        return false;
    }
    if ((addr >= BAO_SRAM_BASE) && (end <= BAO_SRAM_END)) {
        return true;
    }
    if (bao_addr_is_safe_dma(addr, len)) {
        return true;
    }
    if (!is_write && (addr >= BAO_RRAM_PROG_BASE) && (end <= BAO_RRAM_STORAGE_END)) {
        return true;
    }
    return false;
}

/* =========================================================================
 * 4. MMIO, Barrier, D-Cache Flush (.word 0x500F), Delay & IFRAM Abstraction
 * ========================================================================= */

#if defined(BAO_HOST_MOCK)

/* Host behavioral mock hooks implemented in test_bao_x4p_drivers.c */
uint32_t bao_mock_mmio_read32(uint32_t addr);
void     bao_mock_mmio_write32(uint32_t addr, uint32_t val);
void     bao_mock_dcache_flush(void);
void     bao_mock_fence(void);
void     bao_mock_delay_us(uint32_t us);
void     bao_mock_delay_ms(uint32_t ms);
uint32_t bao_mock_millis(void);
void    *bao_mock_ifram_phys_to_host(uint32_t phys_addr);
uint32_t bao_mock_ifram_alloc_static(uint32_t offset, uint32_t size);
void    *bao_mock_sram_phys_to_host(uint32_t phys_addr);
int      bao_mock_rram_stage_commit_32b(uint32_t dst_addr, const uint32_t words[8]);
const uint8_t *bao_mock_rram_read_ptr(uint32_t addr, uint32_t len);
void     bao_rram_set_mock_write_fail(bool enable_fail);

static inline uint32_t bao_mmio_read32(uint32_t addr) {
    return bao_mock_mmio_read32(addr);
}
static inline void bao_mmio_write32(uint32_t addr, uint32_t val) {
    bao_mock_mmio_write32(addr, val);
}
static inline void bao_dcache_flush(void) {
    bao_mock_dcache_flush();
}
static inline void bao_fence(void) {
    bao_mock_fence();
}
static inline void bao_delay_us(uint32_t us) {
    bao_mock_delay_us(us);
}
static inline void bao_delay_ms(uint32_t ms) {
    bao_mock_delay_ms(ms);
}
static inline uint32_t bao_millis(void) {
    return bao_mock_millis();
}
static inline void *bao_ifram_ptr(uint32_t phys_addr) {
    return bao_mock_ifram_phys_to_host(phys_addr);
}
static inline void *bao_sram_ptr(uint32_t phys_addr) {
    return bao_mock_sram_phys_to_host(phys_addr);
}

#else /* Bare-metal Baochip-1x RV32IMAC */

static inline uint32_t bao_mmio_read32(uint32_t addr) {
    if (bao_addr_is_tamper_forbidden(addr, 4u)) {
        return 0u;
    }
    return *(volatile uint32_t *)(uintptr_t)addr;
}

static inline void bao_mmio_write32(uint32_t addr, uint32_t val) {
    if (bao_addr_is_tamper_write_forbidden(addr, 4u)) {
        return;
    }
    *(volatile uint32_t *)(uintptr_t)addr = val;
}

/*
 * VexRiscv custom D-cache flush instruction (.word 0x500F) preceded by fence
 * and followed by 4x nop (per Baochip-1x dabao-sdk bio_dma.h).
 */
static inline void bao_dcache_flush(void) {
    __asm__ volatile(
        "fence rw, rw\n\t"
        ".word 0x500F\n\t"
        "nop\n\t"
        "nop\n\t"
        "nop\n\t"
        "nop\n\t"
        ::: "memory"
    );
}

static inline void bao_fence(void) {
    __asm__ volatile("fence rw, rw" ::: "memory");
}

static inline uint32_t bao_millis(void) {
    return bao_mmio_read32(BAO_TICKTIMER_TIME0);
}

static inline void bao_delay_us(uint32_t us) {
    /* Timer0 down-counter clocked at ACLK = 350 MHz (350 ticks/us); uint64_t prevents overflow! */
    uint64_t rem = (uint64_t)us * 350ULL;
    while (rem > 0ULL) {
        uint32_t chunk = (rem > 0xFFFFFFFFULL) ? 0xFFFFFFFFu : (uint32_t)rem;
        bao_mmio_write32(BAO_TIMER0_EN, 0u);
        bao_mmio_write32(BAO_TIMER0_RELOAD, 0u);
        bao_mmio_write32(BAO_TIMER0_LOAD, chunk);
        bao_mmio_write32(BAO_TIMER0_EN, 1u);
        for (;;) {
            bao_mmio_write32(BAO_TIMER0_UPDATE_VALUE, 1u);
            if (bao_mmio_read32(BAO_TIMER0_VALUE) == 0u) {
                break;
            }
        }
        bao_mmio_write32(BAO_TIMER0_EN, 0u);
        rem -= (uint64_t)chunk;
    }
}

static inline void bao_delay_ms(uint32_t ms) {
    uint32_t start = bao_millis();
    while ((uint32_t)(bao_millis() - start) < ms) {
        __asm__ volatile("nop");
    }
}

static inline void *bao_ifram_ptr(uint32_t phys_addr) {
    return (void *)(uintptr_t)phys_addr;
}

static inline void *bao_sram_ptr(uint32_t phys_addr) {
    return (void *)(uintptr_t)phys_addr;
}

#endif /* BAO_HOST_MOCK */

/*
 * Static IFRAM0/IFRAM1 DMA buffer partitioning (all verified safe & disjoint):
 *   IFRAM0 (0x5000_0000..0x5001_EFFF, 124 KiB; top 4 KiB 0x5001_F000 untouched):
 *     0x5000_0000 .. 0x5000_0FFF ( 4 KiB): SPIM2 EPD command + 4 KiB bounce buffer
 *     0x5000_1000 .. 0x5000_2FFF ( 8 KiB): SPIM2 EPD double-buffered async plane chunk
 *     0x5000_3000 .. 0x5000_3FFF ( 4 KiB): I2C0 command + TX/RX bounce buffer
 *     0x5000_4000 .. 0x5000_5FFF ( 8 KiB): SPIM1 microSD command + 4 KiB sector bounce
 *     0x5000_6000 .. 0x5000_7FFF ( 8 KiB): UART0 TTIHP27a bridge TX/RX DMA buffers
 *   IFRAM1 (0x5002_0000..0x5003_FFFF, 128 KiB):
 *     0x5002_0000 .. 0x5002_4FFF (20 KiB): Corigine USB 2.0 HS UDC working set (5 pages)
 *     0x5002_5000 .. 0x5002_6FFF ( 8 KiB): USB MSC SCSI bulk sector bounce buffer
 */
#define BAO_DMA_EPD_CMD_ADDR      0x50000000u /*  256 B */
#define BAO_DMA_EPD_TX_BUF0       0x50001000u /* 4096 B */
#define BAO_DMA_EPD_TX_BUF1       0x50002000u /* 4096 B */
#define BAO_DMA_I2C0_CMD_ADDR     0x50003000u /*  512 B */
#define BAO_DMA_I2C0_TX_ADDR      0x50003400u /*  512 B */
#define BAO_DMA_I2C0_RX_ADDR      0x50003800u /*  512 B */
#define BAO_DMA_SD_CMD_ADDR       0x50004000u /*  256 B */
#define BAO_DMA_SD_TX_ADDR        0x50004400u /* 1024 B */
#define BAO_DMA_SD_RX_ADDR        0x50004800u /* 1024 B */
#define BAO_DMA_UART0_TX_ADDR     0x50006000u /* 4096 B */
#define BAO_DMA_UART0_RX_ADDR     0x50007000u /* 4096 B */
#define BAO_DMA_UDC_BASE_ADDR     0x50020000u /* 20480 B (20 KiB exact) */
#define BAO_DMA_MSC_BOUNCE_ADDR   0x50025000u /* 8192 B */

#ifdef __cplusplus
}
#endif

#endif /* BAO_X4P_REGS_H */
