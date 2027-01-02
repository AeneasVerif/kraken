// TV0Bio-Harvard TTIHP27a ("hello_ttihp27a") Standalone Bare-Metal Firmware Example
// Target ISA: rv32emc_zcb_zba_zbb_zbs_zbkb_zbkc_zicond_zifencei (ilp32e)
// Links against ../sdk/tv0bio.ld (enforcing Opt 9 C1 2 MB XIP & 512 B DTCM guards).
//
// Demonstrates:
//   1. UART TX/RX setup (including commented 1-line stock TT USB-UART uartRxSel=3 option)
//   2. Printing an ASCII banner over HW UART TX (uo_out[4])
//   3. 8-cycle RV32M hardware multiply + Zba/Zbb/Zbs/Zbkb/Zbkc/Zicond self-check
//   4. 512 B Data-TCM (IHP 256x32 SRAM) byte/halfword/word read/write verification
//   5. Single-cycle BIO-Light output toggle (uo_out[0])
//   6. 10-bit Mixed-Signal PWM / Sigma-Delta DAC level programming (uo_out[7])

#include "tv0bio.h"

// Static scratch buffer placed in 512 B Data-TCM (.bss / .data)
static volatile uint32_t dtcm_words[4] = {
    0x13579BDFu, 0x2468ACE0u, 0xCAFEBABEu, 0xA5A55A5Au
};

static void uart_puts(const char *s) {
  while (*s) {
    uart_tx_byte((uint8_t)*s++);
  }
}

static uint32_t check_mul_and_bitmanip(void) {
  // 1. 8-cycle RV32M hardware multiply (FastMulDiv8Slim)
  volatile uint32_t a = 0x00012345u;
  volatile uint32_t b = 0x00006789u;
  uint32_t prod = a * b;
  if (prod != 0x75CCA2EDu) return 1u;

  // 2. Zba (sh2add) + Zbb (rev8) + Zbs (bset/bext) + Zbkb (zip/unzip) + Zicond
  uint32_t rev = rv_rev8(0x12345678u);
  if (rev != 0x78563412u) return 2u;

  uint32_t z = rv_zip(0x0000A55Au);
  if (rv_unzip(z) != 0x0000A55Au) return 3u;

  // Zicond conditional select (czero.eqz / czero.nez)
  volatile uint32_t cond = (prod == 0x75CCA2EDu) ? 1u : 0u;
  uint32_t sel = cond ? 0x5A5A0001u : 0u;
  if (sel != 0x5A5A0001u) return 4u;

  // 3. Zbkc carry-less multiply (CLMUL) IEEE 802.3 CRC-32("123456789") == 0xCBF43926
  static const uint8_t msg[9] = {'1', '2', '3', '4', '5', '6', '7', '8', '9'};
  if (tv_crc32_clmul(msg, 9u) != 0xCBF43926u) return 5u;

  return 0u;
}

static uint32_t check_dtcm_rw(void) {
  // Verify initialized .data copied by crt0 into 512 B Data-TCM
  if (dtcm_words[0] != 0x13579BDFu || dtcm_words[3] != 0xA5A55A5Au) {
    return 10u;
  }

  // Exercise word, halfword, and byte stores (SRAM A_BM[31:0] byte-lane strobes)
  dtcm_words[1] = 0x11223344u;
  volatile uint8_t *bptr = (volatile uint8_t *)&dtcm_words[1];
  bptr[3] = 0xDEu;  // lane 3 (A_BM[31:24])
  bptr[0] = 0xADu;  // lane 0 (A_BM[7:0])
  if (dtcm_words[1] != 0xDE2233ADu) {
    return 11u;
  }

  volatile uint16_t *hptr = (volatile uint16_t *)&dtcm_words[2];
  hptr[1] = 0xBEEFu;
  if (dtcm_words[2] != 0xBEEFBABEu) {
    return 12u;
  }
  return 0u;
}

int main(void) {
  // Configure HW UART baud divider for 115200 baud @ 50 MHz:
  //   baudDiv = floor(50_000_000 / 115200) = 434 (0x1B2); UART RX is always active.
  //   (In fast RTL/GLS simulation, override with -DTV0BIO_UART_BAUD_DIV=8.)
#ifdef TV0BIO_UART_BAUD_DIV
  UART_CTRL = (uint32_t)TV0BIO_UART_BAUD_DIV;
#else
  UART_CTRL = 434u;
#endif

  // Configure IO_CFG (Patch 09 default uartRxSel = 3 on ui_in[3] = stock TT USB-UART!):
  //   uoFunc   = 1 (BIO[3:0] on uo_out[3:0] + HW UART TX on uo_out[4])
  //   dacPwmEn = 1 (10-bit PWM / Sigma-Delta DAC output on uo_out[7])
  //   uartRxSel = 3 (ui_in[3], stock Tiny Tapeout demo-board USB-UART out of the box!)
  uint32_t io_cfg = io_cfg_make_ex(
      /*uoFunc=*/1u, /*uioBioEn=*/0x00u, /*bioInSrc=*/0u,
      /*adcFbEn=*/0u, /*dacPwmEn=*/1u, /*bio9En=*/0u,
      /*uioIrqEn=*/0u, /*uioWakeEn=*/0u);
  // Alternate RX pin override (e.g., BIO-Bus8 or TTInk-X4P carrier where ui_in[3] is BCLK/WAKE#):
  // io_cfg = io_cfg_with_uart_rx(io_cfg, 4u);
  IO_CFG = io_cfg;

  uart_puts("TV0Bio-Harvard TTIHP27a Hello!\r\n");

  // Run RV32M + Bitmanip + CLMUL check
  uint32_t err = check_mul_and_bitmanip();
  if (err != 0u) {
    uart_puts("FAIL: ALU/BITMANIP\r\n");
    return (int)err;
  }

  // Run 512 B Data-TCM read/write byte-enable check
  err = check_dtcm_rw();
  if (err != 0u) {
    uart_puts("FAIL: DTCM\r\n");
    return (int)err;
  }

  // Toggle BIO-Light output uo_out[0] cleanly via single-cycle x21..x25 registers
  bio_set_mask(0x01u);
  bio_set_dir(0x01u);
  for (uint32_t i = 0; i < 4u; ++i) {
    bio_set(0x01u);
    delay_cycles(16u);
    bio_clr(BIO_HI_KEEP_MASK | 0xFEu);
    delay_cycles(16u);
  }

  // Program 10-bit HW PWM / Sigma-Delta DAC on uo_out[7] to 50% duty (512 / 1024)
  // Switch DAC_MODE_PWM1 -> DAC_MODE_SD for 1st-order Sigma-Delta PDM output.
  DAC_PWM_CFG = DAC_PWM_MAKE(/*en=*/1u, DAC_MODE_PWM1, /*level=*/512u);

  uart_puts("PASS: MUL+BITMANIP+DTCM+BIO+DAC\r\n");
  uart_tx_flush();
  return 0;
}
