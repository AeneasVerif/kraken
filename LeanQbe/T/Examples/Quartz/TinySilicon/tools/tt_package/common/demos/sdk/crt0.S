// Bare-metal startup for locked 1,259-FF TV0Bio-Harvard (Pass-5BC)
// Auto-detects bootPort from IO_CFG[20:19]:
//   - bootPort 00 / 01: switches QSPI to Quad 0xEB (/2 SCK, rxLate=1 unless TV0BIO_SLOW_SPI)
//   - bootPort 10:      keeps 1-bit SPI 0x03 (quadEn=0), sets slowDiv=0 (/2 SCK) + rxLate=1
//                       unless TV0BIO_SLOW_SPI is defined (for slow-corner GLS + TT mux!)
// Initializes .data/.bss inside 512B D-TCM, calls main(), writes PASS (0x8E) or FAIL (0x8F)
// to SIM_ROI_CTRL (and bioOut if BIO_STATUS_OUT), and halts cleanly.

.section .text.init, "ax"
.globl _start
.type _start, @function
_start:
  j _boot

// 64B-aligned vectored M-mode trap table at 0x0040
.section .text.vec, "ax"
.p2align 6
.globl _vec_table
_vec_table:
  j isr_timer_vec    // cause 0 (+0x00)
  j isr_uart_vec     // cause 1 (+0x04)
  j isr_default_vec  // cause 2 (+0x08)
  j isr_fault_vec    // cause 3 (+0x0C)
  j isr_sdtrig_vec   // cause 4 (+0x10)

.section .text.init, "ax"
.globl _boot
_boot:
  lui  a5, 0x800          // a5 = MMIO_BASE (0x00800000)

  // Read bootPort = IO_CFG[20:19]
  lw   a3, 0x24(a5)
  srli a3, a3, 19
  andi a3, a3, 3
  li   a2, 2
  beq  a3, a2, _cfg_1bit

  // bootPort 00 or 01: enable Quad 0xEB + rxLate=1
#ifdef TV0BIO_SLOW_SPI
  li   a4, 0x803          // quadEn=1, slowDiv=1 (/4), rxLate=1
#else
  li   a4, 0x801          // quadEn=1, slowDiv=0 (/2), rxLate=1
#endif
  j    _cfg_qspi

_cfg_1bit:
  // bootPort 10 (1-bit SPI Flash, frees all 8 uio[7:0]!): keep quadEn=0!
#ifdef TV0BIO_SLOW_SPI
  li   a4, 0x802          // quadEn=0, slowDiv=1 (/4), rxLate=1 (safe for 28ns TT mux GLS!)
#else
  li   a4, 0x800          // quadEn=0, slowDiv=0 (/2), rxLate=1
#endif

_cfg_qspi:
  sw   a4, 0x20(a5)

  // Enable HW UART TX on uo_out[4] (uoFunc=1) + hardware default uartRxSel=3 (ui_in[3]), faultInSel=5
  // Keep uioBioEn=0x00 initially (demos enable uioBioEn explicitly as needed)
  li   a4, ((1) | (3 << 3) | (5 << 6))
  sw   a4, 0x24(a5)

  // Default BIO-Light safe init: bioMask(x25)=0xFF, bioDir(x24)=0x00 (hi-Z), bioOut(x21)=0x00
  li   a4, 0xFF
  .word (0 << 25) | (0 << 20) | (14 << 15) | (0 << 12) | (25 << 7) | 0x33
  .word (0 << 25) | (0 << 20) | (0  << 15) | (0 << 12) | (24 << 7) | 0x33
  .word (0 << 25) | (0 << 20) | (0  << 15) | (0 << 12) | (21 << 7) | 0x33

  // Set stack pointer to top of 512B D-TCM (0x2000_0200)
  la   sp, _stack_top

  // Copy .data from Flash (_sidata) to D-TCM (_sdata.._edata)
  la   a0, _sdata
  la   a1, _edata
  la   a2, _sidata
  bgeu a0, a1, 2f
1:
  lw   a3, 0(a2)
  sw   a3, 0(a0)
  addi a0, a0, 4
  addi a2, a2, 4
  bltu a0, a1, 1b
2:
  // Zero .bss (_sbss.._ebss)
  la   a0, _sbss
  la   a1, _ebss
  bgeu a0, a1, 4f
3:
  sw   zero, 0(a0)
  addi a0, a0, 4
  bltu a0, a1, 3b
4:
  // Call main() -> returns 0 on PASS, non-zero error code (1..15) on FAIL
  call main

  // Report completion on HW UART TX (uo_out[4], baudDiv=8) AND SIM_ROI_CTRL:
  //   PASS -> UART 0xAA, SIM_ROI_CTRL 0x8E
  //   FAIL -> UART 0xF0 | (err & 0xF), SIM_ROI_CTRL 0xFF00 | err
  lui  a5, 0x800
  bnez a0, _fail
  li   a3, 0xAA
  li   a4, 0x0000008E
  j    _emit
_fail:
  andi a3, a0, 0x0F
  ori  a3, a3, 0xF0
  li   a4, 0x0000FF00
  or   a4, a4, a0
_emit:
  sw   a4, 0x3C(a5)
  li   a2, 4
  .word (0 << 25) | (0 << 20) | (12 << 15) | (0 << 12) | (20 << 7) | 0x33
  sw   a3, 0x00(a5)       // UART_DATA = 0xAA (PASS) or 0xF0|err (FAIL)
  .word (0 << 25) | (0 << 20) | (12 << 15) | (0 << 12) | (20 << 7) | 0x33
  // Wait 32 cycles so UART stop bit finishes cleanly on external pins before halt!
  li   a2, 32
_uart_drain:
  addi a2, a2, -1
  bnez a2, _uart_drain
  .word 0x00000000        // illegal_halt()
5:
  j    5b
