// =============================================================================
// Track 15 Deliverable 2: Bidirectional N64 / GameCube Joybus (250 kbps)
// Single-Wire Open-Drain on uio[6] under Stock-PMOD Quad-XIP (bootPort = 2'b00)
// Target: Locked 1,264-FF Pass-5D TV0Bio-Harvard @ 48.0 MHz (EXACT 192 cyc/bit)
//
// Hardware Wiring (bootPort = 2'b00, Stock TT QSPI Flash PMOD, ZERO jumpers!):
//   - ui_in[7:0] = 8'h00 strictly (bootPort=2'b00 static, ZERO ui_in jumpers!)
//   - uio[5:0]   = Stock TT QSPI Flash PMOD running 4x faster Quad 0xEB XIP!
//   - uio[6]     = Single-wire open-drain Joybus (external pull-up HIGH;
//                  Pass-5D B unlock: uioBioEn=0x40, bioInSrc=1, bioOut=0 ALWAYS,
//                  drive LOW via x24 bioDir=0x40, release Hi-Z via x24=0x00!)
//   - Pass-5D D0 + D1: QWAIT_UIO_LOW (0x7) + QWAIT_UIO_HIGH (0xF) +
//                      edgeSrcUio=1 (QWAIT_UI_EDGE 0x3) directly on uio[6]!
//   - uo_out[4]  = HW UART TX (uoFunc=1: 0x55 ready, 0x52 Part B, 0x53 done,
//                  0xAA PASS via crt0)
//
// Exact Joybus Wire Spec @ 48.0 MHz (16-cyc QWAIT_ALIGN16 -> 0.00% pulse error!):
//   - Logic '0':        3.000 us (144 cyc = 9x16) LOW + 1.000 us (48 cyc = 3x16) HIGH
//   - Logic '1':        1.000 us ( 48 cyc = 3x16) LOW + 3.000 us (144 cyc = 9x16) HIGH
//   - Console Stop:     1.000 us ( 48 cyc = 3x16) LOW -> release HIGH
//   - Controller Stop:  2.000 us ( 96 cyc = 6x16) LOW -> release HIGH
// =============================================================================
#include "tv0bio.h"

#define JOY_PIN 0x40u // uio[6]

typedef struct {
  uint32_t live;       // +0x00: 0 = silent I-Cache warmup, 1 = live bus
  uint32_t dev_tx[2];  // +0x04: Part B replies (0x05000200, 0xA0003FC1)
  uint32_t host_rx[2]; // +0x0C: Captured Part A replies
  uint32_t dev_cmd[2]; // +0x14: Captured Part B commands
} JoyCtx;

__attribute__((section(".data.hot"), used))
static JoyCtx g_joy = {
  .live   = 0u,
  .dev_tx = { 0x05000200u, 0xA0003FC1u },
};

// Cycle-exact QWAIT_ALIGN16 Joybus TX leaf in .text.hot (0.00% pulse error!):
//   a0 = bits (MSB-first), a1 = nbits (8/24/32), a2 = stop_q - 2 (1=48cyc, 4=96cyc)
extern void joy_tx(uint32_t bits, uint32_t nbits, uint32_t stop_qm2);

__asm__(
".section .text.hot, \"ax\", @progbits\n"
".type joy_tx, @function\n"
"joy_tx:\n"
"  lui   a3, 0x20000\n"
"  lw    a3, 0(a3)\n"             // g_joy.live
"  beqz  a3, .Ljtx_ret\n"         // Pass 0 warmup: silent, 0 pin activity!
"  .word 0x00100a13\n"            // QWAIT_ALIGN16 (align 1)
"  .word 0x00100a13\n"            // QWAIT_ALIGN16 (align 2: clean ~0.7..1.0 us turnaround!)
"  addi  a1, a1, 1\n"             // nbits + 1 (includes Stop bit)
".Ljtx_go:\n"
"  .balign 4\n"
"  .word 0x00100a13\n"            // QWAIT_ALIGN16 -> exact 16*M (4B-aligned!)
"  .word 0x04000c13\n"            // bio_set_dir(0x40) at exact 16*M + c (open-drain LOW!)
"  addi  a1, a1, -1\n"            // remaining data bits (0 => Stop bit)
"  srai  a3, a0, 31\n"            // -1 if bit31==1, 0 if bit31==0
"  andi  a3, a3, -6\n"            // -6 if '1', 0 if '0'
"  addi  a3, a3, 8\n"             // low_q - 1 = 2 ('1'=48cyc) or 8 ('0'=144cyc)
"  czero.eqz a3, a3, a1\n"        // Zicond: 0 if Stop bit
"  czero.nez a4, a2, a1\n"        // Zicond: stop_q - 1 if Stop bit
"  or    a3, a3, a4\n"            // a3 = low_q - 1 (2, 5, or 8)
"  mv    a4, a3\n"                // save low_q - 1 for HIGH phase
".Ljtx_lo:\n"
"  .word 0x00100a13\n"            // snaps to 16*(M+1) .. 16*(M + low_q - 1)
"  addi  a3, a3, -1\n"
"  bnez  a3, .Ljtx_lo\n"
"  .balign 4\n"
"  .word 0x00100a13\n"            // snaps to exact 16*(M + low_q) (4B-aligned!)
"  .word 0x00000c13\n"            // bio_set_dir(0) at exact 16*(M + low_q) + c (release HIGH!)
"  beqz  a1, .Ljtx_done\n"        // Stop bit finished?
"  slli  a0, a0, 1\n"             // shift next bit into MSB
"  li    a3, 10\n"                // hi_q - 1 = 11 - low_q = 10 - (low_q - 1)
"  sub   a4, a3, a4\n"            // a4 = 2 ('0' -> 48cyc HIGH) or 8 ('1' -> 144cyc HIGH)
".Ljtx_hi:\n"
"  .word 0x00100a13\n"            // snaps to 16*(R+1) .. 16*(R + hi_q - 1)
"  addi  a4, a4, -1\n"
"  bnez  a4, .Ljtx_hi\n"
"  j     .Ljtx_go\n"              // next bit QWAIT snaps to exact 16*(R + hi_q) = +192 cyc!
".Ljtx_done:\n"
"  .word 0x00f00a13\n"            // Pass-5D D0 QWAIT_UIO_HIGH: confirm uioSync2[6]==1!
".Ljtx_ret:\n"
"  ret\n"
);

// Compact hot UART marker helper (flushes when flush!=0)
__attribute__((section(".text.hot"), noinline, minsize))
static void joy_uart(uint32_t b, uint32_t flush) {
  if (!g_joy.live) return;
  uart_tx_byte((uint8_t)b);
  if (flush) uart_tx_flush();
}

// Receive nbits (MSB-first) + Stop bit using Pass-5D QWAIT_UI_EDGE (D1),
// QWAIT_UIO_LOW (0x7), and QWAIT_UIO_HIGH (0xF, D0)!
__attribute__((section(".text.hot"), noinline, minsize))
static uint32_t joy_rx(uint32_t nbits, uint32_t use_edge0) {
  if (!g_joy.live) return 0u;
  uint32_t acc = 0u;
  for (uint32_t i = 0u; i < nbits; i++) {
    bio_qwait((use_edge0 && i == 0u) ? QWAIT_UI_EDGE : QWAIT_UIO_LOW);
    uint32_t t0 = bio_cycle();
    bio_qwait(QWAIT_UIO_HIGH); // Pass-5D D0!
    acc = (acc << 1) | (((bio_cycle() - t0) < 96u) ? 1u : 0u);
  }
  bio_qwait(QWAIT_UIO_LOW);
  bio_qwait(QWAIT_UIO_HIGH);
  return acc;
}

// Self-warming hot Part A (Host) + Part B (Emulated Controller) session
// Pass 0 (live=0) warms ALL <= 4 I-Cache lines silently; Pass 1 runs with hot_flash_txns == 0!
__attribute__((section(".text.hot"), noinline, minsize))
static void joybus_run_hot(void) {
  for (uint32_t live = 0u; live < 2u; live++) {
    g_joy.live = live;
    uint32_t nops = live + 1u;

    joy_uart(0x55u, 1u);

    // Part A: DUT as N64/GameCube Console Host -> TB Controller Model
    // Commands: i=0 -> 0x00 Identify (24b reply), i=1 -> 0x01 Poll (32b reply)
    for (uint32_t i = 0u; i < nops; i++) {
      joy_tx(i << 24, 8u, 2u); // stop_qm1=2 -> 3x16 = 48 cyc Console Stop!
      g_joy.host_rx[i] = joy_rx(24u + (i << 3), 0u);
    }

    joy_uart(0x52u, 0u);

    // Part B: DUT as Emulated GameCube/N64 Controller <- TB Console Host
    for (uint32_t c = 0u; c < nops; c++) {
      uint32_t cmd = joy_rx(8u, 1u);
      uint32_t idx = (cmd != 0u) ? 1u : 0u;
      g_joy.dev_cmd[c] = cmd;
      joy_tx(g_joy.dev_tx[idx], 24u + (idx << 3), 5u); // stop_qm1=5 -> 6x16 = 96 cyc Dev Stop!
    }

    joy_uart(0x53u, 1u);
  }
}

int main(void) {
  // Verify Stock-PMOD bootPort == 2'b00!
  if (tv_boot_port() != 0u) return 1;

  // Open-drain invariant: bioOut ALWAYS 0x00; drive LOW ONLY via x24 bioDir=0x40!
  bio_set_mask(JOY_PIN);
  bio_write(0x00u);
  bio_set_dir(0x00u);

  // Unlock uio[6] (Pass-5D B: uioBioEn=0x40, bioInSrc=1) + edgeSrcUio=1 (Pass-5D D1)!
  IO_CFG = io_cfg_make_p5d(1u, JOY_PIN, 1u, 0u, 0u, 0u, 0u, 0u, 1u, 0u);

  // Keep Quad 0xEB XIP + rxLate=1, disable sequential prefetcher during hot ROI!
  QSPI_CACHE_CFG = QSPI_QUAD_EN | QSPI_RX_LATE | QSPI_PREF_DIS;

  // Settle AON synchronizer to uio_in[6] and arm WFE pin-edge mask ONCE for uio[6]!
  delay_cycles(8u);
  wfe_arm_pin_wait(JOY_PIN);

  // Execute self-warming hot Part A (Host) + Part B (Emulated Controller) session!
  joybus_run_hot();

  // Verify ALL captured Part A & Part B protocol values
  if (g_joy.host_rx[0] != 0x00050002u) return 2;
  if (g_joy.host_rx[1] != 0x80102AE6u) return 3;
  if (g_joy.dev_cmd[0] != 0x00000000u) return 4;
  if (g_joy.dev_cmd[1] != 0x00000001u) return 5;

  return 0; // crt0 emits UART 0xAA!
}
