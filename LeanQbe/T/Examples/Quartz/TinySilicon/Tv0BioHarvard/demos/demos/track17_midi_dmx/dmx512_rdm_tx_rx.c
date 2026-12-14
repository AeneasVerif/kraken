// =============================================================================
// Track 17 Deliverable 2: 250.000 kbps RS-485 DMX512-A + RDM (ANSI E1.20)
//                         Bidirectional Stage Lighting Transceiver
// Target: Locked 1,264-FF TV0Bio-Harvard (Pass-5D), 48.0 MHz, bootPort = 2'b00
//
// Pinout (bootPort = 2'b00, Stock TT QSPI PMOD on uio[5:0], ui_in[5:0] = 6'b0):
//   uio[7]    = RS-485 DI/RO (half-duplex bidirectional 250 kbps 8N2, 192 cyc/bit!)
//   uio[6]    = RS-485 DE/RE# (1 = TX driver enabled, 0 = RX enabled; 0 contention!)
//   uo_out[0] = DMX/RDM TX hot-loop ROI (TB verifies hot_flash_txns == 0)
//   uo_out[1] = RDM RX hot-loop ROI     (TB verifies hot_flash_txns == 0)
//   uo_out[4] = HW UART TX (8N1, baudDiv=8 -> telemetry + crt0 0xAA on PASS)
//
// Protocol & Architecture (.text.hot <= 512 B, dtcm_static <= 512 B, ZERO PSRAM):
//   - BOTH dmx_tx_frame_hot AND rdm_rx_frame_hot reside SIMULTANEOUSLY inside
//     3 direct-mapped 128 B I-Cache lines (0x180..0x2FF <= 384 B <= 512 B)!
//   - On entry BEFORE asserting TX ROI (uo_out[0]=1), a 3-hop I-Cache pre-touch
//     chain touches all 3 lines (0x180 -> 0x200 -> tail >= 0x280 -> start),
//     guaranteeing 0 Flash misses across Part A TX, Part B RDM TX, 0.5 us
//     contention-free RS-485 turnaround, and Part B RDM RX!
//   - Part A (ANSI E1.11 DMX512-A TX): exact 250.000 kbps (192 cyc/bit, 0.000%
//     baud error), DMX_BREAK_CYC LOW (92.0 us real default / 20.0 us fast sim
//     override) + 576 cyc (12.0 us) MAB + 0x00 Start Code + 16 RGBW slots (8N2).
//   - Part B (ANSI E1.20 RDM GET DEVICE_INFO Request -> Responder Reply):
//     Transmits 26-byte RDM GET_COMMAND PID=0x0060 (Dest 5456:00000001, Src
//     5456:00000000, TN=1, + 16b BE additive checksum), releases bioDir[7]=0
//     BEFORE DE=0 (0 contention!), tail-calls directly into rdm_rx_frame_hot,
//     locks onto RDM reply BREAK/MAB/Start-bits via Pass-5D D1 (edgeSrcUio=1 on
//     uio[7], 0 jumpers!), verifies 16b checksum, extracts Model ID 0x1264, and
//     emits telemetry + 0xAA!
// =============================================================================
#include "tv0bio.h"

#define DMX_BIT_CYC   192u        // Exact 48.0 MHz / 250,000 bps = 4.000 us/bit!
#define DMX_MAB_CYC   576u        // Exact 12.0 us Mark-After-Break (ANSI E1.11/E1.20)

#ifndef DMX_BREAK_CYC
#define DMX_BREAK_CYC 4416u       // Exact 92.0 us ANSI E1.11 BREAK (sim override: 960u)
#endif

// 16 RGBW stage fixture channels (4 RGBW fixtures; bit-pattern diverse incl. 0x00/0xFF/0x55/0xAA)
static const uint8_t DMX_SLOTS_ROM[17] = {
  0x00u,                          // Slot 0: DMX512-A NULL Start Code
  0xFFu, 0x80u, 0x10u, 0x40u,     // Fixture 1 (Warm Amber Wash)
  0x00u, 0xCCu, 0xFFu, 0x20u,     // Fixture 2 (Stage Cyan Spot)
  0xA5u, 0x01u, 0x5Au, 0xAAu,     // Fixture 3 (Magenta Beam)
  0x55u, 0x3Cu, 0xC3u, 0xFEu,     // Fixture 4 (Strobe / UV)
};

// ANSI E1.20 RDM GET_COMMAND DEVICE_INFO (PID 0x0060) Header (24 bytes; checksum appended)
static const uint8_t RDM_REQ_HDR_ROM[24] = {
  0xCCu, 0x01u, 0x18u,                   // SC_RDM, SC_SUB_MESSAGE, MsgLen = 24
  0x54u, 0x56u, 0x00u, 0x00u, 0x00u, 0x01u, // Dest UID = 0x5456_0000_0001
  0x54u, 0x56u, 0x00u, 0x00u, 0x00u, 0x00u, // Src  UID = 0x5456_0000_0000
  0x01u,                                 // TN = 1
  0x01u,                                 // Port ID = 1
  0x00u,                                 // Message Count = 0
  0x00u, 0x00u,                          // Sub-Device = 0x0000 (Root)
  0x20u,                                 // CC = GET_COMMAND (0x20)
  0x00u, 0x60u,                          // PID = DEVICE_INFO (0x0060)
  0x00u,                                 // PDL = 0
};

// D-TCM working packet buffers (zero Flash data reads inside hot loops!)
static uint8_t g_tx_pkt[32];
static uint8_t g_rx_pkt[48];

static inline void spin_until(uint32_t target) {
  while ((int32_t)(bio_cycle() - target) < 0) {}
}

// Forward declarations for explicit .text.hot.* link ordering across cache lines
static int rdm_rx_frame_hot(uint8_t *dst);

// -----------------------------------------------------------------------------
// Hot Kernel 1 (.text.hot, starts at 0x180 = Slot 3, spans into 0x200 = Slot 0):
// 4-hop I-Cache pre-touch touches ALL 4 lines (Slot 3 -> Slot 0 -> Slot 1 ->
// Slot 2) BEFORE raising TX ROI (uo_out[0]=1), then transmits exact 250.000 kbps
// 8N2 (0.000% baud err!) and optionally executes a 0.5 us contention-free RS-485
// TX->RX turnaround tail-calling directly into rdm_rx_frame_hot (0 Flash misses!).
// -----------------------------------------------------------------------------
__attribute__((naked, noinline, section(".text.hot")))
static int dmx_tx_frame_hot(const uint8_t *buf __attribute__((unused)),
                            uint32_t len __attribute__((unused)),
                            uint32_t brk_cyc __attribute__((unused)),
                            uint32_t mab_cyc __attribute__((unused)),
                            uint32_t bit_cyc __attribute__((unused)),
                            uint8_t *rx_buf __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    // 4-hop I-Cache pre-touch BEFORE asserting uo_out[0]=1 (Slot 3 -> 0 -> 1 -> 2)
    "j      .Lhot_touch_s0\n"
    ".Lhot_tx_go:\n"
    "li     t0, 0xC1\n"
    ".word  0x00028AB3\n"          // bio_write(0xC1): DI=1, DE=1, TX ROI=1
    ".word  0x000A0333\n"          // t1 = bio_cycle()
    "addi   t1, t1, 24\n"
    "1: .word 0x000A02B3\n"
    "sub    t0, t0, t1\n"
    "bltz   t0, 1b\n"
    "li     t0, 0x41\n"
    ".word  0x00028AB3\n"          // BREAK LOW (DI=0, DE=1, ROI=1)
    "add    t1, t1, a2\n"
    "2: .word 0x000A02B3\n"
    "sub    t0, t0, t1\n"
    "bltz   t0, 2b\n"
    "li     t0, 0xC1\n"
    ".word  0x00028AB3\n"          // MAB HIGH (DI=1, DE=1, ROI=1)
    "add    t1, t1, a3\n"
    "3:\n"
    "lbu    a2, 0(a0)\n"
    "addi   a0, a0, 1\n"
    "slli   a2, a2, 1\n"
    "ori    a2, a2, 0x600\n"       // 8N2: start=0, 8 data LSB-first, 2 stop=11
    "li     a3, 11\n"
    "4:\n"
    "andi   t2, a2, 1\n"
    "slli   t2, t2, 7\n"
    "ori    t2, t2, 0x41\n"
    "srli   a2, a2, 1\n"
    "5: .word 0x000A02B3\n"        // exact 4-cycle poll grid -> 0.000% baud err!
    "sub    t0, t0, t1\n"
    "bltz   t0, 5b\n"
    ".word  0x00038AB3\n"          // bio_write(t2)
    "add    t1, t1, a4\n"
    "addi   a3, a3, -1\n"
    "bnez   a3, 4b\n"
    "addi   a1, a1, -1\n"
    "bnez   a1, 3b\n"
    "6: .word 0x000A02B3\n"
    "sub    t0, t0, t1\n"
    "bltz   t0, 6b\n"
    "li     t0, 0xC0\n"
    ".word  0x00028AB3\n"          // Hold MARK HIGH, drop TX ROI (0xC0)
    "beqz   a5, 7f\n"
    // Zero-miss contention-free RS-485 TX->RX turnaround (< 0.5 us!)
    "li     t0, 0x40\n"
    ".word  0x00028C33\n"          // bio_set_dir(0x40): uio_oe[7]=0 FIRST!
    "addi   t1, t1, 16\n"
    "8: .word 0x000A02B3\n"
    "sub    t0, t0, t1\n"
    "bltz   t0, 8b\n"
    ".word  0x00000AB3\n"          // bio_write(0x00): DE=0 (RX enabled, 0 contention!)
    "addi   t1, t1, 12\n"
    "9: .word 0x000A02B3\n"
    "sub    t0, t0, t1\n"
    "bltz   t0, 9b\n"
    "mv     a0, a5\n"              // a0 = rx_buf
    "j      rdm_rx_frame_hot\n"    // Direct tail-call inside .text.hot (0 Flash misses!)
    "7:\n"
    "li     a0, 0\n"
    "ret\n"
    ".Lhot_touch_s0:\n"            // Sits in Slot 2 (0x300..0x37F) -> warms Slot 2!
    "j      .Lhot_touch_s3\n"
    ".option pop\n"
  );
}

// -----------------------------------------------------------------------------
// Hot Kernel 2 (.text.hot): Compact Pass-5D D1 250.000 kbps 8N2 RDM RX on uio[7]
// Zero warm-up branches needed: all 4 cache lines pre-touched before TX begins!
// Uses edgeSrcUio=1 (QWAIT_UI_EDGE & QWAIT_UI_RISE on uio[7], 0 ui_in jumpers!).
// -----------------------------------------------------------------------------
__attribute__((section(".text.hot"), noinline, used))
static int rdm_rx_frame_hot(uint8_t *dst) {
  int rx_cnt = 0;

  bio_write(0x02u);            // uio[6]=0 (DE=0), uo_out[1]=1 (RDM RX hot ROI)

  // 1. Lock onto Responder BREAK falling edge -> BREAK rising edge (Pass-5D D1!)
  bio_qwait(QWAIT_UI_EDGE);
  uint32_t t_brk0 = bio_cycle();
  if ((bio_read_in() & 0x80u) != 0u) goto fail;

  bio_qwait(QWAIT_UI_RISE);
  uint32_t t_mab0 = bio_cycle();
  if ((t_mab0 - t_brk0) < (DMX_BREAK_CYC >> 1)) goto fail;

  // Embedded Slot-3 (0x180..0x1FF) I-Cache pre-touch hop (skipped during normal RX)
  __asm__ volatile("j 1f\n .Lhot_touch_s3:\n j .Lhot_touch_s0_rx\n 1:\n");

  // 2. Receive 8N2 RDM reply slots (192 cyc/bit, dynamically sized by Slot 2 MsgLen + 2)
  uint32_t exp_len = 48u;
  for (uint32_t i = 0u; i < exp_len; i++) {
    bio_qwait(QWAIT_UI_EDGE);
    uint32_t t_st = bio_cycle();
    if (((WFE_CFG & 0x02u) != 0u) || (i == 0u && ((t_st - t_mab0) < 384u))) goto fail;

    uint32_t st_t = t_st + (DMX_BIT_CYC + (DMX_BIT_CYC >> 1)); // +1.5 bit (288 cyc)
    uint32_t val  = 0u;
    for (uint32_t b = 0u; b < 8u; b++) {
      spin_until(st_t);
      val |= ((bio_read_in() >> 7) & 1u) << b;
      st_t += DMX_BIT_CYC;
    }
    // Verify BOTH Stop Bit 1 (+9.5 bit) and Stop Bit 2 (+10.25 bit) HIGH!
    spin_until(st_t);
    uint32_t s1 = bio_read_in();
    // Embedded Slot-0 (0x200..0x27F) I-Cache pre-touch hop -> returns to .Lhot_tx_go!
    __asm__ volatile("j 1f\n .Lhot_touch_s0_rx:\n j .Lhot_tx_go\n 1:\n");
    spin_until(st_t + (DMX_BIT_CYC - (DMX_BIT_CYC >> 2)));
    if ((s1 & bio_read_in() & 0x80u) == 0u) goto fail;

    dst[i] = (uint8_t)val;
    rx_cnt++;
    if (i == 2u) exp_len = rv_minu(val + 2u, 48u);
  }
  goto done;

fail:
  rx_cnt = -1;
done:
  bio_write(0x00u);            // Drop RX ROI (uo_out[1] = 0), keep DE = 0
  return rx_cnt;
}

// Cold 16-bit ANSI E1.20 RDM additive checksum helper
static uint16_t rdm_checksum16(const uint8_t *buf, uint32_t len) {
  uint32_t sum = 0u;
  for (uint32_t i = 0u; i < len; i++) sum += (uint32_t)buf[i];
  return (uint16_t)(sum & 0xFFFFu);
}

int main(void) {
  // Enforce bootPort == 2'b00 (Stock TT QSPI PMOD on uio[5:0])
  if (tv_boot_port() != 0u) return 1;

  // Seamless zero-glitch, zero-contention handover from QSPI idle CS2#/CS1# (2'b11):
  // Preload bioOut[7:6]=2'b11 (DI=MARK, DE=1) and bioDir[7:6]=2'b11 BEFORE enabling
  // uioBioEn=0xC0 in IO_CFG!
  bio_set_mask(0xFFu);
  bio_write(0xC0u);
  bio_set_dir(0xC0u);

  // Pass-5D B + D1 pinmux:
  //   uoFunc=1 (HW UART TX uo_out[4]), uioBioEn=0xC0 (unlock uio[7:6] RS-485!),
  //   bioInSrc=1 (x21[7:0] reads uioSync2), edgeSrcUio=1 (D1 QWAIT on uio[7]!)
  IO_CFG = io_cfg_make_p5d(1u, 0xC0u, 1u, 0u, 0u, 0u, 0u, 0u, 1u, 0u);
  delay_cycles(8u);            // Settle WfePatAon uiPrev after edgeSrcUio 0->1

  uint32_t qcfg = qspi_enter_realtime();

  // =========================================================================
  // PART A: Transmit ANSI E1.11 DMX512-A Lighting Frame (0x00 + 16 RGBW slots)
  // =========================================================================
  tv_memcpy(g_tx_pkt, DMX_SLOTS_ROM, 17u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  (void)dmx_tx_frame_hot(g_tx_pkt, 17u, DMX_BREAK_CYC, DMX_MAB_CYC, DMX_BIT_CYC, (uint8_t *)0);

  // Inter-packet MARK-Between-Packets gap (~16 us)
  delay_cycles(768u);

  // =========================================================================
  // PART B: Bidirectional ANSI E1.20 RDM GET DEVICE_INFO Request -> Reply
  // =========================================================================
  tv_memcpy(g_tx_pkt, RDM_REQ_HDR_ROM, 24u);
  uint16_t req_csum = rdm_checksum16(g_tx_pkt, 24u);
  g_tx_pkt[24] = (uint8_t)(req_csum >> 8);
  g_tx_pkt[25] = (uint8_t)(req_csum & 0xFFu);

  // Arm WFE pin-edge mask + timeout for uio[7] covering Part B TX + turnaround + RX!
  wfe_arm_pin_wait_timeout(0x80u, 320000u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  // Live Part B RDM Request TX -> 0.5 us contention-free turnaround -> RDM Reply RX!
  int n_rx = dmx_tx_frame_hot(g_tx_pkt, 26u, DMX_BREAK_CYC, DMX_MAB_CYC, DMX_BIT_CYC, g_rx_pkt);
  if (n_rx != 45) return 2;

  // Verify ANSI E1.20 RDM GET_COMMAND_RESPONSE DEVICE_INFO header & 16-bit checksum
  if (g_rx_pkt[0] != 0xCCu || g_rx_pkt[1] != 0x01u || g_rx_pkt[2] != 43u) return 3;
  // Verify Dest UID == Controller (5456:00000000) & Src UID == Fixture (5456:00000001)
  if (g_rx_pkt[3] != 0x54u || g_rx_pkt[4] != 0x56u || g_rx_pkt[8] != 0x00u) return 4;
  if (g_rx_pkt[9] != 0x54u || g_rx_pkt[10] != 0x56u || g_rx_pkt[14] != 0x01u) return 5;
  // Verify TN==1, RespType==ACK(0), CC==GET_RESP(0x21), PID==0x0060, PDL==19
  if (g_rx_pkt[15] != 0x01u || g_rx_pkt[16] != 0x00u || g_rx_pkt[20] != 0x21u) return 6;
  if (g_rx_pkt[21] != 0x00u || g_rx_pkt[22] != 0x60u || g_rx_pkt[23] != 19u) return 7;

  uint16_t calc_csum = rdm_checksum16(g_rx_pkt, 43u);
  uint16_t rx_csum   = ((uint16_t)g_rx_pkt[43] << 8) | (uint16_t)g_rx_pkt[44];
  if (calc_csum != rx_csum) return 8;

  // Extract Fixture Device Model ID (ANSI E1.20 Table 10-5 PD[2..3] = slots 26..27)
  uint16_t model_id = ((uint16_t)g_rx_pkt[26] << 8) | (uint16_t)g_rx_pkt[27];
  if (model_id != 0x1264u) return 9;

  qspi_exit_realtime(qcfg);

  // Report extracted RDM Model ID over HW UART TX before crt0 emits 0xAA PASS!
  uart_tx_byte(0xD1u);
  uart_tx_byte((uint8_t)(model_id >> 8));
  uart_tx_byte((uint8_t)(model_id & 0xFFu));
  return 0;
}
