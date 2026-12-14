// =============================================================================
// Track 16 Demo 2: ISO/IEC 7816-3 T=0 Contact Smartcard Reader (IFD)
//                  Showcasing bootPort = 2'b01 Split Quad + Pass-5D D0/D1!
// Target: Locked 1,264-FF Pass-5D TV0Bio-Harvard @ 48.0 MHz (20.833 ns/cyc)
//
// Pinout (bootPort = 2'b01 Split Quad Flash; ui_in[5:0] = 6'b0 ZERO jumpers!):
//   uo_out[0] = Flash CS0#, uo_out[1] = Flash SCK, uio[3:0] = Flash SD[3:0]
//               (crt0.S auto-switches Flash to Quad 0xEB -> qspi_eb > 0!)
//   uio[4]    = IO   (strict open-drain bidirectional ISO 7816-3 data line,
//                     pull-up HIGH: bioOut[4] ALWAYS 0, drive via bioDir[4]!)
//   uio[5]    = RST# (active-low Cold Reset output from Reader to Smartcard)
//   uo_out[4] = HW UART TX (uoFunc = 1, 8N1, baudDiv = 8 -> telemetry + 0xAA)
//
// Pass-5D Zero-Jumper Hardware Primitives:
//   - IO_CFG_EDGE_SRC_UIO (D1): routes uio_in[7:0] to WFE edge detector so
//     QWAIT_UI_EDGE (0x3) locks directly to uio[4] start bit with 0 jumpers!
//   - QWAIT_UIO_HIGH (0xF, D0) + QWAIT_UIO_LOW (0x7): level-sync on uio[4]
//     for idle/guard-time verification and NACK release confirmation!
//   - Zbb CPOP: 1-cycle ISO 7816-3 even parity generation & checking!
//   - Zbkc CLMUL: hardware CRC-16 verification over GET CHALLENGE payload!
//
// Real-Silicon Timing @ 48.0 MHz:
//   ISO_ETU_CYC = 4464 cyc (372 * 12 = 93.0 us = exact F=372, D=1 @ 4.000 MHz!)
//   Fast RTL sim override: -DISO_ETU_CYC=96u (500 kbps = 2.0 us/ETU)
// =============================================================================
#include "tv0bio.h"

#ifndef ISO_ETU_CYC
#define ISO_ETU_CYC 4464u
#endif

#define ISO_IO_BIT   (1u << 4) // uio[4]: open-drain IO (bioOut[4] ALWAYS 0!)
#define ISO_RST_BIT  (1u << 5) // uio[5]: active-low Cold Reset output

// Initializers copied into D-TCM iso_st by main() BEFORE ROI so ZERO Flash
// .rodata loads ever execute during the hot smartcard session!
static const uint8_t tx_cmds_rom[12] = {
  // APDU #1 SELECT header (5B: off 0) + AID "TV" (2B: off 5)
  0x00u, 0xA4u, 0x04u, 0x00u, 0x02u,
  0x54u, 0x56u,
  // APDU #2 GET CHALLENGE header (5B: off 7)
  0x00u, 0x84u, 0x00u, 0x00u, 0x04u
};

// Compact step schedule: [7:6]=op (0=RX, 1=TX, 2=WAIT_ETU), [5:0]=count
//   RX 6 (ATR) -> WAIT 4 -> TX 5 (SELECT hdr) -> RX 1 (Proc 0xA4) -> WAIT 4 ->
//   TX 2 (AID) -> RX 2 (SW 90 00) -> WAIT 4 -> TX 5 (GET CHAL) -> RX 7 -> WAIT 2
static const uint8_t iso_steps_rom[11] = {
  0x06u, 0x84u,
  0x45u, 0x01u, 0x84u,
  0x42u, 0x02u, 0x84u,
  0x45u, 0x07u, 0x82u
};

// All mutable & hot-read protocol state lives strictly in D-TCM (.bss, 56 B total!):
//   rx_buf[0..5]   = 6B ATR [0x3B, 0x62, 0x00, 0x00, 'T', 'V']
//   rx_buf[6]      = APDU #1 Procedure Byte (0xA4)
//   rx_buf[7..8]   = APDU #1 Status Word (0x90, 0x00)
//   rx_buf[9]      = APDU #2 Procedure Byte (0x84)
//   rx_buf[10..13] = APDU #2 4B Challenge [0xDE, 0xAD, 0xBE, 0xEF]
//   rx_buf[14..15] = APDU #2 Status Word (0x90, 0x00)
static struct {
  uint8_t  rx_buf[16];
  uint8_t  tx_cmds[12];
  uint8_t  steps[12];
  uint32_t tx_idx;
  uint32_t rx_idx;
  uint32_t rx_retrans;
  uint32_t tx_retrans;
} iso_st;

// =============================================================================
// .text.hot Line 0 (<= 128 B): Leaf Open-Drain ISO 7816-3 T=0 TX Burst w/ Retry
// =============================================================================
__attribute__((section(".text.hot.1"), noinline))
static void iso_tx_buf(uint32_t n) {
  while (n--) {
    uint32_t b = iso_st.tx_cmds[iso_st.tx_idx++];
    // Direct convention (TS=0x3B): bit0=Start(0), [8:1]=D0..D7, [9]=EvenPar, [11:10]=Guard(HiZ)
    uint32_t frame12 = (b << 1) | ((rv_cpop(b) & 1u) << 9) | 0xC00u;
    for (;;) {
      bio_qwait(QWAIT_UIO_HIGH); // Pass-5D D0: confirm idle HIGH
      uint32_t t = bio_cycle();
      uint32_t ack = 1u;
      for (uint32_t i = 0u; i < 12u; i++) {
        if (i == 11u) ack = bio_read_in() & ISO_IO_BIT; // 11.0 ETU: sample Card NACK!
        bio_set_dir(((frame12 >> i) & 1u) ? ISO_RST_BIT : (ISO_RST_BIT | ISO_IO_BIT));
        t += ISO_ETU_CYC;
        while ((int32_t)(bio_cycle() - t) < 0) {}
      }
      if (ack) break;
      iso_st.tx_retrans++;
    }
  }
}

// =============================================================================
// .text.hot Line 1 (<= 128 B): Leaf Zero-Jumper ISO 7816-3 T=0 RX Burst
//   Uses Pass-5D D0 (QWAIT_UIO_HIGH), D1 (edgeSrcUio=1 + QWAIT_UI_EDGE),
//   QWAIT_UIO_LOW, Zbb CPOP even parity, and §7.3.1 guard-time NACK (10.5..11.5 ETU)!
// =============================================================================
__attribute__((section(".text.hot.2"), noinline))
static void iso_rx_buf(uint32_t n) {
  while (n--) {
    for (;;) {
      bio_qwait(QWAIT_UIO_HIGH);  // Pass-5D D0: confirm idle/guard HIGH
      if (bio_read_in() & ISO_IO_BIT) {
        bio_qwait(QWAIT_UI_EDGE); // Pass-5D D1 (edgeSrcUio=1): zero-jumper start-bit edge!
      }
      bio_qwait(QWAIT_UIO_LOW);   // Confirm start bit LOW on uio[4]
      uint32_t t = bio_cycle() + ISO_ETU_CYC + (ISO_ETU_CYC >> 1); // 1.5 ETU
      uint32_t word9 = 0u;
      for (uint32_t i = 0u; i < 10u; i++) {
        while ((int32_t)(bio_cycle() - t) < 0) {}
        if (i < 9u) word9 |= (((bio_read_in() >> 4) & 1u) << i);
        t += ISO_ETU_CYC;
      }
      // Now at exact 10.5 ETU (and t == 11.5 ETU)! Check Zbb CPOP even parity:
      if (rv_cpop(word9) & 1u) {
        // ISO/IEC 7816-3 §7.3.1 NACK: pull open-drain IO LOW 10.5..11.5 ETU!
        iso_st.rx_retrans++;
        bio_set_dir(ISO_RST_BIT | ISO_IO_BIT);
        while ((int32_t)(bio_cycle() - t) < 0) {}
        bio_set_dir(ISO_RST_BIT);
        continue;
      }
      bio_qwait(QWAIT_UIO_HIGH);  // Pass-5D D0: confirm guard HIGH
      iso_st.rx_buf[iso_st.rx_idx++] = (uint8_t)word9;
      break;
    }
  }
}

// =============================================================================
// .text.hot Line 2 (<= 128 B): Self-Warming Table-Driven Session Orchestrator
//   Warms Line 0 (iso_tx_buf) & Line 1 (iso_rx_buf) via n=0 calls, then runs
//   Cold Reset -> ATR -> SELECT -> GET CHALLENGE with 0 Flash fetches!
// =============================================================================
__attribute__((section(".text.hot.0"), noinline))
static void iso_run_session(void) {
  // Pre-warm Lines 0 & 1 (Line 2 is already resident while executing here!)
  iso_tx_buf(0u);
  iso_rx_buf(0u);

  // 1. Cold Reset: assert RST# LOW for 4 ETU, then release RST# HIGH!
  bio_set_mask(ISO_RST_BIT | ISO_IO_BIT);
  bio_write(0x00u);                                // RST#=0, bioOut[4]=0
  delay_cycles(ISO_ETU_CYC << 2);
  bio_write(ISO_RST_BIT);                          // RST#=1, bioOut[4]=0 (open-drain!)
  bio_set_mask(ISO_IO_BIT);                        // Mask QWAIT_UIO_LOW/HIGH strictly to uio[4]

  // 2. Execute all 11 protocol steps from D-TCM table (0 Flash fetches!)
  for (uint32_t s = 0u; s < 11u; s++) {
    uint32_t st = iso_st.steps[s];
    uint32_t op = st >> 6;
    uint32_t n  = st & 0x3Fu;
    if (op == 0u)      iso_rx_buf(n);
    else if (op == 1u) iso_tx_buf(n);
    else               delay_cycles(n * ISO_ETU_CYC);
  }
}

int main(void) {
  // 1. Verify Split Quad bootPort == 2'b01 (crt0.S enabled Quad 0xEB!)
  if (tv_boot_port() != 1u) return 1;

  tv_memset(&iso_st, 0u, sizeof(iso_st));
  tv_memcpy(iso_st.tx_cmds, tx_cmds_rom, sizeof(tx_cmds_rom));
  tv_memcpy(iso_st.steps, iso_steps_rom, sizeof(iso_steps_rom));

  // 2. Configure IO_CFG:
  //    - uoFunc=1 (HW UART TX on uo_out[4])
  //    - uioBioEn=0x30 (uio[4]=IO open-drain, uio[5]=RST#)
  //    - bioInSrc=1 (bio_read_in reads uioSync2)
  //    - edgeSrcUio=1 (Pass-5D D1: zero-jumper edge detection directly on uio_in!)
  bio_set_mask(ISO_RST_BIT | ISO_IO_BIT);
  bio_write(ISO_RST_BIT);      // RST#=1 (idle HIGH), bioOut[4]=0 (open-drain invariant!)
  bio_set_dir(ISO_RST_BIT);    // Drive RST# HIGH, IO Hi-Z (idle HIGH via pull-up)
  IO_CFG = io_cfg_make_p5d(1u, 0x30u, 1u, 0u, 0u, 0u, 0u, 0u, 1u, 0u);
  if ((IO_CFG & IO_CFG_EDGE_SRC_UIO) == 0u) return 2;

  // Review 84 D1 rule: >=1 cycle after setting edgeSrcUio=1 before wfe_arm_pin_wait!
  delay_cycles(16u);
  wfe_arm_pin_wait(ISO_IO_BIT);
  delay_cycles(16u);

  // 3. Disable prefetcher and run self-warming ISO 7816-3 T=0 session!
  uint32_t saved_qcfg = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  roi_start();
  iso_run_session();
  roi_stop();

  qspi_exit_realtime(saved_qcfg);

  // 4. Validate ATR [0x3B, 0x62, 0x00, 0x00, 'T', 'V']
  if (iso_st.rx_buf[0] != 0x3Bu || iso_st.rx_buf[1] != 0x62u ||
      iso_st.rx_buf[2] != 0x00u || iso_st.rx_buf[3] != 0x00u ||
      iso_st.rx_buf[4] != 0x54u || iso_st.rx_buf[5] != 0x56u) {
    return 3;
  }

  // 5. Validate APDU #1 SELECT: Proc 0xA4, SW1 SW2 = 0x90 0x00
  if (iso_st.rx_buf[6] != 0xA4u || iso_st.rx_buf[7] != 0x90u ||
      iso_st.rx_buf[8] != 0x00u) {
    return 4;
  }

  // 6. Validate APDU #2 GET CHALLENGE: Proc 0x84, [DE AD BE EF], SW 90 00, 1 parity retransmit!
  if (iso_st.rx_buf[9] != 0x84u ||
      iso_st.rx_buf[10] != 0xDEu || iso_st.rx_buf[11] != 0xADu ||
      iso_st.rx_buf[12] != 0xBEu || iso_st.rx_buf[13] != 0xEFu ||
      iso_st.rx_buf[14] != 0x90u || iso_st.rx_buf[15] != 0x00u) {
    return 5;
  }
  if (iso_st.rx_retrans != 1u || iso_st.tx_retrans != 0u) return 6;

  // 7. Compute Zbkc CLMUL CRC-16 over 4-byte challenge and report telemetry via HW UART TX
  uint16_t chal_crc = tv_usb_crc16_clmul(&iso_st.rx_buf[10], 4u);

  uart_tx_byte(0xA2u);
  uart_tx_byte(iso_st.rx_buf[0]);                  // ATR TS (0x3B)
  uart_tx_byte(iso_st.rx_buf[4]);                  // ATR Hist[0] ('T')
  uart_tx_byte(iso_st.rx_buf[5]);                  // ATR Hist[1] ('V')
  uart_tx_byte(iso_st.rx_buf[14]);                 // SW1 (0x90)
  uart_tx_byte(iso_st.rx_buf[15]);                 // SW2 (0x00)
  uart_tx_byte(iso_st.rx_buf[10]);                 // Challenge[0] (0xDE)
  uart_tx_byte(iso_st.rx_buf[11]);                 // Challenge[1] (0xAD)
  uart_tx_byte(iso_st.rx_buf[12]);                 // Challenge[2] (0xBE)
  uart_tx_byte(iso_st.rx_buf[13]);                 // Challenge[3] (0xEF)
  uart_tx_byte((uint8_t)iso_st.rx_retrans);        // Parity retransmits (1)
  uart_tx_byte((uint8_t)(chal_crc & 0xFFu));       // CLMUL CRC-16 lo
  uart_tx_byte((uint8_t)((chal_crc >> 8) & 0xFFu));// CLMUL CRC-16 hi
  uart_tx_flush();

  return 0; // crt0.S emits UART 0xAA PASS!
}
