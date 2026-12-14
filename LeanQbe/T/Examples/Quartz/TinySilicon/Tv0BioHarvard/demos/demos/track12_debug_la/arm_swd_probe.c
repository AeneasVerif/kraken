// =============================================================================
// Track 12 Deliverable 1: ARM ADIv5.2 Serial Wire Debug (SWD) Host Probe
// Target: TV0Bio-Harvard (Locked 1,259-FF Pass-5BC) @ 48.0 MHz, bootPort=2'b10
//
// Pinout (bootPort = 2'b10 -> 1-bit SPI Flash on uo/ui, ALL uio[7:0] free!):
//   - uio[0]:    SWCLK (Host push-pull output, >= 1.5 MHz)
//   - uio[1]:    SWDIO (Bidirectional tri-state via x24 bioDir[1] across every
//                ARM ADIv5.2 Trn turnaround clock -> ZERO bus contention!)
//   - uo_out[4]: HW UART TX (uoFunc = 1, baudDiv = 8 -> 0xAA PASS)
//
// Full ARM ADIv5.2 Sequence (all inside <= 512 B self-warming .text.hot,
// ZERO Flash CS0# refills during active SWD bit-shifting!):
//   1. Line Reset (52 clocks SWDIO=1) + 16-bit LSB-first 0xE79E JTAG-to-SWD
//      switch + Line Reset (52 clocks SWDIO=1) + Idle (4 clocks SWDIO=0)
//   2. DP IDCODE Read       (APnDP=0, RnW=1, A[3:2]=00 -> 0xA5): verify 0x2BA01477
//   3. DP CTRL/STAT Write   (APnDP=0, RnW=0, A[3:2]=01 -> 0xA9): 0x50000000
//   4. DP SELECT Write      (APnDP=0, RnW=0, A[3:2]=10 -> 0xB1): 0x00000000
//   5. MEM-AP TAR Write     (APnDP=1, RnW=0, A[3:2]=01 -> 0x8B): 0x20001000
//   6. MEM-AP DRW Write     (APnDP=1, RnW=0, A[3:2]=11 -> 0xBB): 0xCAFE1234
//      (handles live Target ACK=3'b010 WAIT with clean T->H Trn retry!)
//   7. MEM-AP DRW Read      (APnDP=1, RnW=1, A[3:2]=11 -> 0x9F): posted read
//   8. DP RDBUFF Read       (APnDP=0, RnW=1, A[3:2]=11 -> 0xBD): verify 0xCAFE1234
// =============================================================================
#include "tv0bio.h"

#define SWD_CLK (1u << 0) // uio[0]
#define SWD_DIO (1u << 1) // uio[1]

// Compact n_mode encoding for swd_io():
//   bits[5:0] = nbits (<= 52), bits[7:6] = bioDir (1=RX, 3=TX), bit[8] = shift_en
#define M_RX(n)    ((1u << 6) | (n))
#define M_TX(n)    ((3u << 6) | (n))
#define M_TX_SH(n) ((1u << 8) | (3u << 6) | (n))

// 8-byte SWD transaction descriptor in D-TCM (9 * 8 = 72 B; [0..1]=warmup, [2..8]=live)
typedef struct {
  uint32_t data;    // Write payload (in) / Read result (out)
  uint8_t  req;     // Full 8-bit ADIv5.2 Request (built with Zbb CPOP!)
  uint8_t  ack;     // Final 3-bit ACK observed
  uint8_t  retries; // Number of ACK=WAIT (3'b010) retries executed
  uint8_t  par_err; // 1 if Zbb CPOP read parity mismatch
} swd_txn_t;

// Single D-TCM context struct (avoids multiple global address loads in .text.hot!)
static struct {
  uint32_t  live;
  uint32_t  init[4]; // [15:0]=val, [24:16]=n_mode
  swd_txn_t txns[9];
} g_swd;

// Unified compact SWD bit-shifter (TX + RX + Turnaround + Silent Warmup!)
__attribute__((section(".text.hot"), noinline, minsize))
static uint32_t swd_io(uint32_t val, uint32_t n_mode) {
  uint32_t live  = g_swd.live;
  uint32_t dir   = (n_mode >> 6) & 3u;
  uint32_t nbits = live ? (n_mode & 0x3Fu) : 1u;
  uint32_t sh    = n_mode >> 8;
  bio_set_dir(live ? dir : 0u);
  uint32_t res = 0u;
  for (uint32_t i = 0u; i < nbits; i++) {
    if (dir & 2u) {
      bio_write((val & 1u) ? SWD_DIO : 0u);
      val >>= sh;
    }
    __asm__ volatile("nop\nnop" ::: "memory");
    bio_set(SWD_CLK); // Posedge: Target samples TX or launches RX / releases on Trn
    __asm__ volatile("nop\nnop\nnop" ::: "memory");
    bio_clr(0x1FEu);  // Negedge: SWCLK=0, preserve SWDIO
    if (!(dir & 2u)) {
      __asm__ volatile("nop\nnop\nnop" ::: "memory");
      res |= (((bio_read_in() >> 1) & 1u) << i);
    }
  }
  return res;
}

// =============================================================================
// Self-Warming Single-Hot-Section ARM ADIv5.2 SWD Engine (<= 512 B .text.hot!)
//   - Pass 0 (live=0): executes txns[0..1] (WR+RD, each hitting WAIT+OK)
//     with bioDir=0x00 (completely silent on pins) -> warms ALL I-Cache lines!
//   - Pass 1 (live=1): executes txns[2..8] live with 0 Flash CS0# refills!
// =============================================================================
__attribute__((section(".text.hot"), noinline, minsize))
static void swd_run_session(void) {
  for (uint32_t pass = 0u; pass < 2u; pass++) {
    g_swd.live = pass;
    bio_write(SWD_DIO);

    // Phase 1: Line Reset (52x1) -> 0xE79E Switch -> Line Reset (52x1) -> Idle (4x0)
    for (uint32_t s = 0u; s < 4u; s++) {
      uint32_t e = g_swd.init[s];
      swd_io(e & 0xFFFFu, e >> 16);
    }

    // Phase 2: Execute ADIv5.2 Transactions (Pass 0: [0..1]; Pass 1: [2..8])
    uint32_t i = pass ? 2u : 0u;
    uint32_t e = pass ? 9u : 2u;
    for (; i < e; i++) {
      swd_txn_t *t = &g_swd.txns[i];
      uint32_t req = t->req;
      uint32_t retries = 0u;
      uint32_t ack;

      for (;;) {
        swd_io(req, M_TX_SH(8u));
        ack = swd_io(0u, M_RX(3u));
        if (!pass) ack = retries ? 1u : 2u;
        if (ack != 2u) break;
        // ACK == WAIT (3'b010): T->H Trn + 4 idle 0s + retry!
        swd_io(0u, M_RX(1u));
        swd_io(0u, M_TX(4u));
        if (++retries > 8u) break;
      }

      if (ack == 1u) {
        if (req & 4u) {
          // READ (RnW = req[2] == 1): 32-bit RDATA + (1-bit parity + 1-clock T->H Trn)
          uint32_t rdata = swd_io(0u, M_RX(32u));
          uint32_t rpar  = swd_io(0u, M_RX(2u)) & 1u;
          t->data    = rdata;
          t->par_err = (uint8_t)(rpar != (rv_cpop(rdata) & 1u));
        } else {
          // WRITE (RnW == 0): 1-clock T->H Trn + 32-bit WDATA + (1b Zbb CPOP parity + 4 idle 0s)
          swd_io(0u, M_RX(1u));
          uint32_t wdata = t->data;
          swd_io(wdata, M_TX_SH(32u));
          swd_io(rv_cpop(wdata) & 1u, M_TX_SH(5u));
        }
      }
      t->ack     = (uint8_t)ack;
      t->retries = (uint8_t)retries;
    }

    // Release SWCLK/SWDIO at end of pass (exact session-end marker for TB)
    bio_write(0u);
    bio_set_dir(0u);
  }
}

// Build 8-bit ARM ADIv5.2 Request byte with Zbb CPOP even parity:
//   bit0=1(Start), bit1=APnDP, bit2=RnW, [4:3]=A[3:2], bit5=Parity, bit6=0(Stop), bit7=1(Park)
static inline uint8_t swd_req_byte(uint32_t ap_ndp, uint32_t rnw, uint32_t addr32) {
  uint32_t cmd4 = (ap_ndp & 1u) | ((rnw & 1u) << 1) | ((addr32 & 3u) << 2);
  return (uint8_t)(0x81u | (cmd4 << 1) | ((rv_cpop(cmd4) & 1u) << 5));
}

int main(void) {
  // bootPort = 2'b10: uoFunc=1 (UART TX uo_out[4]), uioBioEn=0x03 (SWCLK/SWDIO), bioInSrc=1 (uio_in)
  IO_CFG = io_cfg_make(1u, 0x03u, 1u, 0u, 0u, 0u);
  bio_set_mask(0x03u);
  bio_write(0x00u);
  bio_set_dir(0x00u);

  tv_memset(&g_swd, 0u, sizeof(g_swd));
  // JTAG-to-SWD switch sequence table in D-TCM (0 Flash .rodata reads in hot loop!)
  g_swd.init[0] = ((uint32_t)M_TX(52u)    << 16) | 1u;      // >=50 clocks SWDIO=1
  g_swd.init[1] = ((uint32_t)M_TX_SH(16u) << 16) | 0xE79Eu; // 16b LSB-first 0xE79E
  g_swd.init[2] = ((uint32_t)M_TX(52u)    << 16) | 1u;      // >=50 clocks SWDIO=1
  g_swd.init[3] = ((uint32_t)M_TX(4u)     << 16) | 0u;      // >=2 idle 0 clocks

  // 0..1: Pass-0 silent warmup scratch slots (WR + RD)
  g_swd.txns[0].req = swd_req_byte(0u, 0u, 1u);
  g_swd.txns[1].req = swd_req_byte(0u, 1u, 0u);
  // 2: DP IDCODE Read (APnDP=0, RnW=1, A[3:2]=00 -> 0xA5)
  g_swd.txns[2].req = swd_req_byte(0u, 1u, 0u);
  // 3: DP CTRL/STAT Power-Up Write (APnDP=0, RnW=0, A[3:2]=01 -> 0xA9) = 0x50000000
  g_swd.txns[3].req  = swd_req_byte(0u, 0u, 1u);
  g_swd.txns[3].data = 0x50000000u;
  // 4: DP SELECT Write (APnDP=0, RnW=0, A[3:2]=10 -> 0xB1) = 0x00000000
  g_swd.txns[4].req  = swd_req_byte(0u, 0u, 2u);
  g_swd.txns[4].data = 0x00000000u;
  // 5: MEM-AP TAR Write (APnDP=1, RnW=0, A[3:2]=01 -> 0x8B) = 0x20001000
  g_swd.txns[5].req  = swd_req_byte(1u, 0u, 1u);
  g_swd.txns[5].data = 0x20001000u;
  // 6: MEM-AP DRW Write (APnDP=1, RnW=0, A[3:2]=11 -> 0xBB) = 0xCAFE1234 (1x WAIT retry!)
  g_swd.txns[6].req  = swd_req_byte(1u, 0u, 3u);
  g_swd.txns[6].data = 0xCAFE1234u;
  // 7: MEM-AP DRW Read (APnDP=1, RnW=1, A[3:2]=11 -> 0x9F): posted read
  g_swd.txns[7].req  = swd_req_byte(1u, 1u, 3u);
  // 8: DP RDBUFF Read (APnDP=0, RnW=1, A[3:2]=11 -> 0xBD): readback 0xCAFE1234!
  g_swd.txns[8].req  = swd_req_byte(0u, 1u, 3u);

  roi_start();
  uint32_t qsaved = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  swd_run_session();
  qspi_exit_realtime(qsaved);
  roi_stop();

  for (uint32_t i = 2u; i < 9u; i++) {
    if (g_swd.txns[i].ack != 1u) return (int)(i - 1u);
    if (g_swd.txns[i].par_err != 0u) return 8;
  }
  if (g_swd.txns[2].data != 0x2BA01477u) return 9;
  if (g_swd.txns[6].retries != 1u) return 10;
  if (g_swd.txns[8].data != 0xCAFE1234u) return 11;

  return 0; // crt0 emits HW UART 0xAA PASS!
}
