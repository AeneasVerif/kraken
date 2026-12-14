// =============================================================================
// Track 1 Demo 3: Pure-Firmware Open-Drain SW I2C Master + SW I2C Slave
//                 with LIVE CLOCK-STRETCHING in BOTH Directions! @ 48.0 MHz
// =============================================================================
// Hardware: Locked 1,264-FF TV0Bio-Harvard (Pass-5D) @ 48.0 MHz, bootPort=2'b10
//           (48.0 MHz avoids 50/62.5/75 MHz package LC PDN resonance notches!)
// Open-Drain Pinout (bioOut ALWAYS 0x00; toggle bioDir for open-drain LOW/Hi-Z):
//   - uio[0]:    SCL (open-drain, external pull-up; Pass-5D QWAIT_UIO_HIGH 0xF
//                waits directly on uio[0] with bioMask=I2C_SCL — ZERO ui_in jumpers!)
//   - uio[1]:    SDA (open-drain, external pull-up)
//   - uo_out[4]: HW UART TX (0x52 marker between Part A and Part B, 0xAA PASS)
// I-Cache Layout (BOTH active phases individually <= 512B -> 0 mid-phase Flash misses!):
//   - sw_i2c_slave_part_b:  .text.hot (<= 512B), self-warming -> 0 Flash misses!
//   - sw_i2c_master_part_a: .text aligned(128) (<= 512B), self-warming -> 0 Flash misses!
// =============================================================================
#include "tv0bio.h"

#define I2C_SCL      (1u << 0)
#define I2C_SDA      (1u << 1)

// 4-byte compressed spin delay (~3 cycles/iter @ 48.0 MHz):
//   I2C_QTR_SPIN=9 (~27 cyc), I2C_HALF_SPIN=18 (~54 cyc) -> ~400 kHz Fast-Mode I2C!
#define I2C_QTR_SPIN   9u
#define I2C_HALF_SPIN  18u

// SMBus-style SCL clock-stretch timeout bounds (cycles @ 48.0 MHz):
//   Default 1200 cyc (25 us) gives 8x margin over normal 150-cyc stretch while enabling
//   fast stuck-LOW bus escape verification; override -DI2C_SCL_TIMEOUT_CYC=1200000u
//   (25.0 ms SMBus spec @ 48 MHz) for field silicon deployment!
#ifndef I2C_SCL_TIMEOUT_CYC
#define I2C_SCL_TIMEOUT_CYC 1200u
#endif
#ifndef I2C_SLV_TIMEOUT_CYC
#define I2C_SLV_TIMEOUT_CYC 8000u
#endif
#define I2C_ERR_SCL_TIMEOUT (-2)

// Compact Part A I2C Master micro-op table in D-TCM (zero Flash .rodata reads!)
#define OP_START   0x0100u
#define OP_STOP    0x0200u
#define OP_TX      0x0400u
#define OP_RX_ACK  0x0800u
#define OP_RX_NACK 0x1000u

static uint16_t master_ops[20];
static uint8_t  eeprom_rx[4];
static uint8_t  slv_resp[4];

static inline void spin_dly(uint32_t iters) {
  __asm__ volatile(
    "1:\n"
    "addi %0, %0, -1\n"
    "bnez %0, 1b\n"
    : "+r"(iters)
  );
}

// -----------------------------------------------------------------------------
// Part A: Self-Warming Leaf SW I2C Master (<= 512 B, 128B-aligned, 0 misses!)
//   - Unified START/STOP/TX/RX bit engine -> SINGLE copy of SMBus timeout escape
//     via Pass-5D QWAIT_UIO_HIGH (0xF) directly on uio[0] (bioMask = I2C_SCL)!
//   - If SCL stays stuck LOW past I2C_SCL_TIMEOUT_CYC, releases bus & returns -2!
// -----------------------------------------------------------------------------
__attribute__((noinline, minsize, section(".text.i2ca"), aligned(128)))
static int sw_i2c_master_part_a(uint32_t n_ops) {
  for (uint32_t pass = 0; pass < 2u; pass++) {
    uint32_t live = pass;
    uint32_t lmsk = live ? 0x03u : 0x00u;
    uint32_t qtr  = live ? I2C_QTR_SPIN : 1u;
    uint32_t half = live ? I2C_HALF_SPIN : 1u;
    uint32_t rx_idx = 0u;
    uint32_t scl_held = 0u;

    for (uint32_t oi = 0; oi < n_ops; oi++) {
      uint32_t op  = (uint32_t)master_ops[oi];
      uint32_t is_ctrl = (op & (OP_START | OP_STOP)) != 0u;
      uint32_t tx9 = (op & OP_TX)
                       ? (((op & 0xFFu) << 1) | 1u)
                       : ((0xFFu << 1) | ((op & OP_RX_NACK) ? 1u : 0u));
      uint32_t rx9 = 0u;
      uint32_t nbits = is_ctrl ? 1u : (live ? 9u : 1u);

      for (uint32_t bit = 0; bit < nbits; bit++) {
        uint32_t sda_d   = is_ctrl ? ((op & OP_START) ? 0u : I2C_SDA)
                                   : (((tx9 & 0x100u) == 0u) ? I2C_SDA : 0u);
        uint32_t pre_scl = is_ctrl ? scl_held : I2C_SCL;
        tx9 <<= 1;

        bio_set_dir((pre_scl | sda_d) & lmsk);
        spin_dly(qtr);
        bio_set_dir(sda_d & lmsk); // Release SCL
        spin_dly(live ? 3u : 1u);
        if (live && ((bio_read_in() & I2C_SCL) == 0u)) {
          wfe_arm_pin_wait_timeout(0u, I2C_SCL_TIMEOUT_CYC);
          bio_qwait(QWAIT_UIO_HIGH); // Pass-5D D0: waits directly on uio[0] (bioMask=I2C_SCL) || timer!
          if ((bio_read_in() & I2C_SCL) == 0u) {
            bio_set_dir(0u); // Stuck-LOW SMBus recovery: release both SCL & SDA!
            return I2C_ERR_SCL_TIMEOUT;
          }
        }

        if (is_ctrl) {
          spin_dly(half);
          if (op & OP_START) {
            bio_set_dir(I2C_SDA & lmsk);
            spin_dly(qtr);
            bio_set_dir((I2C_SCL | I2C_SDA) & lmsk);
            spin_dly(qtr);
            scl_held = I2C_SCL;
          } else {
            bio_set_dir(0u);
            spin_dly(half);
            scl_held = 0u;
          }
        } else {
          spin_dly(qtr);
          rx9 = (rx9 << 1) | ((bio_read_in() >> 1) & 1u);
          spin_dly(qtr);
          bio_set_dir((I2C_SCL | sda_d) & lmsk);
          spin_dly(qtr);
        }
      }

      if (!is_ctrl) {
        bio_set_dir(I2C_SCL & lmsk);
        if (op & OP_TX) {
          if (live && ((rx9 & 1u) != 0u)) return (int)(1u + (oi & 7u));
        } else {
          eeprom_rx[rx_idx] = (uint8_t)(rx9 >> 1);
          rx_idx += live;
        }
      }
    }
  }
  return 0;
}

// -----------------------------------------------------------------------------
// Part B: Self-Warming Leaf Hot SW I2C Slave (0x42 / 0x43) with LIVE FIRMWARE
//         CLOCK-STRETCHING + Dynamic Repeated START / STOP Detection (NO fixed
//         byte counts!) + Cycle-Counter SMBus Timeout Escape!
//         ONLY function in .text.hot (pure leaf, strictly <= 512 B!).
// -----------------------------------------------------------------------------
__attribute__((section(".text.hot"), noinline, minsize, aligned(128)))
static int sw_i2c_slave_part_b(uint32_t n_txns) {
  for (uint32_t pass = 0; pass < 2u; pass++) {
    uint32_t live = pass;
    bio_write(0x00u);   // Open-drain invariant: bioOut ALWAYS 0!
    bio_set_dir(0x00u); // Release SCL & SDA

    if (live) uart_tx_byte(0x52u);

    // Dynamic state: 0=EXPECT_ADDR, 1=WRITE_DATA, 2=READ_DATA, 3=IDLE/WAIT_START_OR_STOP
    uint32_t mode  = live ? 3u : 0u;
    uint32_t stops = 0u;
    uint32_t bi    = 0u;
    uint32_t sh    = 0u;
    uint32_t bit   = 0u;

    for (;;) {
      uint32_t is_tx = (mode == 2u);
      if (is_tx && bit < 8u) {
        if (bit == 0u) {
          sh = (uint32_t)slv_resp[bi & 3u];
          bi += live;
        }
        bio_set_dir(rv_czero_eqz(((sh & 0x80u) == 0u) ? I2C_SDA : 0u, live));
        sh <<= 1;
      }

      // Unified single-loop SCL pulse + dynamic START/Sr/STOP detector w/ SMBus timeout!
      uint32_t in_hi = 0u;
      uint32_t ev = 0u; // 0=normal SCL pulse, 1=START/Sr (1->0), 2=STOP (0->1)
      if (live) {
        uint32_t t0 = bio_cycle();
        uint32_t saw_hi = 0u;
        for (;;) {
          uint32_t cur = bio_read_in();
          if ((bio_cycle() - t0) > 16384u) { bio_set_dir(0u); return I2C_ERR_SCL_TIMEOUT; }
          if (!saw_hi) {
            if (cur & I2C_SCL) { saw_hi = 1u; in_hi = cur; }
          } else {
            if (!(cur & I2C_SCL)) break;
            if ((cur ^ in_hi) & I2C_SDA) { ev = (cur & I2C_SDA) ? 2u : 1u; break; }
          }
        }
      }

      if (ev) {
        bio_set_dir(0x00u);
        if (ev == 1u) {
          while (bio_read_in() & I2C_SCL) {}
          mode = 0u; bit = 0u; sh = 0u;
        } else {
          mode = 3u;
          if (++stops >= n_txns) break;
        }
        continue;
      }

      uint32_t sda_b = (in_hi >> 1) & 1u;
      if (bit < 8u) {
        if (!is_tx) sh = (sh << 1) | sda_b;
        if (++bit == 8u) {
          if (mode < 2u) {
            if (mode == 0u) {
              if (live && ((sh & 0xFEu) != 0x42u)) return 8;
              bi = 0u;
              mode = (live && (sh & 1u)) ? 2u : 1u;
            } else {
              // WRITE DATA BYTE: LIVE CLOCK-STRETCH Master (~240 cyc)!
              if (live) {
                bio_set_dir(I2C_SCL);
                slv_resp[bi++ & 3u] = (uint8_t)(sh ^ 0xFFu);
                spin_dly(80u);
                bio_set_dir(I2C_SCL | I2C_SDA);
                spin_dly(5u);
              } else {
                mode = 2u;
              }
            }
            bio_set_dir(rv_czero_eqz(I2C_SDA, live));
          } else {
            bio_set_dir(0x00u);
          }
        }
      } else {
        bio_set_dir(0x00u);
        bit = 0u; sh = 0u;
        if (is_tx) {
          if (!live) break;
          if (sda_b) mode = 3u; // Master NACK -> await dynamic STOP or Sr!
        }
      }
    }
    bio_set_dir(0x00u);
  }
  return 0;
}

int main(void) {
  // Pass-5D: uioBioEn=0x03 (SCL=uio[0], SDA=uio[1]), bioInSrc=1, edgeSrcUio=1 (zero jumpers!)
  IO_CFG = io_cfg_make_p5d(1u, 0x03u, 1u, 0u, 0u, 0u, 0u, 0u, 1u, 0u);
  bio_set_mask(0xFFu);
  bio_write(0x00u);      // Open-drain: bioOut ALWAYS 0
  bio_set_dir(0x00u);    // Idle HIGH
  bio_set_mask(I2C_SCL); // Mask Pass-5D QWAIT_UIO_HIGH (0xF) strictly to SCL (uio[0])!

  uint32_t n = 0;
  master_ops[n++] = OP_START;
  master_ops[n++] = OP_TX | 0xA0u; // 0x50 EEPROM Write
  master_ops[n++] = OP_TX | 0x04u; // Reg addr 0x04
  master_ops[n++] = OP_TX | 0xDEu;
  master_ops[n++] = OP_TX | 0xADu;
  master_ops[n++] = OP_TX | 0xBEu;
  master_ops[n++] = OP_TX | 0xEFu;
  master_ops[n++] = OP_STOP;
  master_ops[n++] = OP_START;
  master_ops[n++] = OP_TX | 0xA0u; // Set reg pointer = 0x04
  master_ops[n++] = OP_TX | 0x04u;
  master_ops[n++] = OP_START;      // REPEATED START (no STOP!)
  master_ops[n++] = OP_TX | 0xA1u; // 0x50 EEPROM Read
  master_ops[n++] = OP_RX_ACK;
  master_ops[n++] = OP_RX_ACK;
  master_ops[n++] = OP_RX_ACK;
  master_ops[n++] = OP_RX_NACK;
  master_ops[n++] = OP_STOP;

  int rc = sw_i2c_master_part_a(n);
  if (rc != 0) return rc;

  if (eeprom_rx[0] != 0xDEu || eeprom_rx[1] != 0xADu ||
      eeprom_rx[2] != 0xBEu || eeprom_rx[3] != 0xEFu) {
    return 7;
  }

  // Part A2: SMBus Stuck-LOW SCL Timeout Escape Verification!
  // Emit 0x51 -> TB clamps SCL LOW -> Master MUST escape via wfe_arm_pin_wait_timeout!
  uart_tx_byte(0x51u);
  delay_cycles(400u);
  rc = sw_i2c_master_part_a(2u);
  if (rc != I2C_ERR_SCL_TIMEOUT) return 11;
  uart_tx_byte(0x53u); // Signal clean SMBus escape while TB still holds SCL LOW!
  delay_cycles(400u);

  // Part B: Dynamic SW I2C Slave across TWO different-length transactions (2B then 1B)
  // with NO hardcoded byte counts — pure dynamic Repeated START + STOP detection!
  rc = sw_i2c_slave_part_b(2u);
  if (rc != 0) return rc;

  if (slv_resp[0] != 0x81u || slv_resp[1] != 0xC3u) {
    return 10;
  }
  return 0;
}
