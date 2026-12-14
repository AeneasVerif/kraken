// =============================================================================
// Track 7 Demo 2: 1090 MHz ADS-B Mode-S (1.000 Mbps PPM, 112-bit DF17) RX +
//                 VHF APRS Bell 202 AFSK/HDLC TX + qAdcAssist + CPOP Goertzel RX
// Target: Locked 1,259-FF TV0Bio-Harvard (Pass-5BC), 48.0 MHz, bootPort = 2'b00
//
// Pinout (bootPort = 2'b00, Stock QSPI Flash on uio[7:0], uoFunc = 1):
//   ui_in[1]  = 1090 MHz ADS-B Mode-S baseband pulse input (2.000 Msps, 24 cyc/chip)
//   ui_in[2]  = Analog comparator input for qAdcAssist (uo_out[3]==0) /
//               1.500 MHz 1-bit Sigma-Delta Bell 202 AFSK RX stream (uo_out[3]==1)
//   uo_out[0] = ADS-B RX hot-loop armed/active ROI marker (hot_flash_txns == 0)
//   uo_out[1] = APRS Bell 202 AFSK TX hot-loop active ROI marker (hot_flash_txns == 0)
//   uo_out[2] = AFSK RX Zbb CPOP capture hot-loop ROI marker (hot_flash_txns == 0)
//   uo_out[3] = ui_in[2] mode select (0 = qAdcAssist RC comparator, 1 = AFSK 1b SD RX)
//   uo_out[4] = HW UART TX (8N1, baudDiv=8 -> telemetry + crt0 0xAA on PASS)
//   uo_out[6] = qAdcAssist feedback output (IO_CFG_ADC_FB_EN = 1)
//   uo_out[7] = DAC_PWM (DAC_MODE_PWM1 /1 @ 46.875 kHz) Bell 202 AFSK sine TX
//
// Build-time scale parameter:
//   - Default: APRS_TIME_SCALE = 1 (exact real-silicon Bell 202: 1200 Hz Mark,
//     2200 Hz Space, 1200 bps = 39 PWM periods/bit @ 46.875 kHz!).
//   - Fast RTL sim override: -DAPRS_TIME_SCALE=8 (9.6 kHz Mark, 17.6 kHz Space,
//     5 PWM periods/bit = 5,120 cyc/bit, > +10.4 dB worst-case tone margin!).
// =============================================================================
#include "tv0bio.h"

#ifndef APRS_TIME_SCALE
#define APRS_TIME_SCALE 1u
#endif

// Exact compile-time Bell 202 NCO phase increments @ 46,875 Hz (48.0 MHz / 1024)
#define APRS_F_MARK_HZ   (1200u * APRS_TIME_SCALE)
#define APRS_F_SPACE_HZ  (2200u * APRS_TIME_SCALE)
#define APRS_INC_MARK    ((uint32_t)(((uint64_t)APRS_F_MARK_HZ  * 4294967296ULL + 23437ULL) / 46875ULL))
#define APRS_INC_SPACE   ((uint32_t)(((uint64_t)APRS_F_SPACE_HZ * 4294967296ULL + 23437ULL) / 46875ULL))
#define APRS_SPB         ((46875u + (600u * APRS_TIME_SCALE)) / (1200u * APRS_TIME_SCALE))

// Q12 Goertzel coefficients 2*cos(2*pi*f / 46875)*4096 for Zbb CPOP AFSK RX
#if APRS_TIME_SCALE == 1
  #define GOERTZEL_C_MARK   8086   // 2*cos(2*pi*1200/46875)*4096
  #define GOERTZEL_C_SPACE  7837   // 2*cos(2*pi*2200/46875)*4096
  #define AFSK_RX_NSAMPS    39u    // 39 * 1024 cyc = 832 us (1.00 bit @ 1200 bps)
#elif APRS_TIME_SCALE == 8
  #define GOERTZEL_C_MARK   2293   // 2*cos(2*pi*9600/46875)*4096
  #define GOERTZEL_C_SPACE (-5793) // 2*cos(2*pi*17600/46875)*4096
  #define AFSK_RX_NSAMPS    12u    // 12 * 1024 cyc = 256 us (> +21 dB tone separation!)
#elif APRS_TIME_SCALE == 6
  #define GOERTZEL_C_MARK   4667   // 2*cos(2*pi*7200/46875)*4096
  #define GOERTZEL_C_SPACE (-1605) // 2*cos(2*pi*13200/46875)*4096
  #define AFSK_RX_NSAMPS    16u
#else
  #error "Define GOERTZEL_C_MARK/SPACE for chosen APRS_TIME_SCALE"
#endif

// Static D-TCM buffers (total = 240 B <= 512 B D-TCM!)
static uint32_t g_adsb_chips[7];    // 28 B: 224 raw Mode-S PPM chips (7 x 32b)
static uint8_t  g_adsb_frame[14];   // 14 B: decoded 112-bit DF17 frame
static uint8_t  g_aprs_frame[12];   // 12 B: APRS UI frame + 2B CRC-16-CCITT FCS
static uint8_t  g_aprs_nrzi[112];   // 112 B: NRZI Bell 202 tone stream (0=Space, 1=Mark)
static int8_t   g_afsk_rx[40];      // 40 B: Zbb CPOP decimated 46.875 kHz audio samples

// 32-entry signed sine LUT in D-TCM (32 B): round(110 * sin(2*pi*i/32))
// Scaled by <<2 around 512 -> DAC_PWM1 range [72 .. 952] (glitch-free < 960!)
static int8_t g_sine32[32] __attribute__((used, section(".data.hot"))) = {
     0,   21,   42,   61,   78,   91,  102,  108,
   110,  108,  102,   91,   78,   61,   42,   21,
     0,  -21,  -42,  -61,  -78,  -91, -102, -108,
  -110, -108, -102,  -91,  -78,  -61,  -42,  -21
};

// =============================================================================
// Hot Kernel 1 (.text.hot, naked, 128B-aligned, self-warming 2-pass):
//   1090 MHz ADS-B Mode-S 2.000 Msps (24 cyc/chip exact) Preamble Correlator
//   (XOR + Zbb CPOP >= 15/16 chip match on 0xA140) + 224-Chip PPM Capture!
//   Pass 0 (a1=0): silently walks all cache lines with uo_out[0]=0.
//   Pass 1 (a1=1): asserts uo_out[0]=1 INSIDE .text.hot -> QWAIT_UI_RISE ->
//                  preamble lock -> 224-chip capture -> clears uo_out[0]=0!
//   Guarantees hot_flash_txns == 0 independent of main() cache set placement!
//   a0 = dst_words (uint32_t[7]). Returns 1 on preamble lock + capture, 0 on timeout.
// =============================================================================
__attribute__((naked, noinline, aligned(128), section(".text.hot")))
static uint32_t adsb_rx_hot(uint32_t *dst_words __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    "li     a1, 0\n"                // Pass 0: silent I-Cache warm-up
    "mv     t1, a0\n"               // save dst_words base pointer

    "10:\n"                         // .Lpass_start
    "mv     a0, t1\n"               // restore dst_words
    "beqz   a1, 1f\n"               // Pass 0 skips ROI & qwait

    // Pass 1 (100% cache-resident!): assert uo_out[0]=1 (tells TB to fire ADS-B!)
    ".word  0x00058AB3\n"           // add x21, a1(11), x0 -> uo_out[0] = 1!
    "li     t0, 11\n"               // QWAIT_UI_RISE (0xB) on ui_in[1]
    ".word  0x00028A33\n"           // add x20, t0(5), x0 -> wait for rising edge!
    // Center-align +12 cycles into first 24-cycle (0.500 us) chip!
    "li     a5, 3\n"
    ".balign 4\n"
    "0:\n"
    "c.addi a5, -1\n"               // 2B
    "c.bnez a5, 0b\n"               // 2B: 3 iters = 8 cyc -> lands @ +11..12 cyc!

    "1:\n"                          // .Lpre_entry
    "li     a2, 0\n"                // a2 = sliding 16-chip window
    "li     a3, 0xA140\n"           // a3 = exact Mode-S 8us preamble (1010000101000000)
    "li     a4, 200\n"              // a4 = max search chips
    "bnez   a1, 2f\n"
    "li     a4, 1\n"                // Pass 0 warm-up: 1 preamble iter!

    ".option norvc\n"
    ".balign 4\n"
    "2:\n"                          // .Lpre_loop: EXACT 24.000 cycles/chip (2.000 Msps)!
    ".word  0x000A82B3\n"           // [cyc 0]  add t0, x21, x0 (read uiSync2[7:0])
    "bexti  t0, t0, 1\n"            // [cyc 1]  extract ui_in[1] (Zbs!)
    "sh1add a2, a2, t0\n"           // [cyc 2]  win = (win << 1) | bit (Zba!)
    "xor    t0, a2, a3\n"           // [cyc 3]  compare against 0xA140
    "zext.h t0, t0\n"               // [cyc 4]  16-bit mask (Zbb!)
    "cpop   t0, t0\n"               // [cyc 5]  Hamming distance (Zbb CPOP!)
    "sltiu  t0, t0, 2\n"            // [cyc 6]  >= 15/16 match (dist <= 1)?
    "bnez   t0, 4f\n"               // [cyc 7]  locked! (taken=2 cyc -> lands at 4: @ cyc 9)
    "addi   a4, a4, -1\n"           // [cyc 8]  timeout--
    "beqz   a4, 9f\n"               // [cyc 9]  timeout/warm-up exit (NT=1 cyc)
    "li     a5, 4\n"                // [cyc 10]
    ".balign 4\n"
    "3:\n"
    ".option rvc\n"
    "c.addi a5, -1\n"               // 2B
    "c.bnez a5, 3b\n"               // 2B: 4 iters = 3*3 + 2 = 11 cyc (cyc 11..21)
    ".option norvc\n"
    "j      2b\n"                   // [cyc 22..23] -> EXACT 24 cyc/chip!

    // --- Preamble Locked! Transition cleanly to 224-chip (7 x 32b) PPM Capture ---
    ".balign 4\n"
    "4:\n"                          // [cyc 9]
    ".option rvc\n"
    "c.li   a3, 7\n"                // [cyc 9]  7 words x 32 chips = 224 chips (2B)
    "c.bnez a1, 5f\n"               // [cyc 10..11] live==1: taken (2B -> 4B pair!)
    "c.li   a3, 1\n"                // Pass 0 warm-up: 1 word (2B)
    "c.nop\n"                       // 2B -> 4B pair!
    "5:\n"                          // [cyc 12]
    "c.li   a2, 0\n"                // [cyc 12] 2B
    "c.li   a4, 31\n"               // [cyc 13] 2B -> 4B pair!
    "c.addi a4, 1\n"                // [cyc 14] 2B (a4 = 32 chips)
    "c.li   a5, 3\n"                // [cyc 15] 2B -> 4B pair!
    "6:\n"
    "c.addi a5, -1\n"               // 2B
    "c.bnez a5, 6b\n"               // 2B: 3 iters = 8 cyc (cyc 16..23) -> Chip 0 @ EXACT cyc 24!
    ".option norvc\n"

    ".balign 4\n"
    "7:\n"                          // .Lcap_loop: EXACT 24.000 cycles/chip!
    ".word  0x000A82B3\n"           // [cyc 0]  add t0, x21, x0
    "bexti  t0, t0, 1\n"            // [cyc 1]  ui_in[1]
    "sh1add a2, a2, t0\n"           // [cyc 2]  w = (w << 1) | bit
    ".option rvc\n"
    "c.addi a4, -1\n"               // [cyc 3]  2B
    "c.beqz a4, 81f\n"              // [cyc 4]  2B -> 4B pair! (taken=2 -> @ cyc 6)
    "c.li   a5, 5\n"                // [cyc 5]  2B
    "c.nop\n"                       // [cyc 6]  2B -> 4B pair!
    "8:\n"
    "c.addi a5, -1\n"               // 2B
    "c.bnez a5, 8b\n"               // 2B: 5 iters = 14 cyc (cyc 7..20)
    "c.nop\n"                       // [cyc 21] 2B
    "c.j    7b\n"                   // [cyc 22..23] 2B -> 4B pair! EXACT 24 cyc/chip!

    "81:\n"                         // [cyc 6] store completed 32-chip word to D-TCM
    "c.sw   a2, 0(a0)\n"            // [cyc 6..8] 2B 1P D-TCM store
    "c.addi a0, 4\n"                // [cyc 9]    2B -> 4B pair!
    "c.addi a3, -1\n"               // [cyc 10]   2B
    "c.beqz a3, 91f\n"              // [cyc 11]   2B -> 4B pair!
    "c.li   a2, 0\n"                // [cyc 12]   2B
    "c.li   a4, 31\n"               // [cyc 13]   2B -> 4B pair!
    "c.addi a4, 1\n"                // [cyc 14]   2B
    "c.li   a5, 2\n"                // [cyc 15]   2B -> 4B pair!
    "82:\n"
    "c.addi a5, -1\n"               // 2B
    "c.bnez a5, 82b\n"              // 2B: 2 iters = 5 cyc (cyc 16..20)
    "c.nop\n"                       // [cyc 21]   2B
    "c.j    7b\n"                   // [cyc 22..23] 2B -> 4B pair! EXACT 24 cyc/chip!

    "9:\n"                          // Pass 0 warm-up walks capture loop too; Pass 1 timeout exits!
    "c.beqz a1, 4b\n"               // 2B
    "c.li   a0, 0\n"                // 2B -> 4B pair!
    ".word  0x00000AB3\n"           // add x21, x0, x0 -> clear uo_out[0]=0 before return!
    "c.jr   ra\n"

    "91:\n"                         // Capture complete! If Pass 0 -> launch Pass 1 (all lines warm!)
    "c.bnez a1, 92f\n"
    "c.li   a1, 1\n"
    "c.j    10b\n"                  // Pass 1 starts with 100% hot I-Cache!
    "92:\n"
    ".word  0x00000AB3\n"           // add x21, x0, x0 -> clear uo_out[0]=0 before return!
    "c.li   a0, 1\n"
    "c.jr   ra\n"
    ".option pop\n"
  );
}

// =============================================================================
// Hot Kernel 2 (.text.hot, naked, self-warming 2-pass): Bell 202 AFSK Sine TX
//   Pass 0: silently warms all cache lines (uo_out[1]=0, DAC_PWM_CFG=0).
//   Pass 1: aligns to safe LOW tail ([955..985] mod 1024), asserts uo_out[1]=1
//           INSIDE .text.hot, streams smooth Bell 202 Mark/Space sine tones onto
//           DAC_MODE_PWM1 (uo_out[7]) at exact 46.875 kHz (4x QWAIT_ALIGN256 +
//           191-cyc pad = exact 1024 cyc/sample!), then clears DAC_PWM_CFG=0 &
//           uo_out[1]=0 BEFORE returning!
//   a0 = nrzi_bits, a1 = nbits, a2 = spb, a3 = inc_space, a4 = inc_mark
// =============================================================================
__attribute__((naked, noinline, aligned(4), section(".text.hot")))
static void aprs_afsk_tx_hot(const uint8_t *nrzi_bits __attribute__((unused)),
                             uint32_t nbits __attribute__((unused)),
                             uint32_t spb __attribute__((unused)),
                             uint32_t inc_space __attribute__((unused)),
                             uint32_t inc_mark __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    "addi   sp, sp, -24\n"
    "sw     s0, 0(sp)\n"
    "sw     s1, 4(sp)\n"
    "sw     a0, 8(sp)\n"            // 8(sp)  = nrzi_bits base
    "sw     a1, 12(sp)\n"           // 12(sp) = nbits
    "sw     a3, 16(sp)\n"           // 16(sp) = inc_space (bit=0)
    "sw     a4, 20(sp)\n"           // 20(sp) = inc_mark  (bit=1)
    "la     s0, g_sine32\n"         // s0 = D-TCM sine LUT (32 B)
    "lui    s1, 0x800\n"            // s1 = MMIO_BASE
    "li     t2, 0\n"                // t2 = pass (0=warm-up, 1=live)

    "10:\n"                         // .Ltx_pass
    "lw     a0, 8(sp)\n"
    "li     a1, 1\n"                // Pass 0: 1 bit
    "li     a3, 0\n"                // phase = 0
    "beqz   t2, 1f\n"
    "lw     a1, 12(sp)\n"           // Pass 1: full nbits
    // Align to [960..967] mod 1024 before asserting ROI & first PWM sample
    "0:\n"
    ".word  0x000A02B3\n"           // t0 = bio_cycle()
    "andi   t0, t0, 0x3F8\n"
    "addi   t0, t0, -960\n"
    "bnez   t0, 0b\n"
    "li     t0, 2\n"
    ".word  0x00028AB3\n"           // uo_out[1] = 1 (APRS TX hot ROI!)

    "1:\n"                          // .Lbit_loop
    "lbu    t0, 0(a0)\n"            // current NRZI tone (0=Space, 1=Mark)
    "addi   a0, a0, 1\n"
    "sh2add t0, t0, sp\n"           // sp + 4*tone (Zba!)
    "lw     a4, 16(t0)\n"           // a4 = inc_space (tone==0) or inc_mark (tone==1)
    "li     a5, 1\n"                // Pass 0: 1 sample
    "beqz   t2, 3f\n"
    "mv     a5, a2\n"               // Pass 1: spb samples

    "3:\n"                          // .Lsamp_loop
    "add    a3, a3, a4\n"           // phase += inc
    "srli   t0, a3, 27\n"           // 5-bit LUT index (0..31)
    "add    t0, t0, s0\n"
    "lb     t0, 0(t0)\n"            // signed [-110..+110]
    "slli   t0, t0, 2\n"            // [-440..+440]
    "addi   t0, t0, 512\n"          // [72..952]
    "li     t1, 0x1400\n"           // EN | DAC_MODE_PWM1
    "or     t0, t0, t1\n"
    "czero.eqz t0, t0, t2\n"        // force 0 on Pass 0 warm-up!
    "sw     t0, 0x30(s1)\n"         // DAC_PWM_CFG = lvl
    "beqz   t2, 6f\n"
    "li     t1, 4\n"
    "li     t0, 2\n"                // QWAIT_ALIGN256
    "4:\n"
    ".word  0x00028A33\n"           // wait next 256-cyc boundary (x4 -> 768 mod 1024)
    "addi   t1, t1, -1\n"
    "bnez   t1, 4b\n"
    "li     t1, 64\n"               // ~191 cyc delay -> ~960 mod 1024 (safe LOW tail!)
    "5:\n"
    "addi   t1, t1, -1\n"
    "bnez   t1, 5b\n"
    "6:\n"
    "addi   a5, a5, -1\n"
    "bnez   a5, 3b\n"

    "addi   a1, a1, -1\n"
    "bnez   a1, 1b\n"

    "bnez   t2, 7f\n"               // Pass 1 finished!
    "li     t2, 1\n"                // Launch Pass 1 with 100% hot I-Cache!
    "j      10b\n"

    "7:\n"
    "li     t0, 2\n"                // let final PWM period complete cleanly
    ".word  0x00028A33\n"           // QWAIT_ALIGN256 (0 mod 1024)
    "sw     zero, 0x30(s1)\n"       // DAC_PWM_CFG = 0
    ".word  0x00000AB3\n"           // uo_out[1] = 0 BEFORE return!
    "lw     s0, 0(sp)\n"
    "lw     s1, 4(sp)\n"
    "addi   sp, sp, 24\n"
    "ret\n"
    ".option pop\n"
  );
}

// =============================================================================
// Hot Kernel 3 (.text.hot, naked, self-warming 2-pass):
//   1.500 MHz 1-Bit Sigma-Delta -> Zbb CPOP CIC Decimator for Bell 202 AFSK RX
//   on ui_in[2] (exact 32 cyc/bit = 1024 cyc per decimated 46.875 kHz sample!).
//   Pass 0: silently warms all lines (1 sample, uo_out[2]=0).
//   Pass 1: asserts uo_out[3:2]=2'b11 (0x0C) INSIDE .text.hot, waits 16 cyc to
//           center on fresh TB tone stream, captures n_samps Zbb CPOP samples,
//           then clears uo_out[2]=0 (writes 0x08) BEFORE returning!
//   a0 = dst_samps (int8_t*), a1 = n_samps
// =============================================================================
__attribute__((naked, noinline, aligned(4), section(".text.hot")))
static void afsk_cpop_rx_hot(int8_t *dst_samps __attribute__((unused)),
                             uint32_t n_samps __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    "mv     t1, a0\n"               // save dst_samps base
    "mv     t2, a1\n"               // save live n_samps
    "li     a5, 0\n"                // a5 = pass (0=warm-up, 1=live)

    "10:\n"
    "mv     a0, t1\n"               // restore dst_samps
    "li     a1, 1\n"                // Pass 0: 1 sample
    "beqz   a5, 1f\n"
    "mv     a1, t2\n"               // Pass 1: full n_samps
    "li     t0, 0x0C\n"             // uo_out[3]=1 (AFSK RX mux), uo_out[2]=1 (hot ROI!)
    ".word  0x00028AB3\n"           // add x21, t0(5), x0 -> assert ROI inside .text.hot!
    // Wait ~16 cyc to center-sample first fresh 32-cyc (1.5 MHz) SD bit from TB
    "li     a4, 5\n"
    ".balign 4\n"
    "0:\n"
    "c.addi a4, -1\n"
    "c.bnez a4, 0b\n"

    ".balign 4\n"
    "1:\n"                          // .Lsamp_blk (outer audio sample loop)
    "c.li   a2, 0\n"                // 2B
    "c.li   a3, 31\n"               // 2B -> 4B pair
    "c.addi a3, 1\n"                // 2B (a3 = 32 bits @ 32 cyc/bit = 1024 cyc!)
    "c.nop\n"                       // 2B -> 4B pair
    ".option norvc\n"

    ".balign 4\n"
    "2:\n"                          // .Lbit_loop: EXACT 32.000 cycles/bit (1.500 MHz)!
    ".word  0x000A82B3\n"           // [cyc 0] add t0, x21, x0
    "bexti  t0, t0, 2\n"            // [cyc 1] extract ui_in[2] (Zbs!)
    "sh1add a2, a2, t0\n"           // [cyc 2] w = (w << 1) | bit (Zba!)
    ".option rvc\n"
    "c.addi a3, -1\n"               // [cyc 3] 2B
    "c.beqz a3, 4f\n"               // [cyc 4] 2B -> 4B pair! (taken=2 -> @ cyc 6)
    "c.li   a4, 8\n"                // [cyc 5] 2B
    "c.nop\n"                       // [cyc 6] 2B -> 4B pair!
    "3:\n"
    "c.addi a4, -1\n"               // 2B
    "c.bnez a4, 3b\n"               // 2B: 8 iters = 23 cyc (cyc 7..29)
    "c.j    2b\n"                   // [cyc 30..31] 2B -> EXACT 32 cyc/bit!
    "c.nop\n"                       // 2B -> keeps 4: at 0 mod 4!
    ".option norvc\n"

    ".balign 4\n"
    "4:\n"                          // [cyc 6] Zbb CPOP CIC decimation + store!
    "cpop   t0, a2\n"               // [cyc 6] Zbb CPOP (0..32)
    "addi   t0, t0, -16\n"          // [cyc 7] signed [-16..+16]
    "sb     t0, 0(a0)\n"            // [cyc 8..10] D-TCM store
    ".option rvc\n"
    "c.addi a0, 1\n"                // [cyc 11] 2B
    "c.addi a1, -1\n"               // [cyc 12] 2B -> 4B pair!
    "c.beqz a1, 6f\n"               // [cyc 13] 2B
    "c.li   a4, 4\n"                // [cyc 14] 2B -> 4B pair!
    "5:\n"
    "c.addi a4, -1\n"               // 2B
    "c.bnez a4, 5b\n"               // 2B: 4 iters = 11 cyc (cyc 15..25)
    "c.j    1b\n"                   // [cyc 26..27] + 4 cyc init (28..31) -> EXACT 32 cyc!
    "c.nop\n"                       // 2B -> 4B pair!

    "6:\n"
    "c.bnez a5, 7f\n"               // Pass 1 complete -> clear ROI and return!
    "c.li   a5, 1\n"                // Launch Pass 1 with 100% hot I-Cache!
    "c.j    10b\n"
    "7:\n"
    "li     t0, 0x08\n"             // keep uo_out[3]=1, clear uo_out[2]=0 before return!
    ".word  0x00028AB3\n"
    "c.jr   ra\n"
    ".option pop\n"
  );
}

// =============================================================================
// Cold C Helpers (Flash XIP outside hot ROIs)
// =============================================================================

// Decode 7 x 32-chip Mode-S PPM words into 14 bytes via Zbkb UNZIP!
// Returns 0 if ALL 112 bit-pairs are valid Mode-S PPM (01 or 10), else -1.
static int adsb_ppm_decode_unzip(const uint32_t *chips7, uint8_t *out14) {
  for (uint32_t i = 0u; i < 7u; i++) {
    uint32_t u = rv_unzip(chips7[i]);
    uint16_t lo16 = (uint16_t)(u & 0xFFFFu); // second-half chips
    uint16_t hi16 = (uint16_t)(u >> 16);     // first-half chips = decoded Mode-S bits!
    if ((uint16_t)(lo16 ^ hi16) != 0xFFFFu) return -1;
    out14[2u * i]      = (uint8_t)(hi16 >> 8);
    out14[2u * i + 1u] = (uint8_t)(hi16 & 0xFFu);
  }
  return 0;
}

// Pack APRS UI telemetry frame with live qAdcAssist reading + Zbkc CLMUL CRC-16-CCITT,
// apply HDLC 0x7E flags + 5-ones bit-stuffing + NRZI encoding -> returns NRZI bit count.
static uint32_t aprs_pack_hdlc_nrzi(uint32_t adc_res, uint8_t *nrzi_out) {
  // Compact 8-byte APRS UI telemetry payload (10 bytes total including 2B FCS):
  //   [0x03 (AX.25 UI), 0xF0 (PID), '>' (APRS status DTI = 0x3E -> 5 ones!), 'T','V', d2,d1,d0]
  uint32_t v = adc_res;
  uint32_t d2 = 0u, d1 = 0u;
  while (v >= 100u) { v -= 100u; d2++; }
  while (v >= 10u)  { v -= 10u;  d1++; }
  uint32_t d0 = v;

  g_aprs_frame[0] = 0x03u;
  g_aprs_frame[1] = 0xF0u;
  g_aprs_frame[2] = (uint8_t)'>'; // 0x3E = 0b0011_1110 -> guarantees live 5-ones bit stuffing!
  g_aprs_frame[3] = (uint8_t)'T';
  g_aprs_frame[4] = (uint8_t)'V';
  g_aprs_frame[5] = (uint8_t)('0' + d2);
  g_aprs_frame[6] = (uint8_t)('0' + d1);
  g_aprs_frame[7] = (uint8_t)('0' + d0);

  // Compute AX.25 / HDLC CRC-16-CCITT via Zbkc CLMUL!
  uint16_t fcs = tv_crc16_ccitt_clmul(g_aprs_frame, 8u);
  g_aprs_frame[8] = (uint8_t)(fcs & 0xFFu);
  g_aprs_frame[9] = (uint8_t)(fcs >> 8);

  uint32_t n = 0u;
  uint8_t tone = 1u; // Initial Bell 202 Mark reference bit for NRZI receiver sync
  nrzi_out[n++] = tone;

  // Opening HDLC flag 0x7E (LSB-first, unstuffed)
  for (uint32_t b = 0u; b < 8u; b++) {
    uint8_t bit = (uint8_t)((0x7Eu >> b) & 1u);
    if (!bit) tone ^= 1u;
    nrzi_out[n++] = tone;
  }

  // Payload + 2B FCS (10 bytes, LSB-first, 5-ones bit-stuffing + NRZI)
  uint32_t ones = 0u;
  for (uint32_t i = 0u; i < 10u; i++) {
    uint8_t byte = g_aprs_frame[i];
    for (uint32_t b = 0u; b < 8u; b++) {
      uint8_t bit = (uint8_t)((byte >> b) & 1u);
      if (!bit) tone ^= 1u;
      nrzi_out[n++] = tone;
      if (bit) {
        ones++;
        if (ones == 5u) {
          // Insert stuffed '0' bit -> causes NRZI tone toggle!
          tone ^= 1u;
          nrzi_out[n++] = tone;
          ones = 0u;
        }
      } else {
        ones = 0u;
      }
    }
  }

  // Closing HDLC flag 0x7E (LSB-first, unstuffed)
  for (uint32_t b = 0u; b < 8u; b++) {
    uint8_t bit = (uint8_t)((0x7Eu >> b) & 1u);
    if (!bit) tone ^= 1u;
    nrzi_out[n++] = tone;
  }
  return n;
}

// Q12 fixed-point Goertzel Bell 202 Mark (1) vs Space (0) tone discriminator
static uint32_t goertzel_discriminate(const int8_t *samps, uint32_t n) {
  int32_t sm1 = 0, sm2 = 0;
  int32_t ss1 = 0, ss2 = 0;
  const int32_t cm = GOERTZEL_C_MARK;
  const int32_t cs = GOERTZEL_C_SPACE;
  for (uint32_t i = 0u; i < n; i++) {
    int32_t x = (int32_t)samps[i];
    int32_t sm0 = x + ((cm * sm1) >> 12) - sm2;
    sm2 = sm1; sm1 = sm0;
    int32_t ss0 = x + ((cs * ss1) >> 12) - ss2;
    ss2 = ss1; ss1 = ss0;
  }
  int32_t pm = sm1 * sm1 + sm2 * sm2 - ((cm * sm1) >> 12) * sm2;
  int32_t ps = ss1 * ss1 + ss2 * ss2 - ((cs * ss1) >> 12) * ss2;
  return (pm > ps) ? 1u : 0u;
}

int main(void) {
  // Verify bootPort = 2'b00 (Stock Quad QSPI Flash on uio[7:0])
  if (tv_boot_port() != 0u) return 1;

  // Enable uoFunc=1 (UART TX uo_out[4]), bioInSrc=0 (uiSync2 in x21[7:0]),
  // qAdcAssist feedback on uo_out[6], and DAC_PWM on uo_out[7]
  IO_CFG = io_cfg_make_ex(1u, 0x00u, 0u, 1u, 1u, 0u, 0u, 0u);
  DAC_PWM_CFG = 0u;
  bio_set_mask(0x0Fu);
  bio_write(0x00u);

  // =========================================================================
  // PART A: 1090 MHz ADS-B Mode-S (1.000 Mbps PPM, 112-bit DF17) RX
  // =========================================================================
  wfe_arm_pin_wait(0x02u);
  uint32_t qcfg = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  roi_start();
  uint32_t locked = adsb_rx_hot(g_adsb_chips);
  qspi_exit_realtime(qcfg);
  if (!locked) return 2;

  // Decode 224 PPM chips -> 14 bytes via Zbkb UNZIP (verifying ALL 112 pairs valid!)
  if (adsb_ppm_decode_unzip(g_adsb_chips, g_adsb_frame) != 0) return 3;

  // Verify 24-bit Mode-S CRC (0x1FFF409) via Zbkc CLMUL -> residue MUST == 0!
  uint32_t crc24_res = tv_adsb_crc24_clmul(g_adsb_frame, 14u);
  if (crc24_res != 0u) return 4;

  // Extract DF=17 and 24-bit ICAO address (expect 0x4840D6)
  uint32_t df = (uint32_t)(g_adsb_frame[0] >> 3);
  uint32_t icao = ((uint32_t)g_adsb_frame[1] << 16) |
                  ((uint32_t)g_adsb_frame[2] << 8)  |
                  (uint32_t)g_adsb_frame[3];
  if (df != 17u || icao != 0x4840D6u) return 5;

  // =========================================================================
  // PART B1: Hardware qAdcAssist Analog Telemetry (ui_in[2], uo_out[6] fb)
  // =========================================================================
  // uo_out[3]=0 -> TB connects behavioral RC + comparator (V_in = 0.625 * VDD) to ui_in[2]
  ADC_CFG_RES = ADC_CFG_MAKE(1u, 0u, 0u, 2u); // go=1, divSel=0(/8), winSel=0(1024), pin=2
  while ((ADC_CFG_RES & ADC_DONE_BIT) == 0u) {}
  uint32_t adc_res = ADC_CFG_RES & ADC_RES_MASK;
  ADC_CFG_RES = ADC_CFG_MAKE(0u, 0u, 0u, 2u); // clean idle
  if (adc_res < 620u || adc_res > 660u) return 6;

  // =========================================================================
  // PART B2: VHF APRS Bell 202 AFSK/HDLC TX on uo_out[7] (DAC_MODE_PWM1)
  // =========================================================================
  uint32_t nrzi_len = aprs_pack_hdlc_nrzi(adc_res, g_aprs_nrzi);

  qcfg = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  aprs_afsk_tx_hot(g_aprs_nrzi, nrzi_len, APRS_SPB, APRS_INC_SPACE, APRS_INC_MARK);
  qspi_exit_realtime(qcfg);

  // =========================================================================
  // PART B3: Bell 202 AFSK 1-Bit Sigma-Delta RX (Zbb CPOP + Goertzel)
  // =========================================================================
  // Switch ui_in[2] mux to AFSK 1-bit SD RX stream (uo_out[3] = 1)
  bio_write(0x08u);
  delay_cycles(32u);

  // Tone 0 (TB injects Bell 202 MARK when uo_out[3]==1 & uo_out[2] rises #1)
  qcfg = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  afsk_cpop_rx_hot(g_afsk_rx, AFSK_RX_NSAMPS);
  qspi_exit_realtime(qcfg);
  uint32_t rx_tone0 = goertzel_discriminate(g_afsk_rx, AFSK_RX_NSAMPS); // expect 1 (MARK)

  // Tone 1 (TB injects Bell 202 SPACE when uo_out[3]==1 & uo_out[2] rises #2)
  qcfg = qspi_enter_realtime();
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}
  afsk_cpop_rx_hot(g_afsk_rx, AFSK_RX_NSAMPS);
  bio_write(0x00u);
  qspi_exit_realtime(qcfg);
  uint32_t rx_tone1 = goertzel_discriminate(g_afsk_rx, AFSK_RX_NSAMPS); // expect 0 (SPACE)

  roi_stop();

  if (rx_tone0 != 1u || rx_tone1 != 0u) return 7;

  // Emit verified telemetry over HW UART TX before crt0 emits final 0xAA:
  //   [0x72, ICAO_hi, ICAO_mid, ICAO_lo, adc_hi, adc_lo, (rx_tone0<<1)|rx_tone1]
  uart_tx_byte(0x72u);
  uart_tx_byte((uint8_t)((icao >> 16) & 0xFFu));
  uart_tx_byte((uint8_t)((icao >> 8) & 0xFFu));
  uart_tx_byte((uint8_t)(icao & 0xFFu));
  uart_tx_byte((uint8_t)((adc_res >> 8) & 0xFFu));
  uart_tx_byte((uint8_t)(adc_res & 0xFFu));
  uart_tx_byte((uint8_t)((rx_tone0 << 1) | rx_tone1)); // expect 0x02 (Mark=1, Space=0)
  return 0;
}
