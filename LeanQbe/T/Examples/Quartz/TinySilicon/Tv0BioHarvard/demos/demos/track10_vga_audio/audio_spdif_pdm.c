// =============================================================================
// Track 10 Deliverable 2: Digital Audio Suite @ 49.152 MHz (bootPort=2'b00)
//   Part A: 48.000 kHz IEC 60958 S/PDIF Bi-Phase Mark (BMC) TX (uo_out[0])
//           - Exact 6.144 Mbaud (8 cyc/half-bit = 162.76 ns, 0-cycle jitter!)
//           - Valid B/M/W preambles (11101000 / 11100010 / 11100100), 24-bit PCM,
//             V/U/C flags, Zbb CPOP even parity, Zbkc CLMUL prefix-XOR + Zbkb ZIP!
//           - 4 stereo frames = 8 subframes = 512 BMC half-bits, 0 Flash misses!
//   Part B: 3.072 MHz PDM MEMS Microphone RX (uo_out[1]=PDM_CLK, ui_in[0]=PDM_DATA)
//           - Exact 16 cyc/bit (8 HIGH / 8 LOW = 3.072 MHz, 0-cycle jitter via QWAIT_ALIGN16!)
//           - Captures 2 x 64-bit OSR windows (= 48.000 kHz PCM) & decimates via Zbb CPOP!
//   Part C: 48.000 kHz Stereo Philips I2S TX (uo_out[1]=BCLK, uo_out[2]=LRCLK, uo_out[3]=SDATA)
//           - Exact 3.072 MHz BCLK (16 cyc/bit = 8 LOW / 8 HIGH, 0-cycle jitter!)
//           - 2 stereo frames (32-bit slots, 1-BCLK Philips delay) carrying live
//             PDM-decimated PCM samples + known stereo test words (0x5A3C, 0xA5C3)!
// =============================================================================
#include "tv0bio.h"

// IEC 60958 S/PDIF preambles (preceding UI = 0, LSB-first wire order: bit 0 sent first):
//   B (Block start + Left):  1,1,1,0,1,0,0,0 -> 0b0001_0111 = 0x17
//   M (Left channel):        1,1,1,0,0,0,1,0 -> 0b0100_0111 = 0x47
//   W (Right channel):       1,1,1,0,0,1,0,0 -> 0b0010_0111 = 0x27
#define SPDIF_PRE_B  0x17u
#define SPDIF_PRE_M  0x47u
#define SPDIF_PRE_W  0x27u

// D-TCM buffers (static <= 512 B total; 0 PSRAM!):
//   g_spdif_bmc[17]: 8 subframes x 2 words (64 UI each) + 1 speculative lw pad = 68 B
//   g_pdm_words[4] : 2 x 64-bit OSR windows = 128 PDM bits = 16 B
//   g_i2s_slots[5] : 4 x 32-bit stereo slots (L0, R0, L1, R1) + 1 pad = 20 B
//   Total static D-TCM = 104 B (408 B headroom!)
static uint32_t g_spdif_bmc[17];
static uint32_t g_pdm_words[4];
static uint32_t g_i2s_slots[5];

// =============================================================================
// Zbkc CLMUL + Zbkb PACK/ZIP 16-bit Bi-Phase Mark (BMC) Encoder
//   Encodes 16 LSB-first data bits `d` starting from preceding UI level `prev_ui`
//   into 32 LSB-first BMC half-bits (bit 2*i = first UI, bit 2*i+1 = second UI):
//     bit '0': transition at start, NO mid-bit transition  -> (~p, ~p)
//     bit '1': transition at start, AND mid-bit transition -> (~p,  p)
// =============================================================================
static inline uint32_t bmc_encode16(uint32_t d16, uint32_t prev_ui) {
  uint32_t x  = (~d16) & 0xFFFFu;
  // GF(2) multiplication by 0xFFFF computes 16-bit parallel prefix-XOR in 8 cycles!
  uint32_t h1 = (rv_clmul(x, 0xFFFFu) & 0xFFFFu) ^ (prev_ui ? 0xFFFFu : 0u);
  uint32_t h0 = (h1 ^ d16) & 0xFFFFu;
  return rv_zip(rv_pack(h0, h1));
}

// Encode one 32-bit IEC 60958 subframe into 2 x 32-bit BMC words (64 half-bits).
// Uses Zbb CPOP (rv_cpop) for exact even parity over bits [31:4]!
static void spdif_encode_subframe(uint32_t *dst2, uint32_t preamble8, uint32_t pcm24,
                                  uint32_t v_flag, uint32_t u_flag, uint32_t c_flag) {
  uint32_t sub = ((pcm24 & 0xFFFFFFu) << 4) |
                 ((v_flag & 1u) << 28) |
                 ((u_flag & 1u) << 29) |
                 ((c_flag & 1u) << 30);
  // IEC 60958 bit 31: even parity across bits [31:4] via Zbb CPOP!
  uint32_t par = rv_cpop(sub >> 4) & 1u;
  sub |= (par << 31);

  // Bits [3:0] = 8-UI preamble (starts from UI=0, ends at UI=0)
  // Bits [15:4] = 12 data bits -> 24 BMC half-bits in bmc_lo[31:8]
  uint32_t bmc_d0 = bmc_encode16((sub >> 4) & 0xFFFu, 0u);
  uint32_t bmc_lo = (preamble8 & 0xFFu) | ((bmc_d0 & 0x00FFFFFFu) << 8);
  uint32_t mid_ui = (bmc_lo >> 31) & 1u;

  // Bits [31:16] = 16 data bits -> 32 BMC half-bits in bmc_hi[31:0] (ends at UI=0!)
  uint32_t bmc_hi = bmc_encode16(sub >> 16, mid_ui);

  dst2[0] = bmc_lo;
  dst2[1] = bmc_hi;
}

// =============================================================================
// HOT KERNEL 1 (Part A): Self-Warming Exact 6.144 Mbaud S/PDIF BMC TX (uo_out[0])
//   - Exact 8 cycles per BMC half-bit (162.76 ns, 0-cycle jitter across all 512 UI!)
//   - Pass 0 (t2=0): bioMask=0x00 (silent), executes 1 word (32 UI) warming lines!
//   - Pass 1 (t2=1): bioMask=0x01 (uo_out[0]), streams all 16 words (512 UI) with
//     ZERO Flash transactions (hot_flash_txns == 0)!
// =============================================================================
__attribute__((naked, noinline, section(".text.hot"), aligned(128)))
static void spdif_tx_512(const uint32_t *words __attribute__((unused)),
                         uint32_t nwords __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    "c.mv   t0, a0\n"                   // t0 = base ptr
    "c.mv   t1, a1\n"
    "c.slli t1, 2\n"                    // nwords * 4
    "c.add  t1, t0\n"                   // t1 = live end = base + nwords*4
    "c.li   t2, 0\n"                    // t2 = 0 (Pass 0 silent warm-up)
    "c.mv   a1, t0\n"
    "c.addi a1, 4\n"                    // Pass 0 end = base + 4 (1 word = 32 UI)
    "c.nop\n"
    ".option norvc\n"
    ".word 0x00000c93\n"                // addi x25, x0, 0 -> bioMask = 0x00 (silent)
    ".Lspdif_pass:\n"
    "lw    a2, 0(a0)\n"                 // preload word 0 (a0 stays at &words[0]!)
    "li    a3, 31\n"                    // 31 inner bits + 1 unrolled reload bit = 32 UI/word
    ".Lspdif_bit:\n"
    "nop\n"                             // [cyc 7 of prev UI: balances bne tk(2)+nop(1) == bne nt+1insn+x21(+3)!]
    ".word 0x00060ab3\n"                // [cyc 0] add x21, a2, x0 -> uo_out[0] = a2[0]
    ".option rvc\n"
    "c.srli a2, 1\n"                    // [cyc 1]
    "c.addi a3, -1\n"                   // [cyc 2]
    "c.nop\n"                           // [cyc 3]
    "c.nop\n"                           // [cyc 4]
    ".option norvc\n"
    "bnez  a3, .Lspdif_bit\n"           // [cyc 5..6 tk -> nop(7) -> x21(8)! / cyc 5 nt -> addi(6) -> x21(8)!]
    "addi  a0, a0, 4\n"                 // [cyc 6 of bit 30 -> advance ptr! bit 30 = EXACT 8 cyc!]
    // Bit 31 (EXACT 8 cycles while loading next 32-bit BMC word from 3-cyc D-TCM!):
    ".word 0x00060ab3\n"                // [cyc 0] emit bit 31!
    "lw    a2, 0(a0)\n"                 // [cyc 1..3] 3-cyc D-TCM load
    "li    a3, 31\n"                    // [cyc 4]
    "bne   a0, a1, .Lspdif_bit\n"       // [cyc 5..6 tk -> nop(7) -> x21(8)! / cyc 5 nt -> nop(6) -> idle(8)!]
    "nop\n"                             // [cyc 6 of final UI 511]
    ".word 0x00000ab3\n"                // [cyc 8] return uo_out[0] to idle LOW (0) at EXACT 8 cyc!
    "bnez  t2, .Lspdif_ret\n"
    // Pass 0 -> Pass 1 transition (live S/PDIF stream!)
    ".option rvc\n"
    "c.li  t2, 1\n"
    "c.mv  a0, t0\n"
    "c.mv  a1, t1\n"
    "c.nop\n"
    ".option norvc\n"
    ".word 0x00100c93\n"                // addi x25, x0, 1 -> bioMask = 0x01 (uo_out[0] live!)
    "j     .Lspdif_pass\n"
    ".Lspdif_ret:\n"
    "ret\n"
    ".option pop\n"
  );
}

// =============================================================================
// HOT KERNEL 2 (Part B): Self-Warming Exact 3.072 MHz PDM MEMS Mic RX
//   - uo_out[1] = PDM_CLK (EXACT 16 cyc/bit = 8 HIGH / 8 LOW, 0-cycle jitter!)
//   - ui_in[0]  = PDM_DATA (sampled via x21[0] = uiSync2[0], 4 cyc after posedge)
//   - Pass 0 (t2=0): bioMask=0x00 (silent), runs 1 word (32 bits) into scratch
//   - Pass 1 (t2=1): bioMask=0x02 (uo_out[1]), captures 4 words (128 bits = 2x64 OSR)
// =============================================================================
__attribute__((naked, noinline, section(".text.hot"), aligned(4)))
static void pdm_rx_128(uint32_t *dst __attribute__((unused)),
                       uint32_t nwords __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    "c.mv   t0, a0\n"                   // t0 = dst base
    "c.mv   t1, a1\n"
    "c.slli t1, 2\n"
    "c.add  t1, t0\n"                   // t1 = live end = dst + nwords*4
    "c.li   t2, 0\n"                    // t2 = 0 (Pass 0 silent warm-up)
    "c.mv   a1, t0\n"
    "c.addi a1, 4\n"                    // Pass 0 end = dst + 4 (1 word)
    "c.nop\n"
    ".option norvc\n"
    ".word 0x00000c93\n"                // bioMask = 0x00 (silent)
    ".Lpdm_pass:\n"
    ".option rvc\n"
    "c.li   a2, 0\n"
    "c.li   a3, 31\n"                   // 31 inner bits + 1 unrolled store bit = 32 bits/word
    ".option norvc\n"
    ".Lpdm_bit:\n"
    "nop\n"                             // [T=15 of prev bit: balances tk(2)+nop(1) == nt+1insn+x21(+3)!]
    ".word 0x00200a93\n"                // [T=0] PDM_CLK = 1 (uo_out[1]=1)
    ".option rvc\n"
    "c.slli a2, 1\n"                    // [T=1] shift accumulator
    "c.addi a3, -1\n"                   // [T=2] bit count--
    ".option norvc\n"
    "nop\n"                             // [T=3] wait for uiSync2[0]
    ".word 0x000a8733\n"                // [T=4] add a4, x21, x0 -> sample uiSync2[0]!
    ".option rvc\n"
    "c.andi a4, 1\n"                    // [T=5] extract bit 0
    "c.or   a2, a4\n"                   // [T=6] pack bit into word
    ".option norvc\n"
    "nop\n"                             // [T=7]
    ".word 0x00000a93\n"                // [T=8] PDM_CLK = 0 (EXACT 8 cyc HIGH!)
    ".option rvc\n"
    "c.nop; c.nop; c.nop; c.nop\n"      // [T=9..12]
    ".option norvc\n"
    "bnez  a3, .Lpdm_bit\n"             // [T=13..14 tk -> nop(15) -> clk=1(16)! / T=13 nt -> nop(14) -> clk=1(16)!]
    "nop\n"                             // [T=14 of bit 30]
    // Bit 31 (EXACT 8 cyc HIGH + 8 cyc LOW = 16 cyc while storing 32-bit word!):
    ".word 0x00200a93\n"                // [T=0] PDM_CLK = 1
    ".option rvc\n"
    "c.slli a2, 1\n"                    // [T=1]
    "c.nop\n"                           // [T=2]
    ".option norvc\n"
    "nop\n"                             // [T=3]
    ".word 0x000a8733\n"                // [T=4] sample uiSync2[0]!
    ".option rvc\n"
    "c.andi a4, 1\n"                    // [T=5]
    "c.or   a2, a4\n"                   // [T=6]
    ".option norvc\n"
    "sw    a2, 0(a0)\n"                 // [T=7] store completed 32-bit word (1 cyc!)
    ".word 0x00000a93\n"                // [T=8] PDM_CLK = 0 (EXACT 8 cyc HIGH!)
    "addi  a0, a0, 4\n"                 // [T=9]
    "li    a3, 31\n"                    // [T=10]
    "nop\n"                             // [T=11]
    "bne   a0, a1, .Lpdm_bit\n"         // [T=12..14 tk -> nop(15) -> clk=1(16)!]
    "bnez  t2, .Lpdm_ret\n"
    // Pass 0 -> Pass 1 transition (live PDM capture!)
    ".option rvc\n"
    "c.li  t2, 1\n"
    "c.mv  a0, t0\n"
    "c.mv  a1, t1\n"
    "c.nop\n"
    ".option norvc\n"
    ".word 0x00200c93\n"                // bioMask = 0x02 (uo_out[1]=PDM_CLK live!)
    "j     .Lpdm_pass\n"
    ".Lpdm_ret:\n"
    "ret\n"
    ".option pop\n"
  );
}

// =============================================================================
// HOT KERNEL 3 (Part C): Self-Warming Exact 48.000 kHz Stereo Philips I2S TX
//   - uo_out[1] = BCLK  (EXACT 3.072 MHz = 16 cyc/bit = 8 LOW / 8 HIGH!)
//   - uo_out[2] = LRCLK/WS (0=Left, 1=Right; transitions 1 BCLK before MSB!)
//   - uo_out[3] = SDATA (MSB-first 32-bit slots, changes strictly on negedge BCLK!)
//   - Emits priming BCLK (WS=1, SD=0), 1-BCLK delay (WS=0, SD=0), then 4 x 32-bit
//     slots (L0, R0, L1, R1) with exact Philips 1-BCLK WS lead!
// =============================================================================
__attribute__((naked, noinline, section(".text.hot"), aligned(4)))
static void i2s_tx_stereo(const uint32_t *slots __attribute__((unused)),
                          uint32_t nslots __attribute__((unused))) {
  __asm__ volatile(
    ".option push\n"
    ".option rvc\n"
    "c.mv   t0, a0\n"                   // t0 = slots base
    "c.mv   t1, a1\n"
    "c.slli t1, 2\n"
    "c.add  t1, t0\n"                   // t1 = live end = slots + nslots*4
    "c.li   t2, 0\n"                    // t2 = 0 (Pass 0 silent warm-up)
    "c.mv   a1, t0\n"
    "c.addi a1, 4\n"                    // Pass 0 end = slots + 4 (1 slot)
    "c.nop\n"
    ".option norvc\n"
    ".word 0x00000c93\n"                // bioMask = 0x00 (silent)
    ".Li2s_pass:\n"
    // BCLK 0 (prime): WS=1 (bit2=4), SDATA=0 -> EXACT 8 LOW + 8 HIGH
    ".word 0x00400a93\n"                // [T=0] BCLK=0, WS=1, SD=0
    ".option rvc\n"
    "c.nop; c.nop; c.nop; c.nop\n"      // [T=1..4]
    "c.nop; c.nop\n"                    // [T=5..6]
    ".option norvc\n"
    "nop\n"                             // [T=7]
    ".word 0x00600a93\n"                // [T=8] BCLK=1, WS=1, SD=0
    "lw    a2, 0(a0)\n"                 // [T=9..11] 3-cyc preload slot 0 (L0; a0 stays at &slots[0])
    ".option rvc\n"
    "c.li   a3, 31\n"                   // [T=12] 31 inner bits + 1 unrolled LSB
    "c.li   a5, 0\n"                    // [T=13] ws_cur = 0 (Left)
    "c.nop; c.nop\n"                    // [T=14..15 -> EXACT 8 cyc HIGH!]
    ".option norvc\n"
    // BCLK 1 (1-BCLK Philips delay): WS=0, SDATA=0 -> EXACT 8 LOW + 8 HIGH
    ".word 0x00000a93\n"                // [T=0] BCLK=0, WS=0, SD=0 (WS 1->0 edge!)
    ".option rvc\n"
    "c.nop; c.nop; c.nop; c.nop\n"      // [T=1..4]
    "c.nop; c.nop\n"                    // [T=5..6]
    ".option norvc\n"
    "nop\n"                             // [T=7]
    ".word 0x00200a93\n"                // [T=8] BCLK=1, WS=0, SD=0
    "srli  a4, a2, 31\n"                // [T=9] prepare L0[31] (MSB)
    ".option rvc\n"
    "c.slli a4, 3\n"                    // [T=10] SDATA -> bit 3, WS=0, BCLK=0
    "c.nop; c.nop; c.nop; c.nop\n"      // [T=11..14] -> falls through .Li2s_bit: nop at T=15!
    ".option norvc\n"

    // Main 16-cyc BCLK loop (Bits 31..1: EXACT 8 LOW + 8 HIGH = 3.072 MHz, 0-cyc jitter!)
    ".Li2s_bit:\n"
    "nop\n"                             // [T=15 of prev BCLK]
    ".word 0x00070ab3\n"                // [T=0] BCLK=0, WS, SDATA
    ".option rvc\n"
    "c.slli a2, 1\n"                    // [T=1] shift next bit into MSB
    "c.addi a3, -1\n"                   // [T=2] a3 = 30..0
    "c.nop; c.nop; c.nop; c.nop\n"      // [T=3..6]
    ".option norvc\n"
    "nop\n"                             // [T=7]
    ".word 0x00276a93\n"                // [T=8] ori x21, a4, 2 -> BCLK=1 (EXACT 8 cyc LOW!)
    "srli  a4, a2, 31\n"                // [T=9]
    ".option rvc\n"
    "c.slli a4, 3\n"                    // [T=10]
    "c.or   a4, a5\n"                   // [T=11]
    ".option norvc\n"
    "bnez  a3, .Li2s_bit\n"             // [T=12..14 tk -> nop(15) -> BCLK=0(16)! / T=12 nt -> xori(13) -> BCLK=0(16)!]
    // Bit 1 -> 0 transition: flip WS in a4 1 BCLK before next slot MSB!
    "xori  a4, a4, 4\n"                 // [T=13] flip WS bit2 for Bit 0
    "nop\n"                             // [T=14 -> EXACT 8 cyc HIGH!]

    // Bit 0 (LSB of slot, unrolled: EXACT 8 LOW + 8 HIGH while reloading next slot!):
    ".word 0x00070ab3\n"                // [T=0] BCLK=0, flipped WS, SDATA=LSB!
    "addi  a0, a0, 4\n"                 // [T=1] advance ptr to next slot
    "lw    a2, 0(a0)\n"                 // [T=2..4] 3-cyc load next 32-bit slot from D-TCM!
    "xori  a5, a5, 4\n"                 // [T=5] flip ws_cur for next slot
    "li    a3, 31\n"                    // [T=6] reload 31 inner bits
    "nop\n"                             // [T=7]
    ".word 0x00276a93\n"                // [T=8] ori x21, a4, 2 -> BCLK=1 (EXACT 8 cyc LOW!)
    "srli  a4, a2, 31\n"                // [T=9]
    ".option rvc\n"
    "c.slli a4, 3\n"                    // [T=10]
    "c.or   a4, a5\n"                   // [T=11]
    ".option norvc\n"
    "bne   a0, a1, .Li2s_bit\n"         // [T=12..14 tk -> nop(15) -> BCLK=0(16)! / T=12 nt -> nop(13)+nop(14) -> idle(16)!]
    "nop\n"                             // [T=13 of final BCLK HIGH]
    "nop\n"                             // [T=14 of final BCLK HIGH]
    ".word 0x00000a93\n"                // [T=16] BCLK=0, WS=0, SDATA=0 (clean idle, EXACT 8 cyc HIGH!)
    "bnez  t2, .Li2s_ret\n"
    // Pass 0 -> Pass 1 transition (live I2S stream!)
    ".option rvc\n"
    "c.li  t2, 1\n"
    "c.mv  a0, t0\n"
    "c.mv  a1, t1\n"
    "c.nop\n"
    ".option norvc\n"
    ".word 0x00e00c93\n"                // bioMask = 0x0E (uo_out[3:1] live!)
    "j     .Li2s_pass\n"
    ".Li2s_ret:\n"
    "ret\n"
    ".option pop\n"
  );
}

int main(void) {
  // Verify bootPort == 2'b00 (Stock TT QSPI PMOD on uio[7:0], uo_out[3:0] free!)
  if (tv_boot_port() != 0u) return 1;

  // Ensure uo_out[3:0] start idle LOW (0x00), uoFunc=1 (HW UART TX on uo_out[4])
  bio_set_mask(0x0Fu);
  bio_write(0x00u);

  // =========================================================================
  // PART A: 48.000 kHz IEC 60958 S/PDIF BMC TX (4 stereo frames = 8 subframes)
  // =========================================================================
  static const uint32_t spdif_pcm[8] = {
    0x123456u, 0xABCDEFu,  // Frame 0: B (Left), M/W -> W (Right)
    0x55AA33u, 0xCC3355u,  // Frame 1: M (Left), W (Right)
    0x00FF00u, 0xFF00FFu,  // Frame 2: M (Left), W (Right)
    0x789ABCu, 0x13579Bu   // Frame 3: M (Left), W (Right)
  };
  for (uint32_t sf = 0u; sf < 8u; sf++) {
    uint32_t pre = (sf == 0u) ? SPDIF_PRE_B : ((sf & 1u) ? SPDIF_PRE_W : SPDIF_PRE_M);
    spdif_encode_subframe(&g_spdif_bmc[sf * 2u], pre, spdif_pcm[sf], 0u, 0u, 0u);
  }
  g_spdif_bmc[16] = 0u; // speculative lw pad

  uint32_t qsaved = qspi_enter_realtime();
  delay_cycles(8u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  roi_start();
  spdif_tx_512(g_spdif_bmc, 16u);
  roi_stop();

  qspi_exit_realtime(qsaved);
  delay_cycles(16u);

  // =========================================================================
  // PART B: 3.072 MHz PDM MEMS Mic RX (2 x 64-bit OSR windows) + Zbb CPOP
  // =========================================================================
  // Signal TB to arm PDM MEMS microphone model on ui_in[0]
  uart_tx_byte(0xB1u);
  uart_tx_flush();
  delay_cycles(32u);

  qsaved = qspi_enter_realtime();
  delay_cycles(8u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  pdm_rx_128(g_pdm_words, 4u);

  qspi_exit_realtime(qsaved);
  delay_cycles(16u);

  // Decimate 2 x 64-bit OSR windows to 48.000 kHz signed 16-bit PCM via Zbb CPOP!
  uint32_t ones0 = rv_cpop(g_pdm_words[0]) + rv_cpop(g_pdm_words[1]);
  uint32_t ones1 = rv_cpop(g_pdm_words[2]) + rv_cpop(g_pdm_words[3]);
  int16_t pcm0 = (int16_t)(((int32_t)ones0 - 32) * 1024); // expect ~+16384 (75% ones -> 48)
  int16_t pcm1 = (int16_t)(((int32_t)ones1 - 32) * 1024); // expect ~-16384 (25% ones -> 16)

  // Verify decimated amplitudes cleanly separate high (~75%) vs low (~25%) audio levels!
  if (ones0 < 44u || ones0 > 52u) return 2;
  if (ones1 < 12u || ones1 > 20u) return 3;

  // =========================================================================
  // PART C: 48.000 kHz Stereo Philips I2S TX (2 stereo frames = 4 x 32b slots)
  //   Frame 0: Left = live PDM pcm0 (+16384 = 0x4000), Right = live PDM pcm1 (-16384 = 0xC000)
  //   Frame 1: Left = 0x5A3C,                          Right = 0xA5C3
  // =========================================================================
  g_i2s_slots[0] = ((uint32_t)(uint16_t)pcm0) << 16;
  g_i2s_slots[1] = ((uint32_t)(uint16_t)pcm1) << 16;
  g_i2s_slots[2] = 0x5A3C0000u;
  g_i2s_slots[3] = 0xA5C30000u;
  g_i2s_slots[4] = 0u; // speculative lw pad

  // Signal TB to arm Philips I2S receiver on uo_out[3:1]
  uart_tx_byte(0xC1u);
  uart_tx_flush();
  delay_cycles(32u);

  qsaved = qspi_enter_realtime();
  delay_cycles(8u);
  while (QSPI_CACHE_CFG & QSPI_BUSY_BIT) {}

  i2s_tx_stereo(g_i2s_slots, 4u);

  qspi_exit_realtime(qsaved);
  bio_set_mask(0x0Fu);
  bio_write(0x00u);
  delay_cycles(16u);
  return 0;
}
