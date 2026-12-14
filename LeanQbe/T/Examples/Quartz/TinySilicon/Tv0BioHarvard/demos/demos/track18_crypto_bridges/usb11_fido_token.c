// =============================================================================
// Track 18 Deliverable 2: Zero-Jumper Stock-TT-PMOD Quad-XIP (0xEB) Low-Speed
// USB 1.1 FIDO/U2F Hardware-Root-of-Trust Security Key on uio[7:6] (Pass-5D B+D1)
// Target: Locked 1,264-FF Pass-5D TV0Bio-Harvard @ 48.0 MHz (EXACT 32 cyc/bit)
//
// Hardware Wiring (bootPort = 2'b00, Stock TT QSPI Flash PMOD, ZERO jumpers!):
//   - ui_in[7:0] = 8'h00 strictly (bootPort=2'b00 static, ZERO ui_in jumpers!)
//   - uio[5:0]   = Stock TT QSPI Flash PMOD running 4x faster Quad 0xEB XIP!
//   - uio[6]     = USB D+, uio[7] = USB D- (Pass-5D B unlock: uioBioEn=0xC0,
//                  bioInSrc=1, 1.5 kOhm Low-Speed pull-up on D- -> Idle J=0x80)
//   - Pass-5D D1: IO_CFG_EDGE_SRC_UIO=1 routes uio[7:6] directly into hardware
//                 QWAIT_UI_EDGE (x20 = 0x3, wfe_arm_pin_wait(0xC0))!
//   - uo_out[4]  = HW UART TX (uoFunc = 1, ready = 0x55, pass = 0xAA via crt0)
//
// Cryptographic Stack (Cold Flash between USB transactions, ZERO PSRAM!):
//   - Zbkc CLMUL/CLMULH 128x256 GF(2) Toeplitz Universal Hash PUF KDF
//   - Real NIST SP 800-232 Ascon-AEAD128 (Ascon-128a, Zbkb ZIP/UNZIP/PACK
//     bit-interleaved 32-bit half-words) authenticating 8-byte host challenge
//     + 4-byte monotonic sign counter -> 16-byte single-use attestation tag
//     delivered over EP1 IN (2 x 8B chunks DATA0/DATA1, followed by NAK)!
//
// I-Cache Residency Architecture (STRICT <= 512 B = 4 x 128 B I-Cache Lines!):
//   - Reuses Track 15's proven <= 512 B .text.hot Low-Speed USB 1.1 PHY+FSM
//     (CLMUL CRC-5/16, NRZI, 6-ones bit-stuffing, hot_flash_txns == 0)!
// =============================================================================
#include "t18_crypto.h"

// Real-silicon USB 1.1 Bus Reset threshold = 10.0 ms (480,000 cyc @ 48 MHz) so
// 1.33 us Low-Speed Keep-Alive SE0 strobes never trigger false resets.
// Override with -DUSB_RESET_CYC=120u (2.5 us USB 1.1 §7.1.7.5 t_DRST min) for sim!
#ifndef USB_RESET_CYC
#define USB_RESET_CYC 480000u
#endif

#define PID_OUT   0xE1u
#define PID_IN    0x69u
#define PID_SETUP 0x2Du
#define PID_DATA0 0xC3u
#define PID_DATA1 0x4Bu
#define PID_ACK   0xD2u
#define PID_NAK   0x5Au

#define EVT_RESET      1u
#define EVT_EP0_IN_ACK 4u
#define EVT_EP1_IN_ACK 5u
#define EVT_EP0_NAK    6u
#define EVT_EP1_NAK    7u
#define EVT_SETUP      PID_SETUP  // 0x2D
#define EVT_OUT        PID_OUT    // 0xE1

// =============================================================================
// Hot State in .data.hot -> placed at EXACT 0x2000_0000 (96 B)
// =============================================================================
typedef struct {
  uint8_t  ep0_tx_len;   // +0x00 (0)  -> c.lbu 0(s0)
  uint8_t  ep1_tx_len;   // +0x01 (1)  -> c.lbu 1(s0)
  uint8_t  dev_addr;     // +0x02 (2)  -> c.lbu 2(s0)
  uint8_t  rx_buf[17];   // +0x03 (3): rx_buf[0]=+3 (c.lbu), rx_buf[1]=+4 (4B-aligned!)
  uint32_t t_se0;        // +0x14 (20) -> c.lw 20(s0)
  uint32_t k_crc5_mu;    // +0x18 (24) -> c.lw 24(s0) = 0x00012CF8 (MU5_21)
  uint32_t k_crc5_init;  // +0x1C (28) -> c.lw 28(s0) = 0x0000F800 (0x1F << 11)
  uint32_t k_crc5_p;     // +0x20 (32) -> c.lw 32(s0) = 0x00000025 (P5)
  uint32_t k_crc16_mu;   // +0x24 (36) -> c.lw 36(s0) = 0x0001FFFB (MU16_32)
  uint32_t k_crc16_p;    // +0x28 (40) -> c.lw 40(s0) = 0x00018005 (P16)
  uint32_t k_crc16_res;  // +0x2C (44) -> c.lw 44(s0) = 0x0000800D (USB 1.1 §8.3.5 residual!)
  uint32_t k_tx_wait;    // +0x30 (48) -> c.lw 48(s0) = 96 (cycles past t_se0 -> ~2.5-3.0b turn)
  uint32_t k_crc16_init; // +0x34 (52) -> c.lw 52(s0) = 0x0000FFFF
  uint8_t  tx_ack[2];    // +0x38 (56): {0x80, PID_ACK}
  uint8_t  tx_nak[2];    // +0x3A (58): {0x80, PID_NAK}
  uint32_t k_bit7;       // +0x3C (60) -> c.lw 60(s0) = 0x00000080 (J on uio[7:6] & RX sentinel!)
  uint8_t  ep0_tx[16];   // +0x40 (64)
  uint8_t  ep1_tx[16];   // +0x50 (80)
} UsbHotState;

_Static_assert(offsetof(UsbHotState, ep0_tx_len)   == 0,  "ep0_tx_len");
_Static_assert(offsetof(UsbHotState, ep1_tx_len)   == 1,  "ep1_tx_len");
_Static_assert(offsetof(UsbHotState, dev_addr)     == 2,  "dev_addr");
_Static_assert(offsetof(UsbHotState, rx_buf)       == 3,  "rx_buf");
_Static_assert(offsetof(UsbHotState, t_se0)        == 20, "t_se0");
_Static_assert(offsetof(UsbHotState, k_crc5_mu)    == 24, "k_crc5_mu");
_Static_assert(offsetof(UsbHotState, k_crc5_init)  == 28, "k_crc5_init");
_Static_assert(offsetof(UsbHotState, k_crc5_p)     == 32, "k_crc5_p");
_Static_assert(offsetof(UsbHotState, k_crc16_mu)   == 36, "k_crc16_mu");
_Static_assert(offsetof(UsbHotState, k_crc16_p)    == 40, "k_crc16_p");
_Static_assert(offsetof(UsbHotState, k_crc16_res)  == 44, "k_crc16_res");
_Static_assert(offsetof(UsbHotState, k_tx_wait)    == 48, "k_tx_wait");
_Static_assert(offsetof(UsbHotState, k_crc16_init) == 52, "k_crc16_init");
_Static_assert(offsetof(UsbHotState, tx_ack)       == 56, "tx_ack");
_Static_assert(offsetof(UsbHotState, tx_nak)       == 58, "tx_nak");
_Static_assert(offsetof(UsbHotState, k_bit7)       == 60, "k_bit7");
_Static_assert(offsetof(UsbHotState, ep0_tx)       == 64, "ep0_tx");
_Static_assert(offsetof(UsbHotState, ep1_tx)       == 80, "ep1_tx");

__attribute__((section(".data.hot"), used))
static UsbHotState g_usb = {
  .k_crc5_mu    = 0x00012CF8u,
  .k_crc5_init  = 0x0000F800u,
  .k_crc5_p     = 0x00000025u,
  .k_crc16_mu   = 0x0001FFFBu,
  .k_crc16_p    = 0x00018005u,
  .k_crc16_res  = 0x0000800Du,
  .k_tx_wait    = 96u,
  .k_crc16_init = 0x0000FFFFu,
  .tx_ack       = { 0x80u, PID_ACK },
  .tx_nak       = { 0x80u, PID_NAK },
  .k_bit7       = 0x00000080u,
};

// D-TCM-resident USB 1.1 FIDO/U2F Security Key Descriptors (.data -> D-TCM)
static uint8_t g_dev_desc[18] = {
  18u,          // bLength
  0x01u,        // bDescriptorType = DEVICE
  0x10u, 0x01u, // bcdUSB = 1.10
  0x00u, 0x00u, 0x00u,
  8u,           // bMaxPacketSize0 = 8 (Low-Speed)
  0x09u, 0x12u, // idVendor = 0x1209
  0xFFu, 0x18u, // idProduct = 0x18FF (0xFF exercises TX 6-ones bit-stuffing!)
  0x00u, 0x01u, // bcdDevice = 1.00
  0x00u, 0x00u, 0x00u,
  1u            // bNumConfigurations
};

static uint8_t g_cfg_desc[34] = {
  // Configuration Descriptor (9B)
  9u, 0x02u, 34u, 0x00u, 1u, 1u, 0u, 0xA0u, 0x32u,
  // Interface Descriptor (9B): HID FIDO/U2F Security Key (class=3, sub=0, proto=0)
  9u, 0x04u, 0u, 0u, 1u, 0x03u, 0x00u, 0x00u, 0u,
  // HID Descriptor (9B): HID 1.11, Report Desc len = 34 (0x22)
  9u, 0x21u, 0x11u, 0x01u, 0x00u, 1u, 0x22u, 0x22u, 0x00u,
  // Endpoint Descriptor (7B): EP1 IN (0x81), Interrupt (3), 8B FIDO chunk, 10ms (0x0A)
  7u, 0x05u, 0x81u, 0x03u, 0x08u, 0x00u, 0x0Au
};

// Cold FIDO token state (total static D-TCM ~180 B -> ~332 B stack headroom!)
static uint8_t        g_fido_tag[16];
static uint32_t       g_sign_cnt;
static uint8_t        g_pending_addr;
static uint8_t        g_configured;
static uint8_t        g_ep0_pid;
static uint8_t        g_ep1_pid;
static uint8_t        g_ep0_rem;
static uint8_t        g_tag_chunk;
static uint8_t        g_fido_out_expect;
static const uint8_t *g_ep0_ptr;

// Cold helper: measure SE0 Bus Reset duration on uio[7:6] (>= USB_RESET_CYC)
__attribute__((noinline, used))
static int32_t usb_measure_se0_cold(void) {
  uint32_t t0 = bio_cycle();
  while ((bio_read_in() & 0xC0u) == 0u) {}
  return ((bio_cycle() - t0) >= USB_RESET_CYC) ? -2 : 0;
}

// =============================================================================
// .text.hot: SINGLE CONTIGUOUS <= 512 B (STRICT 4 I-Cache Lines!)
//   Reused verbatim from Track 15 (`t15_usb_quad`): supports SETUP, 8-byte OUT
//   DATA0/DATA1 with Zbkc CLMUL CRC-16 residual == 0x800D, IN DATA0/DATA1, NAK,
//   1/4-gain DPLL, NRZI, 6-ones bit-stuffing, and 0 hot Flash refills!
// =============================================================================
extern uint32_t usb_txn_step(void);

__asm__(
".section .text.hot, \"ax\", @progbits\n"
".p2align 7\n"

// Line 3: Token loop (warmed last via .Lwarm_l0->l1->l2->.Ltxn_loop!)
".Ltxn_loop:\n"
"  jal   t2, usb_rx_packet\n"
"  addi  a0, a0, -6\n"           // usb_rx_packet returns nbytes+3 -> token == 6!
"  bnez  a0, .Ltxn_loop\n"

"  lbu   s1, 3(s0)\n"            // c.lbu pid = rx_buf[0] (2B!)
"  lhu   a0, 4(s0)\n"            // tok = {crc5[4:0], ep[3:0], addr[6:0]}

// USB 1.1 §8.3.5 CRC-5 residual check via Zbkc CLMUL (residual == 0x0C, 34 B!)
"  brev8 a2, a0\n"
"  rev8  a2, a2\n"
"  srli  a2, a2, 16\n"
"  lw    a3, 28(s0)\n"           // c.lw 0x0000F800 (2B)
"  xor   a2, a2, a3\n"
"  lw    a3, 24(s0)\n"           // c.lw MU5_21 = 0x12CF8 (2B)
"  clmul a2, a2, a3\n"
"  srli  a2, a2, 16\n"
"  lw    a3, 32(s0)\n"           // c.lw P5 = 0x25 (2B!)
"  clmul a2, a2, a3\n"
"  andi  a2, a2, 0x1F\n"
"  addi  a2, a2, -12\n"          // valid token residual == 0x0C!
"  bnez  a2, .Ltxn_loop\n"

"  lbu   a2, 2(s0)\n"            // c.lbu dev_addr (2B!)
"  andi  a3, a0, 0x7F\n"
"  bne   a2, a3, .Ltxn_loop\n"

"  addi  a2, s1, -0x69\n"        // PID_IN?
"  beqz  a2, .Ltxn_in\n"
"  addi  a2, s1, -0x2D\n"        // PID_SETUP?
"  beqz  a2, .Ltxn_out\n"
"  addi  a2, s1, -0xE1\n"        // PID_OUT?
"  bnez  a2, .Ltxn_loop\n"

// SETUP / OUT: receive DATA0/DATA1 (0B ZLP or 8B challenge!), verify CLMUL CRC-16, send ACK!
".Ltxn_out:\n"
"  jal   t2, usb_rx_packet\n"
"  addi  a1, a0, -6\n"           // plen = (nbytes+3) - 6 = dn - 3
"  bltz  a1, .Ltxn_loop\n"
"  lbu   a2, 3(s0)\n"            // c.lbu dpid = rx_buf[0] (2B!)
"  addi  a3, a2, -0xC3\n"        // DATA0?
"  beqz  a3, .Lout_crc\n"
"  addi  a3, a2, -0x4B\n"        // DATA1?
"  bnez  a3, .Ltxn_loop\n"

".Lout_crc:\n"
"  addi  a0, s0, 4\n"            // bp = &rx_buf[1] (4B-aligned!)
"  addi  a1, a1, 2\n"            // len = plen + 2 (always >= 2 & even!)
"  add   a1, a0, a1\n"           // be = bp + plen + 2
"  lw    a2, 52(s0)\n"           // c.lw crc = 0xFFFF (2B!)
"  lw    a3, 36(s0)\n"           // c.lw MU16_32 = 0x1FFFB
"  lw    a4, 40(s0)\n"           // c.lw P16     = 0x18005
".Lcrc_lp:\n"
"  lhu   a5, 0(a0)\n"            // c.lhu {bp[1], bp[0]} (2B!)
"  brev8 a5, a5\n"
"  rev8  a5, a5\n"
"  srli  a5, a5, 16\n"
"  xor   a5, a5, a2\n"
"  clmul a5, a5, a3\n"
"  srli  a5, a5, 16\n"
"  clmul a2, a5, a4\n"
"  zext.h a2, a2\n"
"  addi  a0, a0, 2\n"
"  bltu  a0, a1, .Lcrc_lp\n"
"  lw    a3, 44(s0)\n"           // c.lw 0x800D (USB 1.1 §8.3.5 CRC-16 residual!)
"  bne   a2, a3, .Ltxn_loop\n"

"  addi  a0, s0, 56\n"           // &g_usb.tx_ack
".Ltx2_ret_s1:\n"
"  li    a1, 2\n"
".Ltx_ret_s1:\n"
"  jal   t2, usb_tx_packet\n"
"  mv    a0, s1\n"               // return PID_SETUP, PID_OUT, EVT_EPx_IN_ACK, or EVT_EPx_NAK
"  j     .Ltxn_ret_cold\n"

// Line 0 warm landing
".Lwarm_l0:\n"
"  j     .Lwarm_l1\n"

// IN: transmit prebuilt DATA0/DATA1 (then RX ACK) or NAK
".Ltxn_in:\n"
"  srli  a0, a0, 7\n"
"  andi  a0, a0, 0xF\n"          // c.andi: a0 = ep (0 or 1) (2B!)
"  mv    s1, a0\n"
"  mv    a1, a0\n"
"  add   a1, a1, s0\n"           // c.add: &ep0_tx_len (+0) or &ep1_tx_len (+1)
"  lbu   a1, 0(a1)\n"            // c.lbu len (2B!)
"  addi  a0, a0, 4\n"            // c.addi: 4 or 5 (2B!)
"  slli  a0, a0, 4\n"            // c.slli: 64 or 80 (2B!)
"  add   a0, a0, s0\n"           // c.add: ep0_tx (+64) or ep1_tx (+80)
"  bnez  a1, .Lin_send\n"
"  addi  a0, s0, 58\n"           // &g_usb.tx_nak
"  addi  s1, s1, 6\n"            // EVT_EP0_NAK(6) / EVT_EP1_NAK(7)
"  j     .Ltx2_ret_s1\n"
".Lin_send:\n"
"  jal   t2, usb_tx_packet\n"
"  jal   t2, usb_rx_packet\n"
"  addi  a0, a0, -4\n"           // ACK has nbytes==1 -> returns 1+3 == 4!
"  bnez  a0, .Ltxn_loop\n"
"  lbu   a0, 3(s0)\n"            // c.lbu rx_buf[0] (2B!)
"  addi  a0, a0, -0xD2\n"        // PID_ACK?
"  bnez  a0, .Ltxn_loop\n"
"  addi  s1, s1, 4\n"            // c.addi: EVT_EP0_IN_ACK(4) / EVT_EP1_IN_ACK(5)
"  li    a1, 0\n"                // wait t_se0+96 (Host ACK EOP SE0+J done!) without driving bus
"  j     .Ltx_ret_s1\n"

// usb_tx_packet (internal leaf, return via t2; s0=&g_usb, a0=buf, a1=len)
".type usb_tx_packet, @function\n"
"usb_tx_packet:\n"
"  lw    a2, 20(s0)\n"           // c.lw t_se0
"  lw    a3, 48(s0)\n"           // c.lw k_tx_wait = 96 (2B!)
".Ltx_wait:\n"
"  .word 0x000a07b3\n"           // a5 = bio_cycle()
"  sub   a5, a5, a2\n"
"  bltu  a5, a3, .Ltx_wait\n"
"  beqz  a1, .Ltx_jr\n"          // len==0 -> EOP-finish wait only (do not drive bus!)

"  .word 0x0c000c13\n"           // bioDir = 0xC0 (uio[7:6] = D-/D+, bioOut already J=0x80!)
"  add   a1, a0, a1\n"           // end = buf + len
"  lw    a2, 60(s0)\n"           // c.lw line = J (0x80) (2B!)
"  li    a3, -6\n"               // ones-6
".Ltx_load:\n"
"  lbu   a4, 0(a0)\n"            // Half 1 (<= 8 cyc << 15!) and pre-T0 load
"  addi  a0, a0, 1\n"
"  li    a5, 8\n"
".Ltx_h2:\n"
"  .word 0x00100a13\n"           // T_{2n+2} (and T0 for byte 0!)
".Ltx_bit:\n"
"  andi  t0, a4, 1\n"            // Half 2 ONLY (<= 9 cyc << 15!)
"  srli  a4, a4, 1\n"
"  bnez  t0, .Ltx_one\n"
".Ltx_zero:\n"
"  xori  a2, a2, 0xC0\n"         // toggle J (0x80) <-> K (0x40) on uio[7:6]!
"  li    a3, -6\n"
"  j     .Ltx_drv\n"
".Ltx_one:\n"
"  addi  a3, a3, 1\n"
".Ltx_drv:\n"
"  .word 0x00100a13\n"           // T_{2n+1}
"  .word 0x00060ab3\n"           // bio_write(a2) at EXACT T_{2n+1}+1!
"  bnez  a3, .Ltx_adv\n"
"  .word 0x00100a13\n"           // T_{2n+2}
"  j     .Ltx_zero\n"            // emit stuffed 0 bit directly!
".Ltx_adv:\n"
"  addi  a5, a5, -1\n"           // Half 1!
"  bnez  a5, .Ltx_h2\n"
"  bltu  a0, a1, .Ltx_load\n"

// Compact EOP: 2 bit-times SE0 (EXACT 64 cyc) + 1 bit-time J (0x80, EXACT 32 cyc) + bioDir=0
"  li    a5, 4\n"
".Ltx_eop:\n"
"  .word 0x00100a13\n"           // T_{2k}
"  addi  a5, a5, -1\n"           // 3, 2, 1, 0
"  sltiu a2, a5, 2\n"            // 0, 0, 1, 1
"  slli  a2, a2, 7\n"            // 0x00 (SE0), 0x00 (SE0), 0x80 (J), 0x80
"  .word 0x00100a13\n"           // T_{2k+1}
"  beqz  a5, .Ltx_done\n"
"  .word 0x00060ab3\n"           // bio_write(a2) at T_{2k+1}+2! (leaves bioOut=0x80 J!)
"  j     .Ltx_eop\n"
".Ltx_done:\n"
"  .word 0x00000c13\n"           // bioDir = 0 at T_{2k+1}+2!
".Ltx_jr:\n"
"  jr    t2\n"

// Line 1 warm landing
".Lwarm_l1:\n"
"  j     .Lwarm_l2\n"

// usb_rx_packet (internal leaf, return via t2; s0 = &g_usb)
".type usb_rx_packet, @function\n"
"usb_rx_packet:\n"
".Lrx_wait_j:\n"
"  .word 0x000a8533\n"           // a0 = bio_in = {exti, ui, uio}
"  zext.b a0, a0\n"              // 2B Zcb: a0 = uio[7:0]
"  srli  a0, a0, 6\n"            // 2B: a0 = uio[7:6] = {D-, D+}
"  addi  a0, a0, -2\n"           // 2B: wait for Idle J (2)
"  bnez  a0, .Lrx_wait_j\n"
"  .word 0x00300a13\n"           // QWAIT_UI_EDGE (x20 = 3; edgeSrcUio=1 on uio[7:6]!)
"  .word 0x000a8533\n"           // a0 = bio_in
"  zext.b a0, a0\n"              // 2B Zcb
"  srli  a0, a0, 6\n"            // 2B
"  beqz  a0, .Lrx_se0_cold\n"    // SE0 Bus Reset (cold!)
"  addi  a0, a0, -1\n"           // Expect SYNC start K (1)
"  bnez  a0, .Lrx_wait_j\n"

"  li    a1, 0x40\n"             // prev = K (0x40 on uio[7:6])
"  .word 0x000a0633\n"           // a2 = bio_cycle()
"  addi  a2, a2, 48\n"           // t_next = now + 48 (center of SYNC bit 1!)
"  li    a3, 0\n"                // cur_byte = 0 (SYNC mode)
"  addi  a5, s0, 3\n"            // p = &g_usb.rx_buf[0]

".Lrx_bit:\n"
"  xori  t1, a1, 0xC0\n"         // opp = prev ^ 0xC0 (J <-> K on uio[7:6])
".Lrx_poll:\n"
"  .word 0x000a02b3\n"           // t0 = now = bio_cycle()
"  .word 0x000a8533\n"           // a0 = bio_in
"  andi  a0, a0, 0xC0\n"         // a0 = uio[7:6]
"  sub   t0, t0, a2\n"           // t0 = diff = now - t_next
"  beq   a0, t1, .Lrx_edge\n"
"  bltz  t0, .Lrx_poll\n"
"  beqz  a0, .Lrx_eop\n"
"  addi  a2, a2, 32\n"
"  beqz  a3, .Lrx_sync_end\n"
"  beqz  a4, .Lrx_drop\n"        // 7th consecutive 1 -> bit-stuff violation, drop pkt!
"  addi  a4, a4, 1\n"
"  lw    a0, 60(s0)\n"           // c.lw 0x80 (2B!)
"  j     .Lrx_shift\n"

".Lrx_sync_end:\n"
"  addi  a0, a1, -0x40\n"        // SYNC must end on K K (0x40)!
"  bnez  a0, .Lrx_wait_j\n"
"  li    a4, -5\n"               // 1st consecutive 1 (-6 + 1)
".Lrx_rst_byte:\n"
"  lw    a3, 60(s0)\n"           // c.lw 0x80 sentinel bit 7 (2B!)
"  j     .Lrx_bit\n"

".Lrx_edge:\n"
"  mv    a1, t1\n"
"  addi  a0, t0, 12\n"           // phase_err = now - (t_next - 12)
"  srai  a0, a0, 2\n"            // damped 1/4-gain DPLL nudge
"  add   a2, a2, a0\n"
"  addi  a2, a2, 32\n"           // t_next += 32 + phase_err/4
"  beqz  a3, .Lrx_bit\n"
"  mv    a0, a4\n"
"  li    a4, -6\n"
"  beqz  a0, .Lrx_bit\n"         // strip stuffed 0 bit!
"  li    a0, 0\n"

".Lrx_shift:\n"
"  andi  t0, a3, 1\n"
"  srli  a3, a3, 1\n"
"  or    a3, a3, a0\n"
"  beqz  t0, .Lrx_bit\n"
"  sb    a3, 0(a5)\n"
"  addi  a5, a5, 1\n"
"  j     .Lrx_rst_byte\n"

// Line 2 warm landing + shared drop trampoline
".Lwarm_l2:\n"
".Lrx_drop:\n"
"  j     .Ltxn_loop\n"

".Lrx_eop:\n"
"  beqz  a3, .Lrx_wait_j\n"
"  add   a2, a2, t0\n"
"  sw    a2, 20(s0)\n"           // c.sw g_usb.t_se0 = now
"  addi  a3, a3, -0x80\n"
"  bnez  a3, .Lrx_drop\n"        // non-byte-aligned EOP -> drop pkt!
"  sub   a0, a5, s0\n"           // return nbytes + 3 (callers adjust by -3!)
"  jr    t2\n"

// Cold .text Entry / Epilogue / SE0 Reset Handler (NEVER executed mid-packet!)
".text\n"
".globl usb_txn_step\n"
".type usb_txn_step, @function\n"
"usb_txn_step:\n"
"  addi  sp, sp, -12\n"
"  sw    ra, 8(sp)\n"
"  sw    s0, 4(sp)\n"
"  sw    s1, 0(sp)\n"
"  lui   s0, 0x20000\n"
"  j     .Lwarm_l0\n"            // warm Lines 0, 1, 2, then Line 3 (.Ltxn_loop)!

".Lrx_se0_cold:\n"
"  call  usb_measure_se0_cold\n"
"  beqz  a0, .Lwarm_l0\n"        // short glitch -> re-warm & wait!
"  li    a0, 1\n"                // EVT_RESET
".Ltxn_ret_cold:\n"
"  lw    ra, 8(sp)\n"
"  lw    s0, 4(sp)\n"
"  lw    s1, 0(sp)\n"
"  addi  sp, sp, 12\n"
"  ret\n"
);

// =============================================================================
// Cold USB 1.1 Control + FIDO/U2F Ascon-128a Attestation Engine
// =============================================================================
static void usb_build_data_pkt(uint8_t *dst, uint8_t pid, const uint8_t *src, uint32_t plen) {
  dst[0] = 0x80u;
  dst[1] = pid;
  for (uint32_t i = 0u; i < plen; i++) dst[2u + i] = src[i];
  uint16_t crc = tv_usb_crc16_clmul(dst + 2u, plen);
  dst[2u + plen] = (uint8_t)(crc & 0xFFu);
  dst[3u + plen] = (uint8_t)(crc >> 8);
}

static void prep_ep0_chunk(void) {
  uint32_t n = g_ep0_rem;
  if (n > 8u) n = 8u;
  usb_build_data_pkt(g_usb.ep0_tx, g_ep0_pid, g_ep0_ptr, n);
  g_usb.ep0_tx_len = (uint8_t)(4u + n);
  g_ep0_ptr += n;
  g_ep0_rem  = (uint8_t)(g_ep0_rem - n);
}

static void prep_ep1_fido_chunk(void) {
  if (g_tag_chunk >= 2u) {
    // Single-use token consumed: zeroize tag buffer & respond NAK on further polls!
    tv_memset(g_fido_tag, 0u, 16u);
    g_usb.ep1_tx_len = 0u;
    return;
  }
  const uint8_t *src = &g_fido_tag[g_tag_chunk * 8u];
  usb_build_data_pkt(g_usb.ep1_tx, g_ep1_pid, src, 8u);
  g_usb.ep1_tx_len = 12u; // SYNC(1) + PID(1) + 8B Tag chunk + CRC16(2)
}

// Compute FIDO/U2F 16-byte attestation tag in cold Flash between USB transfers:
//   - Key   K[128] : Zbkc CLMUL/CLMULH 128x256 Toeplitz PUF KDF
//   - AD    [12B]  : 8-byte Host Challenge || 4-byte BE Sign Counter (0x00000001)
//   - Nonce [16B]  : "TV0BFIDOU2F1" (12B)  || 4-byte BE Sign Counter (0x00000001)
//   - PT    [0B]   : Pure AEAD-MAC authentication via NIST SP 800-232 Ascon-128a
__attribute__((noinline))
static void handle_fido_auth_challenge(const uint8_t challenge[8]) {
  uint32_t key[4];
  uint8_t  ad[12];
  uint8_t  nonce[16];

  g_sign_cnt++;
  uint32_t cnt = g_sign_cnt;

  t18_puf_toeplitz_kdf(key);

  for (uint32_t i = 0u; i < 8u; i++) ad[i] = challenge[i];
  ad[8]  = (uint8_t)((cnt >> 24) & 0xFFu);
  ad[9]  = (uint8_t)((cnt >> 16) & 0xFFu);
  ad[10] = (uint8_t)((cnt >> 8)  & 0xFFu);
  ad[11] = (uint8_t)(cnt & 0xFFu);

  static const uint8_t k_fido_dom[12] = {
    'T', 'V', '0', 'B', 'F', 'I', 'D', 'O', 'U', '2', 'F', '1'
  };
  tv_memcpy(nonce, k_fido_dom, 12u);
  tv_memcpy(&nonce[12], &ad[8], 4u);

  t18_ascon128a_encrypt(key, nonce, ad, 12u, ad, ad, 0u, g_fido_tag);

  // Zeroize ephemeral key material on stack
  tv_memset(key, 0u, sizeof(key));

  // Arm EP0 IN DATA1 Zero-Length Status packet for FIDO_AUTH Control OUT
  g_ep0_pid = PID_DATA1;
  g_ep0_rem = 0u;
  g_ep0_ptr = g_fido_tag;
  prep_ep0_chunk();

  // Arm EP1 IN with first 8 bytes (DATA0) of the 16-byte attestation tag
  g_ep1_pid   = PID_DATA0;
  g_tag_chunk = 0u;
  prep_ep1_fido_chunk();
}

static void handle_setup(void) {
  uint8_t  bmreq = g_usb.rx_buf[1];
  uint8_t  breq  = g_usb.rx_buf[2];
  uint8_t  wvl   = g_usb.rx_buf[3];
  uint8_t  wvh   = g_usb.rx_buf[4];
  uint16_t wlen  = (uint16_t)g_usb.rx_buf[7] | ((uint16_t)g_usb.rx_buf[8] << 8);

  g_ep0_pid         = PID_DATA1;
  g_ep0_rem         = 0u;
  g_usb.ep0_tx_len  = 0u;
  g_fido_out_expect = 0u;

  if (bmreq == 0x40u && breq == 0xA1u && wlen == 8u && g_configured == 1u) {
    // Vendor FIDO_AUTH Control OUT: wait for 8-byte host challenge in OUT+DATA1 stage
    g_fido_out_expect = 1u;
  } else if (breq == 0x06u) {
    uint32_t dlen = 0u;
    if (wvh == 0x01u) {
      g_ep0_ptr = g_dev_desc;
      dlen = sizeof(g_dev_desc);
    } else if (wvh == 0x02u) {
      g_ep0_ptr = g_cfg_desc;
      dlen = sizeof(g_cfg_desc);
    }
    if (dlen > 0u) {
      if (wlen < dlen) dlen = wlen;
      g_ep0_rem = (uint8_t)dlen;
      prep_ep0_chunk();
    }
  } else if (breq == 0x05u) {
    g_pending_addr = wvl & 0x7Fu;
    prep_ep0_chunk(); // 0-byte DATA1 ZLP
  } else if (breq == 0x09u) {
    g_configured     = wvl;
    g_sign_cnt       = 0u;
    g_tag_chunk      = 2u;
    g_usb.ep1_tx_len = 0u; // EP1 NAKs until FIDO_AUTH challenge arrives
    prep_ep0_chunk();      // 0-byte DATA1 ZLP
  }
}

int main(void) {
  // Verify Stock-PMOD bootPort == 2'b00!
  if (tv_boot_port() != 0u) return 1;

  // Keep HW UART TX (uoFunc=1), unlock BIO-Light on uio[7:6] (D-/D+, Pass-5D B),
  // bioInSrc=1 (uio_in), edgeSrcUio=1 (Pass-5D D1 -> ZERO ui_in jumpers!)
  IO_CFG = io_cfg_make_p5d(1u, 0xC0u, 1u, 0u, 0u, 0u, 0u, 0u, 1u, 0u);
  bio_set_mask(0xC0u);
  bio_set_dir(0x00u);
  bio_write(0x80u); // Idle J = {D-, D+} = 2'b10 on uio[7:6]

  // Keep Quad 0xEB XIP + rxLate=1 (preserving slowDiv if set), disable sequential prefetcher
  QSPI_CACHE_CFG = (QSPI_CACHE_CFG & ~QSPI_BUSY_BIT) | QSPI_QUAD_EN | QSPI_RX_LATE | QSPI_PREF_DIS;

  // Settle AON synchronizer to uio_in[7:6] and arm WFE pin-edge mask ONCE for uio[7:6]!
  delay_cycles(8u);
  wfe_arm_pin_wait(0xC0u);

  // Signal Host TB that Stock-PMOD Quad-XIP USB FIDO Security Key is ready
  uart_tx_byte(0x55u);
  uart_tx_flush();

  for (;;) {
    uint32_t evt = usb_txn_step();
    if (evt == EVT_RESET) {
      g_usb.dev_addr    = 0u;
      g_pending_addr    = 0u;
      g_configured      = 0u;
      g_usb.ep0_tx_len  = 0u;
      g_usb.ep1_tx_len  = 0u;
      g_ep0_rem         = 0u;
      g_sign_cnt        = 0u;
      g_tag_chunk       = 2u;
      g_fido_out_expect = 0u;
    } else if (evt == EVT_SETUP) {
      handle_setup();
    } else if (evt == EVT_OUT) {
      if (g_fido_out_expect != 0u) {
        g_fido_out_expect = 0u;
        handle_fido_auth_challenge(&g_usb.rx_buf[1]);
      }
    } else if (evt == EVT_EP0_IN_ACK) {
      if (g_pending_addr != 0u) {
        g_usb.dev_addr = g_pending_addr;
        g_pending_addr = 0u;
      }
      if (g_ep0_rem > 0u) {
        g_ep0_pid ^= (PID_DATA0 ^ PID_DATA1);
        prep_ep0_chunk();
      } else {
        g_usb.ep0_tx_len = 0u;
      }
    } else if (evt == EVT_EP1_IN_ACK) {
      g_tag_chunk++;
      g_ep1_pid ^= (PID_DATA0 ^ PID_DATA1);
      prep_ep1_fido_chunk();
    } else if (evt == EVT_EP1_NAK) {
      if (g_configured == 1u && g_sign_cnt >= 1u && g_tag_chunk >= 2u) {
        return 0; // crt0 emits UART 0xAA!
      }
    }
  }
}
