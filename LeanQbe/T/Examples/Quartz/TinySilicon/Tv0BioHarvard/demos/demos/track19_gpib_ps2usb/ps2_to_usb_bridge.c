// =============================================================================
// Track 19 Deliverable 1: Live Open-Drain PS/2 Keyboard -> Low-Speed USB 1.1
// HID Boot Keyboard Protocol Bridge (bootPort = 2'b01 Split Quad, ZERO jumpers!)
// Target: Locked 1,264-FF Pass-5D TV0Bio-Harvard @ 48.0 MHz (EXACT 32 cyc/USB bit)
//
// Hardware Wiring (bootPort = 2'b01 Split Quad Flash, ui_in = 8'h40 strictly!):
//   - ui_in[7:0] = 8'h40 strictly (bootPort=2'b01 static, ZERO ui_in[5:0] jumpers!)
//   - uo_out[0]  = Flash CS0#, uo_out[1] = Flash SCK, uo_out[2] = CS1#,
//     uio[3:0]   = Flash SD[3:0] (4x faster Quad 0xEB XIP, qspi_eb > 0!)
//   - uio[4]     = PS2_CLK  (strict open-drain with external pull-up; od_errs == 0!)
//   - uio[5]     = PS2_DATA (strict open-drain with external pull-up; od_errs == 0!)
//   - uio[6]     = USB D+, uio[7] = USB D- (1.5 kOhm LS pull-up on D- -> Idle J=0x80)
//   - Pass-5D D1: IO_CFG_EDGE_SRC_UIO=1 + bioInSrc=1 + uioBioEn=0xF0!
//     Switching WFE_PIN_MASK between 0x10 (PS2_CLK) and 0xC0 (USB D+/D-) uses
//     ZERO external jumpers!
//   - uo_out[4]  = HW UART TX (uoFunc = 1: 0x55 ready, 0x51 bridge armed, 0xAA PASS)
//
// I-Cache Architecture (STRICT <= 512 B = 4 x 128 B I-Cache Lines!):
//   - .text.hot (<= 512 B) holds the ENTIRE USB 1.1 Low-Speed PHY + Token/Data/
//     Handshake FSM + Zbkc CLMUL CRC-5/CRC-16 residual verifiers -> ZERO Flash
//     fetches (hot_flash_txns == 0) during ALL USB transactions!
//   - ps2_rx_event() lives in cold Quad-0xEB Flash (128B-aligned, self-warming)
//     and checks PS/2 odd parity via Zbb CPOP before translating Set-2 -> USB HID!
// =============================================================================
#include "tv0bio.h"

// Real-silicon USB 1.1 Bus Reset threshold = 10.0 ms (480,000 cyc @ 48 MHz).
// Override with -DUSB_RESET_CYC=120u (2.5 us t_DRST min) for fast RTL sim!
#ifndef USB_RESET_CYC
#define USB_RESET_CYC 480000u
#endif

// Real-silicon PS/2 clock half-period = 33.3 us (1600 cyc @ 48 MHz -> 15 kHz).
// Override with -DPS2_HALF_CYC=96u for fast RTL sim!
#ifndef PS2_HALF_CYC
#define PS2_HALF_CYC 1600u
#endif

// PS/2 listen window between USB HID EP1 IN polls (real silicon ~4 ms; sim ~240 us)
#ifndef PS2_WAIT_CYC
#define PS2_WAIT_CYC (PS2_HALF_CYC * 120u)
#endif

#define PS2_CLK_BIT   (1u << 4)  // uio[4]
#define PS2_DATA_BIT  (1u << 5)  // uio[5]
#define USB_PIN_MASK  0xC0u      // uio[7:6] = {D-, D+}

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
// Hot State in .data.hot -> placed at EXACT 0x2000_0000 (D-TCM)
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

// D-TCM-resident USB 1.1 HID Boot Keyboard Descriptors (ZERO Flash data reads!)
static uint8_t g_dev_desc[18] = {
  18u,          // bLength
  0x01u,        // bDescriptorType = DEVICE
  0x10u, 0x01u, // bcdUSB = 1.10
  0x00u, 0x00u, 0x00u,
  8u,           // bMaxPacketSize0 = 8 (Low-Speed)
  0x09u, 0x12u, // idVendor = 0x1209
  0xFFu, 0x19u, // idProduct = 0x19FF (0xFF exercises TX 6-ones bit-stuffing!)
  0x00u, 0x01u, // bcdDevice = 1.00
  0x00u, 0x00u, 0x00u,
  1u            // bNumConfigurations
};

static uint8_t g_cfg_desc[34] = {
  // Configuration Descriptor (9B)
  9u, 0x02u, 34u, 0x00u, 1u, 1u, 0u, 0xA0u, 0x32u,
  // Interface Descriptor (9B): HID Boot Keyboard (class=3, sub=1, proto=1)
  9u, 0x04u, 0u, 0u, 1u, 0x03u, 0x01u, 0x01u, 0u,
  // HID Descriptor (9B): HID 1.11, Report Desc len = 63 (0x3F -> 6 ones!)
  9u, 0x21u, 0x11u, 0x01u, 0x00u, 1u, 0x22u, 0x3Fu, 0x00u,
  // Endpoint Descriptor (7B): EP1 IN (0x81), Interrupt (3), 8B Boot Kbd, 10ms (0x0A)
  7u, 0x05u, 0x81u, 0x03u, 0x08u, 0x00u, 0x0Au
};

// PS/2 Set-2 Scan Code -> USB HID Usage ID Table (Flash .rodata, 0 B D-TCM!)
typedef struct {
  uint8_t set2;
  uint8_t hid;
} Set2MapEntry;

static const Set2MapEntry k_set2_to_hid[] = {
  { 0x1Cu, 0x04u }, // 'A'
  { 0x32u, 0x05u }, // 'B'
  { 0x21u, 0x06u }, // 'C'
  { 0x23u, 0x07u }, // 'D'
  { 0x24u, 0x08u }, // 'E'
  { 0x2Bu, 0x09u }, // 'F'
  { 0x34u, 0x0Au }, // 'G'
  { 0x33u, 0x0Bu }, // 'H'
  { 0x43u, 0x0Cu }, // 'I'
  { 0x3Bu, 0x0Du }, // 'J'
  { 0x42u, 0x0Eu }, // 'K'
  { 0x4Bu, 0x0Fu }, // 'L'
  { 0x3Au, 0x10u }, // 'M'
  { 0x31u, 0x11u }, // 'N'
  { 0x44u, 0x12u }, // 'O'
  { 0x4Du, 0x13u }, // 'P'
  { 0x15u, 0x14u }, // 'Q'
  { 0x2Du, 0x15u }, // 'R'
  { 0x1Bu, 0x16u }, // 'S'
  { 0x2Cu, 0x17u }, // 'T'
  { 0x3Cu, 0x18u }, // 'U'
  { 0x2Au, 0x19u }, // 'V'
  { 0x1Du, 0x1Au }, // 'W'
  { 0x22u, 0x1Bu }, // 'X'
  { 0x35u, 0x1Cu }, // 'Y'
  { 0x1Au, 0x1Du }, // 'Z'
  { 0x29u, 0x2Cu }, // Space
  { 0x5Au, 0x28u }, // Enter
};

static uint8_t g_pending_addr;
static uint8_t g_configured;
static uint8_t g_ep0_pid;
static uint8_t g_ep1_pid;
static uint8_t g_ep0_rem;
static uint8_t g_bridge_armed;
static uint8_t g_cur_key;
static uint8_t g_reports_sent;
static const uint8_t *g_ep0_ptr;

// Cold helper: measure SE0 Bus Reset duration on uio[7:6] (>= USB_RESET_CYC)
__attribute__((noinline, used))
static int32_t usb_measure_se0_cold(void) {
  uint32_t t0 = bio_cycle();
  while ((bio_read_in() & USB_PIN_MASK) == 0u) {}
  return ((bio_cycle() - t0) >= USB_RESET_CYC) ? -2 : 0;
}

// =============================================================================
// .text.hot: SINGLE CONTIGUOUS <= 512 B (STRICT 4 I-Cache Lines: [0x180..0x37F]!)
//   - Complete Low-Speed USB 1.1 PHY + Token/Data/Handshake FSM + Zbkc CLMUL
//     CRC-5 & CRC-16 residual checkers on uio[7:6] (D-/D+) with edgeSrcUio=1!
//   - Leaves uio[5:4] (PS/2 open-drain) untouched (bioDir[5:4]=0, bioOut[5:4]=0)!
//   -> 100.0% I-Cache HIT (hot_flash_txns == 0) across EVERY USB transaction!
// =============================================================================
extern uint32_t usb_txn_step(void);

__asm__(
".section .text.hot, \"ax\", @progbits\n"
".p2align 7\n"

// Line 3 [0x180..0x1FF]: Token loop (warmed last via .Lwarm_l0->l1->l2->.Ltxn_loop!)
".Ltxn_loop:\n"
"  jal   t2, usb_rx_packet\n"
"  addi  a0, a0, -6\n"           // usb_rx_packet returns nbytes+3 -> token == 6!
"  bnez  a0, .Ltxn_loop\n"

"  lbu   s1, 3(s0)\n"            // c.lbu pid = rx_buf[0] (2B!)
"  lhu   a0, 4(s0)\n"            // tok = {crc5[4:0], ep[3:0], addr[6:0]}

// USB 1.1 §8.3.5 CRC-5 residual check via Zbkc CLMUL (residual == 0x0C)
"  brev8 a2, a0\n"
"  rev8  a2, a2\n"
"  srli  a2, a2, 16\n"
"  lw    a3, 28(s0)\n"           // c.lw 0x0000F800
"  xor   a2, a2, a3\n"
"  lw    a3, 24(s0)\n"           // c.lw MU5_21 = 0x12CF8
"  clmul a2, a2, a3\n"
"  srli  a2, a2, 16\n"
"  lw    a3, 32(s0)\n"           // c.lw P5 = 0x25
"  clmul a2, a2, a3\n"
"  andi  a2, a2, 0x1F\n"
"  addi  a2, a2, -12\n"          // valid token residual == 0x0C!
"  bnez  a2, .Ltxn_loop\n"

"  lbu   a2, 2(s0)\n"            // c.lbu dev_addr
"  andi  a3, a0, 0x7F\n"
"  bne   a2, a3, .Ltxn_loop\n"

"  addi  a2, s1, -0x69\n"        // PID_IN?
"  beqz  a2, .Ltxn_in\n"
"  addi  a2, s1, -0x2D\n"        // PID_SETUP?
"  beqz  a2, .Ltxn_out\n"
"  addi  a2, s1, -0xE1\n"        // PID_OUT?
"  bnez  a2, .Ltxn_loop\n"

// SETUP / OUT: receive DATA0/DATA1, verify Zbkc CLMUL CRC-16 residual == 0x800D, send ACK!
".Ltxn_out:\n"
"  jal   t2, usb_rx_packet\n"
"  addi  a1, a0, -6\n"           // plen = (nbytes+3) - 6 = dn - 3
"  bltz  a1, .Ltxn_loop\n"
"  lbu   a2, 3(s0)\n"            // c.lbu dpid = rx_buf[0]
"  addi  a3, a2, -0xC3\n"        // DATA0?
"  beqz  a3, .Lout_crc\n"
"  addi  a3, a2, -0x4B\n"        // DATA1?
"  bnez  a3, .Ltxn_loop\n"

".Lout_crc:\n"
"  addi  a0, s0, 4\n"            // bp = &rx_buf[1] (4B-aligned!)
"  addi  a1, a1, 2\n"            // len = plen + 2 (always >= 2 & even!)
"  add   a1, a0, a1\n"           // be = bp + plen + 2
"  lw    a2, 52(s0)\n"           // c.lw crc = 0xFFFF
"  lw    a3, 36(s0)\n"           // c.lw MU16_32 = 0x1FFFB
"  lw    a4, 40(s0)\n"           // c.lw P16     = 0x18005
".Lcrc_lp:\n"
"  lhu   a5, 0(a0)\n"            // c.lhu {bp[1], bp[0]}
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

// Line 0 [0x200..0x27F] warm landing
".Lwarm_l0:\n"
"  j     .Lwarm_l1\n"

// IN: transmit prebuilt DATA0/DATA1 (then RX ACK) or NAK
".Ltxn_in:\n"
"  srli  a0, a0, 7\n"
"  andi  a0, a0, 0xF\n"          // c.andi: a0 = ep (0 or 1)
"  mv    s1, a0\n"
"  mv    a1, a0\n"
"  add   a1, a1, s0\n"           // &ep0_tx_len (+0) or &ep1_tx_len (+1)
"  lbu   a1, 0(a1)\n"            // c.lbu len
"  addi  a0, a0, 4\n"            // 4 or 5
"  slli  a0, a0, 4\n"            // 64 or 80
"  add   a0, a0, s0\n"           // ep0_tx (+64) or ep1_tx (+80)
"  bnez  a1, .Lin_send\n"
"  addi  a0, s0, 58\n"           // &g_usb.tx_nak
"  addi  s1, s1, 6\n"            // EVT_EP0_NAK(6) / EVT_EP1_NAK(7)
"  j     .Ltx2_ret_s1\n"
".Lin_send:\n"
"  jal   t2, usb_tx_packet\n"
"  jal   t2, usb_rx_packet\n"
"  addi  a0, a0, -4\n"           // ACK has nbytes==1 -> returns 1+3 == 4!
"  bnez  a0, .Ltxn_loop\n"
"  lbu   a0, 3(s0)\n"            // c.lbu rx_buf[0]
"  addi  a0, a0, -0xD2\n"        // PID_ACK?
"  bnez  a0, .Ltxn_loop\n"
"  addi  s1, s1, 4\n"            // EVT_EP0_IN_ACK(4) / EVT_EP1_IN_ACK(5)
"  li    a1, 0\n"                // wait t_se0+96 (Host ACK EOP SE0+J done!) without driving bus
"  j     .Ltx_ret_s1\n"

// -----------------------------------------------------------------------------
// usb_tx_packet (internal leaf, return via t2; s0=&g_usb, a0=buf, a1=len)
// Balanced 2x16-cyc QWAIT_ALIGN16 -> EXACT 32.00 cyc/bit on uio[7:6], NRZI + stuff + EOP
// Invariant: bioOut[7:6] is ALWAYS J (0x80), bioOut[5:4] ALWAYS 0 (PS/2 open-drain!)
// -----------------------------------------------------------------------------
".type usb_tx_packet, @function\n"
"usb_tx_packet:\n"
"  lw    a2, 20(s0)\n"           // c.lw t_se0
"  lw    a3, 48(s0)\n"           // c.lw k_tx_wait = 96
".Ltx_wait:\n"
"  .word 0x000a07b3\n"           // a5 = bio_cycle()
"  sub   a5, a5, a2\n"
"  bltu  a5, a3, .Ltx_wait\n"
"  beqz  a1, .Ltx_jr\n"          // len==0 -> EOP-finish wait only

"  .word 0x0c000c13\n"           // bioDir = 0xC0 (uio[7:6] ONLY; uio[5:4] Hi-Z!)
"  add   a1, a0, a1\n"           // end = buf + len
"  lw    a2, 60(s0)\n"           // c.lw line = J (0x80)
"  li    a3, -6\n"               // ones-6
".Ltx_load:\n"
"  lbu   a4, 0(a0)\n"
"  addi  a0, a0, 1\n"
"  li    a5, 8\n"
".Ltx_h2:\n"
"  .word 0x00100a13\n"           // T_{2n+2}
".Ltx_bit:\n"
"  andi  t0, a4, 1\n"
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
"  addi  a5, a5, -1\n"
"  bnez  a5, .Ltx_h2\n"
"  bltu  a0, a1, .Ltx_load\n"

// Compact EOP: 2 bit-times SE0 (EXACT 64 cyc) + 1 bit-time J (0x80, EXACT 32 cyc) + bioDir=0
"  li    a5, 4\n"
".Ltx_eop:\n"
"  .word 0x00100a13\n"
"  addi  a5, a5, -1\n"
"  sltiu a2, a5, 2\n"
"  slli  a2, a2, 7\n"            // 0x00 (SE0), 0x00 (SE0), 0x80 (J), 0x80
"  .word 0x00100a13\n"
"  beqz  a5, .Ltx_done\n"
"  .word 0x00060ab3\n"           // bio_write(a2) (leaves bioOut=0x80 J!)
"  j     .Ltx_eop\n"
".Ltx_done:\n"
"  .word 0x00000c13\n"           // bioDir = 0
".Ltx_jr:\n"
"  jr    t2\n"

// Line 1 [0x280..0x2FF] warm landing
".Lwarm_l1:\n"
"  j     .Lwarm_l2\n"

// -----------------------------------------------------------------------------
// usb_rx_packet (internal leaf, return via t2; s0 = &g_usb)
// Pass-5D D1: QWAIT_UI_EDGE (0x3) with edgeSrcUio=1 directly on uio[7:6] (ZERO jumpers!)
// -----------------------------------------------------------------------------
".type usb_rx_packet, @function\n"
"usb_rx_packet:\n"
".Lrx_wait_j:\n"
"  .word 0x000a8533\n"           // a0 = bio_in = {exti, ui, uio}
"  zext.b a0, a0\n"
"  srli  a0, a0, 6\n"            // a0 = uio[7:6] = {D-, D+}
"  addi  a0, a0, -2\n"           // wait for Idle J (2)
"  bnez  a0, .Lrx_wait_j\n"
"  .word 0x00300a13\n"           // QWAIT_UI_EDGE (x20 = 3; edgeSrcUio=1 on uio[7:6]!)
"  .word 0x000a8533\n"           // a0 = bio_in
"  zext.b a0, a0\n"
"  srli  a0, a0, 6\n"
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
"  andi  a0, a0, 0xC0\n"         // a0 = uio[7:6] (EXACT 18-cyc poll loop!)
"  sub   t0, t0, a2\n"           // t0 = diff = now - t_next
"  beq   a0, t1, .Lrx_edge\n"
"  bltz  t0, .Lrx_poll\n"
"  beqz  a0, .Lrx_eop\n"
"  addi  a2, a2, 32\n"
"  beqz  a3, .Lrx_sync_end\n"
"  beqz  a4, .Lrx_drop\n"        // 7th consecutive 1 -> bit-stuff violation, drop pkt!
"  addi  a4, a4, 1\n"
"  lw    a0, 60(s0)\n"           // c.lw 0x80
"  j     .Lrx_shift\n"

".Lrx_sync_end:\n"
"  addi  a0, a1, -0x40\n"        // SYNC must end on K K (0x40)!
"  bnez  a0, .Lrx_wait_j\n"
"  li    a4, -5\n"               // 1st consecutive 1 (-6 + 1)
".Lrx_rst_byte:\n"
"  lw    a3, 60(s0)\n"           // c.lw 0x80 sentinel bit 7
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

// Line 2 [0x300..0x37F] warm landing + shared drop trampoline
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

// =============================================================================
// Cold .text Entry / Epilogue / SE0 Reset Handler (NEVER executed mid-packet!)
// =============================================================================
".text\n"
".globl usb_txn_step\n"
".type usb_txn_step, @function\n"
"usb_txn_step:\n"
"  addi  sp, sp, -12\n"
"  sw    ra, 8(sp)\n"
"  sw    s0, 4(sp)\n"
"  sw    s1, 0(sp)\n"
"  lui   s0, 0x20000\n"
"  j     .Lwarm_l0\n"            // warm Lines 0, 1, 2, then Line 3 (.Ltxn_loop @ 0x180)!

".Lrx_se0_cold:\n"
"  call  usb_measure_se0_cold\n"
"  beqz  a0, .Lwarm_l0\n"        // short Keep-Alive SE0 -> re-warm & wait!
"  li    a0, 1\n"                // EVT_RESET
".Ltxn_ret_cold:\n"
"  lw    ra, 8(sp)\n"
"  lw    s0, 4(sp)\n"
"  lw    s1, 0(sp)\n"
"  addi  sp, sp, 12\n"
"  ret\n"
);

// =============================================================================
// Cold Open-Drain PS/2 Set-2 Receiver (128B-aligned, self-warming, Zbb CPOP!)
//   - Receives 1-byte Make or 2-byte Break (0xF0 + code) from uio[5:4]
//   - Uses WFE_PIN_MASK = 0x10 (uio[4] = PS2_CLK) via edgeSrcUio=1 (0 jumpers!)
//   - Uses Pass-5D QWAIT_UIO_HIGH (0xF, bioMask = 0x10) for CLK rising edge
//   - Verifies Start=0, Stop=1, and Odd Parity via Zbb CPOP (rv_cpop)!
//   - Returns: 0 = key event received, -1 = parity/framing error, -2 = idle timeout
// =============================================================================
__attribute__((noinline, aligned(128)))
static int ps2_rx_event(uint8_t *code_out, uint8_t *is_break_out, uint32_t timeout_cyc) {
  int res = -2;
  for (uint32_t live = 0u; live < 2u; live++) {
    uint8_t brk = 0u;
    uint32_t max_b = live ? 2u : 1u;
    for (uint32_t b = 0u; b < max_b; b++) {
      uint32_t t_arm = bio_cycle();
      uint32_t to = live ? (timeout_cyc + (PS2_HALF_CYC * 32u)) : 16u;
      wfe_arm_pin_wait_timeout(PS2_CLK_BIT, to);

      uint32_t frame = 0u;
      uint32_t nbits = live ? 11u : 1u;
      for (uint32_t i = 0u; i < nbits; i++) {
        while (live && ((bio_read_in() & PS2_CLK_BIT) != 0u)) {
          bio_qwait(QWAIT_UI_EDGE);
          if (i == 0u && ((bio_read_in() & PS2_CLK_BIT) != 0u) &&
              ((bio_cycle() - t_arm) >= timeout_cyc)) {
            return -2; // Clean timeout: no PS/2 keystroke in this listen window!
          }
        }
        frame |= (((bio_read_in() >> 5) & 1u) << i);
        while (live && ((bio_read_in() & PS2_CLK_BIT) == 0u)) {
          bio_qwait(QWAIT_UIO_HIGH);
        }
      }

      // Run Zbb CPOP odd parity check on BOTH passes so entire routine warms I-Cache!
      uint32_t word9 = (frame >> 1) & 0x1FFu;
      uint32_t bad = ((frame & 1u) != 0u) || (((frame >> 10) & 1u) != 1u) ||
                     ((rv_cpop(word9) & 1u) == 0u);
      uint8_t byte = (uint8_t)(word9 & 0xFFu);
      if (live) {
        if (bad) return -1;
        if (byte == 0xF0u && !brk) {
          brk = 1u;
          continue; // Catch following scan code byte immediately!
        }
        *code_out = byte;
        *is_break_out = brk;
        res = 0;
        break;
      }
    }
  }
  return res;
}

// =============================================================================
// Cold USB 1.1 Control & PS/2 -> HID Usage Translation State Machine
// =============================================================================
static uint8_t translate_set2_to_hid(uint8_t sc) {
  for (uint32_t i = 0u; i < (sizeof(k_set2_to_hid) / sizeof(k_set2_to_hid[0])); i++) {
    if (k_set2_to_hid[i].set2 == sc) return k_set2_to_hid[i].hid;
  }
  return 0u;
}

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

static void arm_ep1_kbd_report(uint8_t hid_key) {
  uint8_t rep[8];
  for (uint32_t i = 0u; i < 8u; i++) rep[i] = 0u;
  rep[2] = hid_key; // 8-byte HID Boot Keyboard Report: [mod, resv, key0..key5]
  usb_build_data_pkt(g_usb.ep1_tx, g_ep1_pid, rep, 8u);
  g_usb.ep1_tx_len = 12u; // SYNC(1) + PID(1) + 8B Report + CRC16(2)
}

static void handle_setup(void) {
  uint8_t breq  = g_usb.rx_buf[2];
  uint8_t wvl   = g_usb.rx_buf[3];
  uint8_t wvh   = g_usb.rx_buf[4];
  uint16_t wlen = (uint16_t)g_usb.rx_buf[7] | ((uint16_t)g_usb.rx_buf[8] << 8);

  g_ep0_pid = PID_DATA1;
  g_ep0_rem = 0u;
  g_usb.ep0_tx_len = 0u;

  if (breq == 0x06u) {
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
    g_configured = wvl;
    prep_ep0_chunk(); // 0-byte DATA1 ZLP
    if (g_configured == 1u) {
      g_ep1_pid        = PID_DATA0;
      g_usb.ep1_tx_len = 0u; // Initial EP1 IN poll MUST return NAK (no key pressed yet!)
      g_cur_key        = 0u;
      g_reports_sent   = 0u;
    }
  }
}

int main(void) {
  // 1. Verify Split Quad bootPort == 2'b01 (crt0.S already enabled Quad 0xEB!)
  if (tv_boot_port() != 1u) return 1;

  // 2. Keep Quad 0xEB + RX_LATE, disable sequential prefetcher so .text.hot stays resident!
  QSPI_CACHE_CFG = (QSPI_CACHE_CFG & ~QSPI_BUSY_BIT) | QSPI_PREF_DIS;

  // 3. Enable HW UART TX (uoFunc=1), BIO-Light on uio[7:4] (0xF0), bioInSrc=1,
  //    and Pass-5D D1 edgeSrcUio=1 (ZERO ui_in[5:0] jumpers!)
  IO_CFG = io_cfg_make_p5d(1u, 0xF0u, 1u, 0u, 0u, 0u, 0u, 0u, 1u, 0u);
  bio_set_mask(0xF0u);
  bio_set_dir(0x00u);       // Open-drain idle HIGH on uio[5:4], Hi-Z on uio[7:6]
  bio_write(0x80u);         // uio[7:6]=J(0x80), uio[5:4]=0x00 (strict open-drain invariant!)
  bio_set_mask(USB_PIN_MASK);

  // Settle edgeSrcUio synchronizer and arm WFE pin-edge mask for USB uio[7:6]
  delay_cycles(8u);
  wfe_arm_pin_wait(USB_PIN_MASK);

  // Signal TB that Split-Quad USB PHY is initialized and ready for enumeration
  uart_tx_byte(0x55u);
  uart_tx_flush();

  for (;;) {
    // Once enumerated & initial EP1 IN NAK served, listen on PS/2 whenever EP1 is idle!
    if (g_bridge_armed && g_usb.ep1_tx_len == 0u) {
      bio_set_mask(PS2_CLK_BIT); // Mask QWAIT_UIO_HIGH strictly to uio[4] (PS2_CLK)!
      uint8_t sc = 0u, is_brk = 0u;
      int prc = ps2_rx_event(&sc, &is_brk, PS2_WAIT_CYC);
      // Restore USB edge & write masks (ZERO external jumpers!)
      bio_set_mask(USB_PIN_MASK);
      wfe_arm_pin_wait(USB_PIN_MASK);

      if (prc == -1) return 2; // PS/2 parity or framing error!
      if (prc == 0) {
        uint8_t hid = translate_set2_to_hid(sc);
        if (hid == 0u) return 3; // Unknown scan code!
        if (is_brk) {
          if (g_cur_key != hid) return 4; // Mismatched release key!
          g_cur_key = 0u;
        } else {
          g_cur_key = hid;
        }
        arm_ep1_kbd_report(g_cur_key);
      }
      // prc == -2 (clean idle timeout): leave ep1_tx_len == 0 so USB serves NAK!
    }

    uint32_t evt = usb_txn_step();
    if (evt == EVT_RESET) {
      g_usb.dev_addr   = 0u;
      g_pending_addr   = 0u;
      g_configured     = 0u;
      g_usb.ep0_tx_len = 0u;
      g_usb.ep1_tx_len = 0u;
      g_ep0_rem        = 0u;
      g_bridge_armed   = 0u;
      g_cur_key        = 0u;
      g_reports_sent   = 0u;
    } else if (evt == EVT_SETUP) {
      handle_setup();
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
      g_reports_sent++;
      g_ep1_pid ^= (PID_DATA0 ^ PID_DATA1);
      g_usb.ep1_tx_len = 0u;
    } else if (evt == EVT_EP1_NAK) {
      if (g_configured == 1u) {
        if (!g_bridge_armed) {
          g_bridge_armed = 1u;
          // Signal TB: USB HID enumerated & initial EP1 IN NAK served -> send PS/2 keys!
          uart_tx_byte(0x51u);
          uart_tx_flush();
        } else if (g_reports_sent >= 4u) {
          return 0; // All 4 live PS/2->USB reports + trailing NAK verified -> UART 0xAA!
        }
      }
    }
  }
}
