// =============================================================================
// Track 9 Demo 2: Deep-Sleep 4x3 Keyboard Matrix -> USB 1.1 HID Keyboard Bridge
// Target: Locked 1,264-FF TV0Bio-Harvard (Pass-5D) @ 48.0 MHz (EXACT 32.00 cyc / USB bit)
//
// Pinout (bootPort = 2'b10, 1-bit SPI Flash on uo[0,1,3]/ui[0], ALL uio[7:0] free!):
//   - uio[0]    = USB D+ (Pass-5D edgeSrcUio=1 hardware QWAIT_UI_EDGE — ZERO ui_in jumpers!)
//   - uio[1]    = USB D- (1.5 kOhm LS pull-up -> Idle J=2'b10)
//   - uio[4:2]  = Matrix Columns 0..2 (open-drain driven LOW during scan & WFI)
//   - uo_out[5] = BIO-9 (bioOut[8]) = Matrix Column 3 (4th column -> true 4x3 = 12 keys!)
//   - uio[7:5]  = Matrix Rows 0..2 (external pull-ups; AON EXTI active-LOW wake via
//                 uioWakeEn=1, bioMask=0xE0!)
//   - uo_out[4] = HW UART TX (uoFunc = 1, 8N1, baudDiv = 8)
//
// Phase 1: Microwatt Deep-Sleep WFI + AON EXTI_PEND Wake + 4-Sample Vertical-Counter
//          NKRO Matrix Debounce (rejects bounce glitches, captures 2-key chord 'J'+'S'!)
// Phase 2: Upgraded Plug-and-Play Low-Speed USB 1.1 HID Keyboard Stack:
//          - Bus Reset, GET_DESCRIPTOR(Device 18B), SET_ADDRESS(5),
//            GET_DESCRIPTOR(Config+IF+HID+EP1 34B), SET_IDLE(0),
//            GET_DESCRIPTOR(HID Report 0x22, 63B), Unsupported Req -> STALL (0x1E),
//            SET_CONFIGURATION(1), Host Keep-Alive SE0 (64 cyc) survival,
//            EP1 IN live debounced NKRO chord [00 00 0d 16 00 00 00 00] + Release + NAK!
//          - .text.hot == 512 B (<= 512 B 4-line I-Cache!), hot_flash_txns == 0!
// =============================================================================
#include "tv0bio.h"

// Real-silicon USB 1.1 Bus Reset threshold = 10.0 ms (480,000 cyc @ 48 MHz) so
// 1.33 us Low-Speed Keep-Alive SE0 strobes (64 cyc) never trigger false resets.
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
#define PID_STALL 0x1Eu

#define EVT_RESET      1u
#define EVT_EP0_IN_ACK 4u
#define EVT_EP1_IN_ACK 5u
#define EVT_EP0_HS     6u  // Handshake sent on EP0 (NAK or STALL)
#define EVT_EP1_HS     7u  // Handshake sent on EP1 (NAK)
#define EVT_SETUP      PID_SETUP  // 0x2D
#define EVT_OUT        PID_OUT    // 0xE1

// =============================================================================
// Hot State in .data.hot -> placed at EXACT 0x2000_0000
//   epX_tx_len == 2 -> handshake packet in epX_tx[0..1] ({0x80, PID_NAK or PID_STALL})
//   epX_tx_len >= 4 -> DATA0/DATA1 packet in epX_tx[0..len-1] (expects Host ACK)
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
  uint8_t  pad1[6];      // +0x3A (58..63)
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
_Static_assert(offsetof(UsbHotState, ep0_tx)       == 64, "ep0_tx");
_Static_assert(offsetof(UsbHotState, ep1_tx)       == 80, "ep1_tx");

__attribute__((section(".data.hot"), used))
static UsbHotState g_usb = {
  .ep0_tx_len   = 2u,
  .ep1_tx_len   = 2u,
  .k_crc5_mu    = 0x00012CF8u,
  .k_crc5_init  = 0x0000F800u,
  .k_crc5_p     = 0x00000025u,
  .k_crc16_mu   = 0x0001FFFBu,
  .k_crc16_p    = 0x00018005u,
  .k_crc16_res  = 0x0000800Du,
  .k_tx_wait    = 96u,
  .k_crc16_init = 0x0000FFFFu,
  .tx_ack       = { 0x80u, PID_ACK },
  .ep0_tx       = { 0x80u, PID_NAK },
  .ep1_tx       = { 0x80u, PID_NAK },
};

// D-TCM-resident USB 1.1 Descriptors (non-const -> .data -> D-TCM, ZERO Flash data reads!)
static uint8_t g_dev_desc[18] = {
  18u,         // bLength
  0x01u,       // bDescriptorType = DEVICE
  0x10u, 0x01u,// bcdUSB = 1.10
  0x00u, 0x00u, 0x00u,
  8u,          // bMaxPacketSize0 = 8 (Low-Speed)
  0x09u, 0x12u,// idVendor = 0x1209
  0xFFu, 0x03u,// idProduct = 0x03FF (0xFF exercises TX 6-ones bit-stuffing!)
  0x00u, 0x01u,// bcdDevice = 1.00
  0x00u, 0x00u, 0x00u,
  1u           // bNumConfigurations
};

static uint8_t g_cfg_desc[34] = {
  // Configuration Descriptor (9B)
  9u, 0x02u, 34u, 0x00u, 1u, 1u, 0u, 0xA0u, 0x32u,
  // Interface Descriptor (9B): HID Boot Keyboard (class=3, sub=1, proto=1)
  9u, 0x04u, 0u, 0u, 1u, 0x03u, 0x01u, 0x01u, 0u,
  // HID Descriptor (9B): HID 1.11, Report Desc len = 63 (0x3F -> 6 ones!)
  9u, 0x21u, 0x11u, 0x01u, 0x00u, 1u, 0x22u, 0x3Fu, 0x00u,
  // Endpoint Descriptor (7B): EP1 IN (0x81), Interrupt (3), 8B, 10ms (0x0A)
  7u, 0x05u, 0x81u, 0x03u, 0x08u, 0x00u, 0x0Au
};

// Official 63-byte USB HID 1.11 Appendix B.1 Boot Keyboard Report Descriptor (D-TCM!)
static uint8_t g_hid_rpt_desc[63] = {
  0x05u, 0x01u, // Usage Page (Generic Desktop)
  0x09u, 0x06u, // Usage (Keyboard)
  0xA1u, 0x01u, // Collection (Application)
  0x05u, 0x07u, //   Usage Page (Key Codes)
  0x19u, 0xE0u, //   Usage Minimum (224)
  0x29u, 0xE7u, //   Usage Maximum (231)
  0x15u, 0x00u, //   Logical Minimum (0)
  0x25u, 0x01u, //   Logical Maximum (1)
  0x75u, 0x01u, //   Report Size (1)
  0x95u, 0x08u, //   Report Count (8)
  0x81u, 0x02u, //   Input (Data, Variable, Absolute) - Modifier byte
  0x95u, 0x01u, //   Report Count (1)
  0x75u, 0x08u, //   Report Size (8)
  0x81u, 0x01u, //   Input (Constant) - Reserved byte
  0x95u, 0x05u, //   Report Count (5)
  0x75u, 0x01u, //   Report Size (1)
  0x05u, 0x08u, //   Usage Page (LEDs)
  0x19u, 0x01u, //   Usage Minimum (1)
  0x29u, 0x05u, //   Usage Maximum (5)
  0x91u, 0x02u, //   Output (Data, Variable, Absolute) - LED report
  0x95u, 0x01u, //   Report Count (1)
  0x75u, 0x03u, //   Report Size (3)
  0x91u, 0x01u, //   Output (Constant) - LED report padding
  0x95u, 0x06u, //   Report Count (6)
  0x75u, 0x08u, //   Report Size (8)
  0x15u, 0x00u, //   Logical Minimum (0)
  0x25u, 0x65u, //   Logical Maximum (101)
  0x05u, 0x07u, //   Usage Page (Key Codes)
  0x19u, 0x00u, //   Usage Minimum (0)
  0x29u, 0x65u, //   Usage Maximum (101)
  0x81u, 0x00u, //   Input (Data, Array) - 6 Key codes
  0xC0u         // End Collection
};

// 4x3 Keyboard Matrix HID Usage Table (3 rows x 4 cols = 12 keys, Flash .rodata!)
//   Row 0 (uio[5]): Col0='A'(0x04), Col1='J'(0x0D), Col2='K'(0x0E), Col3(BIO-9)='L'(0x0F)
//   Row 1 (uio[6]): Col0='Q'(0x14), Col1='W'(0x1A), Col2='E'(0x08), Col3(BIO-9)='S'(0x16)
//   Row 2 (uio[7]): Col0='T'(0x17), Col1='V'(0x19), Col2='0'(0x27), Col3(BIO-9)='1'(0x1E)
static const uint8_t k_matrix_hid[12] = {
  0x04u, 0x0Du, 0x0Eu, 0x0Fu,
  0x14u, 0x1Au, 0x08u, 0x16u,
  0x17u, 0x19u, 0x27u, 0x1Eu
};

static uint8_t g_pending_addr;
static uint8_t g_configured;
static uint8_t g_ep0_pid;
static uint8_t g_ep1_pid;
static uint8_t g_ep0_rem;
static uint8_t g_key_idx;
static uint8_t g_idle_set;
static uint8_t g_nkro_keys[6]; // Live debounced NKRO HID usage codes from Phase 1!
static const uint8_t *g_ep0_ptr;

// Cold helper: measure SE0 duration (>= USB_RESET_CYC -> Bus Reset; < -> Keep-Alive!)
__attribute__((noinline, used))
static int32_t usb_measure_se0_cold(void) {
  uint32_t t0 = bio_cycle();
  while ((bio_read_in() & 3u) == 0u) {}
  return ((bio_cycle() - t0) >= USB_RESET_CYC) ? -2 : 0;
}

// =============================================================================
// .text.hot: SINGLE CONTIGUOUS == 512 B (STRICT 4 I-Cache Lines: [0x180..0x37F]!)
//   Supports full USB 1.1 LS PHY + CLMUL CRC-5/CRC-16 + DATA0/1 + ACK + NAK + STALL!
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
"  li    a1, 2\n"
".Ltx_ret_s1:\n"
"  jal   t2, usb_tx_packet\n"
"  mv    a0, s1\n"               // return PID_SETUP(0x2D), PID_OUT(0xE1), EVT_EPx_IN_ACK(4/5), or EVT_EPx_HS(6/7)
"  j     .Ltxn_ret_cold\n"

// Line 0 [0x200..0x27F] warm landing
".Lwarm_l0:\n"
"  j     .Lwarm_l1\n"

// IN: transmit prebuilt DATA0/DATA1 (len>=4 -> RX ACK) OR Handshake (len==2: NAK or STALL!)
".Ltxn_in:\n"
"  srli  a0, a0, 7\n"
"  andi  a0, a0, 0xF\n"          // c.andi: a0 = ep (0 or 1)
"  mv    s1, a0\n"
"  mv    a1, a0\n"
"  add   a1, a1, s0\n"           // &ep0_tx_len (+0) or &ep1_tx_len (+1)
"  lbu   a1, 0(a1)\n"            // a1 = 2 (NAK/STALL) or >= 4 (DATA0/1)
"  slli  a0, a0, 4\n"            // 0 or 16
"  add   a0, a0, s0\n"
"  addi  a0, a0, 64\n"           // ep0_tx (+64) or ep1_tx (+80)
"  addi  a2, a1, -2\n"           // len == 2 (NAK or STALL handshake)?
"  bnez  a2, .Lin_send\n"        // len >= 4 -> DATA0/1 packet!
"  addi  s1, s1, 6\n"            // EVT_EP0_HS(6) / EVT_EP1_HS(7)
"  j     .Ltx_ret_s1\n"          // transmit 2-byte NAK or STALL directly (no ACK wait!)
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
// Balanced 2x16-cyc QWAIT_ALIGN16 -> EXACT 32.00 cyc/bit, NRZI + 6-ones stuff + EOP
// -----------------------------------------------------------------------------
".type usb_tx_packet, @function\n"
"usb_tx_packet:\n"
"  lw    a2, 20(s0)\n"           // c.lw t_se0
"  lw    a3, 48(s0)\n"           // c.lw k_tx_wait = 96
".Ltx_wait:\n"
"  .word 0x000a07b3\n"           // a5 = bio_cycle()
"  sub   a5, a5, a2\n"
"  bltu  a5, a3, .Ltx_wait\n"
"  beqz  a1, .Ltx_jr\n"          // len==0 -> EOP-finish wait only (do not drive bus!)

"  .word 0x00200a93\n"           // bioOut = J (2)
"  .word 0x00300c13\n"           // bioDir = 3
"  add   a1, a0, a1\n"           // end = buf + len
"  li    a2, 2\n"                // line = J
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
"  xori  a2, a2, 3\n"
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

// Compact EOP: 2 bit-times SE0 (EXACT 64 cyc) + 1 bit-time J (EXACT 32 cyc) + bioDir=0
"  li    a5, 4\n"
".Ltx_eop:\n"
"  .word 0x00100a13\n"           // T_{2k}
"  addi  a5, a5, -1\n"           // 3, 2, 1, 0
"  sltiu a2, a5, 2\n"            // 0, 0, 1, 1
"  slli  a2, a2, 1\n"            // 0 (SE0), 0 (SE0), 2 (J), 2
"  .word 0x00100a13\n"           // T_{2k+1}
"  beqz  a5, .Ltx_done\n"
"  .word 0x00060ab3\n"           // bio_write(a2) at T_{2k+1}+2!
"  j     .Ltx_eop\n"
".Ltx_done:\n"
"  .word 0x00000c13\n"           // bioDir = 0 at T_{2k+1}+2!
".Ltx_jr:\n"
"  jr    t2\n"

// Line 1 [0x280..0x2FF] warm landing
".Lwarm_l1:\n"
"  j     .Lwarm_l2\n"

// -----------------------------------------------------------------------------
// usb_rx_packet (internal leaf, return via t2; s0 = &g_usb)
// Pass-5D edgeSrcUio=1 QWAIT_UI_EDGE on uio[1:0] + 1/4-gain DPLL + NRZI + 6-ones unstuff
// -----------------------------------------------------------------------------
".type usb_rx_packet, @function\n"
"usb_rx_packet:\n"
".Lrx_wait_j:\n"
"  .word 0x000a8533\n"           // a0 = bio_in
"  andi  a0, a0, 3\n"
"  addi  a0, a0, -2\n"
"  bnez  a0, .Lrx_wait_j\n"
"  .word 0x00300a13\n"           // QWAIT_UI_EDGE
"  .word 0x000a8533\n"           // a0 = bio_in
"  andi  a0, a0, 3\n"
"  beqz  a0, .Lrx_se0_cold\n"    // SE0 Bus Reset OR 2-bit Keep-Alive (cold!)
"  addi  a0, a0, -1\n"
"  bnez  a0, .Lrx_wait_j\n"      // Expect SYNC start K (1)

"  li    a1, 1\n"                // prev = K (1)
"  .word 0x000a0633\n"           // a2 = bio_cycle()
"  addi  a2, a2, 48\n"           // t_next = now + 48 (center of SYNC bit 1!)
"  li    a3, 0\n"                // cur_byte = 0 (SYNC mode)
"  addi  a5, s0, 3\n"            // p = &g_usb.rx_buf[0]

".Lrx_bit:\n"
"  xori  t1, a1, 3\n"            // opp = prev ^ 3
".Lrx_poll:\n"
"  .word 0x000a02b3\n"           // t0 = now = bio_cycle()
"  .word 0x000a8533\n"           // a0 = bio_in
"  andi  a0, a0, 3\n"
"  sub   t0, t0, a2\n"           // t0 = diff = now - t_next
"  beq   a0, t1, .Lrx_edge\n"
"  bltz  t0, .Lrx_poll\n"
"  beqz  a0, .Lrx_eop\n"
"  addi  a2, a2, 32\n"
"  beqz  a3, .Lrx_sync_end\n"
"  beqz  a4, .Lrx_drop\n"        // 7th consecutive 1 -> bit-stuff violation, drop pkt!
"  addi  a4, a4, 1\n"
"  addi  a0, zero, 0x80\n"
"  j     .Lrx_shift\n"

".Lrx_sync_end:\n"
"  addi  a0, a1, -1\n"
"  bnez  a0, .Lrx_wait_j\n"      // SYNC must end on K K!
"  li    a4, -5\n"               // 1st consecutive 1 (-6 + 1)
".Lrx_rst_byte:\n"
"  addi  a3, zero, 0x80\n"       // sentinel bit 7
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
// Cold .text Entry / Epilogue / SE0 Reset & Keep-Alive Handler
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
"  beqz  a0, .Lwarm_l0\n"        // 2-bit Keep-Alive SE0 (< USB_RESET_CYC) -> re-warm & wait!
"  li    a0, 1\n"                // EVT_RESET
".Ltxn_ret_cold:\n"
"  lw    ra, 8(sp)\n"
"  lw    s0, 4(sp)\n"
"  lw    s1, 0(sp)\n"
"  addi  sp, sp, 12\n"
"  ret\n"
);

// =============================================================================
// Phase 1: Deep-Sleep WFI + AON EXTI_PEND Wake + 4x3 Vertical-Counter NKRO Scan
// =============================================================================
static uint16_t scan_matrix_4x3(void) {
  uint16_t raw = 0u;
  for (uint32_t c = 0u; c < 4u; c++) {
    if (c < 3u) {
      bio_write(0x100u);              // BIO-9 Col 3 HIGH (inactive)
      bio_set_dir(1u << (2u + c));    // Open-drain pull Col c (uio[2..4]) LOW
    } else {
      bio_set_dir(0x00u);             // Release Cols 0..2
      bio_write(0x000u);              // Pull Col 3 (BIO-9 uo_out[5]) LOW!
    }
    delay_cycles(20u);                // Matrix RC + 2-FF uioSync2 settle
    uint32_t rows_low = (~(bio_read_in() >> 5)) & 0x7u;
    if (rows_low & 1u) raw |= (uint16_t)(1u << (0u + c));
    if (rows_low & 2u) raw |= (uint16_t)(1u << (4u + c));
    if (rows_low & 4u) raw |= (uint16_t)(1u << (8u + c));
  }
  bio_set_dir(0x00u);
  bio_write(0x100u);                  // Release all 4 cols (BIO-9 rising edge = scan end!)
  return raw;
}

static int phase1_deepsleep_matrix_capture(void) {
  // 1. Drive all 4 columns LOW (uio[4:2] open-drain LOW, BIO-9 uo_out[5] = 0)
  bio_set_mask(0xFFu);
  bio_write(0x000u);                  // bioOut[7:0]=0, bioOut[8] (BIO-9 Col 3)=0
  bio_set_dir(0x1Cu);                 // uio[4:2] pulled LOW; uio[7:5] & uio[1:0] Hi-Z
  IO_CFG = io_cfg_make(1u, 0xFFu, 1u, 1u, 0u, 0u);
  delay_cycles(16u);

  // 2. Emit 0x51 ("entering WFI sleep") and drain UART stop bit before clock-gating!
  uart_tx_byte(0x51u);
  uart_tx_flush();
  delay_cycles(96u);

  // 3. Arm AON EXTI strictly on Rows uio[7:5] (bioMask=0xE0) and enter true WFI sleep!
  bio_set_mask(0xE0u);
  EXTI_PEND = 0xFFu;
  WFE_CFG   = WFE_CLEAR_CAUSE;
  WFE_CFG   = 0u;
  IO_CFG    = io_cfg_make(1u, 0xFFu, 1u, 1u, 0u, 1u); // uioWakeEn = 1!
  do_wfi();

  // 4. Verify hardware AON EXTI_PEND wake cause (WFE_CFG[2]==1 && EXTI_PEND&0xE0!=0)
  uint32_t wfe_st   = WFE_CFG;
  uint32_t exti_st  = EXTI_PEND & 0xE0u;
  IO_CFG = io_cfg_make(1u, 0xFFu, 1u, 1u, 0u, 0u);    // Disable uioWakeEn
  bio_set_mask(0xFFu);
  bio_set_dir(0x00u);
  bio_write(0x100u);                                  // Release all 4 cols (BIO-9 HIGH)
  delay_cycles(16u);
  EXTI_PEND = 0xFFu;                                  // Clean W1C after rows return HIGH

  if ((wfe_st & 0x04u) == 0u || exti_st == 0u) return -1;

  // 5. 4-Sample 2-Bit Vertical-Counter Parallel NKRO Debouncer (12 keys in parallel!)
  //    A key transitions state ONLY after 4 consecutive matching scan samples!
  uint16_t cnt0 = 0u, cnt1 = 0u, debounced = 0u;
  uint16_t latched_chord = 0u;
  for (uint32_t s = 0u; s < 8u; s++) {
    uint16_t raw   = scan_matrix_4x3();
    uint16_t delta = raw ^ debounced;
    cnt1 = (uint16_t)((cnt1 ^ cnt0) & delta);
    cnt0 = (uint16_t)((~cnt0) & delta);
    debounced ^= (uint16_t)(delta & (~cnt1) & (~cnt0));
    if (debounced != 0u) latched_chord = debounced;
    delay_cycles(96u);
  }
  if (latched_chord == 0u) return -2;

  // 6. Verify debounced key release (wait until vertical counter clears all keys!)
  uint32_t rel_guard = 0u;
  while (debounced != 0u && rel_guard < 16u) {
    uint16_t raw   = scan_matrix_4x3();
    uint16_t delta = raw ^ debounced;
    cnt1 = (uint16_t)((cnt1 ^ cnt0) & delta);
    cnt0 = (uint16_t)((~cnt0) & delta);
    debounced ^= (uint16_t)(delta & (~cnt1) & (~cnt0));
    rel_guard++;
    delay_cycles(96u);
  }
  if (debounced != 0u) return -3;

  // 7. Map latched 12-bit NKRO bitmask -> up to 6 simultaneous HID Boot usage codes!
  for (uint32_t i = 0u; i < 6u; i++) g_nkro_keys[i] = 0u;
  uint32_t k = 0u;
  for (uint32_t idx = 0u; idx < 12u && k < 6u; idx++) {
    if ((latched_chord >> idx) & 1u) {
      g_nkro_keys[k++] = k_matrix_hid[idx];
    }
  }
  if (k == 0u) return -4;

  // Emit Phase 1 telemetry over HW UART TX: 0x53, key_count, key[0], key[1]
  uart_tx_byte(0x53u);
  uart_tx_byte((uint8_t)k);
  uart_tx_byte(g_nkro_keys[0]);
  uart_tx_byte(g_nkro_keys[1]);
  uart_tx_flush();
  return 0;
}

// =============================================================================
// Phase 2: Cold USB 1.1 Control & Live Matrix HID Keyboard State Machine
// =============================================================================
static void usb_prep_hs(uint8_t *dst, uint8_t *len_out, uint8_t pid) {
  dst[0]   = 0x80u;
  dst[1]   = pid;
  *len_out = 2u;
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

static void prep_ep1_report(void) {
  if (g_key_idx >= 2u) {
    usb_prep_hs(g_usb.ep1_tx, &g_usb.ep1_tx_len, PID_NAK);
    return;
  }
  uint8_t rep[8];
  for (uint32_t i = 0u; i < 8u; i++) rep[i] = 0u;
  if (g_key_idx == 0u) {
    // Live debounced NKRO chord captured from the 4x3 keyboard matrix!
    for (uint32_t i = 0u; i < 6u; i++) rep[2u + i] = g_nkro_keys[i];
  }
  // g_key_idx == 1u -> all-zero Key Release report!
  usb_build_data_pkt(g_usb.ep1_tx, g_ep1_pid, rep, 8u);
  g_usb.ep1_tx_len = 12u;
}

static void handle_setup(void) {
  uint8_t bmrt  = g_usb.rx_buf[1];
  uint8_t breq  = g_usb.rx_buf[2];
  uint8_t wvl   = g_usb.rx_buf[3];
  uint8_t wvh   = g_usb.rx_buf[4];
  uint16_t wlen = (uint16_t)g_usb.rx_buf[7] | ((uint16_t)g_usb.rx_buf[8] << 8);

  g_ep0_pid = PID_DATA1;
  g_ep0_rem = 0u;
  usb_prep_hs(g_usb.ep0_tx, &g_usb.ep0_tx_len, PID_STALL); // Default STALL unsupported!

  if (breq == 0x06u) {
    uint32_t dlen = 0u;
    if (bmrt == 0x80u && wvh == 0x01u) {
      g_ep0_ptr = g_dev_desc;
      dlen = sizeof(g_dev_desc);
    } else if (bmrt == 0x80u && wvh == 0x02u) {
      g_ep0_ptr = g_cfg_desc;
      dlen = sizeof(g_cfg_desc);
    } else if (bmrt == 0x81u && wvh == 0x22u) {
      g_ep0_ptr = g_hid_rpt_desc;
      dlen = sizeof(g_hid_rpt_desc);
    }
    if (dlen > 0u) {
      if (wlen < dlen) dlen = wlen;
      g_ep0_rem = (uint8_t)dlen;
      prep_ep0_chunk();
    }
  } else if (bmrt == 0x00u && breq == 0x05u) {
    g_pending_addr = wvl & 0x7Fu;
    prep_ep0_chunk(); // 0-byte DATA1 ZLP
  } else if (bmrt == 0x21u && breq == 0x0Au) {
    // HID Class SET_IDLE(0)
    g_idle_set = 1u;
    prep_ep0_chunk(); // 0-byte DATA1 ZLP
  } else if (bmrt == 0x00u && breq == 0x09u) {
    g_configured = wvl;
    prep_ep0_chunk(); // 0-byte DATA1 ZLP
    if (g_configured == 1u) {
      g_ep1_pid = PID_DATA0;
      g_key_idx = 0u;
      prep_ep1_report();
    }
  }
}

int main(void) {
  if (tv_boot_port() != 2u) return 1;

  // ===========================================================================
  // PHASE 1: Deep-Sleep WFI + AON EXTI_PEND Wake + 4x3 Matrix NKRO Capture
  // ===========================================================================
  int rc = phase1_deepsleep_matrix_capture();
  if (rc != 0) return (int)(2 - rc);

  // ===========================================================================
  // PHASE 2: Plug-and-Play Low-Speed USB 1.1 HID Keyboard Enumeration & Reports
  // ===========================================================================
  // Switch BIO-Light to USB D+/D- on uio[1:0] with Pass-5D edgeSrcUio=1 (zero jumpers!)
  IO_CFG = io_cfg_make_p5d(1u, 0x03u, 1u, 0u, 0u, 0u, 0u, 0u, 1u, 0u);
  bio_set_mask(0xFFu);
  bio_set_dir(0x00u);
  bio_write(0x02u);
  delay_cycles(8u); // Settle edgeSrcUio synchronizer before arming WFE pin-edge mask

  // Arm WFE pin-edge mask ONCE directly for uio[1:0] = {D-, D+} (ZERO ui_in jumpers!)
  wfe_arm_pin_wait(0x03u);

  // Keep QSPI_RX_LATE, disable sequential prefetcher so line 3 never evicts line 0!
  QSPI_CACHE_CFG = QSPI_RX_LATE | QSPI_PREF_DIS;

  // Signal Host TB that USB PHY is initialized and ready
  uart_tx_byte(0x55u);
  uart_tx_flush();

  for (;;) {
    uint32_t evt = usb_txn_step();
    if (evt == EVT_RESET) {
      g_usb.dev_addr = 0u;
      g_pending_addr = 0u;
      g_configured   = 0u;
      g_ep0_rem      = 0u;
      g_key_idx      = 0u;
      g_idle_set     = 0u;
      usb_prep_hs(g_usb.ep0_tx, &g_usb.ep0_tx_len, PID_NAK);
      usb_prep_hs(g_usb.ep1_tx, &g_usb.ep1_tx_len, PID_NAK);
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
        usb_prep_hs(g_usb.ep0_tx, &g_usb.ep0_tx_len, PID_NAK);
      }
    } else if (evt == EVT_EP1_IN_ACK) {
      g_key_idx++;
      g_ep1_pid ^= (PID_DATA0 ^ PID_DATA1);
      prep_ep1_report();
    } else if (evt == EVT_EP1_HS) {
      if (g_configured == 1u && g_idle_set == 1u && g_key_idx >= 2u) {
        return 0; // crt0.S emits UART 0xAA PASS!
      }
    }
  }
}
