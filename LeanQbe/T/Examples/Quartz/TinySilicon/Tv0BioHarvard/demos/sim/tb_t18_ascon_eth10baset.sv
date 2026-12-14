`timescale 1ns/1ps
// =============================================================================
// Track 18 Deliverable 1 TB: Hardware-Root-of-Trust Ascon-128a Encrypted
//   10.000 Mbps 10BASE-T Ethernet/IPv4/UDP/ITCH Execution Gateway
//   - Clock: exact 80.000000 MHz (12.500 ns/cyc, #6.250 half-period ->
//     4 cyc/half-bit = 50.000 ns +/- 0.000 ns, 8 cyc/bit = 10.000 Mbps!)
//   - bootPort = 2'b00 (Stock TT QSPI PMOD on uio[7:0], ui_in[0]=RD+,
//     uo_out[0]=TD+, uo_out[1]=TD-, uo_out[4]=HW UART TX), -DTV0BIO_SLOW_SPI
//   - Strictly 8-port blackbox tt_um_tv0bio_harvard (RTL & Post-GRT SDF GLS!)
//   - Independent SystemVerilog 64-bit NIST SP 800-232 Ascon-AEAD128 (Ascon-128a)
//     + direct GF(2) 128x256 Toeplitz Matrix PUF KDF cross-checker!
// =============================================================================
module tb_t18_ascon_eth10baset;
  localparam real    CLK_PER_NS   = 12.5;
  localparam integer HB_EXP_CYC   = 4;    // 4 * 12.5 ns = 50.000 ns (10.000 Mbps exact!)
  localparam integer TP_IDL_MIN_C = 20;   // 20 * 12.5 ns = 250.000 ns (IEEE 802.3 TP_IDL!)
  localparam integer WIRE_BYTES   = 102;  // 8B Pre+SFD + 94B Eth II/IPv4/UDP/Ascon-128a + FCS
  localparam integer WIRE_HB      = WIRE_BYTES * 16; // 1,632 half-bits

  reg clk = 1'b0;
  always #6.250 clk = ~clk;

  reg rst_n = 1'b1;
  reg ena   = 1'b1;
  reg rd_p  = 1'b0; // Host -> DUT 10BASE-T RD+ on ui_in[0]

  wire [7:0] uo_out, uio_out, uio_oe;
  wire [3:0] fl_sd_out;
  wire       fl_sd_oe;

  // bootPort = 2'b00: Stock TT QSPI PMOD on uio[7:0]
  wire       fl_cs_n     = uio_out[0];
  wire       fl_sck      = uio_out[3];
  wire [3:0] fl_sd_in    = {uio_out[5], uio_out[4], uio_out[2], uio_out[1]};
  wire [3:0] fl_sd_in_oe = {uio_oe[5],  uio_oe[4],  uio_oe[2],  uio_oe[1]};

  // ui_in[7:6]=2'b00 (bootPort=00 held static across reset!),
  // ui_in[5]=0 (no fault), ui_in[4]=1 (UART RX idle), ui_in[0]=rd_p (10BASE-T RD+)
  wire [7:0] ui_in  = {2'b00, 1'b0, 1'b1, 3'b000, rd_p};
  wire [7:0] uio_in = {
    2'b11,
    fl_sd_oe ? fl_sd_out[3] : uio_out[5],
    fl_sd_oe ? fl_sd_out[2] : uio_out[4],
    1'b0,
    fl_sd_oe ? fl_sd_out[1] : uio_out[2],
    fl_sd_oe ? fl_sd_out[0] : uio_out[1],
    1'b1
  };

  qspi_flash_model #(
    .FLASH_BYTES(16384),
    .ADDR_MASK  (16383)
  ) u_flash (
    .rst_n    (rst_n),
    .cs_n     (fl_cs_n),
    .sck      (fl_sck),
    .sd_in    (fl_sd_in),
    .sd_in_oe (fl_sd_in_oe),
    .sd_out   (fl_sd_out),
    .sd_out_oe(fl_sd_oe)
  );

  tt_um_tv0bio_harvard u_dut (
    .ui_in  (ui_in),
    .uo_out (uo_out),
    .uio_in (uio_in),
    .uio_out(uio_out),
    .uio_oe (uio_oe),
    .ena    (ena),
    .clk    (clk),
    .rst_n  (rst_n)
  );

`ifdef USE_SDF
`ifndef SDF_MTM_STR
`define SDF_MTM_STR "MAXIMUM"
`endif
  reg [8*512-1:0] sdf_file;
  initial begin
    if ($value$plusargs("SDF_FILE=%s", sdf_file)) begin
      $display("[TB] Annotating SDF timing (%s): %0s", `SDF_MTM_STR, sdf_file);
      $fflush;
      $sdf_annotate(sdf_file, u_dut);
    end
  end
`endif

  // HW UART TX monitor on uo_out[4] (baudDiv=8, 8N1)
  wire       rx_v;
  wire [7:0] rx_b;
  uart_rx_mon u_umon (
    .clk     (clk),
    .rst_n   (rst_n),
    .tx_pin  (uo_out[4]),
    .rx_valid(rx_v),
    .rx_byte (rx_b)
  );

  // Differential 10BASE-T TX pins from DUT: uo_out[0]=TD+, uo_out[1]=TD-
  wire       td_p    = uo_out[0];
  wire       td_n    = uo_out[1];
  wire [1:0] td_pair = {td_n, td_p}; // 2'b00=idle, 2'b01=+V, 2'b10=-V, 2'b11=ILLEGAL

  // Plusargs & run control
  reg [8*512-1:0] hex_path;
  integer max_cyc    = 300000;
  integer cyc        = 0;
  integer reset_done = 0;

  reg       got_51    = 1'b0;
  reg       got_52    = 1'b0;
  reg       got_aa    = 1'b0;
  reg       got_fail  = 1'b0;
  reg [7:0] fail_code = 8'h00;

  // Hard Flash CS0# counters for active RX & TX ROIs
  reg     rx_active     = 1'b0;
  reg     prev_fl_cs_n  = 1'b1;
  integer rx_flash_txns = 0;
  integer tx_flash_txns = 0;

  // Guard against any unexpected TD+/TD- TX before authentic Frame 2
  reg     allow_dut_tx      = 1'b0;
  integer early_tx_glitches = 0;

  // Wire-level DUT TX state machine
  localparam [1:0] ST_IDLE     = 2'd0;
  localparam [1:0] ST_POS_INIT = 2'd1;
  localparam [1:0] ST_FRAME    = 2'd2;

  reg [1:0] tx_state   = ST_IDLE;
  reg [1:0] cur_sym    = 2'b00;
  integer   seg_start  = 0;
  integer   seg_len    = 0;

  integer err_diff_glitch  = 0;
  integer err_manch_timing = 0;
  integer err_manch_code   = 0;
  integer frame_cnt        = 0;
  integer frame_start_cyc  = 0;
  integer frame_end_cyc    = 0;

  integer min_1t_cyc = 999999;
  integer max_1t_cyc = 0;
  integer cnt_1t     = 0;
  integer min_2t_cyc = 999999;
  integer max_2t_cyc = 0;
  integer cnt_2t     = 0;
  real    min_hb_ns  = 999999.0;
  real    max_hb_ns  = 0.0;

  integer tp_idl_after_bit_cyc = 0;
  integer tp_idl_total_hi_cyc  = 0;

  reg       hb_buf     [0:2047];
  integer   hb_cnt     = 0;
  reg [7:0] wire_bytes [0:127];
  integer   wire_byte_cnt = 0;

  // Host TX buffer (102 bytes: 7x 0x55 + 0xD5 + 94B Eth II/IPv4/UDP/Ascon-128a + FCS)
  reg [7:0] host_wire [0:101];

  // ===========================================================================
  // Independent Reference 1: Direct GF(2) 128x256 Toeplitz Universal Hash KDF
  //   Computes K_bit[i] = XOR_{j=0..255} (R_bit[j] & S_bit[256 + i - j])
  //   (independently verifies DUT's Zbkc CLMUL/CLMULH Toeplitz implementation!)
  // ===========================================================================
  function automatic [127:0] ref_toeplitz_puf_kdf(input reg dummy);
    reg [255:0] puf_r;
    reg [383:0] seed_s;
    reg [127:0] k;
    integer i, j;
    reg bit_acc;
    begin
      puf_r = {
        32'h8F63A912, 32'h1E4B82C5, 32'hA73D609F, 32'h5281C3E4,
        32'h9C06F5B8, 32'h71E94A2D, 32'hD4B28F03, 32'h3A5C91E7
      };
      seed_s = {
        32'h03707344, 32'h13198A2E, 32'h85A308D3, 32'h243F6A88,
        32'h5BE0CD19, 32'h1F83D9AB, 32'h9B05688C, 32'h510E527F,
        32'hA54FF53A, 32'h3C6EF372, 32'hBB67AE85, 32'h6A09E667
      };
      k = 128'd0;
      for (i = 0; i < 128; i = i + 1) begin
        bit_acc = 1'b0;
        for (j = 0; j < 256; j = j + 1) begin
          bit_acc = bit_acc ^ (puf_r[j] & seed_s[256 + i - j]);
        end
        k[i] = bit_acc;
      end
      ref_toeplitz_puf_kdf = k;
    end
  endfunction

  // ===========================================================================
  // Independent Reference 2: Native 64-Bit NIST SP 800-232 Ascon-AEAD128
  //   (Ascon-128a: IV=0x00001000808C0001, r=128, a=12, b=8, little-endian)
  // ===========================================================================
  function automatic [63:0] ror64(input [63:0] x, input integer n);
    begin
      ror64 = (x >> n) | (x << (64 - n));
    end
  endfunction

  task automatic ascon_perm64(
    inout [63:0] x0, inout [63:0] x1, inout [63:0] x2, inout [63:0] x3, inout [63:0] x4,
    input integer rounds
  );
    integer r;
    reg [7:0]  rc;
    reg [63:0] t0, t1, t2, t3, t4;
    begin
      rc = 8'hF0 - ((12 - rounds) * 8'h0F);
      for (r = 0; r < rounds; r = r + 1) begin
        x2 = x2 ^ {56'd0, rc};
        rc = rc - 8'h0F;

        x0 = x0 ^ x4;
        x4 = x4 ^ x3;
        x2 = x2 ^ x1;
        t0 = (~x0) & x1;
        t1 = (~x1) & x2;
        t2 = (~x2) & x3;
        t3 = (~x3) & x4;
        t4 = (~x4) & x0;
        x0 = x0 ^ t1;
        x1 = x1 ^ t2;
        x2 = x2 ^ t3;
        x3 = x3 ^ t4;
        x4 = x4 ^ t0;
        x1 = x1 ^ x0;
        x0 = x0 ^ x4;
        x3 = x3 ^ x2;
        x2 = ~x2;

        x0 = x0 ^ ror64(x0, 19) ^ ror64(x0, 28);
        x1 = x1 ^ ror64(x1, 61) ^ ror64(x1, 39);
        x2 = x2 ^ ror64(x2, 1)  ^ ror64(x2, 6);
        x3 = x3 ^ ror64(x3, 10) ^ ror64(x3, 17);
        x4 = x4 ^ ror64(x4, 7)  ^ ror64(x4, 41);
      end
    end
  endtask

  // Independent 64-bit Ascon-128a AEAD (26B AD from host_wire[22..47] or wire_bytes[22..47], 16B msg)
  task automatic ascon128a_ref_26ad_16msg(
    input          use_rx_buf,
    input          is_decrypt,
    input  [127:0] key,
    input  [127:0] nonce,
    input  [127:0] msg_in,
    output [127:0] msg_out,
    output [127:0] tag_out
  );
    reg [63:0] x0, x1, x2, x3, x4;
    reg [63:0] k0, k1, ad0, ad1, ad2, ad3;
    reg [7:0]  ad_b [0:31];
    integer    i;
    begin
      k0 = key[63:0];
      k1 = key[127:64];
      x0 = 64'h0000_1000_808C_0001;
      x1 = k0;
      x2 = k1;
      x3 = nonce[63:0];
      x4 = nonce[127:64];
      ascon_perm64(x0, x1, x2, x3, x4, 12);
      x3 = x3 ^ k0;
      x4 = x4 ^ k1;

      // Load 26B AD (IPv4 20B + UDP Src/Dst/Len 6B) + 0x01 pad -> 2 x 16B blocks
      for (i = 0; i < 32; i = i + 1) ad_b[i] = 8'h00;
      for (i = 0; i < 26; i = i + 1) begin
        ad_b[i] = use_rx_buf ? wire_bytes[8 + 14 + i] : host_wire[8 + 14 + i];
      end
      ad_b[26] = 8'h01;

      ad0 = {ad_b[7],  ad_b[6],  ad_b[5],  ad_b[4],  ad_b[3],  ad_b[2],  ad_b[1],  ad_b[0]};
      ad1 = {ad_b[15], ad_b[14], ad_b[13], ad_b[12], ad_b[11], ad_b[10], ad_b[9],  ad_b[8]};
      x0 = x0 ^ ad0;
      x1 = x1 ^ ad1;
      ascon_perm64(x0, x1, x2, x3, x4, 8);

      ad2 = {ad_b[23], ad_b[22], ad_b[21], ad_b[20], ad_b[19], ad_b[18], ad_b[17], ad_b[16]};
      ad3 = {ad_b[31], ad_b[30], ad_b[29], ad_b[28], ad_b[27], ad_b[26], ad_b[25], ad_b[24]};
      x0 = x0 ^ ad2;
      x1 = x1 ^ ad3;
      ascon_perm64(x0, x1, x2, x3, x4, 8);

      // Domain separation: x4 ^= (1 << 63)
      x4 = x4 ^ 64'h8000_0000_0000_0000;

      // Full 16-byte message block + p^8, then final empty block x0 ^= 0x01
      if (!is_decrypt) begin
        x0 = x0 ^ msg_in[63:0];
        x1 = x1 ^ msg_in[127:64];
        msg_out = {x1, x0};
        ascon_perm64(x0, x1, x2, x3, x4, 8);
      end else begin
        msg_out = {x1 ^ msg_in[127:64], x0 ^ msg_in[63:0]};
        x0 = msg_in[63:0];
        x1 = msg_in[127:64];
        ascon_perm64(x0, x1, x2, x3, x4, 8);
      end
      x0 = x0 ^ 64'h0000_0000_0000_0001;

      // Finalization
      x2 = x2 ^ k0;
      x3 = x3 ^ k1;
      ascon_perm64(x0, x1, x2, x3, x4, 12);
      tag_out = {x4 ^ k1, x3 ^ k0};
    end
  endtask

  // ===========================================================================
  // Independent Checksum / CRC-32 & Manchester Monitors
  // ===========================================================================
  task automatic record_segment(input [1:0] sym, input integer len_cyc);
    real hb_ns;
    begin
      if (len_cyc >= 2 && len_cyc <= 5) begin
        if (len_cyc < min_1t_cyc) min_1t_cyc = len_cyc;
        if (len_cyc > max_1t_cyc) max_1t_cyc = len_cyc;
        cnt_1t = cnt_1t + 1;
        hb_ns = len_cyc * CLK_PER_NS;
        if (hb_ns < min_hb_ns) min_hb_ns = hb_ns;
        if (hb_ns > max_hb_ns) max_hb_ns = hb_ns;
        if (len_cyc != HB_EXP_CYC) begin
          $display("[WARN TIMING] 1T segment @ cyc=%0d sym=%b len=%0d cyc (%.3f ns) != %0d cyc (hb_idx=%0d)",
                   cyc, sym, len_cyc, hb_ns, HB_EXP_CYC, hb_cnt);
          err_manch_timing = err_manch_timing + 1;
        end
        if (hb_cnt < 2048) begin
          hb_buf[hb_cnt] = (sym == 2'b01) ? 1'b1 : 1'b0;
          hb_cnt = hb_cnt + 1;
        end
      end else if (len_cyc >= 6 && len_cyc <= 10) begin
        if (len_cyc < min_2t_cyc) min_2t_cyc = len_cyc;
        if (len_cyc > max_2t_cyc) max_2t_cyc = len_cyc;
        cnt_2t = cnt_2t + 1;
        hb_ns = (len_cyc / 2.0) * CLK_PER_NS;
        if (hb_ns < min_hb_ns) min_hb_ns = hb_ns;
        if (hb_ns > max_hb_ns) max_hb_ns = hb_ns;
        if (len_cyc != (2 * HB_EXP_CYC)) begin
          $display("[WARN TIMING] 2T segment @ cyc=%0d sym=%b len=%0d cyc (%.3f ns/hb) != %0d cyc (hb_idx=%0d)",
                   cyc, sym, len_cyc, hb_ns, 2 * HB_EXP_CYC, hb_cnt);
          err_manch_timing = err_manch_timing + 1;
        end
        if (hb_cnt + 1 < 2048) begin
          hb_buf[hb_cnt]     = (sym == 2'b01) ? 1'b1 : 1'b0;
          hb_buf[hb_cnt + 1] = (sym == 2'b01) ? 1'b1 : 1'b0;
          hb_cnt = hb_cnt + 2;
        end
      end else begin
        $display("[ERR TIMING] Out-of-range Manchester segment @ cyc=%0d sym=%b len=%0d cyc (hb_idx=%0d)",
                 cyc, sym, len_cyc, hb_cnt);
        err_manch_timing = err_manch_timing + 1;
      end
    end
  endtask

  function automatic [31:0] calc_ieee_crc32_rx(input integer start_idx, input integer nbytes);
    integer i, b;
    reg [31:0] c;
    begin
      c = 32'hFFFF_FFFF;
      for (i = 0; i < nbytes; i = i + 1) begin
        c = c ^ {24'd0, wire_bytes[start_idx + i]};
        for (b = 0; b < 8; b = b + 1) begin
          if (c[0]) c = (c >> 1) ^ 32'hEDB8_8320;
          else      c = (c >> 1);
        end
      end
      calc_ieee_crc32_rx = c ^ 32'hFFFF_FFFF;
    end
  endfunction

  function automatic [31:0] calc_ieee_crc32_host(input integer start_idx, input integer nbytes);
    integer i, b;
    reg [31:0] c;
    begin
      c = 32'hFFFF_FFFF;
      for (i = 0; i < nbytes; i = i + 1) begin
        c = c ^ {24'd0, host_wire[start_idx + i]};
        for (b = 0; b < 8; b = b + 1) begin
          if (c[0]) c = (c >> 1) ^ 32'hEDB8_8320;
          else      c = (c >> 1);
        end
      end
      calc_ieee_crc32_host = c ^ 32'hFFFF_FFFF;
    end
  endfunction

  function automatic [15:0] ones_comp_host(input integer start_idx, input integer nbytes, input [31:0] init_sum);
    integer i;
    reg [31:0] s;
    begin
      s = init_sum;
      for (i = 0; i < nbytes; i = i + 2) begin
        s = s + {16'd0, host_wire[start_idx + i], host_wire[start_idx + i + 1]};
      end
      while (s[31:16] != 16'd0) s = {16'd0, s[15:0]} + {16'd0, s[31:16]};
      ones_comp_host = ~s[15:0];
    end
  endfunction

  function automatic [15:0] ones_comp_rx(input integer start_idx, input integer nbytes, input [31:0] init_sum);
    integer i;
    reg [31:0] s;
    begin
      s = init_sum;
      for (i = 0; i < nbytes; i = i + 2) begin
        s = s + {16'd0, wire_bytes[start_idx + i], wire_bytes[start_idx + i + 1]};
      end
      while (s[31:16] != 16'd0) s = {16'd0, s[15:0]} + {16'd0, s[31:16]};
      ones_comp_rx = ~s[15:0];
    end
  endfunction

  // Build 102B Host -> DUT Ascon-128a Encrypted IPv4/UDP/ITCH Order frame
  reg [127:0] ref_key;
  reg [127:0] frame2_nonce;

  task automatic build_host_ascon_frame(
    input [127:0] nonce,
    input [15:0]  ip_id,
    input reg     tamper_ct_bit
  );
    integer     i;
    reg [127:0] pt_order, ct_out, tag_out;
    reg [15:0]  ip_cs, udp_cs;
    reg [31:0]  pseudo_sum, fcs;
    begin
      for (i = 0; i < WIRE_BYTES; i = i + 1) host_wire[i] = 8'h00;

      // 1. Preamble (7x 0x55) + SFD (0xD5)
      for (i = 0; i < 7; i = i + 1) host_wire[i] = 8'h55;
      host_wire[7] = 8'hD5;

      // 2. Ethernet II Header [8..21]: Dst=02:54:56:30:42:00, Src=02:AA:BB:CC:DD:EE, Type=0x0800
      host_wire[8 + 0]  = 8'h02; host_wire[8 + 1]  = 8'h54; host_wire[8 + 2]  = 8'h56;
      host_wire[8 + 3]  = 8'h30; host_wire[8 + 4]  = 8'h42; host_wire[8 + 5]  = 8'h00;
      host_wire[8 + 6]  = 8'h02; host_wire[8 + 7]  = 8'hAA; host_wire[8 + 8]  = 8'hBB;
      host_wire[8 + 9]  = 8'hCC; host_wire[8 + 10] = 8'hDD; host_wire[8 + 11] = 8'hEE;
      host_wire[8 + 12] = 8'h08; host_wire[8 + 13] = 8'h00;

      // 3. IPv4 Header [22..41]: 10.27.0.99 -> 10.27.0.1, TotalLen=76, Proto=17
      host_wire[8 + 14] = 8'h45; host_wire[8 + 15] = 8'h00;
      host_wire[8 + 16] = 8'h00; host_wire[8 + 17] = 8'd76;
      host_wire[8 + 18] = ip_id[15:8]; host_wire[8 + 19] = ip_id[7:0];
      host_wire[8 + 20] = 8'h40; host_wire[8 + 21] = 8'h00;
      host_wire[8 + 22] = 8'd64; host_wire[8 + 23] = 8'd17;
      host_wire[8 + 24] = 8'h00; host_wire[8 + 25] = 8'h00;
      host_wire[8 + 26] = 8'd10; host_wire[8 + 27] = 8'd27; host_wire[8 + 28] = 8'd0; host_wire[8 + 29] = 8'd99;
      host_wire[8 + 30] = 8'd10; host_wire[8 + 31] = 8'd27; host_wire[8 + 32] = 8'd0; host_wire[8 + 33] = 8'd1;
      ip_cs = ones_comp_host(8 + 14, 20, 32'd0);
      host_wire[8 + 24] = ip_cs[15:8];
      host_wire[8 + 25] = ip_cs[7:0];

      // 4. UDP Header [42..49]: 9000 -> 9001, Len=56
      host_wire[8 + 34] = 8'h23; host_wire[8 + 35] = 8'h28; // 9000
      host_wire[8 + 36] = 8'h23; host_wire[8 + 37] = 8'h29; // 9001
      host_wire[8 + 38] = 8'h00; host_wire[8 + 39] = 8'd56;
      host_wire[8 + 40] = 8'h00; host_wire[8 + 41] = 8'h00;

      // 5. Plaintext = "B:TV0B:1500:1264" (byte 0 at [7:0] .. byte 15 at [127:120])
      pt_order = {
        8'h34, 8'h36, 8'h32, 8'h31, // "1264"
        8'h3A,                      // ":"
        8'h30, 8'h30, 8'h35, 8'h31, // "1500"
        8'h3A,                      // ":"
        8'h42, 8'h30, 8'h56, 8'h54, // "TV0B"
        8'h3A, 8'h42                // "B:"
      };

      // Encrypt via independent 64-bit NIST SP 800-232 Ascon-128a reference!
      ascon128a_ref_26ad_16msg(1'b0, 1'b0, ref_key, nonce, pt_order, ct_out, tag_out);

      // Flip 1 single bit in ciphertext for Frame 1 tamper test (CRC-32 & UDP csum stay VALID!)
      if (tamper_ct_bit) ct_out = ct_out ^ 128'h0000_0000_0000_0000_0000_0000_0100_0000;

      for (i = 0; i < 16; i = i + 1) begin
        host_wire[8 + 42 + i] = nonce[8*i +: 8];
        host_wire[8 + 58 + i] = ct_out[8*i +: 8];
        host_wire[8 + 74 + i] = tag_out[8*i +: 8];
      end

      // 6. Valid RFC 768 UDP Checksum (computed AFTER tamper so L4 passes!)
      pseudo_sum = {16'd0, host_wire[8+26], host_wire[8+27]} +
                   {16'd0, host_wire[8+28], host_wire[8+29]} +
                   {16'd0, host_wire[8+30], host_wire[8+31]} +
                   {16'd0, host_wire[8+32], host_wire[8+33]} +
                   32'd17 + 32'd56;
      udp_cs = ones_comp_host(8 + 34, 56, pseudo_sum);
      if (udp_cs == 16'h0000) udp_cs = 16'hFFFF;
      host_wire[8 + 40] = udp_cs[15:8];
      host_wire[8 + 41] = udp_cs[7:0];

      // 7. Valid IEEE 802.3 CRC-32 FCS [98..101] little-endian (computed AFTER tamper so L2 passes!)
      fcs = calc_ieee_crc32_host(8, 90);
      host_wire[98]  = fcs[7:0];
      host_wire[99]  = fcs[15:8];
      host_wire[100] = fcs[23:16];
      host_wire[101] = fcs[31:24];
      $display("[HOST] Built 102B Ascon-128a UDP/ITCH frame (tamper=%0d, fcs=0x%08h, udp_cs=0x%04h)",
               tamper_ct_bit, fcs, udp_cs);
      $fflush;
    end
  endtask

  task automatic host_send_eth10baset_frame(
    input [127:0] nonce,
    input [15:0]  ip_id,
    input reg     tamper_ct_bit
  );
    integer   i, bi;
    reg [7:0] b;
    reg       bit_v;
    begin
      build_host_ascon_frame(nonce, ip_id, tamper_ct_bit);
      @(posedge clk);
      rx_active <= 1'b1;
      $display("[HOST cyc=%0d] Driving 10.000 Mbps 10BASE-T frame on RD+ (tamper=%0d)...",
               cyc, tamper_ct_bit);
      $fflush;
      for (i = 0; i < WIRE_BYTES; i = i + 1) begin
        b = host_wire[i];
        for (bi = 0; bi < 8; bi = bi + 1) begin
          bit_v = b[bi];
          rd_p <= ~bit_v;
          repeat (HB_EXP_CYC) @(posedge clk);
          rd_p <= bit_v;
          repeat (HB_EXP_CYC) @(posedge clk);
        end
      end
      // TP_IDL: +V hold (22 cyc = 275 ns) -> differential idle 0
      rd_p <= 1'b1;
      repeat (22) @(posedge clk);
      rd_p <= 1'b0;
      rx_active <= 1'b0;
      $display("[HOST cyc=%0d] Finished driving 10BASE-T frame on RD+ (rx_flash_txns=%0d)",
               cyc, rx_flash_txns);
      $fflush;
    end
  endtask

  always @(posedge clk) begin
    cyc <= cyc + 1;

    if (rx_v) begin
      $display("[UART cyc=%0d] rx=0x%02h", cyc, rx_b);
      $fflush;
      if (rx_b == 8'h51)       got_51 <= 1'b1;
      else if (rx_b == 8'h52)  got_52 <= 1'b1;
      else if (rx_b == 8'hAA)  got_aa <= 1'b1;
      else if ((rx_b & 8'hF0) == 8'hF0) begin
        got_fail  <= 1'b1;
        fail_code <= rx_b;
      end
    end

    if (rst_n && reset_done) begin
      if (rx_active && prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0)
        rx_flash_txns <= rx_flash_txns + 1;
      if (tx_state == ST_FRAME && prev_fl_cs_n === 1'b1 && fl_cs_n === 1'b0)
        tx_flash_txns <= tx_flash_txns + 1;
      prev_fl_cs_n <= fl_cs_n;

      if (td_pair === 2'b11 || td_pair === 2'bxx || ^td_pair === 1'bx) begin
        $display("[ERR DIFF] Illegal TD pair %b @ cyc=%0d", td_pair, cyc);
        err_diff_glitch <= err_diff_glitch + 1;
      end

      if (!allow_dut_tx && td_pair != 2'b00) begin
        $display("[ERR EARLY TX] Unexpected TD pair %b @ cyc=%0d while Frame 1 tamper was active!", td_pair, cyc);
        early_tx_glitches <= early_tx_glitches + 1;
      end

      case (tx_state)
        ST_IDLE: begin
          if (td_pair == 2'b01) begin
            tx_state  <= ST_POS_INIT;
            cur_sym   <= 2'b01;
            seg_start <= cyc;
            seg_len   <= 1;
          end else if (td_pair == 2'b10) begin
            tx_state        <= ST_FRAME;
            cur_sym         <= 2'b10;
            seg_start       <= cyc;
            seg_len         <= 1;
            frame_start_cyc <= cyc;
            hb_cnt          <= 0;
            if (fl_cs_n === 1'b0) tx_flash_txns <= tx_flash_txns + 1;
          end
        end

        ST_POS_INIT: begin
          if (td_pair == 2'b01) begin
            seg_len <= seg_len + 1;
          end else if (td_pair == 2'b00) begin
            tx_state <= ST_IDLE;
            cur_sym  <= 2'b00;
            seg_len  <= 0;
          end else if (td_pair == 2'b10) begin
            frame_start_cyc <= seg_start;
            hb_cnt          <= 0;
            record_segment(2'b01, seg_len);
            tx_state <= ST_FRAME;
            cur_sym  <= 2'b10;
            seg_len  <= 1;
          end
        end

        ST_FRAME: begin
          if (td_pair == cur_sym) begin
            seg_len <= seg_len + 1;
          end else if (td_pair == 2'b01 || td_pair == 2'b10) begin
            record_segment(cur_sym, seg_len);
            cur_sym <= td_pair;
            seg_len <= 1;
          end else if (td_pair == 2'b00) begin
            frame_end_cyc <= cyc;
            if (cur_sym != 2'b01) begin
              $display("[ERR TP_IDL] Frame ended from sym=%b (expected 2'b01 +V HIGH!)", cur_sym);
              err_manch_code <= err_manch_code + 1;
            end else begin
              tp_idl_total_hi_cyc <= seg_len;
              if ((hb_cnt & 1) == 1) begin
                if (hb_cnt < 2048) begin
                  hb_buf[hb_cnt] = 1'b1;
                  hb_cnt = hb_cnt + 1;
                end
                tp_idl_after_bit_cyc <= seg_len - HB_EXP_CYC;
              end else begin
                tp_idl_after_bit_cyc <= seg_len;
              end
            end
            frame_cnt <= frame_cnt + 1;
            tx_state  <= ST_IDLE;
            cur_sym   <= 2'b00;
            seg_len   <= 0;
          end
        end
        default: tx_state <= ST_IDLE;
      endcase
    end
  end

  // Protocol & Cryptographic Verification Variables
  integer     k, bi, total_bits, errs;
  integer     tamper_rejected, rx_aead_ok, tx_aead_ok;
  reg [7:0]   cur_byte;
  reg [31:0]  wire_fcs, calc_fcs, ieee_res, tag_hi, udp_pseudo;
  reg [15:0]  eth_type, ip_csum, udp_csum, ip_totlen, udp_sport, udp_dport, udp_len;
  reg [127:0] rx_nonce, exp_nonce, rx_ct, rx_tag, dec_pt, calc_tag, exp_ack_pt;

  initial begin
    if (!$value$plusargs("HEX_FILE=%s", hex_path)) begin
      $display("[ERROR] Missing +HEX_FILE=...");
      $finish;
    end
    void'($value$plusargs("MAX_CYC=%d", max_cyc));

    $readmemh(hex_path, u_flash.mem);

    ref_key = ref_toeplitz_puf_kdf(1'b0);
    $display("[TB] Independent Toeplitz PUF Root Key K = 0x%032h", ref_key);
    $fflush;

    // Mandatory Pass-5D gated-FF async reset sequence (negedge rst_n, ui_in[7:6]=2'b00 static!)
    #1;
    rst_n = 1'b0;
    repeat (8) @(posedge clk);
    @(negedge clk);
    rst_n = 1'b1;
    repeat (2) @(posedge clk);
    reset_done = 1;

    // Step 1: Wait for DUT ready byte 0x51 (armed for Frame 1 Tamper Test)
    while (!got_51 && !got_fail && cyc < max_cyc) @(posedge clk);
    if (got_51 && !got_fail) begin
      repeat (4000) @(posedge clk);
      if (fl_cs_n !== 1'b1) begin
        while (fl_cs_n !== 1'b1 && cyc < max_cyc) @(posedge clk);
        repeat (64) @(posedge clk);
      end
      // Frame 1: Valid Eth/IPv4/UDP + Valid CRC-32, 1-bit TAMPERED Ascon-128a CT -> MUST DROP!
      host_send_eth10baset_frame(128'h0F0E0D0C_0B0A0908_07060504_03020100, 16'h1801, 1'b1);
    end

    // Step 2: Wait for DUT ready byte 0x52 (proves Frame 1 tamper rejected with ZERO TX!)
    while (!got_52 && !got_fail && cyc < max_cyc) @(posedge clk);
    if (got_52 && !got_fail) begin
      repeat (4000) @(posedge clk);
      if (fl_cs_n !== 1'b1) begin
        while (fl_cs_n !== 1'b1 && cyc < max_cyc) @(posedge clk);
        repeat (64) @(posedge clk);
      end
      allow_dut_tx <= 1'b1;
      frame2_nonce = 128'h1F1E1D1C_1B1A1918_17161514_13121110;
      // Frame 2: Authentic Ascon-128a Encrypted ITCH Order ("B:TV0B:1500:1264")
      host_send_eth10baset_frame(frame2_nonce, 16'h1802, 1'b0);
    end

    // Step 3: Wait for DUT to transmit Encrypted ITCH Ack and emit UART 0xAA
    while (!got_aa && !got_fail && cyc < max_cyc) @(posedge clk);
    repeat (20) @(posedge clk);

    errs            = 0;
    tamper_rejected = (got_52 && early_tx_glitches == 0) ? 1 : 0;
    rx_aead_ok      = (got_aa && !got_fail && frame_cnt == 1) ? 1 : 0;
    tx_aead_ok      = 0;
    wire_fcs        = 32'h0;
    tag_hi          = 32'h0;

    $display("======================================================================");
    $display("TRACK 18 D1: ASCON-128a ENCRYPTED 10BASE-T GATEWAY WIRE REPORT @ 80 MHz");
    $display("======================================================================");
    $display("Cycles=%0d | UART 0x51=%b 0x52=%b 0xAA=%b fail=%b(0x%02h) | Flash 0x03=%0d 0xEB=%0d errs=%0d/%0d rx_cs0=%0d tx_cs0=%0d",
             cyc, got_51, got_52, got_aa, got_fail, fail_code,
             u_flash.txns_03, u_flash.txns_eb, u_flash.err_illegal_cmd, u_flash.err_r1_mode,
             rx_flash_txns, tx_flash_txns);
    $fflush;

    if (!got_51 || !got_52 || !got_aa || got_fail) begin
      $display("[FAIL] Firmware did not complete Frame1(Tamper)->Frame2(AEAD)->0xAA (fail=0x%02h)!", fail_code);
      errs = errs + 1;
    end
    if (u_flash.err_illegal_cmd != 0 || u_flash.err_r1_mode != 0 || u_flash.txns_eb == 0) begin
      $display("[FAIL] QSPI Flash protocol error!");
      errs = errs + 1;
    end
    if (rx_flash_txns != 0) begin
      $display("[FAIL] Flash CS0# toggled %0d times during active RX (expected 0)!", rx_flash_txns);
      errs = errs + 1;
    end else begin
      $display("[OK] Flash CS0# during BOTH active RX frames: 0 txns (1-line I-Cache resident!)");
    end
    if (tx_flash_txns != 0) begin
      $display("[FAIL] Flash CS0# toggled %0d times during active TX (expected 0)!", tx_flash_txns);
      errs = errs + 1;
    end else begin
      $display("[OK] Flash CS0# during active TX Reply: 0 txns (2-line I-Cache resident!)");
    end
    if (err_diff_glitch != 0) begin
      $display("[FAIL] Differential complementarity violated (%0d glitches)!", err_diff_glitch);
      errs = errs + 1;
    end
    if (!tamper_rejected) begin
      $display("[FAIL] Frame 1 (1-bit Ascon-128a CT tamper) was NOT cleanly rejected (got_52=%b early_tx=%0d)!",
               got_52, early_tx_glitches);
      errs = errs + 1;
    end else begin
      $display("[OK] Frame 1 (valid L2/L3/L4, 1-bit tampered Ascon-128a CT) REJECTED with 0 TX activity!");
    end

    if (frame_cnt != 1) begin
      $display("[FAIL] Expected 1 transmitted Ascon-128a ITCH Ack frame, observed %0d!", frame_cnt);
      errs = errs + 1;
    end else begin
      $display("[OK] TX Ascon-128a ITCH Ack captured: start_cyc=%0d end_cyc=%0d half_bits=%0d",
               frame_start_cyc, frame_end_cyc, hb_cnt);
      $display("     Manchester Timing: 1T=%0d..%0d cyc (n=%0d), 2T=%0d..%0d cyc (n=%0d) -> half-bit=%.3f..%.3f ns (jitter=%.3f ns)",
               min_1t_cyc, max_1t_cyc, cnt_1t, min_2t_cyc, max_2t_cyc, cnt_2t,
               min_hb_ns, max_hb_ns, max_hb_ns - min_hb_ns);

      if (err_manch_timing != 0 || min_1t_cyc != HB_EXP_CYC || max_1t_cyc != HB_EXP_CYC ||
          min_2t_cyc != (2 * HB_EXP_CYC) || max_2t_cyc != (2 * HB_EXP_CYC)) begin
        $display("[FAIL] TX Manchester half-bit timing jitter detected (errs=%0d)!", err_manch_timing);
        errs = errs + 1;
      end else begin
        $display("[OK] TX Manchester Half-Bit Timing: STRICT 50.000..50.000 ns (0.000 ns jitter across %0d half-bits!)", WIRE_HB);
      end
      if (tp_idl_after_bit_cyc < TP_IDL_MIN_C) begin
        $display("[FAIL] TP_IDL too short: %0d cyc (< 250.000 ns)!", tp_idl_after_bit_cyc);
        errs = errs + 1;
      end
      if (hb_cnt != WIRE_HB) begin
        $display("[FAIL] Expected %0d Manchester half-bits (%0dB), got %0d!", WIRE_HB, WIRE_BYTES, hb_cnt);
        errs = errs + 1;
      end else begin
        total_bits    = hb_cnt / 2;
        wire_byte_cnt = total_bits / 8;
        for (k = 0; k < wire_byte_cnt; k = k + 1) begin
          cur_byte = 8'h00;
          for (bi = 0; bi < 8; bi = bi + 1) begin
            if (hb_buf[2*(k*8 + bi)] == 1'b1 && hb_buf[2*(k*8 + bi) + 1] == 1'b0) begin
              cur_byte[bi] = 1'b0;
            end else if (hb_buf[2*(k*8 + bi)] == 1'b0 && hb_buf[2*(k*8 + bi) + 1] == 1'b1) begin
              cur_byte[bi] = 1'b1;
            end else begin
              err_manch_code = err_manch_code + 1;
            end
          end
          wire_bytes[k] = cur_byte;
        end

        if (err_manch_code != 0) begin
          $display("[FAIL] %0d TX Manchester coding violations!", err_manch_code);
          errs = errs + 1;
        end

        // 1. Preamble + SFD
        for (k = 0; k < 7; k = k + 1) begin
          if (wire_bytes[k] !== 8'h55) errs = errs + 1;
        end
        if (wire_bytes[7] !== 8'hD5) errs = errs + 1;

        // 2. Ethernet II + IPv4 + UDP Headers & RFC 791/768 Checksums
        eth_type  = {wire_bytes[8+12], wire_bytes[8+13]};
        ip_totlen = {wire_bytes[8+16], wire_bytes[8+17]};
        ip_csum   = ones_comp_rx(8 + 14, 20, 32'd0);
        udp_sport = {wire_bytes[8+34], wire_bytes[8+35]};
        udp_dport = {wire_bytes[8+36], wire_bytes[8+37]};
        udp_len   = {wire_bytes[8+38], wire_bytes[8+39]};
        udp_pseudo = {16'd0, wire_bytes[8+26], wire_bytes[8+27]} +
                     {16'd0, wire_bytes[8+28], wire_bytes[8+29]} +
                     {16'd0, wire_bytes[8+30], wire_bytes[8+31]} +
                     {16'd0, wire_bytes[8+32], wire_bytes[8+33]} +
                     32'd17 + {16'd0, udp_len};
        udp_csum  = ones_comp_rx(8 + 34, 56, udp_pseudo);

        $display("[L2/L3/L4] EthType=0x%04h IPv4 len=%0d csum_res=0x%04h UDP %0d->%0d len=%0d csum_res=0x%04h",
                 eth_type, ip_totlen, ip_csum, udp_sport, udp_dport, udp_len, udp_csum);
        if (eth_type !== 16'h0800 || ip_totlen !== 16'd76 || ip_csum !== 16'h0000 ||
            udp_sport !== 16'd9001 || udp_dport !== 16'd9000 || udp_len !== 16'd56 || udp_csum !== 16'h0000) begin
          $display("[FAIL] L2/L3/L4 header or checksum error!");
          errs = errs + 1;
        end else begin
          $display("[OK] Ethernet II + IPv4 RFC 791 + UDP RFC 768 checksums (0x0000) verified!");
        end

        // 3. IEEE 802.3 CRC-32 FCS + Residue 0x2144DF1C
        wire_fcs = {wire_bytes[101], wire_bytes[100], wire_bytes[99], wire_bytes[98]};
        calc_fcs = calc_ieee_crc32_rx(8, 90);
        ieee_res = calc_ieee_crc32_rx(8, 94);
        $display("[L2 CRC-32] Wire FCS=0x%08h Calc FCS=0x%08h Residue=0x%08h (expect 0x2144df1c)",
                 wire_fcs, calc_fcs, ieee_res);
        if (wire_fcs !== calc_fcs || ieee_res !== 32'h2144_DF1C) begin
          $display("[FAIL] TX IEEE 802.3 CRC-32 FCS mismatch!");
          errs = errs + 1;
        end else begin
          $display("[OK] TX IEEE 802.3 CRC-32 FCS + residue 0x2144DF1C bit-exact!");
        end

        // 4. Independent SystemVerilog NIST SP 800-232 Ascon-128a Decrypt & Tag Verification
        for (k = 0; k < 16; k = k + 1) begin
          rx_nonce[8*k +: 8] = wire_bytes[8 + 42 + k];
          rx_ct[8*k +: 8]    = wire_bytes[8 + 58 + k];
          rx_tag[8*k +: 8]   = wire_bytes[8 + 74 + k];
        end
        tag_hi    = {wire_bytes[8+74], wire_bytes[8+75], wire_bytes[8+76], wire_bytes[8+77]};
        exp_nonce = {frame2_nonce[127:32], frame2_nonce[31:0] + 32'd1};

        ascon128a_ref_26ad_16msg(1'b1, 1'b1, ref_key, rx_nonce, rx_ct, dec_pt, calc_tag);

        // Expected plaintext: "ACK:TV0B:1500 OK" (byte 0='A' at [7:0] .. byte 15='K' at [127:120])
        exp_ack_pt = {
          8'h4B, 8'h4F, 8'h20,        // " OK"
          8'h30, 8'h30, 8'h35, 8'h31, // "1500"
          8'h3A,                      // ":"
          8'h42, 8'h30, 8'h56, 8'h54, // "TV0B"
          8'h3A, 8'h4B, 8'h43, 8'h41  // "ACK:"
        };

        $display("[L7 ASCON-128a] Nonce OK=%b | Tag Wire=0x%032h Calc=0x%032h",
                 (rx_nonce === exp_nonce), rx_tag, calc_tag);
        $display("[L7 PLAINTEXT]  Decrypted=\"%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c%c\" (expect \"ACK:TV0B:1500 OK\")",
                 dec_pt[7:0],     dec_pt[15:8],    dec_pt[23:16],   dec_pt[31:24],
                 dec_pt[39:32],   dec_pt[47:40],   dec_pt[55:48],   dec_pt[63:56],
                 dec_pt[71:64],   dec_pt[79:72],   dec_pt[87:80],   dec_pt[95:88],
                 dec_pt[103:96],  dec_pt[111:104], dec_pt[119:112], dec_pt[127:120]);
        $fflush;

        if (rx_nonce === exp_nonce && rx_tag === calc_tag && dec_pt === exp_ack_pt) begin
          tx_aead_ok = 1;
          $display("[OK] Independent 64-bit NIST SP 800-232 Ascon-128a 128-bit Tag & Plaintext BIT-EXACT!");
        end else begin
          $display("[FAIL] Ascon-128a reply nonce/tag/plaintext mismatch!");
          errs = errs + 1;
        end
      end
    end

    $display("======================================================================");
    if (errs == 0 && tamper_rejected == 1 && rx_aead_ok == 1 && tx_aead_ok == 1) begin
      $display("RESULT T18_ASCON_ETH10BASET PASS clk_mhz=80.0 tamper_rejected=%0d rx_aead_ok=%0d tx_aead_ok=%0d tx_hb_min_ns=%.3f tx_hb_max_ns=%.3f rx_cs0=%0d tx_cs0=%0d fcs=0x%08x tag_hi=0x%08x cyc=%0d",
               tamper_rejected, rx_aead_ok, tx_aead_ok, min_hb_ns, max_hb_ns,
               rx_flash_txns, tx_flash_txns, wire_fcs, tag_hi, cyc);
    end else begin
      $display("RESULT T18_ASCON_ETH10BASET FAIL errs=%0d tamper=%0d rx_aead=%0d tx_aead=%0d cyc=%0d",
               errs, tamper_rejected, rx_aead_ok, tx_aead_ok, cyc);
    end
    $display("======================================================================");
    $fflush;
    $finish;
  end
endmodule
