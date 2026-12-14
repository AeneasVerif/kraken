// ============================================================================
// TT27a Fast ADC — Synthesizable <= 95 MHz (SS) / 145 MHz (TT) 1.20 V Digital Backend
// Target PDK: IHP SG13CMOS5L (sg13cmos5l_stdcell + RM_IHPSG13_1P_256x16_c2_bm_bist)
//
// Features:
//   - Clockless SPI Mode-0 CSR interface (ID=0x27AD, ALIVE=0xA55A readable even if clk=0)
//   - Atomic anti-tearing snapshot latch for multi-byte EOC telemetry & ring-osc freq counter
//   - 4-slice redundant-12b -> 10b/8b radix decoder + programmable per-slice offset & 5b shift-add gain cal
//   - Background 64-sample per-slice DC offset accumulator
//   - Real RM_IHPSG13_1P_256x16_c2_bm_bist SRAM burst capture (256x10b or 512x8b packed!)
//   - Async EOC conversion-time min/max/timeout telemetry + gated clk_div4 frequency counter
//   - On-die ETS edge sampler & 5-bit vernier controller + Kelvin/ATEST mux control
//   - Strict ena=0 safe-off gating (forces analog & SRAM disabled for < 1 uA idle!)
// ============================================================================
`timescale 1ns/10ps
`default_nettype none

module tt_um_tt27a_fast_adc_dig (
    input  wire        clk,
    input  wire        rst_n,
    input  wire        ena,

    // TT27a digital pins
    input  wire [7:0]  ui_in,
    output wire [7:0]  uo_out,
    input  wire [7:0]  uio_in,
    output wire [7:0]  uio_out,
    output wire [7:0]  uio_oe,

    // Interface to TT27a analog macro (4x SAR bank + 4ph clk + ETS + test hooks)
    output wire        ana_ena,
    output wire        ana_rst_n,
    output wire        ana_mode_8b,
    output wire        ana_mode_1x,
    output wire        ana_sel_ro,
    output wire [2:0]  ana_ro_trim,
    output wire        ana_ets_en,
    output wire        ana_ets_trig,
    output wire [4:0]  ana_vernier,
    output wire [1:0]  ana_atest_sel,
    output wire        ana_ext_clk,

    input  wire [11:0] s0_d,
    input  wire [11:0] s1_d,
    input  wire [11:0] s2_d,
    input  wire [11:0] s3_d,
    input  wire [3:0]  s_eoc,
    input  wire        ana_clk_div4
);
    // (unused bit sink placed at bottom of module after all declarations)

    // ------------------------------------------------------------------------
    // 1. SPI Mode-0 CSR Controller (Pure spi_sclk domain — works even if clk=0!)
    //    24-bit frame: [23]=WR, [22:16]=ADDR[6:0], [15:0]=WDATA / RDATA
    // ------------------------------------------------------------------------
    wire spi_cs_n = ui_in[0];
    wire spi_sclk = ui_in[1];
    wire spi_mosi = ui_in[2];

    reg [23:0] spi_rx_shift;
    reg [15:0] spi_tx_shift;
    reg [4:0]  spi_bit_cnt;

    // Configuration registers (8-bit signed offset + 5-bit sign-magnitude shift-add gain: 1.0 +- mag/256)
    reg [15:0] csr_ctrl;
    reg [15:0] csr_cmd;
    reg signed [7:0] csr_off0, csr_off1, csr_off2, csr_off3;
    reg [4:0]  csr_gerr0, csr_gerr1, csr_gerr2, csr_gerr3; // [4]=sign (1=sub), [3:0]=mag/256 (+-5.86% in 0.39% steps)
    reg [7:0]  csr_sram_rd_addr;
    reg        csr_sram_rd_req_tog;

    // Telemetry snapshot registers (updated in clk domain, frozen atomically by snapshot_freeze!)
    reg [15:0] snap_status;
    reg [15:0] snap_eoc_telem;
    reg [15:0] snap_ro_freq;
    reg [15:0] snap_cal_acc;
    reg [15:0] sram_rd_data_hold;
    reg        burst_busy;
    reg [7:0]  burst_wr_addr;
    reg [1:0]  spi_busy_sync;

    // Readback mux (ADDR[6:0] arrives on bit 7 -> latch TX word on bit 7 falling edge!)
    reg [15:0] spi_rd_mux;
    wire [6:0] spi_rx_addr = spi_rx_shift[6:0];
    always @(*) begin
        case (spi_rx_addr)
            7'h00:   spi_rd_mux = 16'h27AD;  // Clockless CHIP_ID
            7'h01:   spi_rd_mux = 16'hA55A;  // Clockless ALIVE_MAGIC
            7'h02:   spi_rd_mux = csr_ctrl;
            7'h03:   spi_rd_mux = csr_cmd;
            7'h04:   spi_rd_mux = {{8{csr_off0[7]}}, csr_off0};
            7'h05:   spi_rd_mux = {{8{csr_off1[7]}}, csr_off1};
            7'h06:   spi_rd_mux = {{8{csr_off2[7]}}, csr_off2};
            7'h07:   spi_rd_mux = {{8{csr_off3[7]}}, csr_off3};
            7'h08:   spi_rd_mux = {11'd0, csr_gerr0};
            7'h09:   spi_rd_mux = {11'd0, csr_gerr1};
            7'h0A:   spi_rd_mux = {11'd0, csr_gerr2};
            7'h0B:   spi_rd_mux = {11'd0, csr_gerr3};
            7'h0C:   spi_rd_mux = snap_status;
            7'h0D:   spi_rd_mux = snap_eoc_telem;
            7'h0E:   spi_rd_mux = snap_ro_freq;
            7'h0F:   spi_rd_mux = snap_cal_acc;
            7'h10:   spi_rd_mux = {8'd0, csr_sram_rd_addr};
            7'h11:   spi_rd_mux = sram_rd_data_hold;
            default: spi_rd_mux = 16'h0000;
        endcase
    end

    // SPI RX on rising edge of spi_sclk (gated by ena so unselected TT projects ignore shared ui_in!)
    wire spi_frame_rst_n = rst_n & ~spi_cs_n & ena;
    always @(posedge spi_sclk or negedge spi_frame_rst_n) begin
        if (!spi_frame_rst_n) begin
            spi_rx_shift <= 24'd0;
            spi_bit_cnt  <= 5'd0;
        end else begin
            spi_rx_shift <= {spi_rx_shift[22:0], spi_mosi};
            if (spi_bit_cnt < 5'd24)
                spi_bit_cnt <= spi_bit_cnt + 5'd1;
        end
    end

    // Synchronize burst_busy into spi_sclk domain to prevent 0x11 auto-increment while SRAM is busy
    always @(posedge spi_sclk or negedge rst_n) begin
        if (!rst_n)
            spi_busy_sync <= 2'b00;
        else
            spi_busy_sync <= {spi_busy_sync[0], burst_busy};
    end

    // SPI CSR write commit on bit 23 rising edge (strictly gated by ena!)
    wire [23:0] spi_rx_next = {spi_rx_shift[22:0], spi_mosi};
    always @(posedge spi_sclk or negedge rst_n) begin
        if (!rst_n) begin
            csr_ctrl            <= 16'h0080; // cal_en=1, adc_run=0 (safe!)
            csr_cmd             <= 16'h0000;
            csr_off0            <= 8'sd0;
            csr_off1            <= 8'sd0;
            csr_off2            <= 8'sd0;
            csr_off3            <= 8'sd0;
            csr_gerr0           <= 5'd0;     // 0 -> gain = 1.000
            csr_gerr1           <= 5'd0;
            csr_gerr2           <= 5'd0;
            csr_gerr3           <= 5'd0;
            csr_sram_rd_addr    <= 8'd0;
            csr_sram_rd_req_tog <= 1'b0;
        end else if (ena && !spi_cs_n && spi_bit_cnt == 5'd23) begin
            if (spi_rx_next[23]) begin
                case (spi_rx_next[22:16])
                    7'h02: csr_ctrl         <= spi_rx_next[15:0];
                    7'h03: csr_cmd          <= spi_rx_next[15:0];
                    7'h04: csr_off0         <= $signed(spi_rx_next[7:0]);
                    7'h05: csr_off1         <= $signed(spi_rx_next[7:0]);
                    7'h06: csr_off2         <= $signed(spi_rx_next[7:0]);
                    7'h07: csr_off3         <= $signed(spi_rx_next[7:0]);
                    7'h08: csr_gerr0        <= spi_rx_next[4:0];
                    7'h09: csr_gerr1        <= spi_rx_next[4:0];
                    7'h0A: csr_gerr2        <= spi_rx_next[4:0];
                    7'h0B: csr_gerr3        <= spi_rx_next[4:0];
                    7'h10: if (!spi_busy_sync[1]) begin
                        csr_sram_rd_addr    <= spi_rx_next[7:0];
                        csr_sram_rd_req_tog <= ~csr_sram_rd_req_tog;
                    end
                    default: ;
                endcase
            end else if (spi_rx_next[22:16] == 7'h11 && !spi_busy_sync[1]) begin
                csr_sram_rd_addr    <= csr_sram_rd_addr + 8'd1;
                csr_sram_rd_req_tog <= ~csr_sram_rd_req_tog;
            end
        end
    end

    // SPI TX on falling edge of spi_sclk (Mode 0)
    always @(negedge spi_sclk or negedge spi_frame_rst_n) begin
        if (!spi_frame_rst_n) begin
            spi_tx_shift <= 16'd0;
        end else if (spi_bit_cnt == 5'd8) begin
            spi_tx_shift <= spi_rd_mux;
        end else if (spi_bit_cnt > 5'd8) begin
            spi_tx_shift <= {spi_tx_shift[14:0], 1'b0};
        end
    end
    wire spi_miso = spi_cs_n ? 1'b0 : spi_tx_shift[15];

    // ------------------------------------------------------------------------
    // 2. Per-Slice EOC-Clocked Shadow Capture + Toggle CDC & Strict ena=0 Safe-Off
    //    Latches s{0..3}_d[11:0] on posedge s_eoc[i] BEFORE the next track pulse ph[i]
    //    resets sar_logic_slice SR latches, and hands off via toggle-CDC (immune to
    //    short < T_clk EOC pulses and holding d_cap static for the entire next T_slice!).
    // ------------------------------------------------------------------------
    reg [11:0] eoc_cap_d0, eoc_cap_d1, eoc_cap_d2, eoc_cap_d3;
    reg        eoc_cap_tog0, eoc_cap_tog1, eoc_cap_tog2, eoc_cap_tog3;
    always @(posedge s_eoc[0]) eoc_cap_d0 <= s0_d;
    always @(posedge s_eoc[1]) eoc_cap_d1 <= s1_d;
    always @(posedge s_eoc[2]) eoc_cap_d2 <= s2_d;
    always @(posedge s_eoc[3]) eoc_cap_d3 <= s3_d;
    always @(posedge s_eoc[0] or negedge rst_n) begin
        if (!rst_n) eoc_cap_tog0 <= 1'b0; else eoc_cap_tog0 <= ~eoc_cap_tog0;
    end
    always @(posedge s_eoc[1] or negedge rst_n) begin
        if (!rst_n) eoc_cap_tog1 <= 1'b0; else eoc_cap_tog1 <= ~eoc_cap_tog1;
    end
    always @(posedge s_eoc[2] or negedge rst_n) begin
        if (!rst_n) eoc_cap_tog2 <= 1'b0; else eoc_cap_tog2 <= ~eoc_cap_tog2;
    end
    always @(posedge s_eoc[3] or negedge rst_n) begin
        if (!rst_n) eoc_cap_tog3 <= 1'b0; else eoc_cap_tog3 <= ~eoc_cap_tog3;
    end
    wire [3:0] eoc_cap_tog = {eoc_cap_tog3, eoc_cap_tog2, eoc_cap_tog1, eoc_cap_tog0};

    reg [2:0]  cdc_burst_arm, cdc_ext_arm, cdc_sram_req, cdc_ets_tog, cdc_eoc_clr;
    reg [1:0]  cdc_snap_frz;
    reg [3:0]  eoc_s1, eoc_s2, eoc_prev;
    reg [1:0]  div4_s;
    reg        div4_prev;
    reg [2:0]  ext_trig_sync; // 3-FF synchronizer (eliminates 1-FF metastability on ui_in[4]!)

    // 2-bit async ripple pre-scaler on ana_clk_div4 (ro_fast/16) -> ro_fast/64 = clk_m/16 (alias-free up to 1.0 GHz RO)
    reg [1:0] ro_presc;
    always @(posedge ana_clk_div4 or negedge rst_n) begin
        if (!rst_n)
            ro_presc <= 2'd0;
        else
            ro_presc <= ro_presc + 2'd1;
    end

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            cdc_burst_arm <= 3'd0;
            cdc_ext_arm   <= 3'd0;
            cdc_snap_frz  <= 2'd0;
            cdc_sram_req  <= 3'd0;
            cdc_ets_tog   <= 3'd0;
            cdc_eoc_clr   <= 3'd0;
            eoc_s1        <= 4'd0;
            eoc_s2        <= 4'd0;
            eoc_prev      <= 4'd0;
            div4_s        <= 2'd0;
            div4_prev     <= 1'b0;
            ext_trig_sync <= 3'd0;
        end else begin
            cdc_burst_arm <= {cdc_burst_arm[1:0], csr_cmd[0]};
            cdc_ext_arm   <= {cdc_ext_arm[1:0],   ui_in[5]};
            cdc_snap_frz  <= {cdc_snap_frz[0],    csr_cmd[2]};
            cdc_sram_req  <= {cdc_sram_req[1:0],  csr_sram_rd_req_tog};
            cdc_ets_tog   <= {cdc_ets_tog[1:0],   csr_cmd[3]};
            cdc_eoc_clr   <= {cdc_eoc_clr[1:0],   csr_cmd[6]};
            eoc_s1        <= eoc_cap_tog;
            eoc_s2        <= eoc_s1;
            eoc_prev      <= eoc_s2;
            div4_s        <= {div4_s[0], ro_presc[1]};
            div4_prev     <= div4_s[1];
            ext_trig_sync <= {ext_trig_sync[1:0], ui_in[4]};
        end
    end

    wire burst_arm_rise = (cdc_burst_arm[1] & ~cdc_burst_arm[2]) | (cdc_ext_arm[1] & ~cdc_ext_arm[2]);
    wire sram_req_pulse = cdc_sram_req[1]  ^  cdc_sram_req[2];
    wire ets_fire_pulse = cdc_ets_tog[1]   ^  cdc_ets_tog[2];
    wire ext_trig_rise  = ext_trig_sync[1] & ~ext_trig_sync[2];
    wire eoc_clr_pulse  = cdc_eoc_clr[1]   & ~cdc_eoc_clr[2];
    wire snap_frozen    = cdc_snap_frz[1];
    wire [3:0] eoc_rise = eoc_s2 ^ eoc_prev;

    // Strict ena=0 safe-off analog control outputs (EVERY analog pin forced 0 when ena=0 -> protects shared ua[4]!)
    assign ana_ena       = ena & csr_ctrl[0];
    assign ana_rst_n     = rst_n & ena;
    assign ana_mode_8b   = ena & (csr_ctrl[1] | ui_in[6]);
    assign ana_mode_1x   = ena & (csr_ctrl[2] | ui_in[7]);
    assign ana_sel_ro    = ena & csr_ctrl[3];
    assign ana_ro_trim   = ena ? csr_ctrl[6:4]   : 3'd0;
    assign ana_ets_en    = ena & csr_ctrl[8];
    assign ana_vernier   = ena ? csr_ctrl[13:9]  : 5'd0;
    assign ana_atest_sel = ena ? csr_ctrl[15:14] : 2'd0;
    assign ana_ext_clk   = ena ? ui_in[3]        : 1'b0;

    // Crisp 3-cycle ETS trigger pulse when commanded by SPI or synchronized external pin
    reg [1:0] ets_pulse_cnt;
    always @(posedge clk or negedge rst_n) begin
        if (!rst_n)
            ets_pulse_cnt <= 2'd0;
        else if (!ena)
            ets_pulse_cnt <= 2'd0;
        else if (ets_fire_pulse || ext_trig_rise)
            ets_pulse_cnt <= 2'd3;
        else if (ets_pulse_cnt != 2'd0)
            ets_pulse_cnt <= ets_pulse_cnt - 2'd1;
    end
    assign ana_ets_trig = (ets_pulse_cnt != 2'd0) & ana_ets_en;

    // ------------------------------------------------------------------------
    // 3. Exact Split-CDAC Redundant 12b -> Signed Radix Decoder + 4-Slice Offset & Gain Cal DSP
    //    Matches physical M2-M4 split-CDAC topology (b11..b5 MSB bank + Cb=2Cu bridge + b4..b0 LSB bank):
    //      - LSB sub-DAC (b4..b0): exact 2:1 binary ratio (b4=+-8, b3=+-4, b2=+-2, b1=+-1, b0=+-0.5)
    //      - MSB bank (b11..b5): scaled by 9/8 (1.125x, matching 1.10-1.18x physical bridge ratio!)
    //      - mode_8b masks d[1:0] to 2'b10 (zero-bias mid-tread) instead of 2'b00 (-1.5 LSB bias)
    // ------------------------------------------------------------------------
    function automatic signed [11:0] decode_radix12(input [11:0] d, input m8b);
        reg signed [11:0] msb_core;
        reg signed [11:0] msb_scaled;
        reg signed [11:0] lsb_sub;
        reg [1:0] d_lo;
        begin
            // MSB bank (b11..b5, nominal weights 256,128,64,64,32,16,8 -> sum +-568; 6b core [0..1008] centered at 504 + b8 redundant +-64)
            msb_core   = ($signed({2'b00, d[11:9], d[7:5], 4'b0000}) - 12'sd504) + (d[8] ? 12'sd64 : -12'sd64);
            // Physical bridge scale: 9/8 = 1 + 1/8 (matches pre-PEX 1.10x and RC-PEX 1.18x b5/b4 ratio!)
            msb_scaled = msb_core + (msb_core >>> 3);
            // LSB sub-DAC behind Cb (b4..b0 = +-8, +-4, +-2, +-1, +-0.5 -> exact 2:1 ratio!)
            d_lo       = m8b ? 2'b10 : d[1:0];
            lsb_sub    = $signed({7'd0, d[4:2], d_lo}) - 12'sd16;
            decode_radix12 = msb_scaled + lsb_sub;
        end
    endfunction

    // Sticky 4-slice pending EOC capture buffer (eliminates silent sample drops on simultaneous EOCs!)
    reg [3:0]  eoc_pend;
    reg [3:0]  eoc_timer;
    reg        st1_valid;
    reg [1:0]  st1_slice;
    reg [2:0]  st1_dur;
    reg signed [11:0] st1_raw;
    reg [1:0]  rr_ptr;

    wire [3:0] eoc_avail = eoc_pend | eoc_rise;
    wire [1:0] rr1 = rr_ptr + 2'd1;
    wire [1:0] rr2 = rr_ptr + 2'd2;
    wire [1:0] rr3 = rr_ptr + 2'd3;
    reg [11:0] sel_raw_d;
    reg [1:0]  sel_slice;
    reg        sel_valid;
    always @(*) begin
        sel_valid = 1'b0;
        sel_slice = rr_ptr;
        sel_raw_d = eoc_cap_d0;
        if (ana_mode_1x) begin
            if (eoc_avail[0]) begin
                sel_valid = 1'b1;
                sel_slice = 2'd0;
                sel_raw_d = eoc_cap_d0;
            end
        end else if (|eoc_avail) begin
            sel_valid = 1'b1;
            // True rotating round-robin priority around rr_ptr (preserves chronological 4x phase order!)
            if (eoc_avail[rr_ptr])      sel_slice = rr_ptr;
            else if (eoc_avail[rr1])    sel_slice = rr1;
            else if (eoc_avail[rr2])    sel_slice = rr2;
            else                        sel_slice = rr3;
            case (sel_slice)
                2'd0: sel_raw_d = eoc_cap_d0;
                2'd1: sel_raw_d = eoc_cap_d1;
                2'd2: sel_raw_d = eoc_cap_d2;
                2'd3: sel_raw_d = eoc_cap_d3;
            endcase
        end
    end

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            eoc_pend  <= 4'd0;
            st1_valid <= 1'b0;
            st1_slice <= 2'd0;
            st1_dur   <= 3'd0;
            st1_raw   <= 12'sd0;
            rr_ptr    <= 2'd0;
        end else if (!ena) begin
            eoc_pend  <= 4'd0;
            st1_valid <= 1'b0;
            rr_ptr    <= 2'd0;
        end else begin
            eoc_pend  <= eoc_avail & ~(sel_valid ? (4'b0001 << sel_slice) : 4'b0000);
            st1_valid <= sel_valid;
            st1_slice <= sel_slice;
            st1_dur   <= (eoc_timer > 4'd7) ? 3'd7 : eoc_timer[2:0];
            st1_raw   <= decode_radix12(sel_raw_d, ana_mode_8b);
            if (sel_valid)
                rr_ptr <= sel_slice + 2'd1;
        end
    end

    // Stage 2: Compact Per-Slice Offset + 5-Bit Sign-Magnitude Shift-Add Gain Calibration (+-5.86% in 0.39% steps)
    reg signed [7:0] sel_off;
    reg [4:0]        sel_gerr;
    always @(*) begin
        case (st1_slice)
            2'd0: begin sel_off = csr_off0; sel_gerr = csr_gerr0; end
            2'd1: begin sel_off = csr_off1; sel_gerr = csr_gerr1; end
            2'd2: begin sel_off = csr_off2; sel_gerr = csr_gerr2; end
            2'd3: begin sel_off = csr_off3; sel_gerr = csr_gerr3; end
        endcase
    end

    wire signed [12:0] off_sub  = $signed({st1_raw[11], st1_raw}) - $signed({{5{sel_off[7]}}, sel_off});
    wire signed [12:0] g_t0     = sel_gerr[0] ? (off_sub >>> 8) : 13'sd0;
    wire signed [12:0] g_t1     = sel_gerr[1] ? (off_sub >>> 7) : 13'sd0;
    wire signed [12:0] g_t2     = sel_gerr[2] ? (off_sub >>> 6) : 13'sd0;
    wire signed [12:0] g_t3     = sel_gerr[3] ? (off_sub >>> 5) : 13'sd0;
    wire signed [12:0] g_mag    = g_t0 + g_t1 + g_t2 + g_t3;
    wire signed [12:0] cal_sum  = off_sub + (sel_gerr[4] ? -g_mag : g_mag);

    // Saturate BOTH raw_u10 (cal_en=0) and cal_u10 (cal_en=1) cleanly to [-512, +511] (zero modulo wrap!)
    wire               raw_ovf  = (st1_raw > 12'sd511) || (st1_raw < -12'sd512);
    wire               cal_ovf  = (cal_sum > 13'sd511) || (cal_sum < -13'sd512);
    wire signed [9:0]  raw_sat  = (st1_raw > 12'sd511)  ? 10'sd511  :
                                  (st1_raw < -12'sd512) ? -10'sd512 : st1_raw[9:0];
    wire signed [9:0]  cal_sat  = (cal_sum > 13'sd511)  ? 10'sd511  :
                                  (cal_sum < -13'sd512) ? -10'sd512 : cal_sum[9:0];
    wire [9:0] raw_u10 = raw_sat ^ 10'h200;
    wire [9:0] cal_u10 = cal_sat ^ 10'h200;

    reg        st2_valid;
    reg [1:0]  st2_slice;
    reg [2:0]  st2_dur;
    reg        st2_no_ovf;
    reg [9:0]  st2_code;

    // Overflow-free 17-bit signed 64-sample background DC offset accumulator (latches directly into snap_cal_acc!)
    reg signed [16:0] acc_sel;
    reg [5:0]         acc_cnt;
    reg [1:0]         acc_slice_prev;
    wire signed [16:0] acc_next = (acc_cnt == 6'd0) ? {{5{st1_raw[11]}}, st1_raw}
                                                    : (acc_sel + {{5{st1_raw[11]}}, st1_raw});

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            st2_valid      <= 1'b0;
            st2_slice      <= 2'd0;
            st2_dur        <= 3'd0;
            st2_no_ovf     <= 1'b1;
            st2_code       <= 10'd512;
            acc_sel        <= 17'sd0;
            snap_cal_acc   <= 16'd0;
            acc_cnt        <= 6'd0;
            acc_slice_prev <= 2'd0;
        end else if (!ena) begin
            st2_valid <= 1'b0;
            acc_cnt   <= 6'd0;
        end else begin
            st2_valid      <= st1_valid;
            st2_slice      <= st1_slice;
            st2_dur        <= st1_dur;
            st2_no_ovf     <= csr_ctrl[7] ? ~cal_ovf : ~raw_ovf;
            st2_code       <= csr_ctrl[7] ? cal_u10 : raw_u10;
            acc_slice_prev <= csr_cmd[9:8];
            if (!csr_cmd[4] || (csr_cmd[9:8] != acc_slice_prev)) begin
                acc_cnt <= 6'd0;
                acc_sel <= 17'sd0;
            end else if (st1_valid && (st1_slice == csr_cmd[9:8])) begin
                acc_sel <= acc_next;
                if (acc_cnt == 6'd63) begin
                    if (!snap_frozen)
                        snap_cal_acc <= acc_next[16:1];
                    acc_cnt <= 6'd0;
                end else begin
                    acc_cnt <= acc_cnt + 6'd1;
                end
            end
        end
    end

    // ------------------------------------------------------------------------
    // 4. Async EOC Conversion-Time Telemetry & Ring-Oscillator Frequency Counter
    // ------------------------------------------------------------------------
    reg [3:0]  eoc_dur_min, eoc_dur_max;
    reg [7:0]  eoc_miss_cnt;
    reg [7:0]  freq_win_cnt;
    reg [7:0]  ro_div4_cnt, ro_div4_latched; // max <= 128 edges per 256-clk window (exact in 8 bits!)

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            eoc_timer       <= 4'd0;
            eoc_dur_min     <= 4'hF;
            eoc_dur_max     <= 4'd0;
            eoc_miss_cnt    <= 8'd0;
            freq_win_cnt    <= 8'd0;
            ro_div4_cnt     <= 8'd0;
            ro_div4_latched <= 8'd0;
        end else if (!ena) begin
            eoc_timer       <= 4'd0;
        end else begin
            // Measure cycles between consecutive EOC rises (proxy for slice conversion period)
            if (eoc_clr_pulse) begin
                eoc_dur_min  <= 4'hF;
                eoc_dur_max  <= 4'd0;
                eoc_miss_cnt <= 8'd0;
                eoc_timer    <= 4'd0;
            end else if (|eoc_rise) begin
                if (eoc_timer < eoc_dur_min) eoc_dur_min <= eoc_timer;
                if (eoc_timer > eoc_dur_max) eoc_dur_max <= eoc_timer;
                eoc_timer <= 4'd0;
            end else if (ana_ena && burst_busy && (burst_wr_addr != 8'd0)) begin
                if (eoc_timer == 4'hF) begin
                    if (eoc_miss_cnt != 8'hFF) eoc_miss_cnt <= eoc_miss_cnt + 8'd1;
                end else begin
                    eoc_timer <= eoc_timer + 4'd1;
                end
            end

            // Gated frequency counter on ro_fast/64 (clk_m/16) over 256 clk cycles
            if (freq_win_cnt == 8'hFF) begin
                ro_div4_latched <= ro_div4_cnt;
                ro_div4_cnt     <= 8'd0;
                freq_win_cnt    <= 8'd0;
            end else begin
                freq_win_cnt <= freq_win_cnt + 8'd1;
                if (div4_s[1] && !div4_prev)
                    ro_div4_cnt <= ro_div4_cnt + 8'd1;
            end
        end
    end

    // ------------------------------------------------------------------------
    // 5. Real RM_IHPSG13_1P_256x16_c2_bm_bist Burst Capture Controller
    //    - 10-bit mode (pack=0): 256 x 16-bit words {no_ovf, dur[2:0], slice[1:0], code[9:0]}
    //    -  8-bit mode (pack=1): 512 x 8-bit samples packed 2 per 16-bit SRAM word!
    // ------------------------------------------------------------------------
    reg        burst_done;
    reg        pack_half;
    reg [7:0]  pack_lo_byte;

    reg        sram_men, sram_wen, sram_ren;
    reg [7:0]  sram_addr;
    reg [15:0] sram_din;
    reg        sram_rd_pipe;
    wire [15:0] sram_dout;

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            burst_busy        <= 1'b0;
            burst_done        <= 1'b0;
            burst_wr_addr     <= 8'd0;
            pack_half         <= 1'b0;
            pack_lo_byte      <= 8'd0;
            sram_men          <= 1'b0;
            sram_wen          <= 1'b0;
            sram_ren          <= 1'b0;
            sram_addr         <= 8'd0;
            sram_din          <= 16'd0;
            sram_rd_pipe      <= 1'b0;
            sram_rd_data_hold <= 16'd0;
        end else if (!ena) begin
            // Strict safe-off: disable SRAM when ena=0!
            burst_busy   <= 1'b0;
            sram_men     <= 1'b0;
            sram_wen     <= 1'b0;
            sram_ren     <= 1'b0;
            sram_rd_pipe <= 1'b0;
        end else begin
            sram_men     <= 1'b0;
            sram_wen     <= 1'b0;
            sram_ren     <= 1'b0;
            sram_rd_pipe <= sram_ren;
            if (sram_rd_pipe)
                sram_rd_data_hold <= sram_dout;

            if (burst_arm_rise) begin
                burst_busy    <= 1'b1;
                burst_done    <= 1'b0;
                burst_wr_addr <= 8'd0;
                pack_half     <= 1'b0;
            end else if (burst_busy && st2_valid) begin
                if (csr_cmd[1]) begin
                    // 512 x 8-bit packed mode (2 samples per 16-bit SRAM word)
                    if (!pack_half) begin
                        pack_lo_byte <= st2_code[9:2];
                        pack_half    <= 1'b1;
                    end else begin
                        pack_half <= 1'b0;
                        sram_men  <= 1'b1;
                        sram_wen  <= 1'b1;
                        sram_addr <= burst_wr_addr;
                        sram_din  <= {st2_code[9:2], pack_lo_byte};
                        if (burst_wr_addr == 8'd255) begin
                            burst_busy <= 1'b0;
                            burst_done <= 1'b1;
                        end else begin
                            burst_wr_addr <= burst_wr_addr + 8'd1;
                        end
                    end
                end else begin
                    // 256 x 16-bit full 10-bit mode + slice ID + pipelined EOC duration + no-overflow flag
                    sram_men  <= 1'b1;
                    sram_wen  <= 1'b1;
                    sram_addr <= burst_wr_addr;
                    sram_din  <= {st2_no_ovf, st2_dur, st2_slice, st2_code};
                    if (burst_wr_addr == 8'd255) begin
                        burst_busy <= 1'b0;
                        burst_done <= 1'b1;
                    end else begin
                        burst_wr_addr <= burst_wr_addr + 8'd1;
                    end
                end
            end else if (!burst_busy && sram_req_pulse) begin
                // Anti-tearing SPI SRAM readout when capture is idle/complete
                sram_men  <= 1'b1;
                sram_ren  <= 1'b1;
                sram_addr <= csr_sram_rd_addr;
            end
        end
    end

    // Real IHP SG13CMOS5L 256x16 Single-Port SRAM (0 TopMetal1; A_DLY MUST be tied 1'b1!)
    RM_IHPSG13_1P_256x16_c2_bm_bist u_burst_sram (
        .A_CLK      (clk),
        .A_MEN      (sram_men),
        .A_WEN      (sram_wen),
        .A_REN      (sram_ren),
        .A_ADDR     (sram_addr),
        .A_DIN      (sram_din),
        .A_DLY      (1'b1),
        .A_DOUT     (sram_dout),
        .A_BM       (16'hFFFF),
        .A_BIST_CLK (1'b0),
        .A_BIST_EN  (1'b0),
        .A_BIST_MEN (1'b0),
        .A_BIST_WEN (1'b0),
        .A_BIST_REN (1'b0),
        .A_BIST_ADDR(8'd0),
        .A_BIST_DIN (16'd0),
        .A_BIST_BM  (16'd0)
    );

    // ------------------------------------------------------------------------
    // 6. Atomic Anti-Tearing Telemetry Snapshot Latch (freezes when snap_frozen=1)
    // ------------------------------------------------------------------------
    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            snap_status    <= 16'd0;
            snap_eoc_telem <= 16'd0;
            snap_ro_freq   <= 16'd0;
        end else if (!snap_frozen) begin
            snap_status    <= {2'b00, burst_wr_addr, eoc_s2, burst_busy, burst_done};
            snap_eoc_telem <= {eoc_dur_max, eoc_dur_min, eoc_miss_cnt};
            snap_ro_freq   <= {8'd0, ro_div4_latched};
        end
    end

    // ------------------------------------------------------------------------
    // 7. TT27a Output Assignments
    // ------------------------------------------------------------------------
    assign uo_out  = {st2_code[9:6], div4_s[1], (|s_eoc), burst_done, spi_miso};
    assign uio_out = ena ? st2_code[7:0] : 8'h00;
    assign uio_oe  = ena ? 8'hFF : 8'h00;

    wire _unused_ok = &{1'b0, uio_in, spi_rx_shift[23]};
endmodule
`default_nettype wire
