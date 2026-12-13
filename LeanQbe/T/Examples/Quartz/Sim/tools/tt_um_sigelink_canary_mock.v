// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
//
// Realistic Multi-Clock SerDes Canary Test Designs:
//   1. `tt_um_sigelink_canary_mock`:
//      - 4 Clock Domains: `posedge clk`, `posedge vco_div_clk`,
//        `posedge spi_sclk`, and `negedge spi_sclk`.
//      - Combinational async reset `spi_rst_n = rst_n & ~spi_cs_n`.
//      - Clockless `safe_kill` (`ui_in[7]` forces `blk_en_mask = 8'h00` &
//        `rf_ext_en = 1'b0` at `0 Hz` with zero clock edges).
//      - Non-zero PRBS-31 async preset seed (`31'h5A5_BEEF`).
//      - Coincident-edge cross-domain sampling test registers
//        (`clk_sees_vco_tog` / `vco_sees_clk_tog`).
//      - Proper CDC (`(* cdc_sync *)` 16-bit Gray-coded counter + atomic
//        req/ack frozen 32-bit `ber_latch`).
//   2. `tt_um_sigelink_canary_buggy_cdc`:
//      - Deliberate multi-bit binary CDC mutation feeding raw binary counter
//        across `(* cdc_sync *)` without Gray encoding or atomic freeze
//        (caught immediately by `--cdc-fuzz`).

`default_nettype none

module tt_um_sigelink_canary_mock (
    input  wire        clk,
    input  wire        vco_div_clk,
    input  wire        rst_n,
    input  wire        spi_cs_n,
    input  wire        spi_sclk,
    input  wire        spi_mosi,
    output wire        spi_miso,
    input  wire [7:0]  ui_in,
    output wire [7:0]  blk_en_mask,
    output wire        rf_ext_en,
    output wire [5:0]  dco_ctrl,
    output wire [30:0] prbs_state_mon,
    output wire        clk_tog_mon,
    output wire        vco_tog_mon,
    output wire        clk_sees_vco_tog,
    output wire        vco_sees_clk_tog,
    output wire [15:0] ber_gray_count,
    output wire [31:0] ber_atomic_latch
);
    // -------------------------------------------------------------------------
    // 1. Combinational Async Reset for SPI Slave Framing
    // -------------------------------------------------------------------------
    wire spi_rst_n = rst_n & (~spi_cs_n);

    // -------------------------------------------------------------------------
    // 2. 24-bit MSB-First SPI Mode-0 Slave (`posedge` & `negedge` `spi_sclk`)
    //    Frame: [23] = rw (1=write, 0=read), [22:16] = addr, [15:0] = data
    // -------------------------------------------------------------------------
    reg [4:0]  spi_bit_cnt;
    reg [22:0] spi_rx_shift;
    reg        spi_cmd_rw;
    reg [6:0]  spi_cmd_addr;
    reg [15:0] spi_rd_word;
    reg        spi_wr_toggle;
    reg [6:0]  spi_wr_addr_hold;
    reg [15:0] spi_wr_data_hold;

    // Configuration registers inside `spi_sclk` / `clk` control plane
    reg [7:0]  blk_en_reg;
    reg [5:0]  dco_ctrl_reg;
    reg [2:0]  prbs_ctrl_reg;
    reg [15:0] scratch_bank [0:7];

    wire [6:0] early_addr = {spi_rx_shift[5:0], spi_mosi};

    reg [15:0] rdata_mux;
    always @(*) begin
        case (early_addr)
            7'h00: rdata_mux = 16'h22C4; // SiGeLink Canary CHIP_ID
            7'h01: rdata_mux = {2'b00, dco_ctrl_reg, blk_en_reg};
            7'h02: rdata_mux = {13'd0, prbs_ctrl_reg};
            7'h03: rdata_mux = ber_atomic_latch[15:0];
            7'h04: rdata_mux = ber_atomic_latch[31:16];
            7'h05: rdata_mux = ber_gray_count;
            7'h06: rdata_mux = prbs_state_mon[15:0];
            7'h07: rdata_mux = {1'b0, prbs_state_mon[30:16]};
            default: rdata_mux = scratch_bank[early_addr[2:0]];
        endcase
    end

    // `posedge spi_sclk` domain with combinational async reset `spi_rst_n`
    always @(posedge spi_sclk or negedge spi_rst_n) begin
        if (!spi_rst_n) begin
            spi_bit_cnt  <= 5'd0;
            spi_rx_shift <= 23'd0;
            spi_cmd_rw   <= 1'b0;
            spi_cmd_addr <= 7'd0;
            spi_rd_word  <= 16'h0000;
        end else begin
            spi_rx_shift <= {spi_rx_shift[21:0], spi_mosi};
            spi_bit_cnt  <= spi_bit_cnt + 5'd1;
            if (spi_bit_cnt == 5'd0) begin
                spi_cmd_rw <= spi_mosi;
            end
            if (spi_bit_cnt == 5'd7) begin
                spi_cmd_addr <= early_addr;
                spi_rd_word  <= rdata_mux;
            end
        end
    end

    // Persistent config bank updated on 24th rising edge (`spi_bit_cnt == 23`),
    // reset only by global `rst_n` (survives `spi_cs_n` deassertion!)
    integer k;
    always @(posedge spi_sclk or negedge rst_n) begin
        if (!rst_n) begin
            blk_en_reg       <= 8'h00;
            dco_ctrl_reg     <= 6'd32; // Non-zero mid-band VCO preset!
            prbs_ctrl_reg    <= 3'b001;
            spi_wr_toggle    <= 1'b0;
            spi_wr_addr_hold <= 7'd0;
            spi_wr_data_hold <= 16'd0;
            for (k = 0; k < 8; k = k + 1) begin
                scratch_bank[k] <= 16'h0000;
            end
        end else if (!spi_cs_n && (spi_bit_cnt == 5'd23) && spi_cmd_rw) begin
            spi_wr_toggle    <= ~spi_wr_toggle;
            spi_wr_addr_hold <= spi_cmd_addr;
            spi_wr_data_hold <= {spi_rx_shift[14:0], spi_mosi};
            case (spi_cmd_addr)
                7'h01: begin
                    blk_en_reg   <= {spi_rx_shift[6:0], spi_mosi};
                    dco_ctrl_reg <= spi_rx_shift[12:7];
                end
                7'h02: prbs_ctrl_reg <= {spi_rx_shift[1:0], spi_mosi};
                default: begin
                    if (spi_cmd_addr >= 7'h08)
                        scratch_bank[spi_cmd_addr[2:0]] <= {spi_rx_shift[14:0], spi_mosi};
                end
            endcase
        end
    end

    // `negedge spi_sclk` MISO launch domain (Mode-0 standard: launch on falling edge)
    reg spi_miso_reg;
    always @(negedge spi_sclk or negedge spi_rst_n) begin
        if (!spi_rst_n) begin
            spi_miso_reg <= 1'b0;
        end else begin
            if (spi_bit_cnt >= 5'd8 && spi_bit_cnt <= 5'd23) begin
                spi_miso_reg <= spi_rd_word[5'd23 - spi_bit_cnt];
            end else begin
                spi_miso_reg <= 1'b1; // Header ack bit
            end
        end
    end
    assign spi_miso = spi_cs_n ? 1'b0 : spi_miso_reg;

    // -------------------------------------------------------------------------
    // 3. Clockless Fail-Safe `safe_kill` (`ui_in[7]` -> `0 Hz` instant shutoff)
    // -------------------------------------------------------------------------
    wire safe_kill = ui_in[7];
    assign blk_en_mask = safe_kill ? 8'h00 : blk_en_reg;
    assign rf_ext_en   = (~safe_kill) & blk_en_reg[0];
    assign dco_ctrl    = dco_ctrl_reg;

    // -------------------------------------------------------------------------
    // 4. Coincident Multi-Domain NBA Mutual Sampling Probes (`clk` <-> `vco`)
    // -------------------------------------------------------------------------
    reg clk_tog_r;
    reg vco_tog_r;
    reg clk_sees_vco_r;
    reg vco_sees_clk_r;

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            clk_tog_r      <= 1'b0;
            clk_sees_vco_r <= 1'b0;
        end else begin
            clk_tog_r      <= ~clk_tog_r;
            clk_sees_vco_r <= vco_tog_r;
        end
    end

    always @(posedge vco_div_clk or negedge rst_n) begin
        if (!rst_n) begin
            vco_tog_r      <= 1'b0;
            vco_sees_clk_r <= 1'b0;
        end else begin
            vco_tog_r      <= ~vco_tog_r;
            vco_sees_clk_r <= clk_tog_r;
        end
    end

    assign clk_tog_mon      = clk_tog_r;
    assign vco_tog_mon      = vco_tog_r;
    assign clk_sees_vco_tog = clk_sees_vco_r;
    assign vco_sees_clk_tog = vco_sees_clk_r;

    // -------------------------------------------------------------------------
    // 5. `vco_div_clk` Domain: Non-Zero Seed PRBS-31 + Word Counter + CDC Src
    // -------------------------------------------------------------------------
    reg [30:0] prbs_lfsr;
    reg [15:0] vco_word_cnt;
    reg [15:0] vco_gray_reg;
    reg [31:0] vco_ber_acc;
    reg [31:0] vco_ber_frozen;
    reg        vco_req_tog;

    (* cdc_sync *) reg vco_ack_sync1;
    reg                vco_ack_sync2;
    reg                clk_ack_tog;

    always @(posedge vco_div_clk or negedge rst_n) begin
        if (!rst_n) begin
            prbs_lfsr      <= 31'h5A5_BEEF; // Non-zero async preset!
            vco_word_cnt   <= 16'd0;
            vco_gray_reg   <= 16'd0;
            vco_ber_acc    <= 32'd0;
            vco_ber_frozen <= 32'd0;
            vco_req_tog    <= 1'b0;
            vco_ack_sync1  <= 1'b0;
            vco_ack_sync2  <= 1'b0;
        end else begin
            if (prbs_ctrl_reg[0]) begin
                prbs_lfsr <= {prbs_lfsr[29:0], prbs_lfsr[30] ^ prbs_lfsr[27]};
            end
            begin : gray_step
                reg [15:0] nxt_cnt;
                nxt_cnt      = vco_word_cnt + 16'd1;
                vco_word_cnt <= nxt_cnt;
                vco_gray_reg <= nxt_cnt ^ (nxt_cnt >> 1);
            end
            vco_ber_acc   <= vco_ber_acc + 32'd3;
            vco_ack_sync1 <= clk_ack_tog;
            vco_ack_sync2 <= vco_ack_sync1;
            // Launch a new atomic snapshot only when previous req == ack!
            if (vco_req_tog == vco_ack_sync2) begin
                vco_ber_frozen <= vco_ber_acc;
                vco_req_tog    <= ~vco_req_tog;
            end
        end
    end
    assign prbs_state_mon = prbs_lfsr;

    // -------------------------------------------------------------------------
    // 6. `clk` Domain: `(* cdc_sync *)` 2-FF Synchronizers (Gray + Req/Ack)
    // -------------------------------------------------------------------------
    (* cdc_sync *) reg [15:0] cdc_gray_ff1;
    reg [15:0]                cdc_gray_ff2;

    (* cdc_sync *) reg        cdc_req_ff1;
    reg                       cdc_req_ff2;
    reg [31:0]                ber_atomic_reg;

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            cdc_gray_ff1   <= 16'd0;
            cdc_gray_ff2   <= 16'd0;
            cdc_req_ff1    <= 1'b0;
            cdc_req_ff2    <= 1'b0;
            clk_ack_tog    <= 1'b0;
            ber_atomic_reg <= 32'd0;
        end else begin
            cdc_gray_ff1 <= vco_gray_reg;
            cdc_gray_ff2 <= cdc_gray_ff1;

            cdc_req_ff1  <= vco_req_tog;
            cdc_req_ff2  <= cdc_req_ff1;
            if (cdc_req_ff2 != clk_ack_tog) begin
                ber_atomic_reg <= vco_ber_frozen;
                clk_ack_tog    <= cdc_req_ff2;
            end
        end
    end

    // Combinational Gray-to-Binary decoder in `clk` domain
    reg [15:0] gray_dec;
    integer gi;
    always @(*) begin
        gray_dec[15] = cdc_gray_ff2[15];
        for (gi = 14; gi >= 0; gi = gi - 1) begin
            gray_dec[gi] = gray_dec[gi + 1] ^ cdc_gray_ff2[gi];
        end
    end

    assign ber_gray_count   = gray_dec;
    assign ber_atomic_latch = ber_atomic_reg;
endmodule


// Deliberate Buggy Multi-Bit Binary CDC Mutation (No Gray Code, No Freeze!)
module tt_um_sigelink_canary_buggy_cdc (
    input  wire        clk,
    input  wire        vco_div_clk,
    input  wire        rst_n,
    output wire [15:0] buggy_ber_latch
);
    reg [15:0] vco_raw_bin_cnt;
    always @(posedge vco_div_clk or negedge rst_n) begin
        if (!rst_n) vco_raw_bin_cnt <= 16'd0;
        else        vco_raw_bin_cnt <= vco_raw_bin_cnt + 16'd1;
    end

    // BUG: Multi-bit binary counter directly synchronized across async domains!
    (* cdc_sync *) reg [15:0] cdc_buggy_ff1;
    reg [15:0]                cdc_buggy_ff2;
    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            cdc_buggy_ff1 <= 16'd0;
            cdc_buggy_ff2 <= 16'd0;
        end else begin
            cdc_buggy_ff1 <= vco_raw_bin_cnt;
            cdc_buggy_ff2 <= cdc_buggy_ff1;
        end
    end
    assign buggy_ber_latch = cdc_buggy_ff2;
endmodule
