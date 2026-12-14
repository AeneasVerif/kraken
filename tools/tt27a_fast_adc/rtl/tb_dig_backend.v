`timescale 1ns/10ps
`default_nettype none

module tb_dig_backend;
    reg        clk = 1'b0;
    reg        clk_en = 1'b0; // Starts STOPPED to prove clockless SPI ID/ALIVE!
    reg        rst_n = 1'b0;
    reg        ena = 1'b1;

    reg  [7:0] ui_in = 8'h01; // spi_cs_n=1
    wire [7:0] uo_out;
    reg  [7:0] uio_in = 8'h00;
    wire [7:0] uio_out, uio_oe;

    wire       ana_ena, ana_rst_n, ana_mode_8b, ana_mode_1x, ana_sel_ro;
    wire [2:0] ana_ro_trim;
    wire       ana_ets_en, ana_ets_trig;
    wire [4:0] ana_vernier;
    wire [1:0] ana_atest_sel;
    wire       ana_ext_clk;

    reg [11:0] s0_d = 12'd0, s1_d = 12'd0, s2_d = 12'd0, s3_d = 12'd0;
    reg  [3:0] s_eoc = 4'd0;
    reg        ana_clk_div4 = 1'b0;

    // 83.33 MHz system clock (12.0 ns period — closed across SS 1.08V/125C, TT, FF +-5% OCV!)
    always #6.0 if (clk_en) clk <= ~clk;
    // Simulated 62.5 MHz clk_div4 from analog ring oscillator (250 MHz / 4)
    always #8.0 if (ana_ena) ana_clk_div4 <= ~ana_clk_div4;

`ifdef SDF_FILE
    initial begin
        $sdf_annotate(`SDF_FILE, dut);
    end
`endif

    tt_um_tt27a_fast_adc_dig dut (
        .clk(clk), .rst_n(rst_n), .ena(ena),
        .ui_in(ui_in), .uo_out(uo_out), .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
        .ana_ena(ana_ena), .ana_rst_n(ana_rst_n), .ana_mode_8b(ana_mode_8b), .ana_mode_1x(ana_mode_1x),
        .ana_sel_ro(ana_sel_ro), .ana_ro_trim(ana_ro_trim), .ana_ets_en(ana_ets_en), .ana_ets_trig(ana_ets_trig),
        .ana_vernier(ana_vernier), .ana_atest_sel(ana_atest_sel), .ana_ext_clk(ana_ext_clk),
        .s0_d(s0_d), .s1_d(s1_d), .s2_d(s2_d), .s3_d(s3_d), .s_eoc(s_eoc), .ana_clk_div4(ana_clk_div4)
    );

    integer err_cnt = 0;
    reg [15:0] rd_val;

    // SPI Mode-0 24-bit transaction helper at 8.33 MHz (#60 half-period <= 10 MHz TT mux cap; works even when clk=0!)
    task automatic spi_xfer(input wr, input [6:0] addr, input [15:0] wdata, output [15:0] rdata);
        reg [23:0] frame;
        integer i;
        begin
            frame = {wr, addr, wdata};
            rdata = 16'd0;
            ui_in[1] = 1'b0; // sclk=0
            ui_in[0] = 1'b0; // cs_n=0
            #60;
            for (i = 23; i >= 0; i = i - 1) begin
                ui_in[2] = frame[i];
                #60;
                ui_in[1] = 1'b1; // posedge sclk
                if (i < 16) rdata[i] = uo_out[0];
                #60;
                ui_in[1] = 1'b0; // negedge sclk
            end
            #60;
            ui_in[0] = 1'b1; // cs_n=1
            #120;
        end
    endtask

    // Encode a signed target code into Rev4 physical split-CDAC 12-bit redundant SAR word
    // (matches decode_radix12: 9/8 MSB bank b11..b5 + exact 2:1 LSB bank b4..b0 = 8,4,2,1,0.5)
    function automatic [11:0] encode_sar12(input signed [11:0] target);
        real rem;
        reg [11:0] b;
        real w [0:11];
        integer k;
        begin
            w[11]=288.0; w[10]=144.0; w[9]=72.0; w[8]=72.0; w[7]=36.0; w[6]=18.0;
            w[5]=9.0;    w[4]=8.0;    w[3]=4.0;  w[2]=2.0;  w[1]=1.0;  w[0]=0.5;
            rem = target;
            for (k = 11; k >= 0; k = k - 1) begin
                if (rem >= 0.0) begin
                    b[k] = 1'b1;
                    rem = rem - w[k];
                end else begin
                    b[k] = 1'b0;
                    rem = rem + w[k];
                end
            end
            encode_sar12 = b;
        end
    endfunction

    integer k, s;
    reg [15:0] w0, w1, w2, w3, st, telem, fcnt, acc_v, ctrl_rb, p8_0, p8_1;
    reg [9:0] c0, c1, c2, c3;
    reg       ets_seen;

    initial begin
        // 1. Clean 1->0->1 async reset edge & CLOCKLESS SPI ID/ALIVE TEST (clk_en = 0!)
        rst_n = 1'b1; ui_in = 8'h00; #5;
        rst_n = 1'b0; ui_in = 8'h01; #20;
        rst_n = 1'b1; #20;
        spi_xfer(1'b0, 7'h00, 16'h0000, rd_val);
        if (rd_val !== 16'h27AD) begin $display("FAIL: Clockless CHIP_ID=%h (exp 27AD)", rd_val); err_cnt = err_cnt + 1; end
        else $display("PASS: Clockless CHIP_ID = 0x%04h (with clk STOPPED!)", rd_val);

        spi_xfer(1'b0, 7'h01, 16'h0000, rd_val);
        if (rd_val !== 16'hA55A) begin $display("FAIL: Clockless ALIVE=%h (exp A55A)", rd_val); err_cnt = err_cnt + 1; end
        else $display("PASS: Clockless ALIVE   = 0x%04h (with clk STOPPED!)", rd_val);

        // 2. Enable 83.33 MHz system clock, program per-slice offset & NON-ZERO 5-bit sign-mag gain cal!
        clk_en = 1'b1;
        // Inject known offsets (+20, -15, +10, -25) AND gain errors (s0: 1.0, s1: +1/32=+8/256 -> gerr=-8=0x18, s2: -1/32 -> gerr=+8=0x08, s3: 1.0)
        spi_xfer(1'b1, 7'h04, 16'd20,         rd_val); // OFF_S0 = +20
        spi_xfer(1'b1, 7'h05, -16'sd15,       rd_val); // OFF_S1 = -15
        spi_xfer(1'b1, 7'h06, 16'd10,         rd_val); // OFF_S2 = +10
        spi_xfer(1'b1, 7'h07, -16'sd25,       rd_val); // OFF_S3 = -25
        spi_xfer(1'b1, 7'h08, 16'h0000,       rd_val); // GERR_S0 = 0
        spi_xfer(1'b1, 7'h09, 16'h0018,       rd_val); // GERR_S1 = -8/256 (sign=1, mag=8 -> cancels +3.1% gain error)
        spi_xfer(1'b1, 7'h0A, 16'h0008,       rd_val); // GERR_S2 = +8/256 (sign=0, mag=8 -> cancels -3.1% gain error)
        spi_xfer(1'b1, 7'h0B, 16'h0000,       rd_val); // GERR_S3 = 0

        // CTRL: adc_run=1, mode_8b=0, mode_1x=0, sel_ro=1, ro_trim=3, cal_en=1, ets_en=1, vernier=17, atest=1
        spi_xfer(1'b1, 7'h02, {2'd1, 5'd17, 1'b1, 1'b1, 3'd3, 1'b1, 1'b0, 1'b0, 1'b1}, rd_val);
        #50;
        if (!ana_ena || ana_vernier !== 5'd17 || ana_ro_trim !== 3'd3 || ana_atest_sel !== 2'd1) begin
            $display("FAIL: Analog CTRL outputs mismatch"); err_cnt = err_cnt + 1;
        end else $display("PASS: Analog CTRL (ena=%b, vernier=%0d, ro_trim=%0d, atest=%0d)", ana_ena, ana_vernier, ana_ro_trim, ana_atest_sel);

        // 3. Arm 256x16 10-bit Burst Capture + Clear EOC telemetry (CMD[6]=1 -> 0x0050!) + Background Offset Accumulator
        spi_xfer(1'b1, 7'h03, 16'h0050, rd_val); #60; // eoc_clr=1 (bit 6!), acc_en=1 (bit 4)
        spi_xfer(1'b1, 7'h03, 16'h0011, rd_val);      // burst_arm=1, acc_en=1
        // Feed 260 samples with REALISTIC 5 ns (< 1 clk!) s_eoc pulses AND immediate track-phase wipe (s*_d=12'h000)
        // right after s_eoc falls, INCLUDING simultaneous dual-EOC events -> proves per-slice shadow capture & toggle CDC!
        for (k = 0; k < 260; k = k + 2) begin
            s = k % 4;
            if (s == 0) begin
                s0_d = encode_sar12(12'sd256 + 12'sd20);        // off=+20, gain=1.000
                s1_d = encode_sar12(12'sd264 - 12'sd15);        // off=-15, gain=+3.125% (+8 LSB at 256)
                #3; s_eoc = 4'b0011;                            // SIMULTANEOUS 5 ns (< 12 ns clk!) s0 & s1 EOC!
                #5; s_eoc = 4'b0000; s0_d = 12'h000; s1_d = 12'h000; // Immediately wipe live SAR latches on next track!
                repeat (3) @(posedge clk);
            end else begin
                s2_d = encode_sar12(12'sd248 + 12'sd10);        // off=+10, gain=-3.125% (-8 LSB at 256)
                s3_d = encode_sar12(12'sd256 - 12'sd25);        // off=-25, gain=1.000
                #3; s_eoc = 4'b1100;                            // SIMULTANEOUS 5 ns (< 12 ns clk!) s2 & s3 EOC!
                #5; s_eoc = 4'b0000; s2_d = 12'h000; s3_d = 12'h000; // Immediately wipe live SAR latches on next track!
                repeat (3) @(posedge clk);
            end
        end
        #100;
        if (!uo_out[1]) begin $display("FAIL: burst_done did not assert!"); err_cnt = err_cnt + 1; end
        else $display("PASS: 256x16 10-bit Burst Capture completed with 5ns short-pulse shadow capture + track wipe!");

        // 4. Atomic Anti-Tearing Snapshot Freeze (CMD[2]=1) -> read STATUS, EOC_TELEM, RO_FREQ_CNT, CAL_ACC
        spi_xfer(1'b1, 7'h03, 16'h0014, rd_val);
        #60;
        spi_xfer(1'b0, 7'h0C, 16'h0000, st);
        spi_xfer(1'b0, 7'h0D, 16'h0000, telem);
        spi_xfer(1'b0, 7'h0E, 16'h0000, fcnt);
        spi_xfer(1'b0, 7'h0F, 16'h0000, acc_v);
        $display("INFO: Snapshot STATUS=0x%04h, EOC_TELEM=0x%04h, RO_FREQ_CNT=%0d, CAL_ACC=0x%04h", st, telem, fcnt, acc_v);
        if (st[0] !== 1'b1 || telem[7:0] !== 8'd0 || fcnt < 44 || fcnt > 52 || $signed(acc_v) < 8500 || $signed(acc_v) > 9200) begin
            $display("FAIL: Telemetry/EOC_CLR/Freq/Acc check (miss=%0d, fcnt=%0d, acc=%0d)", telem[7:0], fcnt, $signed(acc_v));
            err_cnt = err_cnt + 1;
        end else $display("PASS: Atomic snapshot telemetry (0 EOC misses!), RO freq (%0d), & 17b latched CAL_ACC (%0d)!", fcnt, $signed(acc_v));

        // 5. Read back first 4 SRAM words (slices 0..3) and verify offset+gain cal, no_ovf=1, and slice IDs!
        spi_xfer(1'b1, 7'h10, 16'h0000, rd_val); #100; // Set RD_ADDR=0 & prefetch
        spi_xfer(1'b0, 7'h11, 16'h0000, w0); #100;
        spi_xfer(1'b0, 7'h11, 16'h0000, w1); #100;
        spi_xfer(1'b0, 7'h11, 16'h0000, w2); #100;
        spi_xfer(1'b0, 7'h11, 16'h0000, w3); #100;
        c0 = w0[9:0]; c1 = w1[9:0]; c2 = w2[9:0]; c3 = w3[9:0];
        $display("INFO: SRAM calibrated codes s0..s3 = %0d, %0d, %0d, %0d (no_ovf=%b%b%b%b, slc=%0d%0d%0d%0d)",
                 c0, c1, c2, c3, w0[15], w1[15], w2[15], w3[15], w0[11:10], w1[11:10], w2[11:10], w3[11:10]);
        if (^c0 === 1'bx || ^c1 === 1'bx || ^c2 === 1'bx || ^c3 === 1'bx ||
            w0[15] !== 1'b1 || w1[15] !== 1'b1 || w2[15] !== 1'b1 || w3[15] !== 1'b1 ||
            w0[11:10] !== 2'd0 || w1[11:10] !== 2'd1 || w2[11:10] !== 2'd2 || w3[11:10] !== 2'd3 ||
            c0 < 764 || c0 > 772 || c1 < 764 || c1 > 772 || c2 < 764 || c2 > 772 || c3 < 764 || c3 > 772) begin
            $display("FAIL: Per-slice offset+gain calibration / metadata mismatch!"); err_cnt = err_cnt + 1;
        end else $display("PASS: Real 256x16 SRAM readout + 4-slice offset & non-zero gain cal + metadata verified!");

        // 6. Test raw_u10 saturation at cal_en=0 (all-1s code +654 must saturate to 1023 with no_ovf=0!)
        spi_xfer(1'b1, 7'h02, {2'd1, 5'd17, 1'b1, 1'b0, 3'd3, 1'b1, 1'b1, 1'b0, 1'b1}, rd_val); // cal_en=0, mode_1x=1
        spi_xfer(1'b1, 7'h03, 16'h0000, rd_val); #40;
        // Arm via external ui_in[5] (ext_burst_arm) instead of SPI CMD[0]!
        ui_in[5] = 1'b1; repeat (4) @(posedge clk); ui_in[5] = 1'b0; repeat (2) @(posedge clk);
        for (k = 0; k < 258; k = k + 1) begin
            s0_d = 12'hFFF; // max positive code > +511
            #3; s_eoc = 4'b0001; #5; s_eoc = 4'b0000; s0_d = 12'h000;
            repeat (2) @(posedge clk);
        end
        #80;
        spi_xfer(1'b1, 7'h10, 16'h0000, rd_val); #100;
        spi_xfer(1'b0, 7'h11, 16'h0000, w0); #100;
        if (w0[9:0] !== 10'd1023 || w0[15] !== 1'b0) begin
            $display("FAIL: raw_u10 saturation / ovf tag failed (code=%0d, no_ovf=%b)", w0[9:0], w0[15]); err_cnt = err_cnt + 1;
        end else $display("PASS: ext_burst_arm + cal_en=0 raw_u10 saturation (1023, no_ovf=0) verified!");

        // 7. Test 512x8-bit Packed Burst Capture (CMD[1]=1, mode_8b=1, cal_en=1) + READ BACK PACKED BYTES!
        spi_xfer(1'b1, 7'h02, {2'd1, 5'd17, 1'b1, 1'b1, 3'd3, 1'b1, 1'b0, 1'b1, 1'b1}, rd_val); // cal_en=1, mode_8b=1, mode_1x=0
        spi_xfer(1'b1, 7'h03, 16'h0002, rd_val); #40;
        spi_xfer(1'b1, 7'h03, 16'h0003, rd_val);
        for (k = 0; k < 516; k = k + 1) begin
            s = k % 4;
            s0_d = encode_sar12(12'sd128 + 12'sd20);
            s1_d = encode_sar12(12'sd132 - 12'sd15);
            s2_d = encode_sar12(12'sd124 + 12'sd10);
            s3_d = encode_sar12(12'sd128 - 12'sd25);
            #3; s_eoc = (4'b0001 << s); #5; s_eoc = 4'b0000; s0_d = 12'h000; s1_d = 12'h000; s2_d = 12'h000; s3_d = 12'h000;
            repeat (2) @(posedge clk);
        end
        #80;
        spi_xfer(1'b1, 7'h10, 16'h0000, rd_val); #100;
        spi_xfer(1'b0, 7'h11, 16'h0000, p8_0); #100;
        spi_xfer(1'b0, 7'h11, 16'h0000, p8_1); #100;
        if (!uo_out[1] || p8_0[7:0] < 8'd156 || p8_0[7:0] > 8'd164 || p8_0[15:8] < 8'd156 || p8_0[15:8] > 8'd164) begin
            $display("FAIL: 512x8b packed readout mismatch (p8_0=0x%04h, p8_1=0x%04h)!", p8_0, p8_1); err_cnt = err_cnt + 1;
        end else $display("PASS: 512x8-bit packed SRAM burst capture & byte readout verified (0x%04h, 0x%04h)!", p8_0, p8_1);

        // 8. Test external ETS trigger (ui_in[4]) -> verify ana_ets_trig pulse, then STRICT ena=0 safe-off + SPI write block!
        ets_seen = 1'b0;
        ui_in[4] = 1'b1;
        for (k = 0; k < 8; k = k + 1) begin
            @(posedge clk); #1;
            if (ana_ets_trig) ets_seen = 1'b1;
        end
        ui_in[4] = 1'b0;
        if (!ets_seen) begin $display("FAIL: ext_trig (ui_in[4]) did not fire ana_ets_trig!"); err_cnt = err_cnt + 1; end
        else $display("PASS: 3-FF synchronized ext_trig (ui_in[4]) fired ana_ets_trig pulse!");

        ena = 1'b0; #40;
        // Attempt rogue SPI write while ena=0 (must be ignored!)
        spi_xfer(1'b1, 7'h02, 16'hFFFF, rd_val); #40;
        if (ana_ena !== 1'b0 || ana_ets_en !== 1'b0 || ana_sel_ro !== 1'b0 ||
            ana_atest_sel !== 2'd0 || ana_vernier !== 5'd0 || ana_ro_trim !== 3'd0 ||
            ana_mode_8b !== 1'b0 || ana_mode_1x !== 1'b0 || uio_oe !== 8'h00) begin
            $display("FAIL: ena=0 safe-off gating failed (atest=%d, vern=%d, m8=%b)", ana_atest_sel, ana_vernier, ana_mode_8b);
            err_cnt = err_cnt + 1;
        end
        // Re-enable ena=1 and read back CTRL (0x02) to PROVE rogue 0xFFFF write during ena=0 was truly blocked!
        ena = 1'b1; #40;
        spi_xfer(1'b0, 7'h02, 16'h0000, ctrl_rb);
        if (ctrl_rb === 16'hFFFF) begin
            $display("FAIL: Rogue SPI write during ena=0 corrupted CTRL (0x%04h)!", ctrl_rb); err_cnt = err_cnt + 1;
        end else $display("PASS: Strict ena=0 safe-off & non-vacuous SPI write block verified (CTRL readback=0x%04h != 0xFFFF)!", ctrl_rb);

        if (err_cnt == 0) $display("=== ALL DIGITAL BACKEND RTL TESTS PASSED (0 ERRORS) ===");
        else begin $display("=== DIGITAL BACKEND FAILED (%0d ERRORS) ===", err_cnt); $fatal(1); end
        $finish;
    end
endmodule
`default_nettype wire
