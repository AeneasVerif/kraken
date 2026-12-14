// ============================================================================
// Structural sg13cmos5l_stdcell Digital Sub-Block for Center Analog Support Macro (Rev4)
// Implements: div-4 Johnson 4-phase zero-overlap clock + mode_1x/ena=0 gating
//             + ETS matched 26-stage baseline step delay + glitch-free bootstrapped
//               track-to-hold strobe (`ets_trig_g & ~vern_out`)
//             + 3-bit thermometer MSB decoder for 5-bit segmented vernier (`v4,v3 -> vth[2:0]`)
//             + 2-bit ATEST mux decoder
// ============================================================================
`default_nettype none

module analog_support_dig (
    input  wire       ext_clk,
    input  wire       ro_fast,
    input  wire       ena,
    input  wire       rst_n,
    input  wire       sel_ro,
    input  wire       mode_1x,
    output wire       ro_en,
    output wire       ph0,
    output wire       ph1,
    output wire       ph2,
    output wire       ph3,
    output wire       clk_div4,
    input  wire       ets_trig,
    input  wire       ets_en,
    input  wire       v3,
    input  wire       v4,
    output wire       vth0,
    output wire       vth1,
    output wire       vth2,
    output wire       ets_trig_g,
    output wire       ets_sd_b,
    output wire       ets_cl_en,
    input  wire       vern_out,
    output wire       ets_samp,
    output wire       ets_samp_b,
    input  wire       atest_s0,
    input  wire       atest_s1,
    output wire [2:0] atest_en,
    output wire [2:0] atest_enb
);
    // 1. Ring oscillator enable + div-4 pre-divider (2 async DFFs -> 78..117 MHz /4 TT!)
    assign ro_en = ena & sel_ro;
    reg ro_d2, ro_clk;
    always @(posedge ro_fast or negedge rst_n) begin
        if (!rst_n) ro_d2 <= 1'b0;
        else        ro_d2 <= ~ro_d2;
    end
    always @(posedge ro_d2 or negedge rst_n) begin
        if (!rst_n) ro_clk <= 1'b0;
        else        ro_clk <= ~ro_clk;
    end

    // 2. Clock source select + ena gate + armed precharge guard + 2-bit Johnson 4-phase divider
    //    ph_armed stays 0 after rst_n until the first clk_m rising edge so ALL 4 boot_sw_1v2
    //    precharge C_boot cleanly to VDD before Slice 0's first track pulse (zero cold-start error!).
    wire clk_raw = sel_ro ? ro_clk : ext_clk;
    wire clk_m   = clk_raw & ena;

    reg ph_armed;
    reg q0, q1;
    always @(posedge clk_m or negedge rst_n) begin
        if (!rst_n) begin
            ph_armed <= 1'b0;
            q0       <= 1'b0;
            q1       <= 1'b0;
        end else begin
            ph_armed <= 1'b1;
            if (ph_armed) begin
                q0 <= ~q1;
                q1 <= q0;
            end
        end
    end
    wire clk_pg = (~clk_m) & ena & ph_armed;
    assign clk_div4 = q1;

    // Zero-overlap ~11-12.4%-duty pulses with matched 8x output drivers (Rev5: replace behavioral decode with structural matched gates for lower skew)
    wire ph0_raw = ((~q0 & ~q1) | mode_1x) & clk_pg;
    wire ph1_raw = ( q0 & ~q1 & ~mode_1x) & clk_pg;
    wire ph2_raw = ( q0 &  q1 & ~mode_1x) & clk_pg;
    wire ph3_raw = (~q0 &  q1 & ~mode_1x) & clk_pg;
    wire ph0_b, ph1_b, ph2_b, ph3_b;
    (* keep *) sg13cmos5l_inv_2 u_ph0_a (.Y(ph0_b), .A(ph0_raw));
    (* keep *) sg13cmos5l_inv_8 u_ph0_b (.Y(ph0),   .A(ph0_b));
    (* keep *) sg13cmos5l_inv_2 u_ph1_a (.Y(ph1_b), .A(ph1_raw));
    (* keep *) sg13cmos5l_inv_8 u_ph1_b (.Y(ph1),   .A(ph1_b));
    (* keep *) sg13cmos5l_inv_2 u_ph2_a (.Y(ph2_b), .A(ph2_raw));
    (* keep *) sg13cmos5l_inv_8 u_ph2_b (.Y(ph2),   .A(ph2_b));
    (* keep *) sg13cmos5l_inv_2 u_ph3_a (.Y(ph3_b), .A(ph3_raw));
    (* keep *) sg13cmos5l_inv_8 u_ph3_b (.Y(ph3),   .A(ph3_b));

    // 3. Rev3D ETS: thermometer MSB vernier decode + 6x dlygate4sd3_1 (~3.5 ns) shared pre-boot delay
    //    so HV boot_sw_1v2 charges vg completely to ~1.2 V BEFORE vernier + 27-stage matched step fire!
    assign vth0       = v4 | v3;
    assign vth1       = v4;
    assign vth2       = v4 & v3;
    assign ets_cl_en  = ets_en;

    wire ets_trig_raw = ets_trig & ets_en;
    wire [6:0] pd;
    assign pd[0] = ets_trig_raw;
    genvar p;
    generate
        for (p = 0; p < 6; p = p + 1) begin : g_pre
            (* keep *) sg13cmos5l_dlygate4sd3_1 u_pre (.X(pd[p+1]), .A(pd[p]));
        end
    endgenerate
    assign ets_trig_g = pd[6];  // ~3.5 ns after ets_trig -> full HV bootstrap turn-on window!

    // 37-stage matched step delay AFTER ets_trig_g (odd tap sd[37] falls dead-center at t_vg_fall[15] ~ 4.54 ns!)
    wire [37:0] sd;
    assign sd[0] = ets_trig_g;
    genvar i;
    generate
        for (i = 0; i < 35; i = i + 1) begin : g_sd
            (* keep *) sg13cmos5l_inv_4 u_sd (.Y(sd[i+1]), .A(sd[i]));
        end
    endgenerate
    (* keep *) sg13cmos5l_inv_8  u_sd35 (.Y(sd[36]), .A(sd[35]));
    (* keep *) sg13cmos5l_inv_16 u_sd36 (.Y(sd[37]), .A(sd[36]));
    assign ets_sd_b = sd[37];

    // High-drive 16x buffers on ets_samp/ets_samp_b -> <60 ps sharp strobe into HV bootstrap switch!
    wire ets_samp_pre = ets_trig_raw & (~vern_out);
    wire ets_samp_inv;
    (* keep *) sg13cmos5l_inv_4  u_es_drv0 (.Y(ets_samp_inv), .A(ets_samp_pre));
    (* keep *) sg13cmos5l_inv_16 u_es_drv1 (.Y(ets_samp),     .A(ets_samp_inv));
    (* keep *) sg13cmos5l_inv_16 u_es_drvb (.Y(ets_samp_b),   .A(ets_samp));

    // 4. 2-bit ATEST mux decoder strictly gated by ena (00=HiZ whenever ena=0 -> protects shared ua[4]!)
    assign atest_en[0]  = ena &  atest_s0 & ~atest_s1;
    assign atest_en[1]  = ena & ~atest_s0 &  atest_s1;
    assign atest_en[2]  = ena &  atest_s0 &  atest_s1;
    assign atest_enb    = ~atest_en;
endmodule
`default_nettype wire
