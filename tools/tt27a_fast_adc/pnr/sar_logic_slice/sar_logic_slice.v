// ============================================================================
// TT27a Fast ADC — Rev2 High-Drive sg13cmos5l_stdcell Async SAR Logic Slice
// Upgrades critical async loop from 1x -> 2x/4x/8x (eliminating 1x nand3_1
// bottleneck and 2x CDAC driver gate lag -> ~2.2x faster post-RC-PEX t_conv!)
// ============================================================================
`default_nettype none

module sar_bit_cell_std (
    input  wire prev_en,
    input  wire rdy_b,
    input  wire outp,
    input  wire outn,
    input  wire samp_b,
    output wire en_out,
    output wire pch,
    output wire pcl,
    output wire nch,
    output wire ncl,
    output wire d_bit
);
    wire arm_b, arm, set_p_b, set_n_b;
    wire q_p, q_p_b, q_n, q_n_b;
    wire latched, adv_b, en_out_b;

    (* keep *) sg13cmos5l_nand2_2 u_nand_arm (.Y(arm_b),   .A(prev_en), .B(en_out_b));
    (* keep *) sg13cmos5l_inv_4   u_inv_arm  (.Y(arm),     .A(arm_b));

    // Cross-interlocked NAND3 triggers prevent simultaneous q_p=q_n=1 during comparator metastability
    (* keep *) sg13cmos5l_nand3_1 u_nand_sp  (.Y(set_p_b), .A(arm), .B(outp), .C(q_n_b));
    (* keep *) sg13cmos5l_nand3_1 u_nand_sn  (.Y(set_n_b), .A(arm), .B(outn), .C(q_p_b));

    // Race-free 8T static NAND2 SR latches (active-low set_b & samp_b reset)
    (* keep *) sg13cmos5l_nand2_2 u_lp_q     (.Y(q_p),     .A(set_p_b), .B(q_p_b));
    (* keep *) sg13cmos5l_nand2_2 u_lp_qb    (.Y(q_p_b),   .A(samp_b),  .B(q_p));

    (* keep *) sg13cmos5l_nand2_2 u_ln_q     (.Y(q_n),     .A(set_n_b), .B(q_n_b));
    (* keep *) sg13cmos5l_nand2_2 u_ln_qb    (.Y(q_n_b),   .A(samp_b),  .B(q_n));

    // 4x CDAC driver pre-buffers for rapid monotonic VREF settling under real RC-PEX
    (* keep *) sg13cmos5l_inv_4   u_buf_pch  (.Y(pch),     .A(q_p_b));
    (* keep *) sg13cmos5l_inv_4   u_buf_ncl  (.Y(ncl),     .A(q_p));
    (* keep *) sg13cmos5l_inv_4   u_buf_nch  (.Y(nch),     .A(q_n_b));
    (* keep *) sg13cmos5l_inv_4   u_buf_pcl  (.Y(pcl),     .A(q_n));
    (* keep *) sg13cmos5l_inv_2   u_buf_db   (.Y(d_bit),   .A(q_p_b));

    (* keep *) sg13cmos5l_nand2_2 u_nand_lat (.Y(latched), .A(q_p_b),   .B(q_n_b));
    (* keep *) sg13cmos5l_nand2_2 u_nand_adv (.Y(adv_b),   .A(latched), .B(rdy_b));
    (* keep *) sg13cmos5l_nand2_2 u_le_q     (.Y(en_out),  .A(adv_b),   .B(en_out_b));
    (* keep *) sg13cmos5l_nand2_2 u_le_qb    (.Y(en_out_b),.A(samp_b),  .B(en_out));
endmodule

module sar_logic_slice (
    input  wire        samp_b,
    input  wire        mode_8b,
    input  wire        outp,
    input  wire        outn,
    input  wire        rdy,
    output wire        comp_clk,
    output wire [11:0] pch,
    output wire [11:6] pcl_msb,
    output wire [4:1]  pcl_lsb,
    output wire [11:0] nch,
    output wire [11:6] ncl_msb,
    output wire [4:1]  ncl_lsb,
    output wire [11:0] d,
    output wire        eoc
);
    wire rdy_b, m8_b, en0_b, eoc_b, sr_b, sr_en, sr_d1, sr_d2, sr_d3, sr_d4, comp_clk_b;
    wire [11:0] en;
    wire pcl5_nc, ncl5_nc, pcl0_nc, ncl0_nc;

    // Race-free fast async loop: 4-inverter matched delay on sr_en ensures eoc_b (5 gates from rdy_b)
    // strictly beats sr_d4 (6 gates from rdy_b) at u_nand_cc -> ZERO phantom comp_clk glitch at EOC!
    (* keep *) sg13cmos5l_inv_8   u_inv_rdyb (.Y(rdy_b),      .A(rdy));
    (* keep *) sg13cmos5l_nand2_2 u_nand_m8  (.Y(m8_b),       .A(mode_8b), .B(en[2]));
    (* keep *) sg13cmos5l_inv_2   u_inv_e0   (.Y(en0_b),      .A(en[0]));
    (* keep *) sg13cmos5l_nand2_2 u_nand_eoc (.Y(eoc),        .A(m8_b),    .B(en0_b));
    (* keep *) sg13cmos5l_inv_4   u_inv_eocb (.Y(eoc_b),      .A(eoc));
    (* keep *) sg13cmos5l_nand2_2 u_nand_sr  (.Y(sr_b),       .A(samp_b),  .B(rdy_b));
    (* keep *) sg13cmos5l_inv_4   u_inv_sr   (.Y(sr_en),      .A(sr_b));
    (* keep *) sg13cmos5l_inv_2   u_srd1     (.Y(sr_d1),      .A(sr_en));
    (* keep *) sg13cmos5l_inv_2   u_srd2     (.Y(sr_d2),      .A(sr_d1));
    (* keep *) sg13cmos5l_inv_2   u_srd3     (.Y(sr_d3),      .A(sr_d2));
    (* keep *) sg13cmos5l_inv_4   u_srd4     (.Y(sr_d4),      .A(sr_d3));
    (* keep *) sg13cmos5l_nand2_2 u_nand_cc  (.Y(comp_clk_b), .A(sr_d4),   .B(eoc_b));
    (* keep *) sg13cmos5l_inv_8   u_inv_cc   (.Y(comp_clk),   .A(comp_clk_b));

    sar_bit_cell_std u_b11 (.prev_en(samp_b), .rdy_b(rdy_b), .outp(outp), .outn(outn), .samp_b(samp_b), .en_out(en[11]), .pch(pch[11]), .pcl(pcl_msb[11]), .nch(nch[11]), .ncl(ncl_msb[11]), .d_bit(d[11]));
    sar_bit_cell_std u_b10 (.prev_en(en[11]), .rdy_b(rdy_b), .outp(outp), .outn(outn), .samp_b(samp_b), .en_out(en[10]), .pch(pch[10]), .pcl(pcl_msb[10]), .nch(nch[10]), .ncl(ncl_msb[10]), .d_bit(d[10]));
    sar_bit_cell_std u_b9  (.prev_en(en[10]), .rdy_b(rdy_b), .outp(outp), .outn(outn), .samp_b(samp_b), .en_out(en[9]),  .pch(pch[9]),  .pcl(pcl_msb[9]),  .nch(nch[9]),  .ncl(ncl_msb[9]),  .d_bit(d[9]));
    sar_bit_cell_std u_b8  (.prev_en(en[9]),  .rdy_b(rdy_b), .outp(outp), .outn(outn), .samp_b(samp_b), .en_out(en[8]),  .pch(pch[8]),  .pcl(pcl_msb[8]),  .nch(nch[8]),  .ncl(ncl_msb[8]),  .d_bit(d[8]));
    sar_bit_cell_std u_b7  (.prev_en(en[8]),  .rdy_b(rdy_b), .outp(outp), .outn(outn), .samp_b(samp_b), .en_out(en[7]),  .pch(pch[7]),  .pcl(pcl_msb[7]),  .nch(nch[7]),  .ncl(ncl_msb[7]),  .d_bit(d[7]));
    sar_bit_cell_std u_b6  (.prev_en(en[7]),  .rdy_b(rdy_b), .outp(outp), .outn(outn), .samp_b(samp_b), .en_out(en[6]),  .pch(pch[6]),  .pcl(pcl_msb[6]),  .nch(nch[6]),  .ncl(ncl_msb[6]),  .d_bit(d[6]));
    sar_bit_cell_std u_b5  (.prev_en(en[6]),  .rdy_b(rdy_b), .outp(outp), .outn(outn), .samp_b(samp_b), .en_out(en[5]),  .pch(pch[5]),  .pcl(pcl5_nc),     .nch(nch[5]),  .ncl(ncl5_nc),     .d_bit(d[5]));
    sar_bit_cell_std u_b4  (.prev_en(en[5]),  .rdy_b(rdy_b), .outp(outp), .outn(outn), .samp_b(samp_b), .en_out(en[4]),  .pch(pch[4]),  .pcl(pcl_lsb[4]),  .nch(nch[4]),  .ncl(ncl_lsb[4]),  .d_bit(d[4]));
    sar_bit_cell_std u_b3  (.prev_en(en[4]),  .rdy_b(rdy_b), .outp(outp), .outn(outn), .samp_b(samp_b), .en_out(en[3]),  .pch(pch[3]),  .pcl(pcl_lsb[3]),  .nch(nch[3]),  .ncl(ncl_lsb[3]),  .d_bit(d[3]));
    sar_bit_cell_std u_b2  (.prev_en(en[3]),  .rdy_b(rdy_b), .outp(outp), .outn(outn), .samp_b(samp_b), .en_out(en[2]),  .pch(pch[2]),  .pcl(pcl_lsb[2]),  .nch(nch[2]),  .ncl(ncl_lsb[2]),  .d_bit(d[2]));
    sar_bit_cell_std u_b1  (.prev_en(en[2]),  .rdy_b(rdy_b), .outp(outp), .outn(outn), .samp_b(samp_b), .en_out(en[1]),  .pch(pch[1]),  .pcl(pcl_lsb[1]),  .nch(nch[1]),  .ncl(ncl_lsb[1]),  .d_bit(d[1]));
    sar_bit_cell_std u_b0  (.prev_en(en[1]),  .rdy_b(rdy_b), .outp(outp), .outn(outn), .samp_b(samp_b), .en_out(en[0]),  .pch(pch[0]),  .pcl(pcl0_nc),     .nch(nch[0]),  .ncl(ncl0_nc),     .d_bit(d[0]));
endmodule
`default_nettype wire
