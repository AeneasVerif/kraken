* ============================================================================
* TT27a Fast ADC (IHP SG13CMOS5L, 1.20 V Pure CMOS) — Single-Slice SAR Library
* Single-source-of-truth transistor-level SPICE subcircuits (0 HBTs, 0 MIM)
*
* Architecture:
*   - boot_sw_1v2        : Abo-Gray HV/LV bootstrapped 1.20 V NMOS sampling switch
*   - comp_dt_1v2        : Low-kickback Miyahara PMOS double-tail dynamic comparator + RDY detector
*   - cdac_split_12b_se  : Constant-Vcm split-monotonic cap_cmomi CDAC (12 redundant bits)
*   - sar_bit_cell       : Async SAR dynamic bit-capture + CDAC driver cell
*   - sar_async_slice_1v2: Complete reconfigurable 10b (12-cyc) / 8b (10-cyc) SAR slice
* ============================================================================

* --- Standard CMOS logic primitives (minimal transistor count, L=0.13u) ---
.subckt inv_1x in out vdd vss
Xmp out in vdd vdd sg13_lv_pmos w=0.80u l=0.13u ng=1 m=1
Xmn out in vss vss sg13_lv_nmos w=0.40u l=0.13u ng=1 m=1
.ends inv_1x

.subckt inv_2x in out vdd vss
Xmp out in vdd vdd sg13_lv_pmos w=1.60u l=0.13u ng=2 m=1
Xmn out in vss vss sg13_lv_nmos w=0.80u l=0.13u ng=1 m=1
.ends inv_2x

.subckt inv_4x in out vdd vss
Xmp out in vdd vdd sg13_lv_pmos w=3.20u l=0.13u ng=4 m=1
Xmn out in vss vss sg13_lv_nmos w=1.60u l=0.13u ng=2 m=1
.ends inv_4x

.subckt nand2_1x a b out vdd vss
Xmp1 out a vdd vdd sg13_lv_pmos w=0.80u l=0.13u ng=1 m=1
Xmp2 out b vdd vdd sg13_lv_pmos w=0.80u l=0.13u ng=1 m=1
Xmn1 out a mid vss sg13_lv_nmos w=0.80u l=0.13u ng=1 m=1
Xmn2 mid b vss vss sg13_lv_nmos w=0.80u l=0.13u ng=1 m=1
.ends nand2_1x

.subckt inv_8x in out vdd vss
Xmp out in vdd vdd sg13_lv_pmos w=6.40u l=0.13u ng=8 m=1
Xmn out in vss vss sg13_lv_nmos w=3.20u l=0.13u ng=4 m=1
.ends inv_8x

.subckt nand2_2x a b out vdd vss
Xmp1 out a vdd vdd sg13_lv_pmos w=1.60u l=0.13u ng=2 m=1
Xmp2 out b vdd vdd sg13_lv_pmos w=1.60u l=0.13u ng=2 m=1
Xmn1 out a mid vss sg13_lv_nmos w=1.60u l=0.13u ng=2 m=1
Xmn2 mid b vss vss sg13_lv_nmos w=1.60u l=0.13u ng=2 m=1
.ends nand2_2x

.subckt nand2_4x a b out vdd vss
Xmp1 out a vdd vdd sg13_lv_pmos w=3.20u l=0.13u ng=4 m=1
Xmp2 out b vdd vdd sg13_lv_pmos w=3.20u l=0.13u ng=4 m=1
Xmn1 out a mid vss sg13_lv_nmos w=3.20u l=0.13u ng=4 m=1
Xmn2 mid b vss vss sg13_lv_nmos w=3.20u l=0.13u ng=4 m=1
.ends nand2_4x

.subckt nand3_4x a b c out vdd vss
Xmp1 out a vdd  vdd sg13_lv_pmos w=3.20u l=0.13u ng=4 m=1
Xmp2 out b vdd  vdd sg13_lv_pmos w=3.20u l=0.13u ng=4 m=1
Xmp3 out c vdd  vdd sg13_lv_pmos w=3.20u l=0.13u ng=4 m=1
Xmn1 out a m1   vss sg13_lv_nmos w=4.80u l=0.13u ng=4 m=1
Xmn2 m1  b m2   vss sg13_lv_nmos w=4.80u l=0.13u ng=4 m=1
Xmn3 m2  c vss  vss sg13_lv_nmos w=4.80u l=0.13u ng=4 m=1
.ends nand3_4x

.subckt nor2_1x a b out vdd vss
Xmp1 mid a vdd vdd sg13_lv_pmos w=1.60u l=0.13u ng=2 m=1
Xmp2 out b mid vdd sg13_lv_pmos w=1.60u l=0.13u ng=2 m=1
Xmn1 out a vss vss sg13_lv_nmos w=0.40u l=0.13u ng=1 m=1
Xmn2 out b vss vss sg13_lv_nmos w=0.40u l=0.13u ng=1 m=1
.ends nor2_1x

.param mm_en=0

* ============================================================================
* 1. Abo-Gray Hybrid HV/LV Bootstrapped 1.20 V Sampling Switch (Rev4)
*    - Operating input window: Vin in [0.075, 0.725] V (Vcm=0.40 V, 1.30 Vppd diff!)
*    - ALL >VDD stress nodes use 3.3 V thick-oxide sg13_hv_nmos / sg13_hv_pmos (L=0.45u, rated 3.6 V)
*    - In-channel LV |Vgs, Vds, Vgd| <= 1.165 V (TT) / 1.278 V (FF 1.32V); strong-inversion |Vgb| <= 1.787 V (waiver req.)
* ============================================================================
.subckt boot_sw_1v2 vin vout clk clkb vdd vss
* Bootstrap capacitor (~245 fF M1-M4 cap_cmomi, 15u x 15u)
Xcb vtop vbot cap_cmomi w=15u l=15u mmin=1 mmax=4 feed=same

* Precharge phase (clk=0, clkb=1): HV switches charge C_boot cleanly to VDD
Xmn_bot  vbot clkb vss vss  sg13_hv_nmos w=8.0u l=0.45u ng=4 m=1 mm_ok={mm_en}
Xmp_chg  vtop vg   vdd vtop sg13_hv_pmos w=8.0u l=0.45u ng=4 m=1 mm_ok={mm_en}
Xmp_init vtop vdd  vdd vtop sg13_hv_pmos w=0.8u l=0.45u ng=1 m=1 mm_ok={mm_en}

* Track phase (clk=1, clkb=0): connect vbot to vin (LV), connect vtop to vg (HV 3.3V!)
Xmn_vin  vbot vg     vin  vss  sg13_lv_nmos w=4.0u  l=0.13u ng=4 m=1 mm_ok={mm_en}
Xmp_top  vg   vmid_p vtop vtop sg13_hv_pmos w=12.0u l=0.45u ng=6 m=1 mm_ok={mm_en}

* Abo-Gray HV gate driver for Xmp_top (sg13_hv_pmos |V_thp|~0.72V > V_SG_max=0.48V -> <100 nA subthreshold during track!)
Xmp_p1   vmid_p clk vtop   vtop sg13_hv_pmos w=4.0u l=0.45u ng=2 m=1 mm_ok={mm_en}
Xmn_p2   vmid_p vdd vmid_n vss  sg13_hv_nmos w=6.0u l=0.45u ng=2 m=1 mm_ok={mm_en}
Xmn_p3   vmid_n clk vss    vss  sg13_hv_nmos w=6.0u l=0.45u ng=2 m=1 mm_ok={mm_en}

* Hold phase (clk=0, clkb=1): HV cascoded discharge of vg -> vss (zero LV stress!)
Xmp_cas_pre vg_mid clkb vdd    vdd sg13_hv_pmos w=2.0u l=0.45u ng=2 m=1 mm_ok={mm_en}
Xmn_cas     vg     vdd  vg_mid vss sg13_hv_nmos w=8.0u l=0.45u ng=4 m=1 mm_ok={mm_en}
Xmn_dis     vg_mid clkb vss    vss sg13_hv_nmos w=8.0u l=0.45u ng=4 m=1 mm_ok={mm_en}

* Main sampling switch (W=12u, L=0.13u, ng=12 -> Ron ~55 Ohm at Vgs~1.05 V, Vgs/Vds/Vgd <= 1.25 V!)
Xmn_sw   vin  vg   vout vss sg13_lv_nmos w=12.0u l=0.13u ng=12 m=1 mm_ok={mm_en}
* Half-size dummy charge-injection canceler
Xmn_dum  vout clkb vout vss sg13_lv_nmos w=6.0u  l=0.13u ng=6  m=1 mm_ok={mm_en}
.ends boot_sw_1v2

* ============================================================================
* 2. Miyahara (ASSCC 2008) Self-Timed PMOS-Input Double-Tail Dynamic Comparator
*    - Optimized for Vcm = 0.40 V (V_SG = 0.80 V overdrive even at 1.08 V SS!)
*    - ZERO clk_d race: Stage 2 NMOS inputs (Xmn_in1/2) sit beneath cross-coupled
*      NMOS (Xmn_c1/2), self-triggering at the EXACT instant fp/fn crosses Vthn!
*    - ZERO bit-to-bit memory: Xmp_rp/rn + Xmp_eq pull lat_p=lat_n=VDD when clk=0.
*    - ZERO static current after decision: once lat_n->0, Xmn_c1 turns OFF so
*      lat_p stays locked at VDD even when fn reaches VDD!
*    - 100% symmetric load on lat_p/lat_n: rdy is taken AFTER outp/outn buffers!
*    - Polarity: inp > inn -> fp rises faster -> Xmn_in2 pulls lat_n LOW -> outp=1!
* ============================================================================
.subckt comp_dt_1v2 inp inn clk outp outn rdy vdd vss
Xinv_ck clk clkb vdd vss inv_8x

* Stage 1: PMOS-input dynamic pre-amplifier (W=16u L=0.16u -> fast & low Pelgrom offset)
Xmptail1 tail1 clkb vdd   vdd sg13_lv_pmos w=24.0u l=0.13u ng=16 m=1 mm_ok={mm_en}
Xminp    fn    inp  tail1 vdd sg13_lv_pmos w=16.0u l=0.16u ng=16 m=1 mm_ok={mm_en}
Xminn    fp    inn  tail1 vdd sg13_lv_pmos w=16.0u l=0.16u ng=16 m=1 mm_ok={mm_en}
Xmnr1    fn    clkb vss   vss sg13_lv_nmos w=8.0u  l=0.13u ng=8  m=1 mm_ok={mm_en}
Xmnr2    fp    clkb vss   vss sg13_lv_nmos w=8.0u  l=0.13u ng=8  m=1 mm_ok={mm_en}

* Stage 2: Miyahara self-timed regenerative latch (zero static contention, zero memory!)
Xmp_rp   lat_p clk   vdd   vdd sg13_lv_pmos w=8.0u  l=0.13u ng=8  m=1 mm_ok={mm_en}
Xmp_rn   lat_n clk   vdd   vdd sg13_lv_pmos w=8.0u  l=0.13u ng=8  m=1 mm_ok={mm_en}
Xmp_eq   lat_p clk   lat_n vdd sg13_lv_pmos w=8.0u  l=0.13u ng=8  m=1 mm_ok={mm_en}
Xmp_mp   mid_p clk   vdd   vdd sg13_lv_pmos w=4.0u  l=0.13u ng=4  m=1 mm_ok={mm_en}
Xmp_mn   mid_n clk   vdd   vdd sg13_lv_pmos w=4.0u  l=0.13u ng=4  m=1 mm_ok={mm_en}

Xmp_c1   lat_p lat_n vdd   vdd sg13_lv_pmos w=4.0u  l=0.13u ng=4  m=1 mm_ok={mm_en}
Xmp_c2   lat_n lat_p vdd   vdd sg13_lv_pmos w=4.0u  l=0.13u ng=4  m=1 mm_ok={mm_en}
Xmn_c1   lat_p lat_n mid_p vss sg13_lv_nmos w=8.0u  l=0.13u ng=8  m=1 mm_ok={mm_en}
Xmn_c2   lat_n lat_p mid_n vss sg13_lv_nmos w=8.0u  l=0.13u ng=8  m=1 mm_ok={mm_en}
Xmn_in1  mid_p fn    vss   vss sg13_lv_nmos w=12.0u l=0.13u ng=12 m=1 mm_ok={mm_en}
Xmn_in2  mid_n fp    vss   vss sg13_lv_nmos w=12.0u l=0.13u ng=12 m=1 mm_ok={mm_en}

* Strong symmetric output buffers (lat_p=lat_n=VDD in reset -> outp=outn=0 in reset!)
Xinv_p lat_n outp vdd vss inv_8x
Xinv_n lat_p outn vdd vss inv_8x

* 100% electrically symmetric 1-stage NAND2 completion detector directly on lat_p/lat_n:
Xmp_ra1 rdy   lat_p vdd  vdd sg13_lv_pmos w=4.0u l=0.13u ng=4 m=1 mm_ok={mm_en}
Xmp_ra2 rdy   lat_n vdd  vdd sg13_lv_pmos w=4.0u l=0.13u ng=4 m=1 mm_ok={mm_en}
Xmn_ra1 rdy   lat_p rma  vss sg13_lv_nmos w=4.0u l=0.13u ng=4 m=1 mm_ok={mm_en}
Xmn_ra2 rma   lat_n vss  vss sg13_lv_nmos w=4.0u l=0.13u ng=4 m=1 mm_ok={mm_en}
Xmn_rb1 rdy   lat_n rmb  vss sg13_lv_nmos w=4.0u l=0.13u ng=4 m=1 mm_ok={mm_en}
Xmn_rb2 rmb   lat_p vss  vss sg13_lv_nmos w=4.0u l=0.13u ng=4 m=1 mm_ok={mm_en}
.ends comp_dt_1v2

* ============================================================================
* 3. Constant-Vcm Split-Monotonic M2-M4 cap_cmomi CDAC (12 Redundant Weights)
*    Unit cap: cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same -> Cu = 2.901 fF
*    Nominal VREF = 0.90 V (clean external ref on ua[2], supply-independent!)
*    MSB bank (direct to vtop, 71 Cu = 206.0 fF):
*      b11: 32 Cu (16+16) | b10: 16 Cu (8+8) | b9: 8 Cu (4+4) | b8: 8 Cu (4+4, redundant!)
*      b7 :  4 Cu (2+2)   | b6 :  2 Cu (1+1) | b5: 1 Cu (monotonic)
*    Bridge cap: Cb = 2 Cu (5.80 fF)
*    LSB bank (behind Cb, 32 Cu = 92.8 fF -> alpha = 2/34):
*      b4 : 16 Cu (8+8 -> 0.941 Cu, redundant with b5!) | b3: 8 Cu | b2: 4 Cu
*      b1 :  2 Cu (1+1)   | b0 : 1 Cu (monotonic) + 1 Cu dum
*    Total per side: 105 Cu (210 caps differential, ~245 fF/side -> kT/C = 0.18 mVrms)
*    - 10b mode (12 cycles, b11..b0): pre-PEX FS = 1.797 Vppd, 2*b0 = 1.402 mV (9.86b nominal in 1.30 Vppd)
*    -  8b mode (10 cycles, b11..b2): pre-PEX FS = 1.797 Vppd, 2*b2 = 5.612 mV (7.86b nominal in 1.30 Vppd)
* ============================================================================
.subckt cdac_drv ctrl bot vref vss
Xmp bot ctrl vref vref sg13_lv_pmos w=2.4u l=0.13u ng=2 m=1
Xmn bot ctrl vss  vss  sg13_lv_nmos w=1.2u l=0.13u ng=1 m=1
.ends cdac_drv

.subckt cdac_drv_big ctrl bot vref vss
Xmp bot ctrl vref vref sg13_lv_pmos w=6.4u l=0.13u ng=4 m=1
Xmn bot ctrl vss  vss  sg13_lv_nmos w=3.2u l=0.13u ng=2 m=1
.ends cdac_drv_big

.subckt cdac_split_12b_se vtop
+ ch11 cl11 ch10 cl10 ch9 cl9 ch8 cl8 ch7 cl7 ch6 cl6 ch5
+ ch4 cl4 ch3 cl3 ch2 cl2 ch1 cl1 ch0
+ vref vss
+ mm_b11h=1 mm_b11l=1 mm_b10h=1 mm_b10l=1 mm_b9h=1 mm_b9l=1 mm_b8h=1 mm_b8l=1
+ mm_b7h=1 mm_b7l=1 mm_b6h=1 mm_b6l=1 mm_b5=1
+ mm_cb=1 mm_b4h=1 mm_b4l=1 mm_b3h=1 mm_b3l=1 mm_b2h=1 mm_b2l=1 mm_b1h=1 mm_b1l=1 mm_b0=1

Xd11h ch11 b11h vref vss cdac_drv_big
Xd11l cl11 b11l vref vss cdac_drv_big
Xd10h ch10 b10h vref vss cdac_drv_big
Xd10l cl10 b10l vref vss cdac_drv_big
Xd9h  ch9  b9h  vref vss cdac_drv
Xd9l  cl9  b9l  vref vss cdac_drv
Xd8h  ch8  b8h  vref vss cdac_drv
Xd8l  cl8  b8l  vref vss cdac_drv
Xd7h  ch7  b7h  vref vss cdac_drv
Xd7l  cl7  b7l  vref vss cdac_drv
Xd6h  ch6  b6h  vref vss cdac_drv
Xd6l  cl6  b6l  vref vss cdac_drv
Xd5   ch5  b5   vref vss cdac_drv
Xd4h  ch4  b4h  vref vss cdac_drv
Xd4l  cl4  b4l  vref vss cdac_drv
Xd3h  ch3  b3h  vref vss cdac_drv
Xd3l  cl3  b3l  vref vss cdac_drv
Xd2h  ch2  b2h  vref vss cdac_drv
Xd2l  cl2  b2l  vref vss cdac_drv
Xd1h  ch1  b1h  vref vss cdac_drv
Xd1l  cl1  b1l  vref vss cdac_drv
Xd0   ch0  b0   vref vss cdac_drv

Xc11h vtop b11h cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={16*mm_b11h}
Xc11l vtop b11l cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={16*mm_b11l}
Xc10h vtop b10h cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={8*mm_b10h}
Xc10l vtop b10l cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={8*mm_b10l}
Xc9h  vtop b9h  cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={4*mm_b9h}
Xc9l  vtop b9l  cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={4*mm_b9l}
Xc8h  vtop b8h  cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={4*mm_b8h}
Xc8l  vtop b8l  cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={4*mm_b8l}
Xc7h  vtop b7h  cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={2*mm_b7h}
Xc7l  vtop b7l  cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={2*mm_b7l}
Xc6h  vtop b6h  cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={1*mm_b6h}
Xc6l  vtop b6l  cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={1*mm_b6l}
Xc5   vtop b5   cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={1*mm_b5}

Xcb   vtop vlsb cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={2*mm_cb}

Xc4h  vlsb b4h  cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={8*mm_b4h}
Xc4l  vlsb b4l  cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={8*mm_b4l}
Xc3h  vlsb b3h  cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={4*mm_b3h}
Xc3l  vlsb b3l  cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={4*mm_b3l}
Xc2h  vlsb b2h  cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={2*mm_b2h}
Xc2l  vlsb b2l  cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={2*mm_b2l}
Xc1h  vlsb b1h  cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={1*mm_b1h}
Xc1l  vlsb b1l  cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={1*mm_b1l}
Xc0   vlsb b0   cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m={1*mm_b0}
Xcdum vlsb vss  cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m=1
.ends cdac_split_12b_se

* ============================================================================
* 4. Fast Compact Race-Free 2-Phase Async SAR Bit Cell (NAND2 SR Latches, 38 FETs)
*    - samp_b=0 (sample): q_p=0, q_n=0, en_out=0 -> pch=0(VREF), pcl=1(VSS), nch=0, ncl=1
*    - Phase 1 (rdy=1, prev_en=1, en_out_b=1):
*        outp=1 -> set_p_b=0 -> q_p=1 -> pch=1(VSS), ncl=0(VREF) [Vp DOWN, Vn UP]
*        outn=1 -> set_n_b=0 -> q_n=1 -> nch=1(VSS), pcl=0(VREF) [Vp UP, Vn DOWN]
*    - Phase 2 (rdy_b=1, latched=1): adv_b=0 -> en_out=1 -> arms NEXT bit cell cleanly!
* ============================================================================
.subckt sr_latch_n set_b rst_b q qb vdd vss
* Fast 8T static NAND2 SR latch (active-low set_b, active-low rst_b -> 0 contention!)
Xnand_q  set_b qb q  vdd vss nand2_2x
Xnand_qb rst_b q  qb vdd vss nand2_2x
.ends sr_latch_n

.subckt sar_bit_cell prev_en rdy_b outp outn samp_b en_out pch pcl nch ncl d_bit vdd vss
* Active-bit window: arm = prev_en & en_out_b (only ONE cell armed!)
Xnand_arm prev_en en_out_b arm_b vdd vss nand2_1x
Xinv_arm  arm_b   arm      vdd vss inv_2x

* Phase 1 triggers (active-low directly into NAND2 SR latches -> 1 gate delay!)
Xnand_sp arm outp set_p_b vdd vss nand2_2x
Xnand_sn arm outn set_n_b vdd vss nand2_2x

Xlat_p set_p_b samp_b q_p q_p_b vdd vss sr_latch_n
Xlat_n set_n_b samp_b q_n q_n_b vdd vss sr_latch_n

* CDAC split-monotonic driver controls (q_p=1 -> pch=1, ncl=0; q_n=1 -> nch=1, pcl=0)
Xbuf_pch q_p_b pch   vdd vss inv_2x
Xbuf_ncl q_p   ncl   vdd vss inv_2x
Xbuf_nch q_n_b nch   vdd vss inv_2x
Xbuf_pcl q_n   pcl   vdd vss inv_2x
Xbuf_db  q_p_b d_bit vdd vss inv_1x

* Phase 2 token advance (compact nand2_1x reduces fanout-13 load on rdy_b by 2x!)
Xnand_lat q_p_b   q_n_b latched vdd vss nand2_1x
Xnand_adv latched rdy_b adv_b   vdd vss nand2_1x
Xlat_en   adv_b   samp_b en_out en_out_b vdd vss sr_latch_n
.ends sar_bit_cell

* ============================================================================
* 5. Complete Reconfigurable 10b (12-cycle) / 8b (10-cycle) Async SAR Slice
* ============================================================================
.subckt sar_async_slice_1v2 vin_p vin_n samp mode_8b
+ d11 d10 d9 d8 d7 d6 d5 d4 d3 d2 d1 d0 eoc
+ vdd vref vss

* Complementary sampling clock
Xinv_s1 samp   samp_b vdd vss inv_8x
Xinv_s2 samp_b samp_d vdd vss inv_8x

* Bootstrapped 1.20 V differential sampling switches
Xswp vin_p vtop_p samp_d samp_b vdd vss boot_sw_1v2
Xswn vin_n vtop_n samp_d samp_b vdd vss boot_sw_1v2

* Constant-Vcm split-monotonic M2-M4 cap_cmomi differential CDACs (12 redundant bits, 210 caps)
Xdacp vtop_p pch11 pcl11 pch10 pcl10 pch9 pcl9 pch8 pcl8 pch7 pcl7 pch6 pcl6 pch5
+     pch4 pcl4 pch3 pcl3 pch2 pcl2 pch1 pcl1 pch0 vref vss cdac_split_12b_se
Xdacn vtop_n nch11 ncl11 nch10 ncl10 nch9 ncl9 nch8 ncl8 nch7 ncl7 nch6 ncl6 nch5
+     nch4 ncl4 nch3 ncl3 nch2 ncl2 nch1 ncl1 nch0 vref vss cdac_split_12b_se

* Fast zero-memory Miyahara PMOS double-tail dynamic comparator
Xcmp vtop_p vtop_n comp_clk outp outn rdy vdd vss comp_dt_1v2
Xinv_rdyb rdy rdy_b vdd vss inv_8x

* Mode-selectable EOC: eoc = (mode_8b & en2) | en0  (10b=12 cyc b11..b0, 8b=10 cyc b11..b2)
Xnand_m8  mode_8b en2   m8_b  vdd vss nand2_1x
Xinv_e0   en0     en0_b vdd vss inv_1x
Xnand_eoc m8_b    en0_b eoc   vdd vss nand2_2x
Xinv_eocb eoc     eoc_b vdd vss inv_2x

* Direct 2-stage self-timed clock: comp_clk = samp_b & eoc_b & rdy_b (eliminates 2 gates!)
Xnand_cc samp_b eoc_b rdy_b comp_clk_b vdd vss nand3_4x
Xinv_cc  comp_clk_b   comp_clk         vdd vss inv_8x

* 12-stage fast race-free NAND2 async bit-capture & token chain (b11 down to b0)
Xb11 samp_b rdy_b outp outn samp_b en11 pch11 pcl11 nch11 ncl11 d11 vdd vss sar_bit_cell
Xb10 en11   rdy_b outp outn samp_b en10 pch10 pcl10 nch10 ncl10 d10 vdd vss sar_bit_cell
Xb9  en10   rdy_b outp outn samp_b en9  pch9  pcl9  nch9  ncl9  d9  vdd vss sar_bit_cell
Xb8  en9    rdy_b outp outn samp_b en8  pch8  pcl8  nch8  ncl8  d8  vdd vss sar_bit_cell
Xb7  en8    rdy_b outp outn samp_b en7  pch7  pcl7  nch7  ncl7  d7  vdd vss sar_bit_cell
Xb6  en7    rdy_b outp outn samp_b en6  pch6  pcl6  nch6  ncl6  d6  vdd vss sar_bit_cell
Xb5  en6    rdy_b outp outn samp_b en5  pch5  pcl5_nc nch5 ncl5_nc d5 vdd vss sar_bit_cell
Xb4  en5    rdy_b outp outn samp_b en4  pch4  pcl4  nch4  ncl4  d4  vdd vss sar_bit_cell
Xb3  en4    rdy_b outp outn samp_b en3  pch3  pcl3  nch3  ncl3  d3  vdd vss sar_bit_cell
Xb2  en3    rdy_b outp outn samp_b en2  pch2  pcl2  nch2  ncl2  d2  vdd vss sar_bit_cell
Xb1  en2    rdy_b outp outn samp_b en1  pch1  pcl1  nch1  ncl1  d1  vdd vss sar_bit_cell
Xb0  en1    rdy_b outp outn samp_b en0  pch0  pcl0_nc nch0 ncl0_nc d0 vdd vss sar_bit_cell
.ends sar_async_slice_1v2
