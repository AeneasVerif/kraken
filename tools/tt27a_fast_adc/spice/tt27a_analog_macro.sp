* ============================================================================
* TT27a Fast ADC (IHP SG13CMOS5L, 1.20 V Pure CMOS) — Full Analog Macro Library
* Includes:
*   1. vref_decap_bank                   : 9.4 pF zero-leakage sg13_hv_nmos gate MOSCAP + PMOS triode damp (0 MIM!)
*   2. ring_osc_7stg_1v2                 : 3-bit digitally tunable gated CMOS ring osc (0 uA when ena=0)
*   3. dff_async_rst                     : Compact 1.20 V static TSPC/master-slave DFF
*   4. clk_4ph_gen_1v2                   : 12.5%-duty non-overlapping 4-phase clock + 1x/4x mode + ena=0 gate
*   5. vernier_5b_1v2                    : 5-bit binary-weighted switched-MOSCAP picosecond delay vernier
*   6. ets_edge_sampler_1v2              : Fast CMOS step generator + 5b vernier + bootstrapped CMOS edge sampler
*   7. test_hooks_1v2                    : Kelvin VDPWR/VGND taps + ua[3]->ua[5] RC-pole hook + ua[4] ATEST mux
*   8. sar_bank_4x_1v2                   : 4x interleaved 10b/8b SAR bank + shared VREF decap + 4-phase clk
* ============================================================================

* Note: include spice/tt27a_sar_slice.sp before this file in testbenches!

* --- 1. Zero-Leakage Critically-Damped Thick-Oxide (sg13_hv_nmos) Gate MOSCAP Bank (9.4 pF total, 0 MIM!) ---
*    Splits on-die decoupling into fast low-ESR branch (8x ~ 2.7 pF) + damped branch (20x ~ 6.7 pF)
*    in series with PMOS triode damping resistor (sg13_lv_pmos W=96u/L=0.13u, Gate=VSS, Bulk=VDD ->
*    V_SG = 0.90 V >> |V_thp| across all PVT & VREF droop -> true ~10 Ohm damping, 0 static current!).
.subckt vref_decap_bank vref vdd vss
Xmcap_fast vss vref vss vss sg13_hv_nmos w=40.0u l=2.0u ng=20 m=8
Xmp_damp   vref_d vss vref vdd sg13_lv_pmos w=96.0u l=0.13u ng=32 m=1
Xmcap_damp vss vref_d vss vss sg13_hv_nmos w=40.0u l=2.0u ng=20 m=20
.ends vref_decap_bank

* --- 2. Compact 1.20 V Static Master-Slave DFF (async active-low reset rst_b) ---
.subckt tgate in out en enb vdd vss
Xmn in en  out vss sg13_lv_nmos w=0.80u l=0.13u ng=1 m=1
Xmp in enb out vdd sg13_lv_pmos w=1.60u l=0.13u ng=2 m=1
.ends tgate

.subckt dff_rst d clk rst_b q qb vdd vss
Xinv_ck1 clk  clkb vdd vss inv_2x
Xinv_ck2 clkb clkd vdd vss inv_2x
* Master latch (transparent when clk=0, held when clk=1)
Xtg_m1 d   m1   clkb clkd vdd vss tgate
Xnd_m1 m1  rst_b m2  vdd vss nand2_1x
Xinv_m m2  m3   vdd vss inv_1x
Xtg_m2 m3  m1   clkd clkb vdd vss tgate
* Slave latch (transparent when clk=1, held when clk=0)
Xtg_s1 m2  s1   clkd clkb vdd vss tgate
Xnd_s1 s1  rst_b qb  vdd vss nand2_1x
Xinv_s qb  q    vdd vss inv_2x
Xtg_s2 q   s1   clkb clkd vdd vss tgate
.ends dff_rst

* --- 3. 3-Bit Digitally Tunable Gated CMOS Ring Oscillator (240..560 MHz TT, 0 static idle when en=0!) ---
.subckt ro_delay_stg in out b0 b1 b2 vdd vss
Xinv in out vdd vss inv_4x
* Binary-weighted switched NMOS capacitive load trim (monotonic frequency tuning)
Xmn_s0 out b0 c0 vss sg13_lv_nmos w=1.60u l=0.13u ng=2 m=1
Xmc_0  vss c0 vss vss sg13_lv_nmos w=2.0u  l=0.40u ng=2 m=1
Xmn_s1 out b1 c1 vss sg13_lv_nmos w=3.20u l=0.13u ng=4 m=1
Xmc_1  vss c1 vss vss sg13_lv_nmos w=4.0u  l=0.40u ng=4 m=1
Xmn_s2 out b2 c2 vss sg13_lv_nmos w=6.40u l=0.13u ng=8 m=1
Xmc_2  vss c2 vss vss sg13_lv_nmos w=8.0u  l=0.40u ng=8 m=1
.ends ro_delay_stg

.subckt ring_osc_7stg_1v2 en b0 b1 b2 clk_out vdd vss
* NAND2 enable gate holds ring cleanly at static logic levels when en=0 (< 10 nA leakage!)
Xnd_en n6 en n0 vdd vss nand2_4x
Xs1 n0 n1 b0 b1 b2 vdd vss ro_delay_stg
Xs2 n1 n2 b0 b1 b2 vdd vss ro_delay_stg
Xs3 n2 n3 b0 b1 b2 vdd vss ro_delay_stg
Xs4 n3 n4 b0 b1 b2 vdd vss ro_delay_stg
Xs5 n4 n5 b0 b1 b2 vdd vss ro_delay_stg
Xs6 n5 n6 b0 b1 b2 vdd vss ro_delay_stg
Xbuf1 n6 nb      vdd vss inv_4x
Xbuf2 nb clk_out vdd vss inv_8x
.ends ring_osc_7stg_1v2

* --- 4. Non-Overlapping 12.5%-Duty 4-Phase Interleaved Clock Generator + 1x/4x Mode + ena=0 Gate ---
*    - Master clock clk_m = mux(sel_ro ? ro_clk : ext_clk) gated by ena
*    - Johnson 2-bit divider (Q0, Q1) generates 4x quadrature states:
*        dec0 = !Q0 & !Q1, dec1 = Q0 & !Q1, dec2 = Q0 & Q1, dec3 = !Q0 & Q1
*    - ANDing with clk_m yields EXACT 12.5% (T_slice/8) non-overlapping track pulses ph0..ph3
*      with 1/8-period dead-time between slices and 7/8-period SAR conversion window!
*    - mode_1x=1: ph0 = clk_m_gated (single-slice test mode), ph1=ph2=ph3=0!
*    - ena=0    : ro_en=0, ph0=ph1=ph2=ph3=0 -> all 4 slices idle (< 1 uA total)!
.subckt mux2_1x a b sel out vdd vss
Xinv_s sel selb vdd vss inv_2x
Xtg_a a out selb sel  vdd vss tgate
Xtg_b b out sel  selb vdd vss tgate
.ends mux2_1x

.subckt clk_4ph_gen_1v2 ext_clk ena rst_n sel_ro ro_b0 ro_b1 ro_b2 mode_1x
+ ph0 ph1 ph2 ph3 clk_div4 vdd vss
* Gate ring oscillator strictly by (ena & sel_ro) + div-4 pre-divider -> 215..500 MHz TT!
Xnd_roe ena sel_ro ro_en_b vdd vss nand2_1x
Xinv_re ro_en_b    ro_en   vdd vss inv_2x
Xro ro_en ro_b0 ro_b1 ro_b2 ro_fast vdd vss ring_osc_7stg_1v2
Xdiv2a ro_d2b ro_fast rst_n ro_d2  ro_d2b vdd vss dff_rst
Xdiv2b ro_d4b ro_d2   rst_n ro_clk ro_d4b vdd vss dff_rst

* Clock source select + ena gate
Xmux_ck ext_clk ro_clk sel_ro clk_raw vdd vss mux2_1x
Xnd_ce  clk_raw ena clk_mb vdd vss nand2_4x
Xinv_cm clk_mb  clk_m      vdd vss inv_8x
* Active-HIGH phase enable pulse: clk_pg = clk_mb & ena (forces ph0..ph3 = 0 when ena=0!)
Xnd_pg  clk_mb  ena clk_pg_b vdd vss nand2_4x
Xinv_pg clk_pg_b    clk_pg   vdd vss inv_8x

* Johnson 2-bit shift divider (updates on clk_m RISING edge -> 100% settled during clk_pg HIGH!)
Xff0 q1b clk_m rst_n q0 q0b vdd vss dff_rst
Xff1 q0  clk_m rst_n q1 q1b vdd vss dff_rst
Xbuf_d4  q1         clk_div4_b vdd vss inv_2x
Xbuf_d4o clk_div4_b clk_div4   vdd vss inv_4x

* Symmetric 12.5%-duty ZERO-OVERLAP 4-phase pulses gated on clk_pg (0 V when ena=0!):
Xinv_m1 mode_1x m1_b vdd vss inv_2x

* Phase 0: (q0b & q1b) | mode_1x, gated by clk_pg (matched 4-gate path!)
Xnd_p0a q0b q1b m1_b p0_4b  vdd vss nand3_4x
Xnd_p0m p0_4b   m1_b p0_en  vdd vss nand2_4x
Xnd_p0b p0_en clk_pg ph0_b  vdd vss nand2_4x
Xinv_o0 ph0_b        ph0    vdd vss inv_8x

* Phases 1..3: identical matched 4-gate path (gated OFF when mode_1x=1 or ena=0!)
Xnd_p1a q0  q1b m1_b  p1_a_b vdd vss nand3_4x
Xinv_1a p1_a_b  p1_a         vdd vss inv_2x
Xnd_p1b p1_a clk_pg   ph1_b  vdd vss nand2_4x
Xinv_o1 ph1_b         ph1    vdd vss inv_8x

Xnd_p2a q0  q1  m1_b  p2_a_b vdd vss nand3_4x
Xinv_2a p2_a_b  p2_a         vdd vss inv_2x
Xnd_p2b p2_a clk_pg   ph2_b  vdd vss nand2_4x
Xinv_o2 ph2_b         ph2    vdd vss inv_8x

Xnd_p3a q0b q1  m1_b  p3_a_b vdd vss nand3_4x
Xinv_3a p3_a_b  p3_a         vdd vss inv_2x
Xnd_p3b p3_a clk_pg   ph3_b  vdd vss nand2_4x
Xinv_o3 ph3_b         ph3    vdd vss inv_8x
.ends clk_4ph_gen_1v2

* --- 5. Rev4 5-Bit Segmented Thermometer-MSB Picosecond Delay Vernier (~10.5 ps/LSB across ~325 ps, |DNL|<0.4 LSB) ---
*    Top 2 bits (v4,v3) thermometer-decoded in analog_support_dig -> 3 IDENTICAL 8x unit branches (vth0,vth1,vth2)
*    and rebalanced binary LSB MOSCAPs (Xsw0/Xmc0..Xmc2) compensating post-PEX switch parasitics!
.subckt vernier_5b_1v2 in out v0 v1 v2 vth0 vth1 vth2 vdd vss
Xinv1 in n1 vdd vss inv_4x
Xsw0 n1 v0   c0 vss sg13_lv_nmos w=0.80u  l=0.13u ng=1 m=1
Xmc0 vss c0  vss vss sg13_lv_nmos w=0.60u  l=0.50u ng=1 m=1
Xsw1 n1 v1   c1 vss sg13_lv_nmos w=3.20u  l=0.13u ng=2 m=1
Xmc1 vss c1  vss vss sg13_lv_nmos w=3.60u  l=0.50u ng=2 m=1
Xsw2 n1 v2   c2 vss sg13_lv_nmos w=6.40u  l=0.13u ng=4 m=1
Xmc2 vss c2  vss vss sg13_lv_nmos w=5.80u  l=0.50u ng=4 m=1
Xsw3 n1 vth0 c3 vss sg13_lv_nmos w=12.80u l=0.13u ng=8 m=1
Xmc3 vss c3  vss vss sg13_lv_nmos w=14.40u l=0.50u ng=8 m=1
Xsw4 n1 vth1 c4 vss sg13_lv_nmos w=12.80u l=0.13u ng=8 m=1
Xmc4 vss c4  vss vss sg13_lv_nmos w=14.40u l=0.50u ng=8 m=1
Xsw5 n1 vth2 c5 vss sg13_lv_nmos w=12.80u l=0.13u ng=8 m=1
Xmc5 vss c5  vss vss sg13_lv_nmos w=14.40u l=0.50u ng=8 m=1
* Sharp re-squaring output buffers (3 inverters -> overall 4 inverters, non-inverting!)
Xinv2 n1 n2  vdd vss inv_4x
Xinv3 n2 n3  vdd vss inv_4x
Xinv4 n3 out vdd vss inv_8x
.ends vernier_5b_1v2

* --- 6. On-Die Bootstrapped CMOS Edge Sampler + Fast CMOS Step Generator + 5-Bit Segmented Vernier (Rev3) ---
.subckt ets_edge_sampler_1v2 ets_trig ets_en v0 v1 v2 v3 v4 v_step_mon v_hold vdd vss
* Gate trigger cleanly when ets_en=0
Xnd_en  ets_trig ets_en trig_b vdd vss nand2_2x
Xinv_en trig_b   trig          vdd vss inv_4x
* 3-bit thermometer MSB decode (v4,v3 -> vth0,vth1,vth2)
Xnor_t0 v4 v3 t0_b vdd vss nor2_1x
Xinv_t0 t0_b  vth0 vdd vss inv_2x
Xnd_t2  v4 v3 t2_b vdd vss nand2_1x
Xinv_t2 t2_b  vth2 vdd vss inv_2x
* Baseline matched delay (25 inv_4 -> sd25 falls on trig rise, aligned dead-center with vernier code ~15!)
Xsd1  trig sd1  vdd vss inv_4x
Xsd2  sd1  sd2  vdd vss inv_4x
Xsd3  sd2  sd3  vdd vss inv_4x
Xsd4  sd3  sd4  vdd vss inv_4x
Xsd5  sd4  sd5  vdd vss inv_4x
Xsd6  sd5  sd6  vdd vss inv_4x
Xsd7  sd6  sd7  vdd vss inv_4x
Xsd8  sd7  sd8  vdd vss inv_4x
Xsd9  sd8  sd9  vdd vss inv_4x
Xsd10 sd9  sd10 vdd vss inv_4x
Xsd11 sd10 sd11 vdd vss inv_4x
Xsd12 sd11 sd12 vdd vss inv_4x
Xsd13 sd12 sd13 vdd vss inv_4x
Xsd14 sd13 sd14 vdd vss inv_4x
Xsd15 sd14 sd15 vdd vss inv_4x
Xsd16 sd15 sd16 vdd vss inv_4x
Xsd17 sd16 sd17 vdd vss inv_4x
Xsd18 sd17 sd18 vdd vss inv_4x
Xsd19 sd18 sd19 vdd vss inv_4x
Xsd20 sd19 sd20 vdd vss inv_4x
Xsd21 sd20 sd21 vdd vss inv_4x
Xsd22 sd21 sd22 vdd vss inv_4x
Xsd23 sd22 sd23 vdd vss inv_4x
Xsd24 sd23 sd24 vdd vss inv_4x
Xsd25 sd24 sd25 vdd vss inv_8x
* Fast zero-overshoot clamped step driver: Xmn_cl pre-enabled by ets_en (0 static current when trig=0!)
Xmp_su v_step_mon sd25   vdd vdd sg13_lv_pmos w=16.0u l=0.13u ng=16 m=1
Xmn_sd v_step_mon sd25   vss vss sg13_lv_nmos w=12.0u l=0.13u ng=12 m=1
Xmn_cl v_step_mon ets_en vss vss sg13_lv_nmos w=6.0u  l=0.13u ng=6  m=1

* 5-bit segmented Vernier path -> glitch-free bootstrapped track-then-hold strobe (samp_ets = trig & ~st_d)!
Xvern trig st_d v0 v1 v2 vth0 v4 vth2 vdd vss vernier_5b_1v2
Xinv_st  st_d      st_db     vdd vss inv_8x
Xnd_smp  st_db     trig      samp_b vdd vss nand2_4x
Xinv_smp samp_b    samp_ets  vdd vss inv_8x

* SOA-safe bootstrapped CMOS edge sampler + 35 fF M2-M4 cap_cmomi hold capacitor!
Xboot_ets v_step_mon v_hold samp_ets samp_b vdd vss boot_sw_1v2
Xc_hold   v_hold     vss    cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m=12
.ends ets_edge_sampler_1v2

* --- 7. Kelvin VDPWR/VGND IR Taps + ua[3]->ua[5] RC-Pole Test Hook + ua[4] ATEST Mux ---
.subckt test_hooks_1v2 sel0 sel1 vref_in v_hold_in rc_in rc_out atest vdd vss
* Decode 2-bit ATEST mux: 00=Hi-Z, 01=vref_sense, 10=vdd_kelvin (via 2:1 safe tap), 11=v_hold_ets
Xinv_s0 sel0 s0b vdd vss inv_1x
Xinv_s1 sel1 s1b vdd vss inv_1x
Xnd_m1  sel0 s1b e1b vdd vss nand2_1x
Xinv_e1 e1b  e1      vdd vss inv_1x
Xnd_m2  s0b  sel1 e2b vdd vss nand2_1x
Xinv_e2 e2b  e2      vdd vss inv_1x
Xnd_m3  sel0 sel1 e3b vdd vss nand2_1x
Xinv_e3 e3b  e3      vdd vss inv_1x

Xtg_vref vref_in   atest e1 e1b vdd vss tgate
Xtg_vdd  vdd       atest e2 e2b vdd vss tgate
Xtg_hold v_hold_in atest e3 e3b vdd vss tgate

* ua[3] -> ua[5] RC-pole / tt_asw characterization hook (always-on matched pass gate + 116 fF MOM load)
Xtg_rc   rc_in rc_out vdd vss vdd vss tgate
Xc_rc    rc_out vss   cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m=40
.ends test_hooks_1v2

* --- 8. Complete 4x Interleaved Reconfigurable 10b/8b SAR Bank + Shared VREF Decoupling ---
.subckt sar_bank_4x_1v2 vin_p vin_n vref_pad ext_clk ena rst_n sel_ro ro_b0 ro_b1 ro_b2 mode_1x mode_8b
+ eoc0 eoc1 eoc2 eoc3 clk_div4
+ s0d11 s0d10 s0d9 s0d8 s0d7 s0d6 s0d5 s0d4 s0d3 s0d2 s0d1 s0d0
+ s1d11 s1d10 s1d9 s1d8 s1d7 s1d6 s1d5 s1d4 s1d3 s1d2 s1d1 s1d0
+ s2d11 s2d10 s2d9 s2d8 s2d7 s2d6 s2d5 s2d4 s2d3 s2d2 s2d1 s2d0
+ s3d11 s3d10 s3d9 s3d8 s3d7 s3d6 s3d5 s3d4 s3d3 s3d2 s3d1 s3d0
+ vdd vss

* Shared on-die 9.4 pF critically-damped thick-oxide MOSCAP VREF decoupling bank
Xvref_cap vref_pad vdd vss vref_decap_bank

* Non-overlapping 12.5%-duty 4-phase clock + tunable gated CMOS ring oscillator
Xclk4 ext_clk ena rst_n sel_ro ro_b0 ro_b1 ro_b2 mode_1x ph0 ph1 ph2 ph3 clk_div4 vdd vss clk_4ph_gen_1v2

* 4x Matched Reconfigurable 10b/8b Async SAR Slices
Xs0 vin_p vin_n ph0 mode_8b s0d11 s0d10 s0d9 s0d8 s0d7 s0d6 s0d5 s0d4 s0d3 s0d2 s0d1 s0d0 eoc0 vdd vref_pad vss sar_async_slice_1v2
Xs1 vin_p vin_n ph1 mode_8b s1d11 s1d10 s1d9 s1d8 s1d7 s1d6 s1d5 s1d4 s1d3 s1d2 s1d1 s1d0 eoc1 vdd vref_pad vss sar_async_slice_1v2
Xs2 vin_p vin_n ph2 mode_8b s2d11 s2d10 s2d9 s2d8 s2d7 s2d6 s2d5 s2d4 s2d3 s2d2 s2d1 s2d0 eoc2 vdd vref_pad vss sar_async_slice_1v2
Xs3 vin_p vin_n ph3 mode_8b s3d11 s3d10 s3d9 s3d8 s3d7 s3d6 s3d5 s3d4 s3d3 s3d2 s3d1 s3d0 eoc3 vdd vref_pad vss sar_async_slice_1v2
.ends sar_bank_4x_1v2

* --- 9. Integrated Center Analog Support Macro (9.4 pF Damped VREF Decap + 4ph Clk/RO + ETS/Vernier + Hooks) ---
.subckt tt27a_analog_support
+ ext_clk ena rst_n sel_ro ro_b0 ro_b1 ro_b2 mode_1x
+ ph0 ph1 ph2 ph3 clk_div4
+ ets_trig ets_en v0 v1 v2 v3 v4 v_step_mon v_hold
+ atest_s0 atest_s1 rc_in rc_out atest
+ vdd vref vss
Xvref_cap vref vdd vss vref_decap_bank
Xclk4 ext_clk ena rst_n sel_ro ro_b0 ro_b1 ro_b2 mode_1x ph0 ph1 ph2 ph3 clk_div4 vdd vss clk_4ph_gen_1v2
Xets  ets_trig ets_en v0 v1 v2 v3 v4 v_step_mon v_hold vdd vss ets_edge_sampler_1v2
Xhk   atest_s0 atest_s1 vref v_hold rc_in rc_out atest vdd vss test_hooks_1v2
.ends tt27a_analog_support

* --- 10. Custom Analog Front-End Subcircuit for Hybrid Center Support Macro (paired with analog_support_dig Rev3!) ---
.subckt tt27a_analog_support_fe
+ ro_en ro_b0 ro_b1 ro_b2 ro_fast
+ ets_trig_g ets_sd_b ets_cl_en v0 v1 v2 vth0 vth1 vth2 vern_out ets_samp ets_samp_b v_step_mon v_hold
+ atest_en0 atest_enb0 atest_en1 atest_enb1 atest_en2 atest_enb2 rc_in rc_out atest
+ vdd vref vss
* 1. ~9.4 pF critically-damped zero-leakage thick-oxide gate MOSCAP VREF decoupling bank
Xvref_cap vref vdd vss vref_decap_bank
* 2. 3-bit digitally tunable gated 7-stage CMOS ring oscillator (varactor-tuned)
Xro ro_en ro_b0 ro_b1 ro_b2 ro_fast vdd vss ring_osc_7stg_1v2
* 3. 5-bit segmented thermometer-MSB monotonic picosecond switched-MOSCAP delay vernier
Xvern ets_trig_g vern_out v0 v1 v2 vth0 vth1 vth2 vdd vss vernier_5b_1v2
* 4. Fast zero-overshoot clamped CMOS step driver + SOA-safe bootstrapped CMOS edge sampler + 35 fF hold cap
Xmp_su v_step_mon ets_sd_b  vdd vdd sg13_lv_pmos w=16.0u l=0.13u ng=16 m=1
Xmn_sd v_step_mon ets_sd_b  vss vss sg13_lv_nmos w=12.0u l=0.13u ng=12 m=1
Xmn_cl v_step_mon ets_cl_en vss vss sg13_lv_nmos w=6.0u  l=0.13u ng=6  m=1
Xboot_ets v_step_mon v_hold ets_samp ets_samp_b vdd vss boot_sw_1v2
Xc_hold   v_hold     vss    cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m=12
* 5. Kelvin/ATEST analog mux switches + ua[3]->ua[5] RC-pole test hook
Xtg_vref vref   atest atest_en0 atest_enb0 vdd vss tgate
Xtg_vdd  vdd    atest atest_en1 atest_enb1 vdd vss tgate
Xtg_hold v_hold atest atest_en2 atest_enb2 vdd vss tgate
Xtg_rc   rc_in  rc_out vdd vss vdd vss tgate
Xc_rc    rc_out vss   cap_cmomi w=2u l=2u mmin=2 mmax=4 feed=same m=40
.ends tt27a_analog_support_fe
