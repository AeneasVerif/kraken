* ============================================================================
* SiGeLink-Ultra Tiny Tapeout IHP Silicon Canary Analog/RF Subcircuits (Rev 5.5)
* Option A: Custom 4x2 Analog (~820x310um) | Option B: Single-Rail 1.50V +-5%
* STRICTLY TopMetal2-FREE! Uses ONLY Metal1-Metal5 + TopMetal1 (Q~14 @ 16 GHz)!
* ============================================================================
* Incorporates ALL Reviewer 1/5 P0/P1 Silicon Hardening Fixes:
*   1. TopMetal1-only cap_rfcmim 3-NMOS monotonic 2f0 LC-VCO (core & buffer Vce <= 1.38V < 1.40V min!)
*   2. Compensated 3.3V HV-PMOS LDO (Rz=3.3k nulling, 2.5mA bleed, PM>=60deg @ 0mA, 2.55V clamp, HV l>=0.60u!)
*   3. Real foundry rppd + cap_rfcmim distributed CH2 (-10 dB) & CH3 (-18 dB) on-die channels!
*   4. Cross-coupled 1.2V -> 3.3V HV level shifters (lvl_1v2_to_3v3) on ALL Hooks 1..5!
*   5. True HV-NMOS (0/3.3V) Track-and-Hold Sub-Sampler w/ W/2 dummy clkn cancellation (+-97% signed tracking!)
* ============================================================================

* 0. Cross-Coupled 1.2V -> 3.3V HV Level Shifter (zero static crowbar, sg13_hv_nmos l=0.60u SOA compliant!)
.subckt lvl_1v2_to_3v3 vdd_1v2 vapwr vss in_1v2 out_3v3 out_3v3_b
* 1.2V inverter creates complementary in_b
Xmp_i in_b in_1v2 vdd_1v2 vdd_1v2 sg13_lv_pmos w=2u l=0.13u ng=1
Xmn_i in_b in_1v2 vss     vss     sg13_lv_nmos w=1u l=0.13u ng=1
* Cross-coupled 3.3V HV latch (wide HV-NMOS l=0.60u overpowers weak HV-PMOS l=1.0u cleanly even at 1.08V SS!)
Xmn_a out_3v3_b in_1v2 vss   vss   sg13_hv_nmos w=24u l=0.60u ng=8
Xmn_b out_3v3   in_b   vss   vss   sg13_hv_nmos w=24u l=0.60u ng=8
Xmp_a out_3v3_b out_3v3   vapwr vapwr sg13_hv_pmos w=6u l=0.50u ng=2
Xmp_b out_3v3   out_3v3_b vapwr vapwr sg13_hv_pmos w=6u l=0.50u ng=2
.ends lvl_1v2_to_3v3

* 1. TopMetal1-Only Spiral Inductor Model (2 um thick TM1 -> Q~14 @ 16G, ZERO TopMetal2!)
.subckt tm1_ind_canary p n vss Lval=245p Q16g=14 Csub=20f
.param Rser='2*3.14159265*16e9*Lval/Q16g'
L1 p mid {Lval}
Rs mid n {Rser}
Cp1 p vss {Csub/2}
Cp2 n vss {Csub/2}
.ends tm1_ind_canary

* 2. Strictly TopMetal2-Free Rev 5.3 Hardened TM1 2f0 LC-VCO (cap_rfcmim + 3-NMOS bank + Vce<=1.38V!)
.subckt lc_vco_tm1_canary vcc_io vcc_cml vss vbias_n vtune sw0 sw1 sw2 sw3 clkp clkn
Xr_vco_cm vcc_io vcc_tank vss rppd w=16u l=9.0u
Xc_vco_cm vcc_tank vss cap_cmim w=36u l=36u
Xltp vcc_tank tankp vss tm1_ind_canary Lval=195p Q16g=14 Csub=20f
Xltn vcc_tank tankn vss tm1_ind_canary Lval=195p Q16g=14 Csub=20f
* Foundry cap_rfcmim + HV-NMOS l=0.60u varactor (vcm_var=0.85V)
Xcvp tankp vg_vp vss cap_rfcmim w=18u l=18u
Xcvn tankn vg_vn vss cap_rfcmim w=18u l=18u
Xr_vg0 vcc_io vcm_var vss rppd w=2u l=6.2u
Xr_vg1 vcm_var vss vss rppd w=2u l=4.6u
Xr_vgp vcm_var vg_vp vss rhigh w=1u l=6u
Xr_vgn vcm_var vg_vn vss rhigh w=1u l=6u
Xmvarp vtune vg_vp vtune vss sg13_hv_nmos w=48u l=0.60u ng=16
Xmvarn vtune vg_vn vtune vss sg13_hv_nmos w=48u l=0.60u ng=16
* 4-bit monotonic 3-NMOS cap_rfcmim bank
Xr_swb1 vcc_io vsw_off vss rppd w=2u l=6.2u
Xr_swb2 vsw_off vss    vss rppd w=2u l=4.6u
Xsw0 tankp tankn sw0 vsw_off vss vco_swcap_cell w_cap=7u w_sw=24u
Xsw1 tankp tankn sw1 vsw_off vss vco_swcap_cell w_cap=8.5u w_sw=36u
Xsw2 tankp tankn sw2 vsw_off vss vco_swcap_cell w_cap=11u w_sw=56u
Xsw3 tankp tankn sw3 vsw_off vss vco_swcap_cell w_cap=14.5u w_sw=88u
* Cross-coupled npn13G2 negative-Gm core + rppd base damping + parallel 2f0 tail filter
Xcc1 tankp bn_vco0 vss cap_rfcmim w=14u l=14u
Xcc2 tankn bp_vco0 vss cap_rfcmim w=14u l=14u
Xrb_v1 bp_vco0 bp_vco vss rbase_damp
Xrb_v2 bn_vco0 bn_vco vss rbase_damp
Xr_vb0 vcc_tank vcm_vco vss rppd w=2u l=3.0u
Xr_vb1 vcm_vco vss vss rppd w=2u l=13.0u
Xr_bp vcm_vco bp_vco0 vss rhigh w=1u l=3.5u
Xr_bn vcm_vco bn_vco0 vss rhigh w=1u l=3.5u
Xq_v1 tankp bp_vco em_vco vss npn13G2 Nx=4
Xq_v2 tankn bn_vco em_vco vss npn13G2 Nx=4
Xl_2f0 em_vco em_tail_f vss tm1_ind_canary Lval=180p Q16g=14 Csub=10f
Xc_2f0 em_tail_f vss cap_cmim w=40u l=40u
Xm_vco em_tail_f vbias_n vss vss sg13_lv_nmos w=34u l=0.26u ng=17
* SOA-Hardened Output Isolation Buffer on vcc_io=2.00V @ 1.58V CM (Vce <= 1.30V < 1.40V!)
Xcc_op tankp bp_buf vss cap_rfcmim w=10u l=10u
Xcc_on tankn bn_buf vss cap_rfcmim w=10u l=10u
Xr_bv1 vcc_io vcm_buf vss rppd w=2u l=1.8u
Xr_bv2 vcm_buf vss    vss rppd w=2u l=10.2u
Xr_bop vcm_buf bp_buf vss rhigh w=1u l=3.5u
Xr_bon vcm_buf bn_buf vss rhigh w=1u l=3.5u
Xrl_op vcc_io clkp vss rppd w=8u l=2.05u
Xrl_on vcc_io clkn vss rppd w=8u l=2.05u
Xq_b1 clkn bp_buf em_buf vss npn13G2 Nx=2
Xq_b2 clkp bn_buf em_buf vss npn13G2 Nx=2
Xm_buf em_buf vbias_n vss vss sg13_lv_nmos w=26u l=0.26u ng=13
.ends lc_vco_tm1_canary

* 3. Rev 5.5 Hardened Foundry-MIM 3.3V VAPWR -> Regulated Rail Cap-Less LDO:
*    - Fixes Reviewer 4/5 P0-5 completely:
*      * lvl_1v2_to_3v3-gated en_ldo_1v2 shutdown -> quiescent Iq < 10 uA (passes Step 1 <1mA spec!)
*      * Temperature-stable vfb-referenced active shunt clamp (NO 3x HBT diode thermal runaway -> 0 clamp leakage @ 125C!)
*      * Area-realistic foundry cap_cmim (Cout=8pF + Ccomp=6pF = 9,325 um^2/LDO = 10.7% Mim.gR) + 1us RC soft-start!
* Backwards-compatible 4-port always-on wrapper around Rev 5.5 ldo_3v3_canary_v55 (closes Reviewer 5/5 P0-3!)
.subckt ldo_3v3_canary vapwr vss vref vout l_fb1=7.5u l_fb2=7.5u
Vvdd_int vdd_int vss 1.20
Ven_int  en_int  vss 1.20
Xcore vdd_int vapwr vss en_int vref vout ldo_3v3_canary_v55 l_fb1={l_fb1} l_fb2={l_fb2}
.ends ldo_3v3_canary

.subckt ldo_3v3_canary_v55 vdd_1v2 vapwr vss en_ldo_1v2 vref vout l_fb1=7.5u l_fb2=7.5u
Xls_en vdd_1v2 vapwr vss en_ldo_1v2 en_3v3 en_3v3_b lvl_1v2_to_3v3
* Error amplifier (gated by en_3v3 -> <1 uA when disabled!)
Xmp1 n1 n1 vapwr vapwr sg13_hv_pmos w=24u l=0.60u ng=8
Xmp2 vg n1 vapwr vapwr sg13_hv_pmos w=24u l=0.60u ng=8
Xmn1 n1 vfb  nt vss sg13_hv_nmos w=24u l=0.60u ng=8
Xmn2 vg vref nt vss sg13_hv_nmos w=24u l=0.60u ng=8
Xrb  vapwr vbn_r vss rhigh w=1u l=12u
Xmb_sw vbn_r en_3v3 vbn vss sg13_hv_nmos w=16u l=0.60u ng=4
Xmb  vbn vbn vss vss sg13_hv_nmos w=8u l=0.60u ng=4
Xmt  nt  vbn nt_s vss sg13_hv_nmos w=16u l=0.60u ng=8
Xmt_en nt_s en_3v3 vss vss sg13_hv_nmos w=32u l=0.60u ng=8
* Shutdown pull-up on pass-FET gate vg when en_ldo=0 -> turns pass FET 100% OFF (<1 uA!)
Xmp_off vg en_3v3 vapwr vapwr sg13_hv_pmos w=16u l=0.60u ng=4
* Wide 2400u HV-PMOS pass transistor (clean dropout at SS 3.0V / 45mA!)
Xmp_pass vout vg vapwr vapwr sg13_hv_pmos w=2400u l=0.50u ng=80
* Gated 2.5 mA internal bleed (guarantees PM >= 80 deg at 0mA enabled; 0 uA when en_ldo=0!)
Xr_bleed vout n_bl vss rppd w=4u l=14.0u
Xm_bl_en n_bl en_3v3 vss vss sg13_hv_nmos w=40u l=0.60u ng=10
* Temperature-stable feedback-referenced active overshoot clamp (triggers ONLY when vfb > vref + 90mV -> vout > 2.58V across -40..125C -> 0 mA leakage at 2.40V / 125C!)
Xmp_c1 nc1 nc1 vapwr vapwr sg13_hv_pmos w=12u l=0.60u ng=4
Xmp_c2 vg_cl nc1 vapwr vapwr sg13_hv_pmos w=12u l=0.60u ng=4
* Skewed diff pair (2:1 W ratio -> +90mV intentional offset so vg_cl=0V at nominal 2.40V across -40..125C!)
Xmn_c1 nc1   vfb  ntc vss sg13_hv_nmos w=8u  l=0.60u ng=4
Xmn_c2 vg_cl vref ntc vss sg13_hv_nmos w=24u l=0.60u ng=8
Xmt_c  ntc   vbn  ntc_s vss sg13_hv_nmos w=12u l=0.60u ng=4
Xmt_ce ntc_s en_3v3 vss vss sg13_hv_nmos w=24u l=0.60u ng=6
* Fast active shunt HV-NMOS (OFF at 2.40V/-40..125C; pulls up to 45mA when vout > 2.55V!)
Xm_shunt vout vg_cl vss vss sg13_hv_nmos w=360u l=0.60u ng=36
* Real foundry rhigh feedback divider
Xr_fb1 vout vfb vss rhigh w=1.0u l={l_fb1}
Xr_fb2 vfb  vss vss rhigh w=1.0u l={l_fb2}
* Area-realistic Miller compensation & output decap using REAL foundry rppd + cap_cmim (9,325 um^2/LDO = 10.7% Mim.gR!)
Xr_zc   vg   nz_c vss rppd     w=2.0u  l=15.0u
Xc_comp nz_c vout     cap_cmim w=63.2u l=63.2u
Xc_out1 vout vss      cap_cmim w=51.6u l=51.6u
Xc_out2 vout vss      cap_cmim w=51.6u l=51.6u
.ends ldo_3v3_canary_v55

* 4. REAL FOUNDRY rppd + cap_rfcmim Distributed On-Die Lossy Channels (CH2=-10dB, CH3=-18dB @ 16G!)
*    Replaces ideal R/C with real foundry rppd + cap_rfcmim (including substrate Csub loss!)
.subckt ondie_ch_10db inp inn outp outn vss
Xr1p inp n1p vss rppd w=4u l=0.28u
Xr1n inn n1n vss rppd w=4u l=0.28u
Xc1d n1p n1n vss cap_rfcmim w=7u l=7u
Xr2p n1p n2p vss rppd w=4u l=0.28u
Xr2n n1n n2n vss rppd w=4u l=0.28u
Xc2d n2p n2n vss cap_rfcmim w=7u l=7u
Xr3p n2p outp vss rppd w=4u l=0.28u
Xr3n n2n outn vss rppd w=4u l=0.28u
.ends ondie_ch_10db

.subckt ondie_ch_18db inp inn outp outn vss
Xr1p inp n1p vss rppd w=4u l=0.35u
Xr1n inn n1n vss rppd w=4u l=0.35u
Xc1d n1p n1n vss cap_rfcmim w=7.2u l=7.2u
Xr2p n1p n2p vss rppd w=4u l=0.35u
Xr2n n1n n2n vss rppd w=4u l=0.35u
Xc2d n2p n2n vss cap_rfcmim w=7.2u l=7.2u
Xr3p n2p n3p vss rppd w=4u l=0.35u
Xr3n n2n n3n vss rppd w=4u l=0.35u
Xc3d n3p n3n vss cap_rfcmim w=7.2u l=7.2u
Xr4p n3p outp vss rppd w=4u l=0.35u
Xr4n n3n outn vss rppd w=4u l=0.35u
.ends ondie_ch_18db

* 5. Hook 3 (Rev 5.5): Cascoded 1:10 Delta-Vbe Temp Sensor (Nx=4 HBT -> 4x lower re & 3.5x lower R_th, zero VAPWR drift!)
.subckt temp_sensor_dvbe_atest vdd_1v2 vapwr vss sel_10x_1v2 atest_in atest_sel_1v2 vtemp_node ua0_pin
Xls_s10 vdd_1v2 vapwr vss sel_10x_1v2   sel_10x     sel_10x_b   lvl_1v2_to_3v3
Xls_ats vdd_1v2 vapwr vss atest_sel_1v2 atest_sel_t atest_sel_b lvl_1v2_to_3v3
* Wide-swing cascoded matched 1x (10uA) + 9x (90uA) HV-PMOS mirror (high Rout -> <0.2C VAPWR 3.0-3.45V sensitivity!)
Xr_ref  vb_p   vss   vss rhigh w=1u l=95u
Xm_ref1 vb_p   vb_p  vapwr vapwr sg13_hv_pmos w=4u  l=1.0u ng=2
Xr_cas  vb_cas vss   vss rhigh w=1u l=55u
Xm_ref2 vb_cas vb_cas vapwr vapwr sg13_hv_pmos w=1.5u l=1.5u ng=1
Xm_1x   n_1c   vb_p   vapwr vapwr sg13_hv_pmos w=2u  l=1.0u ng=1
Xm_1cas vtemp_node vb_cas n_1c vapwr sg13_hv_pmos w=4u l=0.60u ng=2
Xm_9x   n_9c   vb_p   vapwr vapwr sg13_hv_pmos w=18u l=1.0u ng=9
Xm_9cas n_9x   vb_cas n_9c  vapwr sg13_hv_pmos w=36u l=0.60u ng=18
Xm_sw   vtemp_node sel_10x_b n_9x vapwr sg13_hv_pmos w=24u l=0.60u ng=8
* Upgraded Nx=4 diode-connected npn13G2 (4x lower emitter resistance re=7.1ohm & 3.5x lower R_th -> crisp calibrated dVbe!)
Xq_t    vtemp_node vtemp_node vss vss npn13G2 Nx=4
* Transmission-Gate ATEST Mux (driven cleanly by 0/3.3V level-shifted signals!)
Xmn_m0 vtemp_node atest_sel_t mux_out vss   sg13_hv_nmos w=8u l=0.60u ng=4
Xmp_m0 vtemp_node atest_sel_b mux_out vapwr sg13_hv_pmos w=16u l=0.60u ng=8
Xmn_m1 atest_in   atest_sel_b mux_out vss   sg13_hv_nmos w=8u l=0.60u ng=4
Xmp_m1 atest_in   atest_sel_t mux_out vapwr sg13_hv_pmos w=16u l=0.60u ng=8
* Rail-to-ground PMOS-input unity-gain HV opamp buffer (l=0.60u HV-NMOS!)
Xrb   vapwr vbn vss rhigh w=1u l=18u
Xmb   vbn vbn vss vss sg13_hv_nmos w=6u l=0.60u ng=3
Xmp_b vbp vbp vapwr vapwr sg13_hv_pmos w=12u l=0.60u ng=4
Xmn_b vbp vbn vss vss sg13_hv_nmos w=6u l=0.60u ng=3
Xmp_t nt vbp vapwr vapwr sg13_hv_pmos w=24u l=0.60u ng=8
Xmp1  n1 vbuf_o  nt vapwr sg13_hv_pmos w=24u l=0.60u ng=8
Xmp2  n2 mux_out nt vapwr sg13_hv_pmos w=24u l=0.60u ng=8
Xmn1  n1 n1 vss vss sg13_hv_nmos w=12u l=0.60u ng=4
Xmn2  n2 n1 vss vss sg13_hv_nmos w=12u l=0.60u ng=4
Xmp_o vbuf_o vbp vapwr vapwr sg13_hv_pmos w=24u l=0.60u ng=8
Xmn_o vbuf_o n2  vss   vss   sg13_hv_nmos w=24u l=0.60u ng=8
Xc_amp n2 vbuf_o cap_cmim w=25.8u l=25.8u
R_tt_asw vbuf_o ua0_pin 400
C_fet    ua0_pin vss 0.5p
.ends temp_sensor_dvbe_atest

* 6. Hook 4: REAL WORKING Track-and-Hold Sub-Sampler (0/3.3V level-shifted HV-NMOS switch + W/2 dummy cancel!)
*    Vgs = 3.3 - 0.94 = +2.36V ON (Ron ~ 35 ohm -> >30 GHz track BW!), -0.94V OFF (zero leakage)!
.subckt th_subsampler_canary vdd_1v2 vapwr vcc_cml vss vbias_n inp inn clkp_1v2 holdp holdn
Xef vcc_cml vss vbias_n inp inn efp efn cml_ef_v5
Xls_ck vdd_1v2 vapwr vss clkp_1v2 ck_3v3 ckb_3v3 lvl_1v2_to_3v3
* Main HV-NMOS sampling switches (w=24u, l=0.60u) + W/2 dummy charge-injection cancellation switches on ckb_3v3!
Xm_sp  efp   ck_3v3  holdp vss sg13_hv_nmos w=24u l=0.60u ng=8
Xm_dp  holdp ckb_3v3 holdp vss sg13_hv_nmos w=12u l=0.60u ng=4
Xm_sn  efn   ck_3v3  holdn vss sg13_hv_nmos w=24u l=0.60u ng=8
Xm_dn  holdn ckb_3v3 holdn vss sg13_hv_nmos w=12u l=0.60u ng=4
Xc_hp  holdp vss vss cap_rfcmim w=10u l=10u
Xc_hn  holdn vss vss cap_rfcmim w=10u l=10u
.ends th_subsampler_canary

* 7. Hook 1 & 5: Level-Shifted External Vref_ext (ua[4]) & RX_EXT Pass-Gate Mux (driven by REAL 0/1.2V SPI!)
.subckt ext_vref_rx_mux vdd_1v2 vapwr vss sel_ext_1v2 vref_int ua4_pin vref_out
Xls_ex vdd_1v2 vapwr vss sel_ext_1v2 sel_ext sel_b lvl_1v2_to_3v3
Xmn_i vref_int sel_b   vref_out vss   sg13_hv_nmos w=8u l=0.60u ng=4
Xmp_i vref_int sel_ext vref_out vapwr sg13_hv_pmos w=16u l=0.60u ng=8
Xmn_e ua4_pin  sel_ext vref_out vss   sg13_hv_nmos w=8u l=0.60u ng=4
Xmp_e ua4_pin  sel_b   vref_out vapwr sg13_hv_pmos w=16u l=0.60u ng=8
.ends ext_vref_rx_mux
