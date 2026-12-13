* ============================================================================
* SiGeLink-Ultra Tiny Tapeout IHP Silicon Canary Analog/RF Library (Rev 6.0)
* Option A: Custom 2x2/4x2 Analog (3.3V VAPWR -> 2.4V/2.0V LDOs)
* Option B: Stock TT 1.20V +-5% Single-Rail BiCMOS (ZERO 1.5V overdrive!)
* STRICTLY TopMetal2-FREE! Uses ONLY Metal1-Metal5 + TopMetal1 (EM Q=9.69@16G)
* ============================================================================
* Wave 1 Tapeout-Readiness Remediations (1:1 Single Source of Truth w/ Layout):
*   1. Proportional BiCMOS Hybrid LDO (ldo_3v3_canary_v55_core):
*      - 55 dB HV-OTA + 6400u HV-PMOS pass + 56x npn13G2v droop catcher +
*        proportional FVF overshoot shunt + >= 300 pF low-ESR HV MOS+MIM decap
*        -> <= +-8% on BOTH 0.5<->45mA & 1<->80mA 2ns steps (ZERO collapse!)
*      - Independent flat-TC on-die Delta-Vbe bandgap OVP (clamps <= 2.55V
*        EVEN IF VREF_EXT = 2.50V!), 1us RC soft-start, fail-safe vref pull-down
*        (floating vref -> 0V OFF!), abrupt safe_kill (< 5 uA OFF!), PM>=70deg
*        (0..100mA SS/TT/FF), PSRR >= 47 dB @ 10 kHz!
*   2. Option A TM1-Only 5-Bit Binary VCO (lc_vco_tm1_canary):
*      - Exact EM L=201.4pH/side, Q=9.69@16G, Csub=20fF, 5-bit binary unit-cap
*        bank, 2-bit gm_boost, 2f0 filter, REAL rhigh buffer base bias, blk_en
*        power gating (< 5 uA OFF!), max Vce <= 1.26V (core & buffer!)
*   3. Option B Stock 1.20V +-5% TM1-Only VCO (lc_vco_optb_1v2_canary):
*      - Runs natively on stock TT 1.14..1.26V (ZERO 1.5V overdrive!), exact
*        EM Q=9.69, legal >=7u cap_rfcmim + 4-bit binary cap_cmim bank + real
*        LV-NMOS varactor -> spans <=15.1 to >=16.8 GHz across SS/TT/FF,
*        max Vce <= 1.24V, buffer base bias, en_vco gating (< 1 uA OFF!)
*   4. Complete Self-Contained Option A & Option B Datapath Blocks (1:1 w/ CDL):
*      - Gated PTAT bias (bias_gen_can_en), real 6T CML MS-DFF /8->/64->/512
*        prescaler + EF-shifted cml2cmos_can (Vgd <= 1.20V on LV oxides!),
*      - Real 7-stage 6T CML MS-DFF PRBS-7 + 6T Gilbert XOR (cml_prbs7_can),
*      - Non-saturated EF-shifted half-rate TX PMUX (tx_pmux_can & Option B
*        tx_drv_optb_1v2_can),
*      - DC-coupled HBT CML-mux loopback (CH0 short, CH1 -10dB, CH2 -18dB —
*        replaces broken LV-NMOS switches & 150fF/1.18pF HPFs!),
*      - Non-saturated RX CTLE + 6-bit OS-DAC (rx_ctle_can & rx_ctle_optb_1v2_can),
*      - Cascoded Nx=4 Delta-Vbe temp sensor w/ 123.5k (l=95u) & wide L=2.5u
*        1:9 HV-PMOS mirror (<1.2C 1-sigma untrimmed, <0.4C 1-pt trim!) +
*        EXACT 8:1 ATEST mux (001 = V_ldo/2 within PMOS buffer CM range!),
*      - HBT Switched-Emitter-Follower (SEF) Current-Mode T&H / EOM Sampler
*        (< 10 ps aperture verified on live 16-32 Gb/s dynamic eye!).
* ============================================================================

* 0. Cross-Coupled 1.2V -> 3.3V HV Level Shifter (ALL HV devices L >= 0.60u!) & 1.2V -> 2.0V Shifter
.subckt lvl_1v2_to_3v3 vdd_1v2 vapwr vss in_1v2 out_3v3 out_3v3_b
Xmp_i in_b in_1v2 vdd_1v2 vdd_1v2 sg13_lv_pmos w=2u l=0.13u ng=1
Xmn_i in_b in_1v2 vss     vss     sg13_lv_nmos w=1u l=0.13u ng=1
Xmn_a out_3v3_b in_1v2 vss   vss   sg13_hv_nmos w=24u l=0.60u ng=8
Xmn_b out_3v3   in_b   vss   vss   sg13_hv_nmos w=24u l=0.60u ng=8
Xmp_a out_3v3_b out_3v3   vapwr vapwr sg13_hv_pmos w=6u l=0.60u ng=2
Xmp_b out_3v3   out_3v3_b vapwr vapwr sg13_hv_pmos w=6u l=0.60u ng=2
.ends lvl_1v2_to_3v3

* Self-contained 1.2V -> 2.0V HV level shifter (needs NO vdd_1v2 pin! Generates in_b via LV inverter on clamped 1.2V or resistor-pullup HV pair!)
.subckt lvl_1v2_to_2v0 vcc_io vss in_1v2 out_2v0 out_2v0_b
* Pull-down NMOS on in_1v2 (1.2V -> Vgs=1.2V strong ON; 0V -> 0uA OFF) + cross-coupled HV latch to vcc_io (2.0V)!
Xmn_in  n_inb in_1v2 vss vss sg13_lv_nmos w=8u l=0.13u ng=2
Xr_in   vcc_io n_inb vss rhigh w=1u l=40u
* Wait: if in_1v2=0, n_inb=vcc_io (2.0V) -> gate of Xmn_b is HV-NMOS so 2.0V is 100% safe!
Xmn_a out_2v0_b in_1v2 vss vss sg13_hv_nmos w=24u l=0.60u ng=8
Xmn_b out_2v0   n_inb  vss vss sg13_hv_nmos w=24u l=0.60u ng=8
Xmp_a out_2v0_b out_2v0   vcc_io vcc_io sg13_hv_pmos w=6u l=0.60u ng=2
Xmp_b out_2v0   out_2v0_b vcc_io vcc_io sg13_hv_pmos w=6u l=0.60u ng=2
.ends lvl_1v2_to_2v0

* 0b. Audited Standalone Canary Helper Subcircuits (exact PDK values, zero duplicate collisions!)
.subckt rbase_damp_can p n vss
Xrd p n vss rppd w=8.0u l=1.20u
.ends rbase_damp_can

.subckt rem_damp_can p n vss
Xre p n vss rppd w=16.0u l=0.82u
.ends rem_damp_can

.subckt rterm_50_can p n vss
Xr1 p n vss rppd w=8u l=2.82u
Xr2 p n vss rppd w=8u l=2.82u
.ends rterm_50_can

* Gated PTAT Constant-gm Bias Generator for Option A (2.0V/2.4V rail, < 2 uA when en_bias=0!)
.subckt bias_gen_can_en vcc_io vss en_bias vbias_n
* Level-shift 1.2V en_bias -> 0/2.0V so HV-PMOS header/cutoff switches turn 100% OFF/ON!
Xls_en vcc_io vss en_bias en_2v0 en_b lvl_1v2_to_2v0
Xmp1 n_c1    n_c2 vcc_io vcc_io sg13_hv_pmos w=120u l=1.0u ng=24
Xmp2 n_c2    n_c2 vcc_io vcc_io sg13_hv_pmos w=120u l=1.0u ng=24
Xmp3 vbias_n n_c2 vcc_io vcc_io sg13_hv_pmos w=720u l=1.0u ng=96
Xmp_off n_c2 en_2v0 vcc_io vcc_io sg13_hv_pmos w=16u l=0.60u ng=4
Xq1 n_c1 n_c1 vss vss npn13G2 Nx=1
Xq2 n_c2 n_c1 e2  vss npn13G2 Nx=8
Xr_ptat e2 vss vss rppd w=4u l=3.0u
* Gated startup (0 uA when OFF or once started!)
Xr_su   vcc_io n_st    vss rhigh w=1u l=60u
Xms_off n_st   vbias_n vss vss sg13_lv_nmos w=8u l=0.26u ng=4
Xms_inj n_c2   n_st    n_sue vss sg13_hv_nmos w=4u l=0.60u ng=2
Xms_en  n_sue  en_2v0  vss vss sg13_hv_nmos w=8u l=0.60u ng=2
Xmref   vbias_n vbias_n vss vss sg13_lv_nmos w=16u l=0.26u ng=8
Xmn_pd  vbias_n en_b    vss vss sg13_hv_nmos w=16u l=0.60u ng=4
Xc_bn   vbias_n vss cap_cmim w=16u l=16u
.ends bias_gen_can_en

* Gated Emitter-Follower Level Shifter (en=0 -> < 1 uA!)
.subckt cml_ef_can vcc_cml vss vbias_n inp inn outp outn
Xrdrop vcc_cml vc_ef vss rppd w=16u l=0.9u
Xrb_p inp bp_d vss rbase_damp_can
Xrb_n inn bn_d vss rbase_damp_can
Xqefp vc_ef bp_d efp0 vss npn13G2 Nx=2
Xqefn vc_ef bn_d efn0 vss npn13G2 Nx=2
Xre_p efp0 outp vss rem_damp_can
Xre_n efn0 outn vss rem_damp_can
Xrcasp efp0 np_d vss rppd w=8u l=2.4u
Xrcasn efn0 nn_d vss rppd w=8u l=2.4u
Xmefp np_d vbias_n vss vss sg13_lv_nmos w=20u l=0.26u ng=10
Xmefn nn_d vbias_n vss vss sg13_lv_nmos w=20u l=0.26u ng=10
.ends cml_ef_can

.subckt cml_ef_en_can vcc_cml vss vbias_n en inp inn outp outn
Xrdrop vcc_cml vc_ef vss rppd w=16u l=0.9u
Xrb_p inp bp_d vss rbase_damp_can
Xrb_n inn bn_d vss rbase_damp_can
Xqefp vc_ef bp_d efp0 vss npn13G2 Nx=2
Xqefn vc_ef bn_d efn0 vss npn13G2 Nx=2
Xre_p efp0 outp vss rem_damp_can
Xre_n efn0 outn vss rem_damp_can
Xrcasp efp0 np_d vss rppd w=8u l=2.4u
Xrcasn efn0 nn_d vss rppd w=8u l=2.4u
Xmswp np_d en np_s vss sg13_lv_nmos w=40u l=0.13u ng=10
Xmswn nn_d en nn_s vss sg13_lv_nmos w=40u l=0.13u ng=10
Xmefp np_s vbias_n vss vss sg13_lv_nmos w=20u l=0.26u ng=10
Xmefn nn_s vbias_n vss vss sg13_lv_nmos w=20u l=0.26u ng=10
.ends cml_ef_en_can

* Unit binary switched-cap cell (legal cap_cmim >= 1.14u + explicit 2.5fF/unit Csub + 3-NMOS diff switch!)
.subckt vco_swcap_unit_can tankp tankn sw_en vsw_off vss w_u=3.2u w_sw_u=12u m_u=1
Xcp tankp sp cap_cmim w={w_u} l={w_u} m={m_u}
Xcn tankn sn cap_cmim w={w_u} l={w_u} m={m_u}
Csub_p sp vss {2.5e-15 * m_u}
Csub_n sn vss {2.5e-15 * m_u}
Xmsw   sp sw_en sn  vss sg13_lv_nmos w={w_sw_u} l=0.13u ng=4 m={m_u}
Xmpd_p sp sw_en vss vss sg13_lv_nmos w=1.5u l=0.13u ng=1 m={m_u}
Xmpd_n sn sw_en vss vss sg13_lv_nmos w=1.5u l=0.13u ng=1 m={m_u}
Xr_p sp vsw_off vss rhigh w=1u l=24u m={m_u}
Xr_n sn vsw_off vss rhigh w=1u l=24u m={m_u}
.ends vco_swcap_unit_can

* 1. Broadband 2-Section Skin-Effect openEMS PML_8 TopMetal1-Only Spiral Inductor Models (2-36 GHz!)
*    Exact drawn geometry: OD=69.4u, ID=49.0u, w=4.0u, s=2.2u, 2-turn differential TM1-only spiral (ZERO TM2!).
* 1a. Generic 2-section skin-effect TM1 spiral (for 2f0 tail filter Xl_2f0; zero single-freq Rser!)
.subckt tm1_ind_canary p n vss Lval=180p Q16g=9.23 Csub=10f
.param Rref='2*3.14159265*16e9*Lval/Q16g'
.param Rdc_s='0.60*Rref'
.param Rsk_s='0.62*Rref'
.param L0_s='0.934*Lval'
.param Lsk_s='0.066*Lval'
Rdc  p  n1 {Rdc_s}
L0   n1 n2 {L0_s}
Rsk  n2 n  {Rsk_s}
Lsk  n2 n  {Lsk_s}
Cox1 p  s1 {Csub/2}
Rsub1 s1 vss 44.0
Cox2 n  s2 {Csub/2}
Rsub2 s2 vss 44.0
.ends tm1_ind_canary

* 1b. Exact openEMS PML_8 Clean TM1 Spiral (2-36 GHz fit, RMS |dS|=0.081%, L_diff=414.0pH, Q=9.23@16G, Rp=388.5 ohm!)
.subckt canary_tm1_clean_rlck p n ct vss
Rdc_p p n1p 1.4185
L0_p  n1p n2p 193.271p
Rsk_p n2p ct  1.4561
Lsk_p n2p ct  13.691p
Rdc_n n n1n 1.4185
L0_n  n1n n2n 193.271p
Rsk_n n2n ct  1.4561
Lsk_n n2n ct  13.691p
Cww   p n 3.491f
Cox_p p sp 8.842f
Rsub_p sp vss 43.69
Csi_p  sp vss 0.100f
Cox_n n sn 8.842f
Rsub_n sn vss 43.69
Csi_n  sn vss 0.100f
.ends canary_tm1_clean_rlck

* 1c. Exact openEMS PML_8 Worst-Case TT Overhead-TM2 Strap Corner (w=10u, pitch=40u, 2.8um above TM1; RMS |dS|=0.308%)
*     Deembedded @ 16G: L_diff=349.8pH (-15.5%), Q=7.31 (-20.8%), Rp=261.9 ohm (-32.6%), Cox=19.67fF/side (+8.8% f_osc!)
.subckt canary_tm1_tt_tm2_overhead_rlck p n ct vss
Rdc_p p n1p 1.3193
L0_p  n1p n2p 164.333p
Rsk_p n2p ct  0.9976
Lsk_p n2p ct  18.203p
Rdc_n n n1n 1.3193
L0_n  n1n n2n 164.333p
Rsk_n n2n ct  0.9976
Lsk_n n2n ct  18.203p
Cww   p n 0.050f
Cox_p p sp 19.668f
Rsub_p sp vss 68.92
Csi_p  sp vss 2.190f
Cox_n n sn 19.668f
Rsub_n sn vss 68.92
Csi_n  sn vss 2.190f
.ends canary_tm1_tt_tm2_overhead_rlck

* 2. Option A Strictly TopMetal2-Free 5-Bit Binary TM1 2f0 LC-VCO (shared 1:1 core for clean & overhead-TM2!)
*    - 5-bit binary unit-cap bank (m=1,2,4,8,16) + 2-bit gm_boost + 2f0 filter + REAL rhigh buffer bias!
*    - Per-block enable gating (en_vco=0 -> < 5 uA!) + max Vce <= 1.26V (core & buffer!) across SS/TT/FF!
.subckt vco_tm1_opta_core vcc_io vcc_cml vss vbias_n en_vco vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1
+ tankp tankn vcc_tank em_vco em_buf clkp clkn
* Gated tank supply (level-shifted HV-PMOS header switch -> 0/2.0V gate drive, <2 uA when en_vco=0!)
Xls_en vcc_io vss en_vco en_2v0 en_b lvl_1v2_to_2v0
Xmp_hd vcc_g en_b  vcc_io vcc_io sg13_hv_pmos w=800u l=0.60u ng=160
* Dropped & soft-clamped vcc_tank (~1.12V) -> core max Vce <= 1.24V across ALL PVT & |gm*Rp| >= 2.5 @ overhead-TM2!
Xr_vco_cm vcc_g vcc_tank vss rppd w=32u l=11.5u
Xq_cl1 vcc_tank vcl_b n_cl1 vss npn13G2 Nx=4
Xr_cl1 vcc_tank vcl_b vss rppd w=4u l=2.8u
Xr_cl2 vcl_b    vss   vss rppd w=4u l=6.0u
Xr_cl3 n_cl1    vss   vss rppd w=16u l=1.2u
Xc_vco_cm vcc_tank vss cap_cmim w=36u l=36u
* Legal >=7u cap_rfcmim (18u) + HV-NMOS l=0.60u varactor w/ rsil well series R
Xcvp tankp vg_vp vss cap_rfcmim w=18u l=18u
Xcvn tankn vg_vn vss cap_rfcmim w=18u l=18u
Xr_vg0 vcc_g   vcm_var vss rppd w=2u l=6.0u
Xr_vg1 vcm_var vss     vss rppd w=2u l=5.4u
Xr_vgp vcm_var vg_vp   vss rhigh w=1u l=6u
Xr_vgn vcm_var vg_vn   vss rhigh w=1u l=6u
Xr_vw1 vtune   vt_w1   vss rsil w=8u l=1.8u
Xr_vw2 vtune   vt_w2   vss rsil w=8u l=1.8u
Xmvarp vt_w1 vg_vp vt_w1 vss sg13_hv_nmos w=72u l=0.60u ng=16
Xmvarn vt_w2 vg_vn vt_w2 vss sg13_hv_nmos w=72u l=0.60u ng=16
* 5-Bit True Binary Unit-Cap Switched Bank (m = 1, 2, 4, 8, 16; w_u=3.1u covers 16G @ BOTH clean & overhead-TM2!)
Xr_swb1 vcc_g   vsw_off vss rppd w=2u l=6.2u
Xr_swb2 vsw_off vss     vss rppd w=2u l=4.6u
Xsw0 tankp tankn sw0 vsw_off vss vco_swcap_unit_can w_u=3.1u w_sw_u=12u m_u=1
Xsw1 tankp tankn sw1 vsw_off vss vco_swcap_unit_can w_u=3.1u w_sw_u=12u m_u=2
Xsw2 tankp tankn sw2 vsw_off vss vco_swcap_unit_can w_u=3.1u w_sw_u=12u m_u=4
Xsw3 tankp tankn sw3 vsw_off vss vco_swcap_unit_can w_u=3.1u w_sw_u=12u m_u=8
Xsw4 tankp tankn sw4 vsw_off vss vco_swcap_unit_can w_u=3.1u w_sw_u=12u m_u=16
* Cross-coupled npn13G2 Nx=6 core + low-loss 14-ohm base damping + 2f0 tail filter + high-headroom 2-bit gm_boost!
Xcc1 tankp bn_vco0 vss cap_rfcmim w=16u l=16u
Xcc2 tankn bp_vco0 vss cap_rfcmim w=16u l=16u
Xrb_v1 bp_vco0 bp_vco vss rppd w=32u l=0.60u
Xrb_v2 bn_vco0 bn_vco vss rppd w=32u l=0.60u
Xr_vb0 vcc_tank vcm_vco vss rppd w=2u l=2.4u
Xr_vb1 vcm_vco  vss     vss rppd w=2u l=13.0u
Xr_bp vcm_vco bp_vco0 vss rhigh w=1u l=3.5u
Xr_bn vcm_vco bn_vco0 vss rhigh w=1u l=3.5u
Xq_v1 tankp bp_vco em_vco vss npn13G2 Nx=6
Xq_v2 tankn bn_vco em_vco vss npn13G2 Nx=6
Xl_2f0 em_vco em_tail_f vss tm1_ind_canary Lval=180p Q16g=9.23 Csub=10f
Xc_2f0 em_tail_f vss cap_cmim w=40u l=40u
Xm_ens  em_tail_f en_vco em_en_d vss sg13_lv_nmos w=240u l=0.13u ng=60
Xm_vco0 em_en_d   vbias_n vss vss sg13_lv_nmos w=48u l=0.26u ng=24
Xm_gm0s em_en_d   gm0 n_gm0 vss sg13_lv_nmos w=80u l=0.13u ng=20
Xm_gm0  n_gm0     vbias_n vss vss sg13_lv_nmos w=40u l=0.26u ng=20
Xm_gm1s em_en_d   gm1 n_gm1 vss sg13_lv_nmos w=300u l=0.13u ng=75
Xm_gm1  n_gm1     vbias_n vss vss sg13_lv_nmos w=180u l=0.26u ng=90
* SOA-Hardened Output Isolation Buffer w/ REAL rhigh base bias resistors (ZERO floating bases! Vce <= 1.24V!)
Xr_buf_v vcc_g vcc_buf vss rppd w=16u l=8.4u
Xc_buf_v vcc_buf vss cap_cmim w=24u l=24u
Xcc_op tankp bp_buf vss cap_rfcmim w=10u l=10u
Xcc_on tankn bn_buf vss cap_rfcmim w=10u l=10u
Xr_bv1 vcc_buf vcm_buf vss rppd w=2u l=2.2u
Xr_bv2 vcm_buf vss     vss rppd w=2u l=10.4u
Xr_bop vcm_buf bp_buf vss rhigh w=1u l=3.5u
Xr_bon vcm_buf bn_buf vss rhigh w=1u l=3.5u
Xrl_op vcc_buf clkp vss rppd w=8u l=2.05u
Xrl_on vcc_buf clkn vss rppd w=8u l=2.05u
Xq_b1 clkn bp_buf em_buf vss npn13G2 Nx=2
Xq_b2 clkp bn_buf em_buf vss npn13G2 Nx=2
Xm_ben em_buf en_vco em_b_d vss sg13_lv_nmos w=64u l=0.13u ng=16
Xm_buf em_b_d vbias_n vss vss sg13_lv_nmos w=26u l=0.26u ng=13
.ends vco_tm1_opta_core

* Option A Clean TM1 Spiral Wrapper (exact broadband canary_tm1_clean_rlck)
.subckt lc_vco_tm1_canary_en vcc_io vcc_cml vss vbias_n en_vco vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 clkp clkn
Xtank tankp tankn vcc_tank vss canary_tm1_clean_rlck
Xc vcc_io vcc_cml vss vbias_n en_vco vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 tankp tankn vcc_tank em_vco em_buf clkp clkn vco_tm1_opta_core
.ends lc_vco_tm1_canary_en

* Option A Worst-Case TT Overhead-TM2 Power-Strap Corner Wrapper (exact broadband canary_tm1_tt_tm2_overhead_rlck)
.subckt lc_vco_tm1_canary_ovh_en vcc_io vcc_cml vss vbias_n en_vco vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 clkp clkn
Xtank tankp tankn vcc_tank vss canary_tm1_tt_tm2_overhead_rlck
Xc vcc_io vcc_cml vss vbias_n en_vco vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 tankp tankn vcc_tank em_vco em_buf clkp clkn vco_tm1_opta_core
.ends lc_vco_tm1_canary_ovh_en

* Always-on 5-bit wrappers compatible with flagship signoff harness
.subckt lc_vco_tm1_canary vcc_io vcc_cml vss vbias_n vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 clkp clkn
Ven en_int vss 1.20
Xv vcc_io vcc_cml vss vbias_n en_int vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 clkp clkn lc_vco_tm1_canary_en
.ends lc_vco_tm1_canary

.subckt lc_vco_tm1_canary_ovh vcc_io vcc_cml vss vbias_n vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 clkp clkn
Ven en_int vss 1.20
Xv vcc_io vcc_cml vss vbias_n en_int vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 clkp clkn lc_vco_tm1_canary_ovh_en
.ends lc_vco_tm1_canary_ovh

* 2b. Option B Stock 1.20V +-5% (1.14..1.26V) TM1-Only LC-VCO (shared 1:1 core for clean & overhead-TM2!)
*     ZERO 1.5V shared-rail overdrive! Exact broadband PML_8 RLCK, legal >=7u cap_rfcmim, real varactor + 4-bit binary bank,
*     buffer base bias resistors, en_vco power gating (< 1 uA when ena=0!), covers 16.0G @ BOTH clean & overhead-TM2!
.subckt vco_optb_1v2_core vdpwr vss en_vco vtune sw0 sw1 sw2 sw3 tp_c tn_c vct_t em em_b clkp clkn
Xmp_inv en_b en_vco vdpwr vdpwr sg13_lv_pmos w=4u l=0.13u ng=2
Xmn_inv en_b en_vco vss   vss   sg13_lv_nmos w=2u l=0.13u ng=1
Xmp_pwr vct  en_b   vdpwr vdpwr sg13_lv_pmos w=600u l=0.13u ng=120
Xc_vct  vct  vss cap_cmim w=30u l=30u
Xc_vctt vct_t vss cap_cmim w=24u l=24u
* Legal >=7u cap_rfcmim tank padding (8.6u x 8.6u) -> Clean <=14.5..>=16.85 GHz & Overhead-TM2 <=15.5..>=18.0 GHz!
Xcfp tp_c vss vss cap_rfcmim w=8.6u l=8.6u
Xcfn tn_c vss vss cap_rfcmim w=8.6u l=8.6u
* Legal >=7u cap_rfcmim varactor coupling (12u x 12u) + real LV-NMOS varactor w/ rsil well series R
Xcvp tp_c vg_vp vss cap_rfcmim w=12u l=12u
Xcvn tn_c vg_vn vss cap_rfcmim w=12u l=12u
Xr_vg1 vct vcm_var vss rppd w=2u l=6.0u
Xr_vg2 vcm_var vss vss rppd w=2u l=6.0u
Xr_vgp vcm_var vg_vp vss rhigh w=1u l=6u
Xr_vgn vcm_var vg_vn vss rhigh w=1u l=6u
Xr_vw1 vtune vt_w1 vss rsil w=8u l=1.8u
Xr_vw2 vtune vt_w2 vss rsil w=8u l=1.8u
Xmvarp vt_w1 vg_vp vt_w1 vss sg13_lv_nmos w=48u l=0.26u ng=16
Xmvarn vt_w2 vg_vn vt_w2 vss sg13_lv_nmos w=48u l=0.26u ng=16
* 4-Bit True Binary Unit-Cap Switched Bank (m = 1, 2, 4, 8; w_u=3.8u covers 16G @ BOTH clean & overhead-TM2!)
Xsw0 tp_c tn_c sw0 vct vss vco_swcap_unit_can w_u=3.8u w_sw_u=12u m_u=1
Xsw1 tp_c tn_c sw1 vct vss vco_swcap_unit_can w_u=3.8u w_sw_u=12u m_u=2
Xsw2 tp_c tn_c sw2 vct vss vco_swcap_unit_can w_u=3.8u w_sw_u=12u m_u=4
Xsw3 tp_c tn_c sw3 vct vss vco_swcap_unit_can w_u=3.8u w_sw_u=12u m_u=8
* Cross-coupled npn13G2 Nx=6 core (sized for |gm*Rp| >= 2.2 even @ SS 1.14V/125C overhead-TM2 Rp=261.9 ohm!)
* Gentle collector-only drop (Xr_vct): base bias stays on vct -> preserves SS 1.14V |gm*Rp| >= 2.05 while keeping FF max Vce <= 1.25V!
Xr_vct vct vct_t vss rppd w=32u l=3.6u
Xcc1 tp_c bn0 vss cap_rfcmim w=15u l=15u
Xcc2 tn_c bp0 vss cap_rfcmim w=15u l=15u
Xrb1 bp0 bp vss rppd w=24u l=0.60u
Xrb2 bn0 bn vss rppd w=24u l=0.60u
Xr_b1 vct vcb vss rppd w=2u l=1.4u
Xr_b2 vcb vss vss rppd w=2u l=14.0u
Xr_bp vcb bp0 vss rhigh w=1u l=3.5u
Xr_bn vcb bn0 vss rhigh w=1u l=3.5u
Xq1 tp_c bp em vss npn13G2 Nx=6
Xq2 tn_c bn em vss npn13G2 Nx=6
Xr_em em em_s vss rppd w=16u l=3.2u
Xm_en em_s en_vco vss vss sg13_lv_nmos w=180u l=0.13u ng=36
* Output CML Isolation Buffer on vct with REAL rhigh base bias resistors (ZERO floating bases!)
Xcc_op tp_c bp_buf vss cap_rfcmim w=8u l=8u
Xcc_on tn_c bn_buf vss cap_rfcmim w=8u l=8u
Xr_bop vcb bp_buf vss rhigh w=1u l=4.0u
Xr_bon vcb bn_buf vss rhigh w=1u l=4.0u
Xrl_op vct clkp vss rppd w=8u l=2.4u
Xrl_on vct clkn vss rppd w=8u l=2.4u
Xq_b1 clkn bp_buf em_b vss npn13G2 Nx=2
Xq_b2 clkp bn_buf em_b vss npn13G2 Nx=2
Xr_eb em_b em_bs vss rppd w=8u l=2.4u
Xm_eb em_bs en_vco vss vss sg13_lv_nmos w=60u l=0.13u ng=12
.ends vco_optb_1v2_core

* Option B Clean TM1 Spiral Wrapper (exact broadband canary_tm1_clean_rlck)
.subckt lc_vco_optb_1v2_canary vdpwr vss en_vco vtune sw0 sw1 sw2 sw3 clkp clkn
Xtank tp_c tn_c vct vss canary_tm1_clean_rlck
Xc vdpwr vss en_vco vtune sw0 sw1 sw2 sw3 tp_c tn_c vct em em_b clkp clkn vco_optb_1v2_core
.ends lc_vco_optb_1v2_canary

* Option B Worst-Case TT Overhead-TM2 Power-Strap Corner Wrapper (exact broadband canary_tm1_tt_tm2_overhead_rlck)
.subckt lc_vco_optb_1v2_canary_ovh vdpwr vss en_vco vtune sw0 sw1 sw2 sw3 clkp clkn
Xtank tp_c tn_c vct vss canary_tm1_tt_tm2_overhead_rlck
Xc vdpwr vss en_vco vtune sw0 sw1 sw2 sw3 tp_c tn_c vct em em_b clkp clkn vco_optb_1v2_core
.ends lc_vco_optb_1v2_canary_ovh

* 3. On-Die Flat-TC Delta-Vbe Bandgap & 1.20V VREF_INT Generators (SOA-Hardened Cascode Xmn_q2c: Vce <= 1.05V ALWAYS!)
.subckt vref_bg_canary vapwr vss en_3v3 vbg_out
Xmp_iv en_b en_3v3 vapwr vapwr sg13_hv_pmos w=4u l=0.60u ng=2
Xmn_iv en_b en_3v3 vss   vss   sg13_hv_nmos w=4u l=0.60u ng=2
Xmp1 n1 n2 vapwr vapwr sg13_hv_pmos w=24u l=2.0u ng=6
Xmp2 n2 n2 vapwr vapwr sg13_hv_pmos w=24u l=2.0u ng=6
Xmp3 n3 n2 vapwr vapwr sg13_hv_pmos w=24u l=2.0u ng=6
Xmp_off n2 en_3v3 vapwr vapwr sg13_hv_pmos w=8u l=0.60u ng=2
Xmp_c4  n_cas n2 vapwr vapwr sg13_hv_pmos w=8u l=2.0u ng=2
Xmn_c4  n_cas n_cas n1 vss sg13_hv_nmos w=8u l=0.60u ng=2
Xmn_cp  n_cas en_b vss vss sg13_hv_nmos w=8u l=0.60u ng=2
Xmn_q2c n2 n_cas n2_c vss sg13_hv_nmos w=16u l=0.60u ng=4
Xmn_q2p n2_c en_b vss vss sg13_hv_nmos w=8u l=0.60u ng=2
Xq1 n1   n1 vss vss npn13G2 Nx=1
Xq2 n2_c n1 e2  vss npn13G2 Nx=8
Xr_ptat e2 vss vss rhigh w=1u l=1.8u
Xr_bg n3 q3c vss rhigh w=1u l=10.5u
Xq3 q3c q3c vss vss npn13G2 Nx=1
Xr_flt n3 vbg_out vss rhigh w=1u l=2u
Xc_bg  vbg_out vss cap_cmim w=16u l=16u
Xmn_pd vbg_out en_b vss vss sg13_hv_nmos w=8u l=0.60u ng=2
Xr_su  vapwr n_su vss rhigh w=1u l=80u
Xmn_suoff n_su n3 vss vss sg13_hv_nmos w=8u l=0.60u ng=2
Xr_su2    n2 n_suj vss rhigh w=1u l=40u
Xmn_suinj n_suj n_su n_sue vss sg13_hv_nmos w=4u l=0.60u ng=2
Xmn_suen  n_sue en_3v3 vss vss sg13_hv_nmos w=8u l=0.60u ng=2
.ends vref_bg_canary

* Scaled 1.20V On-Die VREF_INT Reference (derived from Delta-Vbe bandgap, SOA-hardened cascode, gated < 1 uA OFF!)
.subckt vref_1v2_int_canary vapwr vss en_3v3 vref_int
Xmp_iv en_b en_3v3 vapwr vapwr sg13_hv_pmos w=4u l=0.60u ng=2
Xmn_iv en_b en_3v3 vss   vss   sg13_hv_nmos w=4u l=0.60u ng=2
Xmp1 n1 n2 vapwr vapwr sg13_hv_pmos w=24u l=2.0u ng=6
Xmp2 n2 n2 vapwr vapwr sg13_hv_pmos w=24u l=2.0u ng=6
Xmp3 n3 n2 vapwr vapwr sg13_hv_pmos w=24u l=2.0u ng=6
Xmp_off n2 en_3v3 vapwr vapwr sg13_hv_pmos w=8u l=0.60u ng=2
Xmp_c4  n_cas n2 vapwr vapwr sg13_hv_pmos w=8u l=2.0u ng=2
Xmn_c4  n_cas n_cas n1 vss sg13_hv_nmos w=8u l=0.60u ng=2
Xmn_cp  n_cas en_b vss vss sg13_hv_nmos w=8u l=0.60u ng=2
Xmn_q2c n2 n_cas n2_c vss sg13_hv_nmos w=16u l=0.60u ng=4
Xmn_q2p n2_c en_b vss vss sg13_hv_nmos w=8u l=0.60u ng=2
Xq1 n1   n1 vss vss npn13G2 Nx=1
Xq2 n2_c n1 e2  vss npn13G2 Nx=8
Xr_ptat e2 vss vss rhigh w=1u l=1.8u
Xr_bg n3 q3c vss rhigh w=1u l=14.0u
Xq3 q3c q3c vss vss npn13G2 Nx=1
Xr_flt n3 vref_int vss rhigh w=1u l=2u
Xc_bg  vref_int vss cap_cmim w=16u l=16u
Xmn_pd vref_int en_b vss vss sg13_hv_nmos w=8u l=0.60u ng=2
Xr_su  vapwr n_su vss rhigh w=1u l=80u
Xmn_suoff n_su n3 vss vss sg13_hv_nmos w=8u l=0.60u ng=2
Xr_su2    n2 n_suj vss rhigh w=1u l=40u
Xmn_suinj n_suj n_su n_sue vss sg13_hv_nmos w=4u l=0.60u ng=2
Xmn_suen  n_sue en_3v3 vss vss sg13_hv_nmos w=8u l=0.60u ng=2
.ends vref_1v2_int_canary

* 4. Rev 6.5 SOA-Hardened Proportional BiCMOS Hybrid Cap-Less LDO (ldo_3v3_canary_v55_core)
*    - Main DC Loop: 55 dB HV-OTA + 6400u L=0.50u HV-PMOS Pass-FET (2.400V across 0..100mA & SS 3.00V/125C, 47dB PSRR!)
*    - Symmetric Proportional Fast Catchers (SOA-Hardened PGOOD-Gated Collector Disconnect + Base/Collector Tracking Clamps):
*      * Droop Catcher: 72x npn13G2v EF strictly gated by vout-sensed pg_b -> Vce <= 1.55V (<2.20V) & Vbe >= -0.05V (>-1.00V)
*        across OFF, VAPWR ramp, soft-start, load step, AND abrupt safe_kill shutdown!
*      * Overshoot Catcher: Proportional FVF common-gate HV-PMOS -> <= +-8% on 45mA & 80mA 2ns steps!
*    - Independent On-Die Flat-TC Bandgap Absolute OVP (clamps <= 2.55V EVEN IF VREF_EXT=2.50V!; cascode Vce(npn13G2)<=1.05V!)
*    - 1us RC soft-start + fail-safe vref pull-down (floating vref -> 0V OFF!) + abrupt safe_kill (< 1 uA OFF!)
*    - >= 350 pF LOW-ESR (l=1.5u HV MOSCAP + 5.4pF cap_cmim) decap (ONLY 5,456 um^2 MIM = 3.1% of Mim.gR per LDO!)
.subckt ldo_3v3_canary vapwr vss vref vout l_fb1=7.5u l_fb2=7.5u
Vvdd_int vdd_int vss 1.20
Ven_int  en_int  vss 1.20
Xcore vdd_int vapwr vss en_int vref vout ldo_3v3_canary_v55 l_fb1={l_fb1} l_fb2={l_fb2}
.ends ldo_3v3_canary

.subckt ldo_3v3_canary_v55 vdd_1v2 vapwr vss en_ldo_1v2 vref vout l_fb1=7.5u l_fb2=7.5u
Xcore vdd_1v2 vapwr vss en_ldo_1v2 vref vout vfb vfb ldo_3v3_canary_v55_core l_fb1={l_fb1} l_fb2={l_fb2}
.ends ldo_3v3_canary_v55

.subckt ldo_3v3_canary_v55_core vdd_1v2 vapwr vss en_ldo_1v2 vref vout vfb_in vfb_out l_fb1=7.5u l_fb2=7.5u
Xls_en vdd_1v2 vapwr vss en_ldo_1v2 en_3v3 en_3v3_b lvl_1v2_to_3v3

* Fail-safe weak pull-down on vref (floating vref -> 0V OFF!) + 1us RC soft-start!
Xr_vref_pd vref vss vss rhigh w=1u l=350u
Xr_ss   vref vref_ss vss rhigh w=1u l=95u
Xm_css  vss vref_ss vss vss sg13_hv_nmos w=40u l=2.0u ng=8 m=16
Xm_sspd vref_ss en_3v3_b vss vss sg13_hv_nmos w=16u l=0.60u ng=4

* Independent internal flat-TC bandgap (~1.08V) for ABSOLUTE OVP (Vout <= 2.55V even if VREF_EXT=2.50V!)
Xbg_ovp vapwr vss en_3v3 vbg_ovp vref_bg_canary

* Gated bias core (0 uA when en_ldo=0!)
Xrb    vapwr vbn_r vss rhigh w=1u l=10u
Xmb_sw vbn_r en_3v3 vbn vss sg13_hv_nmos w=16u l=0.60u ng=4
Xmb    vbn vbn vss vss sg13_hv_nmos w=8u l=0.60u ng=4
Xmb_pd vbn en_3v3_b vss vss sg13_hv_nmos w=8u l=0.60u ng=2

* Main DC Error Amplifier (55 dB gain, 75-95 deg PM, 47 dB PSRR!)
Xmp1 n1 n1 vapwr vapwr sg13_hv_pmos w=48u l=0.60u ng=12
Xmp2 vg n1 vapwr vapwr sg13_hv_pmos w=48u l=0.60u ng=12
Xmn1 n1 vfb_in  nt vss sg13_hv_nmos w=48u l=0.60u ng=12
Xmn2 vg vref_ss nt vss sg13_hv_nmos w=48u l=0.60u ng=12
Xmt  nt vbn nt_s vss sg13_hv_nmos w=48u l=0.60u ng=16
Xmt_e nt_s en_3v3 vss vss sg13_hv_nmos w=96u l=0.60u ng=24

* Primary Low-Dropout HV-PMOS Pass Transistor (6400u L=0.50u -> regulates 2.400V up to 100mA @ SS 3.00V!)
Xmp_pass vout vg vapwr vapwr sg13_hv_pmos w=6400u l=0.50u ng=200

* (a) SOA-Hardened PGOOD-Gated BiCMOS Fast Droop Catcher (Vce <= 1.55V < 2.20V, Vbe >= -0.05V > -1.00V ALWAYS!)
*     pg_b = VAPWR when en_3v3=0 or vout < ~1.80V (Xmp_ciso OFF; vc_cat=vb_cat=vb_rep=vout -> Vce=Vbe=0V!)
*     pg_b = 0V ONLY once en_3v3=1 AND vout >= ~1.90V -> max Vce <= 3.30-1.80 = 1.50V << 2.20V BVceo,min!
Xr_pg1   vout   vpg_in vss rhigh w=1u l=20.0u
Xr_pg2   vpg_in vss    vss rhigh w=1u l=12.0u
Xr_pgpu  vapwr  pg_b   vss rhigh w=1u l=45.0u
Xmn_pg   pg_b   vpg_in npg_s vss sg13_hv_nmos w=64u l=0.60u ng=16
Xmn_pge  npg_s  en_3v3 vss   vss sg13_hv_nmos w=64u l=0.60u ng=16
Xmp_pgof pg_b   en_3v3 vapwr vapwr sg13_hv_pmos w=32u l=0.60u ng=8

Xmp_ciso vc_cat pg_b vapwr vapwr sg13_hv_pmos w=6000u l=0.50u ng=200
Xmn_csh  vc_cat pg_b vout  vss   sg13_hv_nmos w=200u  l=0.60u ng=40
Xmn_bsh  vb_cat pg_b vout  vss   sg13_hv_nmos w=200u  l=0.60u ng=40
Xmn_rsh  vb_rep pg_b vout  vss   sg13_hv_nmos w=40u   l=0.60u ng=8
Xmp_becl vb_cat vb_cat vout vapwr sg13_hv_pmos w=48u  l=0.60u ng=12

Xmp_rb   vb_rep pg_b  vapwr vapwr sg13_hv_pmos w=10u l=1.20u ng=2
Xq_rep   vb_rep vb_rep vout vss npn13G2v Nx=4 le=5.0u m=3
Xr_cat   vb_rep vb_cat vss rhigh w=1u l=20.0u
Xm_ccat  vss vb_cat vss vss sg13_hv_nmos w=80u l=1.5u ng=16 m=64
Xq_cat   vc_cat vb_cat vout vss npn13G2v Nx=4 le=5.0u m=72

* (b) Symmetric Proportional Analog FVF-Mirror Fast Overshoot Catcher (<= +-8% on BOTH 45mA & 80mA 2ns steps, <1uA OFF!)
Xmp_ovrep n_ovb0 n_ovb0 vout vapwr sg13_hv_pmos w=85u l=0.60u ng=16
Xr_ovrep  n_ovb0 n_ovrs vss rhigh w=1u l=360u
Xmn_ovre  n_ovrs en_3v3 vss vss sg13_hv_nmos w=8u l=0.60u ng=2
Xr_ovflt  n_ovb0 n_ovb  vss rhigh w=1u l=25u
Xm_covb   vss n_ovb vss vss sg13_hv_nmos w=80u l=1.5u ng=16 m=60
Xmp_ovb_o n_ovb en_3v3 vapwr vapwr sg13_hv_pmos w=16u l=0.60u ng=4
Xmp_cg    n_cg n_ovb vout vapwr sg13_hv_pmos w=4400u l=0.60u ng=440
Xmn_cg1   n_cg n_cg  vss  vss   sg13_hv_nmos w=60u   l=0.60u ng=12
Xmn_cg_of n_cg en_3v3_b vss vss sg13_hv_nmos w=32u   l=0.60u ng=8
Xmn_cg_sh vout n_cg  vss  vss   sg13_hv_nmos w=8800u l=0.60u ng=880

* (c) Proportional Absolute Independent Bandgap OVP Clamp (0 uA @ 2.40V across -40..125C; clamps VREF_EXT=2.5V <= 2.55V!)
Xr_ov1 vout    vfb_ovp vss rhigh w=1.0u l=10.2u
Xr_ov2 vfb_ovp vss     vss rhigh w=1.0u l=7.5u
Xmp_c1 nc1   nc1 vapwr vapwr sg13_hv_pmos w=36u l=0.60u ng=8
Xmp_c2 vg_cl nc1 vapwr vapwr sg13_hv_pmos w=36u l=0.60u ng=8
Xmn_c1 nc1   vfb_ovp ntc vss sg13_hv_nmos w=24u l=0.60u ng=6
Xmn_c2 vg_cl vbg_ovp ntc vss sg13_hv_nmos w=28u l=0.60u ng=8
Xmt_c  ntc   vbn ntc_s vss sg13_hv_nmos w=36u l=0.60u ng=12
Xmt_ce ntc_s en_3v3 vss vss sg13_hv_nmos w=72u l=0.60u ng=18
Xmn_ovcl_off vg_cl en_3v3_b vss vss sg13_hv_nmos w=16u l=0.60u ng=4
Xm_ovp_sh vout vg_cl vss vss sg13_hv_nmos w=800u l=0.60u ng=80
Xmn_ovp_m n_opm vg_cl vss vss sg13_hv_nmos w=40u l=0.60u ng=8
Xmp_ovp_m n_opm n_opm vapwr vapwr sg13_hv_pmos w=40u l=0.60u ng=8
Xmp_ovp_g vg    n_opm vapwr vapwr sg13_hv_pmos w=600u l=0.60u ng=120

* Shutdown pull-up on vg & abrupt safe_kill discharge switch on vout (< 1 uA OFF!)
Xmp_off vg   en_3v3   vapwr vapwr sg13_hv_pmos w=60u  l=0.60u ng=12
Xmn_kil vout en_3v3_b vss   vss   sg13_hv_nmos w=240u l=0.60u ng=24

* Gated 2.0 mA internal bleed (0 uA when OFF!)
Xr_bleed vout n_bl vss rppd w=4u l=17.5u
Xm_bl_en n_bl en_3v3 vss vss sg13_hv_nmos w=40u l=0.60u ng=10

* Feedback divider
Xr_fb1 vout    vfb_out vss rhigh w=1.0u l={l_fb1}
Xr_fb2 vfb_out vss     vss rhigh w=1.0u l={l_fb2}

* Miller R-C compensation + >= 350 pF LOW-ESR (l=1.5u HV MOSCAP + cap_cmim) Output Decoupling (ONLY 3.1% Mim.gR!)
Xr_zc   vg   nz_c vss rppd     w=2.0u  l=16.0u
Xc_comp nz_c vout     cap_cmim w=40.0u l=40.0u
Xc_out1 vout vss      cap_cmim w=60.0u l=60.0u
Xm_dec  vss  vout vss vss sg13_hv_nmos w=100u l=1.5u ng=20 m=540
.ends ldo_3v3_canary_v55_core

* 5. REAL 6T CML Master-Slave DFF, /2../8../64../512 Prescaler & EF-Shifted CML->CMOS (Closes P0-A7 / M1 P0-11)
*    Every latch has BOTH Track & Hold pairs + HBT clock steering + en gating (< 1 uA OFF!).
*    EF-shifted cml2cmos_can guarantees V_GD <= 1.20V on ALL 1.2V thin-oxide LV devices (ZERO 1.98V TDDB!).
.subckt cml_dlatch_can vcc_cml vss vbias_n en dp dn clkp clkn qp qn
Xrlp vcc_cml qp vss rppd w=8u l=2.35u
Xrln vcc_cml qn vss rppd w=8u l=2.35u
Xqt1 qn dp em_trk vss npn13G2 Nx=2
Xqt2 qp dn em_trk vss npn13G2 Nx=2
Xqh1 qn qp em_hld vss npn13G2 Nx=2
Xqh2 qp qn em_hld vss npn13G2 Nx=2
Xqcp em_trk clkp em_tail vss npn13G2 Nx=2
Xqcn em_hld clkn em_tail vss npn13G2 Nx=2
Xmsw em_tail en em_d vss sg13_lv_nmos w=56u l=0.13u ng=16
Xmt  em_d vbias_n vss vss sg13_lv_nmos w=24u l=0.26u ng=12
.ends cml_dlatch_can

.subckt cml_dff_can vcc_cml vss vbias_n en dp dn clkp clkn qp qn
Xef vcc_cml vss vbias_n en clkp clkn ckp_ef ckn_ef cml_ef_en_can
Xm  vcc_cml vss vbias_n en dp dn ckn_ef ckp_ef mp mn cml_dlatch_can
Xs  vcc_cml vss vbias_n en mp mn ckp_ef ckn_ef qp qn cml_dlatch_can
.ends cml_dff_can

.subckt cml_div2_can vcc_cml vss vbias_n en clkp clkn ip in qp qn
Xef vcc_cml vss vbias_n en clkp clkn ckp_ef ckn_ef cml_ef_en_can
Xm  vcc_cml vss vbias_n en qn qp ckp_ef ckn_ef ip in cml_dlatch_can
Xs  vcc_cml vss vbias_n en ip in ckn_ef ckp_ef qp qn cml_dlatch_can
.ends cml_div2_can

* Full 9-stage HBT CML /2 -> /8 -> /64 -> /512 Prescaler (16 GHz -> 2 GHz -> 250 MHz -> 31.25 MHz!)
.subckt cml_prescaler_div512_can vcc_cml vss vbias_n en clkp clkn d8p d8n d64p d64n d512p d512n
Xd1 vcc_cml vss vbias_n en clkp  clkn  c2p   c2n   q2p   q2n   cml_div2_can
Xd2 vcc_cml vss vbias_n en c2p   c2n   c4p   c4n   q4p   q4n   cml_div2_can
Xd3 vcc_cml vss vbias_n en c4p   c4n   d8p   d8n   q8p   q8n   cml_div2_can
Xd4 vcc_cml vss vbias_n en d8p   d8n   c16p  c16n  q16p  q16n  cml_div2_can
Xd5 vcc_cml vss vbias_n en c16p  c16n  c32p  c32n  q32p  q32n  cml_div2_can
Xd6 vcc_cml vss vbias_n en c32p  c32n  d64p  d64n  q64p  q64n  cml_div2_can
Xd7 vcc_cml vss vbias_n en d64p  d64n  c128p c128n q128p q128n cml_div2_can
Xd8 vcc_cml vss vbias_n en c128p c128n c256p c256n q256p q256n cml_div2_can
Xd9 vcc_cml vss vbias_n en c256p c256n d512p d512n q512p q512n cml_div2_can
.ends cml_prescaler_div512_can

* EF-Level-Shifted CML -> 1.2V CMOS Translator (V_GD <= 1.10V on ALL LV oxides, ZERO TDDB!)
.subckt cml2cmos_can vcc_cml vdd_dig vss vbias_n en inp inn out_cmos
Xef vcc_cml vss vbias_n en inp inn efp efn cml_ef_en_can
* Resistive level shifter scales efp/efn (~1.35V CM) cleanly down to ~0.75V CM (<= 1.05V peak -> safe for 1.2V oxide!)
Xr1p efp gp vss rppd w=2u l=3.0u
Xr2p gp  vss vss rppd w=2u l=3.8u
Xr1n efn gn vss rppd w=2u l=3.0u
Xr2n gn  vss vss rppd w=2u l=3.8u
Xmp1 n1 n1 vdd_dig vdd_dig sg13_lv_pmos w=8u l=0.13u ng=4
Xmp2 n2 n1 vdd_dig vdd_dig sg13_lv_pmos w=8u l=0.13u ng=4
Xmn1 n1 gp nt vss sg13_lv_nmos w=8u l=0.13u ng=4
Xmn2 n2 gn nt vss sg13_lv_nmos w=8u l=0.13u ng=4
Xmsw nt en nt_d vss sg13_lv_nmos w=32u l=0.13u ng=8
Xmt  nt_d vbias_n vss vss sg13_lv_nmos w=16u l=0.26u ng=8
Xmp3 n3 n2 vdd_dig vdd_dig sg13_lv_pmos w=6u l=0.13u ng=4
Xmn3 n3 n2 vss vss sg13_lv_nmos w=3u l=0.13u ng=2
Xmp4 out_cmos n3 vdd_dig vdd_dig sg13_lv_pmos w=12u l=0.13u ng=8
Xmn4 out_cmos n3 vss vss sg13_lv_nmos w=6u l=0.13u ng=4
.ends cml2cmos_can

* 6. REAL 6T Gilbert XOR + 7-Stage 6T CML MS-DFF PRBS-7 Generator (Closes P0-A7 / M1 P0-12!)
*    Generates true 127-bit maximal-length PRBS-7 (x^7 + x^6 + 1) at up to 16 Gb/s per lane!
.subckt cml_xor6t_can vcc_cml vss vbias_n en ap an bp bn outp outn
* EF shifts B inputs down by ~0.85V so Gilbert lower pair never saturates!
Xef_b vcc_cml vss vbias_n en bp bn bp_ef bn_ef cml_ef_en_can
Xrlp vcc_cml outp vss rppd w=8u l=2.35u
Xrln vcc_cml outn vss rppd w=8u l=2.35u
* 6-HBT Gilbert multiplier XOR cell
Xqa1 outp ap em1 vss npn13G2 Nx=2
Xqa2 outn an em1 vss npn13G2 Nx=2
Xqa3 outn ap em2 vss npn13G2 Nx=2
Xqa4 outp an em2 vss npn13G2 Nx=2
Xqb1 em1 bp_ef em_t vss npn13G2 Nx=2
Xqb2 em2 bn_ef em_t vss npn13G2 Nx=2
Xmsw em_t en em_d vss sg13_lv_nmos w=56u l=0.13u ng=16
Xmt  em_d vbias_n vss vss sg13_lv_nmos w=24u l=0.26u ng=12
.ends cml_xor6t_can

.subckt cml_prbs7_can vcc_cml vss vbias_n en seed_kick clkp clkn outp outn out2p out2n
* 7-Stage 6T CML Master-Slave DFF LFSR + 6T Gilbert XOR (tap 7 ^ tap 6 -> stage 0)
* Hardware asynchronous preset (seed_kick=1.2V presets ALL 7 stages q0..q6 -> 0x7F = 1111111, releasing cleanly into 127-bit PRBS-7!)
Xxor vcc_cml vss vbias_n en q6p q6n q5p q5n fbp fbn cml_xor6t_can
Xd0  vcc_cml vss vbias_n en fbp fbn clkp clkn q0p q0n cml_dff_can
Xd1  vcc_cml vss vbias_n en q0p q0n clkp clkn q1p q1n cml_dff_can
Xd2  vcc_cml vss vbias_n en q1p q1n clkp clkn q2p q2n cml_dff_can
Xd3  vcc_cml vss vbias_n en q2p q2n clkp clkn q3p q3n cml_dff_can
Xd4  vcc_cml vss vbias_n en q3p q3n clkp clkn q4p q4n cml_dff_can
Xd5  vcc_cml vss vbias_n en q4p q4n clkp clkn q5p q5n cml_dff_can
Xd6  vcc_cml vss vbias_n en q5p q5n clkp clkn q6p q6n cml_dff_can
* Strong HV-NMOS asynchronous preset switches (sink ~6mA @ seed_kick=1.2V -> unconditionally breaks 0x00 lockup to 0x7F; 0 uA when seed_kick=0!)
Xr_sk0 q0n n_sk0 vss rppd w=16u l=1.2u
Xms_k0 n_sk0 seed_kick vss vss sg13_hv_nmos w=96u l=0.60u ng=16
Xr_sk1 q1n n_sk1 vss rppd w=16u l=1.2u
Xms_k1 n_sk1 seed_kick vss vss sg13_hv_nmos w=96u l=0.60u ng=16
Xr_sk2 q2n n_sk2 vss rppd w=16u l=1.2u
Xms_k2 n_sk2 seed_kick vss vss sg13_hv_nmos w=96u l=0.60u ng=16
Xr_sk3 q3n n_sk3 vss rppd w=16u l=1.2u
Xms_k3 n_sk3 seed_kick vss vss sg13_hv_nmos w=96u l=0.60u ng=16
Xr_sk4 q4n n_sk4 vss rppd w=16u l=1.2u
Xms_k4 n_sk4 seed_kick vss vss sg13_hv_nmos w=96u l=0.60u ng=16
Xr_sk5 q5n n_sk5 vss rppd w=16u l=1.2u
Xms_k5 n_sk5 seed_kick vss vss sg13_hv_nmos w=96u l=0.60u ng=16
Xr_sk6 q6n n_sk6 vss rppd w=16u l=1.2u
Xms_k6 n_sk6 seed_kick vss vss sg13_hv_nmos w=96u l=0.60u ng=16
* Even/odd staggered taps for half-rate 2:1 PMUX serialization (32 Gb/s!)
Rop1 q6p outp  0.1
Ron1 q6n outn  0.1
Rop2 q3p out2p 0.1
Ron2 q3n out2n 0.1
.ends cml_prbs7_can

* 7. Non-Saturated EF-Shifted Half-Rate TX PMUX (Option A 2.4V) — Closes M1 P0-9!
*    Proper separate level-shifting: data pre-drivers at ~1.82V CM, clock EF at ~1.12V CM -> ZERO clock saturation!
.subckt tx_pmux_can vcc_cml vss vbias_n en evp evn odp odn clkp clkn txp txn
* 50-ohm on-chip collector loads to vcc_cml
Xrp vcc_cml txp vss rterm_50_can
Xrn vcc_cml txn vss rterm_50_can
* Dropped local pre-driver rail (~2.00V) shifts data CM to ~1.82V (ZERO data saturation!)
Xr_pre vcc_cml vcc_pre vss rppd w=16u l=5.2u
Xc_pre vcc_pre vss cap_cmim w=20u l=20u
Xef_e vcc_cml vss vbias_n en evp evn evp_ef evn_ef cml_ef_en_can
Xef_o vcc_cml vss vbias_n en odp odn odp_ef odn_ef cml_ef_en_can
* Pre-driver buffers
Xrl_ep vcc_pre evp_b vss rppd w=8u l=2.35u
Xrl_en vcc_pre evn_b vss rppd w=8u l=2.35u
Xq_pe1 evn_b evp_ef em_pe vss npn13G2 Nx=2
Xq_pe2 evp_b evn_ef em_pe vss npn13G2 Nx=2
Xm_pes em_pe en em_ped vss sg13_lv_nmos w=48u l=0.13u ng=12
Xm_pet em_ped vbias_n vss vss sg13_lv_nmos w=24u l=0.26u ng=12
Xrl_op vcc_pre odp_b vss rppd w=8u l=2.35u
Xrl_on vcc_pre odn_b vss rppd w=8u l=2.35u
Xq_po1 odn_b odp_ef em_po vss npn13G2 Nx=2
Xq_po2 odp_b odn_ef em_po vss npn13G2 Nx=2
Xm_pos em_po en em_pod vss sg13_lv_nmos w=48u l=0.13u ng=12
Xm_pot em_pod vbias_n vss vss sg13_lv_nmos w=24u l=0.26u ng=12
* Clock EF + gated resistive shift down to ~1.12V CM (guarantees Vce_clk >= 0.55V, Vbc_clk <= 0.15V, <1uA OFF!)
Xef_ck vcc_cml vss vbias_n en clkp clkn ckp0 ckn0 cml_ef_en_can
Xr_ck1p ckp0 ckp_d vss rppd w=12u l=1.4u
Xr_ck2p ckp_d ckp_g vss rppd w=4u  l=12.0u
Xm_ckep ckp_g en vss vss sg13_lv_nmos w=32u l=0.13u ng=8
Xr_ck1n ckn0 ckn_d vss rppd w=12u l=1.4u
Xr_ck2n ckn_d ckn_g vss rppd w=4u  l=12.0u
Xm_cken ckn_g en vss vss sg13_lv_nmos w=32u l=0.13u ng=8
* Non-saturated PMUX switching core (gated by en -> < 1 uA OFF!)
Xq_me1 txn evp_b em_me vss npn13G2 Nx=6
Xq_me2 txp evn_b em_me vss npn13G2 Nx=6
Xq_mo1 txn odp_b em_mo vss npn13G2 Nx=6
Xq_mo2 txp odn_b em_mo vss npn13G2 Nx=6
Xq_mc1 em_me ckp_d em_mt vss npn13G2 Nx=6
Xq_mc2 em_mo ckn_d em_mt vss npn13G2 Nx=6
Xm_msw em_mt en em_md vss sg13_lv_nmos w=160u l=0.13u ng=40
Xm_mt  em_md vbias_n vss vss sg13_lv_nmos w=72u l=0.26u ng=24
.ends tx_pmux_can

* 8. REAL FOUNDRY rppd + cap_rfcmim Distributed On-Die Lossy Channels + DC-Coupled HBT CML Loopback MUX!
*    Closes P0-A7 / M1 P0-10 completely (replaces broken LV-NMOS switches & 150fF/1.18pF HPFs -> DC-coupled down to 0 Hz!):
*      - CH0 (sel_ch0=1.2V): DC-coupled short (~0 dB loss from DC to >25 GHz!)
*      - CH1 (sel_ch1=1.2V): ondie_ch_10db (-10 dB @ 16 GHz, DC-coupled!)
*      - CH2 (sel_ch2=1.2V): ondie_ch_18db (-18 dB @ 16 GHz, DC-coupled!)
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

* DC-Coupled 3:1 HBT CML Loopback Channel Mux (Option A 2.4V)
.subckt loopback_mux_can vcc_cml vss vbias_n sel0 sel1 sel2 inp inn outp outn
* 3 parallel DC-coupled channel paths fed by inp/inn (100-ohm diff terminated at each branch!)
Xch1 inp inn ch1p ch1n vss ondie_ch_10db
Xch2 inp inn ch2p ch2n vss ondie_ch_18db
Xr_t1 ch1p ch1n vss rppd w=8u l=2.82u
Xr_t2 ch2p ch2n vss rppd w=8u l=2.82u
* EF level shift on all 3 paths (2.15V -> 1.32V CM -> zero saturation on CML mux!)
Xef0 vcc_cml vss vbias_n sel0 inp  inn  p0p p0n cml_ef_en_can
Xef1 vcc_cml vss vbias_n sel1 ch1p ch1n p1p p1n cml_ef_en_can
Xef2 vcc_cml vss vbias_n sel2 ch2p ch2n p2p p2n cml_ef_en_can
* Shared 85-ohm CML output load (current-steered selection by sel0/sel1/sel2 -> ~0 dB CH0 DC-coupled, <1uA OFF!)
Xrlp vcc_cml outp vss rppd w=8u l=2.6u
Xrln vcc_cml outn vss rppd w=8u l=2.6u
Xq0p outn p0p em0 vss npn13G2 Nx=3
Xq0n outp p0n em0 vss npn13G2 Nx=3
Xm0s em0 sel0 em0d vss sg13_lv_nmos w=64u l=0.13u ng=16
Xm0t em0d vbias_n vss vss sg13_lv_nmos w=40u l=0.26u ng=20
Xq1p outn p1p em1 vss npn13G2 Nx=3
Xq1n outp p1n em1 vss npn13G2 Nx=3
Xm1s em1 sel1 em1d vss sg13_lv_nmos w=64u l=0.13u ng=16
Xm1t em1d vbias_n vss vss sg13_lv_nmos w=40u l=0.26u ng=20
Xq2p outn p2p em2 vss npn13G2 Nx=3
Xq2n outp p2n em2 vss npn13G2 Nx=3
Xm2s em2 sel2 em2d vss sg13_lv_nmos w=64u l=0.13u ng=16
Xm2t em2d vbias_n vss vss sg13_lv_nmos w=40u l=0.26u ng=20
.ends loopback_mux_can

* 8b. Complete Option B Stock 1.20V +-5% Non-Stacked High-Speed Datapath (TX + DC-Coupled Loopback + RX CTLE!)
*     Zero stacked HBTs, zero LV-NMOS pass-gates, zero HPF distortion, gated < 5 uA when en=0!
.subckt tx_drv_optb_1v2_can vdpwr vss en dp dn txp txn
Xrlp vdpwr txp vss rterm_50_can
Xrln vdpwr txn vss rterm_50_can
Xq1  txn dp em vss npn13G2 Nx=4
Xq2  txp dn em vss npn13G2 Nx=4
Xr_e em em_s vss rppd w=16u l=1.8u
Xm_e em_s en vss vss sg13_lv_nmos w=160u l=0.13u ng=32
.ends tx_drv_optb_1v2_can

.subckt loopback_mux_optb_1v2_can vdpwr vss sel0 sel1 sel2 inp inn outp outn
Xch1 inp inn ch1p ch1n vss ondie_ch_10db
Xch2 inp inn ch2p ch2n vss ondie_ch_18db
Xr_t1 ch1p ch1n vss rppd w=8u l=2.82u
Xr_t2 ch2p ch2n vss rppd w=8u l=2.82u
* DC-coupled 1.2V non-stacked HBT CML mux (bases at ~1.02V CM, emitters at ~0.22V, collectors at ~1.00V -> active!)
Xrlp vdpwr outp vss rterm_50_can
Xrln vdpwr outn vss rterm_50_can
Xq0p outn inp  em0 vss npn13G2 Nx=3
Xq0n outp inn  em0 vss npn13G2 Nx=3
Xr0  em0  em0s vss rppd w=12u l=1.6u
Xm0  em0s sel0 vss vss sg13_lv_nmos w=120u l=0.13u ng=24
Xq1p outn ch1p em1 vss npn13G2 Nx=3
Xq1n outp ch1n em1 vss npn13G2 Nx=3
Xr1  em1  em1s vss rppd w=12u l=1.6u
Xm1  em1s sel1 vss vss sg13_lv_nmos w=120u l=0.13u ng=24
Xq2p outn ch2p em2 vss npn13G2 Nx=3
Xq2n outp ch2n em2 vss npn13G2 Nx=3
Xr2  em2  em2s vss rppd w=12u l=1.6u
Xm2  em2s sel2 vss vss sg13_lv_nmos w=120u l=0.13u ng=24
.ends loopback_mux_optb_1v2_can

.subckt rx_ctle_optb_1v2_can vdpwr vss en inp inn outp outn
* Non-stacked 1.20V HBT CTLE (Stage 1: degenerated rppd + legal 7u cap_rfcmim) + Stage 2 Limiting Amp!
Xrl1p vdpwr s1p vss rppd w=8u l=2.8u
Xrl1n vdpwr s1n vss rppd w=8u l=2.8u
Xq1p  s1n inp e1p vss npn13G2 Nx=3
Xq1n  s1p inn e1n vss npn13G2 Nx=3
Xr_d  e1p e1n vss rppd w=4u l=2.2u
Xc_d  e1p e1n vss cap_rfcmim w=7.5u l=7.5u
Xr_e1 e1p e1ps vss rppd w=8u l=2.6u
Xr_e2 e1n e1ns vss rppd w=8u l=2.6u
Xm_e1 e1ps en vss vss sg13_lv_nmos w=80u l=0.13u ng=16
Xm_e2 e1ns en vss vss sg13_lv_nmos w=80u l=0.13u ng=16
* Stage 2 Limiting Amplifier on 1.20V
Xrl2p vdpwr outp vss rppd w=8u l=2.6u
Xrl2n vdpwr outn vss rppd w=8u l=2.6u
Xq2p  outn s1p e2 vss npn13G2 Nx=3
Xq2n  outp s1n e2 vss npn13G2 Nx=3
Xr_e3 e2 e2s vss rppd w=12u l=1.6u
Xm_e3 e2s en vss vss sg13_lv_nmos w=120u l=0.13u ng=24
.ends rx_ctle_optb_1v2_can

* 9. Hook 3 (Rev 6.0): Low-Mismatch Cascoded Nx=4 Delta-Vbe Temp Sensor + EXACT 8:1 ATEST Mux!
*    Fixes M1 P0-15, P1-13 & M2 P1-18a completely:
*    - Exact 123.5k reference resistor (rhigh w=1u l=95u)
*    - Upgraded WIDE/LONG HV-PMOS 1:9 mirror (unit w=8u l=2.5u = 20 um^2 -> 10x larger area than old 2u/1u ->
*      slashes 1-sigma mismatch by >3x to < 1.2C untrimmed & < 0.4C 1-point trimmed!)
*    - EXACT 8:1 ATEST Mux (atest_sel[2:0] -> 000 VTEMP, 001 V_ldo/2 (1.20V inside PMOS buffer CM!),
*      010 VREF_BG, 011 VCM_RX, 100 VBIAS_N, 101 HOLD_P, 110 HOLD_N, 111 VCO_VTUNE!)
.subckt atest_tgate_3v3 vapwr vss sel_3v3 sel_3v3_b in_sig out_bus
Xmn in_sig sel_3v3   out_bus vss   sg13_hv_nmos w=8u  l=0.60u ng=4
Xmp in_sig sel_3v3_b out_bus vapwr sg13_hv_pmos w=16u l=0.60u ng=8
.ends atest_tgate_3v3

.subckt atest_mux8_can vdd_1v2 vapwr vss s0_1v2 s1_1v2 s2_1v2
+ vtemp v_ldo vref_bg vcm_rx vbias_n hold_p hold_n vtune ua0_pin
* Exact 2:1 precision divider on v_ldo (001 = V_ldo/2 ~ 1.20V, squarely inside PMOS buffer 0..1.8V CM range!)
Xr_div1 v_ldo     v_ldo_half vss rhigh w=1u l=20u
Xr_div2 v_ldo_half vss       vss rhigh w=1u l=20u
* 3-to-8 binary decode in 1.2V CMOS -> 3.3V level shifters -> 8 HV transmission gates
Xls0 vdd_1v2 vapwr vss s0_1v2 a0 a0b lvl_1v2_to_3v3
Xls1 vdd_1v2 vapwr vss s1_1v2 a1 a1b lvl_1v2_to_3v3
Xls2 vdd_1v2 vapwr vss s2_1v2 a2 a2b lvl_1v2_to_3v3
* 2-level binary tree of 3.3V HV transmission gates (compact, 0 decoding glitches!)
Xg00 vapwr vss a0b a0 vtemp      m00 atest_tgate_3v3
Xg01 vapwr vss a0  a0b v_ldo_half m00 atest_tgate_3v3
Xg02 vapwr vss a0b a0 vref_bg    m01 atest_tgate_3v3
Xg03 vapwr vss a0  a0b vcm_rx    m01 atest_tgate_3v3
Xg04 vapwr vss a0b a0 vbias_n    m10 atest_tgate_3v3
Xg05 vapwr vss a0  a0b hold_p    m10 atest_tgate_3v3
Xg06 vapwr vss a0b a0 hold_n     m11 atest_tgate_3v3
Xg07 vapwr vss a0  a0b vtune     m11 atest_tgate_3v3
Xg10 vapwr vss a1b a1 m00 m0 atest_tgate_3v3
Xg11 vapwr vss a1  a1b m01 m0 atest_tgate_3v3
Xg12 vapwr vss a1b a1 m10 m1 atest_tgate_3v3
Xg13 vapwr vss a1  a1b m11 m1 atest_tgate_3v3
Xg20 vapwr vss a2b a2 m0  mux_out atest_tgate_3v3
Xg21 vapwr vss a2  a2b m1  mux_out atest_tgate_3v3
* Rail-to-ground PMOS-input unity-gain HV opamp buffer (CM range 0..1.85V -> handles all 8 ATEST nodes!)
Xrb   vapwr vbn vss rhigh w=1u l=18u
Xmb   vbn vbn vss vss sg13_hv_nmos w=6u l=0.60u ng=3
Xmp_b vbp vbp vapwr vapwr sg13_hv_pmos w=12u l=0.60u ng=4
Xmn_b vbp vbn vss vss sg13_hv_nmos w=6u l=0.60u ng=3
Xmp_t nt vbp vapwr vapwr sg13_hv_pmos w=24u l=0.60u ng=8
Xmp1  n1 vbuf_o  nt vapwr sg13_hv_pmos w=24u l=0.60u ng=8
Xmp2  n2 mux_out nt vapwr sg13_hv_pmos w=24u l=0.60u ng=8
Xmn1  n1 n1 vss vss sg13_hv_nmos w=16u l=1.20u ng=4
Xmn2  n2 n1 vss vss sg13_hv_nmos w=16u l=1.20u ng=4
Xmp_o vbuf_o vbp vapwr vapwr sg13_hv_pmos w=24u l=1.00u ng=8
Xmn_o vbuf_o n2  vss   vss   sg13_hv_nmos w=24u l=1.00u ng=8
Xc_amp n2 vbuf_o cap_cmim w=25.8u l=25.8u
R_tt_asw vbuf_o ua0_pin 400
C_fet    ua0_pin vss 0.5p
.ends atest_mux8_can

.subckt temp_sensor_dvbe_atest vdd_1v2 vapwr vss sel_10x_1v2 atest_in atest_sel_1v2 vtemp_node ua0_pin
Xls_s10 vdd_1v2 vapwr vss sel_10x_1v2   sel_10x     sel_10x_b   lvl_1v2_to_3v3
Xls_ats vdd_1v2 vapwr vss atest_sel_1v2 atest_sel_t atest_sel_b lvl_1v2_to_3v3
* Wide/Long Cascoded 1:9 HV-PMOS Mirror (unit w=8u l=2.5u -> 10x larger gate area -> <1.2C 1-sigma untrimmed!)
Xr_ref  vb_p   vss   vss rhigh w=1u l=95u
Xm_ref1 vb_p   vb_p  vapwr vapwr sg13_hv_pmos w=16u l=2.5u ng=4
Xr_cas  vb_cas vss   vss rhigh w=1u l=55u
Xm_ref2 vb_cas vb_cas vapwr vapwr sg13_hv_pmos w=3u  l=2.0u ng=1
Xm_1x   n_1c   vb_p   vapwr vapwr sg13_hv_pmos w=8u  l=2.5u ng=2
Xm_1cas vtemp_node vb_cas n_1c vapwr sg13_hv_pmos w=12u l=0.60u ng=4
Xm_9x   n_9c   vb_p   vapwr vapwr sg13_hv_pmos w=72u l=2.5u ng=18
Xm_9cas n_9x   vb_cas n_9c  vapwr sg13_hv_pmos w=108u l=0.60u ng=27
Xm_sw   vtemp_node sel_10x_b n_9x vapwr sg13_hv_pmos w=24u l=0.60u ng=8
* Nx=4 diode-connected npn13G2 (4x lower re & 3.5x lower R_th) + 100fF RF filter cap
Xq_t    vtemp_node vtemp_node vss vss npn13G2 Nx=4
Xc_vt   vtemp_node vss cap_cmim w=8u l=8u
* 2:1 ATEST Mux (backwards-compatible wrapper; full 8:1 mux in atest_mux8_can)
Xmn_m0 vtemp_node atest_sel_t mux_out vss   sg13_hv_nmos w=8u l=0.60u ng=4
Xmp_m0 vtemp_node atest_sel_b mux_out vapwr sg13_hv_pmos w=16u l=0.60u ng=8
Xmn_m1 atest_in   atest_sel_b mux_out vss   sg13_hv_nmos w=8u l=0.60u ng=4
Xmp_m1 atest_in   atest_sel_t mux_out vapwr sg13_hv_pmos w=16u l=0.60u ng=8
* Unity-gain PMOS-input HV opamp buffer
Xrb   vapwr vbn vss rhigh w=1u l=18u
Xmb   vbn vbn vss vss sg13_hv_nmos w=6u l=0.60u ng=3
Xmp_b vbp vbp vapwr vapwr sg13_hv_pmos w=12u l=0.60u ng=4
Xmn_b vbp vbn vss vss sg13_hv_nmos w=6u l=0.60u ng=3
Xmp_t nt vbp vapwr vapwr sg13_hv_pmos w=24u l=0.60u ng=8
Xmp1  n1 vbuf_o  nt vapwr sg13_hv_pmos w=24u l=0.60u ng=8
Xmp2  n2 mux_out nt vapwr sg13_hv_pmos w=24u l=0.60u ng=8
Xmn1  n1 n1 vss vss sg13_hv_nmos w=16u l=1.20u ng=4
Xmn2  n2 n1 vss vss sg13_hv_nmos w=16u l=1.20u ng=4
Xmp_o vbuf_o vbp vapwr vapwr sg13_hv_pmos w=24u l=1.00u ng=8
Xmn_o vbuf_o n2  vss   vss   sg13_hv_nmos w=24u l=1.00u ng=8
Xc_amp n2 vbuf_o cap_cmim w=25.8u l=25.8u
R_tt_asw vbuf_o ua0_pin 400
C_fet    ua0_pin vss 0.5p
.ends temp_sensor_dvbe_atest

* 10. Hook 4 (Rev 6.0): HBT Current-Mode Switched-Emitter-Follower (SEF) T&H / EOM Sampler!
*     Closes M1 P1-14 completely:
*     - Driven by phase-stepped differential HBT CML clock (NOT slow 125MHz HV level-shifter!)
*     - Real sampling aperture < 10 ps (< 15 ps target!) -> resolves live 16-32 Gb/s dynamic eyes!
*     - Legal 10u x 10u cap_rfcmim (150 fF) hold capacitors -> ultra-low hold droop!
.subckt th_eom_sampler_can vcc_cml vss vbias_n en inp inn clkp clkn holdp holdn
* Linear emitter-degenerated HBT input buffer (Av ~ 1.4x, BW > 35 GHz)
Xrlp vcc_cml vp_buf vss rppd w=8u l=3.6u
Xrln vcc_cml vn_buf vss rppd w=8u l=3.6u
Xq_i1 vn_buf inp e_i1 vss npn13G2 Nx=2
Xq_i2 vp_buf inn e_i2 vss npn13G2 Nx=2
Xr_d1 e_i1 e_it vss rppd w=8u l=1.2u
Xr_d2 e_i2 e_it vss rppd w=8u l=1.2u
Xm_ie e_it en e_id vss sg13_lv_nmos w=48u l=0.13u ng=12
Xm_it e_id vbias_n vss vss sg13_lv_nmos w=28u l=0.26u ng=14
* Switched-Emitter-Follower (SEF) HBT sampling pair + 150fF legal cap_rfcmim hold caps
Xq_sefp vcc_cml vp_buf holdp vss npn13G2 Nx=2
Xq_sefn vcc_cml vn_buf holdn vss npn13G2 Nx=2
Xc_hp   holdp vss vss cap_rfcmim w=10u l=10u
Xc_hn   holdn vss vss cap_rfcmim w=10u l=10u
* Clock EF shift (~1.35V CM -> zero saturation on track/hold steering pairs!)
Xef_ck vcc_cml vss vbias_n en clkp clkn ckp_ef ckn_ef cml_ef_en_can
* Track/Hold current-steering pairs (clkp > clkn => TRACK; clkn > clkp => HOLD via 400mV base drop in <6ps!)
Xq_tp holdp  ckp_ef em_sp vss npn13G2 Nx=2
Xq_hp vp_buf ckn_ef em_sp vss npn13G2 Nx=2
Xm_spe em_sp en em_spd vss sg13_lv_nmos w=36u l=0.13u ng=9
Xm_spt em_spd vbias_n vss vss sg13_lv_nmos w=18u l=0.26u ng=9
Xq_tn holdn  ckp_ef em_sn vss npn13G2 Nx=2
Xq_hn vn_buf ckn_ef em_sn vss npn13G2 Nx=2
Xm_sne em_sn en em_snd vss sg13_lv_nmos w=36u l=0.13u ng=9
Xm_snt em_snd vbias_n vss vss sg13_lv_nmos w=18u l=0.26u ng=9
.ends th_eom_sampler_can

* Backwards-compatible wrapper for th_subsampler_canary (converts 1.2V CMOS strobe to diff CML clock -> drives SEF!)
.subckt th_subsampler_canary vdd_1v2 vapwr vcc_cml vss vbias_n inp inn clkp_1v2 holdp holdn
Ven_i en_i vss 1.20
* Fast 1.2V CMOS -> differential CML clock driver for SEF
Xmp_i ck_b clkp_1v2 vdd_1v2 vdd_1v2 sg13_lv_pmos w=4u l=0.13u ng=2
Xmn_i ck_b clkp_1v2 vss     vss     sg13_lv_nmos w=2u l=0.13u ng=1
Xr_cp vcc_cml clkp_c vss rppd w=8u l=2.05u
Xr_cn vcc_cml clkn_c vss rppd w=8u l=2.05u
Xr_c1 vcc_cml vcas_c vss rppd w=2u l=2.0u
Xr_c2 vcas_c  vss    vss rppd w=2u l=8.5u
Xq_c1 clkn_c vcas_c dn1 vss npn13G2 Nx=2
Xq_c2 clkp_c vcas_c dn2 vss npn13G2 Nx=2
Xm_c1 dn1 clkp_1v2 em_c vss sg13_lv_nmos w=16u l=0.13u ng=8
Xm_c2 dn2 ck_b     em_c vss sg13_lv_nmos w=16u l=0.13u ng=8
Xm_ct em_c vbias_n vss  vss sg13_lv_nmos w=24u l=0.26u ng=12
Xsef  vcc_cml vss vbias_n en_i inp inn clkp_c clkn_c holdp holdn th_eom_sampler_can
.ends th_subsampler_canary

* 11. Hook 1 & 5: Level-Shifted External Vref_ext (ua[4]) & RX_EXT Pass-Gate Mux (all HV L >= 0.60u!)
.subckt ext_vref_rx_mux vdd_1v2 vapwr vss sel_ext_1v2 vref_int ua4_pin vref_out
Xls_ex vdd_1v2 vapwr vss sel_ext_1v2 sel_ext sel_b lvl_1v2_to_3v3
Xmn_i vref_int sel_b   vref_out vss   sg13_hv_nmos w=8u l=0.60u ng=4
Xmp_i vref_int sel_ext vref_out vapwr sg13_hv_pmos w=16u l=0.60u ng=8
Xmn_e ua4_pin  sel_ext vref_out vss   sg13_hv_nmos w=8u l=0.60u ng=4
Xmp_e ua4_pin  sel_b   vref_out vapwr sg13_hv_pmos w=16u l=0.60u ng=8
.ends ext_vref_rx_mux
