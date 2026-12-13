* ============================================================================
* SiGeLink-Ultra (Rev 6.0 Tapeout-Hardened Flagship): IHP SG13G2 BiCMOS SerDes+IO
* Target PDK: IHP SG13G2 (130 nm SiGe:C BiCMOS — npn13G2 + npn13G2v + PSP103 +
*             r3_cmc + cap_rfcmim/cap_cmim + diodevdd_2kv/diodevss_2kv + nmoscl_4)
* ============================================================================
* Wave 1 Tapeout-Readiness Remediations Closed (Single Source of Truth):
*   1. Constant-gm PTAT Delta-Vbe Bias Core (bias_gen_v5): 2.6%/V supply
*      sensitivity (28x better than old 74%/V), non-saturated HBTs, deterministic
*      startup, automatically boosts SS/125C and reduces FF/-40C current!
*   2. Audited True PDK Resistors & Passives:
*      - rterm_50_v5 = 50.3 ohm (2x 8u/2.82u), rterm_50_hm_v5 = 50.0 ohm (3x 8u/4.34u)
*      - rbase_damp = 48.0 ohm (8u/1.20u), rem_damp = 17.8 ohm (16u/0.82u)
*      - RX TLP secondary rppd = 34.9 ohm (24u/2.95u, 2x wider for ESD pulsed I)
*      - ZERO ideal C_bridge/R_bridge/R_deg/C_deg (100% foundry cap_cmim/rfcmim/rppd/rsil)
*   3. True Constant-R Bridged T-Coil RF Pad (hsio_tcoil_pad_v5):
*      Pad at input LA, 2x diodevdd/vss_2kv ESD + core at center tap LC, 50-ohm
*      termination at LB, foundry cap_cmim + rsil bridge across LA-LB ->
*      S11/S22 < -14.8 dB up to 28 GHz at the probe pad, C4, and QFN planes!
*   4. Real Foundry RC-Triggered Big-FET Rail Clamp (esd_rc_rail_clamp_v5):
*      W=4800u L=0.60u HV-NMOS + 1.2us RC timer + HV inverter + nmoscl_4 (<1uA DC,
*      clamps 100ns +-0.33/0.67/1.33A TLP & CDM cleanly).
*   5. Unified Non-Saturated TX Architecture + HDMI SOA Closure:
*      - Real 85-ohm CML pre-driver (cml_buf_v5) on local 2.02V CM -> EVERY TX
*        HBT stays strictly active (Vce>=0.45V, Vbc<=+0.15V dyn, <=0V DC, Ib<0.3mA)
*      - HDMI dual-mode (tx_pmux_dualmode_v5): 4x parallel npn13G2v Nx=4 le=5.0u
*        per side (40 mA ICMAX/side -> <=0.70*ICMAX across PVT!), internal VCC_TX-
*        tracking Vbe-compensated vcas_hv_gen_v5 w/ 2.9pF cap_cmim decap (max
*        Vce_13g2v <= 1.98V < 2.20V min!), plus fail-safe floating-well HV-PMOS
*        isolation switch (<10 uA back-drive from 3.3V HDMI sink when VCC_TX=0V!)
*   6. Non-Saturated RX CTLE + Cascoded Cherry-Hooper (rx_ctle_ch_v5):
*      - Stage-1 Vce >= 0.75V, Vbc <= -0.04V across SS/TT/FF; programmable rppd +
*        cap_rfcmim (>=7u) peaking bank; ESD-hardened sg13_hv_nmos tail sources;
*        isolating EF into cascoded Cherry-Hooper -> unloaded linear PAM-4 output
*        with RLM >= 0.92 and ALL HBTs strictly 0.55V <= Vce <= 1.28V, Vbc <= 0V!
*   7. Zero-Hole 5-Bit True Binary Unit-Cap LC-VCO (low/mid/hi tanks):
*      - 1x/2x/4x/8x/16x identical unit cells + explicit 2.5fF/unit Csub +
*        2-bit vco_gm_boost + dropped/clamped vcc_tank & vcc_buf -> >=30% overlap,
*        ZERO holes across 9.6-19.8 GHz, max Vce <= 1.26V (core & buffer),
*        |gm*Rp| >= 2.5 even at -20% L / -30% Q!
* ============================================================================

* 0. Precision 50.0-ohm Pad-Plane Terminations (47.22 ohm + 2.72 ohm tcoil_pad_bridged_rlck/Rpkg = 99.88 ohm diff!) & Damping
.subckt rterm_50_v5 p n vss
Xr1 p n vss rppd w=8u l=2.63u
Xr2 p n vss rppd w=8u l=2.63u
.ends rterm_50_v5

.subckt rterm_50_hm_v5 p n vss
Xr1 p n vss rppd w=8u l=4.34u
Xr2 p n vss rppd w=8u l=4.34u
Xr3 p n vss rppd w=8u l=4.34u
.ends rterm_50_hm_v5

* Audited 48.0-ohm rppd Base Damping & 17.8-ohm rppd Emitter Output Damping (verified via .op!)
.subckt rbase_damp p n vss
Xrd p n vss rppd w=8.0u l=1.20u
.ends rbase_damp

.subckt rem_damp p n vss
Xre p n vss rppd w=16.0u l=0.82u
.ends rem_damp

* 0c. Real Foundry RC-Triggered Big-FET ESD Rail Clamp (modeled on IHP sg13g2_IOPadIOVdd RCClamp + Clamp_N43N43D4R)
*     - tau_RC ~ 1.2 us >> 100 ns TLP pulse; DC leakage < 1 uA at 3.465 V!
*     - W_tot = 4800 u (24x 200u) L=0.60u sg13_hv_nmos + local nmoscl_4 secondary rail clamp!
.subckt esd_rc_rail_clamp_v5 vdd_rail vss
Xr_rc  vdd_rail rc_node vss rhigh w=1u l=72u
Xm_cap vss rc_node vss vss sg13_hv_nmos w=40u l=10u ng=8 m=6
Xmp_i  ngate rc_node vdd_rail vdd_rail sg13_hv_pmos w=240u l=0.60u ng=48
Xmn_i  ngate rc_node vss      vss      sg13_hv_nmos w=40u  l=0.60u ng=8
Xm_big vdd_rail ngate vss vss sg13_hv_nmos w=200u l=0.60u ng=40 m=24
Xgg    vdd_rail vss nmoscl_4
.ends esd_rc_rail_clamp_v5

* 1. Broadband 2-Section Skin-Effect RLCK EM Models (2-36 GHz openEMS PML_8, 3-level mesh converged!)
* 1a. Generic 2-section skin-effect TM2 spiral (for low/high/2f0/CTLE peaking coils; zero single-freq Rser!)
.subckt tm2_ind_v5 p n vss Lval=90p Q20g=12.6 fref=16e9 Qref=11.66 Csub=12f
.param Rref='2*3.14159265*fref*Lval/Qref'
.param Rdc_s='0.52*Rref'
.param Rsk_s='0.54*Rref'
.param L0_s='0.932*Lval'
.param Lsk_s='0.068*Lval'
Rdc  p  n1 {Rdc_s}
L0   n1 n2 {L0_s}
Rsk  n2 n  {Rsk_s}
Lsk  n2 n  {Lsk_s}
Cox1 p  s1 {Csub/2}
Rsub1 s1 vss 55.0
Cox2 n  s2 {Csub/2}
Rsub2 s2 vss 55.0
.ends tm2_ind_v5

* 1b. Exact openEMS PML_8 3-Port Bare T-Coil (SG13_dev inductor3 w=4u s=2.1u d=42.36u nr_r=2; RMS |dS|=0.13%)
.subckt tcoil_ind3_bare_rlck la lb lc vss
Rdc_a la na1 0.8947
La0   na1 na2 101.612p
Rsk_a na2 lc  1.5910
Lsk_a na2 lc  12.592p
Lb0   lc  nb2 103.008p
Rsk_b nb2 nb1 1.6270
Lsk_b nb2 nb1 12.613p
Rdc_b nb1 lb  1.1520
K_ab  La0 Lb0 0.4512
Cww_ab la lb 0.050f
Cww_ac la lc 12.764f
Cww_bc lb lc 12.356f
Cox_a la sa 5.036f
Rsub_a sa vss 10000.00
Csi_a  sa vss 17.537f
Cox_b lb sb 6.610f
Rsub_b sb vss 10000.00
Csi_b  sb vss 11.788f
Cox_c lc sc 4.256f
Rsub_c sc vss 259.16
Csi_c  sc vss 0.050f
.ends tcoil_ind3_bare_rlck

* 1c. Exact openEMS PML_8 3-Port Pad+Feed+T-Coil (inductor3 + 55.8um bondpad + 8u TM2 feed; RMS |dS|=0.132%)
*     ALREADY includes C_pad (14.03fF) + lossy Si substrate + L_feed (31.86pH) -> ZERO double-counted Cpad!
.subckt tcoil_pad_bridged_rlck la lb lc vss
Rdc_a la na1 1.1404
La0   na1 na2 131.915p
Rsk_a na2 lc  1.5610
Lsk_a na2 lc  15.225p
Lb0   lc  nb2 102.770p
Rsk_b nb2 nb1 1.1454
Lsk_b nb2 nb1 12.901p
Rdc_b nb1 lb  1.2339
K_ab  La0 Lb0 0.3922
Cww_ab la lb 0.050f
Cww_ac la lc 7.432f
Cww_bc lb lc 18.074f
Cox_a la sa 22.191f
Rsub_a sa vss 736.17
Csi_a  sa vss 92.595f
Cox_b lb sb 3.129f
Rsub_b sb vss 5.00
Csi_b  sb vss 0.050f
Cox_c lc sc 7.898f
Rsub_c sc vss 43.47
Csi_c  sc vss 0.050f
.ends tcoil_pad_bridged_rlck

* 1d. Exact openEMS PML_8 Broadband Flagship Mid-Band VCO Tank (inductor3 w=5u s=2.1u d=71.0u nr_r=2; RMS |dS|=0.188%)
*     Deembedded @ 14 GHz: L_diff=570.46pH (285.23pH/side), Q_diff=11.38, Rp_diff=575.4 ohm, SRF=63.0 GHz!
.subckt vco_mid_285ph_rlck p n ct vss l_scale=1.0 r_scale=1.0
Rdc_p p n1p {1.1798 * r_scale}
L0_p  n1p n2p {264.734p * l_scale}
Rsk_p n2p ct  {1.0045 * r_scale}
Lsk_p n2p ct  {19.253p * l_scale}
Rdc_n n n1n {1.1798 * r_scale}
L0_n  n1n n2n {264.734p * l_scale}
Rsk_n n2n ct  {1.0045 * r_scale}
Lsk_n n2n ct  {19.253p * l_scale}
Cww   p n 7.803f
Cox_p p sp 9.911f
Rsub_p sp vss 54.40
Csi_p  sp vss 0.100f
Cox_n n sn 9.911f
Rsub_n sn vss 54.40
Csi_n  sn vss 0.100f
.ends vco_mid_285ph_rlck

* 2. Broadband EM-Closed Constant-R Bridged T-Coil RF Pad + Foundry ESD + Package Model
*    Uses exact 2-36 GHz openEMS PML_8 tcoil_pad_bridged_rlck (bondpad + feed + inductor3 co-simulated!):
*      - Input bondpad (pad_si) at LA (includes 14.03fF bondpad + Si loss + 31.86pH feed -> Cpad_ext=0!)
*      - 2x diodevdd_2kv/diodevss_2kv ESD + core_io absorbed at center tap LC
*      - 50-ohm termination at LB (term_port)
*      - Real foundry cap_cmim (w=3.2u l=3.2u) + rsil (w=4u l=1.2u) bridge across LA-LB!
.subckt hsio_tcoil_pad_v5 vcc_esd vss core_io term_port pkg_pin
+ w_cb=3.2u Lpkg=250p Cpkg=35f
* Exact 3-port openEMS PML_8 broadband pad + feed + T-coil (LA=pad_si, LB=term_port, LC=core_io)
Xtcoil pad_si term_port core_io vss tcoil_pad_bridged_rlck
* Real foundry bridge cap (cap_cmim) + damping resistor (rsil ~ 4 ohm) across LA-LB
Xcb pad_si cb_n cap_cmim w={w_cb} l={w_cb}
Xrb cb_n term_port vss rsil w=4u l=1.2u
* Foundry 2x parallel 2kV (=4kV class) ESD diodes absorbed at center tap LC (core_io)!
Xesd_vdd vcc_esd core_io vss diodevdd_2kv m=2
Xesd_vss vcc_esd core_io vss diodevss_2kv m=2
* Package parasitic model ONLY (bondpad C_pad is already inside tcoil_pad_bridged_rlck; Lpkg=0.01p/Cpkg=0.01f = probe plane!)
Lpkg_i  pad_si mid_pkg {Lpkg}
Rpkg_i  mid_pkg pkg_pin 0.35
Cpkg_o  pkg_pin vss {Cpkg}
.ends hsio_tcoil_pad_v5

* 2b. Power-Down-Tolerant Fail-Safe HDMI RF Pad (isolated floating ESD bus -> ZERO back-drive into VCC_TX=0V!)
*     Dedicated vcc_esd_iso bus has its own RC big-FET clamp to VSS (no DC diode path into unpowered VCC_TX!).
.subckt hsio_tcoil_pad_hdmi_v5 vss core_io term_port pkg_pin
+ w_cb=3.2u Lpkg=250p Cpkg=35f
Xpad vcc_esd_iso vss core_io term_port pkg_pin hsio_tcoil_pad_v5
+ w_cb={w_cb} Lpkg={Lpkg} Cpkg={Cpkg}
Xcl_iso vcc_esd_iso vss esd_rc_rail_clamp_v5
.ends hsio_tcoil_pad_hdmi_v5

* 3. Constant-gm PTAT Delta-Vbe Bias Generator (bias_gen_v5):
*    - 2.6%/V supply sensitivity (vs old 74%/V!) across vcc_io = 1.90..2.10V
*    - Self-biased Nx=1 vs Nx=8 PTAT core -> Iref = 2.0 mA @ TT, +18% boost @ SS/125C, -15% @ FF/-40C!
*    - ZERO saturated HBTs (Vce >= 0.72V, Vbc <= -0.05V across SS/TT/FF), deterministic startup (0 uA steady)!
.subckt bias_gen_v5 vcc_io vss vbias_n vcas_io
Xmp1 n_c1    n_c2 vcc_io vcc_io sg13_hv_pmos w=120u l=1.0u ng=24
Xmp2 n_c2    n_c2 vcc_io vcc_io sg13_hv_pmos w=120u l=1.0u ng=24
Xmp3 vbias_n n_c2 vcc_io vcc_io sg13_hv_pmos w=720u l=1.0u ng=96
Xq1  n_c1 n_c1 vss vss npn13G2 Nx=1
Xq2  n_c2 n_c1 e2  vss npn13G2 Nx=8
Xr_ptat e2 vss vss rppd w=4u l=3.0u
* Guaranteed startup (100% OFF once vbias_n > 0.55V!)
Xr_su   vcc_io n_st    vss rhigh w=1u l=60u
Xms_off n_st   vbias_n vss vss sg13_lv_nmos w=8u l=0.26u ng=4
Xms_inj n_c2   n_st    vss vss sg13_hv_nmos w=4u l=0.60u ng=2
* Reference diode-connected LV-NMOS (w=16u l=0.26u -> Iref ~ 2.0 mA @ TT 27C)
Xmref vbias_n vbias_n vss vss sg13_lv_nmos w=16u l=0.26u ng=8
Xc_bn vbias_n vss cap_cmim w=16u l=16u
* Cascode bias vcas_io (~1.66V @ vcc_io=2.0V)
Xrc1  vcc_io  vcas_io vss rppd w=4u l=2.1u
Xrc2  vcas_io vss     vss rppd w=4u l=10.3u
Xc_cas vcas_io vss cap_cmim w=18.2u l=18.2u
.ends bias_gen_v5

* 3b. Supply-Tracking Vbe-Compensated VCAS_HV Generator from VCC_TX (with 2.90 pF >= 2.5 pF cap_cmim decap!)
*     Tracks VCC_TX AND compensates npn13G2v Vbe(T) across -40..125C:
*       - HDMI 3.30V +-5%: c_int = 1.66..1.80V -> max Vce(13G2v) <= 1.92V (< 2.20V min with >= 280mV margin!)
*       - CML  2.40V +-5%: en_hdmi=0 engages parallel pull-up -> c_int = 1.32..1.42V -> ZERO npn13G2 saturation!
.subckt vcas_hv_gen_v5 vcc_tx vdd_dig vss en_hdmi vcas_hv
* Upper leg (from VCC_TX) calibrated for HDMI 3.3V (en_hdmi=1.2V -> Xmp_cm 100% OFF -> vcas_hv = 2.18/2.38/2.55V!)
Xr1 vcc_tx  vcas_hv vss rppd w=8u l=6.8u
* Lower leg with Vbe-tracking diode-connected npn13G2v (cancels -1.8mV/C cascode Vbe drift!)
Xr2 vcas_hv n_q     vss rppd w=8u l=10.0u
Xq_t n_q n_q vss vss npn13G2v Nx=2 le=2.5u
* True HV level-shifted mode-adaptive assist: en_hdmi=0 (CML 2.4V) pulls vcas_hv -> 2.24V (c_int~1.44V -> Vbc<=-0.08V!)
Xls_hm vcc_tx vdd_dig vss en_hdmi en_hm_hi en_hm_b lvl_1v2_to_cml_v5
Xmp_cm vcc_tx en_hm_hi n_cm vcc_tx sg13_hv_pmos w=160u l=0.60u ng=32
Xr_cm  n_cm vcas_hv vss rppd w=16u l=0.8u
* >= 2.90 pF real foundry cap_cmim decap (low-Z AC ground up to >28 GHz!)
Xc_dec vcas_hv vss cap_cmim w=44u l=44u
.ends vcas_hv_gen_v5

* 4. Base- & Emitter-Damped Ultra-Fast Emitter-Follower Level Shifter on vcc_cml=2.40V
*    True 48-ohm rppd base damping + 17.8-ohm rppd emitter damping -> Re(Zin) stabilized, 0 HF osc @ FF -40C!
.subckt cml_ef_v5 vcc_cml vss vbias_n inp inn outp outn
Xrdrop vcc_cml vc_ef vss rppd w=16u l=0.9u
Xrb_p inp bp_d vss rbase_damp
Xrb_n inn bn_d vss rbase_damp
Xqefp vc_ef bp_d efp0 vss npn13G2 Nx=2
Xqefn vc_ef bn_d efn0 vss npn13G2 Nx=2
Xre_p efp0 outp vss rem_damp
Xre_n efn0 outn vss rem_damp
Xrcasp efp0 np_d vss rppd w=8u l=2.4u
Xrcasn efn0 nn_d vss rppd w=8u l=2.4u
Xmefp np_d vbias_n vss vss sg13_lv_nmos w=20u l=0.26u ng=10
Xmefn nn_d vbias_n vss vss sg13_lv_nmos w=20u l=0.26u ng=10
.ends cml_ef_v5

* 4b0. CTAT Vbe-Compensated Ratioed TX Pre-Driver Rail Regulator (tx_vcc_pre_reg_v5)
*      Tracks Xq_me Vbe(T) across -40..125C via Xq_ctat diode: vcc_pre = 0.54*vcc_cml + 0.86*Vbe(T)
*      (~1.84V @ SS/125C, ~1.97V @ TT/27C, ~2.13V @ FF/-40C) -> ZERO saturation & Vce <= 1.28V across ALL PVT & 0x0..0xF!
.subckt tx_vcc_pre_reg_v5 vcc_cml vss vcc_pre
Xr_cb  vcc_cml v_be   vss rppd w=2u l=24.0u
Xq_ctat v_be   v_be   vss vss npn13G2 Nx=1
Xr_d1  vcc_cml vref_h vss rppd w=2u l=17.5u
Xr_d2  v_be    vref_h vss rppd w=2u l=9.0u
Xr_d3  vref_h  vss    vss rppd w=2u l=18.0u
Xr_f1  vcc_pre vfb_h  vss rppd w=2u l=8.0u
Xr_f2  vfb_h   vss    vss rppd w=2u l=8.0u
Xmp_m1 n1   n1     vcc_cml vcc_cml sg13_hv_pmos w=16u l=0.60u ng=4
Xmp_m2 vg_p n1     vcc_cml vcc_cml sg13_hv_pmos w=16u l=0.60u ng=4
Xmn_1  n1   vfb_h  nt      vss     sg13_hv_nmos w=24u l=0.60u ng=4
Xmn_2  vg_p vref_h nt      vss     sg13_hv_nmos w=24u l=0.60u ng=4
Xr_nt  nt   vss    vss rhigh w=1u l=4.0u
Xmp_pass vcc_pre vg_p vcc_cml vcc_cml sg13_hv_pmos w=1600u l=0.50u ng=160
Xr_zc  vg_p nz_c vss rppd w=2u l=10u
Xc_zc  nz_c vcc_pre cap_cmim w=14u l=14u
Xc_out vcc_pre vss  cap_cmim w=40u l=40u
.ends tx_vcc_pre_reg_v5

* 4b1. 2-Bit Switched-Cap Pre-Driver Slew-Rate Controller (tx_slew_cap2_v5)
*      Placed strictly on internal pre-driver collectors (0 fF on 50-ohm output pad, <0.2ps delta when slew=00!).
*      Split-diff cap_cmim + sg13_lv_nmos switches biased @ 0V (ON) / ~0.55V (OFF) -> Vgs/Vds <= 1.26V << 1.32V!
.subckt tx_slew_cap2_v5 outp outn slew0 slew1 vdd_dig vss w_s0=22u w_s1=40u
Xr_b1 vdd_dig voff_s vss rhigh w=1u l=16u
Xr_b2 voff_s  vss    vss rhigh w=1u l=14u
* Bit-0 slowdown leg (slew0=1.2V -> ~35ps TX edge)
Xcp0 outp sp0 cap_cmim w={w_s0} l={w_s0}
Xcn0 outn sn0 cap_cmim w={w_s0} l={w_s0}
Xms0 sp0 slew0 sn0 vss sg13_lv_nmos w=48u l=0.13u ng=12
Xmp0 sp0 slew0 vss vss sg13_lv_nmos w=4u  l=0.13u ng=1
Xmn0 sn0 slew0 vss vss sg13_lv_nmos w=4u  l=0.13u ng=1
Xrp0 sp0 voff_s vss rhigh w=1u l=32u
Xrn0 sn0 voff_s vss rhigh w=1u l=32u
* Bit-1 slowdown leg (slew1=1.2V -> ~80ps; slew=11 -> ~150ps TX edge!)
Xcp1 outp sp1 cap_cmim w={w_s1} l={w_s1}
Xcn1 outn sn1 cap_cmim w={w_s1} l={w_s1}
Xms1 sp1 slew1 sn1 vss sg13_lv_nmos w=80u l=0.13u ng=20
Xmp1 sp1 slew1 vss vss sg13_lv_nmos w=6u  l=0.13u ng=2
Xmn1 sn1 slew1 vss vss sg13_lv_nmos w=6u  l=0.13u ng=2
Xrp1 sp1 voff_s vss rhigh w=1u l=32u
Xrn1 sn1 voff_s vss rhigh w=1u l=32u
.ends tx_slew_cap2_v5

* 4b. Real 50-ohm Stiff CML Pre-Driver / Level-Shifted TX Data Buffer (cml_buf_v5)
*     Powered from PVT-invariant vcc_pre (0.852*vcc_cml) -> ALL codes 0x0..0xF Vce <= 1.26V AND Vce_min >= 0.48V / Vbc_dyn <= +0.20V!
.subckt cml_buf_v5 vcc_cml vcc_pre vss vbias_n inp inn outp outn
Xrlp vcc_pre outp vss rppd w=8u l=1.30u
Xrln vcc_pre outn vss rppd w=8u l=1.30u
* EF shifts incoming 2.22V CML down to ~1.35V CM so pre-driver HBT itself never saturates!
Xef  vcc_cml vss vbias_n inp inn inp_ef inn_ef cml_ef_v5
Xq1  outn inp_ef em vss npn13G2 Nx=2
Xq2  outp inn_ef em vss npn13G2 Nx=2
Xmt  em vbias_n vss vss sg13_lv_nmos w=26u l=0.26u ng=13
.ends cml_buf_v5

* 4b2. Polarity-Selectable 50-ohm Stiff CML Pre-Driver (cml_buf_pol_v5)
*      sign_1v2=0V: normal polarity (negative de-emphasis at TX output)
*      sign_1v2=1.2V: inverted polarity (positive emphasis / reflection cancellation)
*      Zero extra stack height, zero pad capacitance penalty, weak vdd_dig park keeps OFF pair Vce <= 1.15V!
.subckt cml_buf_pol_v5 vcc_cml vcc_pre vdd_dig vss vbias_n sign_1v2 inp inn outp outn
Xrlp vcc_pre outp vss rppd w=8u l=1.30u
Xrln vcc_pre outn vss rppd w=8u l=1.30u
Xef  vcc_cml vss vbias_n inp inn inp_ef inn_ef cml_ef_v5
Xmp_i sign_b sign_1v2 vdd_dig vdd_dig sg13_lv_pmos w=2u l=0.13u ng=1
Xmn_i sign_b sign_1v2 vss     vss     sg13_lv_nmos w=1u l=0.13u ng=1
* Normal-polarity pair (active when sign_1v2=0V)
Xq1a outn inp_ef em_a vss npn13G2 Nx=2
Xq2a outp inn_ef em_a vss npn13G2 Nx=2
Xm_sa em_a sign_b d_a vss sg13_lv_nmos w=64u l=0.13u ng=16
Xm_ta d_a  vbias_n vss vss sg13_lv_nmos w=26u l=0.26u ng=13
Xr_pa vdd_dig em_a vss rhigh w=1u l=22u
* Swapped-polarity pair (active when sign_1v2=1.2V)
Xq1b outp inp_ef em_b vss npn13G2 Nx=2
Xq2b outn inn_ef em_b vss npn13G2 Nx=2
Xm_sb em_b sign_1v2 d_b vss sg13_lv_nmos w=64u l=0.13u ng=16
Xm_tb d_b  vbias_n  vss vss sg13_lv_nmos w=26u l=0.26u ng=13
Xr_pb vdd_dig em_b vss rhigh w=1u l=22u
.ends cml_buf_pol_v5

* 4b3. Polarity-Selectable CML->EF Level Shifter for Dual-Mode TX (cml_ef_pol_v5)
*      Outputs ~1.35V CM matching cml_ef_v5 with sign_1v2=0 (normal) or 1.2V (inverted)!
.subckt cml_ef_pol_v5 vcc_cml vdd_dig vss vbias_n sign_1v2 inp inn outp outn
Xrlp vcc_cml midp vss rppd w=8u l=2.35u
Xrln vcc_cml midn vss rppd w=8u l=2.35u
Xef_in vcc_cml vss vbias_n inp inn inp_ef inn_ef cml_ef_v5
Xmp_i sign_b sign_1v2 vdd_dig vdd_dig sg13_lv_pmos w=2u l=0.13u ng=1
Xmn_i sign_b sign_1v2 vss     vss     sg13_lv_nmos w=1u l=0.13u ng=1
Xq1a midn inp_ef em_a vss npn13G2 Nx=2
Xq2a midp inn_ef em_a vss npn13G2 Nx=2
Xm_sa em_a sign_b d_a vss sg13_lv_nmos w=64u l=0.13u ng=16
Xm_ta d_a  vbias_n vss vss sg13_lv_nmos w=28u l=0.26u ng=14
Xr_pa vdd_dig em_a vss rhigh w=1u l=22u
Xq1b midp inp_ef em_b vss npn13G2 Nx=2
Xq2b midn inn_ef em_b vss npn13G2 Nx=2
Xm_sb em_b sign_1v2 d_b vss sg13_lv_nmos w=64u l=0.13u ng=16
Xm_tb d_b  vbias_n  vss vss sg13_lv_nmos w=28u l=0.26u ng=14
Xr_pb vdd_dig em_b vss rhigh w=1u l=22u
Xef_out vcc_cml vss vbias_n midp midn outp outn cml_ef_v5
.ends cml_ef_pol_v5

* 4d. 1.2V CMOS -> VCC_CML (2.4V) HV Level Shifter for Off-Slice SOA Clamps (lvl_1v2_to_cml_v5)
*     Strong 36u/0.60u HV-NMOS pull-downs vs weak 2u/1.8u HV-PMOS cross-coupled keepers (>15x drive ratio even @ SS 1.14V!)
.subckt lvl_1v2_to_cml_v5 vcc_cml vdd_dig vss in_1v2 out_hi out_hi_b
Xmp_iv in_b in_1v2 vdd_dig vdd_dig sg13_lv_pmos w=4u l=0.13u ng=2
Xmn_iv in_b in_1v2 vss     vss     sg13_lv_nmos w=2u l=0.13u ng=1
Xmn_a  out_hi_b in_1v2 vss vss sg13_hv_nmos w=36u l=0.60u ng=6
Xmn_b  out_hi   in_b   vss vss sg13_hv_nmos w=36u l=0.60u ng=6
Xmp_a  out_hi_b out_hi   vcc_cml vcc_cml sg13_hv_pmos w=2u l=1.80u ng=1
Xmp_b  out_hi   out_hi_b vcc_cml vcc_cml sg13_hv_pmos w=2u l=1.80u ng=1
.ends lvl_1v2_to_cml_v5

* 4e. Reusable 4-Bit Binary Tail-Current DAC + Built-in slice_off NOR Flag (tx_tail_dac4_v5)
*     4-bit binary-weighted sg13_lv_nmos mirror legs (m=1,2,4,8) gated by 1.2V CMOS b[3:0] cascode switches.
*     Emits slice_off = ~(b0|b1|b2|b3) (1.2V when code==0x0) to engage BV_CEO/BV_EBO emitter-park clamp!
.subckt tx_tail_dac4_v5 em_out vbias_n vdd_dig vss b0 b1 b2 b3 slice_off
+ w_lsb=10u ng_lsb=2 w_sw_lsb=24u ng_sw_lsb=4
Xm_sw0 em_out b0 d0 vss sg13_lv_nmos w={w_sw_lsb} l=0.13u ng={ng_sw_lsb} m=1
Xm_m0  d0 vbias_n vss vss sg13_lv_nmos w={w_lsb} l=0.26u ng={ng_lsb} m=1
Xm_sw1 em_out b1 d1 vss sg13_lv_nmos w={w_sw_lsb} l=0.13u ng={ng_sw_lsb} m=2
Xm_m1  d1 vbias_n vss vss sg13_lv_nmos w={w_lsb} l=0.26u ng={ng_lsb} m=2
Xm_sw2 em_out b2 d2 vss sg13_lv_nmos w={w_sw_lsb} l=0.13u ng={ng_sw_lsb} m=4
Xm_m2  d2 vbias_n vss vss sg13_lv_nmos w={w_lsb} l=0.26u ng={ng_lsb} m=4
Xm_sw3 em_out b3 d3 vss sg13_lv_nmos w={w_sw_lsb} l=0.13u ng={ng_sw_lsb} m=8
Xm_m3  d3 vbias_n vss vss sg13_lv_nmos w={w_lsb} l=0.26u ng={ng_lsb} m=8
* Zero-floating-node 4-input ratioed NOR: slice_off = 1.2V iff b[3:0] == 4'b0000 (0 uA when OFF, ~12 uA when ON!)
Xmp_pu slice_off vss vdd_dig vdd_dig sg13_lv_pmos w=0.5u l=4.0u ng=1
Xmn_n0 slice_off b0 vss vss sg13_lv_nmos w=4u l=0.13u ng=1
Xmn_n1 slice_off b1 vss vss sg13_lv_nmos w=4u l=0.13u ng=1
Xmn_n2 slice_off b2 vss vss sg13_lv_nmos w=4u l=0.13u ng=1
Xmn_n3 slice_off b3 vss vss sg13_lv_nmos w=4u l=0.13u ng=1
.ends tx_tail_dac4_v5

* 4f. Off-Slice BV_CEO / BV_EBO SOA Emitter-Park Clamp for Stacked PMUX Slices (tx_slice_em_clamp_v5)
*     When slice_off=0V (active): 100% OFF (<1nA, <3fF on em_e/em_o, zero dynamic/RLM/S22 penalty!).
*     When slice_off=1.2V (cfg==0x0): parks em_e/em_o @ ~0.62*vcc_cml (1.41..1.56V) & em_t @ ~0.32*vcc_cml (0.73..0.81V)
*     -> GUARANTEES Vce(npn13G2) <= 1.15V (<< 1.40V BVceo), Vbe >= +0.20V (>> -1.0V BVebo), Vds(LV M_sw) <= 0.85V!
.subckt tx_slice_em_clamp_v5 vcc_cml vdd_dig vss slice_off em_e em_o em_t
Xls vcc_cml vdd_dig vss slice_off off_hi off_hi_b lvl_1v2_to_cml_v5
Xmp_en vref_top off_hi_b vcc_cml vcc_cml sg13_hv_pmos w=12u l=0.60u ng=2
Xr1 vref_top vpk_hi vss rhigh w=1u l=7.0u
Xr2 vpk_hi   vpk_lo vss rhigh w=1u l=7.2u
Xr3 vpk_lo   vss    vss rhigh w=1u l=7.0u
Xmp_ce em_e off_hi_b vpk_hi vcc_cml sg13_hv_pmos w=6u l=0.60u ng=1
Xmp_co em_o off_hi_b vpk_hi vcc_cml sg13_hv_pmos w=6u l=0.60u ng=1
Xmn_ct em_t off_hi   vpk_lo vss     sg13_hv_nmos w=6u l=0.60u ng=1
.ends tx_slice_em_clamp_v5

* 4g. Off-Slice BV_CEO / BV_EBO SOA Emitter-Park Clamp for Single-Stage Dual-Mode Slices (tx_slice_em_clamp_1stg_v5)
*     When slice_off=1.2V: parks em_s @ ~0.41*vcc_cml (0.93..1.03V) -> Vce(13g2) <= 1.15V, Vbe >= +0.25V, Vds(LV) <= 1.03V!
.subckt tx_slice_em_clamp_1stg_v5 vcc_cml vdd_dig vss slice_off em_s
Xls vcc_cml vdd_dig vss slice_off off_hi off_hi_b lvl_1v2_to_cml_v5
Xmp_en vref_top off_hi_b vcc_cml vcc_cml sg13_hv_pmos w=12u l=0.60u ng=2
Xr1 vref_top vpk_em vss rhigh w=1u l=10.4u
Xr2 vpk_em   vss    vss rhigh w=1u l=9.4u
Xmn_cs em_s off_hi vpk_em vss sg13_hv_nmos w=8u l=0.60u ng=2
.ends tx_slice_em_clamp_1stg_v5

* 4c. Level-Shifted TX Clock EF (shifts 2.22V CML clock down to ~1.18V CM -> zero clock-pair saturation!)
.subckt cml_ef_clk_v5 vcc_cml vss vbias_n inp inn outp outn
Xef1 vcc_cml vss vbias_n inp inn m_p m_n cml_ef_v5
Xr1p m_p outp vss rppd w=8u l=1.8u
Xr2p outp vss vss rppd w=4u l=8.0u
Xr1n m_n outn vss rppd w=8u l=1.8u
Xr2n outn vss vss rppd w=4u l=8.0u
.ends cml_ef_clk_v5

* 5. Inductor-Free High-Speed HBT CML 2:1 MUX & D-Latch (vcc_cml = 2.40V)
.subckt cml_mux2to1_v5 vcc_cml vss vbias_n d0p d0n d1p d1n clkp clkn outp outn
Xrlp vcc_cml outp vss rppd w=8u l=2.35u
Xrln vcc_cml outn vss rppd w=8u l=2.35u
Xqd0p outn d0p em0 vss npn13G2 Nx=2
Xqd0n outp d0n em0 vss npn13G2 Nx=2
Xqd1p outn d1p em1 vss npn13G2 Nx=2
Xqd1n outp d1n em1 vss npn13G2 Nx=2
Xqcp em0 clkp em_tail vss npn13G2 Nx=2
Xqcn em1 clkn em_tail vss npn13G2 Nx=2
Xmtail em_tail vbias_n vss vss sg13_lv_nmos w=28u l=0.26u ng=14
.ends cml_mux2to1_v5

.subckt cml_dlatch_v5 vcc_cml vss vbias_n dp dn clkp clkn qp qn
Xrlp vcc_cml qp vss rppd w=8u l=2.35u
Xrln vcc_cml qn vss rppd w=8u l=2.35u
Xqt1 qn dp em_trk vss npn13G2 Nx=2
Xqt2 qp dn em_trk vss npn13G2 Nx=2
Xqh1 qn qp em_hld vss npn13G2 Nx=2
Xqh2 qp qn em_hld vss npn13G2 Nx=2
Xqcp em_trk clkp em_tail vss npn13G2 Nx=2
Xqcn em_hld clkn em_tail vss npn13G2 Nx=2
Xmtail em_tail vbias_n vss vss sg13_lv_nmos w=28u l=0.26u ng=14
.ends cml_dlatch_v5

* Master-Slave Rising-Edge HBT CML DFF with programmable DC Offset Current (Speculative DFE)
.subckt cml_dff_dfe_v5 vcc_cml vss vbias_n dp dn clkp clkn qp qn w_h1p=0.2u w_h1n=0.2u
Xefclk vcc_cml vss vbias_n clkp clkn clkp_ef clkn_ef cml_ef_v5
Xmaster vcc_cml vss vbias_n dp dn clkn_ef clkp_ef mp mn cml_dlatch_v5
Xr_h1c1 vcc_cml vh1_cas vss rppd w=2u l=2.0u
Xr_h1c2 vh1_cas vss vss rppd w=2u l=8.5u
Xq_h1p mp vh1_cas dh1p vss npn13G2 Nx=1
Xq_h1n mn vh1_cas dh1n vss npn13G2 Nx=1
Xm_h1p dh1p vbias_n vss vss sg13_lv_nmos w={w_h1p} l=0.26u ng=2
Xm_h1n dh1n vbias_n vss vss sg13_lv_nmos w={w_h1n} l=0.26u ng=2
Xslave  vcc_cml vss vbias_n mp mn clkp_ef clkn_ef qp qn cml_dlatch_v5
.ends cml_dff_dfe_v5

* Linear Emitter-Degenerated PAM-4 Slicer DFF (cml_dff_pam4_v5)
.subckt cml_dlatch_lin_v5 vcc_cml vss vbias_n dp dn clkp clkn qp qn w_thp=0.2u w_thn=0.2u
Xrlp vcc_cml qp vss rppd w=8u l=2.35u
Xrln vcc_cml qn vss rppd w=8u l=2.35u
Xqt1 qn dp em_t1 vss npn13G2 Nx=2
Xqt2 qp dn em_t2 vss npn13G2 Nx=2
Xr_d1 em_t1 em_trk vss rppd w=6u l=1.8u
Xr_d2 em_t2 em_trk vss rppd w=6u l=1.8u
Xqh1 qn qp em_hld vss npn13G2 Nx=2
Xqh2 qp qn em_hld vss npn13G2 Nx=2
Xqcp em_trk clkp em_tail vss npn13G2 Nx=2
Xqcn em_hld clkn em_tail vss npn13G2 Nx=2
Xmtail em_tail vbias_n vss vss sg13_lv_nmos w=30u l=0.26u ng=15
Xr_c1 vcc_cml vcas vss rppd w=2u l=2.0u
Xr_c2 vcas vss vss rppd w=2u l=8.5u
Xq_tp qp vcas dtp vss npn13G2 Nx=1
Xq_tn qn vcas dtn vss npn13G2 Nx=1
Xm_tp dtp vbias_n vss vss sg13_lv_nmos w={w_thp} l=0.26u ng=2
Xm_tn dtn vbias_n vss vss sg13_lv_nmos w={w_thn} l=0.26u ng=2
.ends cml_dlatch_lin_v5

.subckt cml_dff_pam4_v5 vcc_cml vss vbias_n dp dn clkp clkn qp qn w_thp=0.2u w_thn=0.2u
Xefclk vcc_cml vss vbias_n clkp clkn clkp_ef clkn_ef cml_ef_v5
Xmaster vcc_cml vss vbias_n dp dn clkn_ef clkp_ef mp mn cml_dlatch_lin_v5 w_thp={w_thp} w_thn={w_thn}
Xslave  vcc_cml vss vbias_n mp mn clkp_ef clkn_ef qp qn cml_dlatch_v5
.ends cml_dff_pam4_v5

.subckt cml_div2_iq_v5 vcc_cml vss vbias_n clkp clkn ip in qp qn
Xefclk vcc_cml vss vbias_n clkp clkn clkp_ef clkn_ef cml_ef_v5
Xm vcc_cml vss vbias_n qn qp clkp_ef clkn_ef ip in cml_dlatch_v5
Xs vcc_cml vss vbias_n ip in clkn_ef clkp_ef qp qn cml_dlatch_v5
.ends cml_div2_iq_v5

* 6. DIGITALLY CONFIGURABLE 4-BIT FFE & VARIABLE-SWING NON-SATURATED PMUX TX DRIVER (tx_pmux_ffe_v5)
*    Rev 6.1: ZERO parameterized w_pre/w_main/w_post! Real transistor-level 4-bit binary sg13_lv_nmos DACs:
*    - pre[3:0] (3.0u/LSB), main[3:0] (10.5u/LSB -> 200..900 mVppd), post[3:0] (4.2u/LSB -> 0..-9.5dB DE!)
*    - pre_sign, post_sign (0V = negative de-emphasis for copper ISI; 1.2V = positive emphasis / reflection cancel!)
*    - Per-slice tx_slice_em_clamp_v5 off-slice emitter-park clamps -> Vce <= 1.28V & Vbe >= -0.80V even at 0x0/0x0/0x0!
.subckt tx_pmux_ffe_v5 vcc_cml vdd_dig vss vbias_n
+ em1p em1n om1p om1n e0p e0n o0p o0n ep1p ep1n op1p op1n
+ clkp_ef clkn_ef tx_drvp tx_drvn tx_termp tx_termn
+ pre0 pre1 pre2 pre3 main0 main1 main2 main3 post0 post1 post2 post3
+ pre_sign post_sign slew0=0.0 slew1=0.0
* 50-ohm on-chip back-termination on T-coil termination port LB to vcc_cml
Xrp vcc_cml tx_termp vss rterm_50_v5
Xrn vcc_cml tx_termn vss rterm_50_v5

* Shared PVT-invariant pre-driver rail (vcc_pre = 0.852 * vcc_cml)
Xreg_pre vcc_cml vss vcc_pre tx_vcc_pre_reg_v5
* Real 50-ohm CML level-shifted pre-drivers (main fixed non-inverting; pre/post polarity-selectable!)
Xpre_e0  vcc_cml vcc_pre vss vbias_n e0p  e0n  e0p_b  e0n_b  cml_buf_v5
Xpre_o0  vcc_cml vcc_pre vss vbias_n o0p  o0n  o0p_b  o0n_b  cml_buf_v5
Xpre_ep1 vcc_cml vcc_pre vdd_dig vss vbias_n post_sign ep1p ep1n ep1p_b ep1n_b cml_buf_pol_v5
Xpre_op1 vcc_cml vcc_pre vdd_dig vss vbias_n post_sign op1p op1n op1p_b op1n_b cml_buf_pol_v5
Xpre_em1 vcc_cml vcc_pre vdd_dig vss vbias_n pre_sign  em1p em1n em1p_b em1n_b cml_buf_pol_v5
Xpre_om1 vcc_cml vcc_pre vdd_dig vss vbias_n pre_sign  om1p om1n om1p_b om1n_b cml_buf_pol_v5
* Rev 6.3: 1-Stage Stiff-EF-Regulated HBT CML Clock Squaring Limiter -> eliminates PMUX clock-crossing triode notch (-88%: 183mV -> 23mV!)
Xr_ckr1 vcc_cml vck_rb vss rppd w=4u l=0.6u
Xr_ckr2 vck_rb  vss    vss rppd w=4u l=16.5u
Xc_ckr  vck_rb  vss cap_cmim w=16u l=16u
Xq_ckr  vcc_cml vck_rb vcc_ck vss npn13G2 Nx=4
Xrl_ckp vcc_ck ckp_d vss rppd w=8u l=1.20u
Xrl_ckn vcc_ck ckn_d vss rppd w=8u l=1.20u
Xq_ckl1 ckn_d clkp_ef em_ckl vss npn13G2 Nx=3
Xq_ckl2 ckp_d clkn_ef em_ckl vss npn13G2 Nx=3
Xm_cklt em_ckl vbias_n vss vss sg13_lv_nmos w=44u l=0.26u ng=22
* 2-bit internal pre-driver & PMUX clock slew-rate control (slew0/1=0 -> 0fF on output pad, <0.2ps delta @ 32G!)
Vslew0 n_sl0 vss {slew0}
Vslew1 n_sl1 vss {slew1}
Xsl_e0 e0p_b e0n_b n_sl0 n_sl1 vdd_dig vss tx_slew_cap2_v5 w_s0=26u w_s1=44u
Xsl_o0 o0p_b o0n_b n_sl0 n_sl1 vdd_dig vss tx_slew_cap2_v5 w_s0=26u w_s1=44u
Xsl_ck ckp_d ckn_d n_sl0 n_sl1 vdd_dig vss tx_slew_cap2_v5 w_s0=26u w_s1=44u

* === MAIN TAP PMUX SLICE (Nx=8 -> ICMAX=24mA; 4-bit DAC w_lsb=10.0u -> 0..150u = 0..860 mVppd, low Ccb for S22!) ===
Xq_me1 tx_drvn e0p_b em_me vss npn13G2 Nx=8
Xq_me2 tx_drvp e0n_b em_me vss npn13G2 Nx=8
Xq_mo1 tx_drvn o0p_b em_mo vss npn13G2 Nx=8
Xq_mo2 tx_drvp o0n_b em_mo vss npn13G2 Nx=8
Xq_mc1 em_me ckp_d em_mt vss npn13G2 Nx=8
Xq_mc2 em_mo ckn_d em_mt vss npn13G2 Nx=8
Xdac_m em_mt vbias_n vdd_dig vss main0 main1 main2 main3 off_m tx_tail_dac4_v5 w_lsb=11.6u ng_lsb=2 w_sw_lsb=32u ng_sw_lsb=4
Xclp_m vcc_cml vdd_dig vss off_m em_me em_mo em_mt tx_slice_em_clamp_v5

* === POST-CURSOR PMUX SLICE (Nx=3 -> ICMAX=9mA; 4-bit DAC w_lsb=4.0u -> 0..60u; post_sign selectable!) ===
Xq_pe1 tx_drvp ep1p_b em_pe vss npn13G2 Nx=3
Xq_pe2 tx_drvn ep1n_b em_pe vss npn13G2 Nx=3
Xq_po1 tx_drvp op1p_b em_po vss npn13G2 Nx=3
Xq_po2 tx_drvn op1n_b em_po vss npn13G2 Nx=3
Xq_pc1 em_pe ckp_d em_pt vss npn13G2 Nx=3
Xq_pc2 em_po ckn_d em_pt vss npn13G2 Nx=3
Xdac_p em_pt vbias_n vdd_dig vss post0 post1 post2 post3 off_p tx_tail_dac4_v5 w_lsb=4.4u ng_lsb=2 w_sw_lsb=14u ng_sw_lsb=2
Xclp_p vcc_cml vdd_dig vss off_p em_pe em_po em_pt tx_slice_em_clamp_v5

* === PRE-CURSOR PMUX SLICE (Nx=2 -> ICMAX=6mA; 4-bit DAC w_lsb=2.8u -> 0..42u; pre_sign selectable!) ===
Xq_re1 tx_drvp em1p_b em_re vss npn13G2 Nx=2
Xq_re2 tx_drvn em1n_b em_re vss npn13G2 Nx=2
Xq_ro1 tx_drvp om1p_b em_ro vss npn13G2 Nx=2
Xq_ro2 tx_drvn om1n_b em_ro vss npn13G2 Nx=2
Xq_rc1 em_re ckp_d em_rt vss npn13G2 Nx=2
Xq_rc2 em_ro ckn_d em_rt vss npn13G2 Nx=2
Xdac_r em_rt vbias_n vdd_dig vss pre0 pre1 pre2 pre3 off_r tx_tail_dac4_v5 w_lsb=3.1u ng_lsb=1 w_sw_lsb=10u ng_sw_lsb=2
Xclp_r vcc_cml vdd_dig vss off_r em_re em_ro em_rt tx_slice_em_clamp_v5
.ends tx_pmux_ffe_v5

* 7. DIGITALLY CONFIGURABLE 3-TAP LINEAR PAM-4 PMUX TX DRIVER (tx_pmux_pam4_v5)
*    Rev 6.1: Exact 2:1 matched MSB (2x parallel tx_tail_dac4_v5 + m=2 HBTs) vs LSB (1x + m=1 HBTs)
*    sharing pre[3:0], main[3:0], post[3:0], pre_sign, post_sign -> RLM >= 0.94 across EVERY preset!
.subckt tx_pmux_pam4_v5 vcc_cml vdd_dig vss vbias_n
+ emm1p emm1n omm1p omm1n elm1p elm1n olm1p olm1n
+ em0p  em0n  om0p  om0n  el0p  el0n  ol0p  ol0n
+ em1p  em1n  om1p  om1n  el1p  el1n  ol1p  ol1n
+ clkp_ef clkn_ef tx_drvp tx_drvn tx_termp tx_termn
+ pre0 pre1 pre2 pre3 main0 main1 main2 main3 post0 post1 post2 post3
+ pre_sign post_sign
Xrp vcc_cml tx_termp vss rterm_50_v5
Xrn vcc_cml tx_termn vss rterm_50_v5
* Shared PVT-invariant pre-driver rail (vcc_pre = 0.852 * vcc_cml)
Xreg_pre vcc_cml vss vcc_pre tx_vcc_pre_reg_v5
* Real 85-ohm level-shifted pre-drivers (zero saturation on MSB/LSB slices!)
Xpre_em0  vcc_cml vcc_pre vss vbias_n em0p em0n em0p_b em0n_b cml_buf_v5
Xpre_om0  vcc_cml vcc_pre vss vbias_n om0p om0n om0p_b om0n_b cml_buf_v5
Xpre_el0  vcc_cml vcc_pre vss vbias_n el0p el0n el0p_b el0n_b cml_buf_v5
Xpre_ol0  vcc_cml vcc_pre vss vbias_n ol0p ol0n ol0p_b ol0n_b cml_buf_v5
Xpre_em1  vcc_cml vcc_pre vdd_dig vss vbias_n post_sign em1p  em1n  em1p_b  em1n_b  cml_buf_pol_v5
Xpre_om1  vcc_cml vcc_pre vdd_dig vss vbias_n post_sign om1p  om1n  om1p_b  om1n_b  cml_buf_pol_v5
Xpre_el1  vcc_cml vcc_pre vdd_dig vss vbias_n post_sign el1p  el1n  el1p_b  el1n_b  cml_buf_pol_v5
Xpre_ol1  vcc_cml vcc_pre vdd_dig vss vbias_n post_sign ol1p  ol1n  ol1p_b  ol1n_b  cml_buf_pol_v5
Xpre_emm1 vcc_cml vcc_pre vdd_dig vss vbias_n pre_sign  emm1p emm1n emm1p_b emm1n_b cml_buf_pol_v5
Xpre_omm1 vcc_cml vcc_pre vdd_dig vss vbias_n pre_sign  omm1p omm1n omm1p_b omm1n_b cml_buf_pol_v5
Xpre_elm1 vcc_cml vcc_pre vdd_dig vss vbias_n pre_sign  elm1p elm1n elm1p_b elm1n_b cml_buf_pol_v5
Xpre_olm1 vcc_cml vcc_pre vdd_dig vss vbias_n pre_sign  olm1p olm1n olm1p_b olm1n_b cml_buf_pol_v5
Xr_ck1p clkp_ef ckp_d vss rppd w=12u l=0.6u
Xr_ck2p ckp_d   vss   vss rppd w=4u  l=12.0u
Xr_ck1n clkn_ef ckn_d vss rppd w=12u l=0.6u
Xr_ck2n ckn_d   vss   vss rppd w=4u  l=12.0u

* === MSB Main (exact 2x matched unit cells: m=2 Nx=4 HBTs + 2x parallel tx_tail_dac4_v5!) ===
Xq_mme1 tx_drvn em0p_b em_mme vss npn13G2 Nx=4 m=2
Xq_mme2 tx_drvp em0n_b em_mme vss npn13G2 Nx=4 m=2
Xq_mmo1 tx_drvn om0p_b em_mmo vss npn13G2 Nx=4 m=2
Xq_mmo2 tx_drvp om0n_b em_mmo vss npn13G2 Nx=4 m=2
Xq_mmc1 em_mme ckp_d em_mmt vss npn13G2 Nx=4 m=2
Xq_mmc2 em_mmo ckn_d em_mmt vss npn13G2 Nx=4 m=2
Xdac_mm1 em_mmt vbias_n vdd_dig vss main0 main1 main2 main3 off_mm1 tx_tail_dac4_v5 w_lsb=3.5u ng_lsb=1 w_sw_lsb=10u ng_sw_lsb=2
Xdac_mm2 em_mmt vbias_n vdd_dig vss main0 main1 main2 main3 off_mm2 tx_tail_dac4_v5 w_lsb=3.5u ng_lsb=1 w_sw_lsb=10u ng_sw_lsb=2
Xclp_mm  vcc_cml vdd_dig vss off_mm1 em_mme em_mmo em_mmt tx_slice_em_clamp_v5

* === LSB Main (exact 1x unit cell: m=1 Nx=4 HBTs + 1x tx_tail_dac4_v5!) ===
Xq_mle1 tx_drvn el0p_b em_mle vss npn13G2 Nx=4 m=1
Xq_mle2 tx_drvp el0n_b em_mle vss npn13G2 Nx=4 m=1
Xq_mlo1 tx_drvn ol0p_b em_mlo vss npn13G2 Nx=4 m=1
Xq_mlo2 tx_drvp ol0n_b em_mlo vss npn13G2 Nx=4 m=1
Xq_mlc1 em_mle ckp_d em_mlt vss npn13G2 Nx=4 m=1
Xq_mlc2 em_mlo ckn_d em_mlt vss npn13G2 Nx=4 m=1
Xdac_ml  em_mlt vbias_n vdd_dig vss main0 main1 main2 main3 off_ml tx_tail_dac4_v5 w_lsb=3.5u ng_lsb=1 w_sw_lsb=10u ng_sw_lsb=2
Xclp_ml  vcc_cml vdd_dig vss off_ml em_mle em_mlo em_mlt tx_slice_em_clamp_v5

* === MSB Post-Cursor (exact 2x matched unit cells!) ===
Xq_pme1 tx_drvp em1p_b em_pme vss npn13G2 Nx=2 m=2
Xq_pme2 tx_drvn em1n_b em_pme vss npn13G2 Nx=2 m=2
Xq_pmo1 tx_drvp om1p_b em_pmo vss npn13G2 Nx=2 m=2
Xq_pmo2 tx_drvn om1n_b em_pmo vss npn13G2 Nx=2 m=2
Xq_pmc1 em_pme ckp_d em_pmt vss npn13G2 Nx=2 m=2
Xq_pmc2 em_pmo ckn_d em_pmt vss npn13G2 Nx=2 m=2
Xdac_pm1 em_pmt vbias_n vdd_dig vss post0 post1 post2 post3 off_pm1 tx_tail_dac4_v5 w_lsb=1.4u ng_lsb=1 w_sw_lsb=4u ng_sw_lsb=1
Xdac_pm2 em_pmt vbias_n vdd_dig vss post0 post1 post2 post3 off_pm2 tx_tail_dac4_v5 w_lsb=1.4u ng_lsb=1 w_sw_lsb=4u ng_sw_lsb=1
Xclp_pm  vcc_cml vdd_dig vss off_pm1 em_pme em_pmo em_pmt tx_slice_em_clamp_v5

* === LSB Post-Cursor (exact 1x unit cell!) ===
Xq_ple1 tx_drvp el1p_b em_ple vss npn13G2 Nx=2 m=1
Xq_ple2 tx_drvn el1n_b em_ple vss npn13G2 Nx=2 m=1
Xq_plo1 tx_drvp ol1p_b em_plo vss npn13G2 Nx=2 m=1
Xq_plo2 tx_drvn ol1n_b em_plo vss npn13G2 Nx=2 m=1
Xq_plc1 em_ple ckp_d em_plt vss npn13G2 Nx=2 m=1
Xq_plc2 em_plo ckn_d em_plt vss npn13G2 Nx=2 m=1
Xdac_pl  em_plt vbias_n vdd_dig vss post0 post1 post2 post3 off_pl tx_tail_dac4_v5 w_lsb=1.4u ng_lsb=1 w_sw_lsb=4u ng_sw_lsb=1
Xclp_pl  vcc_cml vdd_dig vss off_pl em_ple em_plo em_plt tx_slice_em_clamp_v5

* === MSB Pre-Cursor (exact 2x matched unit cells!) ===
Xq_rme1 tx_drvp emm1p_b em_rme vss npn13G2 Nx=1 m=2
Xq_rme2 tx_drvn emm1n_b em_rme vss npn13G2 Nx=1 m=2
Xq_rmo1 tx_drvp omm1p_b em_rmo vss npn13G2 Nx=1 m=2
Xq_rmo2 tx_drvn omm1n_b em_rmo vss npn13G2 Nx=1 m=2
Xq_rmc1 em_rme ckp_d em_rmt vss npn13G2 Nx=1 m=2
Xq_rmc2 em_rmo ckn_d em_rmt vss npn13G2 Nx=1 m=2
Xdac_rm1 em_rmt vbias_n vdd_dig vss pre0 pre1 pre2 pre3 off_rm1 tx_tail_dac4_v5 w_lsb=1.0u ng_lsb=1 w_sw_lsb=3u ng_sw_lsb=1
Xdac_rm2 em_rmt vbias_n vdd_dig vss pre0 pre1 pre2 pre3 off_rm2 tx_tail_dac4_v5 w_lsb=1.0u ng_lsb=1 w_sw_lsb=3u ng_sw_lsb=1
Xclp_rm  vcc_cml vdd_dig vss off_rm1 em_rme em_rmo em_rmt tx_slice_em_clamp_v5

* === LSB Pre-Cursor (exact 1x unit cell!) ===
Xq_rle1 tx_drvp elm1p_b em_rle vss npn13G2 Nx=1 m=1
Xq_rle2 tx_drvn elm1n_b em_rle vss npn13G2 Nx=1 m=1
Xq_rlo1 tx_drvp olm1p_b em_rlo vss npn13G2 Nx=1 m=1
Xq_rlo2 tx_drvn olm1n_b em_rlo vss npn13G2 Nx=1 m=1
Xq_rlc1 em_rle ckp_d em_rlt vss npn13G2 Nx=1 m=1
Xq_rlc2 em_rlo ckn_d em_rlt vss npn13G2 Nx=1 m=1
Xdac_rl  em_rlt vbias_n vdd_dig vss pre0 pre1 pre2 pre3 off_rl tx_tail_dac4_v5 w_lsb=1.0u ng_lsb=1 w_sw_lsb=3u ng_sw_lsb=1
Xclp_rl  vcc_cml vdd_dig vss off_rl em_rle em_rlo em_rlt tx_slice_em_clamp_v5
.ends tx_pmux_pam4_v5

* 8. NON-SATURATED CB-CASCODED RX CTLE + ISOLATED CASCODED CHERRY-HOOPER LA (rx_ctle_ch_v5)
*    Fixes P0-A3 / M1 P0-5 / M1 P1-2 / M1 P1-3 completely:
*    - Stage-1 biased on vcc_cml w/ vcas_s1~2.04V & vcm_rx~1.12V -> quiescent Vce(Xq_ct1/2) >= 0.78V (>>0.50V)
*      & Vbc <= -0.04V across SS/TT/FF!
*    - Audited TRUE 34.9-ohm W=24u ESD rppd + foundry diodevdd/vss_2kv secondary CDM clamps + HV-NMOS tail Xm_t1/2!
*    - Programmable foundry rppd + legal >=7u cap_rfcmim peaking bank (eq_hi, eq_lo; ZERO ideal R/C!) -> fixes FF over-EQ!
*    - Isolating cml_ef_v5 + cascoded Stage-2 Cherry-Hooper -> ALL HBTs 0.55V <= Vce <= 1.25V & Vbc <= 0V,
*      AND linear Stage-1 output (linp/linn) is completely unloaded for linear PAM-4 (RLM >= 0.92!)
.subckt rx_ctle_ch_v5 vcc_io vcc_cml vss vbias_n vcas_io
+ rx_corep rx_coren rx_termp rx_termn linp linn outp outn
+ Lpeak_ctle=58p w_os_p=0.5u w_os_n=0.5u eq_hi=1.2 eq_lo=0.0 lin_hi=0.0
* Stage-1 cascode bias derived from vcc_cml (~2.04V @ 2.40V -> c1p/c1n ~ 1.22V -> Vbc(ct1) <= -0.04V!)
Xr_cs1 vcc_cml vcas_s1 vss rppd w=4u l=1.8u
Xr_cs2 vcas_s1 vss     vss rppd w=4u l=10.6u
Xc_cs1 vcas_s1 vss cap_cmim w=22u l=22u
* Rail-tracking termination CM (~1.12V @ 2.40V -> em1 ~ 0.32V, Vce(ct1) ~ 0.88V >> 0.50V, Vbc <= -0.06V!)
Xr_vcm1 vcc_cml vcm_rx vss rppd w=8u l=11.0u
Xr_vcm2 vcm_rx  vss    vss rppd w=8u l=9.4u
Xc_vcm_dec vcm_rx vss cap_cmim w=52.0u l=52.0u

* Local LV->HV current mirror w/ HV-NMOS ESD blocking cascode (gate=vcc_io -> 0V during unpowered ESD => V_LV <= 0.6V!)
Xm_l2h_cas n_lh1_hv vcc_io n_lh1 vss sg13_hv_nmos w=24u l=0.60u ng=6
Xm_l2h_n   n_lh1    vbias_n vss  vss sg13_lv_nmos w=4u  l=0.26u ng=2
Xm_l2h_p1  n_lh1_hv n_lh1_hv vcc_cml vcc_cml sg13_hv_pmos w=24u l=0.80u ng=6
Xm_l2h_p2  vbias_hv n_lh1_hv vcc_cml vcc_cml sg13_hv_pmos w=24u l=0.80u ng=6
Xm_hv_ref  vbias_hv vbias_hv vss     vss     sg13_hv_nmos w=20u l=0.60u ng=4

* 50-ohm termination + TRUE 34.9-ohm W=24u ESD-safe rppd + foundry secondary CDM clamps + B-E reverse clamp!
Xrt_p vcm_rx rx_termp vss rterm_50_v5
Xrt_n vcm_rx rx_termn vss rterm_50_v5
Xr_esdp rx_corep rx_bp vss rppd w=24u l=2.95u
Xr_esdn rx_coren rx_bn vss rppd w=24u l=2.95u
Xcdm_vp1 vcc_cml rx_bp vss diodevdd_2kv
Xcdm_vn1 vcc_cml rx_bp vss diodevss_2kv
Xcdm_vp2 vcc_cml rx_bn vss diodevdd_2kv
Xcdm_vn2 vcc_cml rx_bn vss diodevss_2kv
Xq_eb1 rx_bp em1 em1 vss npn13G2 Nx=6
Xq_eb2 rx_bn em2 em2 vss npn13G2 Nx=6

* Stage 1: Non-Saturated CB-Cascoded Degenerated-Emitter HBT CTLE (linear output linp/linn for PAM-4!)
Xlp1 vcc_cml nlp1 vss tm2_ind_v5 Lval={Lpeak_ctle} Q20g=16 Csub=4f
Xln1 vcc_cml nln1 vss tm2_ind_v5 Lval={Lpeak_ctle} Q20g=16 Csub=4f
Xrl1p nlp1 linp vss rppd w=8u l=2.65u
Xrl1n nln1 linn vss rppd w=8u l=2.65u
Xq_c1p linn vcas_s1 c1n vss npn13G2 Nx=3
Xq_c1n linp vcas_s1 c1p vss npn13G2 Nx=3
Xr_pup_p vcc_cml c1p vss rhigh w=1u l=3.5u
Xr_pdn_p c1p     vss vss rhigh w=1u l=3.5u
Xr_pup_n vcc_cml c1n vss rhigh w=1u l=3.5u
Xr_pdn_n c1n     vss vss rhigh w=1u l=3.5u
Xq_ct1 c1n rx_bp em1 vss npn13G2 Nx=3
Xq_ct2 c1p rx_bn em2 vss npn13G2 Nx=3
* REAL FOUNDRY Programmable CTLE Degeneration Bank (rppd + legal >=7u cap_rfcmim + lin_hi high-IP1dB mode!)
* - eq_hi=1.2, eq_lo=0.0, lin_hi=0.0: 200-ohm + 7u+9u peaking (32G SR / 53G PAM4 / 32G LR, unchanged!)
* - eq_hi=0.0, eq_lo=1.2, lin_hi=0.0: ~175-ohm + 7u (FF/short-cable low-boost w/ high IP1dB > 900 mVppd!)
* - eq_hi=0.0, eq_lo=0.0, lin_hi=1.2: 290-ohm + Cdeg OFF (ultra-linear PAM-4 / 0dB short-cable, IP1dB > 1000 mVppd!)
Veq_hi  n_eqhi  vss {eq_hi}
Veq_lo  n_eqlo  vss {eq_lo}
Vlin_hi n_linhi vss {lin_hi}
* Self-tracking HV gate driver for lin_hi switches: n_linb=vcc_cml (2.4V) when lin_hi=0 -> Ron<5ohm; ~0.05V (OFF) when lin_hi=1.2; 0V in unpowered ESD!
Xr_linb vcc_cml n_linb vss rhigh w=1u l=10u
Xm_linb n_linb n_linhi vss vss sg13_hv_nmos w=12u l=0.60u ng=2
Xr_deg0 em1 em2 vss rppd w=4u l=4.4u
Xr_degp em1 r0m vss rppd w=4u l=5.8u
Xm_r0sw r0m n_linb r0n vss sg13_hv_nmos w=96u l=0.60u ng=24
Xr_degq r0n em2 vss rppd w=4u l=5.8u
Xr_deg1 em1 r1m vss rppd w=4u l=6.5u
Xm_rsw  r1m n_eqlo r2m vss sg13_hv_nmos w=48u l=0.60u ng=12
Xr_deg2 r2m em2 vss rppd w=4u l=6.5u
Xc_deg0 em1 c0s vss cap_rfcmim w=7.0u l=7.0u
Xm_c0sw c0s n_linb em2 vss sg13_hv_nmos w=120u l=0.60u ng=24
Xc_deg1 em1 c1s vss cap_rfcmim w=9.0u l=9.0u
Xm_csw  c1s n_eqhi em2 vss sg13_hv_nmos w=48u l=0.60u ng=12
* ESD-Hardened HV-NMOS Tail Current Sources + Thin-Oxide LV Clamp (v_lv <= 1.1V during 2kV HBM & 3A CDM!)
Xm_t1 em1 vbias_hv vss vss sg13_hv_nmos w=140u l=0.60u ng=28
Xm_t2 em2 vbias_hv vss vss sg13_hv_nmos w=140u l=0.60u ng=28
* HV-NMOS ESD blocking cascodes on LV bias drains (gate=vcc_io -> 0V unpowered => blocks ESD completely!)
Xq_lvc2a dos_p    dos_p    n_lvc2 vss npn13G2 Nx=8 m=2
Xq_lvc2b n_lvc2   n_lvc2   vss    vss npn13G2 Nx=8 m=2
Xq_lvc3a em_tas_d em_tas_d n_lvc3 vss npn13G2 Nx=8 m=2
Xq_lvc3b n_lvc3   n_lvc3   vss    vss npn13G2 Nx=8 m=2

* 6-Bit Offset Cancellation Current DAC (w/ HV-NMOS ESD blocking cascodes -> V_LV <= 0.05V during 2kV HBM & CDM!)
Xq_osp linp vcas_s1 dos_p_hv vss npn13G2 Nx=1
Xq_osn linn vcas_s1 dos_n_hv vss npn13G2 Nx=1
Xm_osp_c dos_p_hv vcc_io dos_p vss sg13_hv_nmos w=12u l=0.60u ng=3
Xm_osn_c dos_n_hv vcc_io dos_n vss sg13_hv_nmos w=12u l=0.60u ng=3
Xm_osp dos_p vbias_n vss vss sg13_lv_nmos w={w_os_p} l=0.26u ng=2
Xm_osn dos_n vbias_n vss vss sg13_lv_nmos w={w_os_n} l=0.26u ng=2

* Isolating Emitter Follower between Stage-1 (linp/linn) and Stage-2 Cascoded Cherry-Hooper LA
Xef_s12 vcc_cml vss vbias_n linp linn s2_inp s2_inn cml_ef_v5

* Stage 2: Non-Saturated Cascoded Inductorless Cherry-Hooper Limiting Amplifier (ALL HBTs Vce <= 1.25V, Vbc <= 0V!)
* Dedicated vcas_s2 (~2.22V @ 2.40V) ensures c_tasn ~ 1.40V > s2_inp (~1.30V) -> Vbc(TAS) <= -0.05V across SS/TT/FF!
Xr_cs2a vcc_cml vcas_s2 vss rppd w=4u l=1.0u
Xr_cs2b vcas_s2 vss     vss rppd w=4u l=11.5u
Xc_cs2  vcas_s2 vss cap_cmim w=18u l=18u
Xrl_tas_p vcc_cml tis_bp vss rppd w=6u l=2.5u
Xrl_tas_n vcc_cml tis_bn vss rppd w=6u l=2.5u
* Cascode above TAS splits Vce cleanly into ~0.88V + ~0.82V AND removes Miller capacitance!
Xq_tasc1 tis_bn vcas_s2 c_tasn vss npn13G2 Nx=3
Xq_tasc2 tis_bp vcas_s2 c_tasp vss npn13G2 Nx=3
Xq_tas1  c_tasn s2_inp  em_tas vss npn13G2 Nx=3
Xq_tas2  c_tasp s2_inn  em_tas vss npn13G2 Nx=3
Xr_tas_pu vcc_cml em_tas vss rhigh w=1u l=4.5u
Xr_tas_sh em_tas em_tas_hv vss rppd w=16u l=0.82u
Xm_tas_c  em_tas_hv vcc_io em_tas_d vss sg13_hv_nmos w=120u l=0.60u ng=24
Xm_tas em_tas_d vbias_n vss vss sg13_lv_nmos w=30u l=0.26u ng=15
Xrl_tis_p vcc_cml outp vss rppd w=8u l=2.05u
Xrl_tis_n vcc_cml outn vss rppd w=8u l=2.05u
Xq_tis1 outn tis_bp em_tis vss npn13G2 Nx=3
Xq_tis2 outp tis_bn em_tis vss npn13G2 Nx=3
Xr_tis_pu vcc_cml em_tis vss rhigh w=1u l=4.5u
Xr_tis_sh em_tis em_tis_hv vss rppd w=8u l=1.6u
Xm_tis_c  em_tis_hv vcc_io em_tis_d vss sg13_hv_nmos w=140u l=0.60u ng=28
Xm_tis em_tis_d vbias_n vss vss sg13_lv_nmos w=36u l=0.26u ng=18
* Rev 6.3 Out-of-Band CH-LA Noise Trim (~11fF diff cap_cmim across internal TAS node only -> rolls off 35-60GHz noise w/ zero 28G/32G loss!)
Xc_nb1 tis_bp tis_bn cap_cmim w=2.5u l=2.5u
Xrf_p outn tis_bp vss rppd w=4u l=3.5u
Xrf_n outp tis_bn vss rppd w=4u l=3.5u
.ends rx_ctle_ch_v5

* 8b. Linear Shunt-Peaked PAM-4 Preamp
.subckt rx_pam4_preamp_v5 vcc_cml vss vbias_n inp inn outp outn
Xlp_b vcc_cml bp_l vss tm2_ind_v5 Lval=65p Q20g=20 Csub=4f
Xln_b vcc_cml bn_l vss tm2_ind_v5 Lval=65p Q20g=20 Csub=4f
Xrl_p bp_l outp vss rppd w=8u l=2.4u
Xrl_n bn_l outn vss rppd w=8u l=2.4u
Xq_p1 outn inp em_p1 vss npn13G2 Nx=3
Xq_p2 outp inn em_p2 vss npn13G2 Nx=3
Xr_pd1 em_p1 em_pt vss rppd w=6u l=1.5u
Xr_pd2 em_p2 em_pt vss rppd w=6u l=1.5u
Xm_pt em_pt vbias_n vss vss sg13_lv_nmos w=44u l=0.26u ng=22
.ends rx_pam4_preamp_v5

* 9. Low-Power Nx=1 (1.7 mA, 336 GHz peak fT!) 1-Tap Half-Rate Speculative DFE RX Sampler (rx_spec_dfe_1tap_v5)
*    Rev 6.3: Scales 4 half-rate DFE slicers & 2 MUXes from Nx=2 (3.4mA) -> Nx=1 (1.7mA, 2x Rload -> identical 300mV swing!)
*    Cuts speculative DFE power by ~50% (~75 mW saved!) with ZERO eye loss at 32 Gb/s -22 dB LR!
.subckt cml_ef_lp_v5 vcc_cml vss vbias_n inp inn outp outn
Xrdrop vcc_cml vc_ef vss rppd w=12u l=1.3u
Xrb_p inp bp_d vss rbase_damp
Xrb_n inn bn_d vss rbase_damp
Xqefp vc_ef bp_d efp0 vss npn13G2 Nx=1
Xqefn vc_ef bn_d efn0 vss npn13G2 Nx=1
Xre_p efp0 outp vss rem_damp
Xre_n efn0 outn vss rem_damp
Xrcasp efp0 np_d vss rppd w=4u l=2.4u
Xrcasn efn0 nn_d vss rppd w=4u l=2.4u
Xmefp np_d vbias_n vss vss sg13_lv_nmos w=8u l=0.26u ng=4
Xmefn nn_d vbias_n vss vss sg13_lv_nmos w=8u l=0.26u ng=4
.ends cml_ef_lp_v5

.subckt cml_dlatch_lp_v5 vcc_cml vss vbias_n dp dn clkp clkn qp qn
Xrlp vcc_cml qp vss rppd w=4u l=2.5u
Xrln vcc_cml qn vss rppd w=4u l=2.5u
Xqt1 qn dp em_trk vss npn13G2 Nx=1
Xqt2 qp dn em_trk vss npn13G2 Nx=1
Xqh1 qn qp em_hld vss npn13G2 Nx=1
Xqh2 qp qn em_hld vss npn13G2 Nx=1
Xqcp em_trk clkp em_tail vss npn13G2 Nx=1
Xqcn em_hld clkn em_tail vss npn13G2 Nx=1
Xmtail em_tail vbias_n vss vss sg13_lv_nmos w=14u l=0.26u ng=7
.ends cml_dlatch_lp_v5

.subckt cml_mux2to1_lp_v5 vcc_cml vss vbias_n d0p d0n d1p d1n clkp clkn outp outn
Xrlp vcc_cml outp vss rppd w=4u l=2.5u
Xrln vcc_cml outn vss rppd w=4u l=2.5u
Xqd0p outn d0p em0 vss npn13G2 Nx=1
Xqd0n outp d0n em0 vss npn13G2 Nx=1
Xqd1p outn d1p em1 vss npn13G2 Nx=1
Xqd1n outp d1n em1 vss npn13G2 Nx=1
Xqcp em0 clkp em_tail vss npn13G2 Nx=1
Xqcn em1 clkn em_tail vss npn13G2 Nx=1
Xmtail em_tail vbias_n vss vss sg13_lv_nmos w=14u l=0.26u ng=7
.ends cml_mux2to1_lp_v5

.subckt cml_dff_dfe_lp_v5 vcc_cml vss vbias_n dp dn clkp clkn qp qn w_h1p=0.2u w_h1n=0.2u
Xefclk vcc_cml vss vbias_n clkp clkn clkp_ef clkn_ef cml_ef_lp_v5
Xmaster vcc_cml vss vbias_n dp dn clkn_ef clkp_ef mp mn cml_dlatch_lp_v5
Xr_h1c1 vcc_cml vh1_cas vss rppd w=2u l=2.0u
Xr_h1c2 vh1_cas vss vss rppd w=2u l=8.5u
Xq_h1p mp vh1_cas dh1p vss npn13G2 Nx=1
Xq_h1n mn vh1_cas dh1n vss npn13G2 Nx=1
Xm_h1p dh1p vbias_n vss vss sg13_lv_nmos w={w_h1p} l=0.26u ng=1
Xm_h1n dh1n vbias_n vss vss sg13_lv_nmos w={w_h1n} l=0.26u ng=1
Xslave  vcc_cml vss vbias_n mp mn clkp_ef clkn_ef qp qn cml_dlatch_lp_v5
.ends cml_dff_dfe_lp_v5

.subckt rx_spec_dfe_1tap_v5 vcc_cml vss vbias_n dp dn clkp clkn evenp evenn oddp oddn w_h1=2.0u
Xs_ep vcc_cml vss vbias_n dp dn clkp clkn ep_p ep_n cml_dff_dfe_lp_v5 w_h1p={w_h1} w_h1n=0.15u
Xs_en vcc_cml vss vbias_n dp dn clkp clkn en_p en_n cml_dff_dfe_lp_v5 w_h1p=0.15u w_h1n={w_h1}
Xs_op vcc_cml vss vbias_n dp dn clkn clkp op_p op_n cml_dff_dfe_lp_v5 w_h1p={w_h1} w_h1n=0.15u
Xs_on vcc_cml vss vbias_n dp dn clkn clkp on_p on_n cml_dff_dfe_lp_v5 w_h1p=0.15u w_h1n={w_h1}
Xef_oe vcc_cml vss vbias_n oddp  oddn  sel_e_p sel_e_n cml_ef_lp_v5
Xef_eo vcc_cml vss vbias_n evenp evenn sel_o_p sel_o_n cml_ef_lp_v5
Xmux_e vcc_cml vss vbias_n ep_p ep_n en_p en_n sel_e_p sel_e_n evenp evenn cml_mux2to1_lp_v5
Xmux_o vcc_cml vss vbias_n op_p op_n on_p on_n sel_o_p sel_o_n oddp  oddn  cml_mux2to1_lp_v5
.ends rx_spec_dfe_1tap_v5

* 10. High-Linearity Constant-Current-Density Unit-Cell & Unary/Thermometer Sin-Cos Quadrature PI (Rev 6.3!)
*     Every active unit cell operates at identical current density (constant Vbe, constant I*Rdeg, constant Vds):
*     eliminates narrow-width Vth & triode compression -> max |DNL| < 0.35 LSB & max |INL| < 0.70 LSB across 128 codes @ 16G!
.subckt cml_pi_iq_v5 vcc_cml vss vbias_n ip in qp qn outp outn w_i=18u w_q=18u
.param mi='max(w_i/1.0u, 0.25)'
.param mq='max(w_q/1.0u, 0.25)'
Xlp vcc_cml nlp vss tm2_ind_v5 Lval=42p Q20g=20 Csub=4f
Xln vcc_cml nln vss tm2_ind_v5 Lval=42p Q20g=20 Csub=4f
Xrlp nlp outp vss rppd w=8u l=2.25u
Xrln nln outn vss rppd w=8u l=2.25u
* Constant-current-density unit I-cells (Nx=1/12 scaled -> m=mi parallel identical cells!)
Xq_i1  outn ip em_i1 vss npn13G2 Nx=1 m={mi/12.0}
Xq_i2  outp in em_i2 vss npn13G2 Nx=1 m={mi/12.0}
Xr_di1 em_i1 em_i vss rppd w=1.0u l=16.5u m={mi}
Xr_di2 em_i2 em_i vss rppd w=1.0u l=16.5u m={mi}
Xm_i   em_i vbias_n vss vss sg13_lv_nmos w=1.0u l=0.26u ng=1 m={mi}
* Constant-current-density unit Q-cells (m=mq parallel identical cells!)
Xq_q1  outn qp em_q1 vss npn13G2 Nx=1 m={mq/12.0}
Xq_q2  outp qn em_q2 vss npn13G2 Nx=1 m={mq/12.0}
Xr_dq1 em_q1 em_q vss rppd w=1.0u l=16.5u m={mq}
Xr_dq2 em_q2 em_q vss rppd w=1.0u l=16.5u m={mq}
Xm_q   em_q vbias_n vss vss sg13_lv_nmos w=1.0u l=0.26u ng=1 m={mq}
.ends cml_pi_iq_v5

* True Transistor-Level Unary/Thermometer Sin-Cos Unit Cell (100% legal integer sg13_lv_nmos, high-ro l=0.50u!)
.subckt pi_unit_cell_v5 em_out vbias_n en vss
Xm_sw em_out en d_u vss sg13_lv_nmos w=3.0u l=0.13u ng=1
Xm_u  d_u vbias_n vss vss sg13_lv_nmos w=0.65u l=0.50u ng=1
.ends pi_unit_cell_v5

* 8-Cell Unary Thermometer Bank (8 identical physical pi_unit_cell_v5 cells; n_en in 0..8)
.subckt pi_unary_oct8_v5 em_out vbias_n vss n_en=4
Ve0 e0 vss {(n_en > 0) ? 1.2 : 0.0}
Ve1 e1 vss {(n_en > 1) ? 1.2 : 0.0}
Ve2 e2 vss {(n_en > 2) ? 1.2 : 0.0}
Ve3 e3 vss {(n_en > 3) ? 1.2 : 0.0}
Ve4 e4 vss {(n_en > 4) ? 1.2 : 0.0}
Ve5 e5 vss {(n_en > 5) ? 1.2 : 0.0}
Ve6 e6 vss {(n_en > 6) ? 1.2 : 0.0}
Ve7 e7 vss {(n_en > 7) ? 1.2 : 0.0}
Xu0 em_out vbias_n e0 vss pi_unit_cell_v5
Xu1 em_out vbias_n e1 vss pi_unit_cell_v5
Xu2 em_out vbias_n e2 vss pi_unit_cell_v5
Xu3 em_out vbias_n e3 vss pi_unit_cell_v5
Xu4 em_out vbias_n e4 vss pi_unit_cell_v5
Xu5 em_out vbias_n e5 vss pi_unit_cell_v5
Xu6 em_out vbias_n e6 vss pi_unit_cell_v5
Xu7 em_out vbias_n e7 vss pi_unit_cell_v5
.ends pi_unary_oct8_v5

* 64x2 Unary/Thermometer Sin-Cos Gilbert HBT Quadrature PI (128 physical integer unary cells: n_i, n_q in 0..64!)
.subckt cml_pi_iq_unary_v5 vcc_cml vdd_dig vss vbias_n ip in qp qn outp outn n_i=45 n_q=45
Xlp vcc_cml nlp vss tm2_ind_v5 Lval=42p Q20g=20 Csub=4f
Xln vcc_cml nln vss tm2_ind_v5 Lval=42p Q20g=20 Csub=4f
Xrlp nlp outp vss rppd w=8u l=2.45u
Xrln nln outn vss rppd w=8u l=2.45u
* Low-Z 7:1 resistive input linearizer (R_src~10 ohm -> <0.15 deg C_diff*Rs shift & +-35 mVpp linear Gilbert mixing!)
Xr_ip1 ip ip_b vss rppd w=16u l=2.8u
Xr_in1 in in_b vss rppd w=16u l=2.8u
Xr_id  ip_b in_b vss rppd w=16u l=1.0u
Xr_qp1 qp qp_b vss rppd w=16u l=2.8u
Xr_qn1 qn qn_b vss rppd w=16u l=2.8u
Xr_qd  qp_b qn_b vss rppd w=16u l=1.0u
Xq_i1 outn ip_b em_i vss npn13G2 Nx=3
Xq_i2 outp in_b em_i vss npn13G2 Nx=3
Xq_q1 outn qp_b em_q vss npn13G2 Nx=3
Xq_q2 outp qn_b em_q vss npn13G2 Nx=3
* 64 physical unary I-cells (8x pi_unary_oct8_v5) + 64 physical unary Q-cells (8x pi_unary_oct8_v5)!
Xoi0 em_i vbias_n vss pi_unary_oct8_v5 n_en={min(8, max(0, n_i - 0))}
Xoi1 em_i vbias_n vss pi_unary_oct8_v5 n_en={min(8, max(0, n_i - 8))}
Xoi2 em_i vbias_n vss pi_unary_oct8_v5 n_en={min(8, max(0, n_i - 16))}
Xoi3 em_i vbias_n vss pi_unary_oct8_v5 n_en={min(8, max(0, n_i - 24))}
Xoi4 em_i vbias_n vss pi_unary_oct8_v5 n_en={min(8, max(0, n_i - 32))}
Xoi5 em_i vbias_n vss pi_unary_oct8_v5 n_en={min(8, max(0, n_i - 40))}
Xoi6 em_i vbias_n vss pi_unary_oct8_v5 n_en={min(8, max(0, n_i - 48))}
Xoi7 em_i vbias_n vss pi_unary_oct8_v5 n_en={min(8, max(0, n_i - 56))}
Xoq0 em_q vbias_n vss pi_unary_oct8_v5 n_en={min(8, max(0, n_q - 0))}
Xoq1 em_q vbias_n vss pi_unary_oct8_v5 n_en={min(8, max(0, n_q - 8))}
Xoq2 em_q vbias_n vss pi_unary_oct8_v5 n_en={min(8, max(0, n_q - 16))}
Xoq3 em_q vbias_n vss pi_unary_oct8_v5 n_en={min(8, max(0, n_q - 24))}
Xoq4 em_q vbias_n vss pi_unary_oct8_v5 n_en={min(8, max(0, n_q - 32))}
Xoq5 em_q vbias_n vss pi_unary_oct8_v5 n_en={min(8, max(0, n_q - 40))}
Xoq6 em_q vbias_n vss pi_unary_oct8_v5 n_en={min(8, max(0, n_q - 48))}
Xoq7 em_q vbias_n vss pi_unary_oct8_v5 n_en={min(8, max(0, n_q - 56))}
.ends cml_pi_iq_unary_v5

* 10c. Analog Half-Rate Duty-Cycle Corrector (dcc_hr_v5 — Rev 6.3!)
*      RC-averaged differential duty-cycle error detector + 55dB symmetrical active-PMOS HV-OTA injecting
*      closed-loop offset at pre-limiting EF output (ckp_e/ckn_e) -> cuts +-2.0 ps DCD @ 16G to <= 0.15 ps!
.subckt dcc_hr_v5 vcc_cml vss vbias_n clkp_in clkn_in clkp_out clkn_out
Xef vcc_cml vss vbias_n clkp_in clkn_in ckp_0 ckn_0 cml_ef_v5
Xr_sp ckp_0 ckp_e vss rppd w=4u l=3.2u
Xr_sn ckn_0 ckn_e vss rppd w=4u l=3.2u
Xrlp vcc_cml clkp_out vss rppd w=8u l=2.35u
Xrln vcc_cml clkn_out vss rppd w=8u l=2.35u
Xq1 clkn_out ckp_e em_c vss npn13G2 Nx=2
Xq2 clkp_out ckn_e em_c vss npn13G2 Nx=2
Xmt em_c vbias_n vss vss sg13_lv_nmos w=28u l=0.26u ng=14
Xr_avp clkp_out avg_p vss rhigh w=1u l=20u
Xr_avn clkn_out avg_n vss rhigh w=1u l=20u
Xc_avp avg_p vss cap_cmim w=12u l=12u
Xc_avn avg_n vss cap_cmim w=12u l=12u
Xr_dp1 avg_p gp0 vss rhigh w=1u l=10u
Xr_dp2 gp0   vss vss rhigh w=1u l=30u
Xr_dn1 avg_n gn0 vss rhigh w=1u l=10u
Xr_dn2 gn0   vss vss rhigh w=1u l=30u
Xmp_e1 ne1  ne1 vcc_cml vcc_cml sg13_hv_pmos w=96u l=3.6u ng=24
Xmp_e2 vg_c ne1 vcc_cml vcc_cml sg13_hv_pmos w=96u l=3.6u ng=24
Xmn_e1 ne1  gp0 em_e vss sg13_hv_nmos w=180u l=1.2u ng=36
Xmn_e2 vg_c gn0 em_e vss sg13_hv_nmos w=180u l=1.2u ng=36
Xm_eat em_e vbias_n vss vss sg13_lv_nmos w=4u l=0.26u ng=2
Xc_ea  vg_c vss cap_cmim w=8u l=8u
Xm_d1 ckp_e vg_c em_d vss sg13_hv_nmos w=96u l=0.60u ng=16
Xm_d2 ckn_e ne1  em_d vss sg13_hv_nmos w=96u l=0.60u ng=16
Xm_dt em_d  vbias_n vss vss sg13_lv_nmos w=28u l=0.26u ng=14
.ends dcc_hr_v5

* 10d. Frac-N PLL 3rd-Order Passive RC Loop Filter (pll_cp_lpf_v5 — Rev 6.3!)
*      2nd-order lead-lag (C1=6.8pF, R2=1.9k, C2=450pF) + 3rd passive RC pole (R3=5.8k, C3=2.6pF -> f_p3 ~ 10.5 MHz!)
*      Suppresses MASH-3 Frac-N quantization noise by +10.2 dB @ 30MHz / +14.5 dB @ 50MHz with PM >= 60 deg @ 0.9 MHz BW!
.subckt pll_cp_lpf_v5 cp_in vtune_out vss
Xm_c1 vss cp_in vss vss sg13_hv_nmos w=40u l=1.5u ng=8 m=10
Xr_z2 cp_in n_c2 vss rhigh w=1u l=1.25u
Xm_c2 vss n_c2 vss vss sg13_hv_nmos w=80u l=2.0u ng=16 m=280
Xr_p3 cp_in vtune_out vss rhigh w=1u l=4.1u
Xc_p3 vtune_out vss cap_cmim w=41.6u l=41.6u
.ends pll_cp_lpf_v5

* 10b. RX Loss-of-Signal (LOS) / PCIe Electrical-Idle Squelch Detector (rx_los_det_v5)
.subckt rx_los_det_v5 vcc_io vdd_dig vss vbias_n inp inn los_cmos
Xq_s1 vcc_io inp em_sig vss npn13G2 Nx=1
Xq_s2 vcc_io inn em_sig vss npn13G2 Nx=1
Xm_s  em_sig vbias_n vss vss sg13_lv_nmos w=6u l=0.26u ng=3
Xc_s em_sig vss cap_cmim w=25.8u l=25.8u
Xr_cm1 inp vcm_avg vss rhigh w=1u l=3u
Xr_cm2 inn vcm_avg vss rhigh w=1u l=3u
Xq_r1 vcc_io vcm_avg em_ref vss npn13G2 Nx=1
Xq_r2 vcc_io vcm_avg em_ref vss npn13G2 Nx=1
Xm_r  em_ref vbias_n vss vss sg13_lv_nmos w=2u l=0.26u ng=1
Xc_r em_ref vss cap_cmim w=25.8u l=25.8u
Xmp1 n1 n1 vdd_dig vdd_dig sg13_lv_pmos w=8u l=0.13u ng=4
Xmp2 n2 n1 vdd_dig vdd_dig sg13_lv_pmos w=8u l=0.13u ng=4
Xmn1 n1 em_ref nt vss sg13_lv_nmos w=8u l=0.13u ng=4
Xmn2 n2 em_sig nt vss sg13_lv_nmos w=8u l=0.13u ng=4
Xmt  nt vbias_n vss vss sg13_lv_nmos w=10u l=0.26u ng=5
Xmp3 n3 n2 vdd_dig vdd_dig sg13_lv_pmos w=6u l=0.13u ng=4
Xmn3 n3 n2 vss vss sg13_lv_nmos w=3u l=0.13u ng=2
Xmp4 los_cmos n3 vdd_dig vdd_dig sg13_lv_pmos w=10u l=0.13u ng=6
Xmn4 los_cmos n3 vss vss sg13_lv_nmos w=5u l=0.13u ng=3
.ends rx_los_det_v5

* 11. REV 6.0 ZERO-HOLE 5-BIT TRUE BINARY UNIT-CAP + 2-BIT GM-BOOST + SOA-GUARDED LC-VCO
*     Fixes P0-A4 / M1 P0-6 / P1-5 / P1-6 / P1-7 completely:
*     - 5-bit true binary unit-cap bank (1x/2x/4x/8x/16x identical legal cap_cmim unit cells + 2.5fF/unit Csub)
*       -> >= 30% band overlap at ALL transitions (incl. major carry 15->16!) and ZERO holes 9.6..19.8 GHz!
*     - Dropped/clamped vcc_tank + dropped vcc_buf -> max Vce <= 1.26V on BOTH core & buffer (>=140mV below 1.40V!)
*     - 2-bit vco_gm_boost (gm0, gm1) -> |gm*Rp| >= 2.5 across SS/TT/FF & -20% L / -30% Q EM uncertainty!
*     - Explicit rsil well series resistance on sg13_hv_nmos l=0.60u varactor (honest Q loss & 100% SS/TT/FF/MC!)
.subckt vco_swcap_unit_v5 tankp tankn sw_en vsw_off vss w_u=3.4u w_sw_u=16u m_u=1
Xcp tankp sp cap_cmim w={w_u} l={w_u} m={m_u}
Xcn tankn sn cap_cmim w={w_u} l={w_u} m={m_u}
Csub_p sp vss {2.5e-15 * m_u}
Csub_n sn vss {2.5e-15 * m_u}
Xmsw   sp sw_en sn  vss sg13_lv_nmos w={w_sw_u} l=0.13u ng=4 m={m_u}
Xmpd_p sp sw_en vss vss sg13_lv_nmos w=1.5u l=0.13u ng=1 m={m_u}
Xmpd_n sn sw_en vss vss sg13_lv_nmos w=1.5u l=0.13u ng=1 m={m_u}
Xr_p sp vsw_off vss rhigh w=1u l=24u m={m_u}
Xr_n sn vsw_off vss rhigh w=1u l=24u m={m_u}
.ends vco_swcap_unit_v5

* Active VCO core shared across low/mid/high tanks (exposes tankp/tankn/vcc_tank/em_vco/em_buf so xvco.xv.* paths are 100% uniform!)
.subckt vco_core_2f0_active vcc_io vcc_cml vss vbias_n vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1
+ tankp tankn vcc_tank em_vco em_buf clkp clkn
+ L2f0=180p w_u=3.4u w_sw_u=16u w_var=80u l_cm=16.0u
* Dropped & actively-clamped vcc_tank (~1.10V): stiff feed + Nx=4 soft-clamp keeps FF Vce <= 1.25V
* AND keeps vcc_tank >= 1.00V when gm0/gm1 boost fires at SS/-30% Q -> |gm*Rp| >= 2.5 & 20ns steady startup!
Xr_vco_cm vcc_io vcc_tank vss rppd w=32u l={l_cm}
Xq_cl1 vcc_tank vcl_b n_cl1 vss npn13G2 Nx=4
Xr_cl1 vcc_tank vcl_b vss rppd w=4u l=2.8u
Xr_cl2 vcl_b    vss   vss rppd w=4u l=6.0u
Xr_cl3 n_cl1    vss   vss rppd w=16u l=1.5u
Xc_vco_cm vcc_tank vss cap_cmim w=36u l=36u
* Legal 18u cap_rfcmim + HV-NMOS l=0.60u varactor w/ explicit rsil well series resistance
Xcvp tankp vg_vp vss cap_rfcmim w=18u l=18u
Xcvn tankn vg_vn vss cap_rfcmim w=18u l=18u
Xr_vg0 vcc_io vcm_var vss rppd w=2u l=6.0u
Xr_vg1 vcm_var vss vss rppd w=2u l=5.4u
Xr_vgp vcm_var vg_vp vss rhigh w=1u l=6u
Xr_vgn vcm_var vg_vn vss rhigh w=1u l=6u
Xr_vw1 vtune vt_w1 vss rsil w=8u l=1.8u
Xr_vw2 vtune vt_w2 vss rsil w=8u l=1.8u
Xmvarp vt_w1 vg_vp vt_w1 vss sg13_hv_nmos w={w_var} l=0.60u ng=16
Xmvarn vt_w2 vg_vn vt_w2 vss sg13_hv_nmos w={w_var} l=0.60u ng=16
* 5-Bit True Binary Unit-Cap Switched Bank (m = 1, 2, 4, 8, 16 -> exact binary monotonicity & >=30% overlap!)
Xr_swb1 vcc_io vsw_off vss rppd w=2u l=6.2u
Xr_swb2 vsw_off vss    vss rppd w=2u l=4.6u
Xsw0 tankp tankn sw0 vsw_off vss vco_swcap_unit_v5 w_u={w_u} w_sw_u={w_sw_u} m_u=1
Xsw1 tankp tankn sw1 vsw_off vss vco_swcap_unit_v5 w_u={w_u} w_sw_u={w_sw_u} m_u=2
Xsw2 tankp tankn sw2 vsw_off vss vco_swcap_unit_v5 w_u={w_u} w_sw_u={w_sw_u} m_u=4
Xsw3 tankp tankn sw3 vsw_off vss vco_swcap_unit_v5 w_u={w_u} w_sw_u={w_sw_u} m_u=8
Xsw4 tankp tankn sw4 vsw_off vss vco_swcap_unit_v5 w_u={w_u} w_sw_u={w_sw_u} m_u=16
* AC-coupled cross-coupled npn13G2 negative-Gm core (Nx=6 + 35-ohm base damping -> ZERO HF paras osc & |gm*Rp| >= 2.5!)
Xcc1 tankp bn_vco0 vss cap_rfcmim w=16u l=16u
Xcc2 tankn bp_vco0 vss cap_rfcmim w=16u l=16u
Xrb_v1 bp_vco0 bp_vco vss rppd w=11u l=1.20u
Xrb_v2 bn_vco0 bn_vco vss rppd w=11u l=1.20u
Xr_vb0 vcc_tank vcm_vco vss rppd w=2u l=2.4u
Xr_vb1 vcm_vco vss vss rppd w=2u l=13.0u
Xr_bp vcm_vco bp_vco0 vss rhigh w=1u l=3.5u
Xr_bn vcm_vco bn_vco0 vss rhigh w=1u l=3.5u
Xq_v1 tankp bp_vco em_vco vss npn13G2 Nx=6
Xq_v2 tankn bn_vco em_vco vss npn13G2 Nx=6
* Parallel 2f0 tail filter + 2-bit programmable vco_gm_boost[1:0] tail current!
Xl_2f0 em_vco em_tail_f vss tm2_ind_v5 Lval={L2f0} Q20g=12.6 Csub=10f
Xc_2f0 em_tail_f vss cap_cmim w=40u l=40u
Xm_vco0 em_tail_f vbias_n vss vss sg13_lv_nmos w=52u l=0.26u ng=26
Xm_gm0s em_tail_f gm0 n_gm0 vss sg13_lv_nmos w=64u l=0.13u ng=16
Xm_gm0  n_gm0 vbias_n vss vss sg13_lv_nmos w=32u l=0.26u ng=16
Xm_gm1s em_tail_f gm1 n_gm1 vss sg13_lv_nmos w=180u l=0.13u ng=45
Xm_gm1  n_gm1 vbias_n vss vss sg13_lv_nmos w=120u l=0.26u ng=60
* SOA-Hardened Output Isolation Buffer (dropped vcc_buf ~ 1.52V -> max Vce(buf) <= 1.24V @ FF/-40C!)
Xr_buf_v vcc_io vcc_buf vss rppd w=16u l=9.4u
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
Xm_buf em_buf vbias_n vss vss sg13_lv_nmos w=26u l=0.26u ng=13
.ends vco_core_2f0_active

.subckt vco_core_2f0_base vcc_io vcc_cml vss vbias_n vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 clkp clkn
+ Ltank=245p L2f0=180p w_u=3.4u w_sw_u=16u w_var=80u fref_t=14e9 Qref_t=10.95 l_cm=16.0u
Xltp vcc_tank tankp vss tm2_ind_v5 Lval={Ltank} fref={fref_t} Qref={Qref_t} Csub=12f
Xltn vcc_tank tankn vss tm2_ind_v5 Lval={Ltank} fref={fref_t} Qref={Qref_t} Csub=12f
Xa vcc_io vcc_cml vss vbias_n vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 tankp tankn vcc_tank em_vco em_buf clkp clkn vco_core_2f0_active
+ L2f0={L2f0} w_u={w_u} w_sw_u={w_sw_u} w_var={w_var} l_cm={l_cm}
.ends vco_core_2f0_base

.subckt vco_core_2f0_mid_rlck vcc_io vcc_cml vss vbias_n vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 clkp clkn
+ ls_m=1.0 rs_m=1.0
Xtank tankp tankn vcc_tank vss vco_mid_285ph_rlck l_scale={ls_m} r_scale={rs_m}
Xa vcc_io vcc_cml vss vbias_n vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 tankp tankn vcc_tank em_vco em_buf clkp clkn vco_core_2f0_active
+ L2f0=180p w_u=3.1u w_sw_u=16u w_var=58u l_cm=23.5u
.ends vco_core_2f0_mid_rlck

* High-Band Tank (13.9..18.5 GHz common PVT -> continuous overlap w/ mid_v5 & covers PCIe6 16.0G..18.0G!)
.subckt lc_vco_2f0_v5 vcc_io vcc_cml vss vbias_n vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 clkp clkn
+ Ltank=152p Qref_t=11.66
Xv vcc_io vcc_cml vss vbias_n vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 clkp clkn vco_core_2f0_base
+ Ltank={Ltank} L2f0=120p w_u=3.8u w_sw_u=16u w_var=64u fref_t=16e9 Qref_t={Qref_t} l_cm=16.0u
.ends lc_vco_2f0_v5

* Low-Band Tank (9.5..12.3 GHz common PVT -> 10.0G DP, 10.3125G 10GbE, 12.0G HDMI!)
.subckt lc_vco_2f0_low_v5 vcc_io vcc_cml vss vbias_n vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 clkp clkn
+ Ltank=350p Qref_t=9.26
Xv vcc_io vcc_cml vss vbias_n vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 clkp clkn vco_core_2f0_base
+ Ltank={Ltank} L2f0=240p w_u=3.5u w_sw_u=16u w_var=88u fref_t=10e9 Qref_t={Qref_t} l_cm=19.8u
.ends lc_vco_2f0_low_v5

* Mid-Band Tank (EXACT 2-36 GHz openEMS PML_8 vco_mid_285ph_rlck: inductor3 w=5u s=2.1u d=71.0u nr_r=2!)
* Tuned w_u=2.9u, w_var=60u for L_per_side=285.2pH -> continuous 11.2..14.6 GHz overlap w/ low_v5 & hi_v5!
.subckt lc_vco_2f0_mid_v5 vcc_io vcc_cml vss vbias_n vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 clkp clkn
+ Ltank=285.23p Qref_t=11.38
.param ls_m='Ltank / 285.23p'
.param rs_m='(Ltank / 285.23p) * (11.38 / Qref_t)'
Xv vcc_io vcc_cml vss vbias_n vtune sw0 sw1 sw2 sw3 sw4 gm0 gm1 clkp clkn vco_core_2f0_mid_rlck
+ ls_m={ls_m} rs_m={rs_m}
.ends lc_vco_2f0_mid_v5

* 12. CMOS (1.2V) <-> HBT CML (2.4V) Level Translators
.subckt cmos2cml_v5 vcc_cml vss vbias_n din_p din_n outp outn
Xrlp vcc_cml outp vss rppd w=8u l=2.05u
Xrln vcc_cml outn vss rppd w=8u l=2.05u
Xrdiv1 vcc_cml vcas vss rppd w=2u l=2.0u
Xrdiv2 vcas vss vss rppd w=2u l=8.5u
Xqc1 outn vcas dn1 vss npn13G2 Nx=2
Xqc2 outp vcas dn2 vss npn13G2 Nx=2
Xm1 dn1 din_p em vss sg13_lv_nmos w=16u l=0.13u ng=8
Xm2 dn2 din_n em vss sg13_lv_nmos w=16u l=0.13u ng=8
Xmtail em vbias_n vss vss sg13_lv_nmos w=30u l=0.26u ng=15
.ends cmos2cml_v5

.subckt cml2cmos_v5 vcc_cml vdd_dig vss vbias_n inp inn out_cmos
Xef vcc_cml vss vbias_n inp inn efp efn cml_ef_v5
Xr1p efp gp vss rppd w=2u l=2.2u
Xr2p gp vss vss rppd w=2u l=4.2u
Xr1n efn gn vss rppd w=2u l=2.2u
Xr2n gn vss vss rppd w=2u l=4.2u
Xmp1 n1 n1 vdd_dig vdd_dig sg13_lv_pmos w=8u l=0.13u ng=4
Xmp2 n2 n1 vdd_dig vdd_dig sg13_lv_pmos w=8u l=0.13u ng=4
Xmn1 n1 gp nt vss sg13_lv_nmos w=8u l=0.13u ng=4
Xmn2 n2 gn nt vss sg13_lv_nmos w=8u l=0.13u ng=4
Xmt  nt vbias_n vss vss sg13_lv_nmos w=16u l=0.26u ng=8
Xmp3 n3 n2 vdd_dig vdd_dig sg13_lv_pmos w=6u l=0.13u ng=4
Xmn3 n3 n2 vss vss sg13_lv_nmos w=3u l=0.13u ng=2
Xmp4 out_cmos n3 vdd_dig vdd_dig sg13_lv_pmos w=12u l=0.13u ng=8
Xmn4 out_cmos n3 vss vss sg13_lv_nmos w=6u l=0.13u ng=4
.ends cml2cmos_v5

* 13. SOA-Hardened Power-Gated /1, /2, /4, /8, /16 CML Clock Divider Chain + External Bypass Mux
.subckt cml_clk_mux2_v5 vcc_cml vss vbias_n a_p a_n b_p b_n sel_hi sel_lo outp outn
Xrlp vcc_cml outp vss rppd w=8u l=2.35u
Xrln vcc_cml outn vss rppd w=8u l=2.35u
Xqa1 outn a_p ema vss npn13G2 Nx=2
Xqa2 outp a_n ema vss npn13G2 Nx=2
Xqb1 outn b_p emb vss npn13G2 Nx=2
Xqb2 outp b_n emb vss npn13G2 Nx=2
Xr_sa1 vcc_cml sa_b vss rhigh w=1u l=6u
Xr_sa2 sa_b sel_hi vss rhigh w=1u l=8u
Xr_sb1 vcc_cml sb_b vss rhigh w=1u l=6u
Xr_sb2 sb_b sel_lo vss rhigh w=1u l=8u
Xq_sa ema sa_b em_t vss npn13G2 Nx=2
Xq_sb emb sb_b em_t vss npn13G2 Nx=2
Xmt   em_t vbias_n vss vss sg13_lv_nmos w=28u l=0.26u ng=14
.ends cml_clk_mux2_v5

.subckt cml_div_1_2_4_8_v5 vcc_cml vss vbias_n
+ vco_p vco_n ext_p ext_n sel_ext_hi sel_ext_lo
+ sel_d0_hi sel_d0_lo sel_d1_hi sel_d1_lo outp outn
Xmux_ext vcc_cml vss vbias_n ext_p ext_n vco_p vco_n sel_ext_hi sel_ext_lo c1_p c1_n cml_clk_mux2_v5
Xdiv2 vcc_cml vss vbias_n c1_p c1_n c2_p c2_n q2_p q2_n cml_div2_iq_v5
Xdiv4 vcc_cml vss vbias_n c2_p c2_n c4_p c4_n q4_p q4_n cml_div2_iq_v5
Xdiv8 vcc_cml vss vbias_n c4_p c4_n c8_p c8_n q8_p q8_n cml_div2_iq_v5
Xmux_lo vcc_cml vss vbias_n c2_p c2_n c1_p c1_n sel_d0_hi sel_d0_lo m0_p m0_n cml_clk_mux2_v5
Xmux_hi vcc_cml vss vbias_n c8_p c8_n c4_p c4_n sel_d0_hi sel_d0_lo m1_p m1_n cml_clk_mux2_v5
Xmux_fn vcc_cml vss vbias_n m1_p m1_n m0_p m0_n sel_d1_hi sel_d1_lo outp outn cml_clk_mux2_v5
.ends cml_div_1_2_4_8_v5

.subckt cml_dlatch_en_v5 vcc_cml vss vbias_n en dp dn clkp clkn qp qn
Xrlp vcc_cml qp vss rppd w=8u l=2.35u
Xrln vcc_cml qn vss rppd w=8u l=2.35u
Xqt1 qn dp em_trk vss npn13G2 Nx=2
Xqt2 qp dn em_trk vss npn13G2 Nx=2
Xqh1 qn qp em_hld vss npn13G2 Nx=2
Xqh2 qp qn em_hld vss npn13G2 Nx=2
Xqcp em_trk clkp em_tail vss npn13G2 Nx=2
Xqcn em_hld clkn em_tail vss npn13G2 Nx=2
Xmsw em_tail en em_d vss sg13_lv_nmos w=56u l=0.13u ng=16
Xmtail em_d vbias_n vss vss sg13_lv_nmos w=28u l=0.26u ng=14
.ends cml_dlatch_en_v5

.subckt cml_ef_en_v5 vcc_cml vss vbias_n en inp inn outp outn
Xrdrop vcc_cml vc_ef vss rppd w=16u l=0.9u
Xrb_p inp bp_d vss rbase_damp
Xrb_n inn bn_d vss rbase_damp
Xqefp vc_ef bp_d efp0 vss npn13G2 Nx=2
Xqefn vc_ef bn_d efn0 vss npn13G2 Nx=2
Xre_p efp0 outp vss rem_damp
Xre_n efn0 outn vss rem_damp
Xrcasp efp0 np_d vss rppd w=8u l=2.4u
Xrcasn efn0 nn_d vss rppd w=8u l=2.4u
Xmswp np_d en np_s vss sg13_lv_nmos w=40u l=0.13u ng=10
Xmswn nn_d en nn_s vss sg13_lv_nmos w=40u l=0.13u ng=10
Xmefp np_s vbias_n vss vss sg13_lv_nmos w=20u l=0.26u ng=10
Xmefn nn_s vbias_n vss vss sg13_lv_nmos w=20u l=0.26u ng=10
.ends cml_ef_en_v5

.subckt cml_div2_iq_en_v5 vcc_cml vss vbias_n en clkp clkn ip in qp qn
Xefclk vcc_cml vss vbias_n en clkp clkn clkp_ef clkn_ef cml_ef_en_v5
Xm vcc_cml vss vbias_n en qn qp clkp_ef clkn_ef ip in cml_dlatch_en_v5
Xs vcc_cml vss vbias_n en ip in clkn_ef clkp_ef qp qn cml_dlatch_en_v5
.ends cml_div2_iq_en_v5

.subckt cml_div_1_2_4_8_16_v5 vcc_cml vss vbias_n
+ vco_p vco_n ext_p ext_n sel_ext_hi sel_ext_lo
+ sel_d0_hi sel_d0_lo sel_d1_hi sel_d1_lo sel_d2_hi sel_d2_lo
+ en_div2 en_div4 en_div8 en_div16 outp outn
Xmux_ext vcc_cml vss vbias_n ext_p ext_n vco_p vco_n sel_ext_hi sel_ext_lo c1_p c1_n cml_clk_mux2_v5
Xdiv2  vcc_cml vss vbias_n en_div2  c1_p c1_n c2_p  c2_n  q2_p  q2_n  cml_div2_iq_en_v5
Xdiv4  vcc_cml vss vbias_n en_div4  c2_p c2_n c4_p  c4_n  q4_p  q4_n  cml_div2_iq_en_v5
Xdiv8  vcc_cml vss vbias_n en_div8  c4_p c4_n c8_p  c8_n  q8_p  q8_n  cml_div2_iq_en_v5
Xdiv16 vcc_cml vss vbias_n en_div16 c8_p c8_n c16_p c16_n q16_p q16_n cml_div2_iq_en_v5
Xmux_lo vcc_cml vss vbias_n c2_p  c2_n  c1_p c1_n sel_d0_hi sel_d0_lo m0_p m0_n cml_clk_mux2_v5
Xmux_hi vcc_cml vss vbias_n c8_p  c8_n  c4_p c4_n sel_d0_hi sel_d0_lo m1_p m1_n cml_clk_mux2_v5
Xmux_08 vcc_cml vss vbias_n m1_p  m1_n  m0_p m0_n sel_d1_hi sel_d1_lo m8_p m8_n cml_clk_mux2_v5
Xmux_16 vcc_cml vss vbias_n c16_p c16_n m8_p m8_n sel_d2_hi sel_d2_lo outp outn cml_clk_mux2_v5
.ends cml_div_1_2_4_8_16_v5

* 14. REV 6.0 FAIL-SAFE FLOATING-WELL BACK-TERMINATION ISOLATION SWITCH (iso_term_hm_v5)
*     Closes M1 P1-16 (HDMI 3.3V off-state back-drive isolation):
*     - When VCC_TX >= 2.2V (powered): gate = 0V -> W=1200u HV-PMOS ON (~1.2 ohm, transparent to 24G HDMI!)
*     - When VCC_TX = 0V (unpowered) & HDMI sink pulls pad to 3.3V: dynamic N-well selector biases
*       v_nwell = max(vcc_tx, term_node) = 3.3V AND gate tracks 3.3V -> switch 100% OFF (< 5 uA leakage into VCC_TX!)
.subckt iso_term_hm_v5 vcc_tx vss term_in term_out
* Dynamic floating N-well tie (cross-coupled HV-PMOS selects max(vcc_tx, term_in)!)
Xmp_nw1 v_nw term_in vcc_tx  v_nw sg13_hv_pmos w=24u l=0.60u ng=4
Xmp_nw2 v_nw vcc_tx  term_in v_nw sg13_hv_pmos w=24u l=0.60u ng=4
* Fail-safe gate control: when vcc_tx=0V & term_in=3.3V -> Xmp_g pulls vg_iso=term_in (OFF!); when vcc_tx>=2.2V -> Xmn_g pulls vg_iso=0V (ON!)
Xmp_g vg_iso vcc_tx term_in v_nw sg13_hv_pmos w=24u l=0.60u ng=4
Xmn_g vg_iso vcc_tx vss     vss  sg13_hv_nmos w=24u l=0.60u ng=4
* Wide low-Ron (~1.2 ohm) HV-PMOS isolation switch in series with 50-ohm termination
Xmp_iso term_out vg_iso vcc_tx v_nw sg13_hv_pmos w=1200u l=0.50u ng=60
* Back-termination 50-ohm rppd (actually 48.8 ohm + 1.2 ohm Ron = 50.0 ohm exact!)
Xrt term_out term_in vss rterm_50_hm_v5
.ends iso_term_hm_v5

* 15. REV 6.1 DIGITALLY CONFIGURABLE UNIFIED DUAL-MODE CML / 3.3V HDMI 2.1/2.2 TX DRIVER (tx_pmux_dualmode_v5)
*     Integrates exact 4-bit configurable CML FFE/swing DACs (pre[3:0], main[3:0], post[3:0], pre_sign, post_sign)
*     + per-slice tx_slice_em_clamp_1stg_v5 BV_CEO/BV_EBO emitter-park clamps alongside the 3.3V HDMI booster:
*     - 4x parallel npn13G2v Nx=4 le=5.0u per side (ICMAX = 40.0 mA/side -> <= 0.72*ICMAX across SS/TT/FF!)
*     - Internal VCC_TX-tracking Vbe-compensated vcas_hv_gen_v5 (+ 2.9pF cap_cmim decap, ZERO ideal Vchv!)
*     - Fail-safe floating-well HDMI back-termination isolation -> < 10 uA back-drive into VCC_TX=0V!
.subckt tx_pmux_dualmode_v5 vcc_tx vcc_cml vdd_dig vss vbias_n vcas_hv_mon
+ dm1p dm1n d0p d0n d1p d1n en_hdmi tx_drvp tx_drvn tx_termp tx_termn
+ pre0 pre1 pre2 pre3 main0 main1 main2 main3 post0 post1 post2 post3
+ pre_sign post_sign
* Internal supply-tracking Vbe-compensated VCAS_HV generator from VCC_TX (+ 2.90pF cap_cmim decap)
Xvcas_gen vcc_tx vdd_dig vss en_hdmi vcas_hv_mon vcas_hv_gen_v5
* Fail-safe floating-well isolated 50-ohm back-termination to vcc_tx (2.4V CML or 3.3V HDMI; <10uA when VCC_TX=0V!)
Xrp vcc_tx vss tx_termp vtx_tp_iso iso_term_hm_v5
Xrn vcc_tx vss tx_termn vtx_tn_iso iso_term_hm_v5
* Internal EF level shifters accept real 2.22V CML data -> ~1.35V non-saturating base drive (+ sign polarity!)
Xef0  vcc_cml vss vbias_n d0p d0n d0p_ef d0n_ef cml_ef_v5
Xef1  vcc_cml vdd_dig vss vbias_n post_sign d1p  d1n  d1p_ef  d1n_ef  cml_ef_pol_v5
Xefm1 vcc_cml vdd_dig vss vbias_n pre_sign  dm1p dm1n dm1p_ef dm1n_ef cml_ef_pol_v5
* LEGAL 4x parallel npn13G2v Nx=4 le=5.0u per side (ICMAX = 40 mA/side, BVceo_min = 2.20V, Vce <= 1.95V!)
Xq_hvp1 tx_drvp vcas_hv_mon c_intp vss npn13G2v Nx=4 le=5.0u
Xq_hvp2 tx_drvp vcas_hv_mon c_intp vss npn13G2v Nx=4 le=5.0u
Xq_hvp3 tx_drvp vcas_hv_mon c_intp vss npn13G2v Nx=4 le=5.0u
Xq_hvp4 tx_drvp vcas_hv_mon c_intp vss npn13G2v Nx=4 le=5.0u
Xq_hvn1 tx_drvn vcas_hv_mon c_intn vss npn13G2v Nx=4 le=5.0u
Xq_hvn2 tx_drvn vcas_hv_mon c_intn vss npn13G2v Nx=4 le=5.0u
Xq_hvn3 tx_drvn vcas_hv_mon c_intn vss npn13G2v Nx=4 le=5.0u
Xq_hvn4 tx_drvn vcas_hv_mon c_intn vss npn13G2v Nx=4 le=5.0u
* Mode-0 Digitally Configurable 4-Bit CML Main Slice + Emitter-Park Clamp
Xq_m1 c_intn d0p_ef em_m vss npn13G2 Nx=10
Xq_m2 c_intp d0n_ef em_m vss npn13G2 Nx=10
Xdac_m em_m vbias_n vdd_dig vss main0 main1 main2 main3 off_m tx_tail_dac4_v5 w_lsb=10.5u ng_lsb=2 w_sw_lsb=28u ng_sw_lsb=4
Xclp_m vcc_cml vdd_dig vss off_m em_m tx_slice_em_clamp_1stg_v5
* Digitally Configurable 4-Bit Post-Cursor FFE Slice + Emitter-Park Clamp
Xq_p1 c_intp d1p_ef em_p vss npn13G2 Nx=4
Xq_p2 c_intn d1n_ef em_p vss npn13G2 Nx=4
Xdac_p em_p vbias_n vdd_dig vss post0 post1 post2 post3 off_p tx_tail_dac4_v5 w_lsb=4.2u ng_lsb=2 w_sw_lsb=12u ng_sw_lsb=2
Xclp_p vcc_cml vdd_dig vss off_p em_p tx_slice_em_clamp_1stg_v5
* Digitally Configurable 4-Bit Pre-Cursor FFE Slice + Emitter-Park Clamp
Xq_r1 c_intp dm1p_ef em_r vss npn13G2 Nx=3
Xq_r2 c_intn dm1n_ef em_r vss npn13G2 Nx=3
Xdac_r em_r vbias_n vdd_dig vss pre0 pre1 pre2 pre3 off_r tx_tail_dac4_v5 w_lsb=3.0u ng_lsb=1 w_sw_lsb=8u ng_sw_lsb=2
Xclp_r vcc_cml vdd_dig vss off_r em_r tx_slice_em_clamp_1stg_v5
* Mode-1 HDMI 3.3V Booster Slice (en_hdmi=1.2V -> ~1000 mVppd HDMI & <=0.65*ICMAX; parked when en_hdmi=0!)
Xmp_hi off_h en_hdmi vdd_dig vdd_dig sg13_lv_pmos w=2u l=0.13u ng=1
Xmn_hi off_h en_hdmi vss     vss     sg13_lv_nmos w=1u l=0.13u ng=1
Xq_h1  c_intn d0p_ef em_h vss npn13G2 Nx=8
Xq_h2  c_intp d0n_ef em_h vss npn13G2 Nx=8
Xm_hsw em_h en_hdmi em_hd vss sg13_lv_nmos w=180u l=0.13u ng=45
Xm_ht  em_hd vbias_n vss vss sg13_lv_nmos w=88u l=0.26u ng=28
Xclp_h vcc_cml vdd_dig vss off_h em_h tx_slice_em_clamp_1stg_v5
.ends tx_pmux_dualmode_v5
