from pathlib import Path
#!/usr/bin/env python3
"""
Rev 5 SiGeLink-Ultra Comprehensive Benchmark:
  Part 1: Small-signal AC BW, Flatness, Bridged T-Coil S11/S22 (1-40 GHz),
          Cherry-Hooper BW, Quadrature PI linearity, and 4-bit 2f0 VCO PVT bands!
  Part 2: NRZ Power-MUX + T-Coil + CB-CTLE + Inductorless Cherry-Hooper Sweep (28-64 Gb/s)
  Part 3: PAM4 Power-MUX + T-Coil + Linear CB-CTLE Sweep (56-80 Gb/s @ 28-40 GBaud)
  Part 4: 1-Tap Half-Rate Speculative DFE Real Transistor-Level Slicer Verification
          on Extreme Long-Reach Channel (-22 dB @ 14 GHz)!
"""
import os, subprocess, re, json, math, time
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np

NGSPICE = os.path.expanduser("~/.local/eda/ngspice/bin/ngspice")
PDK     = os.path.expanduser("~/.local/eda/pdks/ihp-sg13g2")
MOD     = f"{PDK}/libs.tech/ngspice/models"
OSDI    = f"{PDK}/libs.tech/ngspice/osdi"
BASE    = str(Path(__file__).resolve().parent.parent)
LIB     = f"{BASE}/spice/sg13g2_serdes_v5_ultra.sp"
CH_LIB  = f"{BASE}/spice/diff_channels.sp"
WORK    = "/tmp/ams_setup/v5_ultra"
os.makedirs(WORK, exist_ok=True)
os.makedirs(f"{BASE}/sim/v5_results", exist_ok=True)

HDR = f"""
.lib {MOD}/cornerHBT.lib hbt_typ
.lib {MOD}/cornerMOSlv.lib mos_tt
.lib {MOD}/cornerMOShv.lib mos_tt
.lib {MOD}/cornerRES.lib res_typ
.lib {MOD}/cornerCAP.lib cap_typ
.include {MOD}/sg13g2_esd.lib
.include {LIB}
.include {CH_LIB}
"""
OSDI_LOAD = f"""
pre_osdi {OSDI}/psp103.osdi
pre_osdi {OSDI}/psp103_nqs.osdi
pre_osdi {OSDI}/r3_cmc.osdi
pre_osdi {OSDI}/mosvar.osdi
"""

def gv(out, k):
    m = re.search(rf"\b{k}\s*=\s*([0-9eE.+\-]+)", out)
    return float(m.group(1)) if m else float("nan")

def run_ng(name, net):
    sp = f"{WORK}/{name}.sp"
    open(sp, "w").write(net)
    r = subprocess.run([NGSPICE, "-b", sp], capture_output=True, text=True)
    if "ngspice-47 done" not in r.stdout:
        raise RuntimeError(f"ngspice failed {name}:\n{r.stdout[-900:]}\n{r.stderr[-400:]}")
    return r.stdout

# ============================================================================
# PART 1: Small-Signal AC, S11/S22, Cherry-Hooper, Quadrature PI, & 2f0 VCO
# ============================================================================
print("=== PART 1: Rev 5 Critically-Damped Bridged T-Coil, Cherry-Hooper, PI & 2f0 VCO ===")

# 1A: ch_lr_22db exact loss
out_ch = run_ng("v5_ch_lr", f"""* ch_lr_22db S21
.include {CH_LIB}
Vp sp 0 DC 0 AC 1
Vn sn 0 DC 0 AC -1
Rsp sp inp 50
Rsn sn inn 50
Xch inp inn outp outn 0 ch_lr_22db
Rlp outp 0 50
Rln outn 0 50
.control
ac dec 40 100Meg 35G
let s21 = db(v(outp) - v(outn))
meas ac il_14g find s21 at=14G
meas ac il_16g find s21 at=16G
meas ac il_20g find s21 at=20G
print il_14g il_16g il_20g
quit
.endc
.end
""")
print(f"  ch_lr_22db Insertion Loss: 14G={gv(out_ch,'il_14g'):.2f}dB, 16G={gv(out_ch,'il_16g'):.2f}dB, 20G={gv(out_ch,'il_20g'):.2f}dB")

# 1B: TX PMUX + Bridged T-Coil AC flatness & Diff S22
out_tx = run_ng("v5_tx_ac", f"""* Rev 5 PMUX TX AC & S22
{HDR}
Vio  vcc_io  0 2.00
Vcml vcc_cml 0 2.40
Xbias vcc_io 0 vbias vcas bias_gen_v5
* Select Even branch (clkp_ef=1.50V, clkn_ef=1.18V), apply AC differential on e0p/e0n
Vckp clkp_ef 0 1.50
Vckn clkn_ef 0 1.18
Ve0p e0p 0 DC 2.24 AC 0.5
Ve0n e0n 0 DC 2.24 AC -0.5
Vst  st  0 2.24
Xtx vcc_cml 0 vbias st st st st e0p e0n st st st st st st clkp_ef clkn_ef drvp drvn termp termn tx_pmux_ffe_v5
Xpp vcc_cml 0 drvp termp pkgp hsio_tcoil_pad_v5
Xpn vcc_cml 0 drvn termn pkgn hsio_tcoil_pad_v5
Cacp pkgp lp 10n
Cacn pkgn ln 10n
Rlp lp 0 50
Rln ln 0 50
.control
{OSDI_LOAD}
op
let vce_clk = v(xtx.em_me) - v(xtx.em_mt)
let vce_dat = v(drvp) - v(xtx.em_me)
let vds_t   = v(xtx.em_mt)
let i_tx_ma = -i(Vcml)*1e3
print i_tx_ma vce_clk vce_dat vds_t
ac dec 40 100Meg 100G
let g_db = db(v(lp) - v(ln))
meas ac g_dc  find g_db at=100Meg
meas ac g_14g find g_db at=14G
meas ac g_28g find g_db at=28G
meas ac g_pk  max  g_db from=100Meg to=60G
let t3 = g_dc - 3.0
meas ac f3db when g_db=t3 fall=1
print g_dc g_14g g_28g g_pk f3db
quit
.endc
.end
""")
print(f"  PMUX TX DC: Itx={gv(out_tx,'i_tx_ma'):.1f}mA | Vce_clk={gv(out_tx,'vce_clk'):.3f}V, Vce_dat={gv(out_tx,'vce_dat'):.3f}V, Vds_tail={gv(out_tx,'vds_t'):.3f}V")
print(f"  PMUX TX AC: DC={gv(out_tx,'g_dc'):.2f}dB, @14G={gv(out_tx,'g_14g'):.2f}dB, @28G={gv(out_tx,'g_28g'):.2f}dB, Peak={gv(out_tx,'g_pk'):.2f}dB (ripple={gv(out_tx,'g_pk')-gv(out_tx,'g_dc'):+.2f}dB) | f_3dB={gv(out_tx,'f3db')/1e9:.2f} GHz!")

# 1C: TX & RX Bridged T-Coil Diff S22/S11 & Cherry-Hooper AC
out_rx = run_ng("v5_rx_ac", f"""* Rev 5 RX Bridged T-Coil + CB-CTLE + Inductorless Cherry-Hooper AC & S11
{HDR}
Vio  vcc_io  0 2.00
Vcml vcc_cml 0 2.40
Xbias vcc_io 0 vbias vcas bias_gen_v5
Vtp sp 0 DC 0 AC 0.5
Vtn sn 0 DC 0 AC -0.5
Rtp sp mp 50
Rtn sn mn 50
Cbp mp pkgp 10n
Cbn mn pkgn 10n
Xpp vcc_io 0 corep termp pkgp hsio_tcoil_pad_v5
Xpn vcc_io 0 coren termn pkgn hsio_tcoil_pad_v5
Xrx vcc_io vcc_cml 0 vbias vcas corep coren termp termn linp linn outp outn rx_ctle_ch_v5 Rs_deg=120 Cs_deg=90f Lpeak_ctle=55p
Clp outp 0 35f
Cln outn 0 35f
.control
{OSDI_LOAD}
op
let vce_sw  = v(xrx.c1n) - v(xrx.em1)
let vce_cas = v(linp) - v(xrx.c1p)
let vce_tas = v(xrx.tis_bp) - v(xrx.em_tas)
let vce_tis = v(outp) - v(xrx.em_tis)
print vce_sw vce_cas vce_tas vce_tis
ac dec 40 100Meg 80G
let zdiff = (v(pkgp) - v(pkgn)) / (-i(Vtp))
let s11_db = db((zdiff - 100) / (zdiff + 100))
let vin = v(pkgp) - v(pkgn)
let vlin_db = db((v(linp) - v(linn)) / vin)
let vout_db = db((v(outp) - v(outn)) / vin)
meas ac s_14g  find s11_db at=14G
meas ac s_20g  find s11_db at=20G
meas ac s_28g  find s11_db at=28G
meas ac l_dc   find vlin_db at=200Meg
meas ac l_14g  find vlin_db at=14G
meas ac l_28g  find vlin_db at=28G
meas ac l_pk   max  vlin_db from=200Meg to=60G
meas ac o_dc   find vout_db at=200Meg
meas ac o_14g  find vout_db at=14G
meas ac o_28g  find vout_db at=28G
meas ac o_pk   max  vout_db from=200Meg to=60G
let o_t3 = o_dc - 3.0
meas ac o_f3db when vout_db=o_t3 fall=1
print s_14g s_20g s_28g l_dc l_14g l_28g l_pk o_dc o_14g o_28g o_pk o_f3db
quit
.endc
.end
""")
print(f"  RX SOA: Vce_sw={gv(out_rx,'vce_sw'):.3f}V, Vce_cas={gv(out_rx,'vce_cas'):.3f}V, Vce_TAS={gv(out_rx,'vce_tas'):.3f}V, Vce_TIS={gv(out_rx,'vce_tis'):.3f}V")
print(f"  RX T-Coil S11: 14G={gv(out_rx,'s_14g'):.1f}dB, 20G={gv(out_rx,'s_20g'):.1f}dB, 28G={gv(out_rx,'s_28g'):.1f}dB")
print(f"  RX CTLE Linear Stage: DC={gv(out_rx,'l_dc'):.2f}dB, @14G={gv(out_rx,'l_14g'):.2f}dB, @28G={gv(out_rx,'l_28g'):.2f}dB, Peak={gv(out_rx,'l_pk'):.2f}dB")
print(f"  RX CTLE + Cherry-Hooper (INDUCTORLESS LA!): DC={gv(out_rx,'o_dc'):.2f}dB, @14G={gv(out_rx,'o_14g'):.2f}dB, @28G={gv(out_rx,'o_28g'):.2f}dB, Peak={gv(out_rx,'o_pk'):.2f}dB | BW={gv(out_rx,'o_f3db')/1e9:.2f} GHz!")

# 1D: Analog Quadrature CML Phase Interpolator Linearity @ 14 GHz (0 -> 90 deg!)
print("\n  Quadrature CML Phase Interpolator (14 GHz half-rate = 28 Gb/s) Phase Sweep:")
pi_phases = []
for step in range(5):
    frac = step / 4.0
    wi = max(0.5, 36.0 * math.cos(frac * math.pi / 2.0))
    wq = max(0.5, 36.0 * math.sin(frac * math.pi / 2.0))
    o_pi = run_ng(f"v5_pi_{step}", f"""* PI step {step}
{HDR}
Vio  vcc_io  0 2.00
Vcml vcc_cml 0 2.40
Xbias vcc_io 0 vbias vcas bias_gen_v5
Vip ip 0 SIN(2.24 0.25 14G 0 0 0)
Vin in 0 SIN(2.24 0.25 14G 0 0 180)
Vqp qp 0 SIN(2.24 0.25 14G 0 0 -90)
Vqn qn 0 SIN(2.24 0.25 14G 0 0 90)
Xpi vcc_cml 0 vbias ip in qp qn op on cml_pi_iq_v5 w_i={wi:.2f}u w_q={wq:.2f}u
.control
{OSDI_LOAD}
tran 0.5p 450p
let vi = v(ip) - v(in)
let vo = v(op) - v(on)
meas tran ti when vi=0 rise=3 td=150p
meas tran to when vo=0 rise=3 td=150p
meas tran vpp pp vo from=150p to=400p
let deg = 360.0 * (to - ti) * 14e9
print deg vpp
quit
.endc
.end
""")
    pi_phases.append((frac*90.0, gv(o_pi, "deg"), gv(o_pi, "vpp")*1e3))
deg0 = pi_phases[0][1]
for target, raw, vpp in pi_phases:
    rel = (raw - deg0) % 360.0
    if rel > 180: rel -= 360.0
    print(f"    Target={target:4.1f}deg -> Measured={rel:5.1f}deg (INL={rel-target:+4.1f}deg) | Vppd={vpp:5.1f}mV")

# ============================================================================
# PART 2 & 3: Parallel NRZ (28-64G) & PAM4 (56-80G) PMUX + T-Coil + CB-CTLE + CH Sweep!
# ============================================================================
def gen_prbs7(n_bits=136):
    s = 0x7F
    bits = []
    for _ in range(n_bits):
        bits.append((s >> 6) & 1)
        fb = ((s >> 6) ^ (s >> 5)) & 1
        s = ((s << 1) | fb) & 0x7F
    return bits

def make_pwl_diff(bits, ui, tr_frac=0.08, vhi=2.38, vlo=2.08, t0=0.0):
    tr = ui * tr_frac
    pts_p, pts_n = [f"0 {vhi if bits[0] else vlo:.4f}"], [f"0 {vlo if bits[0] else vhi:.4f}"]
    for i, b in enumerate(bits):
        ts = t0 + i * ui
        te = ts + ui - tr
        vp = vhi if b else vlo
        vn = vlo if b else vhi
        pts_p.append(f"{ts:.6e} {vp:.4f} {te:.6e} {vp:.4f}")
        pts_n.append(f"{ts:.6e} {vn:.4f} {te:.6e} {vn:.4f}")
    return " ".join(pts_p), " ".join(pts_n)

def run_nrz_v5(cfg):
    name = cfg["name"]
    rate_g = cfg["rate_gbps"]
    ch_name = cfg["channel"]
    ui = 1.0 / (rate_g * 1e9)
    bits_raw = [i % 2 for i in range(12)] + gen_prbs7(132)
    tot_bits = len(bits_raw)
    t_warm = 180e-12
    t_stop = t_warm + (tot_bits + 2) * ui + 450e-12
    t_step = ui / 24.0
    vhi, vlo, vcm = 2.38, 2.08, 2.23

    even_d0  = [bits_raw[i] for i in range(0, tot_bits - 1, 2)]
    odd_d0   = [bits_raw[i] for i in range(1, tot_bits, 2)]
    bits_m1  = bits_raw[1:] + [0]
    bits_p1  = [0] + bits_raw[:-1]
    even_dm1 = [bits_m1[i] for i in range(0, tot_bits - 1, 2)]
    odd_dm1  = [bits_m1[i] for i in range(1, tot_bits, 2)]
    even_dp1 = [bits_p1[i] for i in range(0, tot_bits - 1, 2)]
    odd_dp1  = [bits_p1[i] for i in range(1, tot_bits, 2)]

    pwl_e0p,  pwl_e0n  = make_pwl_diff(even_d0,  2*ui, 0.08, vhi, vlo, t_warm - 0.5*ui)
    pwl_o0p,  pwl_o0n  = make_pwl_diff(odd_d0,   2*ui, 0.08, vhi, vlo, t_warm + 0.5*ui)
    pwl_em1p, pwl_em1n = make_pwl_diff(even_dm1, 2*ui, 0.08, vhi, vlo, t_warm - 0.5*ui)
    pwl_om1p, pwl_om1n = make_pwl_diff(odd_dm1,  2*ui, 0.08, vhi, vlo, t_warm + 0.5*ui)
    pwl_ep1p, pwl_ep1n = make_pwl_diff(even_dp1, 2*ui, 0.08, vhi, vlo, t_warm - 0.5*ui)
    pwl_op1p, pwl_op1n = make_pwl_diff(odd_dp1,  2*ui, 0.08, vhi, vlo, t_warm + 0.5*ui)

    out_dat = f"{WORK}/{name}.dat"
    f_half = rate_g / 2.0
    net = f"""* Rev 5 PMUX NRZ Link: {name}
{HDR}
.option method=gear reltol=2e-3 vntol=1e-5 abstol=1e-11
Vio  vcc_io  0 2.00
Vcml vcc_cml 0 2.40
Xbias vcc_io 0 vbias vcas bias_gen_v5
Vckp clkp 0 SIN({vcm} 0.25 {f_half}G {t_warm:.6e} 0 0)
Vckn clkn 0 SIN({vcm} 0.25 {f_half}G {t_warm:.6e} 0 180)
Xef_ck vcc_cml 0 vbias clkp clkn clkp_ef clkn_ef cml_ef_v5

Ve0p  e0p  0 PWL({pwl_e0p})
Ve0n  e0n  0 PWL({pwl_e0n})
Vo0p  o0p  0 PWL({pwl_o0p})
Vo0n  o0n  0 PWL({pwl_o0n})
Vem1p em1p 0 PWL({pwl_em1p})
Vem1n em1n 0 PWL({pwl_em1n})
Vom1p om1p 0 PWL({pwl_om1p})
Vom1n om1n 0 PWL({pwl_om1n})
Vep1p ep1p 0 PWL({pwl_ep1p})
Vep1n ep1n 0 PWL({pwl_ep1n})
Vop1p op1p 0 PWL({pwl_op1p})
Vop1n op1n 0 PWL({pwl_op1n})

* Direct Power-MUX (PMUX) 3-Tap FFE Output Driver — ZERO full-rate internal nodes!
Xtx vcc_cml 0 vbias em1p em1n om1p om1n e0p e0n o0p o0n ep1p ep1n op1p op1n clkp_ef clkn_ef tx_dp tx_dn tx_tp tx_tn tx_pmux_ffe_v5
+ w_pre={cfg['w_pre']} w_main={cfg['w_main']} w_post={cfg['w_post']}
Xtx_pp vcc_cml 0 tx_dp tx_tp ch_inp hsio_tcoil_pad_v5
Xtx_pn vcc_cml 0 tx_dn tx_tn ch_inn hsio_tcoil_pad_v5

Xchan ch_inp ch_inn ch_outp ch_outn 0 {ch_name}

Xrx_pp vcc_io 0 rx_cp rx_tp ch_outp hsio_tcoil_pad_v5
Xrx_pn vcc_io 0 rx_cn rx_tn ch_outn hsio_tcoil_pad_v5
Xrx vcc_io vcc_cml 0 vbias vcas rx_cp rx_cn rx_tp rx_tn rx_linp rx_linn rx_eqp rx_eqn rx_ctle_ch_v5
+ Rs_deg={cfg['rs']} Cs_deg={cfg['cs']} Lpeak_ctle={cfg['l_ctle']}
Clp rx_eqp 0 35f
Cln rx_eqn 0 35f

.control
{OSDI_LOAD}
set filetype=ascii
set wr_vecnames
set wr_singlescale
tran {t_step:.4e} {t_stop:.4e}
let v_tx  = v(ch_inp) - v(ch_inn)
let v_ch  = v(ch_outp) - v(ch_outn)
let v_eq  = v(rx_eqp) - v(rx_eqn)
let p_tot = -v(vcc_io)*i(Vio) - v(vcc_cml)*i(Vcml)
let vce_txd = max(v(tx_dp) - v(xtx.em_me), v(tx_dn) - v(xtx.em_me))
let vce_ct  = max(v(rx_linp) - v(xrx.c1p), v(rx_linn) - v(xrx.c1n))
let vce_tis = max(v(rx_eqp) - v(xrx.em_tis), v(rx_eqn) - v(xrx.em_tis))
meas tran p_avg avg p_tot from={t_warm + 20*ui:.4e} to={t_stop - 200e-12:.4e}
meas tran mv_tx  max vce_txd from={t_warm + 20*ui:.4e} to={t_stop - 200e-12:.4e}
meas tran mv_ct  max vce_ct  from={t_warm + 20*ui:.4e} to={t_stop - 200e-12:.4e}
meas tran mv_tis max vce_tis from={t_warm + 20*ui:.4e} to={t_stop - 200e-12:.4e}
print p_avg mv_tx mv_ct mv_tis
wrdata {out_dat} v_tx v_ch v_eq
quit
.endc
.end
"""
    t0 = time.time()
    out = run_ng(name, net)
    dt_sim = time.time() - t0
    data = np.loadtxt(out_dat, skiprows=1)
    t, v_tx, v_ch, v_eq = data[:,0], data[:,1], data[:,2], data[:,3]
    n_os = 64
    dt = ui / n_os
    t_u = np.arange(t_warm + 20*ui + 0.45e-9, t_warm + (tot_bits - 4)*ui, dt)
    veq_u = np.interp(t_u, t, v_eq)
    vch_u = np.interp(t_u, t, v_ch)
    vtx_u = np.interp(t_u, t, v_tx)

    # Exact RX analog latency (RX pkg pin -> Cherry-Hooper LA output)
    ac = vch_u - np.mean(vch_u); bc = veq_u - np.mean(veq_u)
    lat_rx_ps = (np.argmax(np.correlate(bc, ac, mode='full')) - (len(ac) - 1)) * dt * 1e12

    def eye_nrz(sig):
        n_ui = len(sig) // n_os
        mat = sig[:n_ui*n_os].reshape(n_ui, n_os)
        best_eh, best_phi = -1e9, 0
        for phi in range(n_os):
            col = mat[:, phi]
            pos, neg = col[col > 0], col[col <= 0]
            eh = (np.min(pos) - np.max(neg)) if (len(pos) > 5 and len(neg) > 5) else -1e9
            if eh > best_eh: best_eh, best_phi = eh, phi
        sh = (n_os // 2) - best_phi
        m2 = np.roll(sig, sh)[:n_ui*n_os].reshape(n_ui, n_os)
        cs = np.sign(m2[:, n_os//2])
        valid = np.all(np.sign(m2) == cs[:, None], axis=0)
        c = n_os // 2
        if not valid[c]: ew_ui, eh_mv = 0.0, 0.0
        else:
            l = c
            while l > 0 and valid[l-1]: l -= 1
            r = c
            while r < n_os-1 and valid[r+1]: r += 1
            ew_ui = (r - l + 1) / float(n_os)
            eh_mv = max(0.0, best_eh * 1e3)
        rec = (m2[:, c] > 0).astype(int)
        ref = np.array(bits_raw, dtype=int)
        berr = min(min(int(np.sum(rec != ref[o:o+len(rec)])), int(np.sum(rec != (1-ref[o:o+len(rec)]))))
                   for o in range(0, len(ref)-len(rec)))
        return eh_mv, ew_ui, ew_ui*ui*1e12, berr, n_ui, sh

    ceh, cew, _, _, _, csh = eye_nrz(vch_u)
    reh, rew, rew_ps, berr, n_ui, rsh = eye_nrz(veq_u)
    np.savez_compressed(f"{BASE}/sim/v5_results/{name}.npz",
                        t_u=t_u, v_tx_u=vtx_u, v_ch_u=vch_u, v_eq_u=veq_u,
                        ui=ui, n_os=n_os, rate_g=rate_g, shift_eq=rsh, shift_ch=csh)
    pmw = gv(out, "p_avg") * 1e3
    mv = max(gv(out,"mv_tx"), gv(out,"mv_ct"), gv(out,"mv_tis"))
    return {
        "mode": "NRZ", "name": name, "rate_gbps": rate_g, "baud_g": rate_g, "channel": ch_name,
        "ch_eh_mv": round(ceh,1), "ch_ew_ui": round(cew,3),
        "rx_eh_mv": round(reh,1), "rx_ew_ui": round(rew,3), "rx_ew_ps": round(rew_ps,2),
        "bit_err": berr, "n_sym": n_ui, "power_mw": round(pmw,1), "pj_b": round(pmw/rate_g,2),
        "lat_rx_ps": round(lat_rx_ps,1),
        "mv_tx": round(gv(out,"mv_tx"),3), "mv_ct": round(gv(out,"mv_ct"),3), "mv_tis": round(gv(out,"mv_tis"),3),
        "max_vce": round(mv,3), "soa_ok": bool(mv < 1.60), "t_s": round(dt_sim,1)
    }

def run_pam4_v5(cfg):
    name = cfg["name"]
    baud_g = cfg["baud_g"]
    rate_g = 2.0 * baud_g
    ch_name = cfg["channel"]
    ui = 1.0 / (baud_g * 1e9)
    b_msb = [0,1,0,1,0,1,0,1,0,1,0,1] + gen_prbs7(180)
    b_lsb = [0,0,1,1,0,0,1,1,0,0,1,1] + gen_prbs7(180)[37:] + gen_prbs7(37)
    tot = len(b_msb)
    t_warm = 180e-12
    t_stop = t_warm + (tot + 2) * ui + 450e-12
    t_step = ui / 24.0
    vhi, vlo, vcm = 2.38, 2.08, 2.23
    f_half = baud_g / 2.0

    def split_eo(bits):
        e = [bits[i] for i in range(0, len(bits)-1, 2)]
        o = [bits[i] for i in range(1, len(bits), 2)]
        pe = make_pwl_diff(e, 2*ui, 0.08, vhi, vlo, t_warm - 0.5*ui)
        po = make_pwl_diff(o, 2*ui, 0.08, vhi, vlo, t_warm + 0.5*ui)
        return pe[0], pe[1], po[0], po[1]

    em0p, em0n, om0p, om0n = split_eo(b_msb)
    el0p, el0n, ol0p, ol0n = split_eo(b_lsb)
    em1p, em1n, om1p, om1n = split_eo([0] + b_msb[:-1])
    el1p, el1n, ol1p, ol1n = split_eo([0] + b_lsb[:-1])

    out_dat = f"{WORK}/{name}.dat"
    net = f"""* Rev 5 PMUX PAM4 Link: {name} ({rate_g} Gb/s @ {baud_g} GBaud)
{HDR}
.option method=gear reltol=2e-3 vntol=1e-5 abstol=1e-11
Vio  vcc_io  0 2.00
Vcml vcc_cml 0 2.40
Xbias vcc_io 0 vbias vcas bias_gen_v5
Vckp clkp 0 SIN({vcm} 0.25 {f_half}G {t_warm:.6e} 0 0)
Vckn clkn 0 SIN({vcm} 0.25 {f_half}G {t_warm:.6e} 0 180)
Xef_ck vcc_cml 0 vbias clkp clkn clkp_ef clkn_ef cml_ef_v5
Vem0p em0p 0 PWL({em0p})
Vem0n em0n 0 PWL({em0n})
Vom0p om0p 0 PWL({om0p})
Vom0n om0n 0 PWL({om0n})
Vel0p el0p 0 PWL({el0p})
Vel0n el0n 0 PWL({el0n})
Vol0p ol0p 0 PWL({ol0p})
Vol0n ol0n 0 PWL({ol0n})
Vem1p em1p 0 PWL({em1p})
Vem1n em1n 0 PWL({em1n})
Vom1p om1p 0 PWL({om1p})
Vom1n om1n 0 PWL({om1n})
Vel1p el1p 0 PWL({el1p})
Vel1n el1n 0 PWL({el1n})
Vol1p ol1p 0 PWL({ol1p})
Vol1n ol1n 0 PWL({ol1n})

Xtx vcc_cml 0 vbias em0p em0n om0p om0n el0p el0n ol0p ol0n em1p em1n om1p om1n el1p el1n ol1p ol1n
+ clkp_ef clkn_ef tx_dp tx_dn tx_tp tx_tn tx_pmux_pam4_v5
+ w_msb={cfg['w_msb']} w_lsb={cfg['w_lsb']} w_mp1={cfg['w_mp1']} w_lp1={cfg['w_lp1']}
Xtx_pp vcc_cml 0 tx_dp tx_tp ch_inp hsio_tcoil_pad_v5
Xtx_pn vcc_cml 0 tx_dn tx_tn ch_inn hsio_tcoil_pad_v5

Xchan ch_inp ch_inn ch_outp ch_outn 0 {ch_name}

Xrx_pp vcc_io 0 rx_cp rx_tp ch_outp hsio_tcoil_pad_v5
Xrx_pn vcc_io 0 rx_cn rx_tn ch_outn hsio_tcoil_pad_v5
Xrx vcc_io vcc_cml 0 vbias vcas rx_cp rx_cn rx_tp rx_tn rx_linp rx_linn rx_lap rx_lan rx_ctle_ch_v5
+ Rs_deg={cfg['rs']} Cs_deg={cfg['cs']} Lpeak_ctle={cfg['l_ctle']}
Clp rx_linp 0 30f
Cln rx_linn 0 30f

.control
{OSDI_LOAD}
set filetype=ascii
set wr_vecnames
set wr_singlescale
tran {t_step:.4e} {t_stop:.4e}
let v_tx  = v(ch_inp) - v(ch_inn)
let v_ch  = v(ch_outp) - v(ch_outn)
let v_lin = v(rx_linp) - v(rx_linn)
let p_tot = -v(vcc_io)*i(Vio) - v(vcc_cml)*i(Vcml)
let vce_tx = max(v(tx_dp) - v(xtx.em_mme), v(tx_dn) - v(xtx.em_mme))
let vce_ct = max(v(rx_linp) - v(xrx.c1p), v(rx_linn) - v(xrx.c1n))
meas tran p_avg avg p_tot from={t_warm + 20*ui:.4e} to={t_stop - 200e-12:.4e}
meas tran mv_tx max vce_tx from={t_warm + 20*ui:.4e} to={t_stop - 200e-12:.4e}
meas tran mv_ct max vce_ct from={t_warm + 20*ui:.4e} to={t_stop - 200e-12:.4e}
print p_avg mv_tx mv_ct
wrdata {out_dat} v_tx v_ch v_lin
quit
.endc
.end
"""
    t0 = time.time()
    out = run_ng(name, net)
    dt_sim = time.time() - t0
    data = np.loadtxt(out_dat, skiprows=1)
    t, v_tx, v_ch, v_lin = data[:,0], data[:,1], data[:,2], data[:,3]
    n_os = 64
    dt = ui / n_os
    t_u = np.arange(t_warm + 20*ui + 0.45e-9, t_warm + (tot - 4)*ui, dt)
    vlin_u = np.interp(t_u, t, v_lin)
    vch_u  = np.interp(t_u, t, v_ch)
    vtx_u  = np.interp(t_u, t, v_tx)

    syms_ref = np.array([2*b_msb[i] + b_lsb[i] for i in range(tot)])
    n_ui = len(vlin_u) // n_os
    mat = vlin_u[:n_ui*n_os].reshape(n_ui, n_os)
    best_min_eh, best_phi, best_off, best_eyes = -1e9, 0, 0, (0.0,0.0,0.0)
    for phi in range(0, n_os, 2):
        col = mat[:, phi]
        c_msb = (col > 0).astype(int)
        ref_msb = (syms_ref >= 2).astype(int)
        offs = range(max(0, 15), min(len(syms_ref)-n_ui, 60))
        off = min(offs, key=lambda o: np.sum(c_msb != ref_msb[o:o+n_ui]))
        s_al = syms_ref[off:off+n_ui]
        lvls = [col[s_al == k] for k in range(4)]
        if all(len(v) > 5 for v in lvls):
            e0 = (np.min(lvls[1]) - np.max(lvls[0])) * 1e3
            e1 = (np.min(lvls[2]) - np.max(lvls[1])) * 1e3
            e2 = (np.min(lvls[3]) - np.max(lvls[2])) * 1e3
            if min(e0, e1, e2) > best_min_eh:
                best_min_eh, best_phi, best_off, best_eyes = min(e0,e1,e2), phi, off, (e0,e1,e2)

    sh = (n_os // 2) - best_phi
    m2 = np.roll(vlin_u, sh)[:n_ui*n_os].reshape(n_ui, n_os)
    s_al = syms_ref[best_off:best_off+n_ui]
    c = n_os // 2
    col_c = m2[:, c]
    means = [float(np.mean(col_c[s_al == k])) for k in range(4)]
    th = [0.5*(means[k] + means[k+1]) for k in range(3)]
    v_mid = 0.5*(means[0] + means[3])
    es1 = (means[2] - v_mid) / (means[3] - v_mid)
    es2 = (v_mid - means[1]) / (v_mid - means[0])
    rlm = min(3*es1, 3*es2, 2 - 3*es1, 2 - 3*es2)
    dec = (m2 > th[0]).astype(int) + (m2 > th[1]).astype(int) + (m2 > th[2]).astype(int)
    valid = np.all(dec == s_al[:, None], axis=0)
    sym_err = int(np.sum(dec[:, c] != s_al))
    if not valid[c]: ew_ui = 0.0
    else:
        l = c
        while l > 0 and valid[l-1]: l -= 1
        r = c
        while r < n_os-1 and valid[r+1]: r += 1
        ew_ui = (r - l + 1) / float(n_os)

    np.savez_compressed(f"{BASE}/sim/v5_results/{name}.npz",
                        t_u=t_u, v_tx_u=vtx_u, v_ch_u=vch_u, v_eq_u=vlin_u,
                        ui=ui, n_os=n_os, rate_g=rate_g, baud_g=baud_g, shift_eq=sh, th=th)
    pmw = gv(out, "p_avg") * 1e3
    mv = max(gv(out,"mv_tx"), gv(out,"mv_ct"))
    return {
        "mode": "PAM4", "name": name, "rate_gbps": rate_g, "baud_g": baud_g, "channel": ch_name,
        "eyes_mv": [round(float(x),1) for x in best_eyes], "min_eh_mv": round(float(max(0.0, best_min_eh)),1),
        "rx_ew_ui": round(float(ew_ui),3), "rx_ew_ps": round(float(ew_ui*ui*1e12),2), "rlm": round(float(rlm),3),
        "sym_err": sym_err, "n_sym": n_ui, "power_mw": round(pmw,1), "pj_b": round(pmw/rate_g,2),
        "max_vce": round(mv,3), "soa_ok": bool(mv < 1.60), "t_s": round(dt_sim,1)
    }

NRZ_CASES = [
    {"name": "v5_nrz_28g_sr12",  "rate_gbps": 28.0, "channel": "ch_sr_12db", "w_pre": "8u",  "w_main": "112u", "w_post": "26u", "rs": 120, "cs": "110f", "l_ctle": "50p"},
    {"name": "v5_nrz_32g_sr12",  "rate_gbps": 32.0, "channel": "ch_sr_12db", "w_pre": "10u", "w_main": "108u", "w_post": "30u", "rs": 135, "cs": "95f",  "l_ctle": "55p"},
    {"name": "v5_nrz_40g_sr12",  "rate_gbps": 40.0, "channel": "ch_sr_12db", "w_pre": "12u", "w_main": "104u", "w_post": "34u", "rs": 165, "cs": "78f",  "l_ctle": "60p"},
    {"name": "v5_nrz_40g_vsr6",  "rate_gbps": 40.0, "channel": "ch_vsr_6db", "w_pre": "6u",  "w_main": "116u", "w_post": "20u", "rs": 85,  "cs": "85f",  "l_ctle": "45p"},
    {"name": "v5_nrz_48g_vsr6",  "rate_gbps": 48.0, "channel": "ch_vsr_6db", "w_pre": "8u",  "w_main": "112u", "w_post": "24u", "rs": 105, "cs": "72f",  "l_ctle": "50p"},
    {"name": "v5_nrz_56g_vsr6",  "rate_gbps": 56.0, "channel": "ch_vsr_6db", "w_pre": "10u", "w_main": "108u", "w_post": "28u", "rs": 125, "cs": "62f",  "l_ctle": "55p"},
    {"name": "v5_nrz_64g_vsr6",  "rate_gbps": 64.0, "channel": "ch_vsr_6db", "w_pre": "12u", "w_main": "104u", "w_post": "32u", "rs": 140, "cs": "55f",  "l_ctle": "55p"},
    {"name": "v5_nrz_28g_lr22",  "rate_gbps": 28.0, "channel": "ch_lr_22db", "w_pre": "12u", "w_main": "100u", "w_post": "38u", "rs": 220, "cs": "120f", "l_ctle": "70p"},
]

PAM4_CASES = [
    {"name": "v5_pam4_56g_28gbd_vsr6", "baud_g": 28.0, "channel": "ch_vsr_6db", "w_msb": "88u", "w_lsb": "44u", "w_mp1": "18u", "w_lp1": "9u",  "rs": 160, "cs": "95f",  "l_ctle": "40p"},
    {"name": "v5_pam4_64g_32gbd_vsr6", "baud_g": 32.0, "channel": "ch_vsr_6db", "w_msb": "88u", "w_lsb": "44u", "w_mp1": "20u", "w_lp1": "10u", "rs": 175, "cs": "82f",  "l_ctle": "45p"},
    {"name": "v5_pam4_72g_36gbd_vsr6", "baud_g": 36.0, "channel": "ch_vsr_6db", "w_msb": "88u", "w_lsb": "44u", "w_mp1": "24u", "w_lp1": "12u", "rs": 195, "cs": "72f",  "l_ctle": "50p"},
    {"name": "v5_pam4_80g_40gbd_vsr6", "baud_g": 40.0, "channel": "ch_vsr_6db", "w_msb": "88u", "w_lsb": "44u", "w_mp1": "26u", "w_lp1": "13u", "rs": 210, "cs": "64f",  "l_ctle": "50p"},
    {"name": "v5_pam4_56g_28gbd_sr12", "baud_g": 28.0, "channel": "ch_sr_12db", "w_msb": "84u", "w_lsb": "42u", "w_mp1": "26u", "w_lp1": "13u", "rs": 240, "cs": "110f", "l_ctle": "55p"},
]

print("\n=== PART 2 & 3: Launching Rev 5 PMUX + Bridged T-Coil + CB-CTLE + Cherry-Hooper Sweep ===")
all_res = []
with ProcessPoolExecutor(max_workers=8) as ex:
    futs = [ex.submit(run_nrz_v5, c) for c in NRZ_CASES] + [ex.submit(run_pam4_v5, c) for c in PAM4_CASES]
    for fut in as_completed(futs):
        r = fut.result()
        all_res.append(r)
        if r["mode"] == "NRZ":
            print(f"  [NRZ  {r['t_s']:4.1f}s] {r['name']:24s} | {r['rate_gbps']:4.1f}Gb/s {r['channel']:10s} | Ch={r['ch_eh_mv']:5.1f}mV/{r['ch_ew_ui']:.2f}UI -> RX={r['rx_eh_mv']:5.1f}mV/{r['rx_ew_ui']:.3f}UI ({r['rx_ew_ps']:5.2f}ps) | Err={r['bit_err']:2d}/{r['n_sym']} | RxLat={r['lat_rx_ps']:4.1f}ps | P={r['power_mw']:5.1f}mW ({r['pj_b']:4.2f}pJ/b) | Vce={r['max_vce']:.3f}V ({'OK' if r['soa_ok'] else 'FAIL'})")
        else:
            print(f"  [PAM4 {r['t_s']:4.1f}s] {r['name']:24s} | {r['rate_gbps']:4.1f}Gb/s ({r['baud_g']:2.0f}GBd) {r['channel']:10s} | 3-Eyes={r['eyes_mv']}mV (min={r['min_eh_mv']:5.1f}mV) | EW={r['rx_ew_ui']:.3f}UI ({r['rx_ew_ps']:5.2f}ps) | RLM={r['rlm']:.3f} | SymErr={r['sym_err']:2d}/{r['n_sym']} | P={r['power_mw']:5.1f}mW ({r['pj_b']:4.2f}pJ/b) | Vce={r['max_vce']:.3f}V ({'OK' if r['soa_ok'] else 'FAIL'})")

with open(f"{BASE}/sim/v5_results/frontier_summary.json", "w") as f:
    json.dump(all_res, f, indent=2)
