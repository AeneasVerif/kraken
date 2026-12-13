#!/usr/bin/env python3
import os, subprocess, re

NGSPICE = os.environ.get("NGSPICE", os.path.expanduser("~/.local/eda/ngspice/bin/ngspice"))
_pdk_env = os.environ.get("PDK_ROOT", os.path.expanduser("~/.local/eda/pdks"))
PDK = _pdk_env if os.path.isdir(os.path.join(_pdk_env, "libs.tech")) else os.path.join(_pdk_env, "ihp-sg13g2")
MOD = f"{PDK}/libs.tech/ngspice/models"
OSDI = f"{PDK}/libs.tech/ngspice/osdi"
WORK = "/tmp/ams_setup/char"
os.makedirs(WORK, exist_ok=True)

def run_ng(name, netlist):
    sp = f"{WORK}/{name}.sp"
    with open(sp, "w") as f:
        f.write(netlist)
    res = subprocess.run([NGSPICE, "-b", sp], capture_output=True, text=True)
    if res.returncode != 0:
        print(f"FAIL {name}:\n{res.stdout[-800:]}\n{res.stderr[-800:]}")
        raise RuntimeError(f"ngspice failed for {name}")
    return res.stdout

# 1. npn13G2 Nx=1 fT vs Ic across corners at Vce=1.0V
print("=== 1. IHP SG13G2 npn13G2 (Nx=1) fT vs Ic (Vce=1.0V, extracted at f=20GHz) ===")
for corner in ["hbt_typ", "hbt_wcs", "hbt_bcs"]:
    vbes = [0.78, 0.82, 0.85, 0.87, 0.89, 0.91, 0.93, 0.95, 0.97]
    best_ft, best_ic, best_vbe = 0.0, 0.0, 0.0
    rows = []
    for vbe in vbes:
        net = f"""* HBT fT extraction
.lib {MOD}/cornerHBT.lib {corner}
Vce c 0 DC 1.0
Vbe b 0 DC {vbe} AC 1
Xq1 c b 0 0 npn13G2 Nx=1
.control
op
let ic_dc = -i(Vce)
let ib_dc = -i(Vbe)
let beta_dc = ic_dc / ib_dc
print ic_dc ib_dc beta_dc
ac dec 20 1G 100G
let h21_mag = mag(i(Vce)/i(Vbe))
meas ac h21_20g find h21_mag at=20G
let ft_ghz = 20.0 * h21_20g
print ft_ghz
quit
.endc
.end
"""
        out = run_ng(f"hbt_{corner}_{vbe}", net)
        m_ic = re.search(r"ic_dc\s*=\s*([0-9eE.+\-]+)", out)
        m_bt = re.search(r"beta_dc\s*=\s*([0-9eE.+\-]+)", out)
        m_ft = re.search(r"ft_ghz\s*=\s*([0-9eE.+\-]+)", out)
        if m_ic and m_ft:
            ic = float(m_ic.group(1)) * 1e3
            bt = float(m_bt.group(1))
            ft = float(m_ft.group(1))
            rows.append((vbe, ic, bt, ft))
            if ft > best_ft:
                best_ft, best_ic, best_vbe = ft, ic, vbe
    print(f"  [{corner:7s}] Peak fT = {best_ft:6.1f} GHz @ Ic = {best_ic:5.2f} mA/finger (Vbe={best_vbe:.2f}V)")
    if corner == "hbt_typ":
        for vbe, ic, bt, ft in rows:
            print(f"      Vbe={vbe:.2f}V | Ic={ic:6.3f} mA | beta={bt:6.1f} | fT={ft:6.1f} GHz")

# 2. sg13_lv_nmos fT (W=10u, L=0.13u, ng=10) at Vds=0.8V
print("\n=== 2. IHP SG13G2 sg13_lv_nmos (W=10u, L=0.13u, ng=10) fT & Id ===")
for vgs in [0.55, 0.65, 0.75, 0.85, 1.00, 1.20]:
    net = f"""* LV NMOS fT extraction
.lib {MOD}/cornerMOSlv.lib mos_tt
Vds d 0 DC 0.8
Vgs g 0 DC {vgs} AC 1
Xm1 d g 0 0 sg13_lv_nmos w=10u l=0.13u ng=10
.control
pre_osdi {OSDI}/psp103.osdi
pre_osdi {OSDI}/psp103_nqs.osdi
op
let id_ma = -i(Vds)*1e3
print id_ma
ac dec 20 100Meg 50G
let h21_mag = mag(i(Vds)/i(Vgs))
meas ac h21_5g find h21_mag at=5G
let ft_ghz = 5.0 * h21_5g
print ft_ghz
quit
.endc
.end
"""
    out = run_ng(f"nmos_{vgs}", net)
    m_id = re.search(r"id_ma\s*=\s*([0-9eE.+\-]+)", out)
    m_ft = re.search(r"ft_ghz\s*=\s*([0-9eE.+\-]+)", out)
    print(f"  Vgs={vgs:.2f}V (Vds=0.8V) | Id={float(m_id.group(1)):6.3f} mA | fT={float(m_ft.group(1)):5.1f} GHz")

# 3. 50-ohm rppd & rsil resistor geometry sizing
print("\n=== 3. Precision 50-ohm Resistor Sizing (rppd & rsil) ===")
for rtype, w_um, l_um in [("rppd", 4.0, 0.50), ("rppd", 6.0, 0.85), ("rppd", 8.0, 1.25), ("rppd", 10.0, 1.60), ("rsil", 2.0, 12.0), ("rsil", 3.0, 19.5)]:
    net = f"""* Resistor char
.lib {MOD}/cornerRES.lib res_typ
V1 p 0 DC 0.1 AC 1
Xr1 p 0 0 {rtype} w={w_um}u l={l_um}u
.control
pre_osdi {OSDI}/r3_cmc.osdi
op
let r_dc = 0.1 / (-i(V1))
print r_dc
ac dec 20 100Meg 50G
let imag_y = imag(-i(V1))
meas ac imy_10g find imag_y at=10G
let c_par_ff = (imy_10g / (2 * 3.14159265 * 10e9)) * 1e15
print c_par_ff
quit
.endc
.end
"""
    out = run_ng(f"res_{rtype}_{w_um}_{l_um}", net)
    m_r = re.search(r"r_dc\s*=\s*([0-9eE.+\-]+)", out)
    m_c = re.search(r"c_par_ff\s*=\s*([0-9eE.+\-]+)", out)
    print(f"  {rtype:4s} w={w_um:4.1f}u l={l_um:5.2f}u -> R_dc = {float(m_r.group(1)):6.2f} ohm, C_par = {float(m_c.group(1)):5.2f} fF")

# 4. 2kV HBM ESD diode pair capacitance
print("\n=== 4. Foundry 2kV HBM ESD Diode Pair Capacitance (diodevdd_2kv + diodevss_2kv) ===")
for vpad in [0.9, 1.4, 1.8]:
    net = f"""* ESD cap extraction
.include {MOD}/sg13g2_esd.lib
Vvdd vdd 0 DC 2.2
Vpad pad 0 DC {vpad} AC 1
Xesdp vdd pad 0 diodevdd_2kv
Xesdn vdd pad 0 diodevss_2kv
.control
ac dec 20 100Meg 50G
let imag_y = imag(-i(Vpad))
meas ac imy_10g find imag_y at=10G
let c_esd_ff = (imy_10g / (2 * 3.14159265 * 10e9)) * 1e15
print c_esd_ff
quit
.endc
.end
"""
    out = run_ng(f"esd_cap_{vpad}", net)
    m_ce = re.search(r"c_esd_ff\s*=\s*([0-9eE.+\-]+)", out)
    print(f"  diodevdd_2kv + diodevss_2kv @ Vdd=2.2V, Vpad={vpad:.1f}V -> C_esd = {float(m_ce.group(1)):5.2f} fF")
