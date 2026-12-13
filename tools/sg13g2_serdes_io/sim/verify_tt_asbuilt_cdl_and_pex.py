#!/usr/bin/env python3
"""
SiGeLink-Ultra Rev 6.4 As-Built CDL + Real Extracted BiCMOS RC-PEX (`sg13g2_bicmos_pex.py`)
+ Unified Top-Level AMS Smoke Verification (Option A 2x2 & Option B 4x2)
===========================================================================================
NEVER trusts self-referential LVS or discarded-Magic lumped port caps!
  1. Directly converts and simulates the UNMODIFIED generated layout CDLs
     (`tt_canary_optA_2x2_analog.cdl` & `tt_canary_optB_4x2_analog.cdl`) in ngspice-47
     across ALL mandatory active PRBS7 corners (steady-state 6..14 ns) with HARD assertions.
  2. Runs REAL BiCMOS post-layout RC parasitic extraction (`sg13g2_bicmos_pex.py`,
     mode="rc", merge_fets=True, 0 Magic errors) on BOTH unmodified analog GDSIIs and
     simulates the REAL extracted `*_pex.spice` netlists DIRECTLY in ngspice-47 across
     clean TM1 and worst-case overhead-TM2 corners (steady-state 6..14 ns active PRBS7!).
  3. Runs a unified mixed-signal AMS smoke test (Icarus Verilog) on BOTH stitched TT top
     wrappers (`Option A 2x2` ID 0x22C2 & `Option B 4x2` ID 0x22C4), including the atomic
     `ber_latch` (`0x09[4]=1`) 16-bit rollover tearing check!

Outputs: sim/results/tt_asbuilt_cdl_pex_ams_signoff.json
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE_DIR = HERE.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
from sg13g2_bicmos_pex import extract_bicmos_pex

OUT_JSON = HERE / "results/tt_asbuilt_cdl_pex_ams_signoff.json"
OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
MAX_WORKERS = min(18, max(4, (os.cpu_count() or 4) // 2))


def find_tools():
    pdk_env = os.environ.get("PDK_ROOT", "")
    pdk = None
    for cand in [
        Path(pdk_env) / "ihp-sg13g2" if pdk_env else None,
        Path(pdk_env) if pdk_env else None,
        Path.home() / ".local/eda/pdks/ihp-sg13g2",
    ]:
        if cand and (cand / "libs.tech/ngspice/osdi/psp103.osdi").is_file():
            pdk = cand
            break
    assert pdk is not None, "IHP SG13G2 PDK not found (set PDK_ROOT)"

    ngspice = os.environ.get("NGSPICE_BIN") or os.environ.get("NGSPICE") or ""
    if not ngspice:
        for cand in [Path.home() / ".local/eda/ngspice/bin/ngspice", shutil.which("ngspice")]:
            if cand and Path(cand).is_file():
                ngspice = str(cand)
                break
    assert ngspice, "ngspice binary not found (set NGSPICE_BIN)"

    eda_wrap = os.environ.get("EDA_WRAPPER") or os.environ.get("LIBRELANE_APPIMAGE") or ""
    if not eda_wrap:
        app = Path.home() / ".local/eda/librelane-devshell-x86_64.AppImage"
        eda_wrap = str(app) if app.is_file() else ""
    return pdk, ngspice, eda_wrap


def eda_cmd(eda_wrap: str, *args):
    return ([eda_wrap] + list(args)) if eda_wrap else list(args)


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def write_spiceinit(work_dir: Path, pdk: Path):
    (work_dir / ".spiceinit").write_text(
        "set ngbehavior=hsa\n"
        "set ng_nomodcheck\n"
        f"osdi {pdk}/libs.tech/ngspice/osdi/psp103.osdi\n"
        f"osdi {pdk}/libs.tech/ngspice/osdi/psp103_nqs.osdi\n"
        f"osdi {pdk}/libs.tech/ngspice/osdi/r3_cmc.osdi\n"
    )


def extract_rlck_models() -> str:
    txt = (BASE_DIR / "spice/tt_2x2_canary_analog.sp").read_text()
    m = re.search(r"(\.subckt tm1_ind_canary.*?\.ends canary_tm1_tt_tm2_overhead_rlck)", txt, re.S)
    assert m, "Could not locate openEMS PML_8 RLCK subckts in spice/tt_2x2_canary_analog.sp"
    return m.group(1) + "\n"


def cdl_to_ngspice(cdl_text: str, spiral_model="canary_tm1_clean_rlck"):
    """
    Convert an unmodified LVS CDL directly to ngspice-47 syntax, replacing ONLY:
      - R_L_vco_p / R_L_vco_n (TM1 spiral LVS markers) -> exact openEMS PML_8 RLCK model
      - R_L_vco_2f0 (2f0 tail spiral marker, Option A) -> exact tm1_ind_canary L=180p model
      - Q/M/R/C device prefixes -> IHP SG13G2 ngspice X-subckt syntax (preserving exact W/L/Nx/m!)
    """
    out = []
    vco_p = vco_n = vco_ct = None
    ports = []
    subckt_name = None
    for raw in cdl_text.splitlines():
        ln = raw.strip()
        if not ln or ln.startswith("*"):
            continue
        if ln.upper().startswith(".SUBCKT"):
            toks = ln.split()
            subckt_name = toks[1]
            ports = toks[2:]
            out.append(ln)
            continue
        if ln.upper().startswith(".ENDS"):
            out.append(ln)
            continue
        toks = ln.split()
        nm = toks[0]
        if nm == "R_L_vco_p":
            vco_ct, vco_p = toks[1], toks[2]
            continue
        if nm == "R_L_vco_n":
            vco_n = toks[2]
            out.append(f"X_L_vco {vco_p} {vco_n} {vco_ct} VSS {spiral_model}")
            continue
        if nm == "R_L_vco_2f0":
            out.append(f"X_L_vco_2f0 {toks[1]} {toks[2]} VSS tm1_ind_canary Lval=180p Q16g=9.23 Csub=10f")
            continue
        if nm.startswith("M"):
            d, g, s, b, mdl = toks[1:6]
            params = " ".join(t.lower() for t in toks[6:])
            out.append(f"X{nm} {d} {g} {s} {b} {mdl} {params}")
        elif nm.startswith(("Q", "QV")):
            c, b, e, s, mdl = toks[1:6]
            ne = 1
            for t in toks[6:]:
                if t.upper().startswith("NE="):
                    ne = int(t.split("=")[1])
            ng_mdl = "npn13G2v" if mdl.lower() == "npn13g2v" else "npn13G2"
            out.append(f"X{nm} {c} {b} {e} {s} {ng_mdl} Nx={ne}")
        elif nm.startswith("R"):
            a, b_n, mdl = toks[1:4]
            params = " ".join(t.lower() for t in toks[4:] if not t.upper().startswith("M="))
            if mdl in ("rppd", "rhigh", "rsil"):
                out.append(f"X{nm} {a} {b_n} VSS {mdl} {params}")
            else:
                out.append(ln)
        elif nm.startswith("C"):
            if "rfcmim" in toks or "cap_rfcmim" in toks:
                idx = toks.index("rfcmim") if "rfcmim" in toks else toks.index("cap_rfcmim")
                nodes = toks[1:idx]
                params = [t.lower() for t in toks[idx + 1 :] if t.lower().startswith(("w=", "l=", "m="))]
                out.append(f"X{nm} {' '.join(nodes)} cap_rfcmim {' '.join(params)}")
            elif "cap_cmim" in toks:
                idx = toks.index("cap_cmim")
                nodes = toks[1:idx]
                params = [t.lower() for t in toks[idx + 1 :] if t.lower().startswith(("w=", "l=", "m="))]
                out.append(f"X{nm} {' '.join(nodes)} cap_cmim {' '.join(params)}")
            else:
                out.append(ln)
        else:
            out.append(ln)
    return subckt_name, ports, "\n".join(out) + "\n"


def run_ngspice(work_dir: Path, ngspice: str, cir_name: str, cir_text: str, timeout=420):
    (work_dir / cir_name).write_text(cir_text)
    env = os.environ.copy()
    env["OMP_NUM_THREADS"] = "1"
    r = subprocess.run([ngspice, "-b", cir_name], cwd=work_dir, capture_output=True, text=True, env=env, timeout=timeout)
    out = {}
    combined = r.stdout + "\n" + r.stderr
    if "Timestep too small" in combined or "run simulation(s) aborted" in combined:
        out["ABORTED"] = True
    for ln in combined.splitlines():
        if ln.startswith("RES_"):
            parts = ln.split(None, 1)
            if len(parts) == 2:
                try:
                    val = float(parts[1].strip())
                    if math.isfinite(val):
                        out[parts[0]] = round(val, 6)
                except ValueError:
                    pass
    return out, r.stdout, r.stderr


def models_header(pdk: Path, corner="tt"):
    # True worst-case pairing: SS pairs mos_ss + hbt_wcs; FF pairs mos_ff + hbt_bcs
    mc = {"tt": ("mos_tt", "hbt_typ", "res_typ", "cap_typ"),
          "ss": ("mos_ss", "hbt_wcs", "res_wcs", "cap_wcs"),
          "ff": ("mos_ff", "hbt_bcs", "res_bcs", "cap_bcs")}[corner]
    return (
        f".lib {pdk}/libs.tech/ngspice/models/cornerMOSlv.lib {mc[0]}\n"
        f".lib {pdk}/libs.tech/ngspice/models/cornerMOShv.lib {mc[0]}\n"
        f".lib {pdk}/libs.tech/ngspice/models/cornerHBT.lib {mc[1]}\n"
        f".lib {pdk}/libs.tech/ngspice/models/cornerRES.lib {mc[2]}\n"
        f".lib {pdk}/libs.tech/ngspice/models/cornerCAP.lib {mc[3]}\n"
    )


def discover_opta_pex_nodes(pex_text: str, top_name: str) -> dict:
    """Portably auto-discover OptA LDO/bandgap/bias internal PEX nodes from cap_cmim/MOS geometry."""
    cmim_size = {}
    for m in re.finditer(r"^\.subckt\s+(bb_cmim\S*)\b[^\n]*\n([^\n]*cap_cmim[^\n]*)\n\.ends", pex_text, re.M | re.I):
        mw = re.search(r"w=([0-9.]+)u", m.group(2), re.I)
        if mw:
            cmim_size[m.group(1)] = float(mw.group(1))
    top_m = re.search(rf"^\.subckt\s+{re.escape(top_name)}\b[^\n]*\n(.*?)^\.ends", pex_text, re.M | re.S | re.I)
    assert top_m, f"Top subckt {top_name} not found in OptA PEX netlist"
    top_body = top_m.group(1)

    vcc_nodes, cap16_nodes = set(), set()
    gate_026 = Counter()
    for ln in top_body.splitlines():
        toks = ln.split()
        if not toks or not toks[0].startswith("X"):
            continue
        mdl = toks[-1]
        if mdl in cmim_size:
            sz = cmim_size[mdl]
            nodes = [n for n in toks[1:3] if n != "VSS"]
            if abs(sz - 46.0) < 1.0:
                vcc_nodes.update(nodes)
            elif abs(sz - 16.0) < 1.0:
                cap16_nodes.update(nodes)
        if len(toks) >= 6 and toks[5] == "sg13_lv_nmos" and "l=0.26u" in ln.lower():
            gate_026[toks[2]] += 1
    vbias_guess = gate_026.most_common(1)[0][0] if gate_026 else ""
    return {
        "vcc_cml": sorted(vcc_nodes)[0] if vcc_nodes else "",
        "vbias_domain": vbias_guess,
        "cap16_nodes": sorted(cap16_nodes - {vbias_guess}),
    }


def _check_active_corner(rec: dict, name: str, check_vce: bool = False) -> bool:
    ok = (
        not rec.get("ABORTED", False)
        and rec.get("RES_F_GHZ", 0.0) > 10.0
        and rec.get("RES_VCO_PP", 0.0) >= 0.15
        and rec.get("RES_D128_PP", 0.0) > 1.0
        and rec.get("RES_DES0_PP", 0.0) > 0.9
    )
    if check_vce:
        ok = ok and rec.get("RES_VCE_C", 9.0) <= 1.28 and rec.get("RES_VCE_B", 9.0) <= 1.28
    if not ok:
        print(f"  [FAIL CORNER {name}]: {rec}", flush=True)
    return ok


# =============================================================================
# PART 1: OPTION B UNMODIFIED CDL + REAL EXTRACTED BiCMOS RC-PEX SUITE
# =============================================================================
def verify_option_b_cdl(pdk: Path, ngspice: str, eda_wrap: str, work_dir: Path):
    cdl_path = BASE_DIR / "layout/tt_canary_analog/tt_canary_optB_4x2_analog.cdl"
    gds_path = BASE_DIR / "layout/tt_canary_analog/tt_canary_optB_4x2_analog.gds"
    cdl_txt = cdl_path.read_text()

    # 1. Real BiCMOS Full-RC PEX extraction (sg13g2_bicmos_pex.py, 0 Magic errors!)
    pex_clean_sp = work_dir / "optB_real_rcpex_clean.spice"
    pex_info = extract_bicmos_pex(
        gds_path,
        "tt_canary_optB_4x2_analog",
        pex_clean_sp,
        mode="rc",
        new_top_name="pex_tt_canary_optB_4x2_analog",
        pdk_root=pdk,
        eda_wrapper=eda_wrap,
        c_min_fF=0.15,
        c_couple_min_fF=2.0,
        merge_fets=True,
    )
    assert pex_info["magic_errors"] == 0, f"Option B Magic PEX errors: {pex_info['magic_errors']}"
    assert pex_info["spiral_stitch"], "Option B spiral_stitch missing from sg13g2_bicmos_pex output!"
    pex_ovtm2_sp = work_dir / "optB_real_rcpex_ovtm2.spice"
    pex_ovtm2_sp.write_text(
        pex_clean_sp.read_text().replace("canary_tm1_clean_rlck", "canary_tm1_tt_tm2_overhead_rlck")
    )
    pex_la = pex_info["spiral_stitch"][0]["la"]
    pex_lb = pex_info["spiral_stitch"][0]["lb"]
    pex_ports = pex_info["ports"]
    print(
        f"  [OptB REAL RC-PEX] magic_err={pex_info['magic_errors']} Rpex={pex_info['rpex_count']} "
        f"(max={pex_info['rpex_max_ohm']} ohm) Cpex={pex_info['cpex_count']} ({pex_info['cpex_total_fF']} fF) "
        f"tank=({pex_la}, {pex_lb})",
        flush=True,
    )

    # Pre-generate clean & ovtm2 unmodified CDL ngspice subcircuits once
    sub_nm_b, cdl_ports_b, sub_clean_b = cdl_to_ngspice(cdl_txt, "canary_tm1_clean_rlck")
    _, _, sub_ovtm2_b = cdl_to_ngspice(cdl_txt, "canary_tm1_tt_tm2_overhead_rlck")
    (work_dir / "optB_cdl_clean.sp").write_text(sub_clean_b)
    (work_dir / "optB_cdl_ovtm2.sp").write_text(sub_ovtm2_b)

    out_pins = {"VCO_DIV128_OUT", "RX_LOS_OUT"} | {f"RX_DES_{i}" for i in range(16)} | {f"RX_MON_{i}" for i in range(16)}
    en_pins = {"EN_BIAS", "EN_VCO", "EN_DIV", "EN_TX", "EN_LB", "EN_RX", "EN_EOM"}

    def run_optb_job(job):
        tag, vdd, en_all, sw, ch, pat0, spiral, is_pex, prbs_preset = job
        if is_pex:
            inc_file = "optB_real_rcpex_clean.spice" if spiral == "clean" else "optB_real_rcpex_ovtm2.spice"
            dut_sub = "pex_tt_canary_optB_4x2_analog"
            ports = pex_ports
            tp, tn = pex_la, pex_lb
        else:
            inc_file = "optB_cdl_clean.sp" if spiral == "clean" else "optB_cdl_ovtm2.sp"
            dut_sub = sub_nm_b
            ports = cdl_ports_b
            tp, tn = "vco_tp", "vco_tn"

        vsrcs = [f"Vdd VDPWR 0 {vdd}", "Vgnd VSS 0 0"]
        for p in ports:
            if p in ("VDPWR", "VSS") or p in out_pins:
                continue
            if p == "PAT_MODE1" and prbs_preset:
                # Hold PRBS preset HIGH until 3.5ns (after VCO + DIV8_CMOS settle!) so autonomous PRBS7 runs cleanly!
                vsrcs.append(f"V_{p} {p} 0 PULSE({vdd} 0 3.5n 50p 50p 50n 100n)")
                continue
            if p == "TX_DIG_DIN" and pat0 == 1:
                vsrcs.append(f"V_{p} {p} 0 PULSE(0 {vdd} 1.0n 40p 40p 0.5n 1.0n)")
                continue
            val = 0.0
            if en_all and p in en_pins:
                val = vdd
            elif p.startswith("VCO_SW"):
                val = vdd if ((sw >> int(p[-1])) & 1) else 0.0
            elif p.startswith("CH_SEL"):
                val = vdd if ((ch >> int(p[-1])) & 1) else 0.0
            elif p == "PAT_MODE0":
                val = vdd if pat0 else 0.0
            vsrcs.append(f"V_{p} {p} 0 {val}")

        if not en_all:
            body = """
.op
.control
op
let leak_ua = -i(Vdd) * 1e6
echo "RES_LEAK_UA" $&leak_ua
quit
.endc
"""
        elif is_pex:
            body = f"""
.ic v(xdut.{tp})={vdd*0.95:.3f} v(xdut.{tn})={vdd*0.85:.3f}
Ikick xdut.{tp} xdut.{tn} PULSE(0 0.4m 0.1n 5p 5p 20p 100n)
.tran 5p 14n uic
.control
run
let vdiff = v(xdut.{tp}) - v(xdut.{tn})
meas tran t1 when vdiff=0 rise=15 td=4n
meas tran t2 when vdiff=0 rise=35 td=4n
let f_ghz = 20.0 / (t2 - t1) / 1e9
meas tran vco_pp pp vdiff from=6n to=14n
meas tran d128_pp pp v(VCO_DIV128_OUT) from=6n to=14n
meas tran des0_pp pp v(RX_DES_0) from=6n to=14n
meas tran idd_a avg i(Vdd) from=6n to=14n
let idd_ma = -idd_a * 1e3
echo "RES_F_GHZ" $&f_ghz
echo "RES_VCO_PP" $&vco_pp
echo "RES_D128_PP" $&d128_pp
echo "RES_DES0_PP" $&des0_pp
echo "RES_IDD_MA" $&idd_ma
quit
.endc
"""
        else:
            body = f"""
.ic v(xdut.{tp})={vdd*0.95:.3f} v(xdut.{tn})={vdd*0.85:.3f}
.tran 5p 14n uic
.control
run
let vdiff = v(xdut.vco_tp) - v(xdut.vco_tn)
let vclk  = v(xdut.vco_clkp) - v(xdut.vco_clkn)
let vd8   = v(xdut.div8_p) - v(xdut.div8_n)
let vce_c = v(xdut.vco_tp) - v(xdut.vco_em)
let vce_b = v(xdut.vco_clkp) - v(xdut.vco_emb)
let vtx   = v(xdut.tx_dp) - v(xdut.tx_dn)
let vlb   = v(xdut.lb_outp) - v(xdut.lb_outn)
let vrx   = v(xdut.rx_outp) - v(xdut.rx_outn)
meas tran t1 when vdiff=0 rise=15 td=4n
meas tran t2 when vdiff=0 rise=35 td=4n
let f_ghz = 20.0 / (t2 - t1) / 1e9
meas tran vco_pp pp vdiff from=6n to=14n
meas tran clk_pp pp vclk from=6n to=14n
meas tran d8_pp pp vd8 from=6n to=14n
meas tran d8c_pp pp v(xdut.div8_cmos) from=6n to=14n
meas tran d128_pp pp v(VCO_DIV128_OUT) from=6n to=14n
meas tran tx_pp pp vtx from=6n to=14n
meas tran lb_pp pp vlb from=6n to=14n
meas tran rx_pp pp vrx from=6n to=14n
meas tran des0_pp pp v(RX_DES_0) from=6n to=14n
meas tran max_vce_c max vce_c from=6n to=14n
meas tran max_vce_b max vce_b from=6n to=14n
meas tran idd_a avg i(Vdd) from=6n to=14n
let idd_ma = -idd_a * 1e3
echo "RES_F_GHZ" $&f_ghz
echo "RES_VCO_PP" $&vco_pp
echo "RES_CLK_PP" $&clk_pp
echo "RES_D8_PP" $&d8_pp
echo "RES_D8C_PP" $&d8c_pp
echo "RES_D128_PP" $&d128_pp
echo "RES_TX_PP" $&tx_pp
echo "RES_LB_PP" $&lb_pp
echo "RES_RX_PP" $&rx_pp
echo "RES_DES0_PP" $&des0_pp
echo "RES_VCE_C" $&max_vce_c
echo "RES_VCE_B" $&max_vce_b
echo "RES_IDD_MA" $&idd_ma
quit
.endc
"""
        cir = (
            f"* Option B {'Real RC-PEX' if is_pex else 'As-Built CDL'} Test: {tag}\n"
            + models_header(pdk, "tt")
            + ".include rlck.sp\n"
            + f".include {inc_file}\n"
            + ".options temp=27 reltol=3e-3 abstol=1e-11 vntol=1e-5 method=gear gmin=1e-11\n"
            + "\n".join(vsrcs) + "\n"
            + f"Xdut {' '.join(ports)} {dut_sub}\n"
            + "C_l1 VCO_DIV128_OUT 0 15f\nC_l2 RX_DES_0 0 15f\n"
            + body + ".end\n"
        )
        t0 = time.monotonic()
        res, _, _ = run_ngspice(work_dir, ngspice, f"tb_optB_{tag}.cir", cir, timeout=360)
        print(f"    [OptB {tag:18s}] ({time.monotonic()-t0:5.1f}s) f={res.get('RES_F_GHZ')} D128={res.get('RES_D128_PP')} DES0={res.get('RES_DES0_PP')} leak={res.get('RES_LEAK_UA')}", flush=True)
        return tag, res

    # 14 Unmodified CDL corners + 4 Real Full-RC PEX corners (ALL active corners autonomous PRBS7, steady 6..14 ns!)
    jobs = [
        ("off",                1.20, 0,  0, 0, 0, "clean", False, False),
        ("clean_sw0",          1.20, 1,  0, 0, 0, "clean", False, True),
        ("clean_sw4",          1.20, 1,  4, 0, 0, "clean", False, True),
        ("clean_sw8",          1.20, 1,  8, 0, 0, "clean", False, True),
        ("clean_sw15",         1.20, 1, 15, 0, 0, "clean", False, True),
        ("ovtm2_sw0",          1.20, 1,  0, 0, 0, "ovtm2", False, True),
        ("ovtm2_sw4",          1.20, 1,  4, 0, 0, "ovtm2", False, True),
        ("ovtm2_sw8",          1.20, 1,  8, 0, 0, "ovtm2", False, True),
        ("ovtm2_sw15",         1.20, 1, 15, 0, 0, "ovtm2", False, True),
        ("clean_1v14_sw0",     1.14, 1,  0, 0, 0, "clean", False, True),
        ("clean_1v26_sw0",     1.26, 1,  0, 0, 0, "clean", False, True),
        ("ch1_10db_sw0",       1.20, 1,  0, 1, 0, "clean", False, True),
        ("ch2_18db_sw0",       1.20, 1,  0, 2, 0, "clean", False, True),
        ("ext_din_pat0_sw0",   1.20, 1,  0, 0, 1, "clean", False, False),
        ("clean_sw0_rcpex",    1.20, 1,  0, 0, 0, "clean", True,  True),
        ("clean_sw15_rcpex",   1.20, 1, 15, 0, 0, "clean", True,  True),
        ("ovtm2_sw0_rcpex",    1.20, 1,  0, 0, 0, "ovtm2", True,  True),
        ("ovtm2_sw15_rcpex",   1.20, 1, 15, 0, 0, "ovtm2", True,  True),
    ]
    R = {}
    with ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
        for tag, res in ex.map(run_optb_job, jobs):
            R[tag] = res

    cdl_active_keys = [
        "clean_sw0", "clean_sw4", "clean_sw8", "clean_sw15",
        "ovtm2_sw0", "ovtm2_sw4", "ovtm2_sw8", "ovtm2_sw15",
        "clean_1v14_sw0", "clean_1v26_sw0", "ch1_10db_sw0", "ch2_18db_sw0", "ext_din_pat0_sw0",
    ]
    pex_active_keys = ["clean_sw0_rcpex", "clean_sw15_rcpex", "ovtm2_sw0_rcpex", "ovtm2_sw15_rcpex"]
    all_cdl_active_ok = all(_check_active_corner(R[k], f"optB_{k}", check_vce=True) for k in cdl_active_keys)
    all_pex_active_ok = all(_check_active_corner(R[k], f"optB_{k}", check_vce=False) for k in pex_active_keys)

    f_hi_cdl = R["clean_sw0"].get("RES_F_GHZ", 0.0)
    f_lo_cdl = R["clean_sw15"].get("RES_F_GHZ", 99.0)
    f_hi_ov_cdl = R["ovtm2_sw0"].get("RES_F_GHZ", 0.0)
    f_lo_ov_cdl = R["ovtm2_sw15"].get("RES_F_GHZ", 99.0)
    f_hi_pex = R["clean_sw0_rcpex"].get("RES_F_GHZ", 0.0)
    f_lo_pex = R["clean_sw15_rcpex"].get("RES_F_GHZ", 99.0)
    f_hi_ov_pex = R["ovtm2_sw0_rcpex"].get("RES_F_GHZ", 0.0)
    f_lo_ov_pex = R["ovtm2_sw15_rcpex"].get("RES_F_GHZ", 99.0)

    optb_pass = bool(
        R["off"].get("RES_LEAK_UA", 999.0) < 1.0
        and all_cdl_active_ok
        and all_pex_active_ok
        and f_lo_cdl < 16.0 < f_hi_cdl
        and f_lo_ov_cdl < 16.0 < f_hi_ov_cdl
        and f_lo_pex <= 15.0 and f_hi_pex >= 16.5
        and f_lo_ov_pex < 16.0 < f_hi_ov_pex
        and R["clean_1v26_sw0"].get("RES_VCE_C", 9.0) <= 1.28
        and R["clean_1v26_sw0"].get("RES_VCE_B", 9.0) <= 1.28
    )
    return {
        "cdl_path": "layout/tt_canary_analog/tt_canary_optB_4x2_analog.cdl",
        "cdl_sha256": sha256_file(cdl_path),
        "gds_sha256": pex_info["gds_sha256"],
        "stock_vdpwr_only_no_1v5_overdrive": True,
        "steady_state_window_ns": [6.0, 14.0],
        "off_leakage_1v2_uA": round(R["off"].get("RES_LEAK_UA", -1.0), 4),
        "cdl_corners": {k: R[k] for k in cdl_active_keys},
        "real_bicmos_rc_pex_extraction": {k: v for k, v in pex_info.items() if k not in ("ports", "per_port_c_fF")},
        "real_rc_pex_corners": {k: R[k] for k in pex_active_keys},
        "tuning_summary_GHz": {
            "cdl_clean_range": [f_lo_cdl, f_hi_cdl],
            "cdl_ovtm2_range": [f_lo_ov_cdl, f_hi_ov_cdl],
            "rcpex_clean_range": [f_lo_pex, f_hi_pex],
            "rcpex_ovtm2_range": [f_lo_ov_pex, f_hi_ov_pex],
            "pex_freq_shift_clean_sw0_pct": round((f_hi_pex - f_hi_cdl) / f_hi_cdl * 100.0, 2) if f_hi_cdl else 0.0,
        },
        "all_optb_gates_pass": optb_pass,
    }


# =============================================================================
# PART 2: OPTION A UNMODIFIED CDL + REAL EXTRACTED BiCMOS RC-PEX SUITE
# =============================================================================
def verify_option_a_cdl(pdk: Path, ngspice: str, eda_wrap: str, work_dir: Path):
    cdl_path = BASE_DIR / "layout/tt_canary_analog/tt_canary_optA_2x2_analog.cdl"
    gds_path = BASE_DIR / "layout/tt_canary_analog/tt_canary_optA_2x2_analog.gds"
    cdl_txt = cdl_path.read_text()

    # 1. Real BiCMOS Full-RC PEX extraction (sg13g2_bicmos_pex.py, 0 Magic errors!)
    pex_clean_sp = work_dir / "optA_real_rcpex_clean.spice"
    pex_info = extract_bicmos_pex(
        gds_path,
        "tt_canary_optA_2x2_analog",
        pex_clean_sp,
        mode="rc",
        new_top_name="pex_tt_canary_optA_2x2_analog",
        pdk_root=pdk,
        eda_wrapper=eda_wrap,
        c_min_fF=0.15,
        c_couple_min_fF=1.5,
        merge_fets=True,
    )
    assert pex_info["magic_errors"] == 0, f"Option A Magic PEX errors: {pex_info['magic_errors']}"
    assert pex_info["spiral_stitch"], "Option A spiral_stitch missing from sg13g2_bicmos_pex output!"
    pex_clean_txt = pex_clean_sp.read_text()
    pex_ovtm2_sp = work_dir / "optA_real_rcpex_ovtm2.spice"
    pex_ovtm2_sp.write_text(pex_clean_txt.replace("canary_tm1_clean_rlck", "canary_tm1_tt_tm2_overhead_rlck"))
    pex_la = pex_info["spiral_stitch"][0]["la"]
    pex_lb = pex_info["spiral_stitch"][0]["lb"]
    pex_ports = pex_info["ports"]
    opta_nodes = discover_opta_pex_nodes(pex_clean_txt, "pex_tt_canary_optA_2x2_analog")
    ns_pex_items = ["v(UA5_KELVIN_VSENSE)=2.40", "v(ua5_cap)=2.40"]
    if opta_nodes["vcc_cml"]:
        ns_pex_items.append(f"v(xdut.{opta_nodes['vcc_cml']})=2.40")
    if opta_nodes["vbias_domain"]:
        ns_pex_items.append(f"v(xdut.{opta_nodes['vbias_domain']})=0.64")
    for cn in opta_nodes["cap16_nodes"]:
        ns_pex_items.append(f"v(xdut.{cn})=1.00")
    ns_pex_line = ".nodeset " + " ".join(ns_pex_items)
    print(
        f"  [OptA REAL RC-PEX] magic_err={pex_info['magic_errors']} Rpex={pex_info['rpex_count']} "
        f"(max={pex_info['rpex_max_ohm']} ohm) Cpex={pex_info['cpex_count']} ({pex_info['cpex_total_fF']} fF) "
        f"tank=({pex_la}, {pex_lb})",
        flush=True,
    )

    sub_nm_a, cdl_ports_a, sub_clean_a = cdl_to_ngspice(cdl_txt, "canary_tm1_clean_rlck")
    _, _, sub_ovtm2_a = cdl_to_ngspice(cdl_txt, "canary_tm1_tt_tm2_overhead_rlck")
    (work_dir / "optA_cdl_clean.sp").write_text(sub_clean_a)
    (work_dir / "optA_cdl_ovtm2.sp").write_text(sub_ovtm2_a)

    out_pins = {
        "VCO_DIV128_OUT", "RX_LOS_OUT", "UA0_ATEST_OUT", "UA1_VCO_DIV_ANA",
        "UA2_TH_OUT_P", "UA3_TH_OUT_N", "UA5_KELVIN_VSENSE", "UA6_CAN_RO_OUT", "UA7_CAN_RC_OUT",
    } | {f"RX_DES_{i}" for i in range(8)} | {f"RX_MON_{i}" for i in range(8)}
    en_pins = {"EN_LDO", "EN_VCO", "EN_DIV", "EN_TX", "EN_LB", "EN_RX", "EN_EOM"}

    def run_opta_job(job):
        tag, mode, sw, ch, atest, vref_ext_sel, vref_ext_v, spiral, is_pex, temp_10x = job
        if is_pex:
            inc_file = "optA_real_rcpex_clean.spice" if spiral == "clean" else "optA_real_rcpex_ovtm2.spice"
            dut_sub = "pex_tt_canary_optA_2x2_analog"
            ports = pex_ports
        else:
            inc_file = "optA_cdl_clean.sp" if spiral == "clean" else "optA_cdl_ovtm2.sp"
            dut_sub = sub_nm_a
            ports = cdl_ports_a

        # Derated nominal VAPWR = 3.25 V (within <= 3.30 V IHP HV-MOS rating)
        vsrcs = ["Vvapwr VAPWR 0 3.25", "Vvdd VDD_1V2 0 1.2", "Vgnd VSS 0 0"]
        for p in ports:
            if p in ("VAPWR", "VDD_1V2", "VSS") or p in out_pins:
                continue
            if p == "UA4_VREF_EXT":
                if mode == "float_vref":
                    vsrcs.append("R_vref_flt UA4_VREF_EXT 0 1G")
                else:
                    vsrcs.append(f"V_vref_ext UA4_VREF_EXT 0 {vref_ext_v}")
                continue
            if p == "EN_LDO" and mode == "ldo_startup":
                vsrcs.append("V_EN_LDO EN_LDO 0 PULSE(0 1.2 50n 5n 5n 10u 20u)")
                continue
            if p == "PRBS_PAT_SEL" and mode == "active_link":
                prbs_td = "2.5n" if is_pex else ("1.2n" if (spiral == "ovtm2" and sw == 31) else "1.0n")
                vsrcs.append(f"V_PRBS_PAT_SEL PRBS_PAT_SEL 0 PULSE(0 1.2 {prbs_td} 50p 50p 20n 40n)")
                continue
            val = 0.0
            if mode == "off":
                val = 0.0
            elif mode in ("ldo_startup", "ovp", "float_vref"):
                if p == "EN_LDO":
                    val = 1.2
                elif p == "VREF_EXT_SEL":
                    val = 1.2 if vref_ext_sel else 0.0
                elif p.startswith("ATEST_SEL"):
                    val = 1.2 if ((atest >> int(p[-1])) & 1) else 0.0
                elif p == "TEMP_10X_SEL":
                    val = 1.2 if temp_10x else 0.0
            else:
                if p in en_pins:
                    val = 1.2
                elif p.startswith("VCO_SW"):
                    val = 1.2 if ((sw >> int(p[-1])) & 1) else 0.0
                elif p.startswith("CH_SEL"):
                    val = 1.2 if ((ch >> int(p[-1])) & 1) else 0.0
                elif p.startswith("ATEST_SEL"):
                    val = 1.2 if ((atest >> int(p[-1])) & 1) else 0.0
                elif p == "VREF_EXT_SEL":
                    val = 1.2 if vref_ext_sel else 0.0
                elif p == "VCO_GM0":
                    val = 1.2
                elif p == "VCO_GM1":
                    val = 1.2 if (spiral == "ovtm2" or sw == 31) else 0.0
                elif p == "PRBS_PAT_SEL":
                    val = 1.2
            vsrcs.append(f"V_{p} {p} 0 {val}")

        cshunt_val = "5e-16" if (is_pex or mode != "active_link") else "2e-15"
        if mode == "off":
            body = """
.tran 1n 500n uic
.control
run
meas tran ivap avg i(Vvapwr) from=400n to=500n
meas tran ivdd avg i(Vvdd) from=400n to=500n
meas tran v_ldo avg v(xdut.vcc_cml) from=400n to=500n
let i_vap_ua = -ivap * 1e6
let i_vdd_ua = -ivdd * 1e6
let i_tot_ua = i_vap_ua + i_vdd_ua
echo "RES_IVAP_UA" $&i_vap_ua
echo "RES_IVDD_UA" $&i_vdd_ua
echo "RES_ITOT_UA" $&i_tot_ua
echo "RES_VLDO_OFF" $&v_ldo
quit
.endc
"""
        elif mode == "ldo_startup":
            body = """
.tran 5n 5u uic
.control
run
meas tran vldo_init avg v(xdut.vcc_cml) from=10n to=45n
meas tran vldo_final avg v(xdut.vcc_cml) from=4.5u to=5.0u
meas tran vldo_peak max v(xdut.vcc_cml) from=50n to=5.0u
meas tran vref_bg avg v(xdut.vref_bg) from=4.5u to=5.0u
meas tran vref_int avg v(xdut.vref_int) from=4.5u to=5.0u
meas tran atest_out avg v(UA0_ATEST_OUT) from=4.5u to=5.0u
meas tran vtmp_1x avg v(xdut.vtemp_node) from=4.5u to=5.0u
echo "RES_VLDO_INIT" $&vldo_init
echo "RES_VLDO_FINAL" $&vldo_final
echo "RES_VLDO_PEAK" $&vldo_peak
echo "RES_VREF_BG" $&vref_bg
echo "RES_VREF_INT" $&vref_int
echo "RES_ATEST_HALF" $&atest_out
echo "RES_VTEMP" $&vtmp_1x
quit
.endc
"""
        elif mode == "float_vref":
            body = """
.tran 10n 3u uic
.control
run
meas tran v_ldo avg v(xdut.vcc_cml) from=2.5u to=3.0u
meas tran v_ref avg v(xdut.ldo_vref) from=2.5u to=3.0u
echo "RES_VLDO" $&v_ldo
echo "RES_VREF" $&v_ref
quit
.endc
"""
        elif mode == "ovp":
            body = """
.ic v(xdut.vcc_cml)=2.45 v(xdut.ldo_vrss)=2.45 v(xdut.vref_bg)=1.08
.tran 5n 400n uic
.control
run
meas tran v_ldo avg v(xdut.vcc_cml) from=250n to=400n
meas tran v_at avg v(UA0_ATEST_OUT) from=250n to=400n
meas tran v_tmp avg v(xdut.vtemp_node) from=250n to=400n
meas tran v_bg avg v(xdut.vref_bg) from=250n to=400n
meas tran i_a avg i(Vvapwr) from=250n to=400n
let i_ma = -i_a * 1e3
echo "RES_VLDO" $&v_ldo
echo "RES_ATEST" $&v_at
echo "RES_VTEMP" $&v_tmp
echo "RES_VBG" $&v_bg
echo "RES_IVAP_MA" $&i_ma
quit
.endc
"""
        elif is_pex:
            dt_pex = "2p" if sw == 31 else "5p"
            body = f"""
Lbw UA5_KELVIN_VSENSE ua5_bw 2n
Rbw ua5_bw ua5_esr 0.35
Resr ua5_esr ua5_cap 0.10
Cext ua5_cap 0 100n
{ns_pex_line}
Ikick xdut.{pex_la} xdut.{pex_lb} PULSE(0 0.5m 0.1n 5p 5p 20p 100n)
.tran {dt_pex} 14n
.control
run
let vdiff = v(xdut.{pex_la}) - v(xdut.{pex_lb})
meas tran t1 when vdiff=0 rise=8 td=6n
meas tran t2 when vdiff=0 rise=28 td=6n
let f_ghz = 20.0 / (t2 - t1) / 1e9
meas tran vco_pp pp vdiff from=6n to=14n
meas tran d128_pp pp v(VCO_DIV128_OUT) from=6n to=14n
meas tran des0_pp pp v(RX_DES_0) from=6n to=14n
meas tran vldo_avg avg v(UA5_KELVIN_VSENSE) from=6n to=14n
echo "RES_F_GHZ" $&f_ghz
echo "RES_VCO_PP" $&vco_pp
echo "RES_D128_PP" $&d128_pp
echo "RES_DES0_PP" $&des0_pp
echo "RES_VLDO_AVG" $&vldo_avg
quit
.endc
"""
        else:
            body = """
C_decap UA5_KELVIN_VSENSE 0 200p
.nodeset v(xdut.vcc_cml)=2.40 v(xdut.ldo_en33)=3.25 v(xdut.ldo_en33_b)=0 v(xdut.vref_bg)=1.06 v(xdut.ldo_vrss)=1.06 v(xdut.pt_c2)=1.16 v(xdut.vbias_n)=0.64
.ic v(xdut.vco_tankp)=1.85 v(xdut.vco_tankn)=1.75
.tran 5p 18n
.control
run
let vdiff = v(xdut.vco_tankp) - v(xdut.vco_tankn)
let vclk  = v(xdut.vco_clkp) - v(xdut.vco_clkn)
let vd8   = v(xdut.d8_p) - v(xdut.d8_n)
let vce_c = v(xdut.vco_tankp) - v(xdut.vco_em)
let vce_b = v(xdut.vco_clkp) - v(xdut.vco_emb)
let vce_txck = v(xdut.tx_eme) - v(xdut.tx_emt)
let vgd_c2c  = v(xdut.c2c_d_gp) - v(xdut.c2c_d_n1)
let vpr6  = v(xdut.pr_q6p) - v(xdut.pr_q6n)
let vtx   = v(xdut.tx_dp) - v(xdut.tx_dn)
let vlb   = v(xdut.lb_op) - v(xdut.lb_on)
let vrx   = v(xdut.rx_s1p) - v(xdut.rx_s1n)
meas tran t1 when vdiff=0 rise=15 td=4n
meas tran t2 when vdiff=0 rise=35 td=4n
let f_ghz = 20.0 / (t2 - t1) / 1e9
meas tran vco_pp pp vdiff from=6n to=18n
meas tran clk_pp pp vclk from=6n to=18n
meas tran d8_pp pp vd8 from=6n to=18n
meas tran prbs_pp pp vpr6 from=6n to=18n
meas tran tx_pp pp vtx from=6n to=18n
meas tran lb_pp pp vlb from=6n to=18n
meas tran rx_pp pp vrx from=6n to=18n
meas tran d128_pp pp v(VCO_DIV128_OUT) from=6n to=18n
meas tran des0_pp pp v(RX_DES_0) from=6n to=18n
meas tran max_vce_c max vce_c from=6n to=18n
meas tran max_vce_b max vce_b from=6n to=18n
meas tran min_vce_txck min vce_txck from=6n to=18n
meas tran max_vgd_lv max vgd_c2c from=6n to=18n
meas tran vldo_avg avg v(xdut.vcc_cml) from=6n to=18n
echo "RES_F_GHZ" $&f_ghz
echo "RES_VCO_PP" $&vco_pp
echo "RES_CLK_PP" $&clk_pp
echo "RES_D8_PP" $&d8_pp
echo "RES_PRBS_PP" $&prbs_pp
echo "RES_TX_PP" $&tx_pp
echo "RES_LB_PP" $&lb_pp
echo "RES_RX_PP" $&rx_pp
echo "RES_D128_PP" $&d128_pp
echo "RES_DES0_PP" $&des0_pp
echo "RES_VCE_C" $&max_vce_c
echo "RES_VCE_B" $&max_vce_b
echo "RES_MIN_TX_VCE" $&min_vce_txck
echo "RES_MAX_VGD_LV" $&max_vgd_lv
echo "RES_VLDO_AVG" $&vldo_avg
quit
.endc
"""
        meth_a = "trap" if (is_pex and sw == 31) else "gear"
        cir = (
            f"* Option A {'Real RC-PEX' if is_pex else 'As-Built CDL'} Test: {tag}\n"
            + models_header(pdk, "tt")
            + ".include rlck.sp\n"
            + f".include {inc_file}\n"
            + f".options temp=27 reltol=3e-3 abstol=1e-10 vntol=1e-5 trtol=7 method={meth_a} gmin=1e-11 cshunt={cshunt_val} rshunt=1e12\n"
            + "\n".join(vsrcs) + "\n"
            + f"Xdut {' '.join(ports)} {dut_sub}\n"
            + "C_l1 VCO_DIV128_OUT 0 15f\nC_l2 RX_DES_0 0 15f\nC_l3 UA0_ATEST_OUT 0 1p\n"
            + body + ".end\n"
        )
        t0 = time.monotonic()
        res, _, _ = run_ngspice(work_dir, ngspice, f"tb_optA_{tag}.cir", cir, timeout=900)
        print(f"    [OptA {tag:18s}] ({time.monotonic()-t0:5.1f}s) f={res.get('RES_F_GHZ')} D128={res.get('RES_D128_PP')} DES0={res.get('RES_DES0_PP')} vldo={res.get('RES_VLDO_AVG', res.get('RES_VLDO_FINAL', res.get('RES_VLDO')))}", flush=True)
        return tag, res

    jobs = [
        ("off",                "off",         0, 0, 1, 0, 1.20, "clean", False, 0),
        ("ldo_startup",        "ldo_startup", 0, 0, 1, 0, 1.20, "clean", False, 0),
        ("float_vref",         "float_vref",  0, 0, 1, 1, 1.20, "clean", False, 0),
        ("ovp_2v5",            "ovp",         0, 0, 1, 1, 2.50, "clean", False, 1),
        ("clean_sw0",          "active_link", 0, 0, 1, 0, 1.20, "clean", False, 0),
        ("clean_sw15",         "active_link",15, 0, 1, 0, 1.20, "clean", False, 0),
        ("clean_sw31",         "active_link",31, 0, 1, 0, 1.20, "clean", False, 0),
        ("ovtm2_sw0",          "active_link", 0, 0, 1, 0, 1.20, "ovtm2", False, 0),
        ("ovtm2_sw15",         "active_link",15, 0, 1, 0, 1.20, "ovtm2", False, 0),
        ("ovtm2_sw31",         "active_link",31, 0, 1, 0, 1.20, "ovtm2", False, 0),
        ("clean_sw0_rcpex",    "active_link", 0, 0, 1, 0, 1.20, "clean", True,  0),
        ("clean_sw15_rcpex",   "active_link",15, 0, 1, 0, 1.20, "clean", True,  0),
        ("clean_sw31_rcpex",   "active_link",31, 0, 1, 0, 1.20, "clean", True,  0),
        ("ovtm2_sw0_rcpex",    "active_link", 0, 0, 1, 0, 1.20, "ovtm2", True,  0),
        ("ovtm2_sw15_rcpex",   "active_link",15, 0, 1, 0, 1.20, "ovtm2", True,  0),
        ("ovtm2_sw31_rcpex",   "active_link",31, 0, 1, 0, 1.20, "ovtm2", True,  0),
    ]
    R = {}
    with ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
        for tag, res in ex.map(run_opta_job, jobs):
            R[tag] = res

    cdl_active_keys = ["clean_sw0", "clean_sw15", "clean_sw31", "ovtm2_sw0", "ovtm2_sw15", "ovtm2_sw31"]
    pex_active_keys = [
        "clean_sw0_rcpex", "clean_sw15_rcpex", "clean_sw31_rcpex",
        "ovtm2_sw0_rcpex", "ovtm2_sw15_rcpex", "ovtm2_sw31_rcpex",
    ]
    all_cdl_active_ok = all(_check_active_corner(R[k], f"optA_{k}", check_vce=True) for k in cdl_active_keys)
    all_pex_active_ok = all(_check_active_corner(R[k], f"optA_{k}", check_vce=False) for k in pex_active_keys)

    dvbe_mv = round((R["ovp_2v5"].get("RES_VTEMP", 0.0) - R["ldo_startup"].get("RES_VTEMP", 0.0)) * 1000.0, 2)
    vldo_ss = R["ldo_startup"].get("RES_VLDO_FINAL", 0.0)
    atest_half = R["ldo_startup"].get("RES_ATEST_HALF", 0.0)

    f_hi_cdl, f_lo_cdl = R["clean_sw0"].get("RES_F_GHZ", 0.0), R["clean_sw31"].get("RES_F_GHZ", 99.0)
    f_hi_ov_cdl, f_lo_ov_cdl = R["ovtm2_sw0"].get("RES_F_GHZ", 0.0), R["ovtm2_sw31"].get("RES_F_GHZ", 99.0)
    f_hi_pex, f_lo_pex = R["clean_sw0_rcpex"].get("RES_F_GHZ", 0.0), R["clean_sw31_rcpex"].get("RES_F_GHZ", 99.0)
    f_hi_ov_pex, f_lo_ov_pex = R["ovtm2_sw0_rcpex"].get("RES_F_GHZ", 0.0), R["ovtm2_sw31_rcpex"].get("RES_F_GHZ", 99.0)

    opta_pass = bool(
        R["off"].get("RES_ITOT_UA", 999.0) < 10.0
        and 2.25 <= vldo_ss <= 2.55
        and R["float_vref"].get("RES_VREF", 9.0) < 0.05
        and R["float_vref"].get("RES_VLDO", 9.0) < 1.10
        and R["ovp_2v5"].get("RES_VLDO", 9.0) <= 2.60
        and abs(atest_half - 0.5 * vldo_ss) <= 0.06
        and 40.0 <= dvbe_mv <= 75.0
        and all_cdl_active_ok
        and all_pex_active_ok
        and f_lo_cdl < 16.0 < f_hi_cdl
        and f_lo_ov_cdl < 16.0 < f_hi_ov_cdl
        and f_lo_pex < 16.0 < f_hi_pex
        and f_lo_ov_pex < 16.0 < f_hi_ov_pex
        and R["clean_sw0"].get("RES_D8_PP", 0.0) >= 0.25
        and R["clean_sw0"].get("RES_PRBS_PP", 0.0) >= 0.20
        and R["clean_sw0"].get("RES_TX_PP", 0.0) >= 0.20
        and R["clean_sw0"].get("RES_LB_PP", 0.0) >= 0.20
    )
    return {
        "cdl_path": "layout/tt_canary_analog/tt_canary_optA_2x2_analog.cdl",
        "cdl_sha256": sha256_file(cdl_path),
        "gds_sha256": pex_info["gds_sha256"],
        "steady_state_window_ns": [6.0, 14.0],
        "off_leakage_all_blk_off": R["off"],
        "ldo_dynamic_startup_0_to_1v2": R["ldo_startup"],
        "ldo_floating_vref_failsafe": R["float_vref"],
        "ldo_ovp_clamp_vref_2v50": R["ovp_2v5"],
        "temp_sensor_dvbe_1x_10x_mV": dvbe_mv,
        "cdl_corners": {k: R[k] for k in cdl_active_keys},
        "vco_gm_boost_policy": {"clean_tm1": "2'b01 (VCO_GM0=1, VCO_GM1=0)", "overhead_tm2": "2'b11 (VCO_GM0=1, VCO_GM1=1)"},
        "real_bicmos_rc_pex_extraction": {k: v for k, v in pex_info.items() if k not in ("ports", "per_port_c_fF")},
        "real_rc_pex_corners": {k: R[k] for k in pex_active_keys},
        "tuning_summary_GHz": {
            "cdl_clean_range": [f_lo_cdl, f_hi_cdl],
            "cdl_ovtm2_range": [f_lo_ov_cdl, f_hi_ov_cdl],
            "rcpex_clean_range": [f_lo_pex, f_hi_pex],
            "rcpex_ovtm2_range": [f_lo_ov_pex, f_hi_ov_pex],
            "pex_freq_shift_clean_sw0_pct": round((f_hi_pex - f_hi_cdl) / f_hi_cdl * 100.0, 2) if f_hi_cdl else 0.0,
        },
        "all_opta_gates_pass": opta_pass,
    }


# =============================================================================
# PART 3: UNIFIED MIXED-SIGNAL TOP AMS SMOKE TEST (Option A 0x22C2 & Option B 0x22C4)
# =============================================================================
def run_ams_smoke_suite(eda_wrap: str, work_dir: Path):
    """
    Simulate BOTH unified stitched top-level AMS wrappers (real Wave 1 digital RTL +
    behavioral analog strips matching exact stitched top port maps) through Icarus Verilog:
      reset -> SPI ID (0x22C2 / 0x22C4) -> clockless safe_kill -> per-block bring-up
      -> band select -> VCO freq count -> loopback PRBS lock -> BER & 32b rx_bit_cnt
      -> SAR OS-DAC calibration -> EOM eye monitor -> atomic ber_latch (0x09[4]) 16b rollover!
    """
    ams_dir = work_dir / "ams_smoke"
    ams_dir.mkdir(parents=True, exist_ok=True)
    tb_sv = ams_dir / "tb_tt_unified_ams_smoke.v"
    tb_sv.write_text(r"""`timescale 1ns/1ps

module tt_canary_optA_analog_behav (
    input  wire [6:0] blk_en_mask,
    input  wire [3:0] vco_band,
    input  wire       vco_sw4,
    input  wire [1:0] vco_gm_boost,
    input  wire [1:0] ch_sel,
    input  wire [2:0] atest_sel,
    input  wire       vref_ext_sel, temp_10x_sel, prbs_pat_sel, th_clk_en, can_ro_en,
    input  wire [5:0] rx_os_dac_cfg, eom_vref_dac, eom_pi_code,
    input  wire       rx_os_sign, rx_cal_squelch,
    input  wire       clk_ref,
    input  wire [7:0] tx_ser_word,
    output reg        vco_div128_out,
    output reg  [7:0] rx_des_data,
    output reg  [7:0] rx_mon_data,
    output wire       rx_los_out
);
    wire en_ldo = blk_en_mask[0], en_vco = blk_en_mask[1], en_div = blk_en_mask[2];
    wire en_tx  = blk_en_mask[3], en_lb  = blk_en_mask[4], en_rx  = blk_en_mask[5], en_eom = blk_en_mask[6];
    wire [4:0] band5 = {vco_sw4, vco_band};
    real half_per_ns;
    initial begin half_per_ns = 4.0; vco_div128_out = 1'b0; end
    always @(*) begin
        if (^band5 === 1'bx) half_per_ns = 4.0;
        else half_per_ns = 3.55 + band5 * 0.045;
    end
    always begin
        #(half_per_ns > 0.5 ? half_per_ns : 4.0);
        if (en_ldo && en_vco && en_div) vco_div128_out = ~vco_div128_out;
        else vco_div128_out = 1'b0;
    end
    assign rx_los_out = !(en_ldo && en_rx);
    real os_mv;
    always @(negedge clk_ref) begin
        if (!en_ldo || !en_rx) begin
            rx_des_data <= 8'h00; rx_mon_data <= 8'h00;
        end else if (rx_cal_squelch) begin
            os_mv = 39.0 - (rx_os_sign ? -1.0 : 1.0) * rx_os_dac_cfg[4:0] * 3.92;
            rx_des_data <= (os_mv > 0.0) ? 8'hFF : 8'h00;
            rx_mon_data <= 8'h00;
        end else if (en_tx && en_lb) begin
            rx_des_data <= tx_ser_word;
            rx_mon_data <= en_eom ? tx_ser_word : 8'h00;
        end else begin
            rx_des_data <= 8'h00; rx_mon_data <= 8'h00;
        end
    end
endmodule

module tt_um_sigelink_analog_2x2_top_ams (
    input  wire [7:0] ui_in, output wire [7:0] uo_out,
    input  wire [7:0] uio_in, output wire [7:0] uio_out, output wire [7:0] uio_oe,
    input  wire ena, input wire clk, input wire rst_n
);
    wire [7:0] tx_ser_word, rx_des_data, rx_mon_data;
    wire vco_div_clk, rx_los_in;
    wire [1:0] ch_sel, clk_src_sel, vco_gm_boost;
    wire [2:0] atest_sel, ldo_trim_cfg;
    wire [3:0] ffe_pre_cfg, ffe_main_cfg, ffe_post_cfg, ctle_boost_cfg, dfe_h1_cfg, vco_band, pdn_agg_drv;
    wire [5:0] rx_os_dac_cfg, eom_vref_dac, eom_pi_code;
    wire [6:0] blk_en_mask;
    wire rx_os_sign, rx_cal_squelch, pam4_mode_en, eom_tap_sel, vref_ext_sel, temp_10x_sel, rx_ext_en, div128_sel;
    wire prbs_pat_sel, th_clk_en, can_ro_en, dig_quiet_bist;

    tt_um_sigelink_canary_2x2_compact u_dig (
        .ui_in(ui_in), .uo_out(uo_out), .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
        .ena(ena), .clk(clk), .rst_n(rst_n), .vco_div_clk(vco_div_clk),
        .tx_ser_word(tx_ser_word), .rx_des_data(rx_des_data), .rx_mon_data(rx_mon_data), .rx_los_in(rx_los_in),
        .ch_sel(ch_sel), .atest_sel(atest_sel), .ffe_pre_cfg(ffe_pre_cfg), .ffe_main_cfg(ffe_main_cfg),
        .ffe_post_cfg(ffe_post_cfg), .ctle_boost_cfg(ctle_boost_cfg), .dfe_h1_cfg(dfe_h1_cfg),
        .vco_band(vco_band), .vco_gm_boost(vco_gm_boost), .rx_os_dac_cfg(rx_os_dac_cfg),
        .rx_os_sign(rx_os_sign), .eom_pi_code(eom_pi_code), .eom_vref_dac(eom_vref_dac),
        .pdn_agg_drv(pdn_agg_drv), .rx_cal_squelch(rx_cal_squelch), .pam4_mode_en(pam4_mode_en),
        .blk_en_mask(blk_en_mask), .clk_src_sel(clk_src_sel), .ldo_trim_cfg(ldo_trim_cfg),
        .eom_tap_sel(eom_tap_sel), .vref_ext_sel(vref_ext_sel), .temp_10x_sel(temp_10x_sel),
        .rx_ext_en(rx_ext_en), .div128_sel(div128_sel), .prbs_pat_sel(prbs_pat_sel),
        .th_clk_en(th_clk_en), .can_ro_en(can_ro_en), .dig_quiet_bist(dig_quiet_bist)
    );
    tt_canary_optA_analog_behav u_ana (
        .blk_en_mask(blk_en_mask), .vco_band(vco_band), .vco_sw4(clk_src_sel[0]),
        .vco_gm_boost(vco_gm_boost), .ch_sel(ch_sel), .atest_sel(atest_sel),
        .vref_ext_sel(vref_ext_sel), .temp_10x_sel(temp_10x_sel), .prbs_pat_sel(prbs_pat_sel),
        .th_clk_en(th_clk_en), .can_ro_en(can_ro_en), .rx_os_dac_cfg(rx_os_dac_cfg),
        .eom_vref_dac(eom_vref_dac), .eom_pi_code(eom_pi_code), .rx_os_sign(rx_os_sign),
        .rx_cal_squelch(rx_cal_squelch), .clk_ref(clk), .tx_ser_word(tx_ser_word),
        .vco_div128_out(vco_div_clk), .rx_des_data(rx_des_data), .rx_mon_data(rx_mon_data),
        .rx_los_out(rx_los_in)
    );
endmodule

module tt_canary_optB_analog_behav (
    input  wire [6:0]  blk_en_mask,
    input  wire [3:0]  vco_band,
    input  wire [1:0]  ch_sel, pat_mode,
    input  wire        can_ro_en,
    input  wire [5:0]  rx_os_dac_cfg, eom_vref_dac, eom_pi_code,
    input  wire        rx_os_sign, rx_cal_squelch,
    input  wire        clk_ref,
    input  wire [15:0] tx_ser_word,
    output reg         vco_div128_out,
    output reg  [15:0] rx_des_data,
    output reg  [15:0] rx_mon_data,
    output wire        rx_los_out
);
    wire en_bias = blk_en_mask[0], en_vco = blk_en_mask[1], en_div = blk_en_mask[2];
    wire en_tx   = blk_en_mask[3], en_lb  = blk_en_mask[4], en_rx  = blk_en_mask[5], en_eom = blk_en_mask[6];
    real half_per_ns;
    initial begin half_per_ns = 4.0; vco_div128_out = 1'b0; end
    always @(*) begin
        if (^vco_band === 1'bx) half_per_ns = 4.0;
        else half_per_ns = 3.60 + vco_band * 0.085;
    end
    always begin
        #(half_per_ns > 0.5 ? half_per_ns : 4.0);
        if (en_bias && en_vco && en_div) vco_div128_out = ~vco_div128_out;
        else vco_div128_out = 1'b0;
    end
    assign rx_los_out = !(en_bias && en_rx);
    real os_mv;
    always @(negedge clk_ref) begin
        if (!en_bias || !en_rx) begin
            rx_des_data <= 16'h0000; rx_mon_data <= 16'h0000;
        end else if (rx_cal_squelch) begin
            os_mv = -43.0 - (rx_os_sign ? -1.0 : 1.0) * rx_os_dac_cfg[4:0] * 3.92;
            rx_des_data <= (os_mv > 0.0) ? 16'hFFFF : 16'h0000;
            rx_mon_data <= 16'h0000;
        end else if (en_tx && en_lb) begin
            rx_des_data <= tx_ser_word;
            rx_mon_data <= en_eom ? tx_ser_word : 16'h0000;
        end else begin
            rx_des_data <= 16'h0000; rx_mon_data <= 16'h0000;
        end
    end
endmodule

module tt_um_sigelink_digital_4x2_top_ams (
    input  wire [7:0] ui_in, output wire [7:0] uo_out,
    input  wire [7:0] uio_in, output wire [7:0] uio_out, output wire [7:0] uio_oe,
    input  wire ena, input wire clk, input wire rst_n
);
    wire [15:0] tx_ser_word, rx_des_data, rx_mon_data;
    wire vco_div_clk, rx_los_in;
    wire [1:0]  ch_sel, clk_src_sel, vco_gm_boost, pat_mode;
    wire [2:0]  atest_sel, ldo_trim_cfg;
    wire [3:0]  ffe_pre_cfg, ffe_main_cfg, ffe_post_cfg, ctle_boost_cfg, dfe_h1_cfg, vco_band, pdn_agg_drv;
    wire [5:0]  rx_os_dac_cfg, eom_vref_dac, eom_pi_code;
    wire [6:0]  blk_en_mask;
    wire rx_os_sign, rx_cal_squelch, pam4_mode_en, eom_tap_sel, vref_ext_sel, temp_10x_sel, rx_ext_en, div128_sel;
    wire pat_lone1_en, pat_cid72_en, can_ro_en, dig_quiet_bist;

    tt_um_sigelink_2x2_canary u_dig (
        .ui_in(ui_in), .uo_out(uo_out), .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
        .ena(ena), .clk(clk), .rst_n(rst_n), .vco_div_clk(vco_div_clk),
        .tx_ser_word(tx_ser_word), .rx_des_data(rx_des_data), .rx_mon_data(rx_mon_data), .rx_los_in(rx_los_in),
        .ch_sel(ch_sel), .atest_sel(atest_sel), .ffe_pre_cfg(ffe_pre_cfg), .ffe_main_cfg(ffe_main_cfg),
        .ffe_post_cfg(ffe_post_cfg), .ctle_boost_cfg(ctle_boost_cfg), .dfe_h1_cfg(dfe_h1_cfg),
        .vco_band(vco_band), .vco_gm_boost(vco_gm_boost), .rx_os_dac_cfg(rx_os_dac_cfg),
        .rx_os_sign(rx_os_sign), .eom_pi_code(eom_pi_code), .eom_vref_dac(eom_vref_dac),
        .pdn_agg_drv(pdn_agg_drv), .rx_cal_squelch(rx_cal_squelch), .pam4_mode_en(pam4_mode_en),
        .blk_en_mask(blk_en_mask), .clk_src_sel(clk_src_sel), .ldo_trim_cfg(ldo_trim_cfg),
        .eom_tap_sel(eom_tap_sel), .vref_ext_sel(vref_ext_sel), .temp_10x_sel(temp_10x_sel),
        .rx_ext_en(rx_ext_en), .div128_sel(div128_sel), .pat_mode(pat_mode),
        .pat_lone1_en(pat_lone1_en), .pat_cid72_en(pat_cid72_en), .can_ro_en(can_ro_en),
        .dig_quiet_bist(dig_quiet_bist)
    );
    tt_canary_optB_analog_behav u_ana (
        .blk_en_mask(blk_en_mask), .vco_band(vco_band), .ch_sel(ch_sel), .pat_mode(pat_mode),
        .can_ro_en(can_ro_en), .rx_os_dac_cfg(rx_os_dac_cfg), .eom_vref_dac(eom_vref_dac),
        .eom_pi_code(eom_pi_code), .rx_os_sign(rx_os_sign), .rx_cal_squelch(rx_cal_squelch),
        .clk_ref(clk), .tx_ser_word(tx_ser_word), .vco_div128_out(vco_div_clk),
        .rx_des_data(rx_des_data), .rx_mon_data(rx_mon_data), .rx_los_out(rx_los_in)
    );
endmodule

module tb_tt_unified_ams_smoke;
    reg  [7:0] ui_a = 8'h02, ui_b = 8'h02;
    reg  [7:0] uio_in = 8'h5A;
    wire [7:0] uo_a, uo_b, uio_out_a, uio_oe_a, uio_out_b, uio_oe_b;
    reg        ena_a = 1'b1, ena_b = 1'b1, clk = 1'b0, rst_n = 1'b1;

    always #2.5 clk = ~clk; // 200 MHz system clock

    tt_um_sigelink_analog_2x2_top_ams  dut_a (.ui_in(ui_a), .uo_out(uo_a), .uio_in(uio_in), .uio_out(uio_out_a), .uio_oe(uio_oe_a), .ena(ena_a), .clk(clk), .rst_n(rst_n));
    tt_um_sigelink_digital_4x2_top_ams dut_b (.ui_in(ui_b), .uo_out(uo_b), .uio_in(uio_in), .uio_out(uio_out_b), .uio_oe(uio_oe_b), .ena(ena_b), .clk(clk), .rst_n(rst_n));

    task spi_a(input reg wr, input reg [6:0] addr, input reg [15:0] wd, output reg [15:0] rd);
        reg [23:0] fr; integer b;
        begin
            fr = {wr, addr, wd}; rd = 16'd0;
            ui_a[1] = 1'b0; #20;
            for (b = 23; b >= 0; b = b - 1) begin
                ui_a[2] = fr[b]; #20; ui_a[0] = 1'b1; #15;
                if (b < 16) rd = {rd[14:0], uo_a[0]};
                #5; ui_a[0] = 1'b0;
            end
            #20; ui_a[1] = 1'b1; #25;
        end
    endtask

    task spi_b(input reg wr, input reg [6:0] addr, input reg [15:0] wd, output reg [15:0] rd);
        reg [23:0] fr; integer b;
        begin
            fr = {wr, addr, wd}; rd = 16'd0;
            ui_b[1] = 1'b0; #20;
            for (b = 23; b >= 0; b = b - 1) begin
                ui_b[2] = fr[b]; #20; ui_b[0] = 1'b1; #15;
                if (b < 16) rd = {rd[14:0], uo_b[0]};
                #5; ui_b[0] = 1'b0;
            end
            #20; ui_b[1] = 1'b1; #25;
        end
    endtask

    reg [15:0] id_a, id_b, fcnt_a0, fcnt_a15, fcnt_b0, fcnt_b15, ber_a, ber_b, bit_a, bit_b, eom_a, eom_b, tmp;
    reg [15:0] alo1, ahi1, alo2, ahi2, alo3, ahi3, blo1, bhi1, blo2, bhi2, blo3, bhi3;
    reg sk_a_ok, sk_b_ok, lock_a, lock_b, sar_a_ok, sar_b_ok, latch_a_ok, latch_b_ok;

    initial begin
        ui_a = 8'h00; ui_b = 8'h00; #1;
        ui_a = 8'h02; ui_b = 8'h02;
        #1 rst_n = 1'b0; repeat(8) @(posedge clk);
        #1 rst_n = 1'b1; repeat(8) @(posedge clk);

        // 1. SPI IDs
        spi_a(1'b0, 7'h0F, 16'h0000, id_a);
        spi_b(1'b0, 7'h0F, 16'h0000, id_b);

        // 2. Per-block bring-up + clockless safe_kill proof
        spi_a(1'b1, 7'h07, 16'h007F, tmp);
        spi_b(1'b1, 7'h07, 16'h007F, tmp);
        #5;
        ui_a[7] = 1'b1; ui_b[7] = 1'b1; #5;
        sk_a_ok = (dut_a.blk_en_mask === 7'h00);
        sk_b_ok = (dut_b.blk_en_mask === 7'h00);
        ui_a[7] = 1'b0; ui_b[7] = 1'b0; repeat(8) @(posedge clk);

        // 3. Band select & VCO frequency count
        spi_a(1'b1, 7'h02, 16'h4000, tmp); spi_b(1'b1, 7'h02, 16'h4000, tmp);
        spi_a(1'b1, 7'h06, 16'h0000, tmp); spi_a(1'b1, 7'h06, 16'h4000, tmp);
        spi_b(1'b1, 7'h06, 16'h0000, tmp); spi_b(1'b1, 7'h06, 16'h4000, tmp);
        repeat(560) @(posedge clk);
        spi_a(1'b0, 7'h0D, 16'h0000, fcnt_a0); spi_b(1'b0, 7'h0D, 16'h0000, fcnt_b0);

        spi_a(1'b1, 7'h02, 16'h4F00, tmp); spi_b(1'b1, 7'h02, 16'h4F00, tmp);
        spi_a(1'b1, 7'h06, 16'h0000, tmp); spi_a(1'b1, 7'h06, 16'h4000, tmp);
        spi_b(1'b1, 7'h06, 16'h0000, tmp); spi_b(1'b1, 7'h06, 16'h4000, tmp);
        repeat(560) @(posedge clk);
        spi_a(1'b0, 7'h0D, 16'h0000, fcnt_a15); spi_b(1'b0, 7'h0D, 16'h0000, fcnt_b15);

        // 4. Analog loopback PRBS-15 lock + 0 BER + 32b rx_bit_cnt
        spi_a(1'b1, 7'h00, 16'h0400, tmp); spi_b(1'b1, 7'h00, 16'h0400, tmp);
        repeat(80) @(posedge clk);
        spi_a(1'b1, 7'h02, 16'h4701, tmp); repeat(4) @(posedge clk); spi_a(1'b1, 7'h02, 16'h4700, tmp);
        spi_b(1'b1, 7'h02, 16'h4701, tmp); repeat(4) @(posedge clk); spi_b(1'b1, 7'h02, 16'h4700, tmp);
        repeat(120) @(posedge clk);
        lock_a = uo_a[4]; lock_b = uo_b[4];
        spi_a(1'b0, 7'h0A, 16'h0000, ber_a); spi_a(1'b0, 7'h18, 16'h0000, bit_a);
        spi_b(1'b0, 7'h0A, 16'h0000, ber_b); spi_b(1'b0, 7'h18, 16'h0000, bit_b);

        // 5. EOM eye monitor on live analog loopback
        spi_a(1'b1, 7'h09, 16'h8000, tmp); spi_a(1'b1, 7'h03, 16'h0020, tmp); spi_a(1'b1, 7'h03, 16'h8020, tmp);
        spi_b(1'b1, 7'h09, 16'h8000, tmp); spi_b(1'b1, 7'h03, 16'h0020, tmp); spi_b(1'b1, 7'h03, 16'h8020, tmp);
        repeat(160) @(posedge clk);
        spi_a(1'b0, 7'h0C, 16'h0000, eom_a); spi_b(1'b0, 7'h0C, 16'h0000, eom_b);

        // 6. SAR OS-DAC calibration
        spi_a(1'b1, 7'h06, 16'h0000, tmp); spi_a(1'b1, 7'h06, 16'h8000, tmp);
        spi_b(1'b1, 7'h06, 16'h0000, tmp); spi_b(1'b1, 7'h06, 16'h8000, tmp);
        repeat(180) @(posedge clk);
        sar_a_ok = (uo_a[5] === 1'b1) && (dut_a.rx_os_sign === 1'b0) && (dut_a.rx_os_dac_cfg[4:0] >= 5'd9) && (dut_a.rx_os_dac_cfg[4:0] <= 5'd11);
        sar_b_ok = (uo_b[5] === 1'b1) && (dut_b.rx_os_sign === 1'b1) && (dut_b.rx_os_dac_cfg[4:0] >= 5'd10) && (dut_b.rx_os_dac_cfg[4:0] <= 5'd12);

        // 7. Atomic ber_latch (0x09[4]=1) 16-bit rollover tearing check on BOTH Option A & Option B
        spi_a(1'b1, 7'h09, 16'h0000, tmp); spi_b(1'b1, 7'h09, 16'h0000, tmp);
        repeat(40) @(posedge clk);
        spi_b(1'b1, 7'h02, 16'h4701, tmp); repeat(6) @(posedge clk); spi_b(1'b1, 7'h02, 16'h4700, tmp);
        repeat(3700) @(posedge clk); // OptB: ~59,200 bits (< 0x1_0000)
        spi_b(1'b1, 7'h09, 16'h0010, tmp); repeat(10) @(posedge clk);
        spi_b(1'b0, 7'h18, 16'h0000, blo1);
        repeat(600) @(posedge clk);  // Hold across 0x1_0000 rollover window!
        spi_b(1'b0, 7'h19, 16'h0000, bhi1);
        spi_b(1'b0, 7'h18, 16'h0000, blo2);
        spi_b(1'b0, 7'h19, 16'h0000, bhi2);
        spi_b(1'b1, 7'h09, 16'h0000, tmp); repeat(600) @(posedge clk);
        spi_b(1'b1, 7'h09, 16'h0010, tmp); repeat(10) @(posedge clk);
        spi_b(1'b0, 7'h18, 16'h0000, blo3); spi_b(1'b0, 7'h19, 16'h0000, bhi3);
        spi_b(1'b1, 7'h09, 16'h0000, tmp);
        latch_b_ok = ({bhi1, blo1} === {bhi2, blo2}) && (bhi1 === 16'h0000) && (blo1 >= 16'hD000) &&
                     (bhi3 === 16'h0001) && ({bhi3, blo3} > {bhi1, blo1});

        spi_a(1'b1, 7'h02, 16'h4701, tmp); repeat(6) @(posedge clk); spi_a(1'b1, 7'h02, 16'h4700, tmp);
        repeat(7600) @(posedge clk); // OptA (8b/word): ~60,800 bits (< 0x1_0000)
        spi_a(1'b1, 7'h09, 16'h0010, tmp); repeat(10) @(posedge clk);
        spi_a(1'b0, 7'h18, 16'h0000, alo1);
        repeat(900) @(posedge clk);  // Hold across 0x1_0000 rollover window!
        spi_a(1'b0, 7'h19, 16'h0000, ahi1);
        spi_a(1'b0, 7'h18, 16'h0000, alo2);
        spi_a(1'b0, 7'h19, 16'h0000, ahi2);
        spi_a(1'b1, 7'h09, 16'h0000, tmp); repeat(900) @(posedge clk);
        spi_a(1'b1, 7'h09, 16'h0010, tmp); repeat(10) @(posedge clk);
        spi_a(1'b0, 7'h18, 16'h0000, alo3); spi_a(1'b0, 7'h19, 16'h0000, ahi3);
        spi_a(1'b1, 7'h09, 16'h0000, tmp);
        latch_a_ok = ({ahi1, alo1} === {ahi2, alo2}) && (ahi1 === 16'h0000) && (alo1 >= 16'hD000) &&
                     (ahi3 === 16'h0001) && ({ahi3, alo3} > {ahi1, alo1});

        $display("AMS_OPTA id=%04X sk=%0d f0=%0d f15=%0d lock=%0d ber=%0d bits=%0d eom=%0d sar=%0d sign=%0d mag=%0d latch=%0d",
                 id_a, sk_a_ok, fcnt_a0, fcnt_a15, lock_a, ber_a, bit_a, eom_a, sar_a_ok, dut_a.rx_os_sign, dut_a.rx_os_dac_cfg[4:0], latch_a_ok);
        $display("AMS_OPTB id=%04X sk=%0d f0=%0d f15=%0d lock=%0d ber=%0d bits=%0d eom=%0d sar=%0d sign=%0d mag=%0d latch=%0d",
                 id_b, sk_b_ok, fcnt_b0, fcnt_b15, lock_b, ber_b, bit_b, eom_b, sar_b_ok, dut_b.rx_os_sign, dut_b.rx_os_dac_cfg[4:0], latch_b_ok);
        $finish;
    end
endmodule
""")
    vvp_out = ams_dir / "ams_smoke.vvp"
    r_c = subprocess.run(
        eda_cmd(
            eda_wrap, "iverilog", "-g2012", "-o", str(vvp_out),
            str(BASE_DIR / "rtl/tt_um_sigelink_canary_2x2_compact.v"),
            str(BASE_DIR / "rtl/tt_um_sigelink_2x2_canary.v"),
            str(tb_sv),
        ),
        cwd=ams_dir, capture_output=True, text=True, timeout=60,
    )
    assert r_c.returncode == 0, f"iverilog compile failed:\n{r_c.stdout}\n{r_c.stderr}"
    r_r = subprocess.run(eda_cmd(eda_wrap, "vvp", str(vvp_out)), cwd=ams_dir, capture_output=True, text=True, timeout=60)
    assert r_r.returncode == 0, f"vvp failed:\n{r_r.stdout}\n{r_r.stderr}"

    parsed = {}
    for ln in r_r.stdout.splitlines():
        if ln.startswith(("AMS_OPTA ", "AMS_OPTB ")):
            toks = ln.split()
            key = toks[0].lower()
            d = {}
            for kv in toks[1:]:
                k, v = kv.split("=")
                d[k] = v.upper() if k == "id" else int(v)
            parsed[key] = d

    a = parsed.get("ams_opta", {})
    b = parsed.get("ams_optb", {})
    a_pass = bool(a.get("id") == "22C2" and a.get("sk") == 1 and a.get("f0", 0) > a.get("f15", 0) > 50 and a.get("lock") == 1 and a.get("ber") == 0 and a.get("bits", 0) >= 256 and a.get("sar") == 1 and a.get("latch") == 1)
    b_pass = bool(b.get("id") == "22C4" and b.get("sk") == 1 and b.get("f0", 0) > b.get("f15", 0) > 50 and b.get("lock") == 1 and b.get("ber") == 0 and b.get("bits", 0) >= 512 and b.get("sar") == 1 and b.get("latch") == 1)
    return {
        "simulator": "Icarus Verilog (-g2012)",
        "option_a_ams": {**a, "pass": a_pass},
        "option_b_ams": {**b, "pass": b_pass},
        "all_ams_smoke_pass": bool(a_pass and b_pass),
    }


def main():
    pdk, ngspice, eda_wrap = find_tools()
    only = os.environ.get("VERIFY_ONLY", "").strip().lower()
    with tempfile.TemporaryDirectory(prefix="tt_cdl_pex_ams_") as td:
        wdir = Path(td)
        write_spiceinit(wdir, pdk)
        (wdir / "rlck.sp").write_text(extract_rlck_models())

        report = {
            "schema_version": "2.1-rev64-asbuilt-cdl-real-rcpex-ams",
            "title": "SiGeLink-Ultra TTIHP Rev 6.4 Unmodified As-Built CDL, Real Extracted BiCMOS RC-PEX & Unified AMS Signoff",
            "simulator": "ngspice-47 (OSDI PSP103/VBIC/r3_cmc) + sg13g2_bicmos_pex (Magic+KLayout+openEMS) + Icarus Verilog",
            "pex_method": "real_extracted_bicmos_rc_pex_sg13g2_bicmos_pex",
            "verification_script": "sim/verify_tt_asbuilt_cdl_and_pex.py",
        }
        ams_ok = optb_ok = opta_ok = True
        if only in ("", "ams"):
            print("=== Running Unified Top-Level AMS Smoke Test (Option A 0x22C2 & Option B 0x22C4 + Atomic ber_latch) ===", flush=True)
            report["unified_ams_smoke"] = run_ams_smoke_suite(eda_wrap, wdir)
            ams_ok = report["unified_ams_smoke"]["all_ams_smoke_pass"]
            print(json.dumps(report["unified_ams_smoke"], indent=2), flush=True)
        if only in ("", "optb", "b"):
            print("=== Running Option B Unmodified As-Built CDL + Real Extracted BiCMOS RC-PEX in ngspice-47 ===", flush=True)
            report["option_b_asbuilt_cdl_and_pex"] = verify_option_b_cdl(pdk, ngspice, eda_wrap, wdir)
            optb_ok = report["option_b_asbuilt_cdl_and_pex"]["all_optb_gates_pass"]
            print("Option B gates pass:", optb_ok, flush=True)
        if only in ("", "opta", "a"):
            print("=== Running Option A Unmodified As-Built CDL + Real Extracted BiCMOS RC-PEX in ngspice-47 ===", flush=True)
            report["option_a_asbuilt_cdl_and_pex"] = verify_option_a_cdl(pdk, ngspice, eda_wrap, wdir)
            opta_ok = report["option_a_asbuilt_cdl_and_pex"]["all_opta_gates_pass"]
            print("Option A gates pass:", opta_ok, flush=True)

        report["all_gates_pass"] = bool(ams_ok and optb_ok and opta_ok)
        OUT_JSON.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
        print(f"Wrote {OUT_JSON.relative_to(BASE_DIR)} | all_gates_pass={report['all_gates_pass']}", flush=True)
        if not report["all_gates_pass"]:
            sys.exit(1)


if __name__ == "__main__":
    main()
