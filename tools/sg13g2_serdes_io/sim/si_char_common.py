#!/usr/bin/env python3
"""Shared portable infrastructure for SiGeLink-Ultra (IHP SG13G2) SI & JSSC Characterization.

Zero hardcoded home directories or conversation UUIDs: all paths resolve dynamically
from __file__, environment variables (NGSPICE, PDK_ROOT, SI_ART_DIR), or CLI args.
"""
import json
import math
import os
import re
import shutil
import subprocess
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

SIM_DIR = Path(__file__).resolve().parent
ROOT_DIR = SIM_DIR.parent
WORK_DIR = SIM_DIR / "si_char_work"
RES_DIR = SIM_DIR / "results"
DOCS_DIR = ROOT_DIR / "docs"
FIG_DIR = DOCS_DIR / "figures"

SP_MAIN = str(ROOT_DIR / "spice" / "sg13g2_serdes_v5_ultra.sp")
SP_CAN = str(ROOT_DIR / "spice" / "tt_2x2_canary_analog.sp")
SP_CH = str(ROOT_DIR / "spice" / "diff_channels.sp")
RTL_DIG = str(ROOT_DIR / "rtl" / "sg13g2_serdes_digital_v3_1.v")
RTL_PRBS = str(ROOT_DIR / "rtl" / "sg13g2_prbs128_gf2.v")
RTL_PLL = str(ROOT_DIR / "rtl" / "sg13g2_fracn_mash_pll.v")

NGSPICE = (
    os.environ.get("NGSPICE")
    or shutil.which("ngspice")
    or str(Path.home() / ".local" / "eda" / "ngspice" / "bin" / "ngspice")
)
_pdk_raw = os.environ.get("PDK_ROOT") or str(Path.home() / ".local" / "eda" / "pdks")
PDK_ROOT = _pdk_raw if os.path.isdir(os.path.join(_pdk_raw, "libs.tech")) else os.path.join(_pdk_raw, "ihp-sg13g2")
MOD = f"{PDK_ROOT}/libs.tech/ngspice/models"
OSDI = f"{PDK_ROOT}/libs.tech/ngspice/osdi"
DEV_APPIMAGE = os.environ.get(
    "LIBRELANE_DEVSHELL",
    str(Path.home() / ".local" / "eda" / "librelane-devshell-x86_64.AppImage"),
)

OSDI_LOAD = (
    "set num_threads=1\n"
    f"pre_osdi {OSDI}/psp103.osdi\n"
    f"pre_osdi {OSDI}/psp103_nqs.osdi\n"
    f"pre_osdi {OSDI}/r3_cmc.osdi\n"
)

SIM_ENV = {
    **os.environ,
    "OMP_NUM_THREADS": "1",
    "OPENBLAS_NUM_THREADS": "1",
    "MKL_NUM_THREADS": "1",
}

for _d in (WORK_DIR, RES_DIR, DOCS_DIR, FIG_DIR):
    _d.mkdir(parents=True, exist_ok=True)


# Causal 3-branch Foster/Cauer sqrt(f)+f skin-effect + dielectric Debye SR channel (~12.9 dB @ 16 GHz)
SKINF_CH_SP = """
.subckt diff_skinf_sec inp inn outp outn vss
LpA inp p1 120p
Rp0 p1  p2 0.045
Lp1 p2  p3 45p
Rp1 p2  p3 1.35
Lp2 p3  p4 16p
Rp2 p3  p4 5.20
Lp3 p4  p5 5.5p
Rp3 p4  p5 16.0
Cp0 p5  vss 96f
Cd1 p5  pd1 12f
Rd1 pd1 vss 1600
Cd2 p5  pd2 6f
Rd2 pd2 vss 320
LpB p5  outp 120p
LnA inn n1 120p
Rn0 n1  n2 0.045
Ln1 n2  n3 45p
Rn1 n2  n3 1.35
Ln2 n3  n4 16p
Rn2 n3  n4 5.20
Ln3 n4  n5 5.5p
Rn3 n4  n5 16.0
Cn0 n5  vss 96f
Cdn1 n5 nd1 12f
Rdn1 nd1 vss 1600
Cdn2 n5 nd2 6f
Rdn2 nd2 vss 320
LnB n5  outn 120p
.ends diff_skinf_sec

.subckt diff_skinf_x8 inp inn outp outn vss
X0 inp inn p1 n1 vss diff_skinf_sec
X1 p1  n1  p2 n2 vss diff_skinf_sec
X2 p2  n2  p3 n3 vss diff_skinf_sec
X3 p3  n3  p4 n4 vss diff_skinf_sec
X4 p4  n4  p5 n5 vss diff_skinf_sec
X5 p5  n5  p6 n6 vss diff_skinf_sec
X6 p6  n6  p7 n7 vss diff_skinf_sec
X7 p7  n7  outp outn vss diff_skinf_sec
.ends diff_skinf_x8

.subckt ch_sr_12db_skinf inp inn outp outn vss
X0 inp inn p1 n1 vss diff_skinf_x8
X1 p1  n1  p2 n2 vss diff_skinf_x8
X2 p2  n2  p3 n3 vss diff_skinf_x8
X3 p3  n3  p4 n4 vss diff_skinf_x8
X4 p4  n4  p5 n5 vss diff_skinf_x8
X5 p5  n5  p6 n6 vss diff_skinf_x8
X6 p6  n6  p7 n7 vss diff_skinf_x8
X7 p7  n7  outp outn vss diff_skinf_x8
.ends ch_sr_12db_skinf
"""


def make_causal_channel_sp(sub_name: str, loss_db_16g: float) -> str:
    """Synthesize a high-Bragg (>60 GHz) causal 100-ohm differential RLGC ladder
    calibrated to exact target insertion loss (dB) at 16 GHz (proportional length scaling)."""
    if loss_db_16g <= 0.2:
        # Short 2 mm lossless/0.1 dB coax/trace
        return f"""
.subckt {sub_name} inp inn outp outn vss
X0 inp inn outp outn vss diff_rlcg_sec la=60p rdc=0.01 lsk=5p rsk=0.1 c0=48f cd=1f rd=10k
.ends {sub_name}
"""
    # ch_sr_12db has 8x8=64 sections -> ~12.9 dB @ 16 GHz => ~0.2016 dB/section;
    # Use 64 fixed sections and scale resistive/dielectric loss smoothly so group delay stays realistic.
    scale = max(0.02, loss_db_16g / 12.9)
    rdc = 6.25e-2 * scale
    lsk = 2.50e-11 * scale
    rsk = 4.5312 * scale
    rd = 2.00e3 / max(0.05, scale)
    cd = 1.40e-14 * min(scale, 2.5)
    lines = [f".subckt {sub_name} inp inn outp outn vss"]
    prev_p, prev_n = "inp", "inn"
    for k in range(8):
        nxt_p = "outp" if k == 7 else f"p{k+1}"
        nxt_n = "outn" if k == 7 else f"n{k+1}"
        lines.append(
            f"X{k} {prev_p} {prev_n} {nxt_p} {nxt_n} vss diff_rlcg_x8 "
            f"la=1.2500e-10 rdc={rdc:.4e} lsk={lsk:.4e} rsk={rsk:.4e} "
            f"c0=1.0000e-13 cd={cd:.4e} rd={rd:.4e}"
        )
        prev_p, prev_n = nxt_p, nxt_n
    lines.append(f".ends {sub_name}")
    return "\n".join(lines) + "\n"


def corner_libs(ch="hbt_typ", cm="mos_tt", cr="res_typ", cc="cap_typ", include_dio=True) -> str:
    dio = f".lib {MOD}/cornerDIO.lib dio_tt\n" if include_dio else ""
    return (
        f".lib {MOD}/cornerHBT.lib {ch}\n"
        f".lib {MOD}/cornerMOSlv.lib {cm}\n"
        f".lib {MOD}/cornerMOShv.lib {cm}\n"
        f".lib {MOD}/cornerRES.lib {cr}\n"
        f".lib {MOD}/cornerCAP.lib {cc}\n"
        f"{dio}"
    )


def mc_libs(seed: int) -> str:
    """Combined IHP SG13G2 PDK process (_stat) + local device mismatch (_mod_mismatch)."""
    return f""".param rsh_rhigh_norm=1360 rsh_rppd_norm=260.0 rsh_rsil_norm=7.0 res_area_norm=1.0 res_rpara_norm=1.0
.param cap_carea_norm=1.5E-15 cap_cpara_norm=1.0
.param vbic_cje_norm=1.0 vbic_cjc_norm=1.0 vbic_cjcp_norm=1.0 vbic_is_norm=1.0 vbic_ibei_norm=1.0 vbic_re_norm=1.0 vbic_rcx_norm=1.0 vbic_rbx_norm=1.0 vbic_tf=1.0
.param sgp_mpa_cje_norm=1.0 sgp_mpa_cjc_norm=1.0 sgp_mpa_is_norm=1.0 sgp_mpa_bf_norm=1.0 sgp_mpa_re_norm=1.0 sgp_mpa_rb_norm=1.0 sgp_mpa_rc_norm=1.0
.include {MOD}/resistors_stat.lib
.include {MOD}/resistors_mod_mismatch.lib
.include {MOD}/capacitors_stat.lib
.include {MOD}/capacitors_mod_mismatch.lib
.include {MOD}/sg13g2_hbt_stat.lib
.include {MOD}/sg13g2_hbt_mod_mismatch.lib
.lib {MOD}/cornerMOSlv.lib mos_tt_mismatch
.lib {MOD}/cornerMOShv.lib mos_tt_mismatch
.lib {MOD}/cornerDIO.lib dio_tt
.option seed={seed}
"""


def run_ng(name: str, deck: str, timeout: int = 240, subdir: str = "") -> str:
    wdir = WORK_DIR / subdir if subdir else WORK_DIR
    wdir.mkdir(parents=True, exist_ok=True)
    fn = wdir / f"{name}.cir"
    # Ensure line 1 is a valid non-empty title line
    if not deck.lstrip().startswith("*"):
        deck = f"* {name}\n" + deck
    fn.write_text(deck)
    r = subprocess.run([NGSPICE, "-b", str(fn)], capture_output=True, text=True, timeout=timeout, env=SIM_ENV)
    if r.returncode != 0 or not re.search(r"ngspice-\d+\s+done", r.stdout):
        raise RuntimeError(f"ngspice failed on {name}:\nSTDERR:\n{r.stderr[-700:]}\nSTDOUT:\n{r.stdout[-700:]}")
    return r.stdout


def gv(out: str, key: str) -> float:
    matches = re.findall(rf"(?:^|\s){re.escape(key)}\s*=\s*([-+]?\d+(?:\.\d+)?(?:[eE][-+]?\d+)?)", out, re.M)
    if not matches:
        raise ValueError(f"Missing measurement '{key}' in ngspice output:\n{out[-600:]}")
    val = float(matches[-1])
    if not math.isfinite(val):
        raise ValueError(f"Non-finite measurement '{key}'={val}")
    return val


def bits4_pins(code: int, hi: str = "vdd_dig") -> str:
    return " ".join(hi if ((code >> b) & 1) else "0" for b in range(4))


def dac_pin_str(pre: int, main: int, post: int, psign: int = 0, qsign: int = 0, hi: str = "vdd_dig") -> str:
    return (
        f"{bits4_pins(pre, hi)} {bits4_pins(main, hi)} {bits4_pins(post, hi)} "
        f"{hi if psign else '0'} {hi if qsign else '0'}"
    )


def gen_prbs15(n: int, seed: int = 0x7FFF) -> list:
    st = seed & 0x7FFF
    if st == 0:
        st = 0x5A3C
    out = []
    for _ in range(n):
        out.append((st >> 14) & 1)
        fb = ((st >> 14) ^ (st >> 13)) & 1
        st = ((st << 1) | fb) & 0x7FFF
    return out


def gen_prbs7(n: int, seed: int = 0x7F) -> list:
    st = seed & 0x7F
    if st == 0:
        st = 0x55
    out = []
    for _ in range(n):
        out.append((st >> 6) & 1)
        fb = ((st >> 6) ^ (st >> 5)) & 1
        st = ((st << 1) | fb) & 0x7F
    return out


def make_pwl_diff(bits, period, tr_frac=0.08, vhi=2.38, vlo=2.08, t0=0.0, edge_jitters=None):
    """Build differential PWL source strings with optional per-edge timing jitter (seconds)."""
    tr = period * tr_frac
    vcm = 0.5 * (vhi + vlo)
    pp = [f"0 {vcm:.4f}"]
    pn = [f"0 {vcm:.4f}"]
    last_t = 0.0
    for i, b in enumerate(bits):
        jit = 0.0 if edge_jitters is None else float(edge_jitters[i])
        ts = max(last_t + 1e-13, t0 + i * period + jit)
        te = max(ts + 1e-13, t0 + (i + 1) * period - tr + (0.0 if edge_jitters is None else float(edge_jitters[min(i + 1, len(edge_jitters) - 1)])))
        vp = vhi if b else vlo
        vn = vlo if b else vhi
        if i == 0 and ts > tr:
            pp.append(f"{ts - tr:.6e} {vcm:.4f}")
            pn.append(f"{ts - tr:.6e} {vcm:.4f}")
        pp.append(f"{ts:.6e} {vp:.4f} {te:.6e} {vp:.4f}")
        pn.append(f"{ts:.6e} {vn:.4f} {te:.6e} {vn:.4f}")
        last_t = te
    return " ".join(pp), " ".join(pn)


def assert_no_nan(obj, path="root"):
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise AssertionError(f"Non-finite value at {path}: {obj}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_nan(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            assert_no_nan(v, f"{path}[{i}]")


def save_json(path: Path, data: dict):
    assert_no_nan(data)
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w") as fp:
        json.dump(data, fp, indent=2, sort_keys=True, allow_nan=False)
        fp.write("\n")


def setup_pub_style():
    """IEEE JSSC / Solid-State Circuits crisp publication plot aesthetics."""
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.titleweight": "bold",
        "axes.labelsize": 9.5,
        "axes.labelweight": "bold",
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "legend.fontsize": 8.0,
        "legend.framealpha": 0.92,
        "legend.edgecolor": "#cbd5e1",
        "axes.grid": True,
        "grid.alpha": 0.30,
        "grid.linestyle": "--",
        "axes.spines.top": False,
        "axes.spines.right": False,
        "figure.facecolor": "#ffffff",
        "axes.facecolor": "#fcfdff",
        "savefig.dpi": 300,
        "savefig.bbox": "tight",
    })


PALETTE = {
    "navy": "#0f294a",
    "blue": "#1d4ed8",
    "cyan": "#0284c7",
    "teal": "#0d9488",
    "green": "#15803d",
    "amber": "#d97706",
    "orange": "#ea580c",
    "red": "#dc2626",
    "purple": "#7c3aed",
    "magenta": "#be185d",
    "slate": "#475569",
    "gray": "#94a3b8",
}


def save_figure(fig, filename: str, art_dir: str = ""):
    """Save 300-DPI PNG to $ROOT/docs/figures/<filename> and optionally copy to art_dir."""
    p_doc = FIG_DIR / filename
    fig.savefig(str(p_doc), dpi=300, bbox_inches="tight", facecolor=fig.get_facecolor())
    target_art = art_dir or os.environ.get("SI_ART_DIR", "")
    if target_art:
        p_art = Path(target_art) / filename
        p_art.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(p_doc, p_art)
    plt.close(fig)
    return str(p_doc)


def read_touchstone_s2p(path: Path):
    """Parse 2-port Touchstone (.s2p) RI/MA/DB file -> freqs_GHz, S (N,2,2 complex)."""
    freqs = []
    rows = []
    unit_scale = 1e9
    fmt = "RI"
    with open(path, "r") as fp:
        for line in fp:
            s = line.strip()
            if not s or s.startswith("!"):
                continue
            if s.startswith("#"):
                toks = s[1:].upper().split()
                if "GHZ" in toks:
                    unit_scale = 1.0
                elif "MHZ" in toks:
                    unit_scale = 1e-3
                elif "HZ" in toks:
                    unit_scale = 1e-9
                for fopt in ("RI", "MA", "DB"):
                    if fopt in toks:
                        fmt = fopt
                continue
            vals = [float(x) for x in s.split()]
            if len(vals) >= 9:
                freqs.append(vals[0] * unit_scale)
                pairs = [(vals[1 + 2 * k], vals[2 + 2 * k]) for k in range(4)]
                c = []
                for a, b in pairs:
                    if fmt == "RI":
                        c.append(complex(a, b))
                    elif fmt == "MA":
                        c.append(a * np.exp(1j * np.deg2rad(b)))
                    else:
                        c.append((10.0 ** (a / 20.0)) * np.exp(1j * np.deg2rad(b)))
                rows.append([[c[0], c[1]], [c[2], c[3]]])
    return np.array(freqs), np.array(rows, dtype=np.complex128)
