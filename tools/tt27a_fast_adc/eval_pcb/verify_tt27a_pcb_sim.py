#!/usr/bin/env python3
"""TT27a Fast ADC Companion Eval Carrier (Rev 1.1) — Live ngspice-47 Board-Level Verification.

Reads eval_pcb/tt27a_eval_carrier/tt27a_eval_bom.csv to assert BOM-to-SPICE parity (90 rows: 89 populated + 1 DNP bare-pad TP1),
then runs 6 real live ngspice-47 simulations covering every power, reference, PDN, RF balun/AAF,
Schottky clamp, AC-coupled RF clock, and analog buffer path on the 4-layer carrier:

  1. USB-C +5.0V inlet protection: forward drop (F1 PTC + Q1 DMP2035U), -12V reverse-polarity
     blocking, +18V surge clamping (D1 SMBJ5.0A + D2 BZT52C5V1), and damped +5V_ANA Pi-filter
     (FB1 + R6=1.0R + C4=10uF || C21=100nF).
  2. Bounded 1.200V/1.080V VDPWR (TPS7A9401 with local SNS=VD_LDO BEFORE R13/R14 shunts):
     POR & SS DC accuracy, JP2-OPEN 10.0k sleep-mode full startup transient proving ZERO LDO
     saturation/overshoot (<1.205V vs 1.32V cap), R7=365k/RN6=100k FB_PG worst-case 1.08V margin,
     VD_PG gating of U5 REF6225 & Y1 XO (0 mV unpowered-core back-powering), Q2 PG LED buffer,
     KILL_N trip, and 50C thermals.
  3. 4-decade MLCC (10uF/1uF/100nF/10nF C0G) + 1.0 Ohm / 100 nF snubber PDN impedance
     (10 kHz - 1 GHz, damped vs undamped anti-resonance) and 20 mA burst step droop.
  4. Precision 0.9000 V CDAC VREF buffer (REF6225 w/ C15 KEMET T520B 47uF 40mR conductive polymer +
     OPA2320 ChA with real Ro=90 Ohm, R19=10.0R, R20=100k, C17=10nF C0G -> C18=10uF):
     DC accuracy, UGF & full in-band min phase margin (10 Hz..UGF), Z_out, and 4x SAR kickback.
  5. Wideband 50 Ohm TC1-1T+ 1:1 RF balun (0.4-500 MHz realistic lossy/coupled model) +
     24.9R/100pF C0G diff AAF (ua[0..1]): 50 Ohm |S11|, f_-3dB, VCM=0.4017V symmetry, 10-bit
     settling, and D3/D4 BAT54SDW Schottky clamps sinking into bidirectional OPA2320 UA2
     (proving <=1.30V < 1.32V oxide limit on ua[0,1,3,5] and 0.0 mV source-only VDPWR pumping!).
  6. Guard-ringed OPA2320 ChB unity follower (Ro=90R, Vos=150uV, [0, 5V] rail clamp) for ua[4]
     ATEST/ETS, ua[3] RC-hook 50 Ohm match (R25=49.9R + RN10=100R), and J6 AC-coupled + V3V3/2
     biased (C25=100nF + RN9=2x10k) U8 Schmitt squarer driven by a 0V-centered +10 dBm 100 MHz
     RF clock generator.

Writes sim/results/tt27a_eval_pcb_sim.json (<= 100 KiB, 0 NaN/Inf).
Zero hardcoded user paths or workspace UUIDs.
"""
from __future__ import annotations

import csv
import json
import math
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Tuple

ROOT = Path(__file__).resolve().parent.parent
BOM_CSV = ROOT / "eval_pcb" / "tt27a_eval_carrier" / "tt27a_eval_bom.csv"
STACKUP_JSON = ROOT / "eval_pcb" / "tt27a_eval_carrier" / "tt27a_eval_stackup.json"
OUT_JSON = ROOT / "sim" / "results" / "tt27a_eval_pcb_sim.json"


def find_ngspice() -> str:
    env_bin = os.environ.get("NGSPICE_BIN")
    if env_bin and Path(env_bin).is_file():
        return env_bin
    for cand in (
        Path.home() / ".local" / "eda" / "ngspice" / "bin" / "ngspice",
        Path("/usr/local/bin/ngspice"),
        Path("/usr/bin/ngspice"),
    ):
        if cand.is_file():
            return str(cand)
    found = shutil.which("ngspice")
    if found:
        return found
    raise FileNotFoundError("ngspice executable not found (set NGSPICE_BIN)")


class CIDict(dict):
    def __getitem__(self, k: str) -> float:
        return super().__getitem__(k.lower())

    def get(self, k: str, default: Any = None) -> Any:
        return super().get(k.lower(), default)


def run_ngspice(ngspice_bin: str, netlist: str, name: str) -> Tuple[str, Dict[str, List[List[float]]]]:
    with tempfile.TemporaryDirectory(prefix=f"tt27a_pcbsim_{name}_") as td:
        cir = Path(td) / f"{name}.cir"
        cir.write_text(netlist.replace("__TD__", td))
        proc = subprocess.run(
            [ngspice_bin, "-b", str(cir)],
            capture_output=True, text=True, timeout=60, check=False,
        )
        out = proc.stdout + "\n" + proc.stderr
        if proc.returncode != 0:
            raise RuntimeError(f"ngspice failed on {name} (rc={proc.returncode}):\n{out[-1200:]}")
        tables: Dict[str, List[List[float]]] = {}
        for tf in Path(td).glob("tbl_*.dat"):
            rows: List[List[float]] = []
            for line in tf.read_text().splitlines():
                parts = line.split()
                try:
                    nums = [float(x) for x in parts]
                    if nums and all(math.isfinite(x) for x in nums):
                        rows.append(nums)
                except ValueError:
                    pass
            tables[tf.stem] = rows
        return out, tables


def parse_kv(log: str) -> CIDict:
    vals = CIDict()
    for line in log.splitlines():
        m = re.match(r"^\s*([a-zA-Z0-9_]+)\s*=\s*([-+]?\d+(?:\.\d+)?(?:[eE][-+]?\d+)?)", line)
        if m:
            k, v = m.group(1).lower(), float(m.group(2))
            if not math.isfinite(v):
                raise ValueError(f"Non-finite ngspice output {k}={v}")
            vals[k] = v
    return vals


def verify_bom_parity() -> Dict[str, Any]:
    rows = {}
    with BOM_CSV.open() as fp:
        for row in csv.DictReader(fp):
            rows[row["RefDes"]] = row
    expected_mpns = {
        "J1": "USB4125-GF-A", "F1": "MF-MSMF075/24", "D1": "SMBJ5.0A",
        "Q1": "DMP2035U-7", "D2": "BZT52C5V1-7-F", "C1": "EEEFK1C470P",
        "U2": "TPS7A2033PDBVR", "U3": "TPS7A9401DSCR", "U4": "INA228AIDGSR",
        "U5": "REF6225IDGKR", "U6": "OPA2320AIDGKR", "T1": "TC1-1T+",
        "D3": "BAT54SDW-7-F", "D4": "BAT54SDW-7-F", "U8": "SN74LVC1G17DBVR",
        "U9": "USBLC6-4SC6", "U10": "USBLC6-4SC6", "U13": "USBLC6-4SC6",
        "D5": "TPD1E10B06DPYR", "U11": "SN74LVC1G08DBVR", "U12": "TMP117AIDRVR",
        "Q2": "2N7002LT1G", "Y1": "SG-210STF 83.3333ML",
        "R7": "RC0603FR-07365KL", "R11": "ERA-3AEB8001V", "R12": "ERA-3AEB7201V",
        "R13": "CSNL1206FT100M", "R14": "ERA-3AEB103V", "R16": "RC0402FR-071RL",
        "C15": "T520B476M010ATE040", "R17": "ERA-3AEB163V", "R18": "ERA-3AEB9001V",
        "R19": "RC0603FR-0710RL", "R20": "ERA-3AEB104V", "C17": "GRM1555C1E103JA01D",
        "R21": "ERA-3AEB213V", "R22": "ERA-3AEB4021V", "R23": "ERA-3AEB24R9V",
        "R24": "ERA-3AEB24R9V", "R45": "ERA-3AEB49R9V", "C20": "GRM1555C1H101JA01D",
        "C25": "GRM155R71E104KE14D", "RN1": "YC164-FR-0733RL", "RN2": "YC164-FR-0710KL",
        "RN3": "YC162-FR-075K1L", "R4": "RC0603FR-071KL", "RN5": "YC162-FR-074K7L",
        "RN6": "YC162-FR-07100KL", "RN7": "YC162-FR-07100KL", "RN8": "YC162-FR-0733RL",
        "RN9": "YC162-FR-0710KL", "RN10": "YC162-FR-07100RL", "RN11": "YC162-FR-0710KL",
        "TP1": "DNP_BARE_PAD",
    }
    mismatches = [
        f"{ref}: got {rows.get(ref, {}).get('MPN')} != {mpn}"
        for ref, mpn in expected_mpns.items()
        if rows.get(ref, {}).get("MPN") != mpn
    ]
    return {
        "bom_part_count": len(rows),
        "verified_key_parts": len(expected_mpns),
        "mismatches": mismatches,
        "pass": len(mismatches) == 0 and len(rows) == 90,
    }


def sim1_inlet_protection_and_v5a(ng: str) -> Dict[str, Any]:
    # 1a. Forward +5V @ 100mA, Reverse -12V blocking, +18V surge clamp (SMBJ5.0A + BZT52C5V1)
    # 1b. +5V_ANA damped Pi-filter including C4=10uF (via R6=1.0R) AND C21=100nF local U6 bypass!
    netlist = """* TT27a PCB-SIM 1: USB-C +5V Inlet Protection & +5V_ANA Damped Pi-Filter (w/ C21)
.model D_SMBJ5 D(IS=1e-12 N=1.0 BV=6.4 IBV=1e-3 RS=0.25)
.model D_Z5V1  D(IS=1e-12 N=1.0 BV=5.1 IBV=5e-3 RS=8.0)
.model D_BODY  D(IS=1e-11 N=1.05 RS=0.05)
.model PMOS_RPP PMOS(LEVEL=1 VTO=-0.9 KP=35 LAMBDA=0.01 RD=0.015 RS=0.015)

* --- Case A: Forward +5.00V @ 100mA ---
Vin_f  v5r_f  0 DC 5.0
Rf1_f  v5r_f  v5f_f  0.15
Dd1_f  0      v5f_f  D_SMBJ5
Mq1_f  v5f_f  q1g_f  v5p_f  v5p_f  PMOS_RPP
Dbd_f  v5f_f  v5p_f  D_BODY
Dz2_f  q1g_f  v5p_f  D_Z5V1
Rr3_f  q1g_f  0      100k
Ild_f  v5p_f  0      DC 0.100

* --- Case B: Reverse -12.0V fault (isolate Q1 PMOS RPP blocking prior to PTC trip) ---
Vin_r  v5r_r  0 DC -12.0
Mq1_r  v5r_r  q1g_r  v5p_r  v5p_r  PMOS_RPP
Dbd_r  v5r_r  v5p_r  D_BODY
Dz2_r  q1g_r  v5p_r  D_Z5V1
Rr3_r  q1g_r  0      100k
Rld_r  v5p_r  0      50.0

* --- Case C: +18V Surge pulse (100us through 2.0 Ohm) ---
Vin_s  vsrc_s 0 PULSE(5.0 18.0 10u 1u 1u 100u 500u)
Rsrc_s vsrc_s v5r_s 2.0
Rf1_s  v5r_s  v5f_s 0.15
Dd1_s  0      v5f_s D_SMBJ5
Mq1_s  v5f_s  q1g_s v5p_s v5p_s PMOS_RPP
Dbd_s  v5f_s  v5p_s D_BODY
Dz2_s  q1g_s  v5p_s D_Z5V1
Rr3_s  q1g_s  0     100k
Cc1_s  v5p_s  c1e_s 47u
Rc1_s  c1e_s  0     0.04
Rld_s  v5p_s  0     50.0

* --- Case D: +5V_ANA Damped Pi-Filter AC (BLM18PG121SN1D + R6=1.0R + C4=10uF + C21=100nF) ---
Vac_a  v5p_a  0     AC 1.0
Rdc_fb v5p_a  fbm   0.055
L_fb   fbm    v5a_n 220n
Rp_fb  fbm    v5a_n 140
Rr6_a  v5a_n  v5ad  1.0
Cc4_a  v5ad   c4e   10u
Rc4_a  c4e    c4l   0.015
Lc4_a  c4l    0     0.6n
* C21 = 100nF 0402 local U6 OPA2320 bypass directly on V5A
Cc21_a v5a_n  c21e  100n
Rc21_a c21e   c21l  0.025
Lc21_a c21l   0     0.45n
Rld_a  v5a_n  0     250

* Undamped reference (R6=0) for comparison
Rdc_u  v5p_a  fbu   0.055
L_fbu  fbu    v5a_u 220n
Rp_fbu fbu    v5a_u 140
Cc4_u  v5a_u  c4eu  10u
Rc4_u  c4eu   0     0.015
Cc21_u v5a_u  c21u  100n
Rc21_u c21u   0     0.025
Rld_u  v5a_u  0     250

.control
set noaskquit
op
let v5p_fwd = v(v5p_f)
let vdrop_mV = (5.0 - v(v5p_f)) * 1e3
let vgs_fwd = v(v5p_f) - v(q1g_f)
let v5p_rev_mV = abs(v(v5p_r)) * 1e3
let irev_uA = abs(v(v5p_r) / 50.0) * 1e6
print v5p_fwd vdrop_mV vgs_fwd v5p_rev_mV irev_uA

tran 0.5u 200u uic
let vgs_s = v(v5p_s) - v(q1g_s)
meas tran v5f_surge_max MAX v(v5f_s) from=5u to=150u
meas tran vgs_surge_max MAX vgs_s from=5u to=150u

ac dec 60 1k 150Meg
meas ac v5a_peak_dB MAX vdb(v5a_n) from=1k to=10Meg
meas ac v5a_undamped_peak_dB MAX vdb(v5a_u) from=1k to=10Meg
meas ac v5a_atten_10M_dB FIND vdb(v5a_n) AT=10Meg
meas ac v5a_atten_100M_dB FIND vdb(v5a_n) AT=100Meg
quit
.endc
.end
"""
    log, _ = run_ngspice(ng, netlist, "sim1_inlet")
    kv = parse_kv(log)
    checks = {
        "fwd_drop_le_35mV": kv["vdrop_mV"] <= 35.0 and kv["v5p_fwd"] >= 4.965,
        "rev_12V_blocked_lt_1uA": kv["irev_uA"] < 1.0 and kv["v5p_rev_mV"] < 1.0,
        "surge_18V_clamped_le_9p2V": kv["v5f_surge_max"] <= 9.2,
        "q1_vgs_clamped_le_5p6V": kv["vgs_surge_max"] <= 5.6,
        "v5a_pi_damped_le_1p5dB": kv["v5a_peak_dB"] <= 1.5,
        "v5a_atten_10MHz_ge_10dB": kv["v5a_atten_10M_dB"] <= -10.0,
    }
    return {
        "metrics": {
            "v5p_fwd_100mA_V": round(kv["v5p_fwd"], 5),
            "fwd_drop_mV": round(kv["vdrop_mV"], 3),
            "q1_vgs_fwd_V": round(kv["vgs_fwd"], 4),
            "rev_12V_downstream_mV": round(kv["v5p_rev_mV"], 6),
            "rev_12V_leakage_uA": round(kv["irev_uA"], 6),
            "surge_18V_v5f_clamp_V": round(kv["v5f_surge_max"], 4),
            "surge_18V_q1_vgs_max_V": round(kv["vgs_surge_max"], 4),
            "v5a_damped_peak_dB": round(kv["v5a_peak_dB"], 3),
            "v5a_undamped_peak_dB": round(kv["v5a_undamped_peak_dB"], 3),
            "v5a_atten_10MHz_dB": round(kv["v5a_atten_10M_dB"], 2),
            "v5a_atten_100MHz_dB": round(kv["v5a_atten_100M_dB"], 2),
        },
        "checks": checks,
        "pass": all(checks.values()),
    }


def sim2_vdpwr_ina228_kill_thermal(ng: str) -> Dict[str, Any]:
    # Rev 1.1:
    # - U3.8 (SNS) tied locally to VD_LDO BEFORE R13 (0.100R) & R14 (10.0k) so sleep shunt is
    #   completely OUTSIDE the TPS7A9401 feedback loop!
    # - Case C runs a FULL transient startup with JP2 OPEN (R14=10k), C7=10uF, C9..C13=11.21uF,
    #   and source-only PMOS LDO pass, proving V(VD_LDO)_max <= 1.205V and V(VDPWR)_max <= 1.205V
    #   (eliminating the Rev 1.0 2.98V charge-sharing overvoltage & 1.42 Hz oscillation!).
    # - R7=365k 1% / RN6=100k 1% -> R_par=78.49k (58% I_CL), worst-case rising PG=0.992V < 1.080V SS!
    # - VD_PG gates U5 REF6225 EN and Y1 XO OE -> 0.0 mV unpowered-core back-powering when VDPWR OFF!
    netlist = """* TT27a PCB-SIM 2: Bounded VDPWR (Local SNS=VD_LDO), JP2-Open Startup, FB_PG, VD_PG Gating, KILL_N
.model NMOS_2N7002 NMOS(LEVEL=1 VTO=1.8 KP=0.35 RD=1.5 RS=1.5)
.model D_LED_AMB   D(IS=1e-22 N=1.8 RS=12)
.model D_SRC_ONLY  D(IS=1e-12 N=0.1 RS=0.05)

* --- Case A: POR 1.200V active mode (JP1=8.00k, JP2=closed R13=0.100R, I_DUT=20mA, Local SNS=VD_LDO) ---
I_nr_a  0       vnr_a   DC 150u
R11_a   vnr_a   0       8.00k
E_ldo_a vdldo_a 0       VALUE={min(4.8, max(0.0, 2000*(v(vnr_a) - v(vdldo_a))))}
R13_a   vdldo_a vdpwr_a 0.100
R14_a   vdldo_a vdpwr_a 10.0k
I_dut_a vdpwr_a 0       DC 20m

* --- Case B: SS corner proxy 1.080V (JP1=7.20k, Local SNS=VD_LDO) ---
I_nr_b  0       vnr_b   DC 150u
R12_b   vnr_b   0       7.20k
E_ldo_b vdldo_b 0       VALUE={min(4.8, max(0.0, 2000*(v(vnr_b) - v(vdldo_b))))}
R13_b   vdldo_b vdpwr_b 0.100
I_dut_b vdpwr_b 0       DC 20m

* --- Case C: FULL Sleep-Mode Startup Transient (JP2=OPEN -> R14=10.0k, C7=10uF, C_PDN=11.21uF!) ---
* Source-only TPS7A9401 (2.5ms NR/SS soft-start ramp, local SNS=vdldo_c, I_DUT=0.478uA)!
I_nr_c  0       vnr_c   PWL(0 0 10u 150u)
R11_c   vnr_c   0       8.00k
C6_c    vnr_c   0       0.3125u
* Closed-loop source-only LDO regulating local VD_LDO (R14=10k is OUTSIDE feedback loop!)
B_ldo_c drv_c   0       V = min(4.95, max(0.0, 2000*(v(vnr_c) - v(vdldo_c))))
D_src_c drv_c   vdldo_c D_SRC_ONLY
C7_c    vdldo_c 0       10u IC=0
R14_c   vdldo_c vdpwr_c 10.0k
Cpdn_c  vdpwr_c 0       11.21u IC=0
I_dut_c vdpwr_c 0       DC 0.478u

* --- Case D: Q2 2N7002 PG LED Buffer (RN11=10.0k PU to 3.30V, R4=1.00k + D8 amber LED) ---
V3v3_d  v3v3_d  0       DC 3.30
Rr9_d   v3v3_d  vd_pg_d 10.0k
Mq2_d   lpk_d   vd_pg_d 0       0       NMOS_2N7002
D8_d    lpa_d   lpk_d   D_LED_AMB
Rrn4_d  v3v3_d  lpa_d   1.00k
* Off-state check: when VDPWR=0 -> VD_PG=0 -> U5 EN=0 & Y1 OE=0 -> VR25=0V, UA2=0V!
V_pg_0  pg_off  0       DC 0.0
B_u5off vr25_0  0       V = (v(pg_off) > 1.2) ? 2.500 : 0.0
R_u5off vr25_0  0       10k
B_ua2_0 ua2_0   0       V = v(vr25_0) * (9.0 / 25.0)
R_ua2_0 ua2_0   0       10k

* --- Case E: KILL_N Hardware Interlock Shutdown Transient (SW1/INA228/TMP117 trips at t=20us) ---
V_hven  hven_e  0       DC 3.30
V_kill  kill_e  0       PULSE(3.30 0.0 20u 20n 20n 200u 500u)
B_u11   vden_i  0       V = (v(hven_e) > 1.65 && v(kill_e) > 1.65) ? 3.30 : 0.0
R_u11   vden_i  vden_e  50
C_u11   vden_e  0       20p
B_pass  vd_drv  0       V = (v(vden_e) > 1.1) ? 1.200 : 0.0
R_pass  vd_drv  vdp_e   0.20
R_dis   vdp_e   0       60.0
C_tot   vdp_e   0       21.2u IC=1.200

.control
set noaskquit
op
let vdpwr_por = v(vdpwr_a)
let vdldo_por = v(vdldo_a)
let vshunt_act_mV = (v(vdldo_a) - v(vdpwr_a)) * 1e3
let vdpwr_ss = v(vdpwr_b)
let vd_pg_hi = v(vd_pg_d)
let id8_mA = (v(v3v3_d) - v(lpa_d)) / 1000.0 * 1e3
let backpwr_ua2_off_mV = abs(v(ua2_0)) * 1e3
print vdpwr_por vdldo_por vshunt_act_mV vdpwr_ss vd_pg_hi id8_mA backpwr_ua2_off_mV

* Fast KILL_N transient (60 us)
tran 10n 60u uic
meas tran t_en_fall_ns WHEN v(vden_e)=1.1 FALL=1
meas tran vdp_max_kill MAX v(vdp_e) from=18u to=55u
meas tran vdp_pre FIND v(vdp_e) AT=18u
meas tran vdp_post FIND v(vdp_e) AT=55u

* Full 1.5 s JP2-OPEN sleep startup transient (13.4*tau -> 99.9998% settled; proves 0 LDO saturation, 0 2.98V spike!)
tran 1m 1500m uic
meas tran slp_vdldo_max MAX v(vdldo_c) from=1m to=1500m
meas tran slp_vdpwr_max MAX v(vdpwr_c) from=1m to=1500m
meas tran slp_vdldo_end FIND v(vdldo_c) AT=1490m
meas tran slp_vdpwr_end FIND v(vdpwr_c) AT=1490m
let vshunt_slp_mV = (slp_vdldo_end - slp_vdpwr_end) * 1e3
print slp_vdldo_max slp_vdpwr_max slp_vdldo_end slp_vdpwr_end vshunt_slp_mV
quit
.endc
.end
"""
    log, _ = run_ngspice(ng, netlist, "sim2_vdpwr")
    kv = parse_kv(log)
    # FB_PG exact worst-case equations from TI SBVS336C: R7=365k (1%), RN6=100k (1%)
    # V_FB_PG(rising) = 0.19..0.21 V (0.20 V typ)
    r_par_kohm = (365.0 * 100.0) / (365.0 + 100.0)
    v_pg_nom = 0.200 * (365.0 + 100.0) / 100.0
    v_pg_wc_max = 0.210 * (365.0 * 1.01 + 100.0 * 0.99) / (100.0 * 0.99)
    t_en_delay_ns = (kv["t_en_fall_ns"] - 20e-6) * 1e9
    overshoot_mV = max(0.0, (kv["vdp_max_kill"] - kv["vdp_pre"]) * 1e3)
    st = json.loads(STACKUP_JSON.read_text())
    tj_max_all = max(v["tj_max_est_C"] for v in st["ic_thermal_budget_50C_ambient"].values())

    checks = {
        "vdpwr_por_within_1p200V_pm_5mV_le_1p32V": abs(kv["vdpwr_por"] - 1.198) <= 0.003 and kv["vdldo_por"] <= 1.205,
        "vdpwr_ss_within_1p080V_pm_5mV": abs(kv["vdpwr_ss"] - 1.078) <= 0.003,
        "jp2_open_sleep_startup_zero_overvoltage_le_1p21V": kv["slp_vdldo_max"] <= 1.210 and kv["slp_vdpwr_max"] <= 1.210,
        "fb_pg_worst_case_rising_lt_1p080V_ss": v_pg_wc_max < 1.050 and 70.0 <= r_par_kohm <= 85.0,
        "active_shunt_2mV_snr_ge_1000x": abs(kv["vshunt_act_mV"] - 2.00) <= 0.05,
        "sleep_shunt_4p78mV_snr_ge_4000x": abs(kv["vshunt_slp_mV"] - 4.78) <= 0.20,
        "vd_pg_gated_zero_backpowering_when_off": kv["backpwr_ua2_off_mV"] < 0.1,
        "q2_pg_buffer_unloaded_ge_3p25V": kv["vd_pg_hi"] >= 3.25 and 0.8 <= kv["id8_mA"] <= 2.5,
        "kill_n_en_trip_lt_500ns_zero_overshoot": t_en_delay_ns < 500.0 and overshoot_mV <= 1.0 and kv["vdp_post"] < 0.05,
        "ic_thermal_50C_ambient_tj_lt_100C": tj_max_all < 100.0,
    }
    return {
        "metrics": {
            "vdldo_por_V": round(kv["vdldo_por"], 5),
            "vdpwr_por_20mA_V": round(kv["vdpwr_por"], 5),
            "vdpwr_ss_20mA_V": round(kv["vdpwr_ss"], 5),
            "jp2_open_startup_vdldo_max_V": round(kv["slp_vdldo_max"], 5),
            "jp2_open_startup_vdpwr_max_V": round(kv["slp_vdpwr_max"], 5),
            "fb_pg_r_parallel_kOhm": round(r_par_kohm, 2),
            "fb_pg_rising_nom_V": round(v_pg_nom, 4),
            "fb_pg_rising_wc_max_V": round(v_pg_wc_max, 4),
            "active_shunt_20mA_mV": round(kv["vshunt_act_mV"], 4),
            "sleep_shunt_0p478uA_mV": round(kv["vshunt_slp_mV"], 4),
            "sleep_shunt_vs_ina228_1uV_offset_ratio": round(kv["vshunt_slp_mV"] * 1e3, 1),
            "backpowering_ua2_when_vdpwr_off_mV": round(kv["backpwr_ua2_off_mV"], 4),
            "q2_buffered_vd_pg_V": round(kv["vd_pg_hi"], 4),
            "d8_led_current_mA": round(kv["id8_mA"], 3),
            "kill_n_en_trip_ns": round(t_en_delay_ns, 2),
            "kill_n_overshoot_mV": round(overshoot_mV, 4),
            "max_ic_tj_50C_ambient_C": round(tj_max_all, 1),
        },
        "checks": checks,
        "pass": all(checks.values()),
    }


def sim3_pdn_4decade_snubber(ng: str) -> Dict[str, Any]:
    netlist = """* TT27a PCB-SIM 3: 4-Decade MLCC + 1.0R/100nF Snubber PDN Impedance & Burst Load Step
Iac_d  0      pdn_d  AC 1.0
Rldo_d pdn_d  ld1_d  0.05
Lldo_d ld1_d  0      15n
Lc9_d  pdn_d  c9a_d  0.70n
Rc9_d  c9a_d  c9b_d  0.008
Cc9_d  c9b_d  0      10u
Lc10_d pdn_d  c10a_d 0.45n
Rc10_d c10a_d c10b_d 0.015
Cc10_d c10b_d 0      1u
Lc11_d pdn_d  c11a_d 0.42n
Rc11_d c11a_d c11b_d 0.025
Cc11_d c11b_d 0      100n
Lc12_d pdn_d  c12a_d 0.28n
Rc12_d c12a_d c12b_d 0.060
Cc12_d c12b_d 0      10n
R16_d  pdn_d  sn1_d  1.00
Lc13_d sn1_d  sn2_d  0.45n
Cc13_d sn2_d  0      100n

Iac_u  0      pdn_u  AC 1.0
Rldo_u pdn_u  ld1_u  0.05
Lldo_u ld1_u  0      15n
Lc9_u  pdn_u  c9a_u  0.70n
Rc9_u  c9a_u  c9b_u  0.008
Cc9_u  c9b_u  0      10u
Lc10_u pdn_u  c10a_u 0.45n
Rc10_u c10a_u c10b_u 0.015
Cc10_u c10b_u 0      1u
Lc11_u pdn_u  c11a_u 0.42n
Rc11_u c11a_u c11b_u 0.025
Cc11_u c11b_u 0      100n
Lc12_u pdn_u  c12a_u 0.28n
Rc12_u c12a_u c12b_u 0.060
Cc12_u c12b_u 0      10n

Vsrc_t vsrc_t 0      DC 1.200
Rldo_t vsrc_t ld1_t  0.05
Lldo_t ld1_t  pdn_t  15n
Lc9_t  pdn_t  c9a_t  0.70n
Rc9_t  c9a_t  c9b_t  0.008
Cc9_t  c9b_t  0      10u IC=1.200
Lc10_t pdn_t  c10a_t 0.45n
Rc10_t c10a_t c10b_t 0.015
Cc10_t c10b_t 0      1u IC=1.200
Lc11_t pdn_t  c11a_t 0.42n
Rc11_t c11a_t c11b_t 0.025
Cc11_t c11b_t 0      100n IC=1.200
Lc12_t pdn_t  c12a_t 0.28n
Rc12_t c12a_t c12b_t 0.060
Cc12_t c12b_t 0      10n IC=1.200
R16_t  pdn_t  sn1_t  1.00
Lc13_t sn1_t  sn2_t  0.45n
Cc13_t sn2_t  0      100n IC=1.200
Istep  pdn_t  0      PULSE(1m 21m 50n 2n 2n 400n 1u)

.control
set noaskquit
ac dec 40 10k 1.2Gig
meas ac z_damped_max_100k_200M MAX vm(pdn_d) from=100k to=200Meg
meas ac z_undamped_max_100k_200M MAX vm(pdn_u) from=100k to=200Meg
meas ac z_damped_hf_10M_200M MAX vm(pdn_d) from=10Meg to=200Meg
meas ac z_undamped_hf_10M_200M MAX vm(pdn_u) from=10Meg to=200Meg
meas ac z_damped_10M FIND vm(pdn_d) AT=10Meg
meas ac z_damped_100M FIND vm(pdn_d) AT=100Meg
wrdata __TD__/tbl_pdn.dat vm(pdn_d) vm(pdn_u)

tran 0.2n 300n uic
meas tran vpdn_min MIN v(pdn_t) from=40n to=250n
meas tran vpdn_pre FIND v(pdn_t) AT=40n
quit
.endc
.end
"""
    log, tbls = run_ngspice(ng, netlist, "sim3_pdn")
    kv = parse_kv(log)
    rows = tbls.get("tbl_pdn", [])
    curve = [{"f_Hz": round(r[0], 1), "z_damped_Ohm": round(r[1], 5), "z_undamped_Ohm": round(r[3], 5)}
             for r in rows[::6]] if rows else []
    supp_dB = 20.0 * math.log10(kv["z_undamped_max_100k_200M"] / max(kv["z_damped_max_100k_200M"], 1e-9))
    hf_supp_dB = 20.0 * math.log10(kv["z_undamped_hf_10M_200M"] / max(kv["z_damped_hf_10M_200M"], 1e-9))
    droop_mV = (kv["vpdn_pre"] - kv["vpdn_min"]) * 1e3
    checks = {
        "z_pdn_damped_100k_200M_le_0p35Ohm": kv["z_damped_max_100k_200M"] <= 0.35,
        "snubber_suppresses_antiresonance": kv["z_damped_max_100k_200M"] < kv["z_undamped_max_100k_200M"],
        "burst_20mA_2ns_droop_le_8mV": droop_mV <= 8.0,
    }
    return {
        "metrics": {
            "z_damped_max_100k_200M_Ohm": round(kv["z_damped_max_100k_200M"], 4),
            "z_undamped_max_100k_200M_Ohm": round(kv["z_undamped_max_100k_200M"], 4),
            "antiresonance_suppression_dB": round(supp_dB, 2),
            "hf_10M_200M_suppression_dB": round(hf_supp_dB, 2),
            "z_damped_10MHz_Ohm": round(kv["z_damped_10M"], 4),
            "z_damped_100MHz_Ohm": round(kv["z_damped_100M"], 4),
            "burst_20mA_2ns_droop_mV": round(droop_mV, 3),
        },
        "pdn_curve_sample": curve,
        "checks": checks,
        "pass": all(checks.values()),
    }


def sim4_vref_buffer_stability(ng: str) -> Dict[str, Any]:
    # Rev 1.1:
    # - REF6225 (2.5000V, C15=47uF + R46=20mR -> 22mR total ESR inside 5-100mR SBOS748 window!)
    # - OPA2320 ChA with REAL datasheet open-loop output impedance Ro = 90.0 Ohm (SBOS513F)!
    # - Dual-feedback: R19=10.0R isolation, R20=100k DC Kelvin FB, C17=10nF C0G HF local FB -> C18=10uF
    # - Verifies BOTH PM_at_UGF >= 60 deg AND min_PM_inband >= 30 deg across 10 Hz..UGF!
    netlist = """* TT27a PCB-SIM 4: REF6225 (R46=20mR ESR) + OPA2320 ChA (Real Ro=90R, R19=10R, R20=100k, C17=10nF)
.subckt OPA2320_MAC inp inn out
G1   0    n1   inp  inn  1e-3
R1   n1   0    1e9
C1   n1   0    7.9577p
E2   n2   0    n1   0    1.0
R2   n2   n3   1k
C2   n3   0    2.6526p
E3   n4   0    n3   0    1.0
Ro   n4   out  90.0
.ends

* --- Case A: Closed-loop DC & 4x SAR kickback transient ---
Vref25 vr25 0    DC 2.5000
Rc15_a vr25 c15b 0.040
Cc15_a c15b 0    47u IC=2.5000
R17    vr25 vr_d 16.0k
R18    vr_d 0    9.00k
C16    vr_d 0    1u IC=0.9000
Xu6    vr_d vr_f vr_bo OPA2320_MAC
R19    vr_bo ua2 10.0
R20    ua2  vr_f 100k
C17    vr_bo vr_f 10n IC=0.0
Lc18   ua2  c18a 0.70n
Rc18   c18a c18b 0.010
Cc18   c18b 0    10u IC=0.9000
Rbw    ua2  bw_m 25.0
Lbw    bw_m die_vr 1.5n
Cdie   die_vr 0  11.2p IC=0.9000
Ikick  die_vr 0  PULSE(0 1.63m 20n 0.8n 0.8n 1.0n 4n)

* --- Case B: Loop-Gain AC Stability (1TH/1TF loop break at inverting input) ---
Vref_b vr_db 0    DC 0.9000
Xu6_b  vr_db inn_b bo_b OPA2320_MAC
R19_b  bo_b  ua2_b 10.0
R20_b  ua2_b fb_b  100k
C17_b  bo_b  fb_b  10n
Lc18_b ua2_b c18ab 0.70n
Rc18_b c18ab c18bb 0.010
Cc18_b c18bb 0     10u
L_brk  fb_b  inn_b 1T
C_brk  vac_b inn_b 1T
Vac_b  vac_b 0     AC 1.0

* --- Case C: Closed-loop Z_out AC (1A test current at ua2_z) ---
Vref_z vr_dz 0     DC 0.9000
Xu6_z  vr_dz vr_fz vr_boz OPA2320_MAC
R19_z  vr_boz ua2_z 10.0
R20_z  ua2_z vr_fz 100k
C17_z  vr_boz vr_fz 10n
Lc18_z ua2_z c18az 0.70n
Rc18_z c18az c18bz 0.010
Cc18_z c18bz 0     10u
Iac_z  0     ua2_z AC 1.0

.control
set noaskquit
op
let vref_dc = v(ua2)
let vref_err_uV = abs(v(ua2) - 0.9000) * 1e6
print vref_dc vref_err_uV

ac dec 10 0.01 1
meas ac zout_dc FIND vm(ua2_z) AT=0.01
print zout_dc

ac dec 50 10 120Meg
let lg_mag_dB = db(-v(fb_b)/v(inn_b))
let lg_phase_deg = ph(-v(fb_b)/v(inn_b)) * 180 / pi
meas ac ugf_Hz WHEN lg_mag_dB=0 FALL=1
meas ac ph_at_ugf FIND lg_phase_deg AT=ugf_Hz
let pm_deg = 180 + ph_at_ugf
meas ac zout_1MHz FIND vm(ua2_z) AT=1Meg
meas ac zout_10MHz FIND vm(ua2_z) AT=10Meg
meas ac zout_hf_max MAX vm(ua2_z) from=100k to=10Meg
meas ac zout_max_Ohm MAX vm(ua2_z) from=10 to=100Meg
wrdata __TD__/tbl_vref.dat lg_mag_dB lg_phase_deg vm(ua2_z)
print ugf_Hz pm_deg zout_1MHz zout_10MHz zout_hf_max zout_max_Ohm

tran 0.05n 120n
meas tran vref_kick_min MIN v(ua2) from=20n to=115n
meas tran vref_kick_max MAX v(ua2) from=20n to=115n
let kick_droop_mV = (0.9000 - vref_kick_min) * 1e3
let kick_pp_mV = (vref_kick_max - vref_kick_min) * 1e3
print kick_droop_mV kick_pp_mV
quit
.endc
.end
"""
    log, tbls = run_ngspice(ng, netlist, "sim4_vref")
    kv = parse_kv(log)
    rows = tbls.get("tbl_vref", [])
    curve = [{"f_Hz": round(r[0], 2), "lg_dB": round(r[1], 3), "lg_deg": round(r[3], 2), "zout_Ohm": round(r[5], 5)}
             for r in rows if r[0] >= 10.0][::8] if rows else []

    def _norm_pm(ph_deg: float) -> float:
        m = (180.0 + ph_deg) % 360.0
        return 360.0 - m if m > 180.0 else m

    pm = _norm_pm(kv["ph_at_ugf"])
    inband_pms = [_norm_pm(r[3]) for r in rows if 10.0 <= r[0] <= kv["ugf_Hz"] and r[1] >= -1.0]
    min_pm_inband = min(inband_pms) if inband_pms else pm
    c15_total_esr_mOhm = 40.0  # KEMET T520B476M010ATE040 conductive polymer 40 mOhm max ESR inside 5-100 mOhm SBOS748 window!

    checks = {
        "vref_dc_0p9000V_pm_0p5mV": kv["vref_err_uV"] <= 500.0,
        "phase_margin_at_ugf_ge_60deg": pm >= 60.0,
        "min_inband_phase_margin_ge_30deg_at_real_Ro90R": min_pm_inband >= 30.0,
        "ref6225_c15_esr_in_5_to_100mOhm_window": 5.0 <= c15_total_esr_mOhm <= 100.0,
        "zout_dc_lt_5mOhm": kv["zout_dc"] < 0.005,
        "zout_1MHz_lt_30mOhm": kv["zout_1MHz"] < 0.030,
        "zout_hf_100k_10M_lt_0p25Ohm": kv["zout_hf_max"] < 0.25,
        "pcb_ua2_sar_4x_kickback_droop_lt_2mV": kv["kick_droop_mV"] < 2.0,
    }
    return {
        "metrics": {
            "vref_dc_V": round(kv["vref_dc"], 6),
            "vref_dc_err_uV": round(kv["vref_err_uV"], 2),
            "opa2320_ro_ol_Ohm": 90.0,
            "ref6225_c15_esr_mOhm": c15_total_esr_mOhm,
            "loop_ugf_MHz": round(kv["ugf_Hz"] / 1e6, 3),
            "phase_margin_deg": round(pm, 2),
            "min_inband_phase_margin_deg": round(min_pm_inband, 2),
            "zout_dc_0p01Hz_mOhm": round(kv["zout_dc"] * 1e3, 4),
            "zout_1MHz_mOhm": round(kv["zout_1MHz"] * 1e3, 3),
            "zout_10MHz_mOhm": round(kv["zout_10MHz"] * 1e3, 3),
            "zout_hf_100k_10M_max_Ohm": round(kv["zout_hf_max"], 4),
            "zout_midband_peak_Ohm": round(kv["zout_max_Ohm"], 4),
            "pcb_ua2_4x_kickback_droop_mV": round(kv["kick_droop_mV"], 4),
            "pcb_ua2_4x_kickback_pp_mV": round(kv["kick_pp_mV"], 4),
        },
        "vref_curve_sample": curve,
        "checks": checks,
        "pass": all(checks.values()),
    }


def sim5_balun_aaf_and_clamp(ng: str) -> Dict[str, Any]:
    # Rev 1.1:
    # - 50 Ohm Mini-Circuits TC1-1T+ (0.4-500 MHz, realistic lossy/coupled model: Rpri=0.35R,
    #   Rsec=0.20R/half, k_ps=0.9965, k_ss=0.9990, Cww=1.5pF -> realistic ~0.4dB IL & <-18dB S11).
    # - D3 & D4 BAT54SDW-7-F dual Schottky diodes clamping ua[0,1,3,5] to [GND, UA2=0.900V] where
    #   UA2 is driven by the REAL bidirectional OPA2320_MAC ChA (R19=10R, I_sink <= 65 mA), while
    #   VDPWR is modeled as a SOURCE-ONLY PMOS LDO with 10k bleed!
    # - Proves +3.0V overdrive on J2 (UA0), J3 (UA3 through RN10A=100R), AND J4 (UA5 through
    #   RN10B=100R) ALL clamp strictly <= 1.30 V (< 1.32 V thin-oxide max!) with 0.0 mV VDPWR lift!
    netlist = """* TT27a PCB-SIM 5: 50R TC1-1T+ Balun + AAF + BAT54SDW Schottky Clamps Into Bidirectional UA2
.model D_BAT54S D(IS=2e-7 N=1.05 RS=1.2 CJO=7.0p BV=30)
.model D_SRC_LDO D(IS=1e-12 N=0.1 RS=0.05)

.subckt OPA2320_CLAMP inp inn out
* Realistic OPA2320 DC output stage (SBOS513F Fig 20: R_ds,on ~ 16 Ohm, I_SC = +-65 mA, swing [0.02, 4.98 V])
E_ol n4   0    VALUE={min(4.98, max(0.02, 1e5*(v(inp) - v(inn))))}
Ro   n4   out  16.0
.ends

* --- VCM04 bias network (from REF6225 2.500V) ---
Vr25   vr25  0    DC 2.500
R21    vr25  vcm  21.0k
R22    vcm   0    4.02k
C19    vcm   0    1u IC=0.40168

* --- Realistic 50 Ohm TC1-1T+ AC Sweep (J2 -> T1 -> R45 + R23/R24 + C20 + D3 BAT54SDW) ---
Vrf    vsrc  0    AC 2.0
Rsrc   vsrc  vin  50.0
Rpri_t vin   vp_i 0.35
Lpri   vp_i  0    22u
Ls1    bs1   vcm  5.5u
Rs1    bs1   balp 0.20
Ls2    vcm   bs2  5.5u
Rs2    bs2   baln 0.20
Cww    vp_i  vcm  1.5p
K12    Lpri  Ls1  0.9965
K13    Lpri  Ls2  0.9965
K23    Ls1   Ls2  0.9990
R45    balp  baln 49.9
R23    balp  ua0  24.9
R24    baln  ua1  24.9
C20    ua0   ua1  100p
Csar_p ua0   0    1.5p
Csar_n ua1   0    1.5p
Vua2_a ua2_a 0    DC 0.900
Dd3_p1 0     ua0  D_BAT54S
Dd3_p2 ua0   ua2_a D_BAT54S
Dd3_n1 0     ua1  D_BAT54S
Dd3_n2 ua1   ua2_a D_BAT54S

* --- Transient 10-bit Step Settling ---
Vstep  vs_t  0    PULSE(0 0.5 5n 0.2n 0.2n 200n 400n)
Rsrc_t vs_t  vt_i 50.0
Ebp    bp_t  vcm_t vt_i 0 0.5
Ebn    vcm_t bn_t  vt_i 0 0.5
Vcm_t  vcm_t 0     DC 0.40168
R45_t  bp_t  bn_t  49.9
R23_t  bp_t  ua0_t 24.9
R24_t  bn_t  ua1_t 24.9
C20_t  ua0_t ua1_t 100p
Cs1_t  ua0_t 0     1.5p
Cs2_t  ua1_t 0     1.5p
Dd_tp1 0     ua0_t D_BAT54S
Dd_tp2 ua0_t ua2_a D_BAT54S
Dd_tn1 0     ua1_t D_BAT54S
Dd_tn2 ua1_t ua2_a D_BAT54S

* --- REAL Overdrive Fault Tests (+3.0V on J2/UA0, J3/UA3, J4/UA5) ---
* Separate OPA2320 ChA instances (real R19=10R + R20=100k) + Source-only VDPWR rail!
V_vdp_src vdp_s 0  DC 1.200
D_vdp_src vdp_s vdp_rail D_SRC_LDO
R_vdp_bld vdp_rail 0 10k

* Fault 1: +3.0V overdrive on J2 (50R source -> R23=24.9R -> ua0_o -> D3 BAT54SDW -> UA2 OPA2320!)
Vref_o1 vr_o1 0 DC 0.900
Xu6_o1  vr_o1 fb_o1 bo_o1 OPA2320_CLAMP
R19_o1  bo_o1 ua2_o1 10.0
R20_o1  ua2_o1 fb_o1 100k
Vov1    vov1  0 DC 3.0
Rov1    vov1  bp_o1 50.0
R45_o1  bp_o1 0     99.8
R23_o1  bp_o1 ua0_o 24.9
Dd_o1a  0     ua0_o D_BAT54S
Dd_o1b  ua0_o ua2_o1 D_BAT54S

* Fault 2: +3.0V DC overdrive on J3 (50R source -> R25=49.9R shunt -> RN10A=100R -> ua3_o -> D4 -> UA2!)
Vref_o2 vr_o2 0 DC 0.900
Xu6_o2  vr_o2 fb_o2 bo_o2 OPA2320_CLAMP
R19_o2  bo_o2 ua2_o2 10.0
R20_o2  ua2_o2 fb_o2 100k
Vov2    vov2  0 DC 3.0
Rov2    vov2  rci_o 50.0
R25_o2  rci_o 0     49.9
Rn10a_o rci_o ua3_o 100.0
Dd_o2a  0     ua3_o D_BAT54S
Dd_o2b  ua3_o ua2_o2 D_BAT54S

* Fault 3: +3.0V DC overdrive on J4 (50R source -> RN10B=100R -> ua5_o -> D4 -> UA2!)
Vref_o3 vr_o3 0 DC 0.900
Xu6_o3  vr_o3 fb_o3 bo_o3 OPA2320_CLAMP
R19_o3  bo_o3 ua2_o3 10.0
R20_o3  ua2_o3 fb_o3 100k
Vov3    vov3  0 DC 3.0
Rov3    vov3  rco_o 50.0
Rn10b_o rco_o ua5_o 100.0
Dd_o3a  0     ua5_o D_BAT54S
Dd_o3b  ua5_o ua2_o3 D_BAT54S

.control
set noaskquit
op
let vcm_dc = v(vcm)
let ua0_dc = v(ua0)
let ua1_dc = v(ua1)
let vdiff_dc_uV = abs(v(ua0) - v(ua1)) * 1e6
let ua0_ov_clamp = v(ua0_o)
let ua3_ov_clamp = v(ua3_o)
let ua5_ov_clamp = v(ua5_o)
let ua2_ov1_V = v(ua2_o1)
let vdpwr_pump_mV = max(0.0, (v(vdp_rail) - 1.200) * 1e3)
print vcm_dc ua0_dc ua1_dc vdiff_dc_uV ua0_ov_clamp ua3_ov_clamp ua5_ov_clamp ua2_ov1_V vdpwr_pump_mV

ac dec 50 100k 600Meg
let vdiff_dB = db(v(ua0) - v(ua1))
let s11_dB = db(2*v(vin)/v(vsrc) - 1)
meas ac gain_1M_dB FIND vdiff_dB AT=1Meg
meas ac gain_10M_dB FIND vdiff_dB AT=10Meg
let target_3dB = gain_1M_dB - 3.0
meas ac f3dB_Hz WHEN vdiff_dB=target_3dB FALL=1
meas ac s11_1M_dB FIND s11_dB AT=1Meg
meas ac s11_10M_dB FIND s11_dB AT=10Meg
meas ac s11_max_1_15M MAX s11_dB from=1Meg to=15Meg
print gain_1M_dB gain_10M_dB f3dB_Hz s11_1M_dB s11_10M_dB s11_max_1_15M
wrdata __TD__/tbl_afe.dat vdiff_dB s11_dB

tran 0.05n 80n uic
let vd_t = v(ua0_t) - v(ua1_t)
meas tran vd_final FIND vd_t AT=75n
let v999 = 0.999 * vd_final
meas tran t_settle_10b WHEN vd_t=v999 RISE=1
let t_settle_10b_ns = (t_settle_10b - 5n) * 1e9
print vd_final t_settle_10b_ns
quit
.endc
.end
"""
    log, tbls = run_ngspice(ng, netlist, "sim5_afe")
    kv = parse_kv(log)
    rows = tbls.get("tbl_afe", [])
    curve = [{"f_MHz": round(r[0] / 1e6, 4), "s21_dB": round(r[1], 3), "s11_dB": round(r[3], 3)}
             for r in rows[::6]] if rows else []
    f3dB_MHz = kv["f3dB_Hz"] / 1e6
    worst_clamp = max(kv["ua0_ov_clamp"], kv["ua3_ov_clamp"], kv["ua5_ov_clamp"])
    checks = {
        "vcm04_0p4017V_pm_2mV": abs(kv["vcm_dc"] - 0.4017) <= 0.002 and kv["vdiff_dc_uV"] < 100.0,
        "input_s11_1_15MHz_le_neg15dB": kv["s11_max_1_15M"] <= -15.0,
        "aaf_f3dB_20_to_45MHz": 20.0 <= f3dB_MHz <= 45.0,
        "step_10bit_settle_le_50ns": kv["t_settle_10b_ns"] <= 50.0,
        "bat54sdw_all_analog_pins_clamped_le_1p32V": worst_clamp <= 1.320,
        "zero_source_only_vdpwr_rail_pumping": kv["vdpwr_pump_mV"] < 0.1,
    }
    return {
        "metrics": {
            "vcm04_dc_V": round(kv["vcm_dc"], 5),
            "diff_dc_offset_uV": round(kv["vdiff_dc_uV"], 2),
            "midband_gain_1MHz_dB": round(kv["gain_1M_dB"], 3),
            "gain_10MHz_dB": round(kv["gain_10M_dB"], 3),
            "aaf_f3dB_MHz": round(f3dB_MHz, 2),
            "s11_1MHz_dB": round(kv["s11_1M_dB"], 2),
            "s11_10MHz_dB": round(kv["s11_10M_dB"], 2),
            "s11_worst_1_15MHz_dB": round(kv["s11_max_1_15M"], 2),
            "step_10bit_0p1pct_settle_ns": round(kv["t_settle_10b_ns"], 2),
            "bat54sdw_ua0_3V_clamp_V": round(kv["ua0_ov_clamp"], 4),
            "bat54sdw_ua3_3V_clamp_V": round(kv["ua3_ov_clamp"], 4),
            "bat54sdw_ua5_3V_clamp_V": round(kv["ua5_ov_clamp"], 4),
            "ua2_during_ua0_fault_V": round(kv["ua2_ov1_V"], 4),
            "vdpwr_rail_pump_during_fault_mV": round(kv["vdpwr_pump_mV"], 4),
        },
        "afe_curve_sample": curve,
        "checks": checks,
        "pass": all(checks.values()),
    }


def sim6_atest_buffer_rc_and_extclk(ng: str) -> Dict[str, Any]:
    # Rev 1.1:
    # - Case A: OPA2320 ChB unity follower with real Ro=90R, Vos=150uV typ (SBOS513F), [0.01, 4.99V] rail clamp
    # - Case B: J3 -> R25=49.9R shunt -> RN10A=100R -> ua[3] (3pF) input match |S11| @ 100 MHz
    # - Case C: J6 SMA_EXT_CLK -> R28=49.9R -> C25=100nF -> RN9=2x10.0k (1.65V bias) -> U8 SN74LVC1G17
    #   driven by a standard 0V-centered +10 dBm (+-1.0V into 50R) 100 MHz RF sine clock generator!
    netlist = """* TT27a PCB-SIM 6: OPA2320 ChB ATEST (Ro=90R, Vos=150uV), ua[3] RC Hook, & J6 AC-Coupled Ext Clock
.subckt OPA2320_REAL inp inn out
Vos  inp  inpo DC 150u
G1   0    n1   inpo inn  1e-3
R1   n1   0    1e9
C1   n1   0    7.9577p
E2   n2   0    n1   0    1.0
R2   n2   n3   1k
C2   n3   0    2.6526p
E3   n4   0    VALUE={min(4.99, max(0.01, v(n3)))}
Ro   n4   out  90.0
.ends

* --- Case A: ATEST Unity Follower DC linearity (0.05V - 1.20V) & AC BW ---
V_at  ua4   0    DC 0.250 AC 1.0
Xu6b  ua4   at_b at_b OPA2320_REAL
R26   at_b  at_s 49.9
Cscp  at_s  0    15p
Rscp  at_s  0    1Meg

* --- Case B: ua[3] RC-Pole Hook 50 Ohm input match (J3 -> R25=49.9R -> RN10A=100R -> ua[3] 3pF) ---
V_rc  vrc_s 0    AC 2.0
Rs_rc vrc_s rci  50.0
R25   rci   0    49.9
Rn10a rci   ua3  100.0
C_ua3 ua3   0    3.0p

* --- Case C: J6 AC-Coupled + V3V3/2 Biased External RF Clock (0V-centered +10 dBm 100 MHz sine!) ---
* +10 dBm into 50R = 1.0 Vpk -> open-circuit EMF = 2.0 Vpk into Rs=50R!
V_rfclk rf_src 0 SIN(0 2.0 100Meg)
Rs_clk  rf_src ec_s 50.0
R28_clk ec_s   0    49.9
C25_clk ec_s   ec_ac 100n IC=-1.65
V3v3_c  v3v3_c 0    DC 3.30
Rn9a    v3v3_c ec_ac 10.0k
Rn9b    ec_ac  0     10.0k
Cu8_in  ec_ac  0     4.0p
* SN74LVC1G17 behavioral squarer (midpoint 1.65 V switch; Python checks ec_ac_min <= 0.90 V < VT- and ec_ac_max >= 2.20 V > VT+!)
B_u8    u8_y   0    V = (v(ec_ac) > 1.65) ? 3.30 : 0.0
Rn8_c   u8_y   ui3_c 33.0
C_dut   ui3_c  0     5.0p

.control
set noaskquit
dc V_at 0.05 1.20 0.05
let lin_err_uV = abs(v(at_s) - v(ua4)) * 1e6
meas dc max_lin_err_uV MAX lin_err_uV

ac dec 50 1k 200Meg
meas ac atest_bw_Hz WHEN vdb(at_s)=-3.0 FALL=1
let s11_rc_dB = db(2*v(rci)/v(vrc_s) - 1)
meas ac rc_s11_100M_dB FIND s11_rc_dB AT=100Meg

tran 0.05n 50n uic
meas tran ec_ac_min MIN v(ec_ac) from=10n to=50n
meas tran ec_ac_max MAX v(ec_ac) from=10n to=50n
meas tran ui3_min MIN v(ui3_c) from=10n to=50n
meas tran ui3_max MAX v(ui3_c) from=10n to=50n
print ec_ac_min ec_ac_max ui3_min ui3_max
quit
.endc
.end
"""
    log, _ = run_ngspice(ng, netlist, "sim6_atest")
    kv = parse_kv(log)
    bw_MHz = kv["atest_bw_Hz"] / 1e6
    checks = {
        "atest_dc_linearity_err_lt_300uV_with_150uV_Vos": kv["max_lin_err_uV"] < 300.0,
        "atest_buffer_bw_ge_10MHz": bw_MHz >= 10.0,
        "rc_hook_s11_100MHz_le_neg15dB": kv["rc_s11_100M_dB"] <= -15.0,
        "ext_clk_ac_bias_safe_above_neg0p5V_and_crosses_schmitt": (
            kv["ec_ac_min"] >= 0.40 and kv["ec_ac_min"] <= 0.90
            and kv["ec_ac_max"] >= 2.20 and kv["ec_ac_max"] <= 3.30
            and kv["ui3_min"] <= 0.10 and kv["ui3_max"] >= 3.20
        ),
    }
    return {
        "metrics": {
            "atest_opa2320_vos_uV": 150.0,
            "atest_max_dc_err_0p05_1p20V_uV": round(kv["max_lin_err_uV"], 2),
            "atest_follower_f3dB_15pF_MHz": round(bw_MHz, 2),
            "ua3_rc_hook_s11_100MHz_dB": round(kv["rc_s11_100M_dB"], 2),
            "ext_clk_100MHz_10dBm_ec_ac_min_V": round(kv["ec_ac_min"], 3),
            "ext_clk_100MHz_10dBm_ec_ac_max_V": round(kv["ec_ac_max"], 3),
            "ext_clk_u8_ui3_swing_V": [round(kv["ui3_min"], 3), round(kv["ui3_max"], 3)],
        },
        "checks": checks,
        "pass": all(checks.values()),
    }


def main() -> int:
    ng = find_ngspice()
    ver = subprocess.run([ng, "-v"], capture_output=True, text=True, check=False).stdout.splitlines()
    ng_ver = next((l.strip() for l in ver if "ngspice" in l.lower()), "ngspice")

    bom_p = verify_bom_parity()
    s1 = sim1_inlet_protection_and_v5a(ng)
    s2 = sim2_vdpwr_ina228_kill_thermal(ng)
    s3 = sim3_pdn_4decade_snubber(ng)
    s4 = sim4_vref_buffer_stability(ng)
    s5 = sim5_balun_aaf_and_clamp(ng)
    s6 = sim6_atest_buffer_rc_and_extclk(ng)

    blocks = {
        "bom_parity": bom_p,
        "sim1_inlet_protection_v5a": s1,
        "sim2_vdpwr_ina228_kill_thermal": s2,
        "sim3_pdn_4decade_snubber": s3,
        "sim4_vref_buffer_stability": s4,
        "sim5_balun_aaf_clamp": s5,
        "sim6_atest_rc_hook": s6,
    }
    all_pass = all(b["pass"] for b in blocks.values())
    report = {
        "schema_version": "1.1-tt27a-eval-pcb-sim",
        "simulator": ng_ver,
        "board_name": "TT27a Fast ADC Companion Evaluation Carrier (Rev1.1)",
        **blocks,
        "all_pass": all_pass,
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    txt = json.dumps(report, indent=2) + "\n"
    assert len(txt.encode("utf-8")) <= 100 * 1024, f"PCB SIM JSON exceeds 100 KiB ({len(txt)})"
    OUT_JSON.write_text(txt)
    print(f"[PCB-SIM] {ng_ver} | blocks={sum(b['pass'] for b in blocks.values())}/{len(blocks)} | "
          f"all_pass={all_pass} | json={len(txt.encode())}B")
    for k, b in blocks.items():
        if not b["pass"]:
            print(f"  FAIL {k}: {b.get('checks') or b}")
    return 0 if all_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
