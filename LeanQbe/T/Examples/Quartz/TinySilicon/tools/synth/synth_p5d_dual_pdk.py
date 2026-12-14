#!/usr/bin/env python3
"""
Dual-PDK `sop_amap_N8` Synthesizer for `TV0Bio-Harvard` (`tt_um_tv0bio_harvard`).

Supports BOTH:
  1. `ihp-sg13cmos5l` (`TTIHP27a` 4-Metal, `-D 13000`, `split_main_icg = 4`)
  2. `ihp-sg13g2`     (5-Metal Wave-5,    `-D 9500`,  `split_main_icg = 6`)

Hard invariants enforced on EVERY synthesized netlist:
  - Auto-adapts ICG cell name (`sg13cmos5l_lgcp_1` <-> `sg13g2_lgcp_1`) and asserts `.A_DLY(1'b1)`
  - Exact Pure-FF count (`--expected-ffs`, default `1264` for Pass-5D; supports `1259` for Pass-5BC)
  - Zero synthesized latches (`latches == 0`)
  - Zero banned `*_nor4_1` cells (`nor4_1 == 0`)
  - Zero cascaded ICGs (`cascaded_icgs == 0`, via `p0_netlist_opt_wave2.py` with `dfrbp_fuse=True`)
  - Strict Lean formal cell-legality check (`StdCellsIhpSg13g2` / `StdCellsIhpSg13cmos5l` inventory:
    zero tristate `ebufn_*`/`einvn_*`, zero async-reset latches `dlhr*`/`dllr*`, zero unknown cells)
  - Hard post-opt Yosys `check` + `stat` (`returncode == 0`) and Slow-corner OpenSTA check
    (never invokes `sta::max_fanout_violation_count`)

Usage:
  python3 synth_p5d_dual_pdk.py --rtl <tt_um_tv0bio_harvard.v> --out-dir <out_dir>
  python3 synth_p5d_dual_pdk.py --cmos5l-rtl <c5.v> --sg13g2-rtl <g2.v> --expected-ffs 1264
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path

SYNTH_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SYNTH_DIR))
import p0_netlist_opt_wave2 as p0opt

DEFAULT_EDA_SHELL = os.environ.get(
    "LIBRELANE_APPIMAGE",
    os.path.expanduser("~/.local/eda/librelane-devshell-x86_64.AppImage"),
)
DEFAULT_PDK_ROOT = os.environ.get("PDK_ROOT", os.path.expanduser("~/.local/eda/pdks"))
DEFAULT_SRAM_BB = SYNTH_DIR / "tv0bio_harvard_sram_bb.v"

# Exact Lean formal non-latch, non-tristate legal cell suffixes matching
# `StdCellsIhpSg13g2.lean` / `StdCellsIhpSg13cmos5l.lean` (`54` comb + `8` phys + `11` non-latch seq/ICG).
LEAN_LEGAL_COMB_SUFFIXES = frozenset({
    "a21o_1", "a21o_2", "a21oi_1", "a21oi_2", "a221oi_1", "a22oi_1",
    "and2_1", "and2_2", "and3_1", "and3_2", "and4_1", "and4_2",
    "buf_1", "buf_2", "buf_4", "buf_8", "buf_16",
    "dlygate4sd1_1", "dlygate4sd2_1", "dlygate4sd3_1",
    "inv_1", "inv_2", "inv_4", "inv_8", "inv_16",
    "mux2_1", "mux2_2", "mux4_1",
    "nand2_1", "nand2_2", "nand2b_1", "nand2b_2", "nand3_1", "nand3b_1", "nand4_1",
    "nor2_1", "nor2_2", "nor2b_1", "nor2b_2", "nor3_1", "nor3_2", "nor4_1", "nor4_2",
    "o21ai_1", "or2_1", "or2_2", "or3_1", "or3_2", "or4_1", "or4_2",
    "tiehi", "tielo", "xnor2_1", "xor2_1",
})
LEAN_LEGAL_PHYS_SUFFIXES = frozenset({
    "fill_1", "fill_2", "fill_4", "fill_8",
    "decap_4", "decap_8", "antennanp", "sighold",
})
LEAN_LEGAL_SEQ_SUFFIXES = frozenset({
    "dfrbp_1", "dfrbp_2", "dfrbpq_1", "dfrbpq_2",
    "sdfrbp_1", "sdfrbp_2", "sdfrbpq_1", "sdfrbpq_2",
    "sdfbbp_1", "lgcp_1", "slgcp_1",
})
LEAN_LEGAL_SRAM_MACROS = frozenset({
    "RM_IHPSG13_1P_256x16_c2_bm_bist", "RM_IHPSG13_1P_512x16_c2_bm_bist",
    "RM_IHPSG13_1P_256x32_c2_bm_bist", "RM_IHPSG13_1P_512x32_c2_bm_bist",
    "RM_IHPSG13_1P_1024x32_c2_bm_bist", "RM_IHPSG13_1P_256x48_c2_bm_bist",
    "RM_IHPSG13_1P_256x64_c2_bm_bist", "RM_IHPSG13_1P_512x64_c2_bm_bist",
    "RM_IHPSG13_1P_1024x64_c2_bm_bist", "RM_IHPSG13_1P_2048x64_c2_bm_bist",
    "RM_IHPSG13_1P_64x64_c2_bm_bist",
})

# Cells excluded from ABC / dfflibmap Liberty slices (identical across sg13cmos5l & sg13g2).
BASE_LIB_EXCLUDE = frozenset({"dfrbp_2", "sdfbbp_1", "sighold", "slgcp_1"})
ABC_EXTRA_EXCLUDE = frozenset({"and3_1", "nor4_1"})

RESYN2 = "balance; drw -l; drf -l; balance; drw -l; drw -l -z; balance; drf -l -z; drw -l -z; balance"
CHOICE2 = (
    f"fraig_store; balance; fraig_store; {RESYN2}; fraig_store; "
    f"{RESYN2}; fraig_store; {RESYN2}; fraig_store; fraig_restore"
)

ABC_SOP_AMAP = f"""fx
mfs
strash
drf -l
{CHOICE2}
scleanup
&get -n
&st
&syn2
&if -a -K 4
&mfs
&st
&syn2
&if -g -K 6
&synch2
&dch
&put
{CHOICE2}
amap -m -Q 0.1 -F 20 -A 20 -C 5000
{CHOICE2}
amap -m -Q 0.1 -F 20 -A 20 -C 5000
topo
buffer -N 8 -S 145
dnsize
stime -p
"""


def has_systemd_scope() -> bool:
    if not shutil.which("systemd-run"):
        return False
    p = subprocess.run(
        ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=4G", "-p", "MemorySwapMax=0", "true"],
        stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    return p.returncode == 0


USE_SYSTEMD = has_systemd_scope()


def run_bounded(cmd, timeout=360, mem="6G", cpu="400%"):
    if USE_SYSTEMD:
        full = [
            "systemd-run", "--user", "--scope", "--quiet",
            "-p", f"MemoryMax={mem}", "-p", "MemorySwapMax=0", "-p", f"CPUQuota={cpu}",
            "--", *[str(c) for c in cmd],
        ]
    else:
        full = [str(c) for c in cmd]
    return subprocess.run(full, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=timeout)


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def build_filtered_lib(src_lib: Path, dst_lib: Path, pdk: str, extra_exclude=()):
    """Filter excluded cells from a foundry Liberty file into `dst_lib`."""
    excl = {f"{pdk}_{s}" for s in (BASE_LIB_EXCLUDE | set(extra_exclude))}
    out, skip, depth = [], False, 0
    for ln in src_lib.read_text().splitlines(keepends=True):
        if not skip:
            m = re.match(r"\s*cell\s*\(\s*(\S+)\s*\)\s*\{", ln)
            if m and m.group(1) in excl:
                skip, depth = True, ln.count("{") - ln.count("}")
                continue
            out.append(ln)
        else:
            depth += ln.count("{") - ln.count("}")
            if depth <= 0:
                skip = False
    dst_lib.write_text("".join(out))


def lean_legal_masters(pdk: str) -> frozenset[str]:
    valid_suffixes = LEAN_LEGAL_COMB_SUFFIXES | LEAN_LEGAL_PHYS_SUFFIXES | LEAN_LEGAL_SEQ_SUFFIXES
    return frozenset({f"{pdk}_{s}" for s in valid_suffixes} | LEAN_LEGAL_SRAM_MACROS)


def synth_pdk(
    pdk: str,
    rtl_src: Path,
    out_root: Path,
    name: str,
    expected_ffs: int = 1264,
    pdk_root_base: Path = Path(DEFAULT_PDK_ROOT),
    eda_shell: str = DEFAULT_EDA_SHELL,
    sram_bb: Path = DEFAULT_SRAM_BB,
    top_module: str = "tt_um_tv0bio_harvard",
):
    t0 = time.monotonic()
    assert pdk in ("sg13cmos5l", "sg13g2"), f"Unsupported PDK: {pdk}"
    assert rtl_src.exists(), f"Missing RTL file: {rtl_src}"
    assert sram_bb.exists(), f"Missing SRAM blackbox Verilog: {sram_bb}"

    pdk_root = pdk_root_base / f"ihp-{pdk}"
    scl = f"{pdk}_stdcell"
    typ_lib = pdk_root / f"libs.ref/{scl}/lib/{scl}_typ_1p20V_25C.lib"
    slw_lib = pdk_root / f"libs.ref/{scl}/lib/{scl}_slow_1p08V_125C.lib"
    srm_slw = pdk_root / f"libs.ref/{pdk}_sram/lib/RM_IHPSG13_1P_256x32_c2_bm_bist_slow_1p08V_125C.lib"
    io_lib = pdk_root / f"libs.ref/{pdk}_io/lib/{pdk}_io_typ_1p2V_3p3V_25C.lib"
    tribuf_map = pdk_root / f"libs.tech/librelane/{scl}/tribuff_map.v"
    latch_map = pdk_root / f"libs.tech/librelane/{scl}/latch_map.v"

    for req in (typ_lib, slw_lib, srm_slw, io_lib, tribuf_map, latch_map):
        assert req.exists(), f"Missing PDK asset: {req}"

    d = out_root / name
    d.mkdir(parents=True, exist_ok=True)
    rep = d / "reports"
    rep.mkdir(exist_ok=True)

    rtl_dst = d / f"{top_module}_{pdk}.v"
    rtxt = rtl_src.read_text()
    if pdk == "sg13g2":
        rtxt = rtxt.replace("sg13cmos5l_lgcp_1", "sg13g2_lgcp_1")
    else:
        rtxt = rtxt.replace("sg13g2_lgcp_1", "sg13cmos5l_lgcp_1")
    rtxt = re.sub(r"\.A_DLY\([^)]+\)", ".A_DLY(1'b1)", rtxt)
    assert ".A_DLY(1'b1)" in rtxt, f"Missing .A_DLY(1'b1) in {rtl_src}"
    rtl_dst.write_text(rtxt)

    abc_lib = d / f"abc_slow_nonor4_{pdk}.lib"
    dff_lib = d / "dff_typ.lib"
    build_filtered_lib(slw_lib, abc_lib, pdk, extra_exclude=ABC_EXTRA_EXCLUDE)
    build_filtered_lib(typ_lib, dff_lib, pdk, extra_exclude=())

    abc_sdc = d / "abc.sdc"
    abc_sdc.write_text(f"set_driving_cell {pdk}_buf_4\nset_load 0.02\n")
    d_ps = "13000" if pdk == "sg13cmos5l" else "9500"
    split_main = 4 if pdk == "sg13cmos5l" else 6

    scr = d / "script.abc"
    scr.write_text(ABC_SOP_AMAP)
    raw_nl = d / f"{top_module}.raw.nl.v"
    opt_nl = d / f"{top_module}.nl.v"
    stat_raw = d / "stat_raw.json"
    stat_opt = d / "stat_opt.json"
    ys_py = d / "run_synth.py"

    ys_py.write_text(f"""
import sys, pathlib, librelane
sys.path.insert(0, str(pathlib.Path(librelane.__file__).parent / "scripts/pyosys"))
from ys_common import ys
import synthesize as S
d = ys.Design()
defines = ["SYNTHESIS", "PDK_ihp_{pdk}", "SCL_{scl}", "__librelane__", "__pnr__"]
d.add_blackbox_models([{str(typ_lib)!r}, {str(io_lib)!r}, {str(sram_bb)!r}], includes=[], defines=defines)
d.read_verilog_files([{str(rtl_dst)!r}], top={top_module!r}, synth_parameters=[], includes=[], defines=defines, use_slang=False, slang_arguments=[])
d.run_pass("hierarchy", "-check", "-top", {top_module!r}, "-nokeep_prints", "-nokeep_asserts")
d.run_pass("rename", "-top", {top_module!r})
d.run_pass("select", "-module", {top_module!r})
d.run_pass("attrmap", "-remove", "single_bit_vector")
d.run_pass("select", "-clear")
d.run_pass("tribuf")
d.run_pass("chformal", "-remove")
S.librelane_proc(d, {str(rep)!r})
d.run_pass("flatten"); d.run_pass("opt_expr"); d.run_pass("opt_clean")
S.librelane_opt(d, nodffe=True, nosdff=True)
d.run_pass("fsm"); S.librelane_opt(d)
d.run_pass("wreduce"); d.run_pass("peepopt"); d.run_pass("opt_clean")
d.run_pass("alumacc"); d.run_pass("share"); S.librelane_opt(d)
d.run_pass("memory", "-nomap"); d.run_pass("opt_clean")
S.librelane_opt(d, fast=True, opt_share=True, mux_undef=True, mux_bool=True, undriven=True, fine=True)
d.run_pass("memory_map")
S.librelane_opt(d, opt_share=True, mux_undef=True, mux_bool=True, undriven=True, fine=True)
d.run_pass("techmap"); S.librelane_opt(d, fast=True); S.librelane_opt(d, fast=True)
d.run_pass("opt", "-fast"); d.run_pass("delete", "t:$print"); d.run_pass("delete", "t:$assert")
d.run_pass("opt"); d.run_pass("opt_clean", "-purge")
d.run_pass("techmap", "-map", {str(tribuf_map)!r}); d.run_pass("simplemap")
d.run_pass("techmap", "-map", {str(latch_map)!r}); d.run_pass("simplemap")
d.run_pass("clockgate", "-min_net_size", "16", "-pos", "{pdk}_lgcp_1", "GATE:CLK:GCLK")
d.run_pass("dfflibmap", "-liberty", {str(dff_lib)!r})
d.run_pass("abc", "-script", {str(scr)!r}, "-D", "{d_ps}", "-constr", {str(abc_sdc)!r}, "-liberty", {str(abc_lib)!r})
d.run_pass("setundef", "-zero")
d.run_pass("hilomap", "-hicell", "{pdk}_tiehi", "L_HI", "-locell", "{pdk}_tielo", "L_LO")
d.run_pass("splitnets"); d.run_pass("opt_clean", "-purge")
d.run_pass("insbuf", "-buf", "{pdk}_buf_1", "A", "X")
d.run_pass("check")
d.tee("stat", "-json", "-liberty", {str(typ_lib)!r}, o={str(stat_raw)!r})
d.run_pass("write_verilog", "-noattr", "-nohex", "-nodec", "-defparam", {str(raw_nl)!r})
""")

    eda_prefix = [eda_shell, "--"] if eda_shell else []
    p = run_bounded([*eda_prefix, "yosys", "-l", str(d / "synth.log"), "-y", str(ys_py)], timeout=360, mem="6G", cpu="400%")
    assert p.returncode == 0, f"[{name}] Yosys failed: {p.stdout[-800:]}"

    p0_info = p0opt.optimize_netlist(
        raw_nl, opt_nl, pdk=pdk, split_main_icg=split_main, and_cell="and2_2", dfrbp_fuse=True
    )
    opt_stat = run_bounded(
        [
            *eda_prefix, "yosys", "-q", "-p",
            f"read_liberty -lib {typ_lib}; read_verilog -lib {sram_bb}; read_verilog {opt_nl}; "
            f"hierarchy -check -top {top_module}; check; "
            f"tee -o {stat_opt} stat -json -liberty {typ_lib}",
        ],
        timeout=120, mem="4G", cpu="200%",
    )
    assert opt_stat.returncode == 0, f"[{name}] Post-opt Yosys check/stat failed (rc={opt_stat.returncode}): {opt_stat.stdout[-600:]}"

    txt = opt_nl.read_text()
    cells = Counter(re.findall(rf"\b({pdk}_[a-z0-9_]+|RM_IHPSG13_[A-Za-z0-9_]+)\s+\S+\s*\(", txt))
    n_ff_q = cells.get(f"{pdk}_dfrbpq_1", 0)
    n_ff_b = cells.get(f"{pdk}_dfrbp_1", 0)
    n_lat = sum(v for k, v in cells.items() if re.search(r"_dl[hl]", k))
    n_icg = cells.get(f"{pdk}_lgcp_1", 0)
    n_nor4_1 = sum(v for k, v in cells.items() if k.endswith("_nor4_1"))
    n_nor4_2 = sum(v for k, v in cells.items() if k.endswith("_nor4_2"))

    # Formal Lean StdCells cell-legality gate (zero tristate, zero async-reset latches, zero unknown cells)
    legal_set = lean_legal_masters(pdk)
    illegal_masters = sorted(m for m in cells.keys() if m not in legal_set)

    st_raw = json.loads(stat_raw.read_text())["design"]
    st_opt = json.loads(stat_opt.read_text())["design"]
    raw_area = round(st_raw["area"], 1)
    opt_area = round(st_opt["area"], 1)

    sta_tcl = d / "sta_slow.tcl"
    sta_tcl.write_text(f"""
read_liberty {slw_lib}
read_liberty {srm_slw}
read_verilog {opt_nl}
link_design {top_module}
create_clock -name clk -period 20.0 [get_ports clk]
set_clock_uncertainty -setup 0.25 [get_clocks clk]
set_input_delay 2.0 -clock clk [get_ports {{rst_n ena ui_in[*] uio_in[*]}}]
set_output_delay 2.0 -clock clk [all_outputs]
puts "=== R2R ==="
report_checks -from [all_registers] -to [all_registers] -path_delay max -group_path_count 1 -format summary -digits 4
puts "=== ICG ==="
report_checks -to [get_pins -of_objects [get_cells -filter {{ref_name =~ *lgcp*}}] -filter {{name == GATE}}] -path_delay max -group_path_count 1 -format summary -digits 4
exit
""")
    sp = run_bounded([*eda_prefix, "sta", "-exit", str(sta_tcl)], timeout=120, mem="4G", cpu="200%")
    assert sp.returncode == 0, f"[{name}] OpenSTA failed: {sp.stdout[-600:]}"
    m_r2r = re.search(r"=== R2R ===.*?----+\n[^\n]*?\s+(-?[\d.]+)\s*\n", sp.stdout, re.S)
    m_icg = re.search(r"=== ICG ===.*?----+\n[^\n]*?\s+(-?[\d.]+)\s*\n", sp.stdout, re.S)
    r2r_mhz = round(1000.0 / (20.0 - float(m_r2r.group(1))), 2) if m_r2r else None
    icg_mhz = round(1000.0 / (20.0 - float(m_icg.group(1))), 2) if m_icg else None

    res = {
        "name": name, "pdk": pdk, "rtl_src": str(rtl_src), "rtl_sha256": sha256_file(rtl_src),
        "opt_nl": str(opt_nl), "opt_sha256": sha256_file(opt_nl), "raw_nl": str(raw_nl),
        "dt_s": round(time.monotonic() - t0, 1),
        "raw_cells": st_raw["num_cells"], "raw_area_um2": raw_area,
        "opt_cells": sum(cells.values()), "opt_area_um2": opt_area,
        "ffs": n_ff_q + n_ff_b, "expected_ffs": expected_ffs, "dfrbpq": n_ff_q, "dfrbp": n_ff_b,
        "latches": n_lat, "icgs": n_icg, "nor4_1": n_nor4_1, "nor4_2": n_nor4_2,
        "unique_masters": len(cells), "masters": sorted(cells.keys()),
        "lean_illegal_masters": illegal_masters,
        "slow_r2r_mhz": r2r_mhz, "slow_icg_mhz": icg_mhz, "p0_info": p0_info,
    }
    (d / "summary.json").write_text(json.dumps(res, indent=2) + "\n")
    print(
        f"SYNTH_P5D {name:26s} | opt={opt_area:8.1f}um2 ({res['opt_cells']:5d}c) | "
        f"FFs={res['ffs']}/{expected_ffs}({n_ff_q}q+{n_ff_b}b) lat={n_lat} icg={n_icg} "
        f"nor4_1={n_nor4_1} nor4_2={n_nor4_2} lean_bad={len(illegal_masters)} | "
        f"R2R={r2r_mhz}MHz ICG={icg_mhz}MHz | sha={res['opt_sha256'][:12]} ({res['dt_s']}s)",
        flush=True,
    )
    assert n_ff_q + n_ff_b == expected_ffs, f"[{name}] FF count mismatch: got {n_ff_q + n_ff_b} != expected {expected_ffs}"
    assert n_lat == 0, f"[{name}] Illegal latches synthesized: {n_lat}"
    assert n_nor4_1 == 0, f"[{name}] Banned nor4_1 synthesized: {n_nor4_1}"
    assert not illegal_masters, f"[{name}] Non-Lean-legal cell masters synthesized: {illegal_masters}"
    return res


def main():
    ap = argparse.ArgumentParser(description="Dual-PDK sop_amap_N8 synthesizer for TV0Bio-Harvard.")
    ap.add_argument("--rtl", help="Single RTL path (auto-adapted for selected PDKs)")
    ap.add_argument("--cmos5l-rtl", help="ihp-sg13cmos5l RTL path")
    ap.add_argument("--sg13g2-rtl", help="ihp-sg13g2 RTL path")
    ap.add_argument("--pdk", default="both", choices=["both", "sg13cmos5l", "sg13g2"])
    ap.add_argument("--out-dir", default="out_synth_p5d", help="Output root directory (default: ./out_synth_p5d)")
    ap.add_argument("--expected-ffs", type=int, default=1264, help="Expected Pure-FF count (1264 Pass-5D, 1259 Pass-5BC)")
    ap.add_argument("--pdk-root", default=DEFAULT_PDK_ROOT, help="PDK root containing ihp-sg13cmos5l / ihp-sg13g2")
    ap.add_argument("--eda-shell", default=DEFAULT_EDA_SHELL, help="LibreLane devshell AppImage or wrapper (empty = PATH)")
    ap.add_argument("--sram-bb", default=str(DEFAULT_SRAM_BB), help="SRAM blackbox Verilog path")
    a = ap.parse_args()

    out_root = Path(a.out_dir).resolve()
    pdk_root = Path(a.pdk_root).expanduser().resolve()
    sram_bb = Path(a.sram_bb).resolve()

    if a.pdk in ("both", "sg13cmos5l"):
        c5_rtl = a.cmos5l_rtl or a.rtl
        if not c5_rtl:
            ap.error("--rtl or --cmos5l-rtl is required for sg13cmos5l")
        synth_pdk(
            "sg13cmos5l", Path(c5_rtl).resolve(), out_root, "cmos5l_p5d_sop_amap_N8",
            expected_ffs=a.expected_ffs, pdk_root_base=pdk_root, eda_shell=a.eda_shell, sram_bb=sram_bb,
        )
    if a.pdk in ("both", "sg13g2"):
        g2_rtl = a.sg13g2_rtl or a.rtl
        if not g2_rtl:
            ap.error("--rtl or --sg13g2-rtl is required for sg13g2")
        synth_pdk(
            "sg13g2", Path(g2_rtl).resolve(), out_root, "sg13g2_p5d_sop_amap_N8",
            expected_ffs=a.expected_ffs, pdk_root_base=pdk_root, eda_shell=a.eda_shell, sram_bb=sram_bb,
        )


if __name__ == "__main__":
    main()
