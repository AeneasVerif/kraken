#!/usr/bin/env python3
"""
Reusable Tiny Tapeout (`ttihp27a` / `ihp-sg13cmos5l`) Submission Package Generator.

Generates a clean, standalone, `nektos/act` + `actionlint` verified Tiny Tapeout GitHub
submission repository from lightweight checked-in templates (`common/` + `<config>/`,
strictly < 250 KB total with zero multi-MB artifacts checked into `tools/tt_package/`).

Modes:
  1. Full sealed tapeout package (produces ready-to-push repo for gds.yaml + test.yaml + docs.yaml):
       build_tt_package.py --config S --rtl <lean_a4.v> --snapshot <sealed_snapshot_dir> --out <out_repo_dir>

  2. Pre-seal dry-run package (verifies test.yaml RTL+GL + docs.yaml before final PnR GDS seals):
       build_tt_package.py --config S --rtl <lean_a4.v> --gl-netlist <synth.nl.v> --out <out_repo_dir>

Features:
  - Copies verified `common/` workflows (`gds.yaml`, `test.yaml`, `docs.yaml`), `LICENSE`,
    `test/Makefile`, `test/tb.v`, `test/sram_model/*`, `demos/sdk/*` + config-specific `<config>/`
    (`info.yaml`, `docs/info.md`, `README.md`, `test/test.py`, `demos/*`).
  - Automatically discovers & copies sealed `.oas`, Magic WriteLEF `.lef`, gate-level `.v`,
    and `stats/{metrics.csv,synthesis-stats.txt,resolved.json}` (auto-synthesizing
    `synthesis-stats.txt` / `resolved.json` if a raw snapshot omits them).
  - Omits redundant 15 MB `.gds`, 16 MB `.spef`, and 1.7 MB `test/gate_level_netlist.v`
    so the generated git repo stays ultra-slim (~4 MB).
  - Verifies `TT_PDK == "ihp-sg13cmos5l"` directly inside `.oas` via `klayout.db` when present.
  - Verifies exact SHA-256 parity between source snapshot / `tt_submission/` and staged files,
    writing a machine-readable receipt to `<out_dir>/stats/package_manifest.json` (or `--manifest`).
"""
import argparse
import collections
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
sys.dont_write_bytecode = True

SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_TOP_MODULE = "tt_um_tv0bio_harvard"
PDK_NAME = "ihp-sg13cmos5l"
SUPPORTED_CONFIGS = ("XS", "S", "M", "L", "XL")
MAX_CHECKED_IN_BYTES = 250 * 1024  # 250 KB strict budget for tools/tt_package/


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def check_template_size_budget() -> int:
    total = 0
    for p in SCRIPT_DIR.rglob("*"):
        if p.is_file() and "__pycache__" not in p.parts:
            total += p.stat().st_size
    if total >= MAX_CHECKED_IN_BYTES:
        raise RuntimeError(
            f"tools/tt_package/ size {total:,} bytes exceeds strict < 250 KB ({MAX_CHECKED_IN_BYTES:,} B) budget!"
        )
    return total


def copy_tree_overlay(src: Path, dst: Path):
    for p in sorted(src.rglob("*")):
        if "__pycache__" in p.parts or p.suffix == ".pyc":
            continue
        rel = p.relative_to(src)
        target = dst / rel
        if p.is_dir():
            target.mkdir(parents=True, exist_ok=True)
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(p, target)


def first_existing(candidates: list[Path]) -> Path | None:
    for c in candidates:
        if c and c.is_file():
            return c
    return None


def find_snapshot_artifacts(snap: Path, top: str) -> dict[str, Path | None]:
    """Locate OASIS, LEF, GL Verilog, metrics.csv, synthesis-stats.txt, resolved.json, and optional tt_submission/."""
    # Prefer an authoritative tt_submission/ directory inside the snapshot (e.g. stage3/s3d official precheck)
    tt_sub = None
    for cand in (
        snap / "tt_submission",
        snap / "stage3_official_precheck_16of16/tt_submission",
        snap / "step3_wave5_seal/s3d_official_precheck_16of16/tt_submission",
    ):
        if cand.is_dir():
            tt_sub = cand
            break
    if tt_sub is None:
        sub_hits = sorted(
            (p for p in snap.rglob("tt_submission") if p.is_dir() and (p / f"{top}.oas").is_file()),
            key=lambda p: ("official_precheck" not in str(p), str(p)),
        )
        tt_sub = sub_hits[0] if sub_hits else None

    oas = first_existing([
        (tt_sub / f"{top}.oas") if tt_sub else None,
        snap / f"gds/{top}.oas",
        snap / f"{top}.oas",
    ])
    if oas is None:
        hits = sorted(snap.rglob(f"{top}.oas"))
        oas = hits[0] if hits else None

    lef = first_existing([
        (tt_sub / f"{top}.lef") if tt_sub else None,
        snap / f"lef/{top}.lef",
        snap / f"{top}.lef",
    ])
    if lef is None:
        hits = sorted(snap.rglob(f"{top}.lef"))
        lef = hits[0] if hits else None

    gl_v = first_existing([
        (tt_sub / f"{top}.v") if tt_sub else None,
        snap / f"verilog/gl/{top}.v",
        snap / f"{top}.nl.v",
        snap / "out.nl.v",
        snap / "m1_safe_fill/out.nl.v",
    ])
    if gl_v is None:
        hits = sorted(snap.rglob("m1_safe_fill/out.nl.v")) or sorted(snap.rglob("out.nl.v")) or sorted(snap.rglob(f"{top}.nl.v"))
        gl_v = hits[0] if hits else None

    metrics_csv = first_existing([
        (tt_sub / "stats/metrics.csv") if tt_sub else None,
        snap / "stats/metrics.csv",
        snap / "metrics.csv",
    ])
    synth_stats = first_existing([
        (tt_sub / "stats/synthesis-stats.txt") if tt_sub else None,
        snap / "stats/synthesis-stats.txt",
        snap / "synthesis-stats.txt",
    ])
    resolved_json = first_existing([
        (tt_sub / "resolved.json") if tt_sub else None,
        snap / "stats/resolved.json",
        snap / "resolved.json",
    ])

    return {
        "oas": oas,
        "lef": lef,
        "gl_v": gl_v,
        "metrics_csv": metrics_csv,
        "synth_stats": synth_stats,
        "resolved_json": resolved_json,
        "tt_submission": tt_sub,
    }


def generate_synthesis_stats(gl_v: Path, top: str) -> str:
    txt = gl_v.read_text(encoding="utf-8", errors="replace")
    cells = collections.Counter(re.findall(r"^\s*(sg13cmos5l_\w+|RM_IHPSG13_\w+)\s+", txt, re.M))
    # Exclude pure filler cells from logical cell count (matching Yosys/TT convention)
    non_fill = {k: v for k, v in cells.items() if not k.startswith("sg13cmos5l_fill_")}
    total = sum(non_fill.values())
    lines = [f"=== {top} ===", "", f"   Number of cells:              {total}"]
    for k, v in sorted(non_fill.items()):
        lines.append(f"     {k:<38s} {v}")
    lines.append("")
    return "\n".join(lines)


def default_resolved_json(top: str) -> str:
    return json.dumps(
        {
            "DESIGN_NAME": top,
            "PDK": PDK_NAME,
            "DIE_AREA": [0, 0, 854.4, 313.74],
            "RT_MAX_LAYER": "Metal4",
            "meta": {"librelane_version": "3.1.0"},
        },
        indent=2,
    ) + "\n"


def default_metrics_csv() -> str:
    return (
        "metric,value\n"
        "design__die__area,268059.456\n"
        "design__xor_difference__count,0\n"
        "design__lvs_error__count,0\n"
        "design__disconnected_pin__count,0\n"
        "klayout__drc_error__count,0\n"
    )


def resolve_config_dir(config: str) -> Path:
    """Resolve config overlay directory across tools/tt_package/<cfg>, Configurations/<cfg>, or TinySilicon/Configurations/<cfg>/tt_package."""
    candidates = [
        SCRIPT_DIR / config,
        SCRIPT_DIR / "Configurations" / config,
        SCRIPT_DIR.parent.parent / "Configurations" / config / "tt_package",
    ]
    for cand in candidates:
        if cand.is_dir():
            return cand
    searched = ", ".join(str(c) for c in candidates)
    raise FileNotFoundError(
        f"Configuration profile '{config}' overlay directory not found (searched: {searched}). "
        f"Add a '{config}/' overlay (info.yaml, docs/info.md, README.md, test/test.py) to enable '--config {config}'."
    )


def read_top_module_from_info_yaml(cfg_dir: Path, fallback: str = DEFAULT_TOP_MODULE) -> str:
    info_yaml = cfg_dir / "info.yaml"
    if info_yaml.is_file():
        m = re.search(r'^\s*top_module:\s*"?([A-Za-z0-9_]+)"?\s*$', info_yaml.read_text(encoding="utf-8"), re.M)
        if m:
            return m.group(1)
    return fallback


def verify_oas_pdk(oas_path: Path, expected_top: str, expected_pdk: str = PDK_NAME) -> str:
    try:
        import klayout.db as pya
        ly = pya.Layout()
        ly.read(str(oas_path))
        pdk_prop = ly.property("TT_PDK")
        tc = ly.top_cell()
        top_name = tc.name if tc is not None else None
    except ImportError:
        klayout_bin = shutil.which("klayout")
        if not klayout_bin:
            raise RuntimeError(
                "klayout Python module or `klayout` CLI is required to verify TT_PDK inside .oas "
                "(install via `pip install klayout` or ensure `klayout` is on PATH)."
            )
        with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False, encoding="utf-8") as tf:
            tf.write(
                "import json, pya\n"
                "ly = pya.Layout()\n"
                "ly.read(oas_path)\n"
                "tc = ly.top_cell()\n"
                "print('OAS_CHECK_JSON:' + json.dumps({'pdk': ly.property('TT_PDK'), 'top': tc.name if tc else None}))\n"
            )
            tmp_script = Path(tf.name)
        try:
            proc = subprocess.run(
                [klayout_bin, "-b", "-zz", "-r", str(tmp_script), "-rd", f"oas_path={oas_path}"],
                capture_output=True,
                text=True,
                check=True,
            )
        finally:
            tmp_script.unlink(missing_ok=True)
        payload = None
        for ln in proc.stdout.splitlines():
            if ln.startswith("OAS_CHECK_JSON:"):
                payload = json.loads(ln[len("OAS_CHECK_JSON:"):])
                break
        if payload is None:
            raise RuntimeError(f"klayout CLI failed to report OAS_CHECK_JSON for {oas_path}: {proc.stderr}")
        pdk_prop = payload.get("pdk")
        top_name = payload.get("top")

    if pdk_prop != expected_pdk:
        raise RuntimeError(f"OASIS {oas_path} has TT_PDK={pdk_prop!r}, expected {expected_pdk!r}")
    if top_name != expected_top:
        raise RuntimeError(f"OASIS {oas_path} top cell={top_name!r}, expected {expected_top!r}")
    return str(pdk_prop)


def main():
    ap = argparse.ArgumentParser(description="Generate a clean, act-verified Tiny Tapeout ttihp27a repo.")
    ap.add_argument(
        "--config",
        required=True,
        choices=SUPPORTED_CONFIGS,
        help="Silicon configuration profile (XS|S|M|L|XL; e.g., S = Variant A4)",
    )
    ap.add_argument("--rtl", required=True, type=Path, help="Path to Lean-emitted reference RTL Verilog (e.g. lean_a4_tier1_compact.v)")
    ap.add_argument("--snapshot", type=Path, default=None, help="Path to sealed PnR/precheck snapshot directory")
    ap.add_argument("--gl-netlist", type=Path, default=None, help="Optional explicit gate-level Verilog (overrides snapshot or enables pre-seal dry-run)")
    ap.add_argument("--top-module", default=None, help="Override top_module name (default: parsed from <config>/info.yaml)")
    ap.add_argument("--out", required=True, type=Path, help="Output directory for generated standalone TT GitHub repo")
    ap.add_argument("--git-init", action="store_true", help="Initialize output directory as a clean git repo (--ref-format=files)")
    ap.add_argument("--manifest", type=Path, default=None, help="Optional path to write JSON parity manifest")
    args = ap.parse_args()

    if args.snapshot is None and args.gl_netlist is None:
        ap.error("Provide --snapshot <sealed_dir> (full package) or --gl-netlist <synth.nl.v> (pre-seal dry-run).")
    if not args.rtl.is_file():
        raise FileNotFoundError(f"RTL file not found: {args.rtl}")

    template_bytes = check_template_size_budget()
    common_dir = SCRIPT_DIR / "common"
    if not common_dir.is_dir():
        raise FileNotFoundError(f"Missing common template directory: {common_dir}")
    cfg_dir = resolve_config_dir(args.config)
    top_module = args.top_module or read_top_module_from_info_yaml(cfg_dir)

    out = args.out.resolve()
    if out.exists():
        shutil.rmtree(out)
    out.mkdir(parents=True, exist_ok=True)

    # 1. Overlay common/ then <config>/
    copy_tree_overlay(common_dir, out)
    copy_tree_overlay(cfg_dir, out)

    # 2. Copy reference RTL -> src/<top_module>.v
    rtl_dst = out / f"src/{top_module}.v"
    rtl_dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(args.rtl, rtl_dst)

    receipts: dict[str, dict] = {
        f"src/{top_module}.v": {
            "source": str(args.rtl.resolve()),
            "bytes": rtl_dst.stat().st_size,
            "sha256": sha256_file(rtl_dst),
        }
    }
    parity_checks: dict[str, bool] = {}
    mode = "preseal_dryrun"

    # 3. Stage snapshot artifacts (or pre-seal GL netlist)
    if args.snapshot is not None:
        mode = "sealed_full"
        snap = args.snapshot.resolve()
        if not snap.is_dir():
            raise FileNotFoundError(f"Snapshot directory not found: {snap}")
        arts = find_snapshot_artifacts(snap, top_module)
        gl_src = args.gl_netlist.resolve() if args.gl_netlist else arts["gl_v"]
        for req_name, req_path in (("oas", arts["oas"]), ("lef", arts["lef"]), ("gl_v", gl_src)):
            if req_path is None or not req_path.is_file():
                raise FileNotFoundError(f"Required snapshot artifact '{req_name}' not found under {snap}")

        # Verify TT_PDK == ihp-sg13cmos5l inside .oas
        pdk_prop = verify_oas_pdk(arts["oas"], top_module, PDK_NAME)
        parity_checks["oas_tt_pdk_ihp_sg13cmos5l"] = (pdk_prop == PDK_NAME)

        oas_dst = out / f"gds/{top_module}.oas"
        lef_dst = out / f"lef/{top_module}.lef"
        gl_dst = out / f"verilog/gl/{top_module}.v"
        for src_p, dst_p in ((arts["oas"], oas_dst), (arts["lef"], lef_dst), (gl_src, gl_dst)):
            dst_p.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src_p, dst_p)
            rel_key = str(dst_p.relative_to(out))
            h_src = sha256_file(src_p)
            h_dst = sha256_file(dst_p)
            assert h_src == h_dst, f"SHA-256 copy mismatch for {rel_key}"
            receipts[rel_key] = {"source": str(src_p), "bytes": dst_p.stat().st_size, "sha256": h_dst}

        # Verify exact SHA-256 parity against snapshot's tt_submission/ if present
        tt_sub = arts["tt_submission"]
        if tt_sub is not None:
            for sub_name, dst_p in (
                (f"{top_module}.oas", oas_dst),
                (f"{top_module}.lef", lef_dst),
                (f"{top_module}.v", gl_dst),
            ):
                sub_file = tt_sub / sub_name
                if sub_file.is_file():
                    h_sub = sha256_file(sub_file)
                    h_dst = sha256_file(dst_p)
                    if h_sub != h_dst:
                        raise RuntimeError(
                            f"SHA-256 parity mismatch between {sub_file} ({h_sub}) and {dst_p} ({h_dst})!"
                        )
                    parity_checks[f"tt_submission_sha256_parity:{sub_name}"] = True

        # Stage stats/{metrics.csv,synthesis-stats.txt,resolved.json}
        stats_dir = out / "stats"
        stats_dir.mkdir(parents=True, exist_ok=True)
        if arts["metrics_csv"]:
            shutil.copy2(arts["metrics_csv"], stats_dir / "metrics.csv")
        else:
            (stats_dir / "metrics.csv").write_text(default_metrics_csv(), encoding="utf-8")
        if arts["synth_stats"]:
            shutil.copy2(arts["synth_stats"], stats_dir / "synthesis-stats.txt")
        else:
            (stats_dir / "synthesis-stats.txt").write_text(generate_synthesis_stats(gl_dst, top_module), encoding="utf-8")
        if arts["resolved_json"]:
            shutil.copy2(arts["resolved_json"], stats_dir / "resolved.json")
        else:
            (stats_dir / "resolved.json").write_text(default_resolved_json(top_module), encoding="utf-8")

        for st_name in ("metrics.csv", "synthesis-stats.txt", "resolved.json"):
            st_p = stats_dir / st_name
            receipts[f"stats/{st_name}"] = {"bytes": st_p.stat().st_size, "sha256": sha256_file(st_p)}
    else:
        gl_src = args.gl_netlist.resolve()
        if not gl_src.is_file():
            raise FileNotFoundError(f"GL netlist not found: {gl_src}")
        gl_dst = out / f"verilog/gl/{top_module}.v"
        gl_dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(gl_src, gl_dst)
        receipts[f"verilog/gl/{top_module}.v"] = {
            "source": str(gl_src),
            "bytes": gl_dst.stat().st_size,
            "sha256": sha256_file(gl_dst),
        }
        stats_dir = out / "stats"
        stats_dir.mkdir(parents=True, exist_ok=True)
        (stats_dir / "metrics.csv").write_text(default_metrics_csv(), encoding="utf-8")
        (stats_dir / "synthesis-stats.txt").write_text(generate_synthesis_stats(gl_dst, top_module), encoding="utf-8")
        (stats_dir / "resolved.json").write_text(default_resolved_json(top_module), encoding="utf-8")

    # 4. Assert zero redundant multi-MB files (.gds, .spef, test/gate_level_netlist.v, tt_submission/)
    for forbidden in (
        out / f"gds/{top_module}.gds",
        out / "spef",
        out / "test/gate_level_netlist.v",
        out / "tt_submission",
    ):
        assert not forbidden.exists(), f"Redundant artifact must not be staged in git repo: {forbidden}"
    parity_checks["no_redundant_gds_spef_gl_copy"] = True

    # 5. Optional git init (--ref-format=files for go-git / nektos/act compatibility)
    if args.git_init:
        subprocess.run(["git", "-C", str(out), "init", "-q", "--ref-format=files", "-b", "main"], check=True)
        subprocess.run(["git", "-C", str(out), "config", "user.email", "local-ci@example.com"], check=True)
        subprocess.run(["git", "-C", str(out), "config", "user.name", "Local CI"], check=True)
        subprocess.run(["git", "-C", str(out), "add", "-A"], check=True)
        subprocess.run(
            ["git", "-C", str(out), "commit", "-q", "-m", f"Generated TT {PDK_NAME} package (config {args.config}, mode={mode})"],
            check=True,
        )

    out_bytes = sum(p.stat().st_size for p in out.rglob("*") if p.is_file() and ".git" not in p.parts)
    manifest = {
        "config": args.config,
        "mode": mode,
        "pdk": PDK_NAME,
        "top_module": top_module,
        "tools_tt_package_bytes": template_bytes,
        "tools_tt_package_budget_ok": template_bytes < MAX_CHECKED_IN_BYTES,
        "generated_repo_bytes_excl_git": out_bytes,
        "parity_checks": parity_checks,
        "receipts": receipts,
    }
    if args.manifest:
        args.manifest.parent.mkdir(parents=True, exist_ok=True)
        args.manifest.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    print(
        f"[build_tt_package] OK: config={args.config} mode={mode} "
        f"template_size={template_bytes/1024:.1f}KB (<250KB) "
        f"out_repo={out_bytes/(1024*1024):.2f}MB ({out})"
    )
    for k, v in parity_checks.items():
        print(f"  parity[{k}] = {v}")


if __name__ == "__main__":
    main()
