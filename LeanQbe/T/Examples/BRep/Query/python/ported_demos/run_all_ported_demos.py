#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 LeanQbe Contributors
"""Master strict verified-only runner & FreeCAD 1.1.3 oracle for all 15 ported CAD demos.

Executes all 15 ported demos (5 ImplicitCAD + 5 OpenSCAD + 5 CadQuery) exclusively
against `libpybrep_strict.so` (`BREP_STRICT_VERIFIED_ONLY=1`, 318 verified x86-64
symbols across 24 B-Rep + SLVS2 objects, 0 unverified `^brep_`, 0 OpenCASCADE), exports AP214/AP242 STEP files,
verifies every file with `StepVerify --strict`, runs FreeCAD 1.1.3 (`freecadcmd`)
`BRepCheck` + `BOPCheck` + exact volume/topology checks, and emits `manifest.json`.
"""

from __future__ import annotations

import json
import math
import os
import pty
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

SRC_DIR = Path(__file__).resolve().parent
OUT_DIR = Path(os.environ.get("PORTED_DEMOS_OUT_DIR", "/tmp/pybrep_ported_demos_out"))
STEP_DIR = OUT_DIR / "step"
QUERY_PY_DIR = Path(__file__).resolve().parent.parent
BREP_DIR = QUERY_PY_DIR.parent.parent
REPO_ROOT = BREP_DIR.parents[3]
CHECK_STRICT_SH = REPO_ROOT / "LeanQbe" / "T" / "Examples" / "BRep" / "scripts" / "check_strict_verified_only.sh"
VERIFY_FREECAD_PY = REPO_ROOT / "LeanQbe" / "T" / "Examples" / "BRep" / "test" / "verify_minkowski_freecad.py"

os.environ["BREP_STRICT_VERIFIED_ONLY"] = "1"

if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))
if str(QUERY_PY_DIR) not in sys.path:
    sys.path.insert(0, str(QUERY_PY_DIR))

import _build  # noqa: E402
import pybrep_query as pq  # noqa: E402
from alg_cad_helpers import DemoResult  # noqa: E402
from ported_cadquery_demos import build_all_cadquery_demos  # noqa: E402
from ported_implicitcad_demos import build_all_implicitcad_demos  # noqa: E402
from ported_openscad_demos import build_all_openscad_demos  # noqa: E402


def _audit_strict_so() -> dict[str, Any]:
    strict_so = _build.ensure_strict_bridge_library()
    py_audit = _build.audit_strict_library(strict_so, require_slvs2=True)
    sh_proc = subprocess.run(
        ["bash", str(CHECK_STRICT_SH), str(strict_so), "--expect-v5d", "--allow-shared-lib"],
        capture_output=True,
        text=True,
        check=False,
    )
    if sh_proc.returncode != 0 or "STRICT_VERIFIED_ONLY_AUDIT: PASS" not in sh_proc.stdout:
        raise RuntimeError(
            f"check_strict_verified_only.sh failed (rc={sh_proc.returncode}):\n"
            f"{sh_proc.stdout}\n{sh_proc.stderr}"
        )
    return {
        "python_audit": py_audit,
        "shell_audit_pass": True,
        "shell_audit_stdout": sh_proc.stdout.strip().splitlines(),
    }


def _run_freecad_oracle(fc_manifest_path: Path) -> tuple[bool, dict[str, dict[str, Any]], str]:
    fc_bin = shutil.which("freecadcmd") or "/usr/bin/freecadcmd"
    if not os.path.isfile(fc_bin):
        raise RuntimeError("freecadcmd not found")
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONUNBUFFERED"] = "1"
    env.pop("LD_PRELOAD", None)
    # FreeCAD 1.1.3's embedded console skips Python stdout flushing on non-TTY pipes;
    # run `freecadcmd` attached to a dedicated PTY to capture all table rows reliably.
    master_fd, slave_fd = pty.openpty()
    proc = subprocess.Popen(
        [fc_bin, str(VERIFY_FREECAD_PY), "--pass", str(fc_manifest_path)],
        stdin=slave_fd,
        stdout=slave_fd,
        stderr=slave_fd,
        close_fds=True,
        env=env,
    )
    os.close(slave_fd)
    chunks: list[bytes] = []
    try:
        while True:
            try:
                data = os.read(master_fd, 4096)
                if not data:
                    break
                chunks.append(data)
            except OSError:
                break
    finally:
        os.close(master_fd)
    rc = proc.wait()
    combined = b"".join(chunks).decode("utf-8", errors="replace").replace("\r\n", "\n")
    per_case: dict[str, dict[str, Any]] = {}
    row_re = re.compile(
        r"^(\S+)\s+(PASS|FAIL)\s+(OK|ERR)\s+(\d+)\s+(\d+)\s+(\d+)\s+"
        r"([0-9eE.+\-]+|NaN)\s+([0-9eE.+\-]+|-)\s+([0-9eE.+\-]+|-)\s+([0-9eE.+\-]+|NaN)"
    )
    for line in combined.splitlines():
        m = row_re.match(line.strip())
        if m:
            per_case[m.group(1)] = {
                "status": m.group(2),
                "check": m.group(3),
                "solids": int(m.group(4)),
                "shells": int(m.group(5)),
                "faces": int(m.group(6)),
                "volume": float(m.group(7)) if m.group(7) != "NaN" else float("nan"),
                "rel_err": float(m.group(9)) if m.group(9) != "-" else None,
                "max_tol": float(m.group(10)) if m.group(10) != "NaN" else float("nan"),
            }
    return rc == 0, per_case, combined


def main() -> int:
    STEP_DIR.mkdir(parents=True, exist_ok=True)
    print("=== 1. Auditing Strict Verified-Only Library (check_strict_verified_only.sh --expect-v5d) ===")
    audit_res = _audit_strict_so()
    for ln in audit_res["shell_audit_stdout"]:
        print(" ", ln)

    binfo = pq.backend_info()
    assert binfo["strict_verified_only"] is True
    assert binfo["unverified_brep_syms"] == 0
    assert binfo["occt_libs"] == 0
    assert pq._LIB is None, "Legacy unverified libpybrep_bridge.so must never load!"

    pq.reset_verified_x64_stats()

    print("\n=== 2. Building & Verifying 15 Ported Demos (5 ImplicitCAD + 5 OpenSCAD + 5 CadQuery) ===")
    demos: list[DemoResult] = []
    demos.extend(build_all_implicitcad_demos())
    demos.extend(build_all_openscad_demos())
    demos.extend(build_all_cadquery_demos())
    assert len(demos) == 15

    records: list[dict[str, Any]] = []
    fc_cases: list[dict[str, Any]] = []

    for d in demos:
        t0 = time.perf_counter()
        sol = d.solid
        try:
            st = sol.stats()
            wt = sol.check_watertight()
            assert wt, f"{d.demo_id}: watertight check failed!"

            vol_rel_err = abs(st.exact_vol - d.expected_volume) / max(1.0, abs(d.expected_volume))
            assert vol_rel_err <= d.rel_tol, (
                f"{d.demo_id}: exact_vol={st.exact_vol} vs expected={d.expected_volume} "
                f"(rel_err={vol_rel_err:.3e} > {d.rel_tol})"
            )

            probe_results: list[dict[str, Any]] = []
            for pt, exp_cls, p_desc in d.probes:
                got_cls = sol.classify_point(pt)
                assert got_cls == exp_cls, (
                    f"{d.demo_id}: probe '{p_desc}' at {pt} got {got_cls}, expected {exp_cls}"
                )
                probe_results.append({"point": [str(c) for c in pt], "expected": exp_cls, "got": got_cls, "desc": p_desc})

            hlr_summary: dict[str, Any] | None = None
            if d.run_hlr_check:
                hlr = sol.run_hlr((0, 0, 0, -2, 1, 2, 1, -2, 2, 2, 2, 1, 3))
                assert hlr["n_segs"] > 0 and hlr["n_visible"] > 0, f"{d.demo_id}: HLR returned 0 visible segs"
                hlr_summary = {"n_segs": hlr["n_segs"], "n_visible": hlr["n_visible"]}

            step_path = STEP_DIR / f"{d.demo_id}.step"
            step_rep = sol.export_step(step_path, schema=d.schema)
            assert step_rep.ok and step_rep.step_verified_x64 and step_rep.x64_err_code == 0, (
                f"{d.demo_id}: STEP export failed: {step_rep}"
            )
            step_ver = pq.verify_step_file_x64(step_path, strict=True)
            assert step_ver.ok and step_ver.x64_err_code == 0, f"{d.demo_id}: StepVerify --strict failed: {step_ver}"

            elapsed_ms = (time.perf_counter() - t0) * 1000.0
            print(
                f"  [PASS] {d.demo_id:<36} ({d.ecosystem:<11}) "
                f"F={st.n_faces:>3} E={st.n_tedges:>3} V={st.n_tverts:>3} Sh={st.n_sheets} "
                f"Vol={st.exact_vol:>11.4f} AlgChks={len(d.algebraic_checks)} "
                f"STEP={d.schema.upper()} {elapsed_ms:6.1f}ms"
            )

            records.append(
                {
                    "demo_id": d.demo_id,
                    "ecosystem": d.ecosystem,
                    "title": d.title,
                    "upstream_url": d.upstream_url,
                    "upstream_file": d.upstream_file,
                    "upstream_snippet": d.upstream_snippet,
                    "algebraic_upgrade": d.algebraic_upgrade,
                    "fidelity_note": d.fidelity_note,
                    "schema": d.schema,
                    "step_path": str(step_path),
                    "step_bytes": step_path.stat().st_size,
                    "step_verified_x64": True,
                    "step_x64_err_code": step_ver.x64_err_code,
                    "strict_pass": True,
                    "watertight": wt,
                    "expected_volume": d.expected_volume,
                    "exact_volume": st.exact_vol,
                    "vol_rel_err": vol_rel_err,
                    "n_faces": st.n_faces,
                    "n_edges": st.n_tedges,
                    "n_verts": st.n_tverts,
                    "n_shells": st.n_sheets,
                    "euler_chi": st.euler_chi,
                    "genus": st.genus,
                    "bbox": list(st.bbox),
                    "hlr": hlr_summary,
                    "probes": probe_results,
                    "algebraic_checks": [
                        {
                            "kind": c.kind,
                            "description": c.description,
                            "passed": c.passed,
                            "details": c.details,
                        }
                        for c in d.algebraic_checks
                    ],
                    "elapsed_ms": round(elapsed_ms, 2),
                }
            )
            fc_cases.append(
                {
                    "name": d.demo_id,
                    "path": str(step_path),
                    "expected_volume": d.expected_volume,
                    "rel_tol": d.rel_tol,
                    "expected_solids": d.expected_solids,
                    "expected_shells": d.expected_shells,
                }
            )
        finally:
            sol.close()

    assert pq._LIB is None, "Legacy unverified libpybrep_bridge.so loaded unexpectedly!"
    x64_stats = pq.verified_x64_stats()

    print("\n=== 3. Running FreeCAD 1.1.3 (`freecadcmd`) BRepCheck + BOPCheck Oracle on all 15 STEP files ===")
    fc_manifest_path = STEP_DIR / "freecad_manifest.json"
    fc_manifest_path.write_text(json.dumps({"cases": fc_cases}, indent=2), encoding="utf-8")
    fc_ok, fc_per_case, fc_raw_out = _run_freecad_oracle(fc_manifest_path)
    print(fc_raw_out)

    # Note: verify_minkowski_freecad.py truncates case names to 26 chars in its table!
    # Fail closed unless EVERY demo appears in FreeCAD's output with PASS + OK.
    matched_fc = 0
    for rec in records:
        key26 = rec["demo_id"][:26]
        fc_entry = fc_per_case.get(rec["demo_id"]) or fc_per_case.get(key26)
        rec["freecad_1_1_3"] = fc_entry
        if fc_entry and fc_entry.get("status") == "PASS" and fc_entry.get("check") == "OK":
            matched_fc += 1
    fc_strict_all_ok = bool(fc_ok and matched_fc == len(records))

    manifest = {
        "strict_verified_only": True,
        "strict_so_path": str(_build.ensure_strict_bridge_library()),
        "audit": audit_res,
        "verified_x64_stats": x64_stats,
        "freecad_all_pass": fc_strict_all_ok,
        "freecad_passed_count": matched_fc,
        "total_demos": len(records),
        "demos": records,
    }
    manifest_path = OUT_DIR / "manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    print(f"\nWrote manifest: {manifest_path}")
    print(f"Live verified x86-64 calls across strict families: total={x64_stats['total_calls']}")
    print(f"FreeCAD 1.1.3 strict BRepCheck+BOPCheck+Volume verified: {matched_fc}/{len(records)}")

    if not fc_strict_all_ok:
        print("ERROR: FreeCAD 1.1.3 strict oracle reported failures or missing rows!", file=sys.stderr)
        return 1
    print("\nALL 15 PORTED DEMOS PASSED STRICT VERIFIED-ONLY + FREECAD 1.1.3 BRepCheck/BOPCheck!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
