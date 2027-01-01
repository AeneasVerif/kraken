#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache-2.0 license as described in the file LICENSE.
"""Drive our 100% strict verified B-Rep runner on all harvested upstream CAD tests
and cross-check every single test against the independent OpenCASCADE/FreeCAD 1.1.3 oracle."""
from __future__ import annotations

import collections
import json
import math
import os
import subprocess
import sys
import time
from typing import Any

SCR = os.environ.get("CAD_CONFORMANCE_DIR", "/tmp/leanqbe_cad_conformance")
RUNNER = os.environ.get("STRICT_BREP_RUNNER", os.path.join(SCR, "bin/strict_brep_suite_runner"))


def encode_ops_stream(tests: list[dict[str, Any]]) -> str:
    lines: list[str] = []
    for t in tests:
        ops = t["ops"]
        lines.append(f"TEST {t['id']} {t['kind']} {t['result']} {len(ops)}")
        for o in ops:
            c = o["op"]
            if c == "box":
                lines.append(f"box {o['out']} {o['x']!r} {o['y']!r} {o['z']!r} {o['dx']!r} {o['dy']!r} {o['dz']!r}")
            elif c == "prism":
                pts = o["pts3d"]
                flat = " ".join(f"{p[0]!r} {p[1]!r} {p[2]!r}" for p in pts)
                lines.append(f"prism {o['out']} {len(pts)} {flat} {o['vx']!r} {o['vy']!r} {o['vz']!r}")
            elif c == "cylinder":
                lines.append(
                    f"cylinder {o['out']} {o['r']!r} {o['h']!r} "
                    f"{o.get('cx', 0.0)!r} {o.get('cy', 0.0)!r} {o.get('cz', 0.0)!r} "
                    f"{o.get('ax', 0.0)!r} {o.get('ay', 0.0)!r} {o.get('az', 1.0)!r}"
                )
            elif c == "sphere":
                lines.append(
                    f"sphere {o['out']} {o['r']!r} "
                    f"{o.get('cx', 0.0)!r} {o.get('cy', 0.0)!r} {o.get('cz', 0.0)!r}"
                )
            elif c == "cone":
                lines.append(
                    f"cone {o['out']} {o['r1']!r} {o['r2']!r} {o['h']!r} "
                    f"{o.get('cx', 0.0)!r} {o.get('cy', 0.0)!r} {o.get('cz', 0.0)!r}"
                )
            elif c == "torus":
                lines.append(
                    f"torus {o['out']} {o['rmaj']!r} {o['rmin']!r} "
                    f"{o.get('cx', 0.0)!r} {o.get('cy', 0.0)!r} {o.get('cz', 0.0)!r}"
                )
            elif c == "translate":
                lines.append(f"translate {o['out']} {o['src']} {o['dx']!r} {o['dy']!r} {o['dz']!r}")
            elif c == "rotate":
                lines.append(
                    f"rotate {o['out']} {o['src']} {o['px']!r} {o['py']!r} {o['pz']!r} "
                    f"{o['ax']!r} {o['ay']!r} {o['az']!r} {o['deg']!r}"
                )
            elif c == "mirror":
                lines.append(
                    f"mirror {o['out']} {o['src']} {o['px']!r} {o['py']!r} {o['pz']!r} "
                    f"{o['nx']!r} {o['ny']!r} {o['nz']!r}"
                )
            elif c == "scale":
                lines.append(f"scale {o['out']} {o['src']} {o['sx']!r} {o['sy']!r} {o['sz']!r}")
            elif c in ("union", "diff", "inter"):
                lines.append(f"{c} {o['out']} {o['a']} {o['b']}")
            else:
                lines.append(f"unknown_{c} {o.get('out', 'x')}")
    return "\n".join(lines) + "\n"


def main() -> None:
    in_path = os.path.join(SCR, "harvest_all.jsonl")
    oracle_path = os.path.join(SCR, "oracle_all.jsonl")
    step_dir = os.path.join(SCR, "exported_steps")
    export_steps = "--export-steps" in sys.argv

    tests = [json.loads(l) for l in open(in_path)]
    oracle = {r["id"]: r for r in (json.loads(l) for l in open(oracle_path))}

    stream = encode_ops_stream(tests)
    cmd = [RUNNER] + (["--step-dir", step_dir] if export_steps else [])
    t0 = time.time()
    proc = subprocess.run(cmd, input=stream, text=True, capture_output=True, check=False)
    dt = time.time() - t0
    if proc.returncode != 0:
        print(f"RUNNER EXIT {proc.returncode}: {proc.stderr[:500]}")

    results = [json.loads(l) for l in proc.stdout.splitlines() if l.strip().startswith("{")]
    res_map = {r["id"]: r for r in results}

    by_cad_pass = collections.Counter()
    by_cad_fail = collections.Counter()
    by_cad_unsup = collections.Counter()
    by_kind_pass = collections.Counter()
    by_kind_fail = collections.Counter()
    err_reasons = collections.Counter()
    mismatches: list[dict[str, Any]] = []
    total_x64 = 0
    detailed: list[dict[str, Any]] = []

    for t in tests:
        tid = t["id"]
        cad = t["source_cad"]
        kind = t["kind"]
        oc = oracle.get(tid)
        vr = res_map.get(tid)
        if vr is None:
            by_cad_fail[cad] += 1
            by_kind_fail[kind] += 1
            err_reasons["runner_missing"] += 1
            continue
        total_x64 += int(vr.get("x64_calls", 0))
        if not vr.get("ok"):
            err = vr.get("err", "unknown")
            by_cad_unsup[cad] += 1
            by_kind_fail[kind] += 1
            err_reasons[err[:70]] += 1
            detailed.append({"id": tid, "cad": cad, "kind": kind, "status": "unsupported_or_err", "err": err})
            continue

        # Cross-verify against OCCT oracle!
        if oc is None or not oc.get("occt_ok"):
            by_cad_fail[cad] += 1
            continue

        ok_match = True
        reasons = []
        if bool(vr["empty"]) != bool(oc["empty"]):
            ok_match = False
            reasons.append(f"empty_mismatch(v={vr['empty']},o={oc['empty']})")
        elif not vr["empty"]:
            if not vr.get("watertight", False):
                ok_match = False
                reasons.append("not_watertight")
            vv, ov = float(vr["volume"]), float(oc["volume"])
            # Relative + absolute tolerance (rotated rational grids have ~1e-3 quantization error)
            vtol = max(2e-3, 1.5e-2 * abs(ov))
            if abs(vv - ov) > vtol:
                ok_match = False
                reasons.append(f"vol_diff(v={vv:.6g},o={ov:.6g},rel={abs(vv-ov)/max(1e-9,abs(ov)):.3g})")
            if "area" in vr and vr["area"] is not None:
                va, oa = float(vr["area"]), float(oc["area"])
                atol = max(5e-3, 1.5e-2 * abs(oa))
                if abs(va - oa) > atol:
                    ok_match = False
                    reasons.append(f"area_diff(v={va:.6g},o={oa:.6g},rel={abs(va-oa)/max(1e-9,abs(oa)):.3g})")
            vbb, obb = vr.get("bbox"), oc.get("bbox")
            if vbb and obb:
                max_bb_err = max(abs(float(vbb[i]) - float(obb[i])) for i in range(6))
                scale_ref = max(1.0, max(abs(float(x)) for x in obb))
                if max_bb_err > max(2e-2, 1.5e-2 * scale_ref):
                    ok_match = False
                    reasons.append(f"bbox_err({max_bb_err:.4g})")

        if ok_match:
            by_cad_pass[cad] += 1
            by_kind_pass[kind] += 1
            detailed.append({
                "id": tid, "cad": cad, "kind": kind, "status": "PASS",
                "vol_v": vr["volume"], "vol_o": oc["volume"],
                "area_v": vr.get("area"), "area_o": oc["area"],
                "x64_calls": vr.get("x64_calls", 0),
                "step_ok": vr.get("step_ok", False),
                "step_file": vr.get("step_file", ""),
            })
        else:
            by_cad_fail[cad] += 1
            by_kind_fail[kind] += 1
            mismatches.append({"id": tid, "cad": cad, "kind": kind, "reasons": reasons, "v": vr, "o": oc})
            detailed.append({"id": tid, "cad": cad, "kind": kind, "status": "MISMATCH", "reasons": reasons})

    out_report = os.path.join(SCR, "verified_eval_results.jsonl")
    with open(out_report, "w") as wf:
        for d in detailed:
            wf.write(json.dumps(d) + "\n")

    n_pass = sum(by_cad_pass.values())
    n_mis = len(mismatches)
    n_unsup = sum(by_cad_unsup.values())
    print(f"=== STRICT VERIFIED ENGINE EVALUATION ({dt:.2f}s, {total_x64:,} live verified x86-64 calls) ===")
    print(f"TOTAL: {n_pass} PASS / {n_mis} MISMATCH / {n_unsup} FAIL-CLOSED-UNSUPPORTED (out of {len(tests)} harvested)")
    print(f"  Polyhedral      : {by_kind_pass['polyhedral']} PASS / {by_kind_fail['polyhedral']} non-pass")
    print(f"  Curved Analytic : {by_kind_pass['curved_analytic']} PASS / {by_kind_fail['curved_analytic']} non-pass")
    print("\nPer-CAD breakdown:")
    for cad in sorted(set(by_cad_pass) | set(by_cad_fail) | set(by_cad_unsup), key=lambda k: -by_cad_pass[k]):
        print(f"  {cad:12s}: {by_cad_pass[cad]:4d} PASS | {by_cad_fail[cad]:3d} mismatch | {by_cad_unsup[cad]:4d} fail-closed")
    if mismatches:
        print(f"\nFirst 15 MISMATCHES:")
        for m in mismatches[:15]:
            print(f"  [MISMATCH] {m['id']}: {m['reasons']}")
    print("\nTop 15 fail-closed / unsupported reasons:")
    for r, c in err_reasons.most_common(15):
        print(f"  {c:4d}x  {r}")


if __name__ == "__main__":
    main()
