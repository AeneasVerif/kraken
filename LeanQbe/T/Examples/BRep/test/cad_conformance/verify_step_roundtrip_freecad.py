#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache-2.0 license as described in the file LICENSE.
"""Parallel FreeCAD 1.1.3 (`freecadcmd`) STEP round-trip verifier for the 2,178-test
multi-CAD conformance suite.

Usage (driver mode via python3):
  CAD_CONFORMANCE_DIR=/path/to/work_dir python3 verify_step_roundtrip_freecad.py [--workers 8] [--require-full]

Worker mode (invoked automatically under `freecadcmd` with FC_SHARD & FC_OUT env vars):
  FC_SHARD=shard.json FC_OUT=out.json freecadcmd verify_step_roundtrip_freecad.py
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile


def run_worker() -> None:
    import Part  # type: ignore

    shard_path = os.environ["FC_SHARD"]
    out_path = os.environ["FC_OUT"]
    items = json.load(open(shard_path))
    results = []
    for item in items:
        tid = item["id"]
        sp = item["step_file"]
        oc = item["oracle"]
        try:
            sh = Part.Shape()
            sh.read(sp)
            valid = bool(sh.isValid())
            vol = float(sh.Volume)
            area = float(sh.Area)
            bb = sh.optimalBoundingBox()
            fc_bb = [bb.XMin, bb.YMin, bb.ZMin, bb.XMax, bb.YMax, bb.ZMax]
            ov = float(oc["volume"])
            oa = float(oc["area"])
            obb = oc["bbox"]
            vtol = max(2e-3, 1.5e-2 * abs(ov))
            atol = max(5e-3, 1.5e-2 * abs(oa))
            v_ok = abs(vol - ov) <= vtol
            a_ok = abs(area - oa) <= atol
            max_bb = max(abs(fc_bb[i] - float(obb[i])) for i in range(6))
            scale_ref = max(1.0, max(abs(float(x)) for x in obb))
            b_ok = max_bb <= max(2e-2, 1.5e-2 * scale_ref)
            results.append({
                "id": tid,
                "kind": item["kind"],
                "valid": valid,
                "v_ok": v_ok,
                "a_ok": a_ok,
                "b_ok": b_ok,
                "vol_fc": vol,
                "vol_o": ov,
                "area_fc": area,
                "area_o": oa,
                "bb_err": max_bb,
                "n_solids": len(sh.Solids),
                "n_faces": len(sh.Faces),
            })
        except Exception as exc:
            results.append({"id": tid, "kind": item["kind"], "valid": False, "err": str(exc)})
    with open(out_path, "w") as f:
        json.dump(results, f)


def run_driver() -> None:
    scr = os.environ.get("CAD_CONFORMANCE_DIR", "/tmp/leanqbe_cad_conformance")
    n_workers = 8
    require_full = False
    for i, a in enumerate(sys.argv[1:]):
        if a == "--workers" and i + 2 < len(sys.argv):
            n_workers = max(1, int(sys.argv[i + 2]))
        elif a == "--require-full":
            require_full = True

    oracle = {r["id"]: r for r in (json.loads(l) for l in open(os.path.join(scr, "oracle_all.jsonl")))}
    eval_rows = [json.loads(l) for l in open(os.path.join(scr, "verified_eval_results.jsonl"))]
    items = [
        {"id": r["id"], "kind": r["kind"], "step_file": r["step_file"], "oracle": oracle[r["id"]]}
        for r in eval_rows
        if r.get("status") == "PASS" and r.get("step_ok") and r.get("step_file")
    ]
    if not items:
        print("No exported STEP files found; run run_verified_suite.py --export-steps first.", file=sys.stderr)
        sys.exit(2)

    this_script = os.path.abspath(__file__)
    all_res = []
    with tempfile.TemporaryDirectory(prefix="fc_rt_") as td:
        shards = [items[i::n_workers] for i in range(n_workers)]
        procs = []
        for idx, sh in enumerate(shards):
            if not sh:
                continue
            sp = os.path.join(td, f"shard_{idx}.json")
            op = os.path.join(td, f"out_{idx}.json")
            with open(sp, "w") as f:
                json.dump(sh, f)
            env = dict(os.environ, FC_SHARD=sp, FC_OUT=op, PYTHONDONTWRITEBYTECODE="1")
            procs.append((op, subprocess.Popen(
                ["freecadcmd", this_script], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env
            )))
        for op, proc in procs:
            out_s, err_s = proc.communicate()
            if proc.returncode != 0:
                print(
                    f"ERROR: freecadcmd worker exited {proc.returncode}: {err_s[:300] or out_s[:300]}",
                    file=sys.stderr,
                )
                sys.exit(1)
            if not os.path.exists(op):
                print(f"ERROR: freecadcmd worker did not write output shard {op}", file=sys.stderr)
                sys.exit(1)
            all_res.extend(json.load(open(op)))

    tot = len(all_res)
    if tot == 0 or tot != len(items):
        print(f"ERROR: audited {tot} STEP files, expected {len(items)}", file=sys.stderr)
        sys.exit(1)
    n_val = sum(1 for r in all_res if r.get("valid"))
    n_full = sum(1 for r in all_res if r.get("valid") and r.get("v_ok") and r.get("a_ok") and r.get("b_ok"))
    print(f"=== FREECAD 1.1.3 STEP ROUND-TRIP AUDIT ===")
    print(f"isValid(): {n_val}/{tot} ({100.0 * n_val / tot:.2f}%) | full vol+area+bbox: {n_full}/{tot} ({100.0 * n_full / tot:.2f}%)")
    for kind in ("polyhedral", "curved_analytic"):
        kr = [r for r in all_res if r["kind"] == kind]
        kv = sum(1 for r in kr if r.get("valid"))
        ka = sum(1 for r in kr if r.get("valid") and r.get("v_ok") and r.get("a_ok") and r.get("b_ok"))
        print(f"  {kind:16s}: isValid={kv}/{len(kr)} | full={ka}/{len(kr)}")
    if n_val != tot:
        sys.exit(1)
    if require_full and n_full != tot:
        sys.exit(1)


# FreeCAD's `freecadcmd <script.py>` executes the module with `__name__` set to the
# module basename (NOT `"__main__"`), so worker dispatch MUST live outside `__main__`.
if "FC_SHARD" in os.environ and "FC_OUT" in os.environ:
    run_worker()
elif __name__ == "__main__":
    run_driver()
