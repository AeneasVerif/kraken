#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
Automated Delta-Minimizer (ddmin) for `brep_stateful_fuzzer` Failing Trace JSONs.

Given any failing trace JSON emitted by `brep_stateful_fuzzer` (e.g.,
`CERT_CAUGHT_PRODUCER_BUG`, `TIMEOUT_HANG`, `CRASH/ASAN`), systematically reduces:
  1. Trailing operations after the failing step;
  2. Redundant intermediate operations (classic Zeller ddmin + init promotion);
  3. Algebraic number fields (`PRIMITIVE_5` -> `Q`, rotations, `use_f64`, `f64_eps`);
  4. Rational coordinates & radii (denominator simplification + integer shrinking);
  5. Arc / revolve angles & array counts,
while strictly preserving the exact failure classification and normalized failure
signature. Emits BOTH a minimal standalone JSON trace and a self-contained C11
reproducer snippet ready for direct compilation or `gdb` debugging.
"""

from __future__ import annotations

import argparse
import copy
import json
import math
import os
import re
import subprocess
import sys
import tempfile
from typing import Any, Dict, List, Optional, Tuple


_NUM_RE = re.compile(r"-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?")
_STEP_PFX_RE = re.compile(r"^step \d+\s+")
_PAREN_COUNTS_RE = re.compile(r"\(F=\d+[^)]*\)")
_NAKED_HE_RE = re.compile(r"naked half-edge \d+ on face \d+")
_SHEET_RE = re.compile(r"on sheet \d+ \([^)]*\)")


def normalize_fail_signature(cls: str, reason: str, mode: str = "prefix") -> str:
    """Normalize failure reason so step/face/HE renumbering preserves the bug class."""
    r = (reason or "").strip()
    if mode == "class":
        return cls
    r = _STEP_PFX_RE.sub("step <K> ", r)
    r = _NAKED_HE_RE.sub("naked half-edge <H> on face <F>", r)
    r = _SHEET_RE.sub("on sheet <S>", r)
    r = _PAREN_COUNTS_RE.sub("(F=<N>)", r)
    if mode == "prefix":
        # Strip specific op/shape prefix before ':' when an oracle message follows,
        # OR keep normalized reason with volatile floats/ids abstracted.
        if ":" in r:
            lhs, rhs = r.split(":", 1)
            op_tok = lhs.strip().split("(")[0].strip()
            rhs_norm = _NUM_RE.sub("<N>", rhs.strip())
            return f"{cls} | {op_tok} | {rhs_norm}"
        return f"{cls} | {_NUM_RE.sub('<N>', r)}"
    # mode == "exact"
    return f"{cls} | {r}"


def run_replay(
    fuzzer_bin: str,
    trace_obj: Dict[str, Any],
    timeout_sec: int,
    tmp_dir: str,
) -> Tuple[str, int, str, Dict[str, Any]]:
    """Invoke `brep_stateful_fuzzer --replay` and parse REPLAY_RESULT_JSON."""
    probe_path = os.path.join(tmp_dir, "probe.json")
    with open(probe_path, "w", encoding="utf-8") as fh:
        json.dump(trace_obj, fh, separators=(",", ":"))
    cmd = [
        fuzzer_bin,
        "--replay",
        probe_path,
        "--out-dir",
        "",
        "--timeout-sec",
        str(timeout_sec),
    ]
    wall_to = max(timeout_sec + 4, 6) if timeout_sec > 0 else 30
    try:
        proc = subprocess.run(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=wall_to,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return "TIMEOUT_HANG", -1, f"replay exceeded {wall_to}s wall timeout", {}

    if proc.returncode < 0:
        return "CRASH/ASAN", -1, f"killed by signal {-proc.returncode}", {}

    for line in proc.stdout.splitlines():
        if line.startswith("REPLAY_RESULT_JSON:"):
            payload = line.split("REPLAY_RESULT_JSON:", 1)[1].strip()
            try:
                rec = json.loads(payload)
                return (
                    str(rec.get("classification", "UNKNOWN")),
                    int(rec.get("fail_step", -1)),
                    str(rec.get("fail_reason", "")),
                    rec,
                )
            except json.JSONDecodeError:
                pass
    if proc.returncode != 0:
        err_tail = (proc.stderr or proc.stdout).strip().splitlines()[-1:] or [""]
        return "CRASH/ASAN", -1, f"exit {proc.returncode}: {err_tail[0][:140]}", {}
    return "UNKNOWN", -1, "missing REPLAY_RESULT_JSON", {}


def ddmin_indices(
    indices: List[int],
    predicate,
) -> List[int]:
    """Classic Zeller ddmin over a list of removable indices; returns minimal subset."""
    cur = list(indices)
    n = 2
    while len(cur) >= 2:
        chunk_size = max(1, len(cur) // n)
        reduced = False
        # Try keeping single complement (dropping chunk i)
        i = 0
        while i < len(cur):
            cand = cur[:i] + cur[i + chunk_size :]
            if predicate(cand):
                cur = cand
                n = max(n - 1, 2)
                reduced = True
                break
            i += chunk_size
        if not reduced:
            if n >= len(cur):
                break
            n = min(len(cur), n * 2)
    if len(cur) == 1 and predicate([]):
        return []
    return cur


def _rv_candidates(rv: List[int]) -> List[List[int]]:
    """Generate progressively simpler rational candidates for [num, den]."""
    num, den = int(rv[0]), max(1, int(rv[1]))
    val = num / den
    cands: List[List[int]] = []
    seen = {(num, den)}

    def add(n: int, d: int) -> None:
        if d <= 0:
            return
        g = math.gcd(abs(n), d)
        if g > 1:
            n //= g
            d //= g
        if (n, d) not in seen:
            seen.add((n, d))
            cands.append([n, d])

    # 1. Zero & small canonical integers
    add(0, 1)
    r_int = int(round(val))
    add(r_int, 1)
    for k in (1, -1, 2, -2, 4, -4, 5, 10):
        if abs(k) < abs(val) or den > 1:
            add(k, 1)

    # 2. Simplify denominator while approximating val
    if den > 1:
        for d_try in (1, 2, 4, 10, 100, 1000, 10000):
            if d_try < den:
                add(int(round(val * d_try)), d_try)

    # 3. Shrink integer magnitude toward 0 by halving
    if den == 1 and abs(num) > 2:
        cur = num
        for _ in range(4):
            nxt = int(cur / 2)
            if nxt == cur:
                break
            add(nxt, 1)
            cur = nxt
    return cands


def minimize_trace(
    fuzzer_bin: str,
    orig_trace: Dict[str, Any],
    timeout_sec: int,
    match_mode: str,
    verbose: bool = False,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """Run multi-stage ddmin and return (minimized_trace, stats)."""
    stats = {"evals": 0, "orig_steps": len(orig_trace.get("steps", []))}
    with tempfile.TemporaryDirectory(prefix="csg_ddmin_") as tmp_dir:
        base_cls, base_step, base_reason, base_rec = run_replay(
            fuzzer_bin, orig_trace, timeout_sec, tmp_dir
        )
        stats["evals"] += 1
        if base_cls in ("VERIFIED_OK", "FAIL_CLOSED_UNSUPPORTED", "UNKNOWN"):
            raise RuntimeError(
                f"Baseline trace does not fail under replay: cls={base_cls} reason={base_reason}"
            )
        target_sig = normalize_fail_signature(base_cls, base_reason, match_mode)
        if verbose:
            print(f"[ddmin] Baseline: cls={base_cls} step={base_step} sig={target_sig}")

        best = copy.deepcopy(orig_trace)
        best_meta = {"cls": base_cls, "fail_step": base_step, "fail_reason": base_reason, "rec": base_rec}

        def reproduces(cand: Dict[str, Any]) -> bool:
            stats["evals"] += 1
            cls, fstep, freason, rec = run_replay(fuzzer_bin, cand, timeout_sec, tmp_dir)
            sig = normalize_fail_signature(cls, freason, match_mode)
            if sig == target_sig:
                best_meta["cls"] = cls
                best_meta["fail_step"] = fstep
                best_meta["fail_reason"] = freason
                best_meta["rec"] = rec
                return True
            return False

        # Stage A1: Truncate trailing steps strictly after fail_step
        steps = list(best["steps"])
        if 0 <= base_step < len(steps) - 1:
            cand = copy.deepcopy(best)
            cand["steps"] = steps[: base_step + 1]
            if reproduces(cand):
                best = cand
                if verbose:
                    print(f"[ddmin] Truncated suffix -> {len(best['steps'])} steps")

        # Stage A2: Try promoting a later binary-op step to step 0 (dropping earlier history!)
        changed = True
        while changed and len(best["steps"]) > 1:
            changed = False
            steps = best["steps"]
            for k in range(len(steps) - 1, 0, -1):
                if steps[k].get("op") in ("union", "intersect", "diff", "rdiff"):
                    cand = copy.deepcopy(best)
                    sub = copy.deepcopy(steps[k:])
                    sub[0]["op"] = "init"
                    cand["steps"] = sub
                    if reproduces(cand):
                        best = cand
                        changed = True
                        if verbose:
                            print(f"[ddmin] Promoted step {k} to init -> {len(best['steps'])} steps")
                        break

        # Stage A3: Zeller ddmin over intermediate steps 1..len-2 (and even last step if possible)
        if len(best["steps"]) > 2:
            fixed_head = best["steps"][0]
            fixed_tail = best["steps"][-1]
            middle = best["steps"][1:-1]

            def pred_mid(keep_idxs: List[int]) -> bool:
                cand = copy.deepcopy(best)
                cand["steps"] = [fixed_head] + [middle[i] for i in keep_idxs] + [fixed_tail]
                return reproduces(cand)

            min_mid = ddmin_indices(list(range(len(middle))), pred_mid)
            if len(min_mid) < len(middle):
                best["steps"] = [fixed_head] + [middle[i] for i in min_mid] + [fixed_tail]
                if verbose:
                    print(f"[ddmin] Intermediate ddmin -> {len(best['steps'])} steps")

        # Also try dropping trailing steps when fail_step < 0 (e.g., TIMEOUT_HANG/CRASH)
        while int(best_meta.get("fail_step", -1)) < 0 and len(best["steps"]) > 1:
            cand = copy.deepcopy(best)
            cand["steps"] = best["steps"][:-1]
            if reproduces(cand):
                best = cand
                if verbose:
                    print(f"[ddmin] Dropped trailing step (fail_step<0) -> {len(best['steps'])} steps")
            else:
                break

        # Also try dropping every single step individually (in case failing op is step 0!)
        if len(best["steps"]) == 2:
            cand1 = copy.deepcopy(best)
            cand1["steps"] = [best["steps"][0]]
            if reproduces(cand1):
                best = cand1
                if verbose:
                    print("[ddmin] Reduced to single init step!")

        # Re-truncate trailing steps if earlier step now triggers the exact same signature
        cur_fstep = int(best_meta.get("fail_step", -1))
        if 0 <= cur_fstep < len(best["steps"]) - 1:
            cand = copy.deepcopy(best)
            cand["steps"] = best["steps"][: cur_fstep + 1]
            if reproduces(cand):
                best = cand
                if verbose:
                    print(f"[ddmin] Post-ddmin suffix truncation -> {len(best['steps'])} steps")

        # Stage B: Simplify fields, rotations, float-snap flags, mirror include_orig, array counts
        for idx, st in enumerate(best["steps"]):
            sp = st.get("shape", {})
            for key, default_val in (
                ("field", "Q"),
                ("use_f64", False),
                ("f64_eps", 0.0),
                ("rot_mode", 0),
                ("rot_axis", 0),
                ("rot_deg15", 0),
            ):
                if sp.get(key) != default_val:
                    cand = copy.deepcopy(best)
                    cand["steps"][idx]["shape"][key] = default_val
                    if key == "rot_mode" and default_val == 0:
                        cand["steps"][idx]["shape"]["rot_axis"] = 0
                        cand["steps"][idx]["shape"]["rot_deg15"] = 0
                    if reproduces(cand):
                        best = cand
                        sp = best["steps"][idx]["shape"]

            if st.get("include_orig", False):
                cand = copy.deepcopy(best)
                cand["steps"][idx]["include_orig"] = False
                if reproduces(cand):
                    best = cand

            if st.get("op") in ("polar_array", "linear_array") and int(st.get("count", 2)) > 2:
                for c_try in (2, 3, 4):
                    if c_try < int(best["steps"][idx]["count"]):
                        cand = copy.deepcopy(best)
                        cand["steps"][idx]["count"] = c_try
                        if reproduces(cand):
                            best = cand
                            break

            # Simplify arc_deg for profile_arc / revolve
            if sp.get("kind") in ("profile_arc", "revolve"):
                cur_deg = float(sp.get("arc_deg", 360.0))
                for d_try in (90.0, 180.0, 45.0, 30.0, 60.0, 120.0, 360.0, float(round(cur_deg))):
                    if abs(d_try - cur_deg) > 1e-9:
                        cand = copy.deepcopy(best)
                        cand["steps"][idx]["shape"]["arc_deg"] = d_try
                        if reproduces(cand):
                            best = cand
                            cur_deg = d_try
                            break

        # Stage C: Coordinate & rational parameter shrinking
        for idx in range(len(best["steps"])):
            st = best["steps"][idx]
            sp = st["shape"]
            for rkey in ("x0", "y0", "z0", "x1", "y1", "z1", "r0", "r1", "cayley_t"):
                if rkey not in sp:
                    continue
                for rv_cand in _rv_candidates(sp[rkey]):
                    cand = copy.deepcopy(best)
                    cand["steps"][idx]["shape"][rkey] = rv_cand
                    if reproduces(cand):
                        best = cand
                        sp = best["steps"][idx]["shape"]
                        break

            # Simplify step-level p, n, param
            if st.get("op") in ("mirror", "polar_array", "linear_array", "transform"):
                for vec_key in ("p", "n"):
                    for comp in range(3):
                        for rv_cand in _rv_candidates(best["steps"][idx][vec_key][comp]):
                            cand = copy.deepcopy(best)
                            cand["steps"][idx][vec_key][comp] = rv_cand
                            if reproduces(cand):
                                best = cand
                                break
            if st.get("op", "").startswith("mink_"):
                for rv_cand in _rv_candidates(best["steps"][idx]["param"]):
                    cand = copy.deepcopy(best)
                    cand["steps"][idx]["param"] = rv_cand
                    if reproduces(cand):
                        best = cand
                        break

        # Final suffix truncation in case Stage B/C caused an earlier step to fail identically
        cur_fstep = int(best_meta.get("fail_step", -1))
        if 0 <= cur_fstep < len(best["steps"]) - 1:
            cand = copy.deepcopy(best)
            cand["steps"] = best["steps"][: cur_fstep + 1]
            if reproduces(cand):
                best = cand
                if verbose:
                    print(f"[ddmin] Final suffix truncation -> {len(best['steps'])} steps")

        best["classification"] = best_meta["cls"]
        best["fail_step"] = best_meta["fail_step"]
        best["fail_reason"] = best_meta["fail_reason"]
        best["minimized"] = {
            "original_steps": stats["orig_steps"],
            "minimized_steps": len(best["steps"]),
            "evals": stats["evals"],
            "signature": target_sig,
        }
        stats["min_steps"] = len(best["steps"])
        stats["signature"] = target_sig
        stats["final_cls"] = best_meta["cls"]
        stats["final_reason"] = best_meta["fail_reason"]
        return best, stats


def _sanitize_c_comment(text: Any) -> str:
    """Escape comment terminators and control newlines for safe C /* ... */ comments."""
    s = str(text or "").replace("\r", " ").replace("\n", " ")
    while "*/" in s:
        s = s.replace("*/", "* /")
    return s


def emit_c11_reproducer(trace: Dict[str, Any]) -> str:
    """Emit a standalone, compilable C11 reproducer snippet for a minimized trace."""
    seed = trace.get("seed", 0)
    cls = _sanitize_c_comment(trace.get("classification", "UNKNOWN"))
    reason = _sanitize_c_comment(trace.get("fail_reason", ""))
    steps = trace.get("steps", [])

    lines: List[str] = [
        "/*",
        " * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.",
        " * Released under Apache 2.0 license as described in the file LICENSE.",
        " *",
        f" * Auto-minimized standalone C11 reproducer (seed={seed}, steps={len(steps)}).",
        f" * Classification : {cls}",
        f" * Failure Reason : {reason}",
        " *",
        " * Build (from repo root):",
        " *   gcc -std=c11 -O2 -g -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 \\",
        " *     -ILeanQbe/T/Examples/BRep/runtime -ILeanQbe/T/Examples/BRep/test \\",
        " *     <this_file.c> /tmp/phase2_fuzz/obj/brep_exact_core.o \\",
        " *     /tmp/phase2_fuzz/obj/brep_profiles.o /tmp/phase2_fuzz/obj/brep_minkowski.o \\",
        " *     /tmp/phase2_fuzz/bin/verified_brep_pure_gpr_full_x64.o -o /tmp/phase2_fuzz/repro -lm",
        " */",
        "#define _POSIX_C_SOURCE 200809L",
        '#include "brep_stateful_fuzzer_ir.h"',
        "",
        "static bool repro_is_fail_closed_rc(u64 rc) {",
        "    return (rc == BREP_ERR_UNSUPPORTED || rc == BREP_ERR_DEGENERATE ||",
        "            rc == BREP_ERR_BUDGET || rc == BREP_ERR_CAPACITY);",
        "}",
        "",
        "static bool repro_shell_has_curved(const BrepShell *sh) {",
        "    for (u32 i = 0; i < sh->n_surfs; i++) {",
        "        if (sh->surfs[i].kind != BREP_SURF_PLANE) return true;",
        "    }",
        "    return false;",
        "}",
        "",
        "static bool repro_pt_same_mt(const double a[3], const double b[3]) {",
        "    double dx = a[0] - b[0], dy = a[1] - b[1], dz = a[2] - b[2];",
        "    return (dx * dx + dy * dy + dz * dz) < 1e-22;",
        "}",
        "",
        "static u32 repro_count_mt_piercings(const BrepMeshOut *m, u32 max_tris) {",
        "    u32 n = m->n_tris;",
        "    if (n == 0u || n > max_tris) return 0u;",
        "    typedef struct { double x0, x1, y0, y1, z0, z1; } Box;",
        "    Box *boxes = (Box *)malloc((size_t)n * sizeof(Box));",
        "    if (!boxes) return 0u;",
        "    for (u32 i = 0; i < n; i++) {",
        "        const BrepTri *t = &m->tris[i];",
        "        double x0 = fmin(t->a[0], fmin(t->b[0], t->c[0]));",
        "        double x1 = fmax(t->a[0], fmax(t->b[0], t->c[0]));",
        "        double y0 = fmin(t->a[1], fmin(t->b[1], t->c[1]));",
        "        double y1 = fmax(t->a[1], fmax(t->b[1], t->c[1]));",
        "        double z0 = fmin(t->a[2], fmin(t->b[2], t->c[2]));",
        "        double z1 = fmax(t->a[2], fmax(t->b[2], t->c[2]));",
        "        boxes[i] = (Box){ x0 - 1e-9, x1 + 1e-9, y0 - 1e-9, y1 + 1e-9, z0 - 1e-9, z1 + 1e-9 };",
        "    }",
        "    u32 hits = 0u;",
        "    for (u32 i = 0; i < n && hits == 0u; i++) {",
        "        const Box bi = boxes[i];",
        "        const BrepTri *ti = &m->tris[i];",
        "        const double *v[3] = { ti->a, ti->b, ti->c };",
        "        for (u32 j = 0; j < n && hits == 0u; j++) {",
        "            if (i == j) continue;",
        "            const Box bj = boxes[j];",
        "            if (bi.x1 < bj.x0 || bj.x1 < bi.x0 ||",
        "                bi.y1 < bj.y0 || bj.y1 < bi.y0 ||",
        "                bi.z1 < bj.z0 || bj.z1 < bi.z0) continue;",
        "            const BrepTri *tj = &m->tris[j];",
        "            double e1[3] = { tj->b[0] - tj->a[0], tj->b[1] - tj->a[1], tj->b[2] - tj->a[2] };",
        "            double e2[3] = { tj->c[0] - tj->a[0], tj->c[1] - tj->a[1], tj->c[2] - tj->a[2] };",
        "            double e1m = sqrt(e1[0]*e1[0] + e1[1]*e1[1] + e1[2]*e1[2]);",
        "            double e2m = sqrt(e2[0]*e2[0] + e2[1]*e2[1] + e2[2]*e2[2]);",
        "            for (int e = 0; e < 3; e++) {",
        "                const double *p0 = v[e], *p1 = v[(e + 1) % 3];",
        "                if (repro_pt_same_mt(p0, tj->a) || repro_pt_same_mt(p0, tj->b) || repro_pt_same_mt(p0, tj->c) ||",
        "                    repro_pt_same_mt(p1, tj->a) || repro_pt_same_mt(p1, tj->b) || repro_pt_same_mt(p1, tj->c)) continue;",
        "                double dir[3] = { p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2] };",
        "                double dm = sqrt(dir[0]*dir[0] + dir[1]*dir[1] + dir[2]*dir[2]);",
        "                double h[3] = { dir[1]*e2[2] - dir[2]*e2[1], dir[2]*e2[0] - dir[0]*e2[2], dir[0]*e2[1] - dir[1]*e2[0] };",
        "                double a = e1[0]*h[0] + e1[1]*h[1] + e1[2]*h[2];",
        "                if (fabs(a) < 1e-11 * e1m * e2m * dm + 1e-16) continue;",
        "                double f = 1.0 / a;",
        "                double s[3] = { p0[0] - tj->a[0], p0[1] - tj->a[1], p0[2] - tj->a[2] };",
        "                double u = f * (s[0]*h[0] + s[1]*h[1] + s[2]*h[2]);",
        "                if (u <= 1e-9 || u >= 1.0 - 1e-9) continue;",
        "                double q[3] = { s[1]*e1[2] - s[2]*e1[1], s[2]*e1[0] - s[0]*e1[2], s[0]*e1[1] - s[1]*e1[0] };",
        "                double vv = f * (dir[0]*q[0] + dir[1]*q[1] + dir[2]*q[2]);",
        "                if (vv <= 1e-9 || u + vv >= 1.0 - 1e-9) continue;",
        "                double t = f * (e2[0]*q[0] + e2[1]*q[1] + e2[2]*q[2]);",
        "                if (t > 1e-9 && t < 1.0 - 1e-9) { hits++; break; }",
        "            }",
        "        }",
        "    }",
        "    free(boxes);",
        "    return hits;",
        "}",
        "",
        "static bool verify_sheet_topo_x64(BrepCtx *ctx, const BrepShell *sh, char *err, size_t esz) {",
        "    if (sh->n_sheets == 0u) {",
        "        if (sh->n_faces == 0u) return true;",
        '        snprintf(err, esz, "sheet_topo fail: n_sheets=0 but n_faces=%u", sh->n_faces);',
        "        return false;",
        "    }",
        "    for (u32 i = 0; i < sh->n_surfs; i++) {",
        "        if (!sh->surfs[i].certified) {",
        '            snprintf(err, esz, "surf %u (kind=%d) uncertified", i, (int)sh->surfs[i].kind);',
        "            return false;",
        "        }",
        "    }",
        "    for (u32 s = 0; s < sh->n_sheets; s++) {",
        "        i32 chi = sh->sheets[s].euler_chi;",
        "        if (chi > 2 || (chi & 1) != 0) {",
        '            snprintf(err, esz, "sheet %u invalid Euler chi=%d", s, chi);',
        "            return false;",
        "        }",
        "        u32 n_he_s = 0u, l_tv = 0u, l_te = 0u, l_fa = 0u;",
        "        u32 *he_loc = (u32 *)malloc((sh->n_hes ? sh->n_hes : 1u) * sizeof(u32));",
        "        u32 *tv_loc = (u32 *)malloc((sh->n_tverts ? sh->n_tverts : 1u) * sizeof(u32));",
        "        u32 *te_loc = (u32 *)malloc((sh->n_tedges ? sh->n_tedges : 1u) * sizeof(u32));",
        "        u32 *fa_loc = (u32 *)malloc((sh->n_faces ? sh->n_faces : 1u) * sizeof(u32));",
        "        if (!he_loc || !tv_loc || !te_loc || !fa_loc) {",
        "            free(he_loc); free(tv_loc); free(te_loc); free(fa_loc);",
        '            snprintf(err, esz, "OOM in verify_sheet_topo_x64");',
        "            return false;",
        "        }",
        "        for (u32 i = 0; i < sh->n_hes; i++) he_loc[i] = UINT32_MAX;",
        "        for (u32 i = 0; i < sh->n_tverts; i++) tv_loc[i] = UINT32_MAX;",
        "        for (u32 i = 0; i < sh->n_tedges; i++) te_loc[i] = UINT32_MAX;",
        "        for (u32 i = 0; i < sh->n_faces; i++) fa_loc[i] = UINT32_MAX;",
        "        for (u32 f = 0; f < sh->n_faces; f++) if (sh->faces[f].sheet_id == s) fa_loc[f] = l_fa++;",
        "        for (u32 h = 0; h < sh->n_hes; h++) {",
        "            u32 f = sh->hes[h].face_id;",
        "            if (f < sh->n_faces && fa_loc[f] != UINT32_MAX) he_loc[h] = n_he_s++;",
        "        }",
        "        for (u32 v = 0; v < sh->n_tverts; v++) if (sh->tverts[v].sheet_id == s) tv_loc[v] = l_tv++;",
        "        for (u32 e = 0; e < sh->n_tedges; e++) {",
        "            u32 h0 = sh->tedges[e].he0;",
        "            if (h0 < sh->n_hes && he_loc[h0] != UINT32_MAX) te_loc[e] = l_te++;",
        "        }",
        "        BrepX64HalfEdge *shes = (BrepX64HalfEdge *)calloc(n_he_s ? n_he_s : 1u, sizeof(BrepX64HalfEdge));",
        "        if (!shes) {",
        "            free(he_loc); free(tv_loc); free(te_loc); free(fa_loc);",
        '            snprintf(err, esz, "OOM BrepX64HalfEdge");',
        "            return false;",
        "        }",
        "        for (u32 h = 0; h < sh->n_hes; h++) {",
        "            u32 lh = he_loc[h];",
        "            if (lh == UINT32_MAX) continue;",
        "            const BrepHalfEdge *src = &sh->hes[h];",
        "            shes[lh] = (BrepX64HalfEdge){",
        "                (src->src_topo_vert < sh->n_tverts) ? tv_loc[src->src_topo_vert] : UINT32_MAX,",
        "                (src->dst_topo_vert < sh->n_tverts) ? tv_loc[src->dst_topo_vert] : UINT32_MAX,",
        "                src->src_geom_vert, src->dst_geom_vert,",
        "                (src->topo_edge_id < sh->n_tedges) ? te_loc[src->topo_edge_id] : UINT32_MAX,",
        "                src->geom_curve_id,",
        "                (src->face_id < sh->n_faces) ? fa_loc[src->face_id] : UINT32_MAX,",
        "                (src->twin_he < sh->n_hes) ? he_loc[src->twin_he] : UINT32_MAX,",
        "                (src->next_he < sh->n_hes) ? he_loc[src->next_he] : UINT32_MAX,",
        "                (src->prev_he < sh->n_hes) ? he_loc[src->prev_he] : UINT32_MAX,",
        "                src->is_pole ? 1u : 0u, 0u",
        "            };",
        "        }",
        "        u64 rc = BREP_OK;",
        "#ifdef BREP_LINK_VERIFIED_X64",
        "        rc = leanqbe_brep_check_sheet_topo(",
        "            shes, (u64)n_he_s, (u64)l_tv, (u64)l_te, (u64)l_fa, (u64)sh->sheets[s].n_hole_rings);",
        "        brep_x64_stats_record(ctx, BREP_X64_FN_CHECK_SHEET_TOPO, BREP_X64_MOD_CERT_COND1);",
        "#else",
        "        (void)ctx;",
        "        if (n_he_s == 0u) rc = BREP_ERR_CERT_FAIL;",
        "        for (u32 h = 0; h < n_he_s && rc == BREP_OK; h++) {",
        "            if (shes[h].is_pole) continue;",
        "            u32 tw = shes[h].twin;",
        "            if (tw >= n_he_s || tw == h || shes[tw].twin != h) rc = BREP_ERR_CERT_FAIL;",
        "        }",
        "#endif",
        "        free(shes); free(he_loc); free(tv_loc); free(te_loc); free(fa_loc);",
        "        if (rc != BREP_OK) {",
        '            snprintf(err, esz, "x64_sheet_topo fail on sheet %u (H=%u V=%u E=%u F=%u R=%u)",',
        "                     s, n_he_s, l_tv, l_te, l_fa, sh->sheets[s].n_hole_rings);",
        "            return false;",
        "        }",
        "    }",
        "    return true;",
        "}",
        "",
        "static bool repro_verify_step(BrepCtx *ctx, const BrepShell *sh,",
        "                              bool is_bool, const BrepBoolWitness *wit,",
        "                              const BrepShell *shA, const BrepShell *shB,",
        "                              OpKind op, double vol_a, double vol_b,",
        "                              double *vol_out, char *err, size_t esz) {",
        "    *vol_out = 0.0;",
        "    if (is_bool && wit && shA && shB) {",
        "        BrepCertReport crep;",
        "        memset(&crep, 0, sizeof(crep));",
        "        u64 crc = brep_cert_check(ctx, &crep, wit, sh, shA, shB);",
        "        if (crc != BREP_OK ||",
        "            !crep.cond1_uv_partition_ok || !crep.cond2_cross_disjoint_ok ||",
        "            !crep.cond3_selection_bijection_ok || !crep.cond4_manifold_embedded_ok ||",
        "            !crep.cond5_infinity_orient_ok) {",
        '            snprintf(err, esz, "brep_cert_check rc=%s (%.180s)",',
        '                     rc_name(crc), crep.fail_reason[0] ? crep.fail_reason : "cond_fail");',
        "            return false;",
        "        }",
        "#ifdef BREP_LINK_VERIFIED_X64",
        "        if (!crep.verified_x64_active) {",
        '            snprintf(err, esz, "verified_x64_active=false");',
        "            return false;",
        "        }",
        "#endif",
        "    }",
        "    if (!verify_sheet_topo_x64(ctx, sh, err, esz)) return false;",
        "    double vsh = brep_shell_exact_volume(sh);",
        "    *vol_out = vsh;",
        "    if (!isfinite(vsh)) {",
        '        snprintf(err, esz, "exact_volume is non-finite");',
        "        return false;",
        "    }",
        "    if (sh->n_faces == 0u) {",
        "        if (sh->n_sheets != 0u || fabs(vsh) > 1e-9) {",
        '            snprintf(err, esz, "empty faces but sheets=%u vol=%.6g", sh->n_sheets, vsh);',
        "            return false;",
        "        }",
        "        bool forbid_empty =",
        "            (op == OP_INIT) ||",
        "            (op == OP_UNION && (vol_a > 0.0 || vol_b > 0.0)) ||",
        "            (op == OP_MIRROR) || (op == OP_POLAR_ARRAY) ||",
        "            (op == OP_LINEAR_ARRAY) || (op == OP_TRANSFORM) ||",
        "            (op == OP_MINK_DILATE) || (op == OP_MINK_CLOSE);",
        "        if (forbid_empty) {",
        '            snprintf(err, esz, "unexpected empty output shell for %s", op_name(op));',
        "            return false;",
        "        }",
        "        if (is_bool && (op == OP_DIFF || op == OP_RDIFF) &&",
        "            vol_a >= 0.0 && vol_b >= 0.0 && (vol_a > 0.0 || vol_b > 0.0)) {",
        "            bool curved = repro_shell_has_curved(sh) || (shA && repro_shell_has_curved(shA)) || (shB && repro_shell_has_curved(shB));",
        "            double vtol = curved ? fmax(0.08 * (vol_a + vol_b), 1.0) : fmax(1e-3 * (vol_a + vol_b), 1e-2);",
        "            double lo = (op == OP_DIFF) ? (fmax(0.0, vol_a - vol_b) - vtol) : (fmax(0.0, vol_b - vol_a) - vtol);",
        "            if (0.0 < lo) {",
        '                snprintf(err, esz, "%s empty output violates vol monotonicity: V=0 < %.4f",',
        '                         (op == OP_DIFF) ? "DIFF" : "RDIFF", lo);',
        "                return false;",
        "            }",
        "        }",
        "        return true;",
        "    }",
        "    if (vsh <= 0.0) {",
        '        snprintf(err, esz, "non-positive exact_volume=%.6g (F=%u S=%u)", vsh, sh->n_faces, sh->n_sheets);',
        "        return false;",
        "    }",
        "    BrepMeshOut mesh;",
        "    brep_mesh_init(&mesh);",
        "    u64 mrc = brep_export_mesh(ctx, &mesh, sh, 8u, 0ULL);",
        "    if (mrc != BREP_OK || mesh.n_tris == 0u) {",
        '        snprintf(err, esz, "brep_export_mesh failed rc=%s tris=%u", rc_name(mrc), mesh.n_tris);',
        "        brep_mesh_free(&mesh);",
        "        return false;",
        "    }",
        "    u64 wrc = brep_x64_verify_mesh_out_watertight(ctx, &mesh);",
        "    if (wrc != BREP_OK) {",
        '        snprintf(err, esz, "x64_mesh_watertight failed rc=%s (F=%u T=%u)", rc_name(wrc), sh->n_faces, mesh.n_tris);',
        "        brep_mesh_free(&mesh);",
        "        return false;",
        "    }",
        "    double vm = brep_mesh_signed_volume(&mesh);",
        "    if (!isfinite(vm) || vm <= 0.0) {",
        '        snprintf(err, esz, "non-positive mesh_volume=%.6g (exact=%.6g)", vm, vsh);',
        "        brep_mesh_free(&mesh);",
        "        return false;",
        "    }",
        "    bool curved = repro_shell_has_curved(sh) || (shA && repro_shell_has_curved(shA)) || (shB && repro_shell_has_curved(shB));",
        "    double mv_tol = curved ? fmax(0.20 * fabs(vsh), 1.0) : fmax(0.01 * fabs(vsh), 1e-2);",
        "    if (fabs(vm - vsh) > mv_tol) {",
        '        snprintf(err, esz, "mesh/exact volume mismatch (mesh=%.4f exact=%.4f)", vm, vsh);',
        "        brep_mesh_free(&mesh);",
        "        return false;",
        "    }",
        "    if (!curved && mesh.n_tris <= 600u) {",
        "        u32 hits = repro_count_mt_piercings(&mesh, 600u);",
        "        if (hits > 0u) {",
        '            snprintf(err, esz, "planar Moller-Trumbore self-intersection (%u piercing(s))", hits);',
        "            brep_mesh_free(&mesh);",
        "            return false;",
        "        }",
        "    }",
        "    brep_mesh_free(&mesh);",
        "    if (is_bool && vol_a > 0.0 && vol_b > 0.0) {",
        "        double vtol = curved ? fmax(0.08 * (vol_a + vol_b), 1.0) : fmax(1e-3 * (vol_a + vol_b), 1e-2);",
        "        if (op == OP_UNION) {",
        "            double lo = fmax(vol_a, vol_b) - vtol, hi = vol_a + vol_b + vtol;",
        "            if (vsh < lo || vsh > hi) {",
        '                snprintf(err, esz, "UNION vol monotonicity violation: V=%.4f not in [%.4f, %.4f]", vsh, lo, hi);',
        "                return false;",
        "            }",
        "        } else if (op == OP_INTERSECT) {",
        "            double hi = fmin(vol_a, vol_b) + vtol;",
        "            if (vsh > hi) {",
        '                snprintf(err, esz, "INTERSECT vol monotonicity violation: V=%.4f > %.4f", vsh, hi);',
        "                return false;",
        "            }",
        "        } else if (op == OP_DIFF) {",
        "            double lo = fmax(0.0, vol_a - vol_b) - vtol, hi = vol_a + vtol;",
        "            if (vsh < lo || vsh > hi) {",
        '                snprintf(err, esz, "DIFF vol monotonicity violation: V=%.4f not in [%.4f, %.4f]", vsh, lo, hi);',
        "                return false;",
        "            }",
        "        } else if (op == OP_RDIFF) {",
        "            double lo = fmax(0.0, vol_b - vol_a) - vtol, hi = vol_b + vtol;",
        "            if (vsh < lo || vsh > hi) {",
        '                snprintf(err, esz, "RDIFF vol monotonicity violation: V=%.4f not in [%.4f, %.4f]", vsh, lo, hi);',
        "                return false;",
        "            }",
        "        }",
        "    }",
        "    return true;",
        "}",
        "",
        "int main(void) {",
        "    BrepCtx ctx;",
        "    brep_ctx_init(&ctx, 0ULL);",
        "    BrepShell acc;",
        "    memset(&acc, 0, sizeof(acc));",
        "    double acc_vol = 0.0;",
        "    u64 rc = BREP_OK;",
        "",
    ]

    for idx, st in enumerate(steps):
        op = st.get("op", "init")
        bias = _sanitize_c_comment(st.get("bias", "general_overlap"))
        sp = st.get("shape", {})
        kind = _sanitize_c_comment(sp.get("kind", "box"))
        lines.append(f"    /* Step {idx}: op={_sanitize_c_comment(op)} bias={bias} shape={kind} */")
        lines.append("    {")
        lines.append("        ShapeSpec sp;")
        lines.append("        init_shape_defaults(&sp);")
        lines.append(f'        sp.kind = parse_shape_name("{sp.get("kind", "box")}");')
        lines.append(f'        sp.field = parse_field_name("{sp.get("field", "Q")}");')
        lines.append(f"        sp.subkind = {int(sp.get('subkind', 0))};")
        for rkey in ("x0", "y0", "z0", "x1", "y1", "z1", "r0", "r1", "cayley_t"):
            rv = sp.get(rkey, [0, 1])
            lines.append(f"        sp.{rkey} = rv_mk({int(rv[0])}LL, {int(rv[1])}LL);")
        lines.append(f"        sp.arc_deg = {float(sp.get('arc_deg', 360.0)):.12g};")
        lines.append(f"        sp.f64_eps = {float(sp.get('f64_eps', 0.0)):.12g};")
        lines.append(f"        sp.use_f64 = {'true' if sp.get('use_f64') else 'false'};")
        lines.append(
            f"        sp.rot_axis = {int(sp.get('rot_axis', 0))}; "
            f"sp.rot_mode = {int(sp.get('rot_mode', 0))}; "
            f"sp.rot_deg15 = {int(sp.get('rot_deg15', 0))};"
        )
        lines.append('        char oerr[256] = "";')
        lines.append("        double v_sh = 0.0;")

        if idx == 0 or op == "init":
            lines.append("        BrepShell next; memset(&next, 0, sizeof(next));")
            lines.append("        rc = build_shape(&sp, &next);")
            lines.append(
                f'        printf("step {idx} init -> rc=%s F=%u S=%u vol=%.6f\\n", '
                "rc_name(rc), next.n_faces, next.n_sheets, brep_shell_exact_volume(&next));"
            )
            lines.append(
                "        if (rc != BREP_OK) { brep_shell_free(&next); brep_shell_free(&acc); "
                "return repro_is_fail_closed_rc(rc) ? 1 : 10; }"
            )
            lines.append(
                "        if (!repro_verify_step(&ctx, &next, false, NULL, NULL, NULL, OP_INIT, "
                "0.0, 0.0, &v_sh, oerr, sizeof(oerr))) {"
            )
            lines.append(f'            fprintf(stderr, "step {idx} init ORACLE FAIL: %s\\n", oerr);')
            lines.append("            brep_shell_free(&next); brep_shell_free(&acc); return 10;")
            lines.append("        }")
            lines.append("        brep_shell_free(&acc); acc = next; acc_vol = v_sh;")
        elif op in ("union", "intersect", "diff", "rdiff"):
            bflag = {
                "union": "BREP_OP_UNION",
                "intersect": "BREP_OP_INTERSECTION",
                "diff": "BREP_OP_DIFFERENCE",
                "rdiff": "BREP_OP_DIFFERENCE",
            }[op]
            op_enum = {
                "union": "OP_UNION",
                "intersect": "OP_INTERSECT",
                "diff": "OP_DIFF",
                "rdiff": "OP_RDIFF",
            }[op]
            lines.append("        if (acc.n_faces == 0u) { brep_shell_free(&acc); return 0; }")
            lines.append("        BrepShell rhs, next; memset(&rhs, 0, sizeof(rhs)); memset(&next, 0, sizeof(next));")
            lines.append("        rc = build_shape(&sp, &rhs);")
            lines.append(
                "        if (rc != BREP_OK) { brep_shell_free(&rhs); brep_shell_free(&acc); "
                "return repro_is_fail_closed_rc(rc) ? 1 : 10; }"
            )
            lines.append("        double rhs_vol = 0.0;")
            lines.append(
                "        if (!repro_verify_step(&ctx, &rhs, false, NULL, NULL, NULL, OP_INIT, "
                "0.0, 0.0, &rhs_vol, oerr, sizeof(oerr))) {"
            )
            lines.append(f'            fprintf(stderr, "step {idx} rhs ORACLE FAIL: %s\\n", oerr);')
            lines.append("            brep_shell_free(&rhs); brep_shell_free(&acc); return 10;")
            lines.append("        }")
            lines.append("        BrepBoolWitness wit; brep_witness_init(&wit);")
            if op == "rdiff":
                lines.append("        const BrepShell *a_ptr = &rhs, *b_ptr = &acc;")
            else:
                lines.append("        const BrepShell *a_ptr = &acc, *b_ptr = &rhs;")
            lines.append(f"        rc = brep_boolean_exec(&ctx, &next, &wit, a_ptr, b_ptr, {bflag});")
            lines.append(
                f'        printf("step {idx} {op} -> exec=%s F=%u S=%u vol=%.6f\\n", '
                "rc_name(rc), next.n_faces, next.n_sheets, brep_shell_exact_volume(&next));"
            )
            lines.append("        if (rc != BREP_OK) {")
            lines.append("            brep_witness_free(&wit); brep_shell_free(&next); brep_shell_free(&rhs); brep_shell_free(&acc);")
            lines.append("            return repro_is_fail_closed_rc(rc) ? 1 : 10;")
            lines.append("        }")
            lines.append(
                f"        bool ok = repro_verify_step(&ctx, &next, true, &wit, a_ptr, b_ptr, {op_enum}, "
                "acc_vol, rhs_vol, &v_sh, oerr, sizeof(oerr));"
            )
            lines.append("        brep_witness_free(&wit); brep_shell_free(&rhs);")
            lines.append("        brep_shell_free(&acc); acc = next; acc_vol = v_sh;")
            lines.append("        if (!ok) {")
            lines.append(f'            fprintf(stderr, "step {idx} {op} ORACLE FAIL: %s\\n", oerr);')
            lines.append("            brep_shell_free(&acc); return 10;")
            lines.append("        }")
        else:
            p = st.get("p", [[0, 1], [0, 1], [0, 1]])
            n = st.get("n", [[1, 1], [0, 1], [0, 1]])
            param = st.get("param", [1, 2])
            cnt = int(st.get("count", 2))
            fl = int(st.get("flags", 0))
            inc = "true" if st.get("include_orig") else "false"
            op_enum = {
                "mirror": "OP_MIRROR",
                "polar_array": "OP_POLAR_ARRAY",
                "linear_array": "OP_LINEAR_ARRAY",
                "transform": "OP_TRANSFORM",
                "mink_dilate": "OP_MINK_DILATE",
                "mink_open": "OP_MINK_OPEN",
                "mink_close": "OP_MINK_CLOSE",
                "mink_shell": "OP_MINK_SHELL",
            }.get(op, "OP_TRANSFORM")
            lines.append("        if (acc.n_faces == 0u) { brep_shell_free(&acc); return 0; }")
            lines.append("        BrepShell next; memset(&next, 0, sizeof(next));")
            if op in ("mirror", "polar_array"):
                lines.append(
                    f"        BrepBigRat p[3] = {{ br_from_rv(rv_mk({int(p[0][0])}LL,{int(p[0][1])}LL)), "
                    f"br_from_rv(rv_mk({int(p[1][0])}LL,{int(p[1][1])}LL)), br_from_rv(rv_mk({int(p[2][0])}LL,{int(p[2][1])}LL)) }};"
                )
                lines.append(
                    f"        BrepBigRat n[3] = {{ br_from_rv(rv_mk({int(n[0][0])}LL,{int(n[0][1])}LL)), "
                    f"br_from_rv(rv_mk({int(n[1][0])}LL,{int(n[1][1])}LL)), br_from_rv(rv_mk({int(n[2][0])}LL,{int(n[2][1])}LL)) }};"
                )
                if op == "mirror":
                    lines.append(f"        rc = brep_make_mirror_plane_rat(&ctx, &next, &acc, p, n, {inc}, {fl}ULL);")
                else:
                    lines.append(f"        rc = brep_make_polar_array_n_rat(&ctx, &next, &acc, p, n, {cnt}u, {fl}ULL);")
                lines.append("        for (int c = 0; c < 3; c++) { br_clear(&p[c]); br_clear(&n[c]); }")
            elif op == "linear_array":
                lines.append(
                    f"        BrepBigRat p[3] = {{ br_from_rv(rv_mk({int(p[0][0])}LL,{int(p[0][1])}LL)), "
                    f"br_from_rv(rv_mk({int(p[1][0])}LL,{int(p[1][1])}LL)), br_from_rv(rv_mk({int(p[2][0])}LL,{int(p[2][1])}LL)) }};"
                )
                lines.append(f"        rc = brep_make_linear_array_rat(&ctx, &next, &acc, {cnt}u, p, {fl}ULL);")
                lines.append("        for (int c = 0; c < 3; c++) br_clear(&p[c]);")
            elif op in ("mink_dilate", "mink_open", "mink_close", "mink_shell"):
                lines.append(f"        BrepBigRat pr = br_from_rv(rv_mk({int(param[0])}LL, {int(param[1])}LL));")
                lines.append("        BrepMinkowskiReport mrep; memset(&mrep, 0, sizeof(mrep));")
                if op == "mink_dilate":
                    lines.append("        rc = brep_minkowski_dilate_rat(&ctx, &next, &acc, pr, &mrep);")
                elif op == "mink_open":
                    lines.append("        rc = brep_minkowski_open_rat(&ctx, &next, &acc, pr, &mrep);")
                elif op == "mink_close":
                    lines.append("        rc = brep_minkowski_close_rat(&ctx, &next, &acc, pr, &mrep);")
                else:
                    lines.append(f"        rc = brep_minkowski_shell_rat(&ctx, &next, &acc, pr, (BrepMinkShellOpenFace){fl}, &mrep);")
                lines.append("        br_clear(&pr);")
            else:
                lines.append(
                    f"        RatVal tr[3] = {{ rv_mk({int(p[0][0])}LL,{int(p[0][1])}LL), "
                    f"rv_mk({int(p[1][0])}LL,{int(p[1][1])}LL), rv_mk({int(p[2][0])}LL,{int(p[2][1])}LL) }};"
                )
                lines.append("        rc = apply_rigid_xform(&next, &acc, sp.rot_axis, sp.rot_mode, sp.rot_deg15, sp.cayley_t, tr, sp.field);")
            lines.append(
                f'        printf("step {idx} {op} -> rc=%s F=%u S=%u vol=%.6f\\n", '
                "rc_name(rc), next.n_faces, next.n_sheets, brep_shell_exact_volume(&next));"
            )
            lines.append("        if (rc != BREP_OK) {")
            lines.append("            brep_shell_free(&next); brep_shell_free(&acc);")
            lines.append("            return repro_is_fail_closed_rc(rc) ? 1 : 10;")
            lines.append("        }")
            lines.append(
                f"        bool ok = repro_verify_step(&ctx, &next, false, NULL, NULL, NULL, {op_enum}, "
                "acc_vol, 0.0, &v_sh, oerr, sizeof(oerr));"
            )
            lines.append("        brep_shell_free(&acc); acc = next; acc_vol = v_sh;")
            lines.append("        if (!ok) {")
            lines.append(f'            fprintf(stderr, "step {idx} {op} ORACLE FAIL: %s\\n", oerr);')
            lines.append("            brep_shell_free(&acc); return 10;")
            lines.append("        }")
        lines.append("    }")
        lines.append("")

    lines.append("    (void)acc_vol;")
    lines.append("    brep_shell_free(&acc);")
    lines.append("    return 0;")
    lines.append("}")
    lines.append("")
    return "\n".join(lines)


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Delta-minimize a failing brep_stateful_fuzzer trace JSON.")
    ap.add_argument("trace", help="Path to failing seed trace JSON")
    ap.add_argument(
        "--fuzzer",
        default="/tmp/phase2_fuzz/bin/brep_stateful_fuzzer_x64",
        help="Path to compiled brep_stateful_fuzzer binary",
    )
    ap.add_argument("--out-json", default="", help="Output path for minimized trace JSON")
    ap.add_argument("--out-c", default="", help="Output path for standalone C11 reproducer")
    ap.add_argument("--timeout-sec", type=int, default=8, help="Per-replay timeout seconds")
    ap.add_argument(
        "--match-mode",
        choices=("prefix", "exact", "class"),
        default="prefix",
        help="Failure signature preservation mode (default: prefix)",
    )
    ap.add_argument("--verbose", action="store_true", help="Print ddmin progress")
    args = ap.parse_args(argv)

    if not os.path.isfile(args.fuzzer):
        print(f"ERROR: fuzzer binary not found: {args.fuzzer}", file=sys.stderr)
        return 2
    if not os.path.isfile(args.trace):
        print(f"ERROR: trace JSON not found: {args.trace}", file=sys.stderr)
        return 2

    with open(args.trace, "r", encoding="utf-8") as fh:
        orig_trace = json.load(fh)

    stem = os.path.splitext(args.trace)[0]
    out_json = args.out_json or f"{stem}.min.json"
    out_c = args.out_c or f"{stem}.min.c"

    try:
        min_trace, stats = minimize_trace(
            args.fuzzer, orig_trace, args.timeout_sec, args.match_mode, verbose=args.verbose
        )
    except Exception as exc:
        print(f"ERROR: minimization failed: {exc}", file=sys.stderr)
        return 1

    os.makedirs(os.path.dirname(os.path.abspath(out_json)), exist_ok=True)
    with open(out_json, "w", encoding="utf-8") as fh:
        json.dump(min_trace, fh, indent=2)
        fh.write("\n")

    c_src = emit_c11_reproducer(min_trace)
    os.makedirs(os.path.dirname(os.path.abspath(out_c)), exist_ok=True)
    with open(out_c, "w", encoding="utf-8") as fh:
        fh.write(c_src)

    print(
        f"[MINIMIZED] {os.path.basename(args.trace)} | "
        f"steps {stats['orig_steps']} -> {stats['min_steps']} ({stats['evals']} evals) | "
        f"{stats['final_cls']} | {stats['final_reason']}"
    )
    print(f"  JSON -> {out_json}")
    print(f"  C11  -> {out_c}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
