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


def emit_c11_reproducer(trace: Dict[str, Any]) -> str:
    """Emit a standalone, compilable C11 reproducer snippet for a minimized trace."""
    seed = trace.get("seed", 0)
    cls = trace.get("classification", "UNKNOWN")
    reason = trace.get("fail_reason", "")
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
        " *     /tmp/phase2_fuzz/verified_brep_pure_gpr_full_x64.o -o /tmp/phase2_fuzz/repro -lm",
        " */",
        "#define _POSIX_C_SOURCE 200809L",
        '#include "brep_stateful_fuzzer_ir.h"',
        "",
        "int main(void) {",
        "    BrepCtx ctx;",
        "    brep_ctx_init(&ctx, 0ULL);",
        "    BrepShell acc;",
        "    memset(&acc, 0, sizeof(acc));",
        "    u64 rc = BREP_OK;",
        "",
    ]

    for idx, st in enumerate(steps):
        op = st.get("op", "init")
        bias = st.get("bias", "general_overlap")
        sp = st.get("shape", {})
        lines.append(f"    /* Step {idx}: op={op} bias={bias} shape={sp.get('kind', 'box')} */")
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

        if idx == 0 or op == "init":
            lines.append("        rc = build_shape(&sp, &acc);")
            lines.append(
                f'        printf("step {idx} init -> rc=%s F=%u S=%u vol=%.6f\\n", '
                "rc_name(rc), acc.n_faces, acc.n_sheets, brep_shell_exact_volume(&acc));"
            )
            lines.append("        if (rc != BREP_OK) { brep_shell_free(&acc); return 1; }")
        elif op in ("union", "intersect", "diff", "rdiff"):
            bflag = {
                "union": "BREP_OP_UNION",
                "intersect": "BREP_OP_INTERSECTION",
                "diff": "BREP_OP_DIFFERENCE",
                "rdiff": "BREP_OP_DIFFERENCE",
            }[op]
            lines.append("        BrepShell rhs, next; memset(&rhs, 0, sizeof(rhs)); memset(&next, 0, sizeof(next));")
            lines.append("        rc = build_shape(&sp, &rhs);")
            lines.append("        if (rc != BREP_OK) { brep_shell_free(&rhs); brep_shell_free(&acc); return 1; }")
            lines.append("        BrepBoolWitness wit; brep_witness_init(&wit);")
            if op == "rdiff":
                lines.append(f"        rc = brep_boolean_exec(&ctx, &next, &wit, &rhs, &acc, {bflag});")
            else:
                lines.append(f"        rc = brep_boolean_exec(&ctx, &next, &wit, &acc, &rhs, {bflag});")
            lines.append("        BrepCertReport crep; memset(&crep, 0, sizeof(crep));")
            if op == "rdiff":
                lines.append("        u64 crc = (rc == BREP_OK) ? brep_cert_check(&ctx, &crep, &wit, &next, &rhs, &acc) : rc;")
            else:
                lines.append("        u64 crc = (rc == BREP_OK) ? brep_cert_check(&ctx, &crep, &wit, &next, &acc, &rhs) : rc;")
            lines.append("        BrepMeshOut mesh; brep_mesh_init(&mesh);")
            lines.append("        u64 mrc = (rc == BREP_OK && next.n_faces > 0u) ? brep_export_mesh(&ctx, &mesh, &next, 8u, 0ULL) : BREP_OK;")
            lines.append("        u64 wrc = (mrc == BREP_OK && mesh.n_tris > 0u) ? brep_x64_verify_mesh_out_watertight(&ctx, &mesh) : mrc;")
            lines.append(
                f'        printf("step {idx} {op} -> exec=%s cert=%s(%s) wt=%s F=%u S=%u vol=%.6f\\n", '
                "rc_name(rc), rc_name(crc), crep.fail_reason, rc_name(wrc), "
                "next.n_faces, next.n_sheets, brep_shell_exact_volume(&next));"
            )
            lines.append("        brep_mesh_free(&mesh); brep_witness_free(&wit); brep_shell_free(&rhs);")
            lines.append("        brep_shell_free(&acc); acc = next;")
            lines.append("        if (rc != BREP_OK || crc != BREP_OK || wrc != BREP_OK) { brep_shell_free(&acc); return 10; }")
        else:
            p = st.get("p", [[0, 1], [0, 1], [0, 1]])
            n = st.get("n", [[1, 1], [0, 1], [0, 1]])
            param = st.get("param", [1, 2])
            cnt = int(st.get("count", 2))
            fl = int(st.get("flags", 0))
            inc = "true" if st.get("include_orig") else "false"
            lines.append("        BrepShell next; memset(&next, 0, sizeof(next));")
            lines.append(
                f"        BrepBigRat p[3] = {{ br_from_rv(rv_mk({p[0][0]}LL,{p[0][1]}LL)), "
                f"br_from_rv(rv_mk({p[1][0]}LL,{p[1][1]}LL)), br_from_rv(rv_mk({p[2][0]}LL,{p[2][1]}LL)) }};"
            )
            lines.append(
                f"        BrepBigRat n[3] = {{ br_from_rv(rv_mk({n[0][0]}LL,{n[0][1]}LL)), "
                f"br_from_rv(rv_mk({n[1][0]}LL,{n[1][1]}LL)), br_from_rv(rv_mk({n[2][0]}LL,{n[2][1]}LL)) }};"
            )
            lines.append(f"        BrepBigRat pr = br_from_rv(rv_mk({param[0]}LL, {param[1]}LL));")
            lines.append("        BrepMinkowskiReport mrep; memset(&mrep, 0, sizeof(mrep));")
            if op == "mirror":
                lines.append(f"        rc = brep_make_mirror_plane_rat(&ctx, &next, &acc, p, n, {inc}, {fl}ULL);")
            elif op == "polar_array":
                lines.append(f"        rc = brep_make_polar_array_n_rat(&ctx, &next, &acc, p, n, {cnt}u, {fl}ULL);")
            elif op == "linear_array":
                lines.append(f"        rc = brep_make_linear_array_rat(&ctx, &next, &acc, {cnt}u, p, {fl}ULL);")
            elif op == "mink_dilate":
                lines.append("        rc = brep_minkowski_dilate_rat(&ctx, &next, &acc, pr, &mrep);")
            elif op == "mink_open":
                lines.append("        rc = brep_minkowski_open_rat(&ctx, &next, &acc, pr, &mrep);")
            elif op == "mink_close":
                lines.append("        rc = brep_minkowski_close_rat(&ctx, &next, &acc, pr, &mrep);")
            elif op == "mink_shell":
                lines.append(f"        rc = brep_minkowski_shell_rat(&ctx, &next, &acc, pr, (BrepMinkShellOpenFace){fl}, &mrep);")
            else:
                lines.append("        RatVal tr[3] = { rv_mk(0,1), rv_mk(0,1), rv_mk(0,1) };")
                lines.append("        rc = apply_rigid_xform(&next, &acc, sp.rot_axis, sp.rot_mode, sp.rot_deg15, sp.cayley_t, tr, sp.field);")
            lines.append("        for (int c = 0; c < 3; c++) { br_clear(&p[c]); br_clear(&n[c]); } br_clear(&pr);")
            lines.append("        BrepMeshOut mesh; brep_mesh_init(&mesh);")
            lines.append("        u64 mrc = (rc == BREP_OK && next.n_faces > 0u) ? brep_export_mesh(&ctx, &mesh, &next, 8u, 0ULL) : BREP_OK;")
            lines.append("        u64 wrc = (mrc == BREP_OK && mesh.n_tris > 0u) ? brep_x64_verify_mesh_out_watertight(&ctx, &mesh) : mrc;")
            lines.append(
                f'        printf("step {idx} {op} -> rc=%s wt=%s F=%u S=%u vol=%.6f\\n", '
                "rc_name(rc), rc_name(wrc), next.n_faces, next.n_sheets, brep_shell_exact_volume(&next));"
            )
            lines.append("        brep_mesh_free(&mesh); brep_shell_free(&acc); acc = next;")
            lines.append("        if (rc != BREP_OK || wrc != BREP_OK) { brep_shell_free(&acc); return 10; }")
        lines.append("    }")
        lines.append("")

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
        default="/tmp/phase2_fuzz/brep_stateful_fuzzer_x64",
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
