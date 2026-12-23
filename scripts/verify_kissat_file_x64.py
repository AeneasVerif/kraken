#!/usr/bin/env python3
"""Standalone Milestone-4 x86-64 KernelV4Repo Kissat-file survey & verifier CLI.

Usage:
  python3 scripts/verify_kissat_file_x64.py --survey
  python3 scripts/verify_kissat_file_x64.py --file bv_decide_qbe/BvDecideQbeTest/UnitTest.lean
  python3 scripts/verify_kissat_file_x64.py --verify-suite

All Lean invocations run inside `leanqbe-builds.slice` via `scripts/common.sh` /
`scripts/build_bounded.sh`.
"""

from __future__ import annotations

import argparse
import os
import pathlib
import re
import subprocess
import sys
import tempfile

MAX_WORK_CAP_BYTES = 16 * 1024 * 1024  # KernelV4Repo 16 MiB Kissat .data.rel.ro cap


def repo_root() -> pathlib.Path:
    return pathlib.Path(__file__).resolve().parent.parent


def classify_lean_file(path: pathlib.Path) -> dict:
    txt = path.read_text(encoding="utf-8", errors="replace")
    pub_txt = txt.split("\nmeta section")[0].split("\npublic meta section")[0]
    blocks = re.split(r"(?m)^(?=(?:private\s+|public\s+)?theorem\s+)", pub_txt)
    kissat_thms: list[str] = []
    cut_thms: list[str] = []
    arisca_thms: list[str] = []
    cec_thms: list[str] = []
    pure_thms: list[str] = []
    for blk in blocks[1:]:
        m = re.match(r"(?:private\s+|public\s+)?theorem\s+([A-Za-z0-9_']+)", blk)
        if not m:
            continue
        nm = m.group(1)
        head = blk[:600]
        if any(k in head for k in ("cec_decide", "cec := true", "cec := some true")):
            cec_thms.append(nm)
        elif any(
            k in head
            for k in (
                "arisca_wasm_decide",
                "arisca := true",
                "arisca := some true",
                "ariscaProbeMs",
            )
        ):
            arisca_thms.append(nm)
        elif "bv_cut_qbe" in head:
            cut_thms.append(nm)
        elif "bv_decide_qbe" in head:
            kissat_thms.append(nm)
        else:
            pure_thms.append(nm)
    has_meta_probe = bool(
        re.search(r"\b(?:bvDecideQbe|bvCutQbe|solveBVProg|bv_solve_bytes_buf)\b", txt)
    )
    has_unsafe = bool(re.search(r"\bunsafe\b", txt))
    return {
        "path": str(path),
        "lines": len(txt.splitlines()),
        "kissat": kissat_thms,
        "cut": cut_thms,
        "arisca": arisca_thms,
        "cec": cec_thms,
        "pure": pure_thms,
        "meta_probe": has_meta_probe,
        "has_unsafe": has_unsafe,
    }


def cmd_survey(root: pathlib.Path) -> int:
    print("=== Milestone-4 Repo-Wide Kissat-File Survey (KernelV4Repo 16 MiB x86-64) ===")
    bvdq_tests = sorted((root / "bv_decide_qbe" / "BvDecideQbeTest").glob("*.lean"))
    print(
        f"{'File':36s} {'LOC':>5s} {'Kissat':>6s} {'Cut':>4s} "
        f"{'ARiSCA':>6s} {'CEC':>4s} {'Pure':>4s} {'Meta':>4s} {'Unsafe':>6s}"
    )
    print("-" * 86)
    tot_k = tot_c = 0
    for f in bvdq_tests:
        info = classify_lean_file(f)
        tot_k += len(info["kissat"])
        tot_c += len(info["cut"])
        print(
            f"{f.name:36s} {info['lines']:5d} {len(info['kissat']):6d} {len(info['cut']):4d} "
            f"{len(info['arisca']):6d} {len(info['cec']):4d} {len(info['pure']):4d} "
            f"{int(info['meta_probe']):4d} {int(info['has_unsafe']):6d}"
        )
    print("-" * 86)
    print(f"BvDecideQbeTest totals: {len(bvdq_tests)} files, {tot_k} bv_decide_qbe thms, "
          f"{tot_c} bv_cut_qbe thms")
    bridge = root / "LeanQbeTest" / "T" / "BvSolveInKernelBridgeTest.lean"
    if bridge.is_file():
        binfo = classify_lean_file(bridge)
        print(f"LeanQbeTest bridge: {bridge.name} ({binfo['lines']} LOC, "
              f"{len(binfo['pure'])} 0-hyp/generic theorems, <= std3)")
    return 0


def run_in_slice(root: pathlib.Path, cmd_bash: str) -> subprocess.CompletedProcess[str]:
    wrapper = (
        f"set -euo pipefail; cd {root}; "
        "source scripts/common.sh; "
        'leanqbe_export_lake_cache "$PWD"; '
        "RUN_SCOPE=(); "
        'build_cgroup_cmd RUN_SCOPE "18G" "" leanqbe-builds.slice -- env; '
        f"{cmd_bash}"
    )
    return subprocess.run(
        ["bash", "-c", wrapper], text=True, capture_output=True, check=False
    )


def module_name_of_file(root: pathlib.Path, file_path: pathlib.Path) -> tuple[str, str] | None:
    rel = file_path.resolve().relative_to(root.resolve())
    parts = list(rel.parts)
    if len(parts) >= 2 and parts[0] == "bv_decide_qbe" and parts[-1].endswith(".lean"):
        mod = ".".join(parts[1:-1] + [parts[-1][:-5]])
        return ("bv_decide_qbe", mod)
    if parts[-1].endswith(".lean"):
        mod = ".".join(parts[:-1] + [parts[-1][:-5]])
        return ("root", mod)
    return None


def cmd_inspect_file(root: pathlib.Path, file_arg: str) -> int:
    fp = pathlib.Path(file_arg)
    if not fp.is_absolute():
        fp = (root / fp).resolve()
    if not fp.is_file():
        print(f"ERROR: file not found: {fp}", file=sys.stderr)
        return 2
    info = classify_lean_file(fp)
    print(f"=== Inspecting {fp.relative_to(root)} ===")
    print(
        f"  LOC={info['lines']} kissat_thms={len(info['kissat'])} "
        f"cut_thms={len(info['cut'])} arisca_thms={len(info['arisca'])} "
        f"cec_thms={len(info['cec'])} pure_thms={len(info['pure'])}"
    )
    mod_info = module_name_of_file(root, fp)
    if mod_info is None:
        print("  (not a Lean module path)")
        return 0
    pkg, mod = mod_info
    mod_rel = f"{mod.replace('.', '/')}.olean"
    olean = (
        root / "bv_decide_qbe" / ".lake" / "build" / "lib" / "lean" / mod_rel
        if pkg == "bv_decide_qbe"
        else root / ".lake" / "build" / "lib" / "lean" / mod_rel
    )
    if not olean.is_file():
        print(f"  NOTE: prebuilt .olean not present ({olean}); static survey complete.")
        return 0

    lean_src = f"""
import {mod}
import BvDecideQbe.BvSolveBridge
import BvDecideQbe.Encode
import BvDecideQbe.FFI
import LeanQbe.T.Examples.Native.BvSolveInKernelBridge

open Lean BvDecideQbe LeanQbe.T.Examples.Native.BvSolveInKernelBridge

private partial def findPacked (e : Expr) (seen : Std.HashSet Expr)
    (acc : Array (Nat × Nat)) : Std.HashSet Expr × Array (Nat × Nat) :=
  if seen.contains e then (seen, acc)
  else
    let seen := seen.insert e
    let fn := e.getAppFn
    if fn.isConstOf ``BvDecideQbe.BvSolveBridge.unsat_of_bv_solve_buf_packed &&
        e.getAppNumArgs == 9 then
      let args := e.getAppArgs
      let wc := match args[0]!.consumeMData with | .lit (.natVal n) => n | _ => 0
      let pk := match args[1]!.consumeMData with | .lit (.natVal n) => n | _ => 0
      (seen, acc.push (wc, pk))
    else match e with
      | .app f a => let (s, a1) := findPacked f seen acc; findPacked a s a1
      | .lam _ ty bd _ | .forallE _ ty bd _ =>
        let (s, a1) := findPacked ty seen acc; findPacked bd s a1
      | .letE _ ty v bd _ =>
        let (s, a1) := findPacked ty seen acc
        let (s, a2) := findPacked v s a1
        findPacked bd s a2
      | .proj _ _ x | .mdata _ x => findPacked x seen acc
      | _ => (seen, acc)

#eval show CoreM Unit from do
  let env := (← getEnv).setExporting false
  let some midx := env.getModuleIdx? `{mod} | throwError "module `{mod}` missing"
  let md := env.header.moduleData[midx.toNat]!
  let mut nKissat := 0; let mut nOverCap := 0; let mut maxCap := 0
  for nm in md.constNames do
    match env.find? nm with
    | some (.thmInfo tv) =>
      if !nm.isInternal && !(nm.toString.startsWith "_private") then
        let (_, hits) := findPacked tv.value {{}} #[]
        if hits.size > 0 then
          nKissat := nKissat + 1
          for (wc, pk) in hits do
            let ws := unpackWordsLE wc pk
            let some bv := LeanQbe.T.Examples.Bitblast.Ref.BVProg.parseWords ws
              | throwError "parseWords failed for {{nm}}"
            let some enc := BvDecideQbe.encodeForProver bv
              | throwError "encodeForProver failed for {{nm}}"
            let estW := (estimateWorkSize enc.stats).toNat
            maxCap := max maxCap estW
            if estW > {MAX_WORK_CAP_BYTES} then nOverCap := nOverCap + 1
            IO.println
              s!"  KISSAT_THM {{nm}} words={{wc}} atoms={{enc.stats.totalAtomBits}} estWork={{estW}}"
    | _ => pure ()
  IO.println
    s!"  OLEAN_AUDIT {mod}: kissat_thms={{nKissat}} maxWork={{maxCap}}B over16M={{nOverCap}}"
"""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(lean_src)
        tmp_lean = tf.name
    try:
        bash_cmd = (
            'SYSROOT="$(lean --print-prefix)"; '
            'export LEAN_PATH="native/.lake/build/lib/lean:.lake/build/lib/lean:'
            'attest/.lake/build/lib/lean:tier1/.lake/build/lib/lean:'
            'bv_decide_qbe/.lake/build/lib/lean:${SYSROOT}/lib/lean"; '
            'DYNLIBS=""; '
            "for so in native/.lake/build/lib/libleanqbe__native_LeanQbeNative.so "
            "bv_decide_qbe/.lake/build/lib/libbv__decide__qbe_BvDecideQbeInterp.so "
            "bv_decide_qbe/.lake/build/lib/libbv__decide__qbe_BvDecideQbeSyntax.so "
            "bv_decide_qbe/.lake/build/lib/libbv__decide__qbe_BvDecideQbeNative.so "
            "bv_decide_qbe/.lake/build/lib/libbv__decide__qbe_BvDecideQbePlugin.so; do "
            '[ -f "$so" ] && DYNLIBS="$DYNLIBS --load-dynlib=$so"; done; '
            f'"${{RUN_SCOPE[@]}}" lean $DYNLIBS {tmp_lean}'
        )
        res = run_in_slice(root, bash_cmd)
        if res.stdout:
            print(res.stdout.rstrip())
        if res.returncode != 0:
            print(res.stderr, file=sys.stderr)
            return res.returncode
    finally:
        try:
            os.unlink(tmp_lean)
        except OSError:
            pass
    return 0


def cmd_verify_suite(root: pathlib.Path) -> int:
    proc = subprocess.run(
        [str(root / "scripts" / "build_bounded.sh"), "-j", "2",
         "LeanQbeTest.T.Lk4fSfV4RepoAnyFileTest"],
        cwd=str(root),
        check=False,
    )
    return proc.returncode


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Milestone-4 x86-64 KernelV4Repo Kissat-file survey & verifier"
    )
    parser.add_argument("--survey", action="store_true", help="Survey all repo Kissat files")
    parser.add_argument("--file", type=str, help="Inspect a specific Kissat-using .lean file")
    parser.add_argument(
        "--verify-suite",
        action="store_true",
        help="Run the live x86-64 KernelV4Repo multi-file verifier suite",
    )
    args = parser.parse_args()
    root = repo_root()
    if not (args.survey or args.file or args.verify_suite):
        return cmd_survey(root)
    rc = 0
    if args.survey:
        rc = cmd_survey(root)
    if rc == 0 and args.file:
        rc = cmd_inspect_file(root, args.file)
    if rc == 0 and args.verify_suite:
        rc = cmd_verify_suite(root)
    return rc


if __name__ == "__main__":
    sys.exit(main())
