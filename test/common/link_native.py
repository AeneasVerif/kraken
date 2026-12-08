#!/usr/bin/env python3
"""Link standalone Lean executables from workspace module closures and `.lake/build/ir` objects."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

DEFAULT_ROOT = Path(__file__).resolve().parents[2]
if str(DEFAULT_ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(DEFAULT_ROOT / "scripts"))

import lean_imports as li  # noqa: E402


def parse_workspace_imports(path: Path) -> list[str]:
    _, stmts = li.parse_imports(path)
    return list(dict.fromkeys(s.module for s in stmts if s.module.startswith(("LeanQbe", "Kraken"))))


def resolve_module_closure(root: Path, kir: Path, mod_name: str, memo: dict[str, list[str]]) -> list[str]:
    """Return topological link-time module closure including private and meta imports.

    Under Lean 4's module system (`requiresModuleSystem = true`), `.setup.json` `importArts`
    only lists compile-time elaboration imports and omits transitive private imports whose
    `initialize_*` symbols are still referenced by generated C objects.
    """
    if mod_name in memo:
        return memo[mod_name]

    visited: set[str] = set()
    ordered: list[str] = []

    def dfs(m: str) -> None:
        if m in visited or not m.startswith(("LeanQbe", "Kraken")):
            return
        if m in memo:
            for dep in memo[m]:
                if dep not in visited:
                    visited.add(dep)
                    ordered.append(dep)
            return
        visited.add(m)
        src_p = root / (m.replace(".", "/") + ".lean")
        if src_p.is_file():
            deps = parse_workspace_imports(src_p)
        else:
            sp = kir / (m.replace(".", "/") + ".setup.json")
            deps = (
                [
                    d for d in json.loads(sp.read_text(encoding="utf-8")).get("importArts", {}).keys()
                    if d.startswith(("LeanQbe", "Kraken"))
                ]
                if sp.is_file()
                else []
            )
        for dep in deps:
            dfs(dep)
        ordered.append(m)

    dfs(mod_name)
    memo[mod_name] = ordered
    return ordered


def resolve_target_closure(root: Path, kir: Path, target: str, is_file: bool, memo: dict[str, list[str]]) -> list[str]:
    if not is_file:
        return resolve_module_closure(root, kir, target, memo)
    merged: dict[str, None] = {}
    for imp in parse_workspace_imports(Path(target)):
        for m in resolve_module_closure(root, kir, imp, memo):
            merged[m] = None
    return list(merged.keys())


def _run_checked(cmd: list[str], cwd: Path, env: dict[str, str], timeout: float = 600.0) -> None:
    res = subprocess.run(
        cmd, cwd=str(cwd), env=env, stdin=subprocess.DEVNULL,
        capture_output=True, text=True, timeout=timeout, check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(f"Command failed (rc={res.returncode}): {' '.join(cmd)}\n{res.stdout}\n{res.stderr}")


def link_executables(
    root: Path,
    bin_dir: Path,
    specs: list[tuple[str, str]],
    *,
    obj_dir: Path | None = None,
    kir: Path | None = None,
    rdynamic: bool = False,
    skip_build: bool = False,
    use_build_bounded: bool = False,
    jobs: int = 4,
) -> list[Path]:
    root, bin_dir = root.resolve(), bin_dir.resolve()
    bin_dir.mkdir(parents=True, exist_ok=True)
    kir_dir = (kir or Path(os.environ.get("KRAKEN_IR") or (root / ".lake/build/ir"))).resolve()
    clean_env = {k: v for k, v in os.environ.items() if k not in ("CC", "LEAN_CC", "C_INCLUDE_PATH", "CPATH")}

    parsed = [
        (exe, str(Path(rhs).resolve()) if (rhs.endswith(".lean") or Path(rhs).is_file()) else rhs,
         rhs.endswith(".lean") or Path(rhs).is_file())
        for exe, rhs in specs
    ]
    memo: dict[str, list[str]] = {}
    closures = {exe: resolve_target_closure(root, kir_dir, tgt, is_f, memo) for exe, tgt, is_f in parsed}
    union_mods = list(dict.fromkeys(m for mods in closures.values() for m in mods))

    o_targets = [
        f"+{m}:o" for m in union_mods
        if (m.startswith("LeanQbe") and (not skip_build or not (kir_dir / (m.replace(".", "/") + ".c.o.export")).is_file()))
        or (not m.startswith("LeanQbe") and not (kir_dir / (m.replace(".", "/") + ".c.o.export")).is_file()
            and not (kir_dir / (m.replace(".", "/") + ".c")).is_file())
    ]
    if o_targets:
        build_cmd = (
            ["bash", str(root / "scripts/build_bounded.sh"), "-j", str(max(1, min(8, jobs))), "-m", "24G", "-t", "900", "--wfail", *o_targets]
            if use_build_bounded else ["lake", "build", *o_targets]
        )
        _run_checked(build_cmd, cwd=root, env=clean_env, timeout=920.0)
        memo.clear()
        closures = {exe: resolve_target_closure(root, kir_dir, tgt, is_f, memo) for exe, tgt, is_f in parsed}
        union_mods = list(dict.fromkeys(m for mods in closures.values() for m in mods))

    leanc = shutil.which("leanc", path=clean_env.get("PATH")) or subprocess.check_output(
        ["lake", "env", "which", "leanc"], cwd=str(root), env=clean_env, text=True
    ).strip()

    with (tempfile.TemporaryDirectory(prefix="leanqbe_link_") if obj_dir is None else tempfile.TemporaryDirectory(prefix="leanqbe_unused_")) as td:
        work_obj = Path(td) if obj_dir is None else obj_dir.resolve()
        work_obj.mkdir(parents=True, exist_ok=True)

        extra_c = [m for m in union_mods if not (kir_dir / (m.replace(".", "/") + ".c.o.export")).is_file()]
        if extra_c:
            def cc_mod(m: str) -> None:
                c_p = kir_dir / (m.replace(".", "/") + ".c")
                out_o = work_obj / f"{m.replace('.', '_')}.o"
                if not out_o.is_file() or (c_p.is_file() and c_p.stat().st_mtime_ns > out_o.stat().st_mtime_ns):
                    _run_checked([leanc, "-c", "-O2", "-DLEAN_EXPORTING", str(c_p), "-o", str(out_o)],
                                 cwd=root, env=clean_env, timeout=300.0)
            with ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
                for fut in [ex.submit(cc_mod, m) for m in extra_c]:
                    fut.result()

        def link_one(spec: tuple[str, str, bool]) -> Path:
            exe, tgt, is_f = spec
            objs = [
                str((kir_dir / (m.replace(".", "/") + ".c.o.export"))
                    if (kir_dir / (m.replace(".", "/") + ".c.o.export")).is_file()
                    else (work_obj / f"{m.replace('.', '_')}.o"))
                for m in closures[exe]
            ]
            if is_f:
                src_p, out_c, out_o = Path(tgt), work_obj / f"{exe}.c", work_obj / f"{exe}.o"
                _run_checked(["lake", "env", "lean", "-R", str(src_p.parent), "-c", str(out_c), str(src_p)], cwd=root, env=clean_env, timeout=300.0)
                _run_checked([leanc, "-c", "-O2", str(out_c), "-o", str(out_o)], cwd=root, env=clean_env, timeout=300.0)
                objs.append(str(out_o))
            out_bin = bin_dir / exe
            _run_checked([leanc, *(["-rdynamic"] if rdynamic else []), "-o", str(out_bin), *objs], cwd=root, env=clean_env, timeout=300.0)
            return out_bin

        with ThreadPoolExecutor(max_workers=max(1, min(jobs, len(parsed)))) as ex:
            return [fut.result() for fut in [ex.submit(link_one, sp) for sp in parsed]]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Link standalone native Lean executables from workspace imports.")
    ap.add_argument("--root", type=Path, default=DEFAULT_ROOT)
    ap.add_argument("--bin-dir", type=Path, required=True)
    ap.add_argument("--obj-dir", type=Path, default=None)
    ap.add_argument("--kir", type=Path, default=None)
    ap.add_argument("--rdynamic", action="store_true")
    ap.add_argument("--skip-build", action="store_true")
    ap.add_argument("--use-build-bounded", action="store_true")
    ap.add_argument("-j", "--jobs", type=int, default=4)
    ap.add_argument("specs", nargs="+", help="<exe_name>=<Module.Name|/path/to/file.lean>")
    args = ap.parse_args(argv)
    for raw in args.specs:
        if "=" not in raw:
            ap.error(f"Expected <exe_name>=<target>, got '{raw}'")
    parsed = [(s.split("=", 1)[0].strip(), s.split("=", 1)[1].strip()) for s in args.specs]
    link_executables(
        args.root, args.bin_dir, parsed, obj_dir=args.obj_dir, kir=args.kir,
        rdynamic=args.rdynamic, skip_build=args.skip_build,
        use_build_bounded=args.use_build_bounded, jobs=args.jobs,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
