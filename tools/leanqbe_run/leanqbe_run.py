#!/usr/bin/env python3
"""Unified outsider-friendly CLI for LeanQbe (`tools/leanqbe_run/leanqbe_run.py`).

Zero-external-dependency Python 3 entrypoint supporting:
  * `examples`      — list and smoke-run curated newcomer examples (`wordloop`,
                      `collatz_onefile`, `regex_c0`, `poly_denote`, `native_cec`).
  * `compile`       — compile `.qbe`, `.c0`, `.wasm`, `.lean` modules/files, or
                      built-in programs to verified x86-64 or AArch64 `.s` or ELF64 `.o`.
  * `wasm-check`    — decode, validate, check SFI isolation & acyclicity via
                      `LeanQbe.T.Wasm`, and optionally emit x64 or Arm64 assembly.
  * `verify-claims` — run the `<1s` claims/manifest/parity audit and summarize all
                      79 `LeanQbe/Claims/` modules.
  * `run`           — execute a `.c0`, `.qbe`, `.wasm`, `.lean`, or built-in function
                      in one command via LeanQbe's verified interpreter (`InterpVM`).
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

_THIS_DIR = Path(__file__).resolve().parent
_SCRIPTS_DIR = _THIS_DIR.parents[1] / "scripts"
for _p in (_THIS_DIR, _SCRIPTS_DIR):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from _common import systemd_scope_available  # noqa: E402

from lean_drivers import (  # noqa: E402
    DISCOVER_ELAB_SNIPPET,
    build_wasm_check_lean,
    emit_compile_tail_lean,
    emit_vm_runner_tail,
    lean_str_lit,
)
from qbe_frontend import (  # noqa: E402
    FrontendError,
    collect_c0_headers,
    parse_qbe_file_to_tqbe_exprs,
)


BOUNDED_JOBS = "2"
BOUNDED_MEM = "12G"
BOUNDED_TIMEOUT = "900"

WASM_MAGIC = b"\x00asm"
WASM_VERSION_1 = b"\x01\x00\x00\x00"

BROAD_UMBRELLA_MODULES: frozenset[str] = frozenset({
    "LeanQbe",
    "LeanQbeAmd64",
    "LeanQbeArm64",
    "LeanQbeTest",
    "LeanQbeBootstrap0",
    "LeanQbeBootstrap0Test",
})

BUILTIN_PROGRAMS: tuple[str, ...] = (
    "tracer",
    "ifelse",
    "sumto",
    "evenodd",
    "nested",
    "swap",
    "spill10",
    "callinc",
    "twice",
    "sumcall",
    "uf",
    "unionfind",
    "uf_bench",
    "lrat_trim",
    "lrat_bytes",
    "bignum_mul4x4",
    "bignum_add25519",
    "bignum_sub25519",
    "chacha20",
)


@dataclass(frozen=True)
class ExampleSpec:
    """Metadata and bounded smoke commands for a curated newcomer example."""

    name: str
    rel_dir: str
    entry_file: str
    summary: str
    smoke_cmds: tuple[tuple[str, ...], ...]
    full_cmds: tuple[tuple[str, ...], ...]


CURATED_EXAMPLES: tuple[ExampleSpec, ...] = (
    ExampleSpec(
        name="wordloop",
        rel_dir="examples/wordloop",
        entry_file="WordLoop.lean",
        summary=(
            "~1,000-line 64-bit word language, PHOAS program logic, total interpreter, "
            "and zero-axiom word_exec Collatz proof."
        ),
        smoke_cmds=(("lake", "build", "--wfail"),),
        full_cmds=(("lake", "build", "--wfail"),),
    ),
    ExampleSpec(
        name="collatz_onefile",
        rel_dir="examples/collatz_onefile",
        entry_file="CollatzOneFile.lean",
        summary=(
            "Single-file QBE-IR Collatz spec, WP proof, qbe_realize native image, "
            "and qbe_exec proof tactic."
        ),
        smoke_cmds=(
            ("lake", "build", "--wfail"),
            ("lake", "lean", "CollatzOneFile.lean"),
        ),
        full_cmds=(
            ("lake", "build", "--wfail"),
            ("lake", "lean", "CollatzOneFile.lean"),
        ),
    ),
    ExampleSpec(
        name="regex_c0",
        rel_dir="examples/regex_c0",
        entry_file="RegexDemo.lean",
        summary=(
            "Verified Brzozowski/Antimirov derivative extended-regex matcher in C0 "
            "(c/rxm.c0) with regex_c0! tactic."
        ),
        smoke_cmds=(
            ("lake", "build", "--wfail"),
            ("lake", "lean", "RegexDemo.lean"),
        ),
        full_cmds=(
            ("lake", "build", "--wfail", "RegexC0Demo"),
            ("lake", "lean", "RegexC0Demo.lean"),
        ),
    ),
    ExampleSpec(
        name="poly_denote",
        rel_dir="tier1",
        entry_file="Examples/PolyDenote/PolyDenote/Wire.lean",
        summary=(
            "Kernel-fast Nat-packed W16 polynomial denoteK + verified 5-function C0 "
            "commutative-ring normalizer (poly_c0!)."
        ),
        smoke_cmds=(("lake", "build", "--wfail", "PolyDenote"),),
        full_cmds=(
            ("lake", "build", "--wfail", "PolyDenote", "PolyNorm"),
            ("lake", "lean", "Examples/PolyDenote/PolyNorm/Demo.lean"),
        ),
    ),
    ExampleSpec(
        name="native_cec",
        rel_dir="tier1",
        entry_file="Examples/NativeCec/NativeCecInterpDemo.lean",
        summary=(
            "In-process combinational & sequential hardware equivalence checking "
            "(cecProc / CecFrontDoorProc) via runExec."
        ),
        smoke_cmds=(("lake", "build", "--wfail", "NativeCecInterpDemo"),),
        full_cmds=(("bash", "../scripts/tier1_check.sh", "--suite", "examples"),),
    ),
)

EXAMPLES_BY_NAME: dict[str, ExampleSpec] = {ex.name: ex for ex in CURATED_EXAMPLES}


class CliError(Exception):
    """Structured CLI error carrying an exit status code."""

    def __init__(self, message: str, exit_code: int = 1) -> None:
        super().__init__(message)
        self.message = message
        self.exit_code = exit_code


def default_repo_root() -> Path:
    """Return canonical repository root inferred from `tools/leanqbe_run/leanqbe_run.py`."""
    return Path(__file__).resolve().parents[2]


def validate_repo_root(root: Path) -> Path:
    """Validate that `root` looks like the LeanQbe repository root."""
    resolved = root.resolve()
    if not (resolved / "lakefile.toml").is_file() or not (resolved / "LeanQbe").is_dir():
        raise CliError(
            f"invalid repository root '{resolved}' (expected lakefile.toml and LeanQbe/)",
            exit_code=2,
        )
    return resolved


def default_host_arch() -> str:
    """Return canonical LeanQbe target arch (`x64` or `arm64`) for the current host."""
    mach = platform.machine().lower()
    return "arm64" if mach in ("aarch64", "arm64") else "x64"


def normalize_arch(raw: str) -> str:
    """Normalize user `--arch` values into `'x64'` or `'arm64'`."""
    low = raw.strip().lower()
    if low in ("x64", "amd64", "x86_64", "x86-64"):
        return "x64"
    if low in ("arm64", "aarch64"):
        return "arm64"
    raise CliError(
        f"unsupported --arch '{raw}' (expected 'x64' or 'arm64')",
        exit_code=2,
    )


def normalize_format(raw: str) -> str:
    """Normalize user `--format` values into `'asm'` or `'elf'`."""
    low = raw.strip().lower()
    if low in ("asm", "s", "att"):
        return "asm"
    if low in ("elf", "obj", "o", "elf64"):
        return "elf"
    raise CliError(
        f"unsupported --format '{raw}' (expected 'asm' or 'elf')",
        exit_code=2,
    )


def resolve_lake_cache_dir(root: Path) -> str | None:
    """Mirror `scripts/common.sh:leanqbe_resolve_lake_cache_dir` in pure Python."""
    env_val = os.environ.get("LAKE_CACHE_DIR", "").strip()
    if env_val:
        return env_val
    elan_home = Path(os.environ.get("ELAN_HOME", str(Path.home() / ".elan")))
    tc_file = root / "lean-toolchain"
    if tc_file.is_file():
        tc = next(
            (ln.strip() for ln in tc_file.read_text(encoding="utf-8").splitlines() if ln.strip()),
            "",
        )
        if tc:
            cands = [tc.replace("/", "--").replace(":", "---")]
            if ":nightly-" in tc:
                lhs, rhs = tc.split(":", 1)
                if not lhs.endswith("-nightly"):
                    cands.append(f"{lhs}-nightly:{rhs}".replace("/", "--").replace(":", "---"))
            for cand in cands:
                p = elan_home / "toolchains" / cand / "lake" / "cache"
                if p.is_dir():
                    return str(p)
            for cand in cands:
                tdir = elan_home / "toolchains" / cand
                if tdir.is_dir():
                    return str(tdir / "lake" / "cache")
    xdg = Path(os.environ.get("XDG_CACHE_HOME", str(Path.home() / ".cache")))
    return str(xdg / "lake")


def build_lean_env(root: Path) -> dict[str, str]:
    """Construct resource-bounded environment variables for Lake / Lean invocations."""
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = BOUNDED_JOBS
    env.setdefault("LAKE_ARTIFACT_CACHE", "true")
    env.setdefault("LAKE_RESTORE_ARTIFACTS", "true")
    cache_dir = resolve_lake_cache_dir(root)
    if cache_dir:
        env["LAKE_CACHE_DIR"] = cache_dir
    else:
        env.pop("LAKE_CACHE_DIR", None)
    return env


def wrap_bounded_cmd(cmd: list[str], *, use_scope: bool | None = None) -> list[str]:
    """Wrap an arbitrary Lake/Lean command in a `12G` / `900s` cgroup + timeout."""
    if use_scope is None:
        use_scope = systemd_scope_available()
    prefix: list[str] = ["timeout", BOUNDED_TIMEOUT]
    if use_scope:
        prefix.extend([
            "systemd-run",
            "--user",
            "--scope",
            "--quiet",
            "--slice=leanqbe-builds.slice",
            f"-pMemoryMax={BOUNDED_MEM}",
            "-pMemorySwapMax=0",
            "-pOOMPolicy=kill",
        ])
    return [*prefix, *cmd]


def ensure_repo_targets_built(root: Path, targets: list[str]) -> None:
    """Ensure explicit fine-grained Lake targets are built via `scripts/build_bounded.sh`."""
    missing: list[str] = []
    for tgt in targets:
        if tgt in ("leanqbe", "leanqbe-arm64"):
            if not (root / ".lake" / "build" / "bin" / tgt).is_file():
                missing.append(tgt)
        else:
            rel_olean = Path(*tgt.split(".")).with_suffix(".olean")
            if not (root / ".lake" / "build" / "lib" / "lean" / rel_olean).is_file():
                missing.append(tgt)
    if not missing:
        return

    bounded_script = root / "scripts" / "build_bounded.sh"
    if not bounded_script.is_file():
        raise CliError(f"missing build wrapper: {bounded_script}", exit_code=1)

    cmd = [
        "bash",
        str(bounded_script),
        "-j",
        BOUNDED_JOBS,
        "-m",
        BOUNDED_MEM,
        "-t",
        BOUNDED_TIMEOUT,
        "--wfail",
        "--",
        *missing,
    ]
    proc = subprocess.run(
        cmd,
        cwd=str(root),
        env=build_lean_env(root),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout or "").strip()
        tail = "\n".join(detail.splitlines()[-25:])
        raise CliError(
            f"bounded build failed for target(s) {', '.join(missing)}:\n{tail}",
            exit_code=1,
        )


def run_temp_lean_script(
    root: Path,
    lean_source: str,
    script_args: list[str] | None = None,
    *,
    required_targets: list[str] | None = None,
) -> subprocess.CompletedProcess[str]:
    """Run an ephemeral single-file Lean script via `lake env lean --run`."""
    if required_targets:
        ensure_repo_targets_built(root, required_targets)
    with tempfile.TemporaryDirectory(prefix="leanqbe_run_") as tmp_str:
        driver_path = Path(tmp_str) / "DriverTmp.lean"
        driver_path.write_text(lean_source, encoding="utf-8")
        raw_cmd = ["lake", "env", "lean", "--run", str(driver_path), *(script_args or [])]
        return subprocess.run(
            wrap_bounded_cmd(raw_cmd),
            cwd=str(root),
            env=build_lean_env(root),
            capture_output=True,
            text=True,
            check=False,
        )


def _split_input_and_decl(raw_input: str, explicit_decl: str | None) -> tuple[str, str]:
    if explicit_decl:
        return raw_input, explicit_decl
    if ":" in raw_input and not Path(raw_input).exists():
        lhs, rhs = raw_input.rsplit(":", 1)
        if lhs and rhs and "/" not in rhs:
            return lhs, rhs
    return raw_input, ""


def _parse_standalone_lean_file(path: Path) -> tuple[list[str], str]:
    """Split a standalone `.lean` file into `(imports, body)` stripping `module`."""
    lines = path.read_text(encoding="utf-8").splitlines()
    imports: list[str] = []
    body_start = 0
    in_block = 0
    for idx, raw in enumerate(lines):
        s = raw.strip()
        if in_block > 0:
            in_block += raw.count("/-") - raw.count("-/")
            body_start = idx + 1
            continue
        if not s or s.startswith("--"):
            body_start = idx + 1
            continue
        if s.startswith("/-") and not s.startswith("/-!"):
            in_block = raw.count("/-") - raw.count("-/")
            body_start = idx + 1
            continue
        if s in ("module", "prelude"):
            body_start = idx + 1
            continue
        m = re.match(
            r"^(?:(?:public|private)\s+)?(?:meta\s+)?import\s+"
            r"(?:all\s+)?([A-Za-z_][A-Za-z0-9_'.]*)",
            s,
        )
        if m:
            imports.append(m.group(1))
            body_start = idx + 1
            continue
        break
    return imports, "\n".join(lines[body_start:])


def _classify_input(root: Path, target_str: str) -> tuple[str, Path | None, str]:
    """Classify `<input>` into `('builtin'|'qbe'|'c0'|'wasm'|'repo_mod'|'lean_file', path, mod)`."""
    cand_path = Path(target_str)
    if cand_path.is_file():
        resolved = cand_path.resolve()
        suf = resolved.suffix.lower()
        if suf in (".qbe", ".tqbe", ".ssa"):
            return "qbe", resolved, ""
        if suf in (".c0", ".c"):
            return "c0", resolved, ""
        if suf == ".wasm":
            return "wasm", resolved, ""
        if suf == ".lean":
            try:
                rel = resolved.relative_to(root)
                if rel.parts and rel.parts[0] in ("LeanQbe", "LeanQbeTest", "Kraken"):
                    return "repo_mod", resolved, ".".join(rel.with_suffix("").parts)
            except ValueError:
                pass
            return "lean_file", resolved, ""
        raise CliError(
            f"unsupported input file extension '{suf}' (expected .qbe, .c0, .wasm, or .lean)",
            exit_code=2,
        )

    if target_str in BUILTIN_PROGRAMS:
        return "builtin", None, target_str

    if target_str in BROAD_UMBRELLA_MODULES:
        raise CliError(
            f"broad umbrella module '{target_str}' cannot be compiled directly; "
            f"specify a concrete program module (e.g. LeanQbe.T.Examples.UnionFindProg)",
            exit_code=2,
        )

    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)+", target_str):
        rel_lean = Path(*target_str.split(".")).with_suffix(".lean")
        full_lean = root / rel_lean
        if full_lean.is_file():
            return "repo_mod", full_lean, target_str
        raise CliError(f"Lean module '{target_str}' not found (expected {rel_lean})", exit_code=2)

    if any(ch in target_str for ch in ("/", "\\")) or target_str.endswith(
        (".qbe", ".tqbe", ".ssa", ".c0", ".c", ".wasm", ".lean")
    ):
        raise CliError(f"input file not found: {target_str}", exit_code=2)

    raise CliError(
        f"unknown input '{target_str}' (not an existing .qbe/.c0/.wasm/.lean file, "
        f"Lean module, or built-in program; pass --list-builtins to see built-ins)",
        exit_code=2,
    )


def _precheck_wasm_file(wasm_path: Path) -> bytes:
    """Fast `<1ms` binary header check for `.wasm` inputs with crisp error messages."""
    if not wasm_path.exists():
        raise CliError(f"wasm file not found: {wasm_path}", exit_code=2)
    if not wasm_path.is_file():
        raise CliError(f"wasm path is not a regular file: {wasm_path}", exit_code=2)
    raw = wasm_path.read_bytes()
    if len(raw) < 8:
        raise CliError(
            f"invalid WebAssembly binary '{wasm_path}': truncated header "
            f"({len(raw)} B < 8 B minimum)",
            exit_code=1,
        )
    if raw[:4] != WASM_MAGIC:
        raise CliError(
            f"invalid WebAssembly binary '{wasm_path}': bad magic bytes "
            f"{raw[:4]!r} (expected b'\\x00asm')",
            exit_code=1,
        )
    if raw[4:8] != WASM_VERSION_1:
        ver = int.from_bytes(raw[4:8], "little")
        raise CliError(
            f"unsupported WebAssembly version {ver} in '{wasm_path}' (expected version 1)",
            exit_code=1,
        )
    return raw


def _parse_qbe_safe(path: Path) -> list[str]:
    try:
        return parse_qbe_file_to_tqbe_exprs(path.read_text(encoding="utf-8"))
    except FrontendError as exc:
        raise CliError(str(exc), exit_code=1) from exc


def cmd_compile(root: Path, args: argparse.Namespace) -> int:
    """Execute `leanqbe_run.py compile`."""
    if args.list_builtins:
        for name in BUILTIN_PROGRAMS:
            print(name)
        return 0

    if not args.input:
        raise CliError(
            "missing <input> argument (pass a .qbe, .c0, .wasm, .lean module, or built-in name)",
            exit_code=2,
        )

    arch = normalize_arch(args.arch)
    fmt = normalize_format(args.format)
    if fmt == "elf" and not args.output:
        raise CliError(
            "--format elf produces binary ELF64 object bytes; specify -o <output.o> (or -o -)",
            exit_code=2,
        )

    raw_target, decl_name = _split_input_and_decl(args.input, args.decl)
    kind, resolved_path, mod_or_builtin = _classify_input(root, raw_target)
    opt_tokens = [t for t in (args.opt_level, args.opt_flags) if t]
    opt_spec = ",".join(opt_tokens)

    with tempfile.TemporaryDirectory(prefix="leanqbe_compile_") as tmp_str:
        tmp_out = str(Path(tmp_str) / "out.bin")
        out_for_lean: str | None
        if args.output is None:
            out_for_lean = None
        elif args.output == "-":
            out_for_lean = tmp_out
        else:
            out_path = Path(args.output)
            out_path.parent.mkdir(parents=True, exist_ok=True)
            out_for_lean = str(out_path.resolve())

        if kind == "builtin":
            exe_name = "leanqbe" if arch == "x64" else "leanqbe-arm64"
            ensure_repo_targets_built(root, [exe_name])
            exe_path = root / ".lake" / "build" / "bin" / exe_name
            drv_cmd: list[str] = [str(exe_path)]
            if not args.loop_align:
                drv_cmd.append("--no-loop-align")
            if args.opt_level:
                drv_cmd.append(f"-{args.opt_level}")
            if args.opt_flags:
                drv_cmd.extend(["--opt-flags", args.opt_flags])
            if fmt == "elf":
                drv_cmd.extend(["--emit=obj", "-o", out_for_lean or tmp_out])
            else:
                drv_cmd.append("--emit=asm")
                if out_for_lean is not None:
                    drv_cmd.extend(["-o", out_for_lean])
            drv_cmd.append(mod_or_builtin)
            proc = subprocess.run(drv_cmd, capture_output=True, text=True, check=False)
            if proc.returncode != 0:
                raise CliError((proc.stderr or proc.stdout or "driver failed").strip(), exit_code=1)
            if args.output == "-":
                sys.stdout.buffer.write(Path(tmp_out).read_bytes())
                sys.stdout.buffer.flush()
            elif args.output is None and proc.stdout:
                sys.stdout.write(proc.stdout)
            return 0

        arch_imps, tail_lean = emit_compile_tail_lean(
            arch, fmt, out_for_lean, opt_spec, args.loop_align
        )
        arch_build_tgt = "Main" if arch == "x64" else "MainArm64"

        if kind == "qbe":
            assert resolved_path is not None
            tqbe_exprs = _parse_qbe_safe(resolved_path)
            imps = ["LeanQbe.T.Notation", "LeanQbe.T.Driver", *arch_imps]
            defs_lines = [
                f"def _lqbeFn{idx} : LeanQbe.T.Fn := {expr}"
                for idx, expr in enumerate(tqbe_exprs)
            ]
            fn_list = ", ".join(f"_lqbeFn{idx}" for idx in range(len(tqbe_exprs)))
            lean_src = "\n".join([
                *(f"import {m}" for m in imps),
                "open LeanQbe.T LeanQbe.T.Notation",
                *defs_lines,
                tail_lean,
                f"def main : IO UInt32 := runEmit [{fn_list}]",
            ])
            proc = run_temp_lean_script(
                root, lean_src, required_targets=["LeanQbe.T.Notation", arch_build_tgt]
            )

        elif kind == "c0":
            assert resolved_path is not None
            inc_dirs = [Path(p).resolve() for p in (args.include_dirs or [])]
            hdrs = collect_c0_headers(resolved_path, inc_dirs)
            hdr_inserts = "\n".join(
                f"  hdrs := hdrs.insert {lean_str_lit(k)} {lean_str_lit(v)}"
                for k, v in sorted(hdrs.items())
            )
            imps = [
                "LeanQbe.T.Frontend.C0.Parser",
                "LeanQbe.T.Frontend.C0.Lower",
                "LeanQbe.T.Frontend.C0.ToFlat",
                "LeanQbe.T.Driver",
                *arch_imps,
            ]
            lean_src = "\n".join([
                *(f"import {m}" for m in imps),
                "open LeanQbe.T LeanQbe.T.Frontend.C0",
                tail_lean,
                "def main : IO UInt32 := do",
                f"  let src ← IO.FS.readFile {lean_str_lit(str(resolved_path))}",
                "  let mut hdrs : Std.HashMap String String := {}",
                hdr_inserts,
                "  let lowered : Except String (List LeanQbe.T.Frontend.C0.TFlatFn) := do",
                "    let tu ← parseC0 src hdrs",
                "    let lmod ← lowerTranslationUnit tu",
                "    lmod.fns.mapM (lFnToTFlatFn [])",
                "  match lowered with",
                "  | .error e => IO.eprintln s!\"C0 frontend error: {e}\"; return 1",
                "  | .ok tfs => runEmit (tflatFnsToFns tfs)",
            ])
            proc = run_temp_lean_script(
                root,
                lean_src,
                required_targets=[
                    "LeanQbe.T.Frontend.C0.Parser",
                    "LeanQbe.T.Frontend.C0.Lower",
                    "LeanQbe.T.Frontend.C0.ToFlat",
                    arch_build_tgt,
                ],
            )

        elif kind == "wasm":
            assert resolved_path is not None
            _precheck_wasm_file(resolved_path)
            imps = [
                "LeanQbe.T.Wasm.Pipeline",
                "LeanQbe.T.TopoSort",
                "LeanQbe.T.Driver",
                *arch_imps,
            ]
            lean_src = "\n".join([
                *(f"import {m}" for m in imps),
                "open LeanQbe.T LeanQbe.T.Wasm",
                tail_lean,
                "def main : IO UInt32 := do",
                f"  let bs ← IO.FS.readBinFile {lean_str_lit(str(resolved_path))}",
                "  match decodeNormalizeAndLowerWasm {} bs with",
                "  | .error e => IO.eprintln s!\"Wasm error: {e}\"; return 1",
                "  | .ok (_, qm) =>",
                "    let fns := match topoSortFns qm.fns false with",
                "      | .ok ordered => ordered",
                "      | .error _ => qm.fns",
                "    runEmit fns",
            ])
            proc = run_temp_lean_script(
                root,
                lean_src,
                required_targets=[
                    "LeanQbe.T.Wasm.Pipeline",
                    "LeanQbe.T.TopoSort",
                    arch_build_tgt,
                ],
            )

        elif kind == "repo_mod":
            imps = ["Lean", mod_or_builtin, "LeanQbe.T.Driver", *arch_imps]
            lean_src = "\n".join([
                *(f"import {m}" for m in imps),
                DISCOVER_ELAB_SNIPPET,
                tail_lean,
                f"def _lqbeTargetFns : List LeanQbe.T.Fn := "
                f"lqbe_discover_mod! {lean_str_lit(mod_or_builtin)} {lean_str_lit(decl_name)}",
                "def main : IO UInt32 := runEmit _lqbeTargetFns",
            ])
            proc = run_temp_lean_script(
                root, lean_src, required_targets=[mod_or_builtin, arch_build_tgt]
            )

        else:  # kind == "lean_file"
            assert resolved_path is not None
            user_imps, user_body = _parse_standalone_lean_file(resolved_path)
            repo_imps = [
                m
                for m in user_imps
                if m.split(".", 1)[0] in ("LeanQbe", "Kraken")
                and m not in BROAD_UMBRELLA_MODULES
            ]
            dedup_imps = list(dict.fromkeys([
                "Lean",
                *user_imps,
                "LeanQbe.T.Driver",
                *arch_imps,
            ]))
            lean_src = "\n".join([
                *(f"import {m}" for m in dedup_imps),
                user_body,
                DISCOVER_ELAB_SNIPPET,
                tail_lean,
                f"def _lqbeTargetFns : List LeanQbe.T.Fn := "
                f"lqbe_discover_mod! \"\" {lean_str_lit(decl_name)}",
                "def main : IO UInt32 := runEmit _lqbeTargetFns",
            ])
            proc = run_temp_lean_script(
                root, lean_src, required_targets=[*repo_imps, arch_build_tgt]
            )

        if proc.returncode != 0:
            raise CliError(
                (proc.stderr or proc.stdout or "compilation failed").strip(),
                exit_code=1,
            )

        if args.output == "-":
            sys.stdout.buffer.write(Path(tmp_out).read_bytes())
            sys.stdout.buffer.flush()
        elif args.output is None and proc.stdout:
            sys.stdout.write(proc.stdout)
        return 0


def cmd_wasm_check(root: Path, args: argparse.Namespace) -> int:
    """Execute `leanqbe_run.py wasm-check <input.wasm>`."""
    wasm_path = Path(args.input)
    _precheck_wasm_file(wasm_path)
    wasm_abs = wasm_path.resolve()

    emit_target: str | None = args.emit_asm or args.output
    arch: str | None = normalize_arch(args.arch) if args.arch else None
    if emit_target is not None and arch is None:
        arch = default_host_arch()

    req_targets, lean_src = build_wasm_check_lean(arch)

    with tempfile.TemporaryDirectory(prefix="leanqbe_wasm_") as tmp_str:
        tmp_dir = Path(tmp_str)
        json_path = tmp_dir / "report.json"
        asm_tmp = tmp_dir / "guest.s"
        asm_arg = str(asm_tmp) if (emit_target is not None or arch is not None) else ""

        proc = run_temp_lean_script(
            root,
            lean_src,
            [str(wasm_abs), args.pipeline, str(json_path), asm_arg],
            required_targets=req_targets,
        )
        report: dict[str, Any] = {}
        if json_path.is_file():
            report = json.loads(json_path.read_text(encoding="utf-8"))

        if proc.returncode != 0 or not report.get("ok"):
            err_msg = report.get("error") or (proc.stderr or proc.stdout or "wasm-check failed")
            stage = report.get("stage", "wasm-check")
            raise CliError(f"wasm-check failed at {stage}: {str(err_msg).strip()}", exit_code=1)

        asm_text: str | None = asm_tmp.read_text(encoding="utf-8") if asm_tmp.is_file() else None
        if emit_target is not None and asm_text is not None:
            if emit_target == "-":
                report["asm_output"] = "stdout"
            else:
                dest = Path(emit_target)
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_text(asm_text, encoding="utf-8")
                report["asm_output"] = str(dest)
        elif arch is not None:
            report["arch_checked"] = arch

        if args.json:
            print(json.dumps(report, indent=2))
            return 0

        funcs = report.get("functions", [])
        mem_desc = (
            f"{report['init_pages']}..{report['max_pages'] or 'unbounded'} pages (64 KiB/page)"
            if report["has_memory"]
            else "none (pure register guest)"
        )
        acyc_desc = (
            "PASS (direct checkAcyclic + topological wasmOrderAcyclic)"
            if report["direct_acyclic"] and report["topo_acyclic"]
            else (
                "PASS (topological wasmOrderAcyclic)"
                if report["topo_acyclic"]
                else f"CYCLIC SCC ({report.get('cycle_info')}; SFI safe via Env.semScc)"
            )
        )
        print(f"Wasm SFI & Acyclicity Check: PASS ({wasm_path})")
        print(f"  Pipeline:      {report['pipeline']}")
        print("  Decode:        PASS")
        print("  Validate:      PASS (validateModule = true)")
        print(f"  SFI Isolation: PASS ({report['sfi_theorem']})")
        print(f"  Linear Memory: {mem_desc}, aux_bytes={report['aux_bytes']}")
        print(
            f"  Sections:      {len(funcs)} function(s), "
            f"{report['globals_count']} global(s), {report['data_segments']} data segment(s)"
        )
        print(f"  Acyclicity:    {acyc_desc}")
        for fn in funcs:
            ps = ", ".join(fn["params"])
            rs = ", ".join(fn["results"]) or "()"
            print(f"    - {fn['name']}({ps}) -> {rs}")
        if emit_target == "-" and asm_text is not None:
            print(f"\n--- Emitted {arch} Assembly ---")
            sys.stdout.write(asm_text)
        elif emit_target is not None:
            print(f"  Assembly ({arch}): wrote {report['asm_output']}")
        elif arch is not None:
            print(f"  Assembly ({arch}): PASS (verified {arch} lowering succeeded)")
        return 0


def _parse_u64_arg(raw: str) -> int:
    try:
        val = int(raw, 0)
    except ValueError as exc:
        raise CliError(
            f"invalid integer argument '{raw}' (expected decimal or 0x... hex)",
            exit_code=2,
        ) from exc
    return val & 0xFFFFFFFFFFFFFFFF


def cmd_run(root: Path, args: argparse.Namespace) -> int:
    """Execute a `.c0`, `.qbe`, `.wasm`, `.lean`, or built-in function via `InterpVM`."""
    raw_target, decl_name = _split_input_and_decl(args.input, None)
    kind, resolved_path, mod_or_builtin = _classify_input(root, raw_target)
    u64_args = [_parse_u64_arg(a) for a in args.fn_args]
    vm_tail = emit_vm_runner_tail(
        args.fn or "", u64_args, args.fuel, args.mem_pages, args.json
    )

    base_targets = ["LeanQbe.T.Native.InterpVM"]
    if kind == "c0":
        assert resolved_path is not None
        hdrs = collect_c0_headers(resolved_path, [])
        hdr_inserts = "\n".join(
            f"  hdrs := hdrs.insert {lean_str_lit(k)} {lean_str_lit(v)}"
            for k, v in sorted(hdrs.items())
        )
        lean_src = "\n".join([
            "import LeanQbe.T.Frontend.C0.Parser",
            "import LeanQbe.T.Frontend.C0.Lower",
            "import LeanQbe.T.Frontend.C0.ToFlat",
            "import LeanQbe.T.Native.InterpVM",
            "open LeanQbe.T LeanQbe.T.Frontend.C0",
            vm_tail,
            "def main : IO UInt32 := do",
            f"  let src ← IO.FS.readFile {lean_str_lit(str(resolved_path))}",
            "  let mut hdrs : Std.HashMap String String := {}",
            hdr_inserts,
            "  let lowered : Except String (List LeanQbe.T.Frontend.C0.TFlatFn) := do",
            "    let tu ← parseC0 src hdrs",
            "    let lmod ← lowerTranslationUnit tu",
            "    lmod.fns.mapM (lFnToTFlatFn [])",
            "  match lowered with",
            "  | .error e => IO.eprintln s!\"C0 error: {e}\"; return 1",
            "  | .ok tfs => runFnsInVm (tflatFnsToFns tfs) false 0 []",
        ])
        req = [
            *base_targets,
            "LeanQbe.T.Frontend.C0.Parser",
            "LeanQbe.T.Frontend.C0.Lower",
            "LeanQbe.T.Frontend.C0.ToFlat",
        ]
    elif kind == "wasm":
        assert resolved_path is not None
        _precheck_wasm_file(resolved_path)
        lean_src = "\n".join([
            "import LeanQbe.T.Wasm.Pipeline",
            "import LeanQbe.T.Native.InterpVM",
            "open LeanQbe.T LeanQbe.T.Wasm",
            vm_tail,
            "def main : IO UInt32 := do",
            f"  let bs ← IO.FS.readBinFile {lean_str_lit(str(resolved_path))}",
            "  match decodeNormalizeAndLowerWasm { isolatedState := false } bs with",
            "  | .error e => IO.eprintln s!\"Wasm error: {e}\"; return 1",
            "  | .ok (wm, qm) =>",
            "    let initP := (wm.memory.map (·.initPages)).getD 1",
            "    let segs := wm.dataSegs.map fun s => (s.offset.toNat, s.data)",
            "    runFnsInVm qm.fns true initP segs",
        ])
        req = [*base_targets, "LeanQbe.T.Wasm.Pipeline"]
    elif kind == "qbe":
        assert resolved_path is not None
        tqbe_exprs = _parse_qbe_safe(resolved_path)
        defs_lines = [
            f"def _lqbeFn{idx} : LeanQbe.T.Fn := {expr}"
            for idx, expr in enumerate(tqbe_exprs)
        ]
        fn_list = ", ".join(f"_lqbeFn{idx}" for idx in range(len(tqbe_exprs)))
        lean_src = "\n".join([
            "import LeanQbe.T.Notation",
            "import LeanQbe.T.Native.InterpVM",
            "open LeanQbe.T LeanQbe.T.Notation",
            *defs_lines,
            vm_tail,
            f"def main : IO UInt32 := runFnsInVm [{fn_list}] false 0 []",
        ])
        req = [*base_targets, "LeanQbe.T.Notation"]
    elif kind == "builtin":
        lean_src = "\n".join([
            "import LeanQbe.T.Examples.Programs",
            "import LeanQbe.T.Native.InterpVM",
            "open LeanQbe.T",
            vm_tail,
            "def main : IO UInt32 := do",
            f"  match programs.lookup {lean_str_lit(mod_or_builtin)} with",
            "  | none => IO.eprintln \"unknown built-in program\"; return 2",
            "  | some fns => runFnsInVm fns false 0 []",
        ])
        req = [*base_targets, "LeanQbe.T.Examples.Programs"]
    elif kind == "repo_mod":
        lean_src = "\n".join([
            "import Lean",
            f"import {mod_or_builtin}",
            "import LeanQbe.T.Module",
            "import LeanQbe.T.Native.InterpVM",
            "open LeanQbe.T",
            DISCOVER_ELAB_SNIPPET,
            vm_tail,
            f"def _lqbeTargetFns : List Fn := "
            f"lqbe_discover_mod! {lean_str_lit(mod_or_builtin)} {lean_str_lit(decl_name)}",
            "def main : IO UInt32 := runFnsInVm _lqbeTargetFns false 0 []",
        ])
        req = [*base_targets, mod_or_builtin]
    else:
        assert resolved_path is not None
        user_imps, user_body = _parse_standalone_lean_file(resolved_path)
        dedup_imps = list(dict.fromkeys([
            "Lean",
            *user_imps,
            "LeanQbe.T.Module",
            "LeanQbe.T.Native.InterpVM",
        ]))
        lean_src = "\n".join([
            *(f"import {m}" for m in dedup_imps),
            "open LeanQbe.T",
            user_body,
            DISCOVER_ELAB_SNIPPET,
            vm_tail,
            f"def _lqbeTargetFns : List Fn := "
            f"lqbe_discover_mod! \"\" {lean_str_lit(decl_name)}",
            "def main : IO UInt32 := runFnsInVm _lqbeTargetFns false 0 []",
        ])
        req = base_targets

    proc = run_temp_lean_script(root, lean_src, required_targets=req)
    if proc.returncode != 0:
        err = (proc.stderr or proc.stdout or "execution failed").strip()
        raise CliError(err, exit_code=proc.returncode if proc.returncode in (1, 2) else 1)
    sys.stdout.write(proc.stdout)
    return 0


def _snapshot_untracked_manifests(root: Path) -> set[Path]:
    candidates = [
        *(root / "examples").glob("*/lake-manifest.json"),
        root / "native" / "lake-manifest.json",
        root / "attest" / "lake-manifest.json",
    ]
    return {p.resolve() for p in candidates if p.exists()}


def cmd_examples(root: Path, args: argparse.Namespace) -> int:
    """List and/or smoke-run the 5 curated newcomer examples."""
    selected_names: list[str] = []
    if args.smoke is not None:
        selected_names.extend(args.smoke)
    if args.names:
        selected_names.extend(args.names)

    wants_smoke = (args.smoke is not None or bool(args.names)) and not args.list_only

    if not wants_smoke:
        rows: list[dict[str, Any]] = []
        for ex in CURATED_EXAMPLES:
            ex_dir = root / ex.rel_dir
            entry_ok = (ex_dir / ex.entry_file).is_file()
            rows.append({
                "name": ex.name,
                "path": ex.rel_dir,
                "entry_file": ex.entry_file,
                "ready": ex_dir.is_dir() and entry_ok,
                "summary": ex.summary,
                "smoke_cmd": (
                    f"python3 -B tools/leanqbe_run/leanqbe_run.py examples --smoke {ex.name}"
                ),
            })
        if args.json:
            print(json.dumps({"examples": rows}, indent=2))
            return 0

        print(f"Curated Newcomer Examples ({len(rows)}):")
        for idx, r in enumerate(rows, 1):
            status = "READY" if r["ready"] else "MISSING"
            print(f"  {idx}. {r['name']:<16} [{status}]  {r['path']} ({r['entry_file']})")
            print(f"     {r['summary']}")
            print(f"     Smoke: {r['smoke_cmd']}")
        print(
            "\nTip: pass '--smoke [NAME ...]' (or '--dry-run --smoke') to build & smoke-test."
        )
        missing = [r["name"] for r in rows if not r["ready"]]
        if missing:
            raise CliError(f"missing curated example files for: {', '.join(missing)}", exit_code=1)
        return 0

    if not selected_names:
        targets = list(CURATED_EXAMPLES)
    else:
        unknown = [nm for nm in selected_names if nm not in EXAMPLES_BY_NAME]
        if unknown:
            valid = ", ".join(EXAMPLES_BY_NAME)
            raise CliError(
                f"unknown example(s): {', '.join(unknown)} (curated examples: {valid})",
                exit_code=2,
            )
        seen: set[str] = set()
        targets = []
        for nm in selected_names:
            if nm not in seen:
                seen.add(nm)
                targets.append(EXAMPLES_BY_NAME[nm])

    use_scope = False if args.dry_run else systemd_scope_available()
    env = build_lean_env(root)
    env.pop("LEANQBE_NATIVE_HOST", None)

    results: list[dict[str, Any]] = []
    pre_manifests = _snapshot_untracked_manifests(root)
    try:
        for ex in targets:
            ex_dir = root / ex.rel_dir
            if not (ex_dir / ex.entry_file).is_file():
                raise CliError(
                    f"example '{ex.name}' missing expected file {ex.rel_dir}/{ex.entry_file}",
                    exit_code=1,
                )
            cmds = ex.full_cmds if args.full else ex.smoke_cmds
            wrapped_cmds = [wrap_bounded_cmd(list(c), use_scope=use_scope) for c in cmds]
            if args.dry_run:
                cmd_strs = [
                    f"(cd {shlex.quote(ex.rel_dir)} && {shlex.join(wc)})"
                    for wc in wrapped_cmds
                ]
                results.append({"name": ex.name, "status": "DRY_RUN", "commands": cmd_strs})
                if not args.json:
                    for cs in cmd_strs:
                        print(f"[DRY-RUN] {ex.name}: {cs}")
                continue

            t0 = time.monotonic()
            for wc in wrapped_cmds:
                proc = subprocess.run(
                    wc,
                    cwd=str(ex_dir),
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if proc.returncode != 0:
                    detail = (proc.stderr or proc.stdout or "").strip()
                    tail = "\n".join(detail.splitlines()[-25:])
                    raise CliError(
                        f"smoke-run failed for example '{ex.name}' "
                        f"({shlex.join(wc)}):\n{tail}",
                        exit_code=1,
                    )
            elapsed = round(time.monotonic() - t0, 2)
            results.append({"name": ex.name, "status": "PASS", "seconds": elapsed})
            if not args.json:
                print(f"[PASS] {ex.name:<16} ({ex.rel_dir}, {elapsed:.2f}s)")
    finally:
        if not args.dry_run:
            post_manifests = _snapshot_untracked_manifests(root)
            for created in post_manifests - pre_manifests:
                created.unlink(missing_ok=True)

    if args.json:
        print(json.dumps({"results": results}, indent=2))
    return 0


_DOC_TITLE_RE = re.compile(r"^\s*#\s+(.+?)\s*$")
_GUARD_AXIOMS_RE = re.compile(r"#guard_msgs(?:\s*\([^)]*\))?\s+in\s+#print\s+axioms\b")
_PUBLIC_THM_RE = re.compile(
    r"^\s{0,2}(?:@\[[^\]]*\]\s*)*(?:public\s+|protected\s+)?theorem\s+([^\s:(\[{⟨]+)",
    re.M,
)


def _worker_readme_and_headlines(root_str: str) -> list[str]:
    root = Path(root_str)
    scripts_dir = str(root / "scripts")
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import check_readme_claims  # type: ignore[import-not-found]
    import lean_imports  # type: ignore[import-not-found]

    errs = check_readme_claims.run_checks(root, fast=True, verify_headlines=True)
    errs.extend(lean_imports.check_headlines_static(root))
    return errs


def _worker_claims_parity(root_str: str) -> list[str]:
    root = Path(root_str)
    scripts_dir = str(root / "scripts")
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import check_claims_parity  # type: ignore[import-not-found]

    git_res = subprocess.run(
        ["git", "-C", root_str, "ls-files", "-z", "*.lean"],
        capture_output=True,
        check=False,
    )
    errs: list[str] = []
    if git_res.returncode == 0 and git_res.stdout:
        all_lean = {b.decode("utf-8") for b in git_res.stdout.split(b"\0") if b}
        basenames = {Path(f).name for f in all_lean}
        claims_dir = root / "LeanQbe" / "Claims"
        stale_pats = [
            (s, re.compile(rf"\b{re.escape(s)}\b"))
            for s in check_claims_parity.FORBIDDEN_STALE_CLAIMS_STEMS
        ]
        for path in sorted(claims_dir.rglob("*.lean")):
            rel = path.relative_to(root).as_posix()
            for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
                seen_missing: set[str] = set()
                for m in check_claims_parity._LEAN_REF_RE.finditer(line):
                    raw_ref = m.group(1)
                    for cand in check_claims_parity.expand_braces(raw_ref):
                        if not check_claims_parity._resolve_lean_ref(
                            root, path, cand, all_lean, basenames
                        ):
                            if cand not in seen_missing:
                                seen_missing.add(cand)
                                errs.append(
                                    f"{rel}:{lineno}: missing referenced Lean file '{cand}'"
                                )
                for stem, pat in stale_pats:
                    if pat.search(line) and not any(stem in s for s in seen_missing):
                        errs.append(f"{rel}:{lineno}: stale Claims stem '{stem}'")
        errs.extend(check_claims_parity.check_claims_line_limits(root))
        errs.extend(check_claims_parity.check_isa_file_parity(root))
        errs.extend(check_claims_parity.check_isa_theorem_parity(root))
        return errs

    return check_claims_parity.run_all_checks(root)


def _extract_module_title(raw_text: str, fallback: str) -> str:
    in_doc = False
    for line in raw_text.splitlines():
        s = line.strip()
        if s.startswith("/-!"):
            in_doc = True
            m = _DOC_TITLE_RE.match(s[3:].strip())
            if m:
                return re.sub(r"\s*\(`[^`]+`\)\s*$", "", m.group(1)).strip()
            continue
        if in_doc:
            if "-/" in s:
                break
            m = _DOC_TITLE_RE.match(s)
            if m:
                return re.sub(r"\s*\(`[^`]+`\)\s*$", "", m.group(1)).strip()
    return fallback


def cmd_verify_claims(root: Path, args: argparse.Namespace) -> int:
    """Run the `<1s` claims/hygiene/parity audit and summarize all `Claims/` modules."""
    t0 = time.monotonic()
    claims_root = root / "LeanQbe" / "Claims"
    if not claims_root.is_dir():
        raise CliError(f"missing Claims directory: {claims_root}", exit_code=1)

    scripts_dir = str(root / "scripts")
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import check_readme_claims  # type: ignore[import-not-found]

    with ProcessPoolExecutor(max_workers=2) as pool:
        fut_readme = pool.submit(_worker_readme_and_headlines, str(root))
        fut_parity = pool.submit(_worker_claims_parity, str(root))
        errors = [*fut_readme.result(), *fut_parity.result()]

    manifest, _, load_errs = check_readme_claims.load_manifest(root)
    errors.extend(load_errs)

    if errors:
        msg_lines = ["verify-claims: FAILED", *(f"  - {e}" for e in errors[:40])]
        raise CliError("\n".join(msg_lines), exit_code=1)

    manifest_claims = [
        check_readme_claims.resolve_claim_defaults(c) for c in manifest.get("claims", [])
    ]
    status_counts: dict[str, int] = {}
    claims_by_file: dict[str, list[str]] = {}
    for c in manifest_claims:
        st = str(c.get("status", "unknown"))
        status_counts[st] = status_counts.get(st, 0) + 1
        rel_f = str(c.get("file", ""))
        if rel_f:
            claims_by_file.setdefault(rel_f, []).append(str(c.get("id", "")))

    filter_sub = (args.filter or "").lower()
    tiers: dict[str, list[dict[str, Any]]] = {"Core": [], "X64": [], "Arm64": []}
    total_modules = 0
    total_guards = 0
    total_theorems = 0

    for tier in ("Core", "X64", "Arm64"):
        tdir = claims_root / tier
        if not tdir.is_dir():
            continue
        for p in sorted(tdir.glob("*.lean")):
            rel = p.relative_to(root).as_posix()
            raw = p.read_text(encoding="utf-8")
            n_lines = len(raw.splitlines())
            n_guards = len(_GUARD_AXIOMS_RE.findall(raw))
            n_thms = len(_PUBLIC_THM_RE.findall(raw))
            title = _extract_module_title(raw, p.stem)
            total_modules += 1
            total_guards += n_guards
            total_theorems += n_thms
            entry = {
                "tier": tier,
                "stem": p.stem,
                "file": rel,
                "lines": n_lines,
                "theorems": n_thms,
                "axiom_guards": n_guards,
                "claim_ids": claims_by_file.get(rel, []),
                "title": title,
            }
            if not filter_sub or (filter_sub in rel.lower() or filter_sub in title.lower()):
                tiers[tier].append(entry)

    elapsed = round(time.monotonic() - t0, 3)

    if args.json:
        print(
            json.dumps(
                {
                    "ok": True,
                    "elapsed_sec": elapsed,
                    "total_claims_modules": total_modules,
                    "tier_counts": {k: len(list((claims_root / k).glob("*.lean"))) for k in tiers},
                    "total_theorems": total_theorems,
                    "total_axiom_guards": total_guards,
                    "manifest_claims_total": len(manifest_claims),
                    "manifest_status_counts": status_counts,
                    "modules": tiers,
                },
                indent=2,
            )
        )
        return 0

    c_cnt = len(list((claims_root / "Core").glob("*.lean")))
    x_cnt = len(list((claims_root / "X64").glob("*.lean")))
    a_cnt = len(list((claims_root / "Arm64").glob("*.lean")))
    st_summary = ", ".join(f"{k}={v}" for k, v in sorted(status_counts.items()))

    print(
        f"LeanQbe Claims & Hygiene Audit: PASS in {elapsed:.2f}s "
        f"({total_modules} Claims/ modules: Core={c_cnt}, X64={x_cnt}, Arm64={a_cnt})"
    )
    print(
        f"  Hygiene:  <=400 lines/module, KeyDefinitions present, "
        f"{total_guards} #guard_msgs axiom checks, 0 sorry/unsafe/custom axioms"
    )
    print(
        f"  Manifest: {len(manifest_claims)} claim entries ({st_summary}), "
        f"{x_cnt}/{a_cnt} X64/Arm64 parity pairs verified"
    )

    idx = 0
    for tier in ("Core", "X64", "Arm64"):
        entries = tiers[tier]
        if not entries:
            continue
        print(f"\n[{tier}] ({len(entries)} module(s)):")
        for e in entries:
            idx += 1
            short_title = e["title"] if len(e["title"]) <= 50 else e["title"][:47] + "..."
            print(
                f"  {idx:>2}. {e['file']:<39} "
                f"{e['lines']:>3}L  {e['theorems']:>2} thm  "
                f"{e['axiom_guards']:>2} ax  {short_title}"
            )
    return 0


def build_parser() -> argparse.ArgumentParser:
    """Construct the top-level `leanqbe_run.py` argument parser."""
    epilog = "\n".join([
        "Quick examples:",
        "  python3 -B tools/leanqbe_run/leanqbe_run.py examples",
        "  python3 -B tools/leanqbe_run/leanqbe_run.py examples --smoke wordloop",
        "  python3 -B tools/leanqbe_run/leanqbe_run.py compile --arch x64 --format asm sumto",
        "  python3 -B tools/leanqbe_run/leanqbe_run.py compile --arch arm64 --format elf "
        "examples/regex_c0/c/rxm.c0 -o /tmp/rxm.o",
        "  python3 -B tools/leanqbe_run/leanqbe_run.py wasm-check guest.wasm --arch x64",
        "  python3 -B tools/leanqbe_run/leanqbe_run.py verify-claims",
    ])
    parser = argparse.ArgumentParser(
        prog="leanqbe_run.py",
        description=(
            "Unified newcomer-friendly CLI for LeanQbe: explore examples, compile "
            ".qbe / .c0 / .wasm / .lean modules to verified x64/Arm64 assembly or ELF64, "
            "audit Wasm SFI guests, and verify all 79 Claims/ modules."
        ),
        epilog=epilog,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=default_repo_root(),
        help="LeanQbe repository root directory (defaults to auto-detected repo root).",
    )
    sub = parser.add_subparsers(dest="subcommand", metavar="<subcommand>")

    p_ex = sub.add_parser(
        "examples",
        help="List and smoke-run curated newcomer examples.",
        description=(
            "List and smoke-run the 5 curated newcomer examples: "
            "wordloop, collatz_onefile, regex_c0, poly_denote, native_cec."
        ),
    )
    p_ex.add_argument(
        "-l",
        "--list",
        dest="list_only",
        action="store_true",
        help="List curated examples without running Lake builds.",
    )
    p_ex.add_argument(
        "--smoke",
        "--run",
        dest="smoke",
        nargs="*",
        metavar="NAME",
        default=None,
        help="Build and smoke-run all curated examples (or the specified example names).",
    )
    p_ex.add_argument(
        "--full",
        action="store_true",
        help="Run full demo suites (e.g. RegexC0Demo, PolyNorm/Demo, tier1_check.sh --suite examples).",
    )
    p_ex.add_argument(
        "--dry-run",
        action="store_true",
        help="Print the resource-bounded Lake commands without executing them.",
    )
    p_ex.add_argument("--json", action="store_true", help="Emit JSON output.")
    p_ex.add_argument(
        "names",
        nargs="*",
        metavar="EXAMPLE",
        help="Optional example name(s) to smoke-run.",
    )

    p_cmp = sub.add_parser(
        "compile",
        help="Compile .qbe, .c0, .wasm, .lean module, or built-in program to .s or ELF64 .o.",
        description=(
            "Compile a .qbe/.ssa file, .c0 source file, .wasm binary, .lean module/file, "
            "or built-in program through LeanQbe's verified x86-64 or AArch64 backend."
        ),
    )
    p_cmp.add_argument(
        "--arch",
        default=default_host_arch(),
        help="Target architecture: x64 or arm64 (default: host arch).",
    )
    p_cmp.add_argument(
        "--format",
        default="asm",
        help="Output format: asm (.s text) or elf (verified ELF64 .o, requires -o).",
    )
    p_cmp.add_argument(
        "-o",
        "--output",
        default=None,
        metavar="PATH",
        help="Output file path ('-' for stdout; defaults to stdout for --format asm).",
    )
    opt_grp = p_cmp.add_mutually_exclusive_group()
    for lvl in ("O0", "O1", "O2", "O3"):
        opt_grp.add_argument(
            f"-{lvl}",
            dest="opt_level",
            action="store_const",
            const=lvl,
            help=f"Select optimization preset -{lvl}.",
        )
    p_cmp.add_argument(
        "--opt-flags",
        default=None,
        metavar="SPEC",
        help="Comma-separated LeanQbe.T.Driver --opt-flags overrides.",
    )
    p_cmp.add_argument(
        "--no-loop-align",
        dest="loop_align",
        action="store_false",
        default=True,
        help="Disable backward-branch loop-header .p2align directives.",
    )
    p_cmp.add_argument(
        "--decl",
        default=None,
        metavar="NAME",
        help="Specific Module / List Fn / Fn declaration name for .lean module inputs.",
    )
    p_cmp.add_argument(
        "-I",
        dest="include_dirs",
        action="append",
        default=[],
        metavar="DIR",
        help="Additional #include search directory for .c0 inputs.",
    )
    p_cmp.add_argument(
        "--list-builtins",
        action="store_true",
        help="List built-in LeanQbe.T.programs names and exit.",
    )
    p_cmp.add_argument(
        "input",
        nargs="?",
        metavar="INPUT",
        help="Path to <input.qbe|.c0|.wasm|.lean>, <Lean.Module[:decl]>, or built-in name.",
    )

    p_wasm = sub.add_parser(
        "wasm-check",
        help="Decode, validate, check SFI isolation & acyclicity, and optionally emit assembly.",
        description=(
            "Verify a .wasm binary via LeanQbe.T.Wasm (decode, validateModule, SFI "
            "isolation invariants, and call-graph acyclicity) and optionally emit x64/Arm64 .s."
        ),
    )
    p_wasm.add_argument("input", metavar="INPUT.wasm", help="Path to input .wasm binary.")
    p_wasm.add_argument(
        "--pipeline",
        choices=("auto", "core", "normalize"),
        default="auto",
        help="Decoder pipeline: auto (core then normalize), strict core, or normalize.",
    )
    p_wasm.add_argument(
        "--arch",
        default=None,
        help="Target architecture (x64 or arm64) when checking/emitting backend assembly.",
    )
    p_wasm.add_argument(
        "--emit-asm",
        default=None,
        metavar="OUT.s",
        help="Emit verified x64/Arm64 assembly to OUT.s (or '-' for stdout).",
    )
    p_wasm.add_argument(
        "-o",
        "--output",
        default=None,
        metavar="OUT.s",
        help="Alias for --emit-asm OUT.s.",
    )
    p_wasm.add_argument("--json", action="store_true", help="Emit structured JSON report.")

    p_vc = sub.add_parser(
        "verify-claims",
        help="Run the fast <1s claims/hygiene audit and summarize all 79 Claims/ modules.",
        description=(
            "Run the <1s README/manifest/headlines/hygiene/parity checks and print a "
            "human-readable summary of all 79 self-contained LeanQbe/Claims/ modules."
        ),
    )
    p_vc.add_argument(
        "--filter",
        default=None,
        metavar="SUBSTR",
        help="Filter displayed Claims/ modules by path or title substring.",
    )
    p_vc.add_argument("--json", action="store_true", help="Emit JSON summary.")

    p_run = sub.add_parser(
        "run",
        help="Execute a .c0, .qbe, .wasm, .lean, or built-in function via verified InterpVM.",
        description=(
            "Compile-free one-command execution of scalar functions in .c0, .qbe, .wasm, "
            ".lean modules, or built-in programs using LeanQbe.T.Native.InterpVM."
        ),
    )
    p_run.add_argument(
        "input",
        metavar="INPUT",
        help="Path to <input.c0|.qbe|.wasm|.lean>, <Lean.Module[:decl]>, or built-in name.",
    )
    p_run.add_argument(
        "fn_args",
        nargs="*",
        metavar="ARG",
        help="Unsigned/two's-complement integer arguments (decimal or 0x... hex).",
    )
    p_run.add_argument(
        "--fn",
        default=None,
        metavar="NAME",
        help="Function symbol to invoke (defaults to the last function in the module).",
    )
    p_run.add_argument(
        "--fuel",
        type=int,
        default=1_000_000,
        help="Interpreter step/call fuel budget (default: 1000000).",
    )
    p_run.add_argument(
        "--mem-pages",
        type=int,
        default=2,
        help="Scratch / minimum Wasm linear-memory pages (64 KiB each, default: 2).",
    )
    p_run.add_argument("--json", action="store_true", help="Emit JSON execution result.")

    return parser


def main(argv: list[str] | None = None) -> int:
    """Main CLI entrypoint returning process exit status (`0`, `1`, or `2`)."""
    parser = build_parser()
    args = parser.parse_args(argv)
    if not args.subcommand:
        parser.print_help()
        return 2

    try:
        root = validate_repo_root(args.root)
        if args.subcommand == "examples":
            return cmd_examples(root, args)
        if args.subcommand == "compile":
            return cmd_compile(root, args)
        if args.subcommand == "wasm-check":
            return cmd_wasm_check(root, args)
        if args.subcommand == "verify-claims":
            return cmd_verify_claims(root, args)
        if args.subcommand == "run":
            return cmd_run(root, args)
        raise CliError(f"unknown subcommand '{args.subcommand}'", exit_code=2)
    except CliError as exc:
        print(f"leanqbe_run: error: {exc.message}", file=sys.stderr)
        return exc.exit_code
    except BrokenPipeError:
        try:
            sys.stdout.close()
        except OSError:
            pass
        return 0


if __name__ == "__main__":
    sys.exit(main())
