#!/usr/bin/env python3
"""VibeBV: Standalone Verified SMT-LIB2 `QF_BV` Solver CLI Front Door.

Wires standard SMT-LIB 2.6 `QF_BV` formulas through `smt2_to_bvp1.py` (`BVP1`
wire format) into LeanQbe's compiled verified `Bitblast + Kissat`
(`bv_solve_bytes`) and optional verified `Bitblast + WasmFull ARiSCA`
(`bv_solve_bytes_arisca`) algebraic polynomial engine.
"""

from __future__ import annotations

import argparse
import ctypes
from dataclasses import dataclass
import fcntl
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import time
from typing import Any, Sequence

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from smt2_to_bvp1 import (  # type: ignore[import-not-found]
        EncodedBvp1,
        Smt2Error,
        check_smt2_model,
        compile_smt2_to_bvp1,
        decode_model_bits,
        eval_smt2_node,
        format_smt2_model,
        format_smt2_value,
        parse_smt2_script,
    )
else:
    from .smt2_to_bvp1 import (
        EncodedBvp1,
        Smt2Error,
        check_smt2_model,
        compile_smt2_to_bvp1,
        decode_model_bits,
        eval_smt2_node,
        format_smt2_model,
        format_smt2_value,
        parse_smt2_script,
    )

FUEL_PER_SECOND = 15_000_000
MODE_MAP = {"auto": 0, "kissat": 1, "arisca": 2}
ENGINE_NAMES = {0: "none", 1: "kissat", 2: "arisca"}


class _CTypesStats(ctypes.Structure):
    _fields_ = [
        ("verdict", ctypes.c_int),
        ("engine", ctypes.c_int),
        ("timed_out", ctypes.c_int),
        ("work_bytes", ctypes.c_uint64),
        ("attempts", ctypes.c_uint32),
        ("elapsed_ns", ctypes.c_uint64),
        ("model_bits", ctypes.c_uint32),
    ]


@dataclass
class SolveResult:
    """Result of solving a single `QF_BV` query."""

    status: str  # "sat" | "unsat" | "unknown"
    engine: str  # "kissat" | "arisca" | "none"
    timed_out: bool
    model: dict[str, int | bool] | None
    model_verified: bool
    encode_ms: float
    solve_ms: float
    total_ms: float
    work_bytes: int
    attempts: int
    bvp1_bytes: int
    n_vars: int
    n_nodes: int
    total_atom_bits: int
    is_miter: bool
    has_mul: bool


def _repo_root() -> Path:
    return Path(__file__).resolve().parents[2]


def _host_arch() -> str:
    m = platform.machine().lower()
    return "arm64" if m in ("aarch64", "arm64") else "x64"


def _compute_build_fingerprint(root: Path, no_arisca: bool) -> str:
    h = hashlib.sha256()
    h.update(f"no_arisca={int(no_arisca)}\n".encode("utf-8"))
    for rel in (
        "tools/vibebv/vibebv_bvp1_cli.c",
        "tools/vibebv/build_vibebv_cli.sh",
    ):
        h.update((root / rel).read_bytes())
    try:
        tree_out = subprocess.check_output(
            [
                "git",
                "-C",
                str(root),
                "ls-tree",
                "-r",
                "-z",
                "HEAD",
                "--",
                "LeanQbe/T/Examples/Bitblast",
                "LeanQbe/T/Examples/Kissat",
                "LeanQbe/T/Examples/Arisca",
            ],
            stderr=subprocess.DEVNULL,
        )
        for entry in sorted(tree_out.split(b"\0")):
            if not entry:
                continue
            _, _, rel_b = entry.partition(b"\t")
            rel_s = rel_b.decode("utf-8", errors="replace")
            if "/Proofs/" in f"/{rel_s}":
                continue
            h.update(entry)
            h.update(b"\0")
    except Exception:
        pass
    return h.hexdigest()[:12]


def ensure_native_artifacts(no_arisca: bool = False) -> tuple[Path, Path]:
    """Locate or build cached `(cli_bin, shared_so)` in `/tmp`."""
    env_cli = os.environ.get("VIBEBV_CLI_PATH")
    env_so = os.environ.get("VIBEBV_SO_PATH")
    if env_cli and env_so and Path(env_cli).is_file() and Path(env_so).is_file():
        return Path(env_cli), Path(env_so)

    root = _repo_root()
    arch = _host_arch()
    fp = _compute_build_fingerprint(root, no_arisca=no_arisca)
    uid = os.getuid()
    tmp_base = Path(os.environ.get("TMPDIR", "/tmp"))
    cache_dir = tmp_base / f"vibebv-cache-{uid}-{arch}-{fp}"
    cli_path = cache_dir / "vibebv_bvp1_cli"
    so_path = cache_dir / "libvibebv_qbe.so"

    if cli_path.is_file() and so_path.is_file():
        return cli_path, so_path

    cache_dir.mkdir(parents=True, exist_ok=True)
    lock_file = cache_dir / ".build.lock"
    with lock_file.open("w") as lf:
        fcntl.flock(lf.fileno(), fcntl.LOCK_EX)
        if cli_path.is_file() and so_path.is_file():
            return cli_path, so_path
        tmp_cli = cache_dir / f"vibebv_bvp1_cli.{os.getpid()}.tmp"
        tmp_so = cache_dir / f"libvibebv_qbe.{os.getpid()}.so.tmp"
        cmd = [
            "bash",
            str(root / "tools" / "vibebv" / "build_vibebv_cli.sh"),
            "--arch",
            arch,
            "-o",
            str(tmp_cli),
            "--shared",
            str(tmp_so),
        ]
        if no_arisca:
            cmd.append("--no-arisca")
        proc = subprocess.run(cmd, capture_output=True, text=True)
        if proc.returncode != 0:
            raise RuntimeError(
                f"build_vibebv_cli.sh failed (rc={proc.returncode}):\n"
                f"{proc.stdout}\n{proc.stderr}"
            )
        tmp_cli.replace(cli_path)
        tmp_so.replace(so_path)
    return cli_path, so_path


class VibeBvSolver:
    """Reusable verified `BVP1` / SMT-LIB2 `QF_BV` solver handle."""

    def __init__(
        self,
        backend: str = "ctypes",
        no_arisca: bool = False,
    ) -> None:
        if backend not in ("ctypes", "cli"):
            raise ValueError(f"unknown backend '{backend}' (expected ctypes|cli)")
        self.backend = backend
        self.cli_path, self.so_path = ensure_native_artifacts(no_arisca=no_arisca)
        self._lib: ctypes.CDLL | None = None
        if backend == "ctypes":
            lib = ctypes.CDLL(str(self.so_path))
            lib.vibebv_solve_bvp1.argtypes = [
                ctypes.c_char_p,
                ctypes.c_size_t,
                ctypes.c_int,
                ctypes.c_uint64,
                ctypes.c_uint64,
                ctypes.c_uint64,
                ctypes.POINTER(ctypes.c_uint8),
                ctypes.c_size_t,
                ctypes.POINTER(_CTypesStats),
            ]
            lib.vibebv_solve_bvp1.restype = ctypes.c_int
            lib.vibebv_has_arisca.argtypes = []
            lib.vibebv_has_arisca.restype = ctypes.c_int
            self._lib = lib

    def solve_encoded(
        self,
        enc: EncodedBvp1,
        *,
        mode: str = "auto",
        timeout_sec: float = 10.0,
        fuel: int | None = None,
        init_work_mb: int = 0,
        max_work_mb: int = 1024,
        verify_model: bool = True,
        encode_ms: float = 0.0,
    ) -> SolveResult:
        if mode not in MODE_MAP:
            raise ValueError(f"unknown mode '{mode}' (expected auto|kissat|arisca)")
        eff_fuel = (
            int(fuel)
            if fuel is not None
            else max(0, int(round(timeout_sec * FUEL_PER_SECOND)))
        )
        if self.backend == "ctypes":
            return self._solve_ctypes(
                enc,
                mode=mode,
                fuel=eff_fuel,
                init_work_mb=init_work_mb,
                max_work_mb=max_work_mb,
                verify_model=verify_model,
                encode_ms=encode_ms,
            )
        return self._solve_cli(
            enc,
            mode=mode,
            fuel=eff_fuel,
            init_work_mb=init_work_mb,
            max_work_mb=max_work_mb,
            verify_model=verify_model,
            encode_ms=encode_ms,
        )

    def _solve_ctypes(
        self,
        enc: EncodedBvp1,
        *,
        mode: str,
        fuel: int,
        init_work_mb: int,
        max_work_mb: int,
        verify_model: bool,
        encode_ms: float,
    ) -> SolveResult:
        assert self._lib is not None
        atom_cap = max(32, enc.total_atom_bits + 16)
        model_arr = (ctypes.c_uint8 * atom_cap)()
        st = _CTypesStats()
        rc = self._lib.vibebv_solve_bvp1(
            enc.bvp1_bytes,
            len(enc.bvp1_bytes),
            MODE_MAP[mode],
            init_work_mb * (1 << 20),
            max_work_mb * (1 << 20),
            fuel,
            model_arr,
            atom_cap,
            ctypes.byref(st),
        )
        if rc < 0:
            raise RuntimeError("vibebv_solve_bvp1 mmap failed")

        solve_ms = st.elapsed_ns / 1e6
        status = "sat" if rc == 10 else ("unsat" if rc == 20 else "unknown")
        model_dict: dict[str, int | bool] | None = None
        verified = False
        if status == "sat":
            lim = min(int(st.model_bits), atom_cap)
            raw_bits = bytes(model_arr[:lim])
            model_dict = decode_model_bits(enc, raw_bits)
            if verify_model:
                verified = check_smt2_model(enc.assertions, model_dict)
                if not verified:
                    raise RuntimeError(
                        "INTERNAL SOUNDNESS FAILURE: decoded SAT model failed "
                        "independent QF_BV verification"
                    )

        return SolveResult(
            status=status,
            engine=ENGINE_NAMES.get(st.engine, "none"),
            timed_out=bool(st.timed_out),
            model=model_dict,
            model_verified=verified,
            encode_ms=encode_ms,
            solve_ms=solve_ms,
            total_ms=encode_ms + solve_ms,
            work_bytes=int(st.work_bytes),
            attempts=int(st.attempts),
            bvp1_bytes=len(enc.bvp1_bytes),
            n_vars=enc.n_vars,
            n_nodes=enc.n_nodes,
            total_atom_bits=enc.total_atom_bits,
            is_miter=enc.is_miter,
            has_mul=enc.has_mul,
        )

    def _solve_cli(
        self,
        enc: EncodedBvp1,
        *,
        mode: str,
        fuel: int,
        init_work_mb: int,
        max_work_mb: int,
        verify_model: bool,
        encode_ms: float,
    ) -> SolveResult:
        with tempfile.NamedTemporaryFile(suffix=".bvp1", delete=False) as tf:
            tf.write(enc.bvp1_bytes)
            bvp_path = Path(tf.name)
        try:
            cmd = [
                str(self.cli_path),
                str(bvp_path),
                "--mode",
                mode,
                "--max-work-mb",
                str(max_work_mb),
                "--fuel",
                str(fuel),
                "--dump-model",
            ]
            if init_work_mb > 0:
                cmd.extend(["--work-mb", str(init_work_mb)])
            t0 = time.perf_counter()
            proc = subprocess.run(cmd, capture_output=True, text=True)
            t1 = time.perf_counter()
        finally:
            bvp_path.unlink(missing_ok=True)

        if proc.returncode not in (0, 10, 20):
            raise RuntimeError(
                f"vibebv_bvp1_cli failed (rc={proc.returncode}): {proc.stderr}"
            )

        status = (
            "sat"
            if proc.returncode == 10
            else ("unsat" if proc.returncode == 20 else "unknown")
        )
        engine = "none"
        work_bytes = 0
        attempts = 1
        solve_ms = (t1 - t0) * 1000.0
        for ln in proc.stderr.splitlines():
            if ln.startswith("c vibebv_bvp1_cli:"):
                for part in ln.split():
                    if part.startswith("engine="):
                        engine = part.split("=", 1)[1]
                    elif part.startswith("time_ms="):
                        solve_ms = float(part.split("=", 1)[1])
                    elif part.startswith("work_kib="):
                        work_bytes = int(part.split("=", 1)[1]) * 1024
                    elif part.startswith("attempts="):
                        attempts = int(part.split("=", 1)[1])

        model_dict: dict[str, int | bool] | None = None
        verified = False
        if status == "sat":
            bit_list = [0] * (enc.total_atom_bits + 16)
            for ln in proc.stdout.splitlines():
                if ln.startswith("v "):
                    for tok in ln[2:].split():
                        v = int(tok)
                        if v > 0 and v < len(bit_list):
                            bit_list[v] = 1
            model_dict = decode_model_bits(enc, bit_list)
            if verify_model:
                verified = check_smt2_model(enc.assertions, model_dict)
                if not verified:
                    raise RuntimeError(
                        "INTERNAL SOUNDNESS FAILURE: CLI SAT model failed verification"
                    )

        return SolveResult(
            status=status,
            engine=engine,
            timed_out=(status == "unknown" and fuel == 0),
            model=model_dict,
            model_verified=verified,
            encode_ms=encode_ms,
            solve_ms=solve_ms,
            total_ms=encode_ms + solve_ms,
            work_bytes=work_bytes,
            attempts=attempts,
            bvp1_bytes=len(enc.bvp1_bytes),
            n_vars=enc.n_vars,
            n_nodes=enc.n_nodes,
            total_atom_bits=enc.total_atom_bits,
            is_miter=enc.is_miter,
            has_mul=enc.has_mul,
        )

    def solve_smt2(
        self,
        smt2_src: str,
        *,
        mode: str = "auto",
        timeout_sec: float = 10.0,
        fuel: int | None = None,
        init_work_mb: int = 0,
        max_work_mb: int = 1024,
        verify_model: bool = True,
    ) -> SolveResult:
        t0 = time.perf_counter()
        enc = compile_smt2_to_bvp1(smt2_src)
        encode_ms = (time.perf_counter() - t0) * 1000.0
        return self.solve_encoded(
            enc,
            mode=mode,
            timeout_sec=timeout_sec,
            fuel=fuel,
            init_work_mb=init_work_mb,
            max_work_mb=max_work_mb,
            verify_model=verify_model,
            encode_ms=encode_ms,
        )


def _cli_main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="vibebv",
        description=(
            "Standalone Verified SMT-LIB2 QF_BV Solver CLI wiring LeanQbe's "
            "Bitblast + Kissat + ARiSCA kernels."
        ),
    )
    ap.add_argument("input", help="Input .smt2 file path (or '-' for stdin)")
    ap.add_argument(
        "--mode",
        choices=("auto", "kissat", "arisca"),
        default="auto",
        help="Solver dispatch mode (default: auto)",
    )
    ap.add_argument(
        "--backend",
        choices=("ctypes", "cli"),
        default="ctypes",
        help="Native invocation backend (default: ctypes)",
    )
    ap.add_argument(
        "-m",
        "--model",
        action="store_true",
        help="Print SMT-LIB2 model after each 'sat' check-sat",
    )
    ap.add_argument(
        "--no-verify-model",
        action="store_true",
        help="Skip independent Python QF_BV verification of SAT models",
    )
    ap.add_argument(
        "--timeout",
        type=float,
        default=10.0,
        help="Solver timeout budget in seconds per check-sat (default: 10.0)",
    )
    ap.add_argument(
        "--fuel",
        type=int,
        default=None,
        help="Explicit Kissat deterministic propagation/search fuel budget",
    )
    ap.add_argument(
        "--work-mb",
        type=int,
        default=0,
        help="Initial workspace arena size in MiB (0 = auto-estimated)",
    )
    ap.add_argument(
        "--max-work-mb",
        type=int,
        default=1024,
        help="Maximum workspace arena size in MiB (default: 1024)",
    )
    ap.add_argument(
        "--emit-bvp1",
        type=str,
        default=None,
        help="Optional output path for the compiled BVP1 binary",
    )
    ap.add_argument(
        "--stats",
        action="store_true",
        help="Print timing and encoding statistics to stderr",
    )
    ap.add_argument(
        "--json",
        action="store_true",
        help="Emit structured JSON summary to stdout instead of SMT-LIB2 text",
    )
    args = ap.parse_args(argv)

    try:
        src = (
            sys.stdin.read()
            if args.input == "-"
            else Path(args.input).read_text("utf-8")
        )
    except OSError as exc:
        print(f"(error \"cannot read input: {exc}\")", file=sys.stderr)
        return 1

    t_parse0 = time.perf_counter()
    try:
        script = parse_smt2_script(src)
    except Smt2Error as exc:
        print(f"(error \"{exc}\")", file=sys.stderr)
        return 1
    parse_ms = (time.perf_counter() - t_parse0) * 1000.0

    # If the input has assertions without an explicit `(check-sat)`, run one query.
    actions = list(script.actions)
    if not script.queries:
        enc = compile_smt2_to_bvp1(src)
        actions = [
            type(actions[0])(kind="check-sat", encoded=enc)
            if actions
            else parse_smt2_script(src + "\n(check-sat)\n").actions[0]
        ]

    if args.emit_bvp1:
        last_enc = next(
            (a.encoded for a in reversed(actions) if a.encoded is not None), None
        )
        if last_enc is not None:
            Path(args.emit_bvp1).write_bytes(last_enc.bvp1_bytes)

    solver = VibeBvSolver(
        backend=args.backend,
        no_arisca=(args.mode == "kissat" and os.environ.get("VIBEBV_NO_ARISCA") == "1"),
    )

    results: list[dict[str, Any]] = []
    last_res: SolveResult | None = None
    last_enc_seen: EncodedBvp1 | None = None
    first_check = True

    for act in actions:
        if act.kind == "check-sat" and act.encoded is not None:
            enc_ms = parse_ms if first_check else 0.0
            first_check = False
            res = solver.solve_encoded(
                act.encoded,
                mode=args.mode,
                timeout_sec=args.timeout,
                fuel=args.fuel,
                init_work_mb=args.work_mb,
                max_work_mb=args.max_work_mb,
                verify_model=(not args.no_verify_model),
                encode_ms=enc_ms,
            )
            last_res = res
            last_enc_seen = act.encoded
            results.append(
                {
                    "status": res.status,
                    "engine": res.engine,
                    "timed_out": res.timed_out,
                    "model_verified": res.model_verified,
                    "encode_ms": round(res.encode_ms, 3),
                    "solve_ms": round(res.solve_ms, 3),
                    "total_ms": round(res.total_ms, 3),
                    "work_bytes": res.work_bytes,
                    "attempts": res.attempts,
                    "bvp1_bytes": res.bvp1_bytes,
                    "n_vars": res.n_vars,
                    "n_nodes": res.n_nodes,
                    "total_atom_bits": res.total_atom_bits,
                    "is_miter": res.is_miter,
                    "has_mul": res.has_mul,
                    "model": (
                        {
                            dv.name: format_smt2_value(
                                res.model[dv.name], dv.sort
                            )
                            for dv in act.encoded.declared_vars
                        }
                        if res.model is not None
                        else None
                    ),
                }
            )
            if not args.json:
                print(res.status)
                if args.model and res.status == "sat" and res.model is not None:
                    print(format_smt2_model(act.encoded, res.model))
            if args.stats:
                print(
                    f"c vibebv: status={res.status} engine={res.engine} "
                    f"encode_ms={res.encode_ms:.3f} solve_ms={res.solve_ms:.3f} "
                    f"bvp1_bytes={res.bvp1_bytes} vars={res.n_vars} "
                    f"bits={res.total_atom_bits} nodes={res.n_nodes} "
                    f"work_kib={res.work_bytes >> 10}",
                    file=sys.stderr,
                )

        elif act.kind == "get-model":
            if not args.json:
                if (
                    last_res is not None
                    and last_res.status == "sat"
                    and last_res.model is not None
                    and last_enc_seen is not None
                ):
                    print(format_smt2_model(last_enc_seen, last_res.model))
                else:
                    print('(error "model is not available")')

        elif act.kind == "get-value":
            if not args.json:
                if last_res is not None and last_res.status == "sat" and last_res.model is not None:
                    entries: list[str] = []
                    for expr_str, ast_nd in act.value_exprs:
                        v = eval_smt2_node(ast_nd, last_res.model)
                        entries.append(f"({expr_str} {format_smt2_value(v, ast_nd.sort)})")
                    print("(" + " ".join(entries) + ")")
                else:
                    print('(error "values are not available")')

        elif act.kind == "echo":
            if not args.json:
                esc = act.echo_text.replace('"', '""')
                print(f'"{esc}"')

    if args.json:
        payload = results[0] if len(results) == 1 else {"queries": results}
        print(json.dumps(payload, indent=2))

    return 0


if __name__ == "__main__":
    sys.exit(_cli_main())
