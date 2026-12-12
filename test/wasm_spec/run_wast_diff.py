#!/usr/bin/env python3
"""M0 Differential `.wast` Spec Test Runner for LeanQbe `T/Wasm`.

Parses core Wasm `.wast` suites under `test/wasm_spec/suites/*.wast`, checks
every module/assertion against Node.js V8's spec-compliant WebAssembly oracle,
compiles supported modules through LeanQbe `T/Wasm` (`Decode` and `Normalize`)
to native x86-64 `.so` shared libraries, executes assertions via `wasm_host_runner`,
verifies OOF atomicity checks, reconciles known divergences against
`xfail_baseline.json`, and prints a full conformance matrix.
"""

from __future__ import annotations

import argparse
import base64
from collections import Counter, defaultdict
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
SUITES_DIR = HERE / "suites"
XFAIL_FILE = HERE / "xfail_baseline.json"
ORACLE_MJS = HERE / "wasm_oracle.mjs"
LEAN_BRIDGE = HERE / "wasm_lean_bridge.lean"
HOST_RUNNER_C = HERE / "wasm_host_runner.c"
TRAMPOLINE_S = HERE / "wasm_trampoline.s"

sys.path.insert(0, str(HERE))
from wast_compiler import (  # noqa: E402
    OPCODE_NAMES,
    WastCommand,
    classify_wasm_binary,
    parse_wast_script,
)

DEFAULT_FUEL = 1_000_000


def _run_cmd(
    cmd: list[str],
    *,
    timeout_s: int | None = None,
    cwd: Path | None = None,
    input_text: str | None = None,
    err_label: str | None = None,
) -> subprocess.CompletedProcess[str]:
    full_cmd = ["timeout", str(timeout_s), *cmd] if timeout_s is not None else cmd
    proc = subprocess.run(
        full_cmd,
        cwd=str(cwd) if cwd is not None else None,
        input=input_text,
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        if err_label:
            raise RuntimeError(f"{err_label} failed ({proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
        raise subprocess.CalledProcessError(proc.returncode, full_cmd, proc.stdout, proc.stderr)
    return proc


def _systemd_available() -> bool:
    """Zero-cgroup D-Bus socket check (mirrors `leanqbe_scope_available` in scripts/common.sh)."""
    if not os.path.isdir("/run/systemd/system") or shutil.which("systemd-run") is None:
        return False
    socks = [f"/run/user/{os.geteuid()}/bus"]
    if os.environ.get("XDG_RUNTIME_DIR"):
        socks.append(os.path.join(os.environ["XDG_RUNTIME_DIR"], "bus"))
    addr = os.environ.get("DBUS_SESSION_BUS_ADDRESS", "")
    if addr.startswith("unix:path="):
        socks.append(addr[len("unix:path="):].split(",", 1)[0])
    return any(stat.S_ISSOCK(os.stat(x).st_mode) for x in socks if os.path.exists(x))


def _lean_cmd_prefix(use_scope: bool) -> list[str]:
    base = [
        "env",
        "LEAN_NUM_THREADS=2",
        "LAKE_ARTIFACT_CACHE=true",
        "LAKE_RESTORE_ARTIFACTS=true",
    ]
    if use_scope:
        return [
            "systemd-run",
            "--user",
            "--scope",
            "--quiet",
            "--slice=leanqbe-builds.slice",
            "-p",
            "MemoryMax=16G",
            "-p",
            "MemorySwapMax=0",
            "-p",
            "OOMPolicy=kill",
            *base,
        ]
    return base


def _u64_to_signed_str(raw_u64: int, ty: str) -> str:
    if ty == "i32":
        v = raw_u64 & 0xFFFFFFFF
        return str(v - 0x100000000 if (v & 0x80000000) else v)
    if ty == "i64":
        v = raw_u64 & 0xFFFFFFFFFFFFFFFF
        return str(v - 0x10000000000000000 if (v & 0x8000000000000000) else v)
    raise ValueError(f"unsupported ty {ty}")


def _signed_str_to_u64_arg(val_str: str, ty: str) -> int:
    v = int(val_str)
    if ty == "i32":
        return v & 0xFFFFFFFF
    if ty == "i64":
        return v & 0xFFFFFFFFFFFFFFFF
    raise ValueError(f"unsupported ty {ty}")


@dataclass
class CheckOutcome:
    suite: str
    test_id: str
    pipeline: str  # "decode" | "normalize" | "both"
    status: str    # "PASS" | "XFAIL" | "XPASS" | "FAIL" | "UNSUPPORTED"
    detail: str = ""
    gap: str = ""


class HostRunnerProc:
    """Persistent subprocess wrapper over `wasm_host_runner`."""

    def __init__(self, bin_path: Path) -> None:
        self.proc = subprocess.Popen(
            [str(bin_path)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )

    def _cmd(self, line: str) -> str:
        assert self.proc.stdin is not None and self.proc.stdout is not None
        self.proc.stdin.write(line + "\n")
        self.proc.stdin.flush()
        resp = self.proc.stdout.readline()
        if not resp:
            err = self.proc.stderr.read() if self.proc.stderr else ""
            raise RuntimeError(f"wasm_host_runner EOF on `{line}`: {err}")
        return resp.strip()

    def load(
        self,
        so_path: Path,
        has_mem: bool,
        init_pages: int,
        max_pages: int | None,
        aux_bytes: int = 0,
    ) -> None:
        if has_mem:
            eff_max = min(max_pages if max_pages is not None else 65536, 65536)
            cap_pages = max(init_pages, min(eff_max, max(init_pages + 16, 32)))
        else:
            cap_pages = 0
        resp = self._cmd(
            f"LOAD {so_path} {1 if has_mem else 0} {init_pages} {cap_pages} {aux_bytes}"
        )
        if resp != "OK":
            raise RuntimeError(f"runner LOAD failed: {resp}")

    def call(self, fn_name: str, fuel: int, args: list[int]) -> tuple[str, list[int]]:
        padded = (args + [0, 0, 0, 0])[:4]
        resp = self._cmd(
            f"CALL {fn_name} {fuel} {padded[0]} {padded[1]} {padded[2]} {padded[3]}"
        )
        parts = resp.split()
        if parts[0] != "OK":
            return parts[0], []
        return "OK", [int(x) for x in parts[1:]]

    def read_mem(self, offset: int, n: int) -> bytes:
        resp = self._cmd(f"READ_MEM {offset} {n}")
        parts = resp.split()
        if parts[0] != "OK":
            raise RuntimeError(f"READ_MEM failed: {resp}")
        return bytes.fromhex(parts[1]) if len(parts) > 1 else b""

    def _write_chunked(self, cmd_name: str, offset: int, data: bytes) -> None:
        for i in range(0, len(data), 4096):
            chunk = data[i : i + 4096]
            resp = self._cmd(f"{cmd_name} {offset + i} {chunk.hex()}")
            if resp != "OK":
                raise RuntimeError(f"{cmd_name} failed: {resp}")

    def write_mem(self, offset: int, data: bytes) -> None:
        self._write_chunked("WRITE_MEM", offset, data)

    def write_aux(self, offset: int, data: bytes) -> None:
        self._write_chunked("WRITE_AUX", offset, data)

    def free(self) -> None:
        self._cmd("FREE")

    def close(self) -> None:
        try:
            self.free()
        except Exception:
            pass
        if self.proc.stdin:
            self.proc.stdin.close()
        self.proc.wait(timeout=10)


@dataclass
class ModuleRunPlan:
    mod_id: str
    suite: str
    line: int
    test_id: str | None
    wasm_bytes: bytes
    classification: dict[str, Any]
    expect_kind: str | None = None  # None for runnable module, or assert_invalid/malformed/trap_module
    commands: list[tuple[str, WastCommand]] = field(default_factory=list)


def load_xfail_map() -> dict[tuple[str, str], dict[str, str]]:
    data = json.loads(XFAIL_FILE.read_text(encoding="utf-8"))
    out: dict[tuple[str, str], dict[str, str]] = {}
    for ent in data["entries"]:
        out[(ent["id"], ent["pipeline"])] = ent
    return out


def collect_plans(suite_files: list[Path]) -> list[ModuleRunPlan]:
    plans: list[ModuleRunPlan] = []
    mod_counter = 0
    for sf in suite_files:
        cmds = parse_wast_script(sf.read_text(encoding="utf-8"))
        cur_plan: ModuleRunPlan | None = None
        for idx, cmd in enumerate(cmds):
            tid = cmd.test_id or f"{sf.stem}_cmd_{idx}"
            if cmd.kind == "module":
                mod_counter += 1
                if cmd.wasm_bytes is None:
                    plans.append(
                        ModuleRunPlan(
                            mod_id=f"m{mod_counter}",
                            suite=sf.name,
                            line=cmd.line,
                            test_id=tid,
                            wasm_bytes=b"",
                            classification={"parse_ok": False, "decode_supported": False,
                                            "normalize_supported": False, "decode_reasons": [cmd.skip_reason or "syntax"],
                                            "normalize_reasons": [cmd.skip_reason or "syntax"], "used_ops": []},
                        )
                    )
                    cur_plan = None
                    continue
                cls = classify_wasm_binary(cmd.wasm_bytes)
                cur_plan = ModuleRunPlan(
                    mod_id=f"m{mod_counter}",
                    suite=sf.name,
                    line=cmd.line,
                    test_id=tid,
                    wasm_bytes=cmd.wasm_bytes,
                    classification=cls,
                )
                plans.append(cur_plan)
            elif cmd.kind in ("assert_invalid", "assert_malformed", "assert_trap_module"):
                mod_counter += 1
                if cmd.wasm_bytes is None:
                    continue
                cls = classify_wasm_binary(cmd.wasm_bytes)
                plans.append(
                    ModuleRunPlan(
                        mod_id=f"m{mod_counter}",
                        suite=sf.name,
                        line=cmd.line,
                        test_id=tid,
                        wasm_bytes=cmd.wasm_bytes,
                        classification=cls,
                        expect_kind=cmd.kind,
                    )
                )
            elif cmd.kind in ("invoke", "assert_return", "assert_trap", "assert_exhaustion"):
                if cur_plan is not None:
                    cur_plan.commands.append((tid, cmd))
    return plans


def run_v8_oracle(plans: list[ModuleRunPlan]) -> dict[str, dict[str, Any]]:
    req_mods = []
    for pl in plans:
        if not pl.wasm_bytes:
            continue
        acts = []
        for aid, (tid, cmd) in enumerate(pl.commands):
            if cmd.action is None:
                continue
            acts.append({
                "action_id": f"{pl.mod_id}:{aid}",
                "export_name": cmd.action.export_name,
                "args": cmd.action.args,
                "expected_tys": [t for t, _ in cmd.expected],
            })
        req_mods.append({
            "id": pl.mod_id,
            "wasm_b64": base64.b64encode(pl.wasm_bytes).decode("ascii"),
            "actions": acts,
        })
    proc = _run_cmd(
        ["node", str(ORACLE_MJS)],
        timeout_s=60,
        input_text=json.dumps({"modules": req_mods}),
    )
    out = json.loads(proc.stdout)
    return {r["id"]: r for r in out["results"]}


def run_lean_bridge(
    plans: list[ModuleRunPlan], tmp_dir: Path, use_scope: bool
) -> dict[str, dict[str, Any]]:
    wasm_dir = tmp_dir / "wasm"
    asm_dir = tmp_dir / "asm"
    wasm_dir.mkdir(parents=True, exist_ok=True)
    asm_dir.mkdir(parents=True, exist_ok=True)

    manifest_lines: list[str] = []
    for pl in plans:
        if not pl.wasm_bytes:
            continue
        cls = pl.classification
        is_neg = pl.expect_kind is not None
        is_gap1 = pl.suite == "spec_gaps_m0.wast" and (pl.test_id or "").startswith("gap1_")
        do_dec = is_neg or cls["decode_supported"] or is_gap1
        do_norm = is_neg or cls["normalize_supported"]
        if not do_dec and not do_norm:
            continue
        wp = wasm_dir / f"{pl.mod_id}.wasm"
        wp.write_bytes(pl.wasm_bytes)
        dec_asm = asm_dir / f"{pl.mod_id}_decode.s"
        norm_asm = asm_dir / f"{pl.mod_id}_norm.s"
        manifest_lines.append(
            f"{pl.mod_id}\t{wp}\t{1 if do_dec else 0}\t{dec_asm}\t{1 if do_norm else 0}\t{norm_asm}"
        )

    manifest_p = tmp_dir / "manifest.tsv"
    out_json_p = tmp_dir / "lean_out.json"
    manifest_p.write_text("\n".join(manifest_lines) + "\n", encoding="utf-8")

    cmd = [
        *_lean_cmd_prefix(use_scope),
        "lake",
        "env",
        "lean",
        "--run",
        str(LEAN_BRIDGE),
        str(manifest_p),
        str(out_json_p),
    ]
    _run_cmd(cmd, timeout_s=180, cwd=REPO_ROOT, err_label="wasm_lean_bridge")
    data = json.loads(out_json_p.read_text(encoding="utf-8"))
    return {r["id"]: r for r in data["results"]}


def compile_so(asm_path: Path, so_path: Path) -> None:
    _run_cmd(
        ["cc", "-shared", "-fPIC", "-Wl,-z,noexecstack", str(asm_path), "-o", str(so_path)],
        timeout_s=30,
    )


def record_outcome(
    outcomes: list[CheckOutcome],
    xfails: dict[tuple[str, str], dict[str, str]],
    suite: str,
    test_id: str,
    pipeline: str,
    passed: bool,
    detail: str,
) -> None:
    xf = xfails.get((test_id, pipeline))
    if passed:
        if xf is not None:
            outcomes.append(
                CheckOutcome(
                    suite,
                    test_id,
                    pipeline,
                    "XPASS",
                    f"unexpected pass (expected {xf['gap']}: {xf['reason']})",
                    xf["gap"],
                )
            )
        else:
            outcomes.append(CheckOutcome(suite, test_id, pipeline, "PASS", detail))
    else:
        if xf is not None:
            outcomes.append(
                CheckOutcome(
                    suite,
                    test_id,
                    pipeline,
                    "XFAIL",
                    f"{detail} [{xf['reason']}]",
                    xf["gap"],
                )
            )
        else:
            outcomes.append(CheckOutcome(suite, test_id, pipeline, "FAIL", detail))


def init_instance_state(runner: HostRunnerProc, so_path: Path, pipe_res: dict[str, Any]) -> None:
    runner.load(
        so_path,
        bool(pipe_res.get("has_mem")),
        int(pipe_res.get("init_pages", 0)),
        pipe_res.get("max_pages"),
        int(pipe_res.get("aux_bytes", 0)),
    )
    for seg in pipe_res.get("data_segs", []):
        data = bytes.fromhex(seg["hex"])
        if data:
            runner.write_mem(int(seg["offset"]), data)
    for init in pipe_res.get("aux_inits", []):
        off = int(init["offset"])
        ty = init["ty"]
        val = int(init["val"])
        if ty == "i32":
            raw = (val & 0xFFFFFFFF).to_bytes(4, "little")
        elif ty == "i64":
            raw = (val & 0xFFFFFFFFFFFFFFFF).to_bytes(8, "little")
        else:
            raise ValueError(f"unsupported aux_init ty {ty!r}")
        runner.write_aux(off, raw)


def _pipe_ok(pipe: str, pipe_res: dict[str, Any], *, require_asm: bool = False) -> bool:
    base = (
        bool(pipe_res.get("decode_ok") and pipe_res.get("validate_ok"))
        if pipe == "decode"
        else bool(
            pipe_res.get("raw_decode_ok")
            and pipe_res.get("norm_ok")
            and pipe_res.get("validate_ok")
        )
    )
    return base and (not require_asm or bool(pipe_res.get("asm_ok")))


def eval_negative_plan(
    pl: ModuleRunPlan,
    pipe: str,
    pipe_res: dict[str, Any],
    oracle_res: dict[str, Any] | None,
    outcomes: list[CheckOutcome],
    xfails: dict[tuple[str, str], dict[str, str]],
) -> None:
    tid = pl.test_id or pl.mod_id
    accepted = _pipe_ok(pipe, pipe_res, require_asm=False)

    if pl.expect_kind == "assert_malformed":
        if oracle_res is not None:
            assert not oracle_res["compile_ok"], f"V8 oracle accepted assert_malformed {tid}"
        if pipe == "decode":
            rejected_decode = not bool(pipe_res.get("decode_ok"))
            record_outcome(
                outcomes, xfails, pl.suite, tid, pipe, rejected_decode,
                "rejected malformed binary" if rejected_decode else "falsely decoded malformed binary",
            )
        else:
            rejected_raw = not bool(pipe_res.get("raw_decode_ok"))
            record_outcome(
                outcomes, xfails, pl.suite, tid, pipe, rejected_raw,
                "rejected malformed binary" if rejected_raw else "falsely decoded malformed binary",
            )
    elif pl.expect_kind == "assert_invalid":
        if oracle_res is not None:
            assert not oracle_res["valid"], f"V8 oracle accepted assert_invalid {tid}"
        record_outcome(
            outcomes, xfails, pl.suite, tid, pipe, not accepted,
            "rejected invalid module" if not accepted else "falsely validated invalid module",
        )
    elif pl.expect_kind == "assert_trap_module":
        if oracle_res is not None:
            assert oracle_res["compile_ok"] and not oracle_res["instantiate_ok"], (
                f"V8 oracle did not trap at instantiation for {tid}"
            )
        # An uninstantiable module (e.g. OOB data segment) should be rejected at instantiation time
        record_outcome(
            outcomes, xfails, pl.suite, tid, pipe, not accepted,
            "rejected uninstantiable module" if not accepted else "falsely accepted OOB data module for lazy __init_data",
        )


def eval_runnable_plan(
    pl: ModuleRunPlan,
    pipe: str,
    pipe_res: dict[str, Any],
    oracle_res: dict[str, Any] | None,
    runner: HostRunnerProc,
    so_dir: Path,
    outcomes: list[CheckOutcome],
    xfails: dict[tuple[str, str], dict[str, str]],
) -> None:
    if oracle_res is not None and (not oracle_res["valid"] or not oracle_res["instantiate_ok"]):
        raise RuntimeError(f"V8 oracle failed runnable module {pl.suite}:{pl.mod_id}: {oracle_res}")

    ok_pipe = _pipe_ok(pipe, pipe_res, require_asm=True)

    if not ok_pipe:
        err_msg = (
            pipe_res.get("decode_err")
            or pipe_res.get("raw_decode_err")
            or pipe_res.get("norm_err")
            or pipe_res.get("asm_err")
            or "validateModule=false"
        )
        for tid, cmd in pl.commands:
            if cmd.kind == "invoke":
                continue
            record_outcome(
                outcomes, xfails, pl.suite, tid, pipe, False,
                f"pipeline rejected valid module ({err_msg})",
            )
        return

    asm_path = Path(pipe_res["asm_path"])
    so_path = so_dir / f"{pl.mod_id}_{pipe}.so"
    compile_so(asm_path, so_path)
    init_instance_state(runner, so_path, pipe_res)

    fn_meta = {f["name"]: f for f in pipe_res.get("funcs", [])}
    act_idx = 0
    for tid, cmd in pl.commands:
        if cmd.action is None:
            continue
        o_act = oracle_res["actions"][act_idx] if oracle_res is not None else None
        act_idx += 1
        fn_name = cmd.action.export_name
        meta = fn_meta.get(fn_name)
        if meta is None:
            if cmd.kind != "invoke":
                record_outcome(
                    outcomes, xfails, pl.suite, tid, pipe, False,
                    f"missing exported symbol `{fn_name}` in lowered module",
                )
            continue
        raw_args = [_signed_str_to_u64_arg(v, ty) for ty, v in cmd.action.args]
        call_tag, vals = runner.call(fn_name, DEFAULT_FUEL, raw_args)
        if call_tag != "OK":
            if cmd.kind != "invoke":
                record_outcome(outcomes, xfails, pl.suite, tid, pipe, False, f"runner error {call_tag}")
            continue
        status_u32, _rem_fuel, res0, res1, _mem_len = vals

        if cmd.kind == "invoke":
            continue
        if cmd.kind in ("assert_trap", "assert_exhaustion"):
            if o_act is not None:
                assert o_act["status"] == "trap", f"V8 oracle did not trap on {tid}: {o_act}"
            passed = status_u32 == 1
            detail = "status=1 trap" if passed else f"expected trap status=1, got status={status_u32}"
            record_outcome(outcomes, xfails, pl.suite, tid, pipe, passed, detail)
            continue

        # assert_return: compare against .wast expectation (and V8 oracle when enabled)
        exp_pairs = [tuple(x) for x in cmd.expected]
        if o_act is not None:
            assert o_act["status"] == "ok", f"V8 oracle trapped on {tid}: {o_act}"
            v8_pairs = [tuple(x) for x in o_act["values"]]
            assert v8_pairs == exp_pairs, (
                f"V8 vs wast expected mismatch on {tid}: {v8_pairs} vs {cmd.expected}"
            )
        res_tys = meta["results"]
        if status_u32 != 0:
            record_outcome(
                outcomes, xfails, pl.suite, tid, pipe, False,
                f"expected status=0 return {exp_pairs}, got status={status_u32}",
            )
            continue
        if len(res_tys) != len(exp_pairs):
            record_outcome(
                outcomes, xfails, pl.suite, tid, pipe, False,
                f"result arity mismatch: got {len(res_tys)}, expected {len(exp_pairs)}",
            )
            continue
        raw_rets = [res0, res1][: len(res_tys)]
        got_pairs = [
            (ty, _u64_to_signed_str(raw_rets[i], ty)) for i, ty in enumerate(res_tys)
        ]
        passed = got_pairs == exp_pairs
        oracle_label = "V8" if o_act is not None else "expected"
        detail = (
            f"matched {oracle_label} {got_pairs}"
            if passed
            else f"value mismatch: T/Wasm={got_pairs}, {oracle_label}={exp_pairs}"
        )
        record_outcome(outcomes, xfails, pl.suite, tid, pipe, passed, detail)


def run_oof_atomicity_checks(
    plans: list[ModuleRunPlan],
    lean_res: dict[str, dict[str, Any]],
    runner: HostRunnerProc,
    so_dir: Path,
    outcomes: list[CheckOutcome],
    xfails: dict[tuple[str, str], dict[str, str]],
) -> None:
    """Exercise GAP-6: BulkLower.lean / memory.grow partial writes on out-of-fuel (status=2)."""
    mem_plan = next(
        (p for p in plans if p.suite == "core_memory.wast" and p.classification["decode_supported"]),
        None,
    )
    if mem_plan is None or mem_plan.mod_id not in lean_res:
        return
    lr = lean_res[mem_plan.mod_id]
    for pipe in ("decode", "normalize"):
        pres = lr.get(pipe)
        if not pres or not pres.get("asm_ok"):
            continue
        so_path = so_dir / f"{mem_plan.mod_id}_{pipe}_oof.so"
        compile_so(Path(pres["asm_path"]), so_path)
        init_instance_state(runner, so_path, pres)

        # 1. memory.fill(dst=2048, val=0x5A, n=16) with fuel=1 (< bulkFuelCost(16) = 2)
        tag, vals = runner.call("mem_fill", 1, [2048, 0x5A, 16])
        assert tag == "OK", tag
        status_fill = vals[0]
        mem_fill_bytes = runner.read_mem(2048, 16)
        atomic_fill = status_fill == 2 and mem_fill_bytes == (b"\x00" * 16)
        record_outcome(
            outcomes, xfails, "oof_atomicity", "gap6_mem_fill_oof_atomic", pipe,
            atomic_fill,
            f"status={status_fill}, mem[2048..2064)={mem_fill_bytes.hex()}",
        )

        # 2. Seed [2048..2064) with 0x3C (sufficient fuel), then memory.copy(dst=2080, src=2048, n=16) with fuel=1
        tag2, vals2 = runner.call("mem_fill", DEFAULT_FUEL, [2048, 0x3C, 16])
        assert tag2 == "OK" and vals2[0] == 0
        tag3, vals3 = runner.call("mem_copy", 1, [2080, 2048, 16])
        assert tag3 == "OK"
        status_copy = vals3[0]
        mem_copy_bytes = runner.read_mem(2080, 16)
        atomic_copy = status_copy == 2 and mem_copy_bytes == (b"\x00" * 16)
        record_outcome(
            outcomes, xfails, "oof_atomicity", "gap6_mem_copy_oof_atomic", pipe,
            atomic_copy,
            f"status={status_copy}, mem[2080..2096)={mem_copy_bytes.hex()}",
        )

        # 3. memory.grow(delta=2) with fuel=1 (< 2): pre-check OOF traps cleanly without zeroing unexposed pages or updating memLen
        init_instance_state(runner, so_path, pres)
        runner.write_mem(65536, b"\xaa" * 16)
        tag4, vals4 = runner.call("mem_grow", 1, [2])
        assert tag4 == "OK"
        status_grow, rem_fuel_grow, _, _, mem_len_grow = vals4
        post_grow_bytes = runner.read_mem(65536, 16)
        atomic_grow = (
            status_grow == 2
            and rem_fuel_grow == 0
            and mem_len_grow == 65536
            and post_grow_bytes == (b"\xaa" * 16)
        )
        record_outcome(
            outcomes, xfails, "oof_atomicity", "gap6_mem_grow_oof_atomic", pipe,
            atomic_grow,
            f"status={status_grow}, rem_fuel={rem_fuel_grow}, mem_len={mem_len_grow}, page1={post_grow_bytes.hex()}",
        )


def print_matrix(
    plans: list[ModuleRunPlan],
    outcomes: list[CheckOutcome],
    use_oracle: bool = True,
) -> tuple[int, int, int, int]:
    all_ops = set()
    for pl in plans:
        all_ops.update(pl.classification.get("used_ops", []))
    expected_ops = {v for k, v in OPCODE_NAMES.items() if k not in (0x05, 0x0B)}
    missing_ops = sorted(expected_ops - all_ops)

    by_suite: dict[tuple[str, str], Counter[str]] = defaultdict(Counter)
    totals: Counter[str] = Counter()
    gaps: dict[str, list[CheckOutcome]] = defaultdict(list)
    unsup_items: list[CheckOutcome] = []

    for oc in outcomes:
        by_suite[(oc.suite, oc.pipeline)][oc.status] += 1
        totals[oc.status] += 1
        if oc.gap:
            gaps[oc.gap].append(oc)
        if oc.status == "UNSUPPORTED":
            unsup_items.append(oc)

    oracle_desc = "V8 Oracle" if use_oracle else "Expected .wast Results"
    print(f"=== WebAssembly M0 Differential Conformance Matrix (x86-64 Native + {oracle_desc}) ===")
    print(f"Opcode coverage (non-delimiter core opcodes): {len(all_ops)}/{len(expected_ops)}"
          + (f" (missing: {missing_ops})" if missing_ops else " (100% of 109 supported instructions with else)"))
    print()
    hdr = f"{'Suite':<28} {'Pipeline':<10} {'PASS':>6} {'XFAIL':>6} {'UNSUP':>6} {'XPASS':>6} {'FAIL':>6}"
    print(hdr)
    print("-" * len(hdr))
    for (suite, pipe) in sorted(by_suite):
        c = by_suite[(suite, pipe)]
        print(
            f"{suite:<28} {pipe:<10} "
            f"{c['PASS']:>6} {c['XFAIL']:>6} {c['UNSUPPORTED']:>6} {c['XPASS']:>6} {c['FAIL']:>6}"
        )
    print("-" * len(hdr))
    print(
        f"{'TOTAL':<28} {'all':<10} "
        f"{totals['PASS']:>6} {totals['XFAIL']:>6} {totals['UNSUPPORTED']:>6} "
        f"{totals['XPASS']:>6} {totals['FAIL']:>6}"
    )
    print()
    print("=== Tracked Soundness & Conformance Gaps (M0 XFAIL Baseline) ===")
    for gap_id in sorted(gaps):
        items = gaps[gap_id]
        xf_n = sum(1 for x in items if x.status == "XFAIL")
        xp_n = sum(1 for x in items if x.status == "XPASS")
        print(f"  {gap_id}: {xf_n} XFAIL, {xp_n} XPASS")
        for x in items:
            print(f"    - [{x.status}] ({x.pipeline}) {x.test_id}: {x.detail}")

    if unsup_items:
        print("\n=== Unsupported Partition Breakdown ===")
        for u in unsup_items:
            print(f"  - [UNSUPPORTED] {u.suite} ({u.test_id}): {u.detail}")

    failures = [oc for oc in outcomes if oc.status in ("FAIL", "XPASS")]
    if failures:
        print("\n=== UNEXPECTED FAILURES / XPASSES ===")
        for f in failures:
            print(f"  [{f.status}] {f.suite} ({f.pipeline}) {f.test_id}: {f.detail}")

    return totals["PASS"], totals["XFAIL"], totals["UNSUPPORTED"], totals["FAIL"] + totals["XPASS"]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--wast", action="append", default=[], help="Specific .wast file(s) to run")
    ap.add_argument("--no-scope", action="store_true", help="Disable systemd-run cgroup wrapper")
    ap.add_argument("--no-oracle", action="store_true", help="Skip Node.js V8 oracle; check against .wast expected values")
    ap.add_argument("--require-oracle", action="store_true", help="Fail if Node.js V8 oracle is unavailable")
    ap.add_argument("--json-out", default=None, help="Optional JSON summary output path (outside repo)")
    args = ap.parse_args()

    node_avail = shutil.which("node") is not None
    if args.require_oracle and not node_avail:
        print("FAIL: --require-oracle requested, but `node` is not in PATH", file=sys.stderr)
        return 2
    use_oracle = (not args.no_oracle) and node_avail

    suite_files = (
        [Path(w).resolve() for w in args.wast]
        if args.wast
        else sorted(SUITES_DIR.glob("*.wast"))
    )
    use_scope = (not args.no_scope) and _systemd_available()
    xfails = load_xfail_map()
    plans = collect_plans(suite_files)
    oracle_map = run_v8_oracle(plans) if use_oracle else None

    outcomes: list[CheckOutcome] = []
    with tempfile.TemporaryDirectory(prefix="leanqbe_wasm_m0_") as td:
        tmp_dir = Path(td)
        so_dir = tmp_dir / "so"
        so_dir.mkdir(parents=True, exist_ok=True)
        runner_bin = tmp_dir / "wasm_host_runner"
        _run_cmd(
            [
                "cc",
                "-O2",
                "-Wall",
                "-Wextra",
                "-Werror",
                str(HOST_RUNNER_C),
                str(TRAMPOLINE_S),
                "-ldl",
                "-o",
                str(runner_bin),
            ],
            timeout_s=30,
        )

        lean_res = run_lean_bridge(plans, tmp_dir, use_scope=use_scope)
        runner = HostRunnerProc(runner_bin)
        try:
            for pl in plans:
                cls = pl.classification
                if not pl.wasm_bytes:
                    outcomes.append(
                        CheckOutcome(
                            pl.suite, pl.test_id or pl.mod_id, "both", "UNSUPPORTED",
                            ",".join(cls["normalize_reasons"]),
                        )
                    )
                    continue
                if pl.mod_id not in lean_res:
                    reasons = ",".join(cls["normalize_reasons"]) or "unsupported"
                    n_cmds = max(1, sum(1 for _, c in pl.commands if c.kind != "invoke"))
                    for _ in range(n_cmds):
                        outcomes.append(
                            CheckOutcome(
                                pl.suite, pl.test_id or pl.mod_id, "both", "UNSUPPORTED", reasons
                            )
                        )
                    continue

                lr = lean_res[pl.mod_id]
                ores = oracle_map[pl.mod_id] if oracle_map is not None else None
                for pipe in ("decode", "normalize"):
                    pres = lr.get(pipe)
                    if pres is None:
                        continue
                    if pl.expect_kind is not None:
                        eval_negative_plan(pl, pipe, pres, ores, outcomes, xfails)
                    else:
                        eval_runnable_plan(
                            pl, pipe, pres, ores, runner, so_dir, outcomes, xfails
                        )

            run_oof_atomicity_checks(plans, lean_res, runner, so_dir, outcomes, xfails)
        finally:
            runner.close()

    n_pass, n_xfail, n_unsup, n_bad = print_matrix(plans, outcomes, use_oracle=use_oracle)
    if args.json_out:
        Path(args.json_out).write_text(
            json.dumps(
                {
                    "pass": n_pass,
                    "xfail": n_xfail,
                    "unsupported": n_unsup,
                    "bad": n_bad,
                    "outcomes": [vars(o) for o in outcomes],
                },
                indent=2,
            ),
            encoding="utf-8",
        )
    return 0 if n_bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
