#!/usr/bin/env python3
"""Automated Dual-Arch Bare-Metal DevRez A/B Regression Gate (BLD-3).

Orchestrates paired interleaved A/B benchmarks on bare-metal x86-64 and/or ARM64
DevRez nodes with a strict 4-layer zero-leak lease guard, computes interleaved
per-suite and per-CNF medians, `LeanQbe / clang -O3` and `Cand / Base` geomean
ratios, bootstrap 95% CI + paired Wilcoxon signed-rank + sign-test verdicts
(`KEEP` / `DROP` / `INCONCLUSIVE`), and emits Markdown + JSON reports.

Pure Python 3 stdlib only (no third-party dependencies).
"""
from __future__ import annotations

import argparse
import datetime
import json
import math
import os
import pathlib
import random
import re
import shlex
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
from typing import Any, Callable

sys.dont_write_bytecode = True

ROOT = pathlib.Path(__file__).resolve().parents[2]
RES_BIN = "/google/bin/releases/corp-volcano-devrez-cli/reservation.par"
NE_BIN = "/google/bin/releases/msv-eng/clis/ne/node_entities_cli"
DEFAULT_POOL = "kernel-development"
DEFAULT_DURATION = "1h"
MAX_DURATION_SECONDS = 3600

ARCH_FAMILIES: dict[str, list[tuple[str, str]]] = {
    "x86_64": [("astoria", "turin"), ("astoria", "genoa"), ("arcadia", "milan")],
    "aarch64": [("athena", "maple"), ("conan", "altra")],
}

SUITE_ORDER: list[tuple[str, str]] = [
    ("collatz", "Collatz"),
    ("lrat", "LRAT"),
    ("uf", "UnionFind"),
    ("bignum", "BigNum"),
    ("arisca", "Arisca"),
    ("bv", "Bitblast"),
    ("cec", "Cec"),
    ("kissat", "Kissat"),
]

SSH_OPTS = [
    "-o", "BatchMode=yes",
    "-o", "StrictHostKeyChecking=no",
    "-o", "UserKnownHostsFile=/dev/null",
    "-o", "ConnectTimeout=15",
]


class GateError(RuntimeError):
    """Base error for DevRez A/B gate."""


class LeaseLeakError(GateError):
    """Raised when pre-audit or post-audit detects active/leaked DevRez leases."""


class SmartNICError(GateError):
    """Raised when node resolution or lscpu lands on a SmartNIC or wrong ISA."""


def normalize_arch(raw: str) -> str:
    low = raw.strip().lower()
    if low in ("x86_64", "x64", "amd64"):
        return "x86_64"
    if low in ("aarch64", "arm64"):
        return "aarch64"
    raise ValueError(f"Unsupported architecture '{raw}' (expected x86_64|aarch64|both)")


def parse_arch_list(raw: str) -> list[str]:
    low = raw.strip().lower()
    if low in ("both", "all"):
        return ["x86_64", "aarch64"]
    arches: list[str] = []
    for tok in raw.split(","):
        if not tok.strip():
            continue
        norm = normalize_arch(tok)
        if norm not in arches:
            arches.append(norm)
    if not arches:
        raise ValueError("No architectures specified")
    return arches


def parse_duration_seconds(dur: str) -> int:
    m = re.fullmatch(r"(\d+)\s*([smh])", dur.strip().lower())
    if not m:
        raise ValueError(f"Invalid --duration '{dur}' (expected e.g. 30m, 1h)")
    val = int(m.group(1))
    unit = m.group(2)
    mult = {"s": 1, "m": 60, "h": 3600}[unit]
    return val * mult


def geomean(xs: list[float]) -> float:
    valid = [x for x in xs if x > 0.0 and not math.isnan(x) and not math.isinf(x)]
    if not valid:
        return float("nan")
    return math.exp(sum(math.log(x) for x in valid) / len(valid))


def inspect_static_elf(path: pathlib.Path) -> tuple[str, bool]:
    """Return `(elf_arch, has_pt_interp)` from ELF64 header + program headers."""
    with path.open("rb") as f:
        ehdr = f.read(64)
        if len(ehdr) < 64 or ehdr[:4] != b"\x7fELF":
            raise GateError(f"{path}: not an ELF binary")
        if ehdr[4] != 2 or ehdr[5] != 1:
            raise GateError(f"{path}: expected 64-bit little-endian ELF (class={ehdr[4]}, data={ehdr[5]})")
        e_machine = struct.unpack("<H", ehdr[18:20])[0]
        e_phoff = struct.unpack("<Q", ehdr[32:40])[0]
        e_phentsize = struct.unpack("<H", ehdr[54:56])[0]
        e_phnum = struct.unpack("<H", ehdr[56:58])[0]
        has_interp = False
        if e_phoff and e_phnum and e_phentsize >= 4:
            f.seek(e_phoff)
            for _ in range(e_phnum):
                phdr = f.read(e_phentsize)
                if len(phdr) < 4:
                    break
                if struct.unpack("<I", phdr[:4])[0] == 3:
                    has_interp = True
                    break
    arch_name = {0x3E: "x86_64", 0xB7: "aarch64"}.get(e_machine, f"unknown(0x{e_machine:x})")
    return arch_name, has_interp


def validate_static_bundle(bundle_dir: pathlib.Path, target_arch: str) -> list[str]:
    """Validate executable static ELF binaries in `<bundle_dir>/bin` match `target_arch`."""
    bin_dir = bundle_dir / "bin"
    if not bin_dir.is_dir():
        return [f"missing bundle bin directory: {bin_dir}"]
    bins = sorted(p for p in bin_dir.iterdir() if p.is_file() and os.access(p, os.X_OK))
    if not bins:
        return [f"no executable binaries in {bin_dir}"]
    errs: list[str] = []
    for bp in bins:
        try:
            elf_arch, has_interp = inspect_static_elf(bp)
            if elf_arch != target_arch:
                errs.append(f"{bp}: ELF arch '{elf_arch}' != target '{target_arch}'")
            if has_interp:
                errs.append(f"{bp}: has PT_INTERP (must be statically linked)")
        except Exception as exc:
            errs.append(str(exc))
    return errs


def resolve_arch_bundle_dir(base_or_root: pathlib.Path, arch: str) -> pathlib.Path:
    """Resolve either `<dir>` directly or `<dir>/<arch>` / `<dir>/<short_arch>`."""
    if (base_or_root / "bin").is_dir():
        return base_or_root
    short = "x64" if arch == "x86_64" else "arm64"
    for sub in (arch, short):
        cand = base_or_root / sub
        if (cand / "bin").is_dir():
            return cand
    return base_or_root


def build_bundle_commands(
    sha: str,
    arch: str,
    out_dir: pathlib.Path,
    worktree_dir: pathlib.Path,
    speculative: bool = False,
    include_kissat_cli: bool = False,
) -> list[list[str]]:
    """Construct exact shell commands to build a static C0 + optional Kissat bundle for a SHA."""
    short = "x64" if arch == "x86_64" else "arm64"
    cmds: list[list[str]] = [
        ["git", "-C", str(ROOT), "worktree", "add", "--detach", str(worktree_dir), sha],
        [
            "bash", str(worktree_dir / "bench/emit_c0_ratios_static.sh"),
            "--arch", arch,
            "--out-dir", str(out_dir),
        ],
    ]
    if include_kissat_cli:
        ks_cmd = [
            "bash", str(worktree_dir / "bench/kissat/build_solver.sh"),
            "--module", "KissatFidelity",
            "--arch", short,
            "-o", str(out_dir / "bin/kissat_cli_qbe"),
        ]
        if speculative:
            ks_cmd.append("--allow-uncertified")
        cmds.append(ks_cmd)
    return cmds


def parse_active_leases(raw_json: str) -> list[dict[str, Any]]:
    """Parse `reservation.par --agent list --json` output into a list of lease dicts."""
    stripped = raw_json.strip()
    if not stripped:
        return []
    data = json.loads(stripped)
    if isinstance(data, list):
        return [d for d in data if isinstance(d, dict)]
    if isinstance(data, dict):
        for key in ("reservations", "leases", "items"):
            val = data.get(key)
            if isinstance(val, list):
                return [d for d in val if isinstance(d, dict)]
        if data.get("reservation_id") or data.get("id"):
            return [data]
        return []
    raise GateError(f"Unexpected reservation list JSON type: {type(data).__name__}")


def parse_reservation_output(raw_json: str) -> tuple[str, str]:
    """Parse `(lease_id, base_host)` from `reservation.par --agent request --json`."""
    d = json.loads(raw_json)
    lease_id = str(d.get("reservation_id") or d.get("id") or "").strip()
    hosts = d.get("hostnames") or d.get("hosts") or []
    base_host = str(hosts[0]).strip() if hosts else ""
    if not lease_id or not base_host:
        raise GateError(f"Failed to parse lease_id/base_host from reservation JSON: {raw_json!r}")
    return lease_id, base_host


def resolve_compute_host(base_host: str, arch: str, ne_output: str) -> str:
    """Layer-3 pre-SSH SmartNIC guard: parse `node_entities_cli lookup` avoiding DIORITE_ACC."""
    target_arch = "X86_64" if arch == "x86_64" else "ARM64"
    blocks = re.split(r"(?m)^(?=Entity\s+)", ne_output)
    cands: list[tuple[int, str]] = []
    saw_diorite_only = False
    for b in blocks:
        if "DIORITE_ACC" in b:
            saw_diorite_only = True
            continue
        if target_arch in b:
            m = re.search(r"(?i)(?:hostname|fqdn|machine_name|name)\s*[:=]\s*([a-z0-9_-]+)", b)
            if m:
                h = m.group(1).split(".")[0]
                if h.startswith(base_host):
                    cands.append((0 if "-n1" in h else 1, h))
    if cands:
        cands.sort(key=(lambda x: x[0]) if arch == "aarch64" else (lambda x: -x[0]))
        return cands[0][1]
    if saw_diorite_only and "Entity" in ne_output:
        raise SmartNICError(
            f"node_entities_cli returned only DIORITE_ACC entities for {base_host} ({arch})"
        )
    return base_host


def check_remote_lscpu(lscpu_out: str, arch: str) -> None:
    """Layer-3 post-SSH SmartNIC & ISA guard."""
    if arch == "x86_64":
        if "x86_64" not in lscpu_out:
            raise SmartNICError(f"Remote host is not x86_64:\n{lscpu_out[:400]}")
    else:
        if "aarch64" not in lscpu_out:
            raise SmartNICError(f"Remote host is not aarch64:\n{lscpu_out[:400]}")
        if "0xd0c" in lscpu_out and re.search(r"^CPU\(s\):\s*16\b", lscpu_out, re.MULTILINE):
            raise SmartNICError("Landed on 16-core Diorite SmartNIC (0xd0c, CPU(s): 16)! Aborting.")


CommandRunner = Callable[[list[str], float], subprocess.CompletedProcess[str]]


def default_command_runner(cmd: list[str], timeout_s: float) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s, check=False)


class DevRezLeaseGuard:
    """4-layer zero-leak DevRez lease lifecycle manager."""

    def __init__(
        self,
        arch: str,
        pool: str = DEFAULT_POOL,
        duration: str = DEFAULT_DURATION,
        purpose: str = "LeanQbe BLD-3 bare-metal A/B gate",
        res_bin: str = RES_BIN,
        ne_bin: str = NE_BIN,
        runner: CommandRunner = default_command_runner,
    ) -> None:
        self.arch = normalize_arch(arch)
        self.pool = pool
        if parse_duration_seconds(duration) > MAX_DURATION_SECONDS:
            raise ValueError(f"Refusing DevRez duration '{duration}' > 1h zero-leak cap")
        self.duration = duration
        self.purpose = purpose
        self.res_bin = res_bin
        self.ne_bin = ne_bin
        self.runner = runner
        self.lease_id: str | None = None
        self.compute_fqdn: str | None = None
        self.remote_dir: str | None = None
        self.audit_log: list[dict[str, Any]] = []

    def _run_checked(self, cmd: list[str], timeout_s: float, desc: str) -> str:
        res = self.runner(cmd, timeout_s)
        if res.returncode != 0:
            raise GateError(f"{desc} failed (rc={res.returncode}): {res.stderr or res.stdout}")
        return res.stdout

    def layer1_preflight(self, bundle_dirs: list[pathlib.Path]) -> None:
        """Layer 1: ProdSSH/gcert + static ELF check + pre-audit reservation list == 0."""
        self._run_checked(["gcertstatus"], 15.0, "gcertstatus")
        ssh_list = self._run_checked(["ssh-add", "-L"], 15.0, "ssh-add -L")
        if "id_ecdsa_google" not in ssh_list:
            raise GateError("No ProdSSH cert (id_ecdsa_google) in SSH_AUTH_SOCK")
        for bdir in bundle_dirs:
            errs = validate_static_bundle(bdir, self.arch)
            if errs:
                raise GateError("Static bundle validation failed:\n  " + "\n  ".join(errs))
        pre_raw = self._run_checked([self.res_bin, "--agent", "list", "--json"], 20.0, "DevRez pre-audit")
        active = parse_active_leases(pre_raw)
        self.audit_log.append({"stage": "pre_audit", "active_count": len(active), "leases": active})
        if len(active) != 0:
            raise LeaseLeakError(
                f"Pre-audit failed: {len(active)} active DevRez lease(s) already present: {active}"
            )

    def layer2_acquire_lease(self) -> tuple[str, str]:
        """Layer 2: Acquire bounded 1h lease via DPQ with arch family fallback."""
        families = ARCH_FAMILIES[self.arch]
        last_err = ""
        for fam, gen in families:
            cmd = [
                self.res_bin, "--agent", "request",
                "-o", self.pool,
                "-f", fam,
                "-g", gen,
                "--setup_name=*",
                f"--duration={self.duration}",
                "--cli_poll_timeout=8m",
                "--purpose", f"{self.purpose} ({self.arch})",
                "--json",
            ]
            res = self.runner(cmd, 600.0)
            if res.returncode == 0:
                lease_id, base_host = parse_reservation_output(res.stdout)
                self.lease_id = lease_id
                self.audit_log.append({
                    "stage": "acquired",
                    "lease_id": lease_id,
                    "base_host": base_host,
                    "family": fam,
                    "genus": gen,
                })
                return lease_id, base_host
            last_err = res.stderr or res.stdout
        raise GateError(f"Failed to acquire DevRez lease for {self.arch}: {last_err}")

    def layer3_smartnic_guard(self, base_host: str, remote_dir: str) -> str:
        """Layer 3: node_entities_cli DIORITE_ACC filter + post-SSH lscpu check."""
        ne_res = self.runner([self.ne_bin, "lookup", base_host], 30.0)
        ne_out = ne_res.stdout if ne_res.returncode == 0 else (ne_res.stdout + ne_res.stderr)
        compute_host = resolve_compute_host(base_host, self.arch, ne_out)
        compute_fqdn = f"{compute_host}.prod.google.com"
        self.compute_fqdn = compute_fqdn
        self.remote_dir = remote_dir
        lscpu_out = self._run_checked(
            ["ssh", *SSH_OPTS, f"root@{compute_fqdn}", "uname -a; lscpu"],
            30.0,
            f"post-SSH lscpu on {compute_fqdn}",
        )
        check_remote_lscpu(lscpu_out, self.arch)
        self.audit_log.append({"stage": "smartnic_ok", "compute_fqdn": compute_fqdn})
        return compute_fqdn

    def layer4_cleanup(self) -> None:
        """Layer 4: Clean remote dir, retry release x3, Stubby fallback, post-audit == 0."""
        errors: list[str] = []
        if self.compute_fqdn and self.remote_dir:
            try:
                self.runner(
                    ["ssh", *SSH_OPTS, f"root@{self.compute_fqdn}", f"rm -rf {shlex.quote(self.remote_dir)}"],
                    25.0,
                )
            except Exception as exc:
                errors.append(f"remote cleanup error: {exc}")

        if self.lease_id:
            released = False
            for _ in range(3):
                try:
                    res = self.runner([self.res_bin, "release", self.lease_id], 25.0)
                    if res.returncode == 0:
                        released = True
                        break
                except Exception:
                    pass
            try:
                chk = self.runner([self.res_bin, "--agent", "list", "--json"], 20.0)
                still_listed = any(
                    (d.get("reservation_id") or d.get("id")) == self.lease_id
                    for d in parse_active_leases(chk.stdout)
                )
            except Exception:
                still_listed = not released
            if still_listed:
                self.runner(
                    [
                        "stubby", "call", "blade:ti-devrez-devrez",
                        "DevRezService.DeleteReservation",
                        f"reservation_id: '{self.lease_id}'",
                    ],
                    25.0,
                )

        post_res = self.runner([self.res_bin, "--agent", "list", "--json"], 20.0)
        if post_res.returncode != 0:
            errors.append(f"post-audit list failed: {post_res.stderr or post_res.stdout}")
            active = []
        else:
            active = parse_active_leases(post_res.stdout)
        self.audit_log.append({"stage": "post_audit", "active_count": len(active), "leases": active})
        if len(active) != 0:
            raise LeaseLeakError(
                f"Post-audit failed: {len(active)} active DevRez lease(s) remain: {active}"
            )
        if errors:
            raise GateError("; ".join(errors))


def render_devrez_shell_script(
    arch: str,
    base_dir: pathlib.Path,
    cand_dir: pathlib.Path,
    out_dir: pathlib.Path,
    reps: int = 5,
    suites: str = "all",
    timeout_s: float = 120.0,
    floor_ms: float = 0.05,
    pool: str = DEFAULT_POOL,
    duration: str = DEFAULT_DURATION,
) -> str:
    """Render the 4-layer zero-leak shell wrapper for dry-run inspection or execution."""
    arch = normalize_arch(arch)
    if parse_duration_seconds(duration) > MAX_DURATION_SECONDS:
        raise ValueError(f"Duration '{duration}' exceeds 1h cap")
    fam_lines = (
        '  REQ_OUT="$(acquire_lease astoria turin || acquire_lease astoria genoa || acquire_lease arcadia milan)"'
        if arch == "x86_64"
        else '  REQ_OUT="$(acquire_lease athena maple || acquire_lease conan altra)"'
    )
    return f"""#!/usr/bin/env bash
set -euo pipefail
ARCH="{arch}"
BASE_DIR={shlex.quote(str(base_dir))}
CAND_DIR={shlex.quote(str(cand_dir))}
OUT_DIR={shlex.quote(str(out_dir))}
RES="{RES_BIN}"
NE="{NE_BIN}"
mkdir -p "$OUT_DIR"

# Layer 1: Pre-flight + Pre-audit == 0
gcertstatus >/dev/null
ssh-add -L | grep -q 'id_ecdsa_google'
PRE_JSON="$(timeout 20 "$RES" --agent list --json)"
python3 -c 'import json,sys; d=json.loads(sys.stdin.read() or "[]"); n=len(d if isinstance(d,list) else d.get("reservations",[])); assert n==0, f"Pre-audit leaked leases: {{n}}"' <<< "$PRE_JSON"

LEASE_ID=""
COMPUTE_FQDN=""
REMOTE_DIR="/export/hda3/tmp/leanqbe_ab_${{ARCH}}_$(date -u +%Y%m%d_%H%M%S)_$$"
SSH_OPTS=(-o BatchMode=yes -o StrictHostKeyChecking=no -o UserKnownHostsFile=/dev/null -o ConnectTimeout=15)

# Layer 4: Guaranteed cleanup + Post-audit == 0
cleanup() {{
  local rc=$?
  trap - EXIT INT TERM HUP QUIT
  if [[ -n "$COMPUTE_FQDN" ]]; then
    timeout 25 ssh "${{SSH_OPTS[@]}}" "root@${{COMPUTE_FQDN}}" "rm -rf '${{REMOTE_DIR}}'" 2>/dev/null || true
  fi
  if [[ -n "$LEASE_ID" ]]; then
    for attempt in 1 2 3; do
      if timeout 25 "$RES" release "$LEASE_ID" 2>&1; then break; fi
      sleep 2
    done
    if timeout 20 "$RES" --agent list --json | grep -q "$LEASE_ID"; then
      timeout 25 stubby call blade:ti-devrez-devrez DevRezService.DeleteReservation "reservation_id: '${{LEASE_ID}}'" || true
    fi
  fi
  POST_JSON="$(timeout 20 "$RES" --agent list --json || true)"
  python3 -c 'import json,sys; d=json.loads(sys.stdin.read() or "[]"); n=len(d if isinstance(d,list) else d.get("reservations",[])); assert n==0, f"Post-audit leaked leases: {{n}}"' <<< "$POST_JSON"
  exit "$rc"
}}
trap cleanup EXIT INT TERM HUP QUIT

# Layer 2: Bounded {duration} lease
acquire_lease() {{
  timeout 600 "$RES" --agent request -o "{pool}" -f "$1" -g "$2" --setup_name='*' \\
    --duration={duration} --cli_poll_timeout=8m --purpose="LeanQbe BLD-3 A/B ${{ARCH}}" --json
}}
{fam_lines}
LEASE_ID="$(python3 -c 'import json,sys; d=json.load(sys.stdin); print(d.get("reservation_id") or d.get("id") or "")' <<< "$REQ_OUT")"
BASE_HOST="$(python3 -c 'import json,sys; d=json.load(sys.stdin); h=d.get("hostnames") or d.get("hosts") or []; print(h[0] if h else "")' <<< "$REQ_OUT")"

# Layer 3: SmartNIC guard (node_entities_cli DIORITE_ACC filter + post-SSH lscpu)
NE_OUT="$("$NE" lookup "$BASE_HOST" 2>&1 || true)"
COMPUTE_HOST="$(python3 - "$BASE_HOST" "$ARCH" "$NE_OUT" <<'PY'
import re, sys
base, arch, txt = sys.argv[1], sys.argv[2], sys.argv[3]
tgt = "X86_64" if arch == "x86_64" else "ARM64"
cands = []
for b in re.split(r"(?m)^(?=Entity\\s+)", txt):
    if "DIORITE_ACC" in b or tgt not in b:
        continue
    m = re.search(r"(?i)(?:hostname|fqdn|machine_name|name)\\s*[:=]\\s*([a-z0-9_-]+)", b)
    if m and m.group(1).split(".")[0].startswith(base):
        h = m.group(1).split(".")[0]
        cands.append((0 if "-n1" in h else 1, h))
cands.sort(key=(lambda x: x[0]) if arch == "aarch64" else (lambda x: -x[0]))
print(cands[0][1] if cands else base)
PY
)"
COMPUTE_FQDN="${{COMPUTE_HOST}}.prod.google.com"
LSCPU_OUT="$(ssh "${{SSH_OPTS[@]}}" "root@${{COMPUTE_FQDN}}" "uname -a; lscpu")"
if [[ "$ARCH" == "x86_64" ]]; then
  echo "$LSCPU_OUT" | grep -q "x86_64" || {{ echo "ERROR: not x86_64!" >&2; exit 6; }}
else
  echo "$LSCPU_OUT" | grep -q "aarch64" || {{ echo "ERROR: not aarch64!" >&2; exit 6; }}
  if echo "$LSCPU_OUT" | grep -q "0xd0c" && echo "$LSCPU_OUT" | grep -Eq "^CPU\\(s\\):\\s*16\\b"; then
    echo "ERROR: landed on 16-core Diorite SmartNIC! Aborting." >&2; exit 6
  fi
fi

# Stage both bundles & run paired interleaved A/B on pinned core
ssh "${{SSH_OPTS[@]}}" "root@${{COMPUTE_FQDN}}" "mkdir -p '${{REMOTE_DIR}}/base' '${{REMOTE_DIR}}/cand'"
tar -C "$BASE_DIR" -cf - . | gzip -1 | ssh "${{SSH_OPTS[@]}}" "root@${{COMPUTE_FQDN}}" "tar -xzf - -C '${{REMOTE_DIR}}/base'"
tar -C "$CAND_DIR" -cf - . | gzip -1 | ssh "${{SSH_OPTS[@]}}" "root@${{COMPUTE_FQDN}}" "tar -xzf - -C '${{REMOTE_DIR}}/cand'"
ssh "${{SSH_OPTS[@]}}" "root@${{COMPUTE_FQDN}}" <<REMOTE_PY
{render_paired_interleaved_remote_script(
    base_dir="${REMOTE_DIR}/base",
    cand_dir="${REMOTE_DIR}/cand",
    out_json="${REMOTE_DIR}/paired_ab.json",
    reps=reps,
    suites=suites,
    timeout_s=timeout_s,
    floor_ms=floor_ms,
)}
REMOTE_PY
scp "${{SSH_OPTS[@]}}" "root@${{COMPUTE_FQDN}}:${{REMOTE_DIR}}/paired_ab.json" "$OUT_DIR/paired_ab.json"
"""


def render_paired_interleaved_remote_script(
    base_dir: str,
    cand_dir: str,
    out_json: str,
    reps: int,
    suites: str,
    timeout_s: float,
    floor_ms: float,
) -> str:
    """Self-contained Python command run on the leased DevRez node to interleave base & cand per-rep."""
    return (
        "python3 - <<'PY'\n"
        "import importlib.util, json, pathlib, statistics, sys\n"
        f"base_dir = pathlib.Path({base_dir!r})\n"
        f"cand_dir = pathlib.Path({cand_dir!r})\n"
        "spec = importlib.util.spec_from_file_location('rcr', str(base_dir / 'run_c0_ratios_remote.py'))\n"
        "rcr = importlib.util.module_from_spec(spec)\n"
        "spec.loader.exec_module(rcr)\n"
        f"reps = {reps}\n"
        "base_reps, cand_reps = [], []\n"
        "for rep in range(reps):\n"
        "    order = [('base', base_dir, base_reps), ('cand', cand_dir, cand_reps)] if rep % 2 == 0 else [('cand', cand_dir, cand_reps), ('base', base_dir, base_reps)]\n"
        "    for tag, bdir, acc in order:\n"
        "        out_p = pathlib.Path('/tmp') / f'ab_{tag}_rep{rep}.json'\n"
        f"        rc = rcr.main(['--bundle-dir', str(bdir), '--reps', '1', '--suites', {suites!r}, '--timeout', {str(timeout_s)!r}, '--floor-ms', {str(floor_ms)!r}, '--format', 'json', '--out-json', str(out_p)])\n"
        "        if rc != 0: raise SystemExit(rc)\n"
        "        acc.append(json.loads(out_p.read_text(encoding='utf-8')))\n"
        "def merge(rep_docs):\n"
        "    doc = dict(rep_docs[0])\n"
        "    merged = []\n"
        "    for idx, w in enumerate(doc['per_workload']):\n"
        "        nw = dict(w)\n"
        "        cs = [d['per_workload'][idx]['c_samples_ms'][0] for d in rep_docs]\n"
        "        qs = [d['per_workload'][idx]['qbe_samples_ms'][0] for d in rep_docs if d['per_workload'][idx]['qbe_samples_ms']]\n"
        "        nw['c_samples_ms'] = cs\n"
        "        nw['c_ms'] = min(cs)\n"
        "        nw['c_median_ms'] = statistics.median(cs)\n"
        "        if qs:\n"
        "            nw['qbe_samples_ms'] = qs\n"
        "            nw['qbe_ms'] = min(qs)\n"
        "            nw['qbe_median_ms'] = statistics.median(qs)\n"
        "            nw['ratio'] = nw['qbe_median_ms'] / nw['c_median_ms'] if nw['c_median_ms'] > 0 else None\n"
        "        merged.append(nw)\n"
        "    doc['per_workload'] = merged\n"
        "    doc['meta']['reps'] = len(rep_docs)\n"
        "    return doc\n"
        f"pathlib.Path({out_json!r}).write_text(json.dumps({{'base': merge(base_reps), 'cand': merge(cand_reps)}}, indent=2))\n"
        "PY"
    )


def wilcoxon_signed_rank_test(log_diffs: list[float]) -> dict[str, Any]:
    """Paired two-sided Wilcoxon signed-rank test on log(cand / base) differences."""
    nonzero = [d for d in log_diffs if abs(d) > 1e-12]
    m = len(nonzero)
    if m == 0:
        return {"n_nonzero": 0, "w_plus": 0.0, "w_minus": 0.0, "w_stat": 0.0, "p_value": 1.0, "method": "none"}

    # Rank |d_i| with average ranks for ties.
    indexed = sorted(enumerate(nonzero), key=lambda x: abs(x[1]))
    ranks = [0.0] * m
    tie_groups: list[int] = []
    i = 0
    while i < m:
        j = i + 1
        while j < m and abs(abs(indexed[j][1]) - abs(indexed[i][1])) <= 1e-12:
            j += 1
        avg_rank = 0.5 * ((i + 1) + j)
        for k in range(i, j):
            ranks[indexed[k][0]] = avg_rank
        if j - i > 1:
            tie_groups.append(j - i)
        i = j

    w_plus = sum(ranks[idx] for idx, val in enumerate(nonzero) if val > 0.0)
    w_minus = sum(ranks[idx] for idx, val in enumerate(nonzero) if val < 0.0)
    w_stat = min(w_plus, w_minus)

    # Exact permutation DP for m <= 20 without ties (or tiny tie-free counts)
    if m <= 20 and not tie_groups:
        max_sum = m * (m + 1) // 2
        dp = [0] * (max_sum + 1)
        dp[0] = 1
        for r in range(1, m + 1):
            for s in range(max_sum, r - 1, -1):
                dp[s] += dp[s - r]
        w_int = int(round(w_stat))
        tail = sum(dp[s] for s in range(0, w_int + 1))
        p_val = min(1.0, 2.0 * tail / (1 << m))
        return {
            "n_nonzero": m,
            "w_plus": w_plus,
            "w_minus": w_minus,
            "w_stat": w_stat,
            "p_value": p_val,
            "method": "exact_dp",
        }

    mean_w = m * (m + 1) / 4.0
    tie_corr = sum(t * (t * t - 1) for t in tie_groups) / 48.0
    var_w = m * (m + 1) * (2 * m + 1) / 24.0 - tie_corr
    if var_w <= 0.0:
        return {"n_nonzero": m, "w_plus": w_plus, "w_minus": w_minus, "w_stat": w_stat, "p_value": 1.0, "method": "degenerate"}
    z = (abs(w_stat - mean_w) - 0.5) / math.sqrt(var_w)
    z = max(0.0, z)
    p_val = min(1.0, math.erfc(z / math.sqrt(2.0)))
    return {
        "n_nonzero": m,
        "w_plus": w_plus,
        "w_minus": w_minus,
        "w_stat": w_stat,
        "p_value": p_val,
        "method": "normal_approx",
    }


def paired_sign_test(ratios: list[float], tie_tol: float = 1e-6) -> dict[str, Any]:
    """Exact two-sided binomial sign test on paired Cand/Base ratios."""
    wins = sum(1 for r in ratios if r < 1.0 - tie_tol)
    losses = sum(1 for r in ratios if r > 1.0 + tie_tol)
    ties = len(ratios) - wins - losses
    m = wins + losses
    if m == 0:
        return {"wins": wins, "ties": ties, "losses": losses, "p_value": 1.0}
    k = min(wins, losses)
    tail = sum(math.comb(m, i) for i in range(k + 1))
    p_val = min(1.0, 2.0 * tail / (1 << m))
    return {"wins": wins, "ties": ties, "losses": losses, "p_value": p_val}


def bootstrap_geomean_ci(
    ratios: list[float],
    rep_ratio_pool: list[float] | None = None,
    iters: int = 2000,
    seed: int = 20261206,
) -> dict[str, Any]:
    """Compute deterministic percentile bootstrap 95% CI on geomean(Cand/Base)."""
    sample_src = ratios if (len(ratios) >= 4 or not rep_ratio_pool) else rep_ratio_pool
    n = len(sample_src)
    if n == 0:
        return {"ci_low": None, "ci_high": None, "iters": 0, "source": "empty"}
    if n == 1:
        val = sample_src[0]
        return {"ci_low": val, "ci_high": val, "iters": 1, "source": "single"}
    rng = random.Random(seed)
    logs = [math.log(max(x, 1e-12)) for x in sample_src]
    boots: list[float] = []
    for _ in range(iters):
        s = sum(logs[rng.randrange(n)] for _ in range(n)) / n
        boots.append(math.exp(s))
    boots.sort()
    lo_idx = max(0, int(0.025 * iters))
    hi_idx = min(iters - 1, int(0.975 * iters))
    return {
        "ci_low": boots[lo_idx],
        "ci_high": boots[hi_idx],
        "iters": iters,
        "source": "workloads" if sample_src is ratios else "paired_reps",
    }


def _extract_workload_metrics(rec: dict[str, Any]) -> dict[str, Any]:
    c_samples = [float(x) for x in rec.get("c_samples_ms", []) if x is not None]
    q_samples = [float(x) for x in rec.get("qbe_samples_ms", []) if x is not None]
    c_med = float(rec["c_median_ms"]) if rec.get("c_median_ms") is not None else (
        statistics.median(c_samples) if c_samples else float(rec.get("c_ms", 0.0))
    )
    if rec.get("qbe_median_ms") is not None:
        q_med: float | None = float(rec["qbe_median_ms"])
    elif q_samples:
        q_med = statistics.median(q_samples)
    elif rec.get("qbe_ms") is not None:
        q_med = float(rec["qbe_ms"])
    else:
        q_med = None
    return {
        "program": rec.get("program", "Unknown"),
        "key": rec["key"],
        "label": rec.get("label", rec["key"]),
        "rc": rec.get("rc"),
        "chk": str(rec.get("chk", "")),
        "c_med_ms": c_med,
        "c_min_ms": float(rec.get("c_ms", min(c_samples) if c_samples else c_med)),
        "qbe_med_ms": q_med,
        "qbe_min_ms": float(rec["qbe_ms"]) if rec.get("qbe_ms") is not None else (min(q_samples) if q_samples else q_med),
        "c_samples_ms": c_samples,
        "qbe_samples_ms": q_samples,
    }


def compute_ab_gate(
    base_doc: dict[str, Any],
    cand_doc: dict[str, Any],
    arch: str = "x86_64",
    alpha: float = 0.05,
    keep_threshold: float = 0.995,
    drop_threshold: float = 1.005,
    bootstrap_iters: int = 2000,
    bootstrap_seed: int = 20261206,
    floor_ms: float = 0.05,
) -> dict[str, Any]:
    """Compare Base vs Cand benchmark JSON docs and emit KEEP / DROP / INCONCLUSIVE gate verdict."""
    base_map = {w["key"]: _extract_workload_metrics(w) for w in base_doc.get("per_workload", [])}
    cand_map = {w["key"]: _extract_workload_metrics(w) for w in cand_doc.get("per_workload", [])}
    ordered_keys = [w["key"] for w in base_doc.get("per_workload", []) if w["key"] in cand_map]
    if not ordered_keys:
        raise GateError("No overlapping workload keys between base and candidate JSON reports")

    parity_failures: list[str] = []
    if not base_doc.get("overall", {}).get("parity_ok", True):
        parity_failures.extend(f"base: {f}" for f in base_doc.get("overall", {}).get("failures", ["parity_ok=False"]))
    if not cand_doc.get("overall", {}).get("parity_ok", True):
        parity_failures.extend(f"cand: {f}" for f in cand_doc.get("overall", {}).get("failures", ["parity_ok=False"]))

    per_workload: list[dict[str, Any]] = []
    rep_ratio_pool: list[float] = []
    for k in ordered_keys:
        bw = base_map[k]
        cw = cand_map[k]
        if bw["rc"] != cw["rc"]:
            parity_failures.append(f"{bw['label']}: rc mismatch base={bw['rc']} vs cand={cw['rc']}")
        if bw["chk"] and cw["chk"] and bw["chk"] != cw["chk"]:
            parity_failures.append(f"{bw['label']}: chk mismatch base={bw['chk']} vs cand={cw['chk']}")

        use_qbe = (bw["qbe_med_ms"] is not None) and (cw["qbe_med_ms"] is not None)
        b_primary = bw["qbe_med_ms"] if use_qbe else bw["c_med_ms"]
        c_primary = cw["qbe_med_ms"] if use_qbe else cw["c_med_ms"]
        assert b_primary is not None and c_primary is not None

        cand_over_base = (c_primary / b_primary) if b_primary > 0.0 else float("nan")
        base_qbe_over_c = (bw["qbe_med_ms"] / bw["c_med_ms"]) if (use_qbe and bw["c_med_ms"] > 0.0) else None
        cand_qbe_over_c = (cw["qbe_med_ms"] / cw["c_med_ms"]) if (use_qbe and cw["c_med_ms"] > 0.0) else None

        b_samp = bw["qbe_samples_ms"] if use_qbe else bw["c_samples_ms"]
        c_samp = cw["qbe_samples_ms"] if use_qbe else cw["c_samples_ms"]
        if b_samp and c_samp:
            for bs, cs in zip(b_samp, c_samp):
                if bs > 0.0 and cs > 0.0 and max(bs, cs) >= floor_ms:
                    rep_ratio_pool.append(cs / bs)

        included = max(b_primary, c_primary) >= floor_ms and b_primary > 0.0 and c_primary > 0.0
        per_workload.append({
            "program": bw["program"],
            "key": k,
            "label": bw["label"],
            "lane": "qbe" if use_qbe else "c",
            "base_med_ms": round(b_primary, 4),
            "cand_med_ms": round(c_primary, 4),
            "base_c_med_ms": round(bw["c_med_ms"], 4),
            "cand_c_med_ms": round(cw["c_med_ms"], 4),
            "cand_over_base": round(cand_over_base, 6) if not math.isnan(cand_over_base) else None,
            "base_qbe_over_c": round(base_qbe_over_c, 6) if base_qbe_over_c is not None else None,
            "cand_qbe_over_c": round(cand_qbe_over_c, 6) if cand_qbe_over_c is not None else None,
            "included": included,
        })

    # Per-suite medians & geomeans
    by_prog: dict[str, list[dict[str, Any]]] = {}
    for w in per_workload:
        by_prog.setdefault(w["program"], []).append(w)

    per_suite: dict[str, dict[str, Any]] = {}
    suite_cand_over_base_gms: list[float] = []
    suite_base_qc_gms: list[float] = []
    suite_cand_qc_gms: list[float] = []

    ordered_progs = [p for _, p in SUITE_ORDER if p in by_prog] + [
        p for p in by_prog if p not in {x for _, x in SUITE_ORDER}
    ]
    for prog in ordered_progs:
        recs = [r for r in by_prog[prog] if r["included"]] or by_prog[prog]
        cb_ratios = [r["cand_over_base"] for r in recs if r["cand_over_base"] is not None]
        b_qc = [r["base_qbe_over_c"] for r in recs if r["base_qbe_over_c"] is not None]
        c_qc = [r["cand_qbe_over_c"] for r in recs if r["cand_qbe_over_c"] is not None]
        gm_cb = geomean(cb_ratios)
        med_cb = statistics.median(cb_ratios) if cb_ratios else float("nan")
        gm_bqc = geomean(b_qc) if b_qc else float("nan")
        gm_cqc = geomean(c_qc) if c_qc else float("nan")
        if not math.isnan(gm_cb):
            suite_cand_over_base_gms.append(gm_cb)
        if not math.isnan(gm_bqc):
            suite_base_qc_gms.append(gm_bqc)
        if not math.isnan(gm_cqc):
            suite_cand_qc_gms.append(gm_cqc)
        per_suite[prog] = {
            "workloads": len(recs),
            "base_total_ms": round(sum(r["base_med_ms"] for r in recs), 4),
            "cand_total_ms": round(sum(r["cand_med_ms"] for r in recs), 4),
            "cand_over_base_geomean": round(gm_cb, 6) if not math.isnan(gm_cb) else None,
            "cand_over_base_median": round(med_cb, 6) if not math.isnan(med_cb) else None,
            "base_qbe_over_c_geomean": round(gm_bqc, 6) if not math.isnan(gm_bqc) else None,
            "cand_qbe_over_c_geomean": round(gm_cqc, 6) if not math.isnan(gm_cqc) else None,
        }

    # Kissat per-CNF summary
    kissat_cnfs = [w for w in per_workload if w["program"] == "Kissat"]
    kissat_ratios = [w["cand_over_base"] for w in kissat_cnfs if w["included"] and w["cand_over_base"] is not None]
    per_cnf = {
        "count": len(kissat_cnfs),
        "geomean_cand_over_base": round(geomean(kissat_ratios), 6) if kissat_ratios else None,
        "median_cand_over_base": round(statistics.median(kissat_ratios), 6) if kissat_ratios else None,
        "rows": kissat_cnfs,
    }

    inc_ratios = [w["cand_over_base"] for w in per_workload if w["included"] and w["cand_over_base"] is not None]
    if not inc_ratios:
        inc_ratios = [w["cand_over_base"] for w in per_workload if w["cand_over_base"] is not None]

    # Use suite-level ratios for cross-suite inference when multiple suites exist, else workload ratios
    stat_ratios = suite_cand_over_base_gms if len(suite_cand_over_base_gms) >= 4 else inc_ratios
    log_diffs = [math.log(r) for r in stat_ratios if r > 0.0]

    wilcoxon = wilcoxon_signed_rank_test(log_diffs)
    sign = paired_sign_test(stat_ratios)
    boot = bootstrap_geomean_ci(
        stat_ratios,
        rep_ratio_pool=rep_ratio_pool,
        iters=bootstrap_iters,
        seed=bootstrap_seed,
    )

    overall_gm = geomean(stat_ratios)
    workload_gm = geomean(inc_ratios)
    base_8suite_qc = geomean(suite_base_qc_gms) if suite_base_qc_gms else None
    cand_8suite_qc = geomean(suite_cand_qc_gms) if suite_cand_qc_gms else None

    if parity_failures:
        verdict = "DROP"
        verdict_reason = f"parity failure ({len(parity_failures)} error(s))"
    elif math.isnan(overall_gm):
        verdict = "INCONCLUSIVE"
        verdict_reason = "no valid timing ratios"
    elif (
        overall_gm <= keep_threshold
        and boot["ci_high"] is not None
        and boot["ci_high"] < 1.0
        and wilcoxon["p_value"] <= alpha
    ):
        verdict = "KEEP"
        verdict_reason = (
            f"geomean={overall_gm:.4f}x <= {keep_threshold:.4f}x, "
            f"95% CI [{boot['ci_low']:.4f}, {boot['ci_high']:.4f}] < 1.0, "
            f"Wilcoxon p={wilcoxon['p_value']:.4g} <= {alpha}"
        )
    elif (
        overall_gm >= drop_threshold
        and boot["ci_low"] is not None
        and boot["ci_low"] > 1.0
        and wilcoxon["p_value"] <= alpha
    ):
        verdict = "DROP"
        verdict_reason = (
            f"regression geomean={overall_gm:.4f}x >= {drop_threshold:.4f}x, "
            f"95% CI [{boot['ci_low']:.4f}, {boot['ci_high']:.4f}] > 1.0, "
            f"Wilcoxon p={wilcoxon['p_value']:.4g} <= {alpha}"
        )
    else:
        verdict = "INCONCLUSIVE"
        ci_s = (
            f"[{boot['ci_low']:.4f}, {boot['ci_high']:.4f}]"
            if boot["ci_low"] is not None else "[n/a]"
        )
        verdict_reason = (
            f"geomean={overall_gm:.4f}x, 95% CI {ci_s}, "
            f"Wilcoxon p={wilcoxon['p_value']:.4g} (alpha={alpha})"
        )

    return {
        "arch": arch,
        "verdict": verdict,
        "verdict_reason": verdict_reason,
        "parity_ok": len(parity_failures) == 0,
        "parity_failures": parity_failures,
        "summary": {
            "suites_count": len(per_suite),
            "workloads_count": len(per_workload),
            "suite_geomean_cand_over_base": round(overall_gm, 6) if not math.isnan(overall_gm) else None,
            "workload_geomean_cand_over_base": round(workload_gm, 6) if not math.isnan(workload_gm) else None,
            "base_suite_qbe_over_c_geomean": round(base_8suite_qc, 6) if base_8suite_qc and not math.isnan(base_8suite_qc) else None,
            "cand_suite_qbe_over_c_geomean": round(cand_8suite_qc, 6) if cand_8suite_qc and not math.isnan(cand_8suite_qc) else None,
        },
        "stats": {
            "alpha": alpha,
            "keep_threshold": keep_threshold,
            "drop_threshold": drop_threshold,
            "bootstrap_95ci": {
                "ci_low": round(boot["ci_low"], 6) if boot["ci_low"] is not None else None,
                "ci_high": round(boot["ci_high"], 6) if boot["ci_high"] is not None else None,
                "iters": boot["iters"],
                "source": boot["source"],
            },
            "wilcoxon": wilcoxon,
            "sign_test": sign,
        },
        "per_suite": per_suite,
        "per_cnf": per_cnf,
        "per_workload": per_workload,
    }


def combine_arch_verdicts(arch_reports: dict[str, dict[str, Any]]) -> tuple[str, str]:
    """Combine per-arch verdicts into an overall dual-arch gate verdict."""
    verdicts = {a: r["verdict"] for a, r in arch_reports.items()}
    if not verdicts:
        return "INCONCLUSIVE", "no architectures evaluated"
    if any(v == "DROP" for v in verdicts.values()):
        bad = [a for a, v in verdicts.items() if v == "DROP"]
        return "DROP", f"DROP on arch(es): {', '.join(bad)}"
    if all(v == "KEEP" for v in verdicts.values()):
        return "KEEP", f"KEEP on all arch(es): {', '.join(verdicts.keys())}"
    return "INCONCLUSIVE", ", ".join(f"{a}={v}" for a, v in verdicts.items())


def format_markdown(gate_report: dict[str, Any]) -> str:
    meta = gate_report["meta"]
    lines: list[str] = [
        f"## Dual-Arch Bare-Metal DevRez A/B Gate Report — **{gate_report['overall_verdict']}**",
        "",
        f"- **Verdict:** `{gate_report['overall_verdict']}` ({gate_report['overall_reason']})",
        f"- **Timestamp:** `{meta['timestamp_utc']}`",
        f"- **Speculative (`--allow-uncertified`):** `{meta['speculative']}`",
        f"- **Arches:** `{', '.join(meta['arches'])}` | **Reps:** `{meta['reps']}`",
        "",
    ]
    for arch, rep in gate_report.get("archs", {}).items():
        sm = rep["summary"]
        st = rep["stats"]
        ci = st["bootstrap_95ci"]
        wx = st["wilcoxon"]
        sg = st["sign_test"]
        cb_s = f"{sm['suite_geomean_cand_over_base']:.4f}x" if sm["suite_geomean_cand_over_base"] is not None else "-"
        bqc_s = f"{sm['base_suite_qbe_over_c_geomean']:.4f}x" if sm["base_suite_qbe_over_c_geomean"] is not None else "-"
        cqc_s = f"{sm['cand_suite_qbe_over_c_geomean']:.4f}x" if sm["cand_suite_qbe_over_c_geomean"] is not None else "-"
        ci_s = f"[{ci['ci_low']:.4f}x, {ci['ci_high']:.4f}x]" if ci["ci_low"] is not None else "-"
        lines.extend([
            f"### Architecture: `{arch}` — **{rep['verdict']}**",
            "",
            f"- **Reason:** {rep['verdict_reason']}",
            f"- **Parity:** `{'PASS' if rep['parity_ok'] else 'FAIL'}` | **Suite Geomean (Cand/Base):** `{cb_s}` | **Base QBE/C:** `{bqc_s}` | **Cand QBE/C:** `{cqc_s}`",
            f"- **Stats:** 95% Bootstrap CI `{ci_s}` | Wilcoxon `p={wx['p_value']:.4g}` ({wx['method']}) | Sign Test `W={sg['wins']}/T={sg['ties']}/L={sg['losses']}` (`p={sg['p_value']:.4g}`)",
            "",
            "| Suite | Workloads | Base (ms) | Cand (ms) | Base QBE/C | Cand QBE/C | Cand/Base (GM) | Cand/Base (Med) |",
            "|---|---:|---:|---:|---:|---:|---:|---:|",
        ])
        for prog, ps in rep["per_suite"].items():
            bqc = f"{ps['base_qbe_over_c_geomean']:.3f}x" if ps["base_qbe_over_c_geomean"] is not None else "-"
            cqc = f"{ps['cand_qbe_over_c_geomean']:.3f}x" if ps["cand_qbe_over_c_geomean"] is not None else "-"
            cbg = f"{ps['cand_over_base_geomean']:.4f}x" if ps["cand_over_base_geomean"] is not None else "-"
            cbm = f"{ps['cand_over_base_median']:.4f}x" if ps["cand_over_base_median"] is not None else "-"
            lines.append(
                f"| **{prog}** | {ps['workloads']} | {ps['base_total_ms']:.2f} | {ps['cand_total_ms']:.2f} | "
                f"{bqc} | {cqc} | {cbg} | {cbm} |"
            )
        lines.append("")
    return "\n".join(lines)


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Automated Dual-Arch Bare-Metal DevRez A/B Regression Gate.")
    ap.add_argument("--base-dir", default=None, help="Base static bundle directory (or parent of per-arch dirs)")
    ap.add_argument("--cand-dir", default=None, help="Candidate static bundle directory (or parent of per-arch dirs)")
    ap.add_argument("--base-sha", default=None, help="Base git SHA to build static bundle from")
    ap.add_argument("--cand-sha", default=None, help="Candidate git SHA to build static bundle from")
    ap.add_argument("--base-json", default=None, help="Offline Base run_c0_ratios_remote.py JSON report")
    ap.add_argument("--cand-json", default=None, help="Offline Cand run_c0_ratios_remote.py JSON report")
    ap.add_argument("--arch", default="x86_64", help="Target arch: x86_64, aarch64, both, or csv")
    ap.add_argument("--suites", default="all", help="Comma-separated suite filter or 'all'")
    ap.add_argument("--reps", type=int, default=5, help="Paired interleaved reps (default: 5)")
    ap.add_argument("--timeout", type=float, default=120.0, help="Per-invocation timeout (s)")
    ap.add_argument("--floor-ms", type=float, default=0.05, help="Geomean floor ms (default: 0.05)")
    ap.add_argument("--pool", default=DEFAULT_POOL, help="DevRez pool (default: kernel-development)")
    ap.add_argument("--duration", default=DEFAULT_DURATION, help="DevRez lease duration (<= 1h)")
    ap.add_argument("--speculative", action="store_true", help="Pass --allow-uncertified for fast A/B")
    ap.add_argument("--include-kissat-cli", action="store_true", help="Also build/include static kissat_cli_qbe")
    ap.add_argument("--dry-run", action="store_true", help="Print manifest + DevRez/build commands and exit")
    ap.add_argument("--alpha", type=float, default=0.05, help="Significance level (default: 0.05)")
    ap.add_argument("--keep-threshold", type=float, default=0.995)
    ap.add_argument("--drop-threshold", type=float, default=1.005)
    ap.add_argument("--bootstrap-iters", type=int, default=2000)
    ap.add_argument("--bootstrap-seed", type=int, default=20261206)
    ap.add_argument("--out-dir", default="/tmp/devrez_ab_gate", help="Output artifact directory")
    ap.add_argument("--out-json", default=None)
    ap.add_argument("--out-md", default=None)
    ap.add_argument("--format", choices=["both", "md", "json"], default="both")
    return ap


def build_dry_run_manifest(args: argparse.Namespace, arches: list[str]) -> dict[str, Any]:
    out_root = pathlib.Path(args.out_dir)
    plan: dict[str, Any] = {
        "mode": "dry_run",
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "arches": arches,
        "speculative": bool(args.speculative),
        "allow_uncertified": bool(args.speculative),
        "reps": args.reps,
        "suites": args.suites,
        "lease_guard": {
            "layers": [
                "L1: gcertstatus + ssh-add -L (id_ecdsa_google) + static ELF check + reservation.par --agent list --json == 0",
                f"L2: reservation.par --agent request -o {args.pool} --duration={args.duration} --cli_poll_timeout=8m --json",
                "L3: node_entities_cli lookup (exclude DIORITE_ACC) + post-SSH lscpu (reject 0xd0c 16-core SmartNIC & wrong ISA)",
                "L4: trap cleanup EXIT INT TERM HUP QUIT + remote rm -rf + release x3 + stubby DeleteReservation fallback + post-audit list == 0",
            ],
            "pool": args.pool,
            "duration": args.duration,
        },
        "per_arch": {},
    }
    for arch in arches:
        bdir = (
            resolve_arch_bundle_dir(pathlib.Path(args.base_dir), arch)
            if args.base_dir
            else out_root / "bundles" / "base" / arch
        )
        cdir = (
            resolve_arch_bundle_dir(pathlib.Path(args.cand_dir), arch)
            if args.cand_dir
            else out_root / "bundles" / "cand" / arch
        )
        build_cmds: dict[str, list[list[str]]] = {}
        if args.base_sha:
            build_cmds["base"] = build_bundle_commands(
                args.base_sha, arch, bdir, out_root / "wt" / f"base_{arch}",
                speculative=args.speculative, include_kissat_cli=args.include_kissat_cli,
            )
        if args.cand_sha:
            build_cmds["cand"] = build_bundle_commands(
                args.cand_sha, arch, cdir, out_root / "wt" / f"cand_{arch}",
                speculative=args.speculative, include_kissat_cli=args.include_kissat_cli,
            )
        script = render_devrez_shell_script(
            arch=arch,
            base_dir=bdir,
            cand_dir=cdir,
            out_dir=out_root / arch,
            reps=args.reps,
            suites=args.suites,
            timeout_s=args.timeout,
            floor_ms=args.floor_ms,
            pool=args.pool,
            duration=args.duration,
        )
        plan["per_arch"][arch] = {
            "base_dir": str(bdir),
            "cand_dir": str(cdir),
            "families": ARCH_FAMILIES[arch],
            "build_commands": build_cmds,
            "devrez_script": script,
        }
    return plan


def run_live_arch(
    arch: str,
    base_dir: pathlib.Path,
    cand_dir: pathlib.Path,
    out_dir: pathlib.Path,
    args: argparse.Namespace,
    runner: CommandRunner = default_command_runner,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Run one architecture on bare-metal DevRez under the 4-layer zero-leak lease guard."""
    out_dir.mkdir(parents=True, exist_ok=True)
    guard = DevRezLeaseGuard(
        arch=arch,
        pool=args.pool,
        duration=args.duration,
        purpose="LeanQbe BLD-3 bare-metal A/B gate",
        runner=runner,
    )
    guard.layer1_preflight([base_dir, cand_dir])
    try:
        _, base_host = guard.layer2_acquire_lease()
        ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%d_%H%M%S")
        remote_dir = f"/export/hda3/tmp/leanqbe_ab_{arch}_{ts}_{os.getpid()}"
        fqdn = guard.layer3_smartnic_guard(base_host, remote_dir)

        prep = runner(
            ["ssh", *SSH_OPTS, f"root@{fqdn}", f"mkdir -p {shlex.quote(remote_dir + '/base')} {shlex.quote(remote_dir + '/cand')}"],
            30.0,
        )
        if prep.returncode != 0:
            raise GateError(f"Failed to create remote dirs on {fqdn}: {prep.stderr}")

        for tag, local_dir in (("base", base_dir), ("cand", cand_dir)):
            pipe_cmd = (
                f"tar -C {shlex.quote(str(local_dir))} -cf - . | gzip -1 | "
                f"ssh {' '.join(shlex.quote(x) for x in SSH_OPTS)} root@{shlex.quote(fqdn)} "
                f"{shlex.quote(f'tar -xzf - -C {remote_dir}/{tag}')}"
            )
            res = runner(["bash", "-c", pipe_cmd], 180.0)
            if res.returncode != 0:
                raise GateError(f"Failed to stage {tag} bundle to {fqdn}: {res.stderr}")

        remote_py = render_paired_interleaved_remote_script(
            base_dir=f"{remote_dir}/base",
            cand_dir=f"{remote_dir}/cand",
            out_json=f"{remote_dir}/paired_ab.json",
            reps=args.reps,
            suites=args.suites,
            timeout_s=args.timeout,
            floor_ms=args.floor_ms,
        )
        run_res = runner(["ssh", *SSH_OPTS, f"root@{fqdn}", remote_py], max(600.0, args.timeout * args.reps * 2))
        if run_res.returncode != 0:
            raise GateError(f"Remote interleaved A/B failed on {fqdn}: {run_res.stderr or run_res.stdout}")

        local_paired = out_dir / "paired_ab.json"
        scp_res = runner(
            ["scp", *SSH_OPTS, f"root@{fqdn}:{remote_dir}/paired_ab.json", str(local_paired)],
            60.0,
        )
        if scp_res.returncode != 0:
            raise GateError(f"Failed to retrieve paired_ab.json: {scp_res.stderr}")
        paired_doc = json.loads(local_paired.read_text(encoding="utf-8"))
        return paired_doc["base"], paired_doc["cand"]
    finally:
        guard.layer4_cleanup()


def main(argv: list[str] | None = None) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    arches = parse_arch_list(args.arch)
    if parse_duration_seconds(args.duration) > MAX_DURATION_SECONDS:
        raise SystemExit(f"ERROR: --duration '{args.duration}' exceeds strict 1h zero-leak limit")

    if args.dry_run:
        manifest = build_dry_run_manifest(args, arches)
        if args.format == "json":
            print(json.dumps(manifest, indent=2))
        else:
            print("== BLD-3 DevRez A/B Gate (--dry-run) ==")
            print(f"Arches      : {', '.join(arches)}")
            print(f"Speculative : {args.speculative} (--allow-uncertified={args.speculative})")
            print(f"Reps/Suites : reps={args.reps}, suites={args.suites}, duration={args.duration}")
            print("4-Layer Zero-Leak Guard:")
            for layer in manifest["lease_guard"]["layers"]:
                print(f"  - {layer}")
            for arch, info in manifest["per_arch"].items():
                print(f"\n--- Arch: {arch} ---")
                print(f"  base_dir: {info['base_dir']}")
                print(f"  cand_dir: {info['cand_dir']}")
                for tag, cmds in info["build_commands"].items():
                    for c in cmds:
                        print(f"  build[{tag}]: {' '.join(shlex.quote(x) for x in c)}")
                print("  devrez_script:")
                print(info["devrez_script"])
            if args.format == "both":
                print("\n```json")
                print(json.dumps(manifest, indent=2))
                print("```")
        if args.out_json:
            p = pathlib.Path(args.out_json)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        return 0

    arch_reports: dict[str, dict[str, Any]] = {}
    if args.base_json and args.cand_json:
        if len(arches) != 1:
            raise SystemExit("ERROR: --base-json / --cand-json offline mode expects a single --arch")
        arch = arches[0]
        base_doc = json.loads(pathlib.Path(args.base_json).read_text(encoding="utf-8"))
        cand_doc = json.loads(pathlib.Path(args.cand_json).read_text(encoding="utf-8"))
        arch_reports[arch] = compute_ab_gate(
            base_doc, cand_doc, arch=arch, alpha=args.alpha,
            keep_threshold=args.keep_threshold, drop_threshold=args.drop_threshold,
            bootstrap_iters=args.bootstrap_iters, bootstrap_seed=args.bootstrap_seed,
            floor_ms=args.floor_ms,
        )
    else:
        if not ((args.base_dir and args.cand_dir) or (args.base_sha and args.cand_sha)):
            ap.error("provide (--base-dir & --cand-dir), (--base-sha & --cand-sha), or (--base-json & --cand-json)")
        out_root = pathlib.Path(args.out_dir)
        with tempfile.TemporaryDirectory(prefix="devrez-ab-wt-") as wt_tmp:
            wt_root = pathlib.Path(wt_tmp)
            for arch in arches:
                if args.base_dir and args.cand_dir:
                    bdir = resolve_arch_bundle_dir(pathlib.Path(args.base_dir), arch)
                    cdir = resolve_arch_bundle_dir(pathlib.Path(args.cand_dir), arch)
                else:
                    bdir = out_root / "bundles" / "base" / arch
                    cdir = out_root / "bundles" / "cand" / arch
                    for sha, dest, tag in (
                        (args.base_sha, bdir, "base"),
                        (args.cand_sha, cdir, "cand"),
                    ):
                        wt = wt_root / f"{tag}_{arch}"
                        cmds = build_bundle_commands(
                            sha, arch, dest, wt,
                            speculative=args.speculative,
                            include_kissat_cli=args.include_kissat_cli,
                        )
                        try:
                            for cmd in cmds:
                                subprocess.run(cmd, check=True)
                        finally:
                            subprocess.run(
                                ["git", "-C", str(ROOT), "worktree", "remove", "--force", str(wt)],
                                check=False,
                            )
                base_doc, cand_doc = run_live_arch(arch, bdir, cdir, out_root / arch, args)
                arch_reports[arch] = compute_ab_gate(
                    base_doc, cand_doc, arch=arch, alpha=args.alpha,
                    keep_threshold=args.keep_threshold, drop_threshold=args.drop_threshold,
                    bootstrap_iters=args.bootstrap_iters, bootstrap_seed=args.bootstrap_seed,
                    floor_ms=args.floor_ms,
                )

    overall_verdict, overall_reason = combine_arch_verdicts(arch_reports)
    gate_report = {
        "meta": {
            "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "arches": arches,
            "reps": args.reps,
            "suites": args.suites,
            "speculative": bool(args.speculative),
            "allow_uncertified": bool(args.speculative),
        },
        "overall_verdict": overall_verdict,
        "overall_reason": overall_reason,
        "archs": arch_reports,
    }
    md_text = format_markdown(gate_report)
    json_text = json.dumps(gate_report, indent=2)

    if args.out_json:
        p = pathlib.Path(args.out_json)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json_text + "\n", encoding="utf-8")
    if args.out_md:
        p = pathlib.Path(args.out_md)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(md_text + "\n", encoding="utf-8")

    if args.format == "json":
        print(json_text)
    elif args.format == "md":
        print(md_text)
    else:
        print(md_text)
        print("\n```json")
        print(json_text)
        print("```")

    return 1 if overall_verdict == "DROP" else 0


if __name__ == "__main__":
    sys.exit(main())
