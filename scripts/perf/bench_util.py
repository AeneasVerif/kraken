#!/usr/bin/env python3
"""Shared benchmark, static-ELF, idle-CPU, 18-CNF, and 4-layer DevRez guard utilities."""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import pathlib
import re
import shlex
import shutil
import struct
import subprocess
import sys
import time
from typing import Any, Callable

sys.dont_write_bytecode = True

RES_BIN = "/google/bin/releases/corp-volcano-devrez-cli/reservation.par"
NE_BIN = "/google/bin/releases/msv-eng/clis/ne/node_entities_cli"
DEFAULT_POOL = "kernel-development"
DEFAULT_DURATION = "1h"
MAX_DURATION_SECONDS = 3600
ARCH_FAMILIES: dict[str, list[tuple[str, str]]] = {
    "x86_64": [("astoria", "turin"), ("astoria", "genoa"), ("arcadia", "milan")],
    "aarch64": [("athena", "maple"), ("conan", "altra")],
}
REF_LD_NAME: dict[str, str] = {
    "x86_64": "ld-linux-x86-64.so.2",
    "aarch64": "ld-linux-aarch64.so.1",
}
SSH_OPTS = ["-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=no",
            "-o", "UserKnownHostsFile=/dev/null", "-o", "ConnectTimeout=15"]
KISSAT_CNFS_REL: list[str] = [
    "cnfs/php_4_3.cnf", "cnfs/php_5_4.cnf", "cnfs/php_6_5.cnf", "cnfs/php_7_6.cnf",
    "cnfs/r3sat_50_200_sat.cnf", "cnfs/r3sat_75_320_sat.cnf",
    "cnfs/r3sat_50_230_unsat.cnf", "cnfs/r3sat_100_426_unsat.cnf",
    "canaries/c01_bva_prod6_8x32.cnf", "canaries/c02_miter_add16.cnf",
    "canaries/c03_sweep_cone230.cnf", "canaries/c04_xor3_sys_n60.cnf",
    "canaries/c04_urquhart_u4.cnf", "canaries/c06_deep_chrono_180.cnf",
    "canaries/c08_pebbling_h8.cnf", "canaries/c08_schur_3_14.cnf",
    "canaries/c08_mycielski5_4col.cnf", "canaries/c09_big_backbone_500.cnf",
]


class GateError(RuntimeError):
    """Base error for DevRez benchmark gating."""


class LeaseLeakError(GateError):
    """Raised when pre-audit or post-audit detects active/leaked DevRez leases."""


class SmartNICError(GateError):
    """Raised when node resolution or lscpu lands on a SmartNIC or wrong ISA."""


def normalize_arch(raw: str, *, strict: bool = False) -> str:
    low = raw.strip().lower()
    if low in ("x86_64", "x64", "amd64", "x86-64"):
        return "x86_64"
    if low in ("aarch64", "arm64"):
        return "aarch64"
    if strict:
        raise ValueError(f"Unsupported architecture '{raw}' (expected x86_64|aarch64|both)")
    return raw.strip() or "unknown"


def parse_arch_list(raw: str) -> list[str]:
    if raw.strip().lower() in ("both", "all"):
        return ["x86_64", "aarch64"]
    out: list[str] = []
    for tok in raw.split(","):
        if tok.strip():
            norm = normalize_arch(tok, strict=True)
            if norm not in out:
                out.append(norm)
    if not out:
        raise ValueError("No architectures specified")
    return out


def parse_duration_seconds(dur: str) -> int:
    m = re.fullmatch(r"(\d+)\s*([smh])", dur.strip().lower())
    if not m:
        raise ValueError(f"Invalid --duration '{dur}' (expected e.g. 30m, 1h)")
    return int(m.group(1)) * {"s": 1, "m": 60, "h": 3600}[m.group(2)]


def geomean(xs: list[float]) -> float:
    valid = [x for x in xs if x is not None and x > 0.0 and not math.isnan(x) and not math.isinf(x)]
    return math.exp(sum(math.log(x) for x in valid) / len(valid)) if valid else float("nan")


def stage_kissat_18_cnfs(root: pathlib.Path, out_dir: pathlib.Path) -> list[str]:
    """Generate the canonical 18 Kissat SAT/UNSAT + canary CNF fixtures under `out_dir`."""
    cnfs_dir, can_dir = out_dir / "cnfs", out_dir / "canaries"
    cnfs_dir.mkdir(parents=True, exist_ok=True)
    can_dir.mkdir(parents=True, exist_ok=True)
    subprocess.run([sys.executable, "-B", str(root / "bench/kissat/gen_canary_cnfs.py"), str(can_dir)],
                   stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=30.0, check=True)
    ks_dir = str(root / "bench/kissat")
    added = ks_dir not in sys.path
    if added:
        sys.path.insert(0, ks_dir)
    try:
        import cnf_families as cf  # type: ignore
        for p in (4, 5, 6, 7):
            cf.write_cnf(str(cnfs_dir / f"php_{p}_{p - 1}.cnf"), *cf.gen_php(p, p - 1))
        for n, m, seed, tag in ((50, 200, 1, "r3sat_50_200_sat"), (75, 320, 3, "r3sat_75_320_sat"),
                                (50, 230, 2, "r3sat_50_230_unsat"), (100, 426, 7, "r3sat_100_426_unsat")):
            cf.write_cnf(str(cnfs_dir / f"{tag}.cnf"), *cf.gen_rand3sat(n, m, seed))
    finally:
        if added and ks_dir in sys.path:
            sys.path.remove(ks_dir)
    for rel in KISSAT_CNFS_REL:
        if not (out_dir / rel).is_file():
            raise RuntimeError(f"Missing expected Kissat CNF fixture: {out_dir / rel}")
    return list(KISSAT_CNFS_REL)


def _read_elf64_phdrs(f: Any, path: pathlib.Path) -> tuple[str, int, list[tuple[int, int, int, int]]]:
    ehdr = f.read(64)
    if len(ehdr) < 64 or ehdr[:4] != b"\x7fELF":
        raise RuntimeError(f"{path}: not an ELF file")
    if ehdr[4] != 2 or ehdr[5] != 1:
        raise RuntimeError(f"{path}: expected 64-bit little-endian ELF (class={ehdr[4]}, data={ehdr[5]})")
    e_machine = struct.unpack_from("<H", ehdr, 18)[0]
    e_phoff = struct.unpack_from("<Q", ehdr, 32)[0]
    e_phentsize, e_phnum = struct.unpack_from("<HH", ehdr, 54)
    elf_arch = {0x3E: "x86_64", 0xB7: "aarch64"}.get(e_machine, f"unknown(0x{e_machine:x})")
    phdrs: list[tuple[int, int, int, int]] = []
    if e_phoff and e_phnum and e_phentsize >= 4:
        f.seek(e_phoff)
        ph_raw = f.read(e_phentsize * e_phnum)
        for idx in range(e_phnum):
            base = idx * e_phentsize
            if base + 4 > len(ph_raw):
                break
            if base + 56 <= len(ph_raw):
                p_type, _flags, p_off, p_va, _pa, p_fsz, _msz, _al = struct.unpack_from("<IIQQQQQQ", ph_raw, base)
            else:
                p_type = struct.unpack_from("<I", ph_raw, base)[0]
                p_off = p_va = p_fsz = 0
            phdrs.append((p_type, p_off, p_va, p_fsz))
    return elf_arch, e_machine, phdrs


def inspect_elf_static(path: pathlib.Path) -> dict[str, Any]:
    with path.open("rb") as f:
        elf_arch, e_machine, phdrs = _read_elf64_phdrs(f, path)
    return {
        "elf_arch": elf_arch,
        "e_machine": e_machine,
        "has_pt_interp": any(pt == 3 for pt, *_ in phdrs),
        "has_pt_dynamic": any(pt == 2 for pt, *_ in phdrs),
    }


def inspect_elf_needed(path: pathlib.Path) -> tuple[str, list[str]]:
    """Return `(elf_arch, dt_needed)` for a 64-bit little-endian ELF binary or shared library."""
    with path.open("rb") as f:
        elf_arch, _e_machine, phdrs = _read_elf64_phdrs(f, path)
        loads = [(va, fsz, foff) for pt, foff, va, fsz in phdrs if pt == 1]
        dyn = next(((foff, fsz) for pt, foff, _va, fsz in phdrs if pt == 2 and fsz > 0), None)
        if not dyn:
            return elf_arch, []
        dyn_off, dyn_sz = dyn
        f.seek(dyn_off)
        dyn_raw = f.read(dyn_sz)
        needed_offs: list[int] = []
        strtab_va: int | None = None
        strsz: int | None = None
        for off in range(0, len(dyn_raw) - (len(dyn_raw) % 16), 16):
            d_tag, d_val = struct.unpack_from("<qQ", dyn_raw, off)
            if d_tag == 0:
                break
            if d_tag == 1:
                needed_offs.append(d_val)
            elif d_tag == 5:
                strtab_va = d_val
            elif d_tag == 10:
                strsz = d_val

        if not needed_offs:
            return elf_arch, []
        if strtab_va is None:
            raise RuntimeError(f"{path}: PT_DYNAMIC has DT_NEEDED without DT_STRTAB")
        strtab_off: int | None = None
        strtab_max = 0
        for va, fsz, foff in loads:
            if va <= strtab_va < va + fsz:
                strtab_off = foff + (strtab_va - va)
                strtab_max = min(strsz, va + fsz - strtab_va) if strsz else (va + fsz - strtab_va)
                break
        if strtab_off is None:
            raise RuntimeError(f"{path}: DT_STRTAB vaddr 0x{strtab_va:x} not covered by PT_LOAD")
        f.seek(strtab_off)
        strtab = f.read(strtab_max)

    needed: list[str] = []
    for noff in needed_offs:
        if noff >= len(strtab):
            raise RuntimeError(f"{path}: DT_NEEDED offset {noff} out of DT_STRTAB range ({len(strtab)})")
        end = strtab.find(b"\x00", noff)
        if end < 0:
            raise RuntimeError(f"{path}: unterminated DT_NEEDED string at offset {noff}")
        needed.append(strtab[noff:end].decode("utf-8"))
    return elf_arch, needed


def _check_ref_verneed(elfs: list[pathlib.Path], libs: list[pathlib.Path]) -> list[str]:
    readelf_bin = shutil.which("readelf")
    if not readelf_bin:
        return []
    env = dict(os.environ, LC_ALL="C")
    verdefs: dict[str, set[str]] = {}
    for lib_p in libs:
        res = subprocess.run([readelf_bin, "-V", str(lib_p)], env=env, capture_output=True, text=True, check=False)
        if res.returncode != 0:
            return [f"{lib_p}: readelf -V failed: {res.stderr.strip()}"]
        defs: set[str] = set()
        in_vd = False
        for ln in res.stdout.splitlines():
            if "Version definition section" in ln:
                in_vd = True
                continue
            if "Version needs section" in ln or "Version symbols section" in ln:
                in_vd = False
                continue
            if in_vd:
                m = re.search(r"Name:\s*(\S+)", ln)
                if m:
                    defs.add(m.group(1))
        verdefs[lib_p.name] = defs

    errs: list[str] = []
    for bin_p in [*elfs, *libs]:
        res = subprocess.run([readelf_bin, "-V", str(bin_p)], env=env, capture_output=True, text=True, check=False)
        if res.returncode != 0:
            errs.append(f"{bin_p}: readelf -V failed: {res.stderr.strip()}")
            continue
        in_vn = False
        cur_file: str | None = None
        for ln in res.stdout.splitlines():
            if "Version needs section" in ln:
                in_vn = True
                continue
            if "Version symbols section" in ln or "Version definition section" in ln:
                in_vn = False
                continue
            if not in_vn:
                continue
            mf = re.search(r"File:\s*(\S+)", ln)
            if mf:
                cur_file = mf.group(1)
                continue
            mn = re.search(r"Name:\s*(\S+)", ln)
            if mn and cur_file and "Flags: WEAK" not in ln:
                ver = mn.group(1)
                if cur_file not in verdefs:
                    errs.append(f"{bin_p}: VERNEED library '{cur_file}' missing from ref/lib/")
                elif ver not in verdefs[cur_file]:
                    errs.append(f"{bin_p}: missing symbol version {ver} in ref/lib/{cur_file}")
    return errs


def validate_ref_dir(ref_dir: pathlib.Path, target_arch: str) -> list[str]:
    """Verify `ref/{bin,lib}` architecture, executable loader, closed `DT_NEEDED`, and `VERNEED`."""
    target_arch = normalize_arch(target_arch, strict=True)
    ref_bin = ref_dir / "bin"
    ref_lib = ref_dir / "lib"
    if not ref_bin.is_dir():
        return [f"missing ref bin directory: {ref_bin}"]
    if not ref_lib.is_dir():
        return [f"missing ref lib directory: {ref_lib}"]

    errs: list[str] = []
    ld_name = REF_LD_NAME[target_arch]
    ld_path = ref_lib / ld_name
    if not ld_path.is_file() or not os.access(ld_path, os.X_OK):
        errs.append(f"missing or non-executable dynamic linker: {ld_path}")

    elfs = sorted(p for p in ref_bin.iterdir() if p.is_file())
    if not elfs:
        errs.append(f"no solver binaries found in {ref_bin}")

    libs = sorted(p for p in ref_lib.iterdir() if p.is_file())
    lib_deps: dict[str, list[str]] = {}
    for lp in libs:
        try:
            l_arch, deps = inspect_elf_needed(lp)
            if l_arch != target_arch:
                errs.append(f"{lp}: ELF arch '{l_arch}' != target '{target_arch}'")
            lib_deps[lp.name] = deps
        except Exception as exc:
            errs.append(str(exc))

    elf_deps: dict[pathlib.Path, list[str]] = {}
    for ep in elfs:
        if not os.access(ep, os.X_OK):
            errs.append(f"non-executable ref solver ELF: {ep}")
        try:
            e_arch, deps = inspect_elf_needed(ep)
            if e_arch != target_arch:
                errs.append(f"{ep}: ELF arch '{e_arch}' != target '{target_arch}'")
            elf_deps[ep] = deps
        except Exception as exc:
            errs.append(str(exc))

    for owner, deps in [*elf_deps.items(), *((ref_lib / k, v) for k, v in lib_deps.items())]:
        for dep in deps:
            if dep not in lib_deps:
                errs.append(f"{owner}: unresolved DT_NEEDED '{dep}' (missing from {ref_lib})")

    if not errs:
        errs.extend(_check_ref_verneed(elfs, libs))
    return errs


def verify_static_binary(path: pathlib.Path, target_arch: str) -> dict[str, Any]:
    if not path.is_file() or not os.access(path, os.X_OK):
        raise RuntimeError(f"Missing or non-executable binary: {path}")
    info = inspect_elf_static(path)
    if info["elf_arch"] != target_arch:
        raise RuntimeError(f"{path}: ELF arch '{info['elf_arch']}' != target '{target_arch}'")
    if info["has_pt_interp"] or info["has_pt_dynamic"]:
        raise RuntimeError(f"{path}: dynamically linked (PT_INTERP={info['has_pt_interp']}, PT_DYNAMIC={info['has_pt_dynamic']})")
    file_desc = ""
    if shutil.which("file"):
        file_desc = subprocess.check_output(["file", "-L", "-b", str(path)], text=True).strip()
        if "ELF 64-bit" not in file_desc or "statically linked" not in file_desc:
            raise RuntimeError(f"{path}: failed static `file` check: {file_desc}")
        if not re.search(r"x86-64|x86_64" if target_arch == "x86_64" else r"ARM aarch64|aarch64", file_desc):
            raise RuntimeError(f"{path}: `file` arch mismatch ({target_arch}): {file_desc}")
    readelf_machine = ""
    if shutil.which("readelf"):
        rd_h = subprocess.check_output(["readelf", "-h", str(path)], text=True)
        m = re.search(r"^\s*Machine:\s*(.+)$", rd_h, re.MULTILINE)
        readelf_machine = m.group(1).strip() if m else ""
        expected_mach = "X86-64" if target_arch == "x86_64" else "AArch64"
        if expected_mach not in readelf_machine:
            raise RuntimeError(f"{path}: `readelf -h` Machine '{readelf_machine}' != '{expected_mach}'")
        rd_d = subprocess.check_output(["readelf", "-d", str(path)], text=True, stderr=subprocess.STDOUT)
        needed = [ln.strip() for ln in rd_d.splitlines() if "NEEDED" in ln]
        if needed or ("There is no dynamic section" not in rd_d and rd_d.strip()):
            raise RuntimeError(f"{path}: unexpected `readelf -d` dynamic section:\n{rd_d}")
    data = path.read_bytes()
    return {"relpath": f"bin/{path.name}", "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "elf_arch": info["elf_arch"], "readelf_machine": readelf_machine, "file": file_desc, "dynamic_deps": []}


def validate_static_bundle(bundle_dir: pathlib.Path, target_arch: str) -> list[str]:
    bin_dir = bundle_dir / "bin"
    if not bin_dir.is_dir():
        return [f"missing bundle bin directory: {bin_dir}"]
    bins = sorted(p for p in bin_dir.iterdir() if p.is_file() and os.access(p, os.X_OK))
    if not bins:
        return [f"no executable binaries in {bin_dir}"]
    errs: list[str] = []
    for bp in bins:
        try:
            info = inspect_elf_static(bp)
            if info["elf_arch"] != target_arch:
                errs.append(f"{bp}: ELF arch '{info['elf_arch']}' != target '{target_arch}'")
            if info["has_pt_interp"]:
                errs.append(f"{bp}: has PT_INTERP (must be statically linked)")
        except Exception as exc:
            errs.append(str(exc))
    if (bundle_dir / "ref").is_dir():
        errs.extend(validate_ref_dir(bundle_dir / "ref", target_arch))
    return errs


_SIBLINGS_CACHE: dict[int, list[int]] = {}


def read_proc_stat() -> dict[int, tuple[int, int]]:
    proc_stat = pathlib.Path("/proc/stat")
    if not proc_stat.is_file():
        return {}
    out: dict[int, tuple[int, int]] = {}
    for ln in proc_stat.read_text(encoding="utf-8", errors="replace").splitlines():
        if ln.startswith("cpu") and ln[3:4].isdigit():
            ps = ln.split()
            vals = [int(x) for x in ps[1:9]]
            out[int(ps[0][3:])] = (vals[3] + (vals[4] if len(vals) > 4 else 0), sum(vals))
    return out


def cpu_siblings(cpu: int, *, include_self: bool = False) -> list[int]:
    if cpu not in _SIBLINGS_CACHE:
        p = pathlib.Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list")
        sibs: list[int] = []
        if p.is_file():
            for part in p.read_text(encoding="utf-8").strip().split(","):
                if "-" in part:
                    a, b = part.split("-", 1)
                    sibs.extend(range(int(a), int(b) + 1))
                elif part:
                    sibs.append(int(part))
        _SIBLINGS_CACHE[cpu] = sibs or [cpu]
    return list(_SIBLINGS_CACHE[cpu]) if include_self else [x for x in _SIBLINGS_CACHE[cpu] if x != cpu]


def sibling_util_delta(s1: dict[int, tuple[int, int]], s2: dict[int, tuple[int, int]], cpu: int) -> float:
    u_sib = 0.0
    for sib in cpu_siblings(cpu, include_self=False):
        if sib in s1 and sib in s2 and s2[sib][1] > s1[sib][1]:
            u_sib = max(u_sib, 1.0 - (s2[sib][0] - s1[sib][0]) / (s2[sib][1] - s1[sib][1]))
    return u_sib


def _rank_idle_cores(sleep_s: float, respect_affinity: bool) -> list[tuple[int, float]]:
    allowed = sorted(os.sched_getaffinity(0)) if (respect_affinity and hasattr(os, "sched_getaffinity")) else []
    s0 = read_proc_stat()
    if not s0:
        return [(c, 1.0) for c in (allowed or list(range(os.cpu_count() or 1)) or [0])]
    time.sleep(sleep_s)
    s1 = read_proc_stat()
    cands = [c for c in (allowed or sorted(s0)) if c in s0 and c in s1] or (allowed or [0])
    idle = {c: ((s1[c][0] - s0[c][0]) / (s1[c][1] - s0[c][1]) if s1[c][1] > s0[c][1] else 1.0) for c in s0 if c in s1}
    seen: set[tuple[int, ...]] = set()
    ranked: list[tuple[float, float, int, float]] = []
    cand_set = set(cands)
    for c in cands:
        sibs = cpu_siblings(c, include_self=True)
        key = tuple(sorted(sibs))
        if key in seen:
            continue
        seen.add(key)
        in_core = [x for x in sibs if x in cand_set] or [c]
        best_c = max(in_core, key=lambda x: idle.get(x, 0.5))
        ranked.append((-min(idle.get(x, 0.5) for x in sibs), -sum(idle.get(x, 0.5) for x in sibs), best_c, idle.get(best_c, 1.0)))
    ranked.sort()
    return [(x[2], x[3]) for x in ranked]


def select_idle_cpus(k: int = 1, sleep_s: float = 0.08, *, respect_affinity: bool = True) -> list[int]:
    return [c for c, _ in _rank_idle_cores(sleep_s, respect_affinity)[:k]]


def pick_idle_cpu(sample_sec: float = 0.10) -> tuple[int, float]:
    cid, frac = _rank_idle_cores(sample_sec, True)[0]
    return cid, frac * 100.0


def parse_active_leases(raw_json: str) -> list[dict[str, Any]]:
    stripped = raw_json.strip()
    if not stripped:
        return []
    data = json.loads(stripped)
    if isinstance(data, list):
        return [d for d in data if isinstance(d, dict)]
    if isinstance(data, dict):
        for key in ("reservations", "leases", "items"):
            if isinstance(data.get(key), list):
                return [d for d in data[key] if isinstance(d, dict)]
        return [data] if (data.get("reservation_id") or data.get("id")) else []
    raise GateError(f"Unexpected reservation list JSON type: {type(data).__name__}")


def parse_reservation_output(raw_json: str) -> tuple[str, str]:
    txt = raw_json.strip()
    try:
        d = json.loads(txt)
    except json.JSONDecodeError:
        objs = [ln for ln in txt.splitlines() if ln.strip().startswith("{")]
        if not objs:
            raise GateError(f"Failed to parse reservation JSON: {raw_json!r}") from None
        d = json.loads(objs[-1])
    lease_id = str(d.get("reservation_id") or d.get("id") or "").strip()
    hosts = d.get("hostnames") or d.get("hosts") or []
    base_host = str(hosts[0]).strip() if hosts else ""
    if not lease_id or not base_host:
        raise GateError(f"Failed to parse lease_id/base_host from reservation JSON: {raw_json!r}")
    return lease_id, base_host


def resolve_compute_host(base_host: str, arch: str, ne_output: str) -> str:
    target_arch = "X86_64" if arch == "x86_64" else "ARM64"
    cands: list[tuple[int, str]] = []
    saw_diorite_only = False
    for b in re.split(r"(?m)^(?=\s*Entity\s+)", ne_output):
        if "DIORITE_ACC" in b:
            saw_diorite_only = True
            continue
        if target_arch in b:
            m = re.search(r"(?i)(?:hostname|fqdn|machine_name|name)\s*[:=]\s*([a-z0-9_-]+)", b)
            if m and m.group(1).split(".")[0].startswith(base_host):
                h = m.group(1).split(".")[0]
                cands.append((0 if "-n1" in h else 1, h))
    if cands:
        cands.sort(key=(lambda x: x[0]) if arch == "aarch64" else (lambda x: -x[0]))
        return cands[0][1]
    if saw_diorite_only and "Entity" in ne_output:
        raise SmartNICError(f"node_entities_cli returned only DIORITE_ACC entities for {base_host} ({arch})")
    return base_host


def check_remote_lscpu(lscpu_out: str, arch: str) -> None:
    if arch == "x86_64":
        if "x86_64" not in lscpu_out:
            raise SmartNICError(f"Remote host is not x86_64:\n{lscpu_out[:400]}")
    else:
        if "aarch64" not in lscpu_out:
            raise SmartNICError(f"Remote host is not aarch64:\n{lscpu_out[:400]}")
        if ("0xd0c" in lscpu_out or "Neoverse-N1" in lscpu_out) and re.search(r"^CPU\(s\):\s*16\b", lscpu_out, re.MULTILINE):
            raise SmartNICError("Landed on 16-core Diorite SmartNIC (0xd0c, CPU(s): 16)! Aborting.")


CommandRunner = Callable[[list[str], float], subprocess.CompletedProcess[str]]


def default_command_runner(cmd: list[str], timeout_s: float) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s, check=False)


class DevRezLeaseGuard:
    """4-layer zero-leak DevRez lease lifecycle manager."""

    def __init__(self, arch: str, pool: str = DEFAULT_POOL, duration: str = DEFAULT_DURATION,
                 purpose: str = "LeanQbe BLD-3 bare-metal A/B gate", res_bin: str = RES_BIN,
                 ne_bin: str = NE_BIN, runner: CommandRunner = default_command_runner) -> None:
        self.arch = normalize_arch(arch, strict=True)
        if parse_duration_seconds(duration) > MAX_DURATION_SECONDS:
            raise ValueError(f"Refusing DevRez duration '{duration}' > 1h zero-leak cap")
        self.pool, self.duration, self.purpose = pool, duration, purpose
        self.res_bin, self.ne_bin, self.runner = res_bin, ne_bin, runner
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
        self._run_checked(["gcertstatus"], 15.0, "gcertstatus")
        if "id_ecdsa_google" not in self._run_checked(["ssh-add", "-L"], 15.0, "ssh-add -L"):
            raise GateError("No ProdSSH cert (id_ecdsa_google) in SSH_AUTH_SOCK")
        for bdir in bundle_dirs:
            errs = validate_static_bundle(bdir, self.arch)
            if errs:
                raise GateError("Static bundle validation failed:\n  " + "\n  ".join(errs))
        active = parse_active_leases(self._run_checked([self.res_bin, "--agent", "list", "--json"], 20.0, "DevRez pre-audit"))
        self.audit_log.append({"stage": "pre_audit", "active_count": len(active), "leases": active})
        if active:
            raise LeaseLeakError(f"Pre-audit failed: {len(active)} active DevRez lease(s) already present: {active}")

    def layer2_acquire_lease(self) -> tuple[str, str]:
        last_err = ""
        for fam, gen in ARCH_FAMILIES[self.arch]:
            cmd = [self.res_bin, "--agent", "request", "-o", self.pool, "-f", fam, "-g", gen,
                   "--setup_name=*", f"--duration={self.duration}", "--cli_poll_timeout=8m",
                   "--purpose", f"{self.purpose} ({self.arch})", "--json"]
            res = self.runner(cmd, 600.0)
            if res.returncode == 0:
                lease_id, base_host = parse_reservation_output(res.stdout)
                self.lease_id = lease_id
                self.audit_log.append({"stage": "acquired", "lease_id": lease_id, "base_host": base_host, "family": fam, "genus": gen})
                return lease_id, base_host
            last_err = res.stderr or res.stdout
        raise GateError(f"Failed to acquire DevRez lease for {self.arch}: {last_err}")

    def layer3_smartnic_guard(self, base_host: str, remote_dir: str) -> str:
        ne_res = self.runner([self.ne_bin, "lookup", base_host], 30.0)
        ne_out = ne_res.stdout if ne_res.returncode == 0 else (ne_res.stdout + ne_res.stderr)
        compute_fqdn = f"{resolve_compute_host(base_host, self.arch, ne_out)}.prod.google.com"
        self.compute_fqdn, self.remote_dir = compute_fqdn, remote_dir
        lscpu_out = self._run_checked(["ssh", *SSH_OPTS, f"root@{compute_fqdn}", "uname -a; lscpu"], 30.0, f"post-SSH lscpu on {compute_fqdn}")
        check_remote_lscpu(lscpu_out, self.arch)
        self.audit_log.append({"stage": "smartnic_ok", "compute_fqdn": compute_fqdn})
        return compute_fqdn

    def layer4_cleanup(self) -> None:
        errors: list[str] = []
        if self.compute_fqdn and self.remote_dir:
            try:
                self.runner(["ssh", *SSH_OPTS, f"root@{self.compute_fqdn}", f"rm -rf {shlex.quote(self.remote_dir)}"], 25.0)
            except Exception as exc:
                errors.append(f"remote cleanup error: {exc}")
        if self.lease_id:
            released = False
            for _ in range(3):
                try:
                    if self.runner([self.res_bin, "release", self.lease_id], 25.0).returncode == 0:
                        released = True
                        break
                except Exception:
                    pass
            try:
                chk = self.runner([self.res_bin, "--agent", "list", "--json"], 20.0)
                still_listed = any((d.get("reservation_id") or d.get("id")) == self.lease_id for d in parse_active_leases(chk.stdout))
            except Exception:
                still_listed = not released
            if still_listed:
                self.runner(["stubby", "call", "blade:ti-devrez-devrez", "DevRezService.DeleteReservation", f"reservation_id: '{self.lease_id}'"], 25.0)
        post_res = self.runner([self.res_bin, "--agent", "list", "--json"], 20.0)
        active = parse_active_leases(post_res.stdout) if post_res.returncode == 0 else []
        if post_res.returncode != 0:
            errors.append(f"post-audit list failed: {post_res.stderr or post_res.stdout}")
        self.audit_log.append({"stage": "post_audit", "active_count": len(active), "leases": active})
        if active:
            raise LeaseLeakError(f"Post-audit failed: {len(active)} active DevRez lease(s) remain: {active}")
        if errors:
            raise GateError("; ".join(errors))


def _verify_static_elf_for_cli(path: pathlib.Path, target_arch: str) -> None:
    try:
        info = inspect_elf_static(path)
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        raise SystemExit(3) from None
    if info["elf_arch"] != target_arch:
        print(f"ERROR: binary {path} is {info['elf_arch']}, expected {target_arch} ELF64", file=sys.stderr)
        raise SystemExit(3)
    if info["has_pt_interp"]:
        print(f"ERROR: binary {path} has PT_INTERP (dynamically linked); must be static!", file=sys.stderr)
        raise SystemExit(4)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Shared LeanQbe benchmark utility CLI.")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("pick-idle-cpu").add_argument("--sample-sec", type=float, default=0.10)
    p_cnf = sub.add_parser("stage-kissat-cnfs")
    p_cnf.add_argument("--root", type=pathlib.Path, required=True)
    p_cnf.add_argument("--out-dir", type=pathlib.Path, required=True)
    p_ne = sub.add_parser("resolve-compute-host")
    p_ne.add_argument("--base-host", required=True)
    p_ne.add_argument("--arch", required=True)
    sub.add_parser("parse-lease-req")
    sub.add_parser("assert-zero-leases").add_argument("--stage", default="audit")
    p_ref = sub.add_parser("verify-ref-dir")
    p_ref.add_argument("--arch", required=True)
    p_ref.add_argument("--ref-dir", type=pathlib.Path, required=True)
    p_se = sub.add_parser("verify-static-elf")
    p_se.add_argument("--arch", required=True)
    g_se = p_se.add_mutually_exclusive_group(required=True)
    g_se.add_argument("--bin", type=pathlib.Path)
    g_se.add_argument("--dir", type=pathlib.Path)
    sub.add_parser("check-remote-lscpu").add_argument("--arch", required=True)

    args = ap.parse_args(argv)
    if args.cmd == "pick-idle-cpu":
        cid, pct = pick_idle_cpu(args.sample_sec)
        print(f"{cid} {pct:.1f}")
    elif args.cmd == "stage-kissat-cnfs":
        for rel in stage_kissat_18_cnfs(args.root, args.out_dir):
            print(args.out_dir / rel)
    elif args.cmd == "resolve-compute-host":
        print(resolve_compute_host(args.base_host, normalize_arch(args.arch, strict=True), sys.stdin.read()))
    elif args.cmd == "parse-lease-req":
        lid, bhost = parse_reservation_output(sys.stdin.read())
        print(f"{lid}\t{bhost}")
    elif args.cmd == "assert-zero-leases":
        active = parse_active_leases(sys.stdin.read())
        if active:
            raise SystemExit(f"ERROR: {args.stage} detected {len(active)} active DevRez lease(s): {active}")
    elif args.cmd == "verify-ref-dir":
        norm_arch = normalize_arch(args.arch, strict=True)
        errs = validate_ref_dir(args.ref_dir, norm_arch)
        if errs:
            raise SystemExit("ERROR: ref runtime verification failed:\n  " + "\n  ".join(errs))
        n_elfs = sum(1 for p in (args.ref_dir / "bin").iterdir() if p.is_file())
        n_libs = sum(1 for p in (args.ref_dir / "lib").iterdir() if p.is_file())
        print(f"PRE_FLIGHT: ref/ verified ({n_elfs} ELF(s), {n_libs} shared lib(s), closed DT_NEEDED for {norm_arch}).")
    elif args.cmd == "verify-static-elf":
        norm_arch = normalize_arch(args.arch, strict=True)
        if args.bin is not None:
            _verify_static_elf_for_cli(args.bin, norm_arch)
        else:
            bins = sorted(p for p in args.dir.iterdir() if p.is_file() and os.access(p, os.X_OK)) if args.dir.is_dir() else []
            if not bins:
                print(f"ERROR: no executable binaries found in {args.dir}", file=sys.stderr)
                return 3
            for bp in bins:
                _verify_static_elf_for_cli(bp, norm_arch)
            print(f"PRE_FLIGHT: {len(bins)} binaries verified static ELF64 with 0 PT_INTERP ({norm_arch}).")
    elif args.cmd == "check-remote-lscpu":
        try:
            check_remote_lscpu(sys.stdin.read(), normalize_arch(args.arch, strict=True))
        except SmartNICError as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 6
    return 0


if __name__ == "__main__":
    sys.exit(main())
