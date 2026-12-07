#!/usr/bin/env python3
"""Alignment-controlled multi-round interleaved A/B timing helper for C0/LeanQbe benchmarks.

Modes:
  1. Multi-round interleaved binary timing (rotating order, SMT-aware idle CPU selection,
     symmetric burst rejection across all binaries, rc/chk parity check):
       ab_robust.py [--rounds 8] [--tol 0.04] [--cpu auto] <bin1> <bin2> [...] -- <args...>

  2. Assembly loop-header alignment normalizer (rewrites all backward-branch loop-header
     alignments to uniform `.p2align <N>`, e.g. N=5 for 32B or N=6 for 64B):
       ab_robust.py --normalize-asm 5 <in.s> <out.s>

  3. Combined raw + alignment-controlled `.s` A/B comparison in one interleaved session:
       ab_robust.py --asm-ab --p2align 5 [--cc clang] [--link-arg ...] <a.s> <b.s> -- <args...>
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

KV_RE = re.compile(r"(\w+)=([^\s]+)")
JMP_RE = re.compile(
    r"^(?:j[a-z]+|jmpq?|b(?:\.[a-z]+)?|cbn?z|tbn?z)\s+(?:[^,]+,\s*)*(?:#?([A-Za-z0-9_.$]+))$"
)


def is_local_label(lbl: str) -> bool:
    return lbl.startswith(".L") or ".L" in lbl


def normalize_asm_text(text: str, loop_p2align: int, entry_p2align: int = 4) -> str:
    raw_lines = text.splitlines()
    # Pass 1: detect intra-function backward-branch local loop headers.
    seen_local: set[str] = set()
    loop_hdrs: set[str] = set()
    for raw in raw_lines:
        s = raw.strip()
        if not s or s.startswith(("#", "//", "/*")) or s.startswith(".") and not s.endswith(":"):
            continue
        if s.endswith(":"):
            lbl = s[:-1].strip()
            if is_local_label(lbl):
                seen_local.add(lbl)
            else:
                seen_local.clear()
            continue
        m = JMP_RE.match(s)
        if m:
            tgt = m.group(1)
            if tgt in seen_local:
                loop_hdrs.add(tgt)

    # Pass 2: strip existing `.p2align` immediately preceding labels and re-emit uniform directives.
    out: list[str] = []
    i = 0
    n = len(raw_lines)
    while i < n:
        s = raw_lines[i].strip()
        if s.startswith(".p2align") and i + 1 < n and raw_lines[i + 1].strip().endswith(":"):
            i += 1
            continue
        if s.endswith(":"):
            lbl = s[:-1].strip()
            if is_local_label(lbl):
                if loop_p2align > 0 and lbl in loop_hdrs:
                    out.append(f".p2align {loop_p2align}")
            elif entry_p2align > 0:
                out.append(f".p2align {entry_p2align}")
        out.append(raw_lines[i])
        i += 1
    return "\n".join(out) + ("\n" if text.endswith("\n") else "")


def read_proc_stat() -> dict[int, tuple[int, int]]:
    out: dict[int, tuple[int, int]] = {}
    for ln in pathlib.Path("/proc/stat").read_text(encoding="utf-8").splitlines():
        if ln.startswith("cpu") and ln[3:4].isdigit():
            ps = ln.split()
            vals = [int(x) for x in ps[1:9]]
            idle = vals[3] + (vals[4] if len(vals) > 4 else 0)
            out[int(ps[0][3:])] = (idle, sum(vals))
    return out


def pick_idle_cpu(sample_sec: float) -> int:
    allowed = sorted(os.sched_getaffinity(0))
    s0 = read_proc_stat()
    time.sleep(sample_sec)
    s1 = read_proc_stat()
    idle = {
        c: (s1[c][0] - s0[c][0]) / max(1, s1[c][1] - s0[c][1])
        for c in allowed
        if c in s0 and c in s1
    }
    best_cpu, best_sc = allowed[0], (-1.0, -1.0)
    for c in allowed:
        sibs = [c]
        p = pathlib.Path(f"/sys/devices/system/cpu/cpu{c}/topology/thread_siblings_list")
        if p.is_file():
            sibs = []
            for part in p.read_text(encoding="utf-8").strip().split(","):
                if "-" in part:
                    a, b = part.split("-", 1)
                    sibs.extend(range(int(a), int(b) + 1))
                else:
                    sibs.append(int(part))
        sc = (min(idle.get(x, 0.5) for x in sibs), idle.get(c, 0.5))
        if sc > best_sc:
            best_sc, best_cpu = sc, c
    return best_cpu


def parse_bench_stdout(stdout: str, tag_hint: str) -> list[tuple[str, int, float, str, str]]:
    """Return list of `(row_key, rc, ms, chk, raw_format)` rows."""
    rows: list[tuple[str, int, float, str, str]] = []
    for raw in stdout.splitlines():
        ln = raw.strip()
        if not ln:
            continue
        parts = ln.split("\t")
        if len(parts) >= 3 and "=" not in parts[1]:
            fnm = os.path.basename(parts[0])
            rows.append((f"kissat:{fnm}", int(parts[1]), float(parts[2]), "", f"kissat\t{parts[0]}"))
            continue
        kv = dict(KV_RE.findall(ln))
        if "rc" in kv and "ms" in kv:
            case = kv.get("case", "")
            key = f"{tag_hint}_{case}" if case else tag_hint
            chk = kv.get("chk", "")
            rows.append((key, int(kv["rc"]), float(kv["ms"]), chk, f"kv\t{case}"))
    if not rows:
        raise RuntimeError(f"failed to parse benchmark output:\n{stdout}")
    return rows


def run_one(
    cpu: int | None,
    use_taskset: bool,
    timeout_sec: int,
    exe: str,
    run_args: list[str],
    tag_hint: str,
) -> list[tuple[str, int, float, str, str]]:
    cmd: list[str] = []
    if use_taskset and cpu is not None:
        cmd.extend(["taskset", "-c", str(cpu)])
    cmd.append(exe)
    cmd.extend(run_args)
    res = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        timeout=timeout_sec,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(
            f"command failed (exit={res.returncode}): {' '.join(cmd)}\nstderr:\n{res.stderr}"
        )
    return parse_bench_stdout(res.stdout, tag_hint)


def run_interleaved(
    bins: list[str],
    labels: list[str],
    run_args: list[str],
    rounds: int,
    max_tries: int,
    tol: float,
    cpu_spec: str,
    pin: bool,
    sample_sec: float,
    timeout_sec: int,
    tag_hint: str,
) -> tuple[int, int, list[list[list[tuple[str, int, float, str, str]]]]]:
    has_taskset = pin and shutil.which("taskset") is not None
    nb = len(bins)
    all_rounds: list[list[list[tuple[str, int, float, str, str]]]] = []
    best_tot: list[float | None] = [None] * nb
    ref_meta: dict[str, tuple[int, str]] = {}

    def filter_clean() -> list[list[list[tuple[str, int, float, str, str]]]]:
        if any(b is None for b in best_tot):
            return []
        return [
            rnd
            for rnd in all_rounds
            if all(
                sum(r[2] for r in rnd[bi]) <= (1.0 + tol) * (best_tot[bi] or 0.0)
                for bi in range(nb)
            )
        ]

    tries = 0
    kept_rounds: list[list[list[tuple[str, int, float, str, str]]]] = []
    while len(kept_rounds) < rounds and tries < max_tries:
        tries += 1
        cpu: int | None = None
        if has_taskset:
            cpu = pick_idle_cpu(sample_sec) if cpu_spec == "auto" else int(cpu_spec)
        rot = tries % nb
        order = list(range(rot, nb)) + list(range(0, rot))
        cur: list[list[tuple[str, int, float, str, str]]] = [[] for _ in range(nb)]
        for bi in order:
            rows = run_one(cpu, has_taskset, timeout_sec, bins[bi], run_args, tag_hint)
            for key, rc, _, chk, _ in rows:
                if key in ref_meta:
                    exp_rc, exp_chk = ref_meta[key]
                    if rc != exp_rc:
                        raise RuntimeError(
                            f"rc mismatch on {key}: {labels[bi]} got {rc}, expected {exp_rc}"
                        )
                    if exp_chk and chk and chk.lower() != exp_chk.lower():
                        raise RuntimeError(
                            f"chk mismatch on {key}: {labels[bi]} got {chk}, expected {exp_chk}"
                        )
                else:
                    ref_meta[key] = (rc, chk)
            cur[bi] = rows

        all_rounds.append(cur)
        tots = [sum(r[2] for r in cur[bi]) for bi in range(nb)]
        for bi in range(nb):
            if best_tot[bi] is None or tots[bi] < best_tot[bi]:  # type: ignore[operator]
                best_tot[bi] = tots[bi]
        kept_rounds = filter_clean()

    strict_kept = len(kept_rounds)
    if len(kept_rounds) < min(2, rounds) and all_rounds:
        mins = [min(sum( rnd[bi][k][2] for k in range(len(rnd[bi])) ) for rnd in all_rounds)
                for bi in range(nb)]
        scored = sorted(
            all_rounds,
            key=lambda rnd: max(
                sum(r[2] for r in rnd[bi]) / max(1e-9, mins[bi]) for bi in range(nb)
            ),
        )
        kept_rounds = scored[: min(rounds, len(scored))]

    return strict_kept, tries, kept_rounds


def p25(xs: list[float]) -> float:
    s = sorted(xs)
    return s[max(0, (len(s) - 1) // 4)]


def emit_native_logs(
    tag_prefix: str,
    log_paths: list[str],
    kept_rounds: list[list[list[tuple[str, int, float, str, str]]]],
    stat_mode: str,
) -> None:
    nb = len(log_paths)
    nrows = len(kept_rounds[0][0])
    for bi in range(nb):
        with open(log_paths[bi], "a", encoding="utf-8") as fh:
            for ri in range(nrows):
                _, rc, _, chk, raw_fmt = kept_rounds[0][bi][ri]
                samples = [rnd[bi][ri][2] for rnd in kept_rounds]
                val = statistics.median(samples) if stat_mode == "median" else min(samples)
                kind, extra = raw_fmt.split("\t", 1)
                if kind == "kissat":
                    fh.write(f"{extra}\t{rc}\t{val:.3f}\n")
                else:
                    parts: list[str] = []
                    if extra:
                        parts.append(f"case={extra}")
                    parts.append(f"rc={rc}")
                    if chk:
                        parts.append(f"chk={chk}")
                    parts.append(f"ms={val:.3f}")
                    fh.write(f"{tag_prefix}\t{' '.join(parts)}\n")


def print_summary(
    labels: list[str],
    strict_kept: int,
    tries: int,
    kept_rounds: list[list[list[tuple[str, int, float, str, str]]]],
    quiet: bool = False,
) -> dict[str, object]:
    nb = len(labels)
    tots = [[sum(r[2] for r in rnd[bi]) for rnd in kept_rounds] for bi in range(nb)]
    base_min = min(tots[0])
    base_med = statistics.median(tots[0])
    summary_bins = []
    if not quiet:
        print(f"rounds strict_kept={strict_kept}/{tries} used={len(kept_rounds)}")
    for bi, lbl in enumerate(labels):
        mn = min(tots[bi])
        q1 = p25(tots[bi])
        md = statistics.median(tots[bi])
        r_min = mn / base_min if base_min > 0 else float("inf")
        r_med = md / base_med if base_med > 0 else float("inf")
        rc0 = kept_rounds[0][bi][0][1]
        summary_bins.append(
            {
                "label": lbl,
                "rc": rc0,
                "min_ms": round(mn, 4),
                "p25_ms": round(q1, 4),
                "med_ms": round(md, 4),
                "min_ratio": round(r_min, 4),
                "med_ratio": round(r_med, 4),
                "samples_ms": [round(x, 4) for x in tots[bi]],
            }
        )
        if not quiet:
            print(
                f"  {lbl:28s} min={mn:8.3f} p25={q1:8.3f} med={md:8.3f}"
                f"  min/base={r_min:.3f}x  med/base={r_med:.3f}x  (rc={rc0})"
            )
    return {
        "strict_kept": strict_kept,
        "tries": tries,
        "used": len(kept_rounds),
        "binaries": summary_bins,
    }


def run_asm_ab(args: argparse.Namespace, asm_files: list[str], run_args: list[str]) -> int:
    if len(asm_files) < 2:
        raise SystemExit("ERROR: --asm-ab requires at least two .s assembly files")
    cc = args.cc or os.environ.get("CC", "clang")
    p2 = args.p2align
    with tempfile.TemporaryDirectory(prefix="leanqbe-asm-ab.") as td:
        tdp = pathlib.Path(td)
        bins: list[str] = []
        labels: list[str] = []
        for mode, norm_p2 in [("raw", None), (f"N{p2}", p2)]:
            for idx, sp in enumerate(asm_files):
                src_p = pathlib.Path(sp)
                stem = src_p.stem
                tag = f"{mode}:{stem}"
                work_s = tdp / f"{mode}_{idx}_{stem}.s"
                txt = src_p.read_text(encoding="utf-8")
                if norm_p2 is not None:
                    txt = normalize_asm_text(txt, norm_p2)
                work_s.write_text(txt, encoding="utf-8")
                obj_p = tdp / f"{mode}_{idx}_{stem}.o"
                exe_p = tdp / f"{mode}_{idx}_{stem}"
                subprocess.run([cc, "-c", str(work_s), "-o", str(obj_p)], check=True)
                subprocess.run(
                    [cc, *args.link_arg, str(obj_p), "-o", str(exe_p)],
                    check=True,
                )
                bins.append(str(exe_p))
                labels.append(tag)

        strict_kept, tries, kept = run_interleaved(
            bins=bins,
            labels=labels,
            run_args=run_args,
            rounds=args.rounds,
            max_tries=args.max_tries or args.rounds * 4,
            tol=args.tol,
            cpu_spec=args.cpu,
            pin=not args.no_pin,
            sample_sec=args.sample_sec,
            timeout_sec=args.timeout,
            tag_hint="asm_ab",
        )
        summary = print_summary(labels, strict_kept, tries, kept, quiet=args.quiet)
        k = len(asm_files)
        b_list: list[dict[str, object]] = summary["binaries"]  # type: ignore[assignment]
        raw0 = float(b_list[0]["min_ms"])  # type: ignore[arg-type]
        norm0 = float(b_list[k]["min_ms"])  # type: ignore[arg-type]
        if not args.quiet:
            print(f"alignment-controlled ratios (N{p2} = .p2align {p2} on all loop headers):")
            for i in range(1, k):
                ri = float(b_list[i]["min_ms"]) / raw0  # type: ignore[arg-type]
                ni = float(b_list[k + i]["min_ms"]) / norm0  # type: ignore[arg-type]
                nm = pathlib.Path(asm_files[i]).stem
                b0 = pathlib.Path(asm_files[0]).stem
                print(f"  {nm} / {b0}: raw={ri:.3f}x  N{p2}_controlled={ni:.3f}x")
        if args.json:
            pathlib.Path(args.json).write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return 0


def main(argv: list[str] | None = None) -> int:
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    if "--" in raw_argv:
        sep = raw_argv.index("--")
        pre, run_args = raw_argv[:sep], raw_argv[sep + 1 :]
    else:
        pre, run_args = raw_argv, []

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rounds", type=int, default=8)
    ap.add_argument("--max-tries", type=int, default=0)
    ap.add_argument("--tol", type=float, default=0.04)
    ap.add_argument("--cpu", default="auto")
    ap.add_argument("--no-pin", action="store_true")
    ap.add_argument("--sample-sec", type=float, default=0.10)
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--labels", default="")
    ap.add_argument("--tag", default="bench")
    ap.add_argument("--stat", choices=["min", "median"], default="min")
    ap.add_argument("--emit-logs", default="", help="Comma-separated output log paths per binary")
    ap.add_argument("--json", default="")
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--normalize-asm", nargs=3, metavar=("P2ALIGN", "IN_S", "OUT_S"))
    ap.add_argument("--asm-ab", action="store_true")
    ap.add_argument("--p2align", type=int, default=5)
    ap.add_argument("--cc", default="")
    ap.add_argument("--link-arg", action="append", default=[])
    ap.add_argument("targets", nargs="*")
    args = ap.parse_args(pre)

    if args.normalize_asm:
        p2_str, in_s, out_s = args.normalize_asm
        txt = pathlib.Path(in_s).read_text(encoding="utf-8")
        pathlib.Path(out_s).write_text(normalize_asm_text(txt, int(p2_str)), encoding="utf-8")
        return 0

    if args.asm_ab:
        return run_asm_ab(args, args.targets, run_args)

    bins: list[str] = []
    for t in args.targets:
        bins.extend(x for x in t.split(",") if x)
    if len(bins) < 1:
        ap.error("provide at least one binary before '--'")

    labels = (
        [x for x in args.labels.split(",") if x]
        if args.labels
        else [os.path.basename(b) for b in bins]
    )
    if len(labels) != len(bins):
        ap.error(f"--labels count ({len(labels)}) != binaries count ({len(bins)})")
    emit_logs = [x for x in args.emit_logs.split(",") if x] if args.emit_logs else None
    if emit_logs is not None and len(emit_logs) != len(bins):
        ap.error(f"--emit-logs count ({len(emit_logs)}) != binaries count ({len(bins)})")

    strict_kept, tries, kept = run_interleaved(
        bins=bins,
        labels=labels,
        run_args=run_args,
        rounds=max(1, args.rounds),
        max_tries=args.max_tries if args.max_tries > 0 else max(4, args.rounds * 4),
        tol=args.tol,
        cpu_spec=args.cpu,
        pin=not args.no_pin,
        sample_sec=args.sample_sec,
        timeout_sec=args.timeout,
        tag_hint=args.tag,
    )
    summary = print_summary(labels, strict_kept, tries, kept, quiet=args.quiet)
    if emit_logs is not None:
        emit_native_logs(args.tag, emit_logs, kept, args.stat)
    if args.json:
        pathlib.Path(args.json).write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
