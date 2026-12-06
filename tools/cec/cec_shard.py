#!/usr/bin/env python3
"""Shard multi-output CEC2 miters by compare point and optionally run in parallel.

Subcommands:
  split  Split a CEC2 problem into output-sliced CEC2 shards + manifest.json
  run    Split, generate hints with sweeper, and verify shards in parallel
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
import pathlib
import shlex
import shutil
import struct
import subprocess
import sys
import tempfile

CEC2_MAGIC = 0x32434543
CEH2_MAGIC = 0x32484543
OP_EQUIV_ART_CUT = 3
OP_RE_STRASH = 7
OP_EQUIV_ART_CUT_AUX = 8
HYBRID_TAGS = {OP_EQUIV_ART_CUT, OP_RE_STRASH, OP_EQUIV_ART_CUT_AUX}
CEC2_VER = 2
CEC_MAX_NODES = 0x04000000
CEC_MAX_OUT = 65536


def read_cec2(path: pathlib.Path) -> tuple[int, list[tuple[int, int]], list[tuple[int, int]]]:
    data = path.read_bytes()
    if len(data) < 20:
        raise ValueError(f"{path}: truncated CEC2 header")
    magic, ver, n_pi, n_gates, n_out = struct.unpack_from("<5I", data, 0)
    if magic != CEC2_MAGIC or ver != CEC2_VER:
        raise ValueError(f"{path}: bad CEC2 magic/version ({magic:#x}, v{ver})")
    orig_len = n_pi + 1 + n_gates
    if orig_len >= CEC_MAX_NODES or not (1 <= n_out <= CEC_MAX_OUT):
        raise ValueError(f"{path}: out-of-range dimensions")
    expect = 20 + 8 * (n_gates + n_out)
    if len(data) != expect:
        raise ValueError(f"{path}: size mismatch ({len(data)} != {expect})")
    words = struct.unpack_from(f"<{2 * (n_gates + n_out)}I", data, 20)
    gates = [(words[2 * i], words[2 * i + 1]) for i in range(n_gates)]
    off = 2 * n_gates
    outs = [(words[off + 2 * i], words[off + 2 * i + 1]) for i in range(n_out)]
    return n_pi, gates, outs


def write_cec2(
    path: pathlib.Path,
    n_pi: int,
    gates: list[tuple[int, int]],
    outs: list[tuple[int, int]],
) -> int:
    words = [CEC2_MAGIC, CEC2_VER, n_pi, len(gates), len(outs)]
    for l0, l1 in gates:
        words.append(l0)
        words.append(l1)
    for ol, or_ in outs:
        words.append(ol)
        words.append(or_)
    blob = struct.pack(f"<{len(words)}I", *words)
    path.write_bytes(blob)
    return len(blob)


def trim_coi_shard(
    n_pi: int,
    gates: list[tuple[int, int]],
    outs_slice: list[tuple[int, int]],
) -> tuple[list[tuple[int, int]], list[tuple[int, int]]]:
    """Extract only the cone-of-influence gates for `outs_slice` (keeping PI IDs fixed)."""
    keep = bytearray(n_pi + 1 + len(gates))
    stk = []
    for ol, or_ in outs_slice:
        for lit in (ol, or_):
            nd = lit >> 1
            if nd > n_pi and not keep[nd]:
                keep[nd] = 1
                stk.append(nd)
    while stk:
        nd = stk.pop()
        l0, l1 = gates[nd - (n_pi + 1)]
        for lit in (l0, l1):
            ch = lit >> 1
            if ch > n_pi and not keep[ch]:
                keep[ch] = 1
                stk.append(ch)
    remap = list(range(n_pi + 1)) + [0] * len(gates)
    new_gates: list[tuple[int, int]] = []
    for g_idx, (l0, l1) in enumerate(gates):
        nd = n_pi + 1 + g_idx
        if keep[nd]:
            nid = n_pi + 1 + len(new_gates)
            remap[nd] = nid
            new_gates.append((
                (remap[l0 >> 1] << 1) | (l0 & 1),
                (remap[l1 >> 1] << 1) | (l1 & 1),
            ))
    new_outs = [
        ((remap[ol >> 1] << 1) | (ol & 1), (remap[or_ >> 1] << 1) | (or_ & 1))
        for ol, or_ in outs_slice
    ]
    return new_gates, new_outs


def compute_ranges(n_out: int, shards: int | None, shard_size: int | None) -> list[tuple[int, int]]:
    if shard_size is not None:
        if shard_size <= 0:
            raise ValueError("--shard-size must be positive")
        return [(i, min(n_out, i + shard_size)) for i in range(0, n_out, shard_size)]
    k = shards if shards is not None else min(n_out, os.cpu_count() or 4)
    if k <= 0:
        raise ValueError("--shards must be positive")
    k = min(k, n_out)
    base, rem = divmod(n_out, k)
    ranges = []
    pos = 0
    for i in range(k):
        sz = base + (1 if i < rem else 0)
        ranges.append((pos, pos + sz))
        pos += sz
    return ranges


def parse_groups(groups_input: str | pathlib.Path | list, n_out: int) -> list[list[int]]:
    if isinstance(groups_input, list):
        raw = groups_input
    elif isinstance(groups_input, (str, pathlib.Path)):
        p = pathlib.Path(groups_input)
        if p.is_file():
            raw = json.loads(p.read_text(encoding="utf-8"))
        elif str(groups_input).strip().startswith(("[", "{")):
            raw = json.loads(str(groups_input))
        elif p.suffix == ".json" or not p.exists():
            raise FileNotFoundError(f"Groups file not found: {groups_input}")
        else:
            raw = json.loads(str(groups_input))
    else:
        raise ValueError(f"Invalid groups input: {groups_input!r}")

    if not isinstance(raw, list):
        raise ValueError("Groups specification must be a JSON list of groups")

    groups: list[list[int]] = []
    seen: set[int] = set()
    for grp in raw:
        if not isinstance(grp, list):
            raise ValueError(f"Each group must be a list of output indices, got {type(grp).__name__}")
        cleaned_grp = []
        for x in grp:
            idx = int(x)
            if idx < 0 or idx >= n_out:
                raise ValueError(f"Output index {idx} out of range [0, {n_out})")
            if idx in seen:
                raise ValueError(f"Duplicate output index {idx} across groups")
            seen.add(idx)
            cleaned_grp.append(idx)
        if cleaned_grp:
            groups.append(cleaned_grp)

    for idx in range(n_out):
        if idx not in seen:
            groups.append([idx])
            seen.add(idx)

    return groups


def pack_groups(
    groups: list[list[int]],
    shard_size: int | None,
    shards: int | None,
    n_out: int,
) -> list[list[int]]:
    if shard_size is not None:
        if shard_size <= 0:
            raise ValueError("--shard-size must be positive")
        limit = shard_size
    elif shards is not None:
        if shards <= 0:
            raise ValueError("--shards must be positive")
        limit = max(1, (n_out + shards - 1) // shards)
    else:
        k = min(n_out, os.cpu_count() or 4)
        limit = max(1, (n_out + k - 1) // k)

    packed: list[list[int]] = []
    cur: list[int] = []
    for grp in groups:
        if not grp:
            continue
        if not cur:
            cur = list(grp)
        elif len(cur) + len(grp) <= limit:
            cur.extend(grp)
        else:
            packed.append(cur)
            cur = list(grp)
    if cur:
        packed.append(cur)
    return packed


def create_shards(
    prob_path: pathlib.Path,
    out_dir: pathlib.Path,
    shards: int | None,
    shard_size: int | None,
    prefix: str,
    trim_coi: bool,
    groups: str | pathlib.Path | list | None = None,
) -> list[dict[str, object]]:
    n_pi, gates, outs = read_cec2(prob_path)
    if groups is not None:
        parsed = parse_groups(groups, len(outs))
        shard_index_lists = pack_groups(parsed, shard_size, shards, len(outs))
    else:
        ranges = compute_ranges(len(outs), shards, shard_size)
        shard_index_lists = [list(range(lo, hi)) for lo, hi in ranges]

    out_dir.mkdir(parents=True, exist_ok=True)
    manifest = []
    for idx, out_indices in enumerate(shard_index_lists):
        sub_outs = [outs[i] for i in out_indices]
        if trim_coi:
            sub_gates, sub_outs = trim_coi_shard(n_pi, gates, sub_outs)
        else:
            sub_gates = gates
        sp = out_dir / f"{prefix}_{idx:04d}.cec2"
        nbytes = write_cec2(sp, n_pi, sub_gates, sub_outs)
        lo = min(out_indices) if out_indices else 0
        hi = (max(out_indices) + 1) if out_indices else 0
        manifest.append({
            "index": idx,
            "path": str(sp),
            "out_start": lo,
            "out_end": hi,
            "out_indices": out_indices,
            "n_out": len(out_indices),
            "n_gates": len(sub_gates),
            "bytes": nbytes,
        })
    (out_dir / "manifest.json").write_text(json.dumps({
        "source": str(prob_path),
        "n_pi": n_pi,
        "n_gates": len(gates),
        "n_out": len(outs),
        "trim_coi": trim_coi,
        "shards": manifest,
    }, indent=2) + "\n", encoding="utf-8")
    return manifest


def ceh2_has_art_cut(hints_path: pathlib.Path) -> bool:
    """Return True if `hints_path` is a CEH2 stream containing hybrid hint tags (3, 7, or 8)."""
    if not hints_path.is_file():
        return False
    data = hints_path.read_bytes()
    if len(data) < 8:
        return False
    magic, n_ops = struct.unpack_from("<2I", data, 0)
    if magic != CEH2_MAGIC:
        return False
    pos = 8
    for _ in range(n_ops):
        if pos + 8 > len(data):
            return False
        tag, op_len = struct.unpack_from("<2I", data, pos)
        pos += 8
        if tag in HYBRID_TAGS:
            return True
        if pos + op_len > len(data):
            return False
        pos += op_len
    return False


ceh2_has_hybrid_hints = ceh2_has_art_cut


def _run_one_shard(
    entry: dict[str, object],
    sweeper: str,
    cec_cli: str,
    cec_hyb_cli: str | None,
    work_mb: int | None,
    extra_sweeper_args: list[str],
) -> tuple[object, int, str]:
    idx = entry["index"]
    prob = pathlib.Path(str(entry["path"]))
    hints = prob.with_suffix(".ceh2")
    sw_cmd = [*shlex.split(sweeper), str(prob), str(hints), *extra_sweeper_args]
    sw_res = subprocess.run(sw_cmd, capture_output=True, text=True, check=False)
    if sw_res.returncode != 0:
        return idx, 0, f"sweeper failed rc={sw_res.returncode}: {sw_res.stderr.strip()}"
    use_cli = cec_hyb_cli if (cec_hyb_cli and ceh2_has_art_cut(hints)) else cec_cli
    cli_cmd = [*shlex.split(use_cli), str(prob), str(hints)]
    if work_mb is not None:
        cli_cmd.extend(["--work-mb", str(work_mb)])
    cli_res = subprocess.run(cli_cmd, capture_output=True, text=True, check=False)
    return idx, cli_res.returncode, (cli_res.stderr.strip() or cli_res.stdout.strip())


def write_report(
    report_path: pathlib.Path,
    manifest: list[dict[str, object]],
    results: dict[object, tuple[int, str]],
    overall_rc: int,
) -> None:
    verdict_map = {
        20: "EQUIVALENT",
        10: "COUNTEREXAMPLE",
        0: "UNKNOWN",
    }
    overall_verdict = verdict_map.get(overall_rc, "UNKNOWN")
    shard_reports = []
    for entry in manifest:
        idx = entry["index"]
        if idx in results:
            rc, info = results[idx]
            verdict = verdict_map.get(rc, "UNKNOWN" if rc == 0 else f"ERROR({rc})")
        else:
            rc = -1
            verdict = "SKIPPED"
            info = "skipped due to earlier counterexample"
        shard_reports.append({
            "index": idx,
            "verdict": verdict,
            "rc": rc,
            "out_start": entry.get("out_start"),
            "out_end": entry.get("out_end"),
            "out_indices": entry.get("out_indices"),
            "n_out": entry.get("n_out"),
            "info": info,
        })
    report_data = {
        "verdict": overall_verdict,
        "rc": overall_rc,
        "total_shards": len(manifest),
        "shards": shard_reports,
    }
    report_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.write_text(json.dumps(report_data, indent=2) + "\n", encoding="utf-8")


def cmd_split(args: argparse.Namespace) -> int:
    manifest = create_shards(
        args.problem,
        args.out_dir,
        args.shards,
        args.shard_size,
        args.prefix,
        args.trim_coi,
        groups=args.groups,
    )
    print(f"wrote {len(manifest)} shard(s) into {args.out_dir}")
    return 0


def cmd_run(args: argparse.Namespace) -> int:
    if args.hybrid and not args.cec_hyb_cli:
        print("cec_shard.py: --hybrid requires --cec-hyb-cli <path>", file=sys.stderr)
        return 2
    hyb_cli = args.cec_hyb_cli if (args.hybrid or args.cec_hyb_cli) else None
    cleanup_dir = None
    if args.work_dir is not None:
        work_dir = args.work_dir
    else:
        cleanup_dir = tempfile.mkdtemp(prefix="cec-shards-")
        work_dir = pathlib.Path(cleanup_dir)
    try:
        manifest = create_shards(
            args.problem,
            work_dir,
            args.shards,
            args.shard_size,
            "shard",
            args.trim_coi,
            groups=args.groups,
        )
        jobs = args.jobs or min(len(manifest), os.cpu_count() or 4)
        extra = ["--mode", args.sweep_mode] if args.sweep_mode else []
        if args.art_cut:
            extra.append("--art-cut")
        results: dict[object, tuple[int, str]] = {}
        cex_found = False
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            futs = {
                pool.submit(
                    _run_one_shard, entry, args.sweeper, args.cec_cli, hyb_cli, args.work_mb, extra
                ): entry
                for entry in manifest
            }
            for fut in as_completed(futs):
                idx, rc, info = fut.result()
                results[idx] = (rc, info)
                if rc == 10:
                    cex_found = True
                    entry = futs[fut]
                    print(
                        f"s COUNTEREXAMPLE (shard {idx}, "
                        f"outs [{entry['out_start']}..{entry['out_end']}))",
                        flush=True,
                    )
                    if info:
                        print(f"c shard {idx}: {info}", file=sys.stderr)
                    if not args.keep_going:
                        for f in futs:
                            f.cancel()
                        break

        # Neighbor merge fallback if enabled and no groups supplied
        if args.retry_merge_unknown and args.groups is None and not (cex_found and not args.keep_going):
            unknown_indices = [
                int(entry["index"])
                for entry in manifest
                if entry["index"] in results and results[entry["index"]][0] not in (10, 20)
            ]
            if unknown_indices:
                n_pi, gates, outs = read_cec2(args.problem)
                merged_cache: dict[tuple[int, int], tuple[int, str]] = {}
                for idx in unknown_indices:
                    if results[idx][0] in (10, 20):
                        continue
                    candidates: list[int] = []
                    if idx + 1 < len(manifest):
                        candidates.append(idx + 1)
                    if idx - 1 >= 0:
                        candidates.append(idx - 1)

                    for adj in candidates:
                        pair_key = (min(idx, adj), max(idx, adj))
                        if pair_key in merged_cache:
                            m_rc, m_info = merged_cache[pair_key]
                        else:
                            idx_entry = manifest[pair_key[0]]
                            adj_entry = manifest[pair_key[1]]
                            idx_outs = idx_entry.get("out_indices") or list(
                                range(int(idx_entry["out_start"]), int(idx_entry["out_end"]))  # type: ignore[arg-type]
                            )
                            adj_outs = adj_entry.get("out_indices") or list(
                                range(int(adj_entry["out_start"]), int(adj_entry["out_end"]))  # type: ignore[arg-type]
                            )
                            merged_out_indices = sorted(set(idx_outs + adj_outs))  # type: ignore[operator]
                            sub_outs = [outs[k] for k in merged_out_indices]
                            if args.trim_coi:
                                sub_gates, sub_outs = trim_coi_shard(n_pi, gates, sub_outs)
                            else:
                                sub_gates = gates
                            sp = work_dir / f"merged_{pair_key[0]:04d}_{pair_key[1]:04d}.cec2"
                            write_cec2(sp, n_pi, sub_gates, sub_outs)
                            lo = min(merged_out_indices)
                            hi = max(merged_out_indices) + 1
                            merged_entry = {
                                "index": f"{pair_key[0]}+{pair_key[1]}",
                                "path": str(sp),
                                "out_start": lo,
                                "out_end": hi,
                                "out_indices": merged_out_indices,
                                "n_out": len(merged_out_indices),
                            }
                            _, m_rc, m_info = _run_one_shard(
                                merged_entry,
                                args.sweeper,
                                args.cec_cli,
                                hyb_cli,
                                args.work_mb,
                                extra,
                            )
                            merged_cache[pair_key] = (m_rc, m_info)

                        if m_rc == 20:
                            results[idx] = (20, f"verified via merge with shard {adj}")
                            if adj in results and results[adj][0] not in (10, 20):
                                results[adj] = (20, f"verified via merge with shard {idx}")
                            break
                        elif m_rc == 10:
                            results[idx] = (10, m_info)
                            cex_found = True
                            print(
                                f"s COUNTEREXAMPLE (merged shard {pair_key[0]}+{pair_key[1]}, "
                                f"outs [{min(merged_out_indices)}..{max(merged_out_indices) + 1}))",
                                flush=True,
                            )
                            if not args.keep_going:
                                break
                    if not args.keep_going and cex_found:
                        break

        # Determine overall verdict
        if any(rc == 10 for rc, _ in results.values()):
            overall_rc = 10
        elif len(results) == len(manifest) and all(rc == 20 for rc, _ in results.values()):
            overall_rc = 20
        else:
            overall_rc = 0

        if args.report is not None:
            write_report(args.report, manifest, results, overall_rc)

        if overall_rc == 20:
            print(f"s EQUIVALENT ({len(manifest)} shards verified)")
            return 20
        elif overall_rc == 10:
            return 10
        else:
            bad = [(i, rc, info) for i, (rc, info) in sorted(results.items(), key=lambda x: str(x[0])) if rc != 20]
            for i, rc, info in bad[:5]:
                print(f"c shard {i}: rc={rc} {info}", file=sys.stderr)
            print("s UNKNOWN")
            return 0
    finally:
        if cleanup_dir is not None and not args.keep_shards:
            shutil.rmtree(cleanup_dir, ignore_errors=True)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Shard multi-output CEC2 miters.")
    sub = ap.add_subparsers(dest="cmd", required=True)

    sp = sub.add_parser("split", help="Split a CEC2 file into shard CEC2 files")
    sp.add_argument("problem", type=pathlib.Path)
    sp.add_argument("-o", "--out-dir", type=pathlib.Path, required=True)
    sp.add_argument("--shards", type=int, default=None)
    sp.add_argument("--shard-size", type=int, default=None)
    sp.add_argument("--prefix", default="shard")
    sp.add_argument("--trim-coi", action="store_true")
    sp.add_argument("--groups", default=None,
                    help="JSON list of output-index groups (or file path)")
    sp.set_defaults(func=cmd_split)

    rn = sub.add_parser("run", help="Split and verify a CEC2 miter across parallel shards")
    rn.add_argument("problem", type=pathlib.Path)
    rn.add_argument("--cec-cli", required=True)
    rn.add_argument("--sweeper", required=True)
    rn.add_argument("--shards", type=int, default=None)
    rn.add_argument("--shard-size", type=int, default=None)
    rn.add_argument("-j", "--jobs", type=int, default=None)
    rn.add_argument("--work-mb", type=int, default=None)
    rn.add_argument("--work-dir", type=pathlib.Path, default=None)
    rn.add_argument("--trim-coi", action="store_true")
    rn.add_argument("--keep-shards", action="store_true")
    rn.add_argument("--sweep-mode", default=None)
    rn.add_argument("--hybrid", action="store_true",
                    help="Dispatch shards containing hybrid hint tags to --cec-hyb-cli")
    rn.add_argument("--cec-hyb-cli", default=None,
                    help="Path to hybrid cec_hyb_cli binary for hybrid hint shards")
    rn.add_argument("--art-cut", action="store_true",
                    help="Pass --art-cut to the sweeper")
    rn.add_argument("--groups", default=None,
                    help="JSON list of output-index groups (or file path)")
    rn.add_argument("--retry-merge-unknown", action="store_true",
                    help="Retry UNKNOWN shards by merging with adjacent shards (when --groups is not set)")
    rn.add_argument("--keep-going", action="store_true",
                    help="Run all shards to completion even if counterexamples are found")
    rn.add_argument("--report", type=pathlib.Path, default=None,
                    help="Path to write per-shard JSON verdict report")
    rn.set_defaults(func=cmd_run)

    args = ap.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
