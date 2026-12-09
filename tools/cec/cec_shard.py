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
import time

CEC2_MAGIC = 0x32434543
CEH2_MAGIC = 0x32484543
OP_EQUIV_ART_CUT = 3
OP_RE_STRASH = 7
OP_EQUIV_ART_CUT_AUX = 8
HYBRID_TAGS = {OP_EQUIV_ART_CUT, OP_RE_STRASH, OP_EQUIV_ART_CUT_AUX}
CEC2_VER = 2
CEC_MAX_NODES = 0x04000000
CEC_MAX_OUT = 1048576
DEFAULT_SHARD_TIMEOUT_SEC = 600.0

try:
    import aig_rmap_gen as _rmap_mod
except ImportError:
    _tools_dir = str(pathlib.Path(__file__).resolve().parent)
    if _tools_dir not in sys.path:
        sys.path.insert(0, _tools_dir)
    import aig_rmap_gen as _rmap_mod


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
    balance: bool = False,
) -> list[list[int]]:
    non_empty = [list(grp) for grp in groups if grp]
    if not non_empty:
        return []
    if shard_size is not None:
        if shard_size <= 0:
            raise ValueError("--shard-size must be positive")
        limit = shard_size
    elif shards is not None:
        if shards <= 0:
            raise ValueError("--shards must be positive")
        if balance:
            k = min(shards, len(non_empty))
            bins: list[list[int]] = [[] for _ in range(k)]
            loads = [0] * k
            for grp in sorted(non_empty, key=lambda g: (-len(g), min(g))):
                best = min(range(k), key=lambda bi: loads[bi])
                bins[best].extend(grp)
                loads[best] += len(grp)
            for b in bins:
                b.sort()
            return [b for b in bins if b]
        limit = max(1, (n_out + shards - 1) // shards)
    else:
        k = min(n_out, os.cpu_count() or 4)
        if balance:
            return pack_groups(non_empty, None, k, n_out, balance=True)
        limit = max(1, (n_out + k - 1) // k)

    packed: list[list[int]] = []
    cur: list[int] = []
    for grp in non_empty:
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


def _pi_sig_masks(n_pi: int) -> list[int]:
    if n_pi <= 256:
        return [1 << i for i in range(n_pi)]
    masks = [0] * n_pi
    for i in range(n_pi):
        b0 = ((i * 0x9E3779B1) & 0xFFFFFFFF) >> 24
        b1 = (((i ^ 0x55555555) * 0x85EBCA77) & 0xFFFFFFFF) >> 24
        if b1 == b0:
            b1 = (b0 + 1) & 255
        masks[i] = (1 << b0) | (1 << b1)
    return masks


def _strip_global_ctrl_bits(raw_sigs: list[int]) -> list[int]:
    """Drop ubiquitous control-bit signatures only when doing so reveals separate cones."""
    n_out = len(raw_sigs)
    if n_out < 4:
        return raw_sigs
    union_all = 0
    for s in raw_sigs:
        union_all |= s
    if union_all == 0:
        return raw_sigs

    freq: dict[int, int] = {}
    tmp = union_all
    while tmp:
        lsb = tmp & -tmp
        b = lsb.bit_length() - 1
        tmp ^= lsb
        freq[b] = 0
    thresh = max(3, (n_out * 3) // 5)
    for s in raw_sigs:
        tmp = s
        while tmp:
            lsb = tmp & -tmp
            b = lsb.bit_length() - 1
            tmp ^= lsb
            freq[b] += 1

    global_mask = 0
    for b, cnt in freq.items():
        if cnt > thresh:
            global_mask |= 1 << b
    if global_mask == 0:
        return raw_sigs

    stripped = [s & ~global_mask for s in raw_sigs]
    non_empty = [st for st in stripped if st != 0]
    if len(non_empty) * 2 < n_out:
        return raw_sigs
    # Verify stripping produces multiple non-overlapping or weakly coupled components.
    sample = list(dict.fromkeys(non_empty))[:128]
    if len(sample) < 2:
        return raw_sigs
    first = sample[0]
    has_disjoint = any((s & first) == 0 for s in sample[1:])
    if not has_disjoint:
        return raw_sigs
    return [st if st != 0 else raw for st, raw in zip(stripped, raw_sigs)]


def auto_cluster_outputs(
    n_pi: int,
    gates: list[tuple[int, int]],
    outs: list[tuple[int, int]],
) -> list[list[int]]:
    """Cluster miter outputs by shared COI support in O(n_gates + n_out) time.

    Keeps outputs from the same multiplier/arithmetic word cone together even when
    interleaved or sharing global control/mux signals.
    """
    n_out = len(outs)
    if n_out <= 1:
        return [[0]] if n_out == 1 else []

    orig_len = n_pi + 1 + len(gates)
    sigs = [0] * orig_len
    pi_masks = _pi_sig_masks(n_pi)
    for i, m in enumerate(pi_masks):
        sigs[i + 1] = m
    off = n_pi + 1
    for g_idx, (l0, l1) in enumerate(gates):
        sigs[off + g_idx] = sigs[l0 >> 1] | sigs[l1 >> 1]

    raw_outs = [sigs[ol >> 1] | sigs[or_ >> 1] for ol, or_ in outs]
    core_outs = _strip_global_ctrl_bits(raw_outs)

    exact_buckets: dict[int, list[int]] = {}
    for idx, s in enumerate(core_outs):
        exact_buckets.setdefault(s, []).append(idx)

    zero_group = exact_buckets.pop(0, [])
    items = sorted(
        exact_buckets.items(),
        key=lambda kv: (-kv[0].bit_count(), min(kv[1])),
    )

    clusters: list[list[int]] = []  # [sig, members]
    if len(items) <= 2048:
        bit_to_cids: dict[int, list[int]] = {}
        for bsig, indices in items:
            bpop = bsig.bit_count()
            cand_counts: dict[int, int] = {}
            tmp = bsig
            while tmp:
                lsb = tmp & -tmp
                b = lsb.bit_length() - 1
                tmp ^= lsb
                for cid in bit_to_cids.get(b, ()):
                    cand_counts[cid] = cand_counts.get(cid, 0) + 1

            best_cid = -1
            best_score = -1
            for cid, shared in cand_counts.items():
                csig = clusters[cid][0]
                if (bsig & csig) == bsig:
                    score = 1_000_000 + csig.bit_count()
                elif shared >= 2 and shared * 2 >= min(bpop, csig.bit_count()):
                    score = shared
                else:
                    continue
                if score > best_score:
                    best_score = score
                    best_cid = cid

            if best_cid >= 0:
                old_sig = clusters[best_cid][0]
                new_sig = old_sig | bsig
                clusters[best_cid][1].extend(indices)
                if new_sig != old_sig:
                    diff = new_sig ^ old_sig
                    clusters[best_cid][0] = new_sig
                    tmp_d = diff
                    while tmp_d:
                        lsb = tmp_d & -tmp_d
                        b = lsb.bit_length() - 1
                        tmp_d ^= lsb
                        bit_to_cids.setdefault(b, []).append(best_cid)
            else:
                cid = len(clusters)
                clusters.append([bsig, list(indices)])
                tmp_b = bsig
                while tmp_b:
                    lsb = tmp_b & -tmp_b
                    b = lsb.bit_length() - 1
                    tmp_b ^= lsb
                    bit_to_cids.setdefault(b, []).append(cid)
        result = [sorted(c[1]) for c in clusters]
    else:
        result = [sorted(indices) for _, indices in items]

    if zero_group:
        result.append(sorted(zero_group))
    result.sort(key=lambda g: g[0])
    return result


def _parse_aiger_full(path: pathlib.Path) -> dict[str, object]:
    """Parse combinational or sequential AIGER 1.0/1.9 (.aig or .aag) including resets."""
    data = path.read_bytes()
    nl = data.find(b"\n")
    if nl < 0:
        raise ValueError(f"{path}: missing newline in AIGER header")
    fmt, M, I, L, O, A, B, C, J, F = _rmap_mod._parse_header_line(data[:nl])
    if O <= 0:
        raise ValueError(f"{path}: expected at least 1 output, got O={O}")

    pos = nl + 1

    def next_line() -> bytes:
        nonlocal pos
        e = data.find(b"\n", pos)
        if e < 0:
            raise ValueError(f"{path}: truncated AIGER text section")
        ln = data[pos:e]
        pos = e + 1
        return ln

    def decode_reset(toks: list[int], latch_var: int) -> int | None:
        if len(toks) < 2:
            return 0
        r = toks[1]
        if r in (0, 1):
            return r
        if r == 2 * latch_var:
            return None
        raise ValueError(f"{path}: invalid latch reset value {r} for latch var {latch_var}")

    if fmt == "aig":
        pi_vars = list(range(1, I + 1))
        latch_vars = list(range(I + 1, I + L + 1))
        latches: list[tuple[int, int | None]] = []
        for idx in range(L):
            toks = [int(t) for t in next_line().decode("ascii").split()]
            if not toks:
                raise ValueError(f"{path}: empty binary AIGER latch line")
            latches.append((toks[0], decode_reset(toks, latch_vars[idx])))
        outs = [int(next_line().decode("ascii").strip()) for _ in range(O)]
        for _ in range(B + C):
            next_line()
        j_sizes = []
        for _ in range(J):
            sz = int(next_line().decode("ascii").strip())
            if sz < 0:
                raise ValueError(f"{path}: negative justice size {sz}")
            j_sizes.append(sz)
        for _ in range(sum(j_sizes) + F):
            next_line()

        def read_uleb() -> int:
            nonlocal pos
            val = 0
            shift = 0
            while True:
                if pos >= len(data):
                    raise ValueError(f"{path}: unexpected EOF in AIGER delta gate")
                b = data[pos]
                pos += 1
                val |= (b & 0x7F) << shift
                if (b & 0x80) == 0:
                    return val
                shift += 7
                if shift > 63:
                    raise ValueError(f"{path}: ULEB128 overflow in AIGER gate")

        gates: dict[int, tuple[int, int]] = {}
        for k in range(A):
            lhs = 2 * (I + L + 1 + k)
            d0 = read_uleb()
            d1 = read_uleb()
            r0 = lhs - d0
            r1 = r0 - d1
            if r0 < 0 or r1 < 0 or r0 >= lhs or r1 > r0:
                raise ValueError(f"{path}: invalid binary delta gate at lhs={lhs}")
            gates[lhs // 2] = (r0, r1)
        return {
            "I": I, "L": L, "O": O, "pi_vars": pi_vars,
            "latch_vars": latch_vars, "latches": latches,
            "outs": outs, "gates": gates, "raw": data,
        }

    # ASCII .aag
    pi_vars = []
    for _ in range(I):
        tok = int(next_line().decode("ascii").split()[0])
        if tok < 2 or (tok & 1):
            raise ValueError(f"{path}: invalid .aag PI literal {tok}")
        pi_vars.append(tok // 2)
    latch_vars = []
    latches = []
    for _ in range(L):
        toks = [int(t) for t in next_line().decode("ascii").split()]
        if len(toks) < 2 or toks[0] < 2 or (toks[0] & 1):
            raise ValueError(f"{path}: malformed .aag latch line {toks!r}")
        lvar = toks[0] // 2
        latch_vars.append(lvar)
        latches.append((toks[1], decode_reset(toks[1:], lvar)))
    outs = [int(next_line().decode("ascii").split()[0]) for _ in range(O)]
    for _ in range(B + C):
        next_line()
    j_sizes = []
    for _ in range(J):
        sz = int(next_line().decode("ascii").split()[0])
        if sz < 0:
            raise ValueError(f"{path}: negative .aag justice size {sz}")
        j_sizes.append(sz)
    for _ in range(sum(j_sizes) + F):
        next_line()
    gates = {}
    for _ in range(A):
        toks = [int(t) for t in next_line().decode("ascii").split()]
        if len(toks) != 3 or toks[0] < 2 or (toks[0] & 1):
            raise ValueError(f"{path}: malformed .aag gate line {toks!r}")
        gates[toks[0] // 2] = (toks[1], toks[2])
    return {
        "I": I, "L": L, "O": O, "pi_vars": pi_vars,
        "latch_vars": latch_vars, "latches": latches,
        "outs": outs, "gates": gates, "raw": data,
    }


def build_aiger_pair_cec2(
    aig0_path: pathlib.Path,
    aig1_path: pathlib.Path,
    rmap_path: pathlib.Path | None = None,
    match_mode: str = "auto",
    allow_free_impl: bool = False,
    pi_consts: list[str] | None = None,
    const_latches: list[str] | None = None,
    free_latches: list[str] | None = None,
) -> tuple[int, list[tuple[int, int]], list[tuple[int, int]], bytes]:
    """Build exact sequential/combinational step-miter (n_pi, gates, outs, rmap_bytes) for two AIGER files."""
    g0 = _parse_aiger_full(aig0_path)
    g1 = _parse_aiger_full(aig1_path)
    I0, L0, O0 = int(g0["I"]), int(g0["L"]), int(g0["O"])  # type: ignore[arg-type]
    I1, L1, O1 = int(g1["I"]), int(g1["L"]), int(g1["O"])  # type: ignore[arg-type]
    if I0 != I1:
        raise ValueError(f"PI count mismatch: gold.I={I0} vs impl.I={I1}")
    if O0 != O1:
        raise ValueError(f"PO count mismatch: gold.O={O0} vs impl.O={O1}")

    if rmap_path is not None:
        rmap_bytes = rmap_path.read_bytes()
    else:
        meta0 = _rmap_mod.parse_aiger_meta(g0["raw"])  # type: ignore[arg-type]
        meta1 = _rmap_mod.parse_aiger_meta(g1["raw"])  # type: ignore[arg-type]
        rmap_bytes = _rmap_mod.build_rmap(
            gold=meta0,
            impl=meta1,
            match_mode=match_mode,
            allow_free_impl=allow_free_impl,
            pi_consts=pi_consts,
            const_latches=const_latches,
            free_latches=free_latches,
        )

    if len(rmap_bytes) < 16:
        raise ValueError("truncated RMAP1 payload")
    magic, ver, rm_l1, n_pi_const = struct.unpack_from("<4I", rmap_bytes, 0)
    if magic != _rmap_mod.MAGIC_RMAP1 or ver != _rmap_mod.RMAP_VERSION or rm_l1 != L1:
        raise ValueError("invalid RMAP1 header or L1 mismatch")
    expect_len = 16 + 4 * L1 + 8 * n_pi_const
    if len(rmap_bytes) != expect_len:
        raise ValueError(f"RMAP1 size mismatch ({len(rmap_bytes)} != {expect_len})")

    latch_map = list(struct.unpack_from(f"<{L1}I", rmap_bytes, 16)) if L1 else []
    pi_const_map: dict[int, int] = {}
    off_c = 16 + 4 * L1
    for k in range(n_pi_const):
        p_idx, p_val = struct.unpack_from("<2I", rmap_bytes, off_c + 8 * k)
        if p_idx >= I0 or p_val not in (0, 1):
            raise ValueError(f"invalid RMAP1 PI const ({p_idx}, {p_val})")
        pi_const_map[p_idx] = p_val

    latches0: list[tuple[int, int | None]] = g0["latches"]  # type: ignore[assignment]
    latches1: list[tuple[int, int | None]] = g1["latches"]  # type: ignore[assignment]
    free_rank = 0
    for i, entry in enumerate(latch_map):
        _, r1 = latches1[i]
        if entry == _rmap_mod.FD_RMAP_FREE:
            free_rank += 1
        elif entry == _rmap_mod.FD_RMAP_CONST0:
            if r1 != 0:
                raise ValueError(f"latch {i} reset {r1} incompatible with FD_RMAP_CONST0")
        elif entry == _rmap_mod.FD_RMAP_CONST1:
            if r1 != 1:
                raise ValueError(f"latch {i} reset {r1} incompatible with FD_RMAP_CONST1")
        elif entry < 2 * L0:
            g_idx, inv = entry >> 1, entry & 1
            _, r0 = latches0[g_idx]
            if r0 is None or r1 is None or r0 != (r1 ^ inv):
                raise ValueError(
                    f"latch {i} reset mismatch against gold latch {g_idx} (inv={inv}): r0={r0}, r1={r1}"
                )
        else:
            raise ValueError(f"invalid RMAP1 latch code {entry:#x} for impl latch {i}")

    n_pi_m = I0 + L0 + free_rank
    miter_gates: list[tuple[int, int]] = []

    def emit_cone(
        var_to_lit: dict[int, int],
        raw_gates: dict[int, tuple[int, int]],
        roots: list[int],
    ) -> list[int]:
        for root_lit in roots:
            stk = [root_lit >> 1]
            while stk:
                nd = stk[-1]
                if nd in var_to_lit:
                    stk.pop()
                    continue
                if nd not in raw_gates:
                    raise ValueError(f"dangling AIGER variable {nd}")
                l0, l1 = raw_gates[nd]
                v0, v1 = l0 >> 1, l1 >> 1
                if v0 not in var_to_lit or v1 not in var_to_lit:
                    if v0 not in var_to_lit:
                        stk.append(v0)
                    if v1 not in var_to_lit and v1 != v0:
                        stk.append(v1)
                else:
                    stk.pop()
                    nid = n_pi_m + 1 + len(miter_gates)
                    rl0 = var_to_lit[v0] ^ (l0 & 1)
                    rl1 = var_to_lit[v1] ^ (l1 & 1)
                    miter_gates.append((rl0, rl1))
                    var_to_lit[nd] = nid << 1
        return [var_to_lit[r >> 1] ^ (r & 1) for r in roots]

    gold_vmap: dict[int, int] = {0: 0}
    for pi_idx, pv in enumerate(g0["pi_vars"]):  # type: ignore[arg-type]
        gold_vmap[pv] = pi_const_map[pi_idx] if pi_idx in pi_const_map else 2 * (1 + pi_idx)
    for l_idx, lv in enumerate(g0["latch_vars"]):  # type: ignore[arg-type]
        gold_vmap[lv] = 2 * (1 + I0 + l_idx)

    impl_vmap: dict[int, int] = {0: 0}
    for pi_idx, pv in enumerate(g1["pi_vars"]):  # type: ignore[arg-type]
        impl_vmap[pv] = pi_const_map[pi_idx] if pi_idx in pi_const_map else 2 * (1 + pi_idx)
    cur_free = 0
    for l_idx, lv in enumerate(g1["latch_vars"]):  # type: ignore[arg-type]
        entry = latch_map[l_idx]
        if entry == _rmap_mod.FD_RMAP_FREE:
            impl_vmap[lv] = 2 * (1 + I0 + L0 + cur_free)
            cur_free += 1
        elif entry == _rmap_mod.FD_RMAP_CONST0:
            impl_vmap[lv] = 0
        elif entry == _rmap_mod.FD_RMAP_CONST1:
            impl_vmap[lv] = 1
        else:
            impl_vmap[lv] = (2 * (1 + I0 + (entry >> 1))) ^ (entry & 1)

    gold_roots = list(g0["outs"]) + [nx for nx, _ in latches0]  # type: ignore[arg-type]
    gold_mapped = emit_cone(gold_vmap, g0["gates"], gold_roots)  # type: ignore[arg-type]
    gold_outs_m = gold_mapped[:O0]
    gold_next_m = gold_mapped[O0:]

    checked_impl_latches = [
        i for i, e in enumerate(latch_map) if e != _rmap_mod.FD_RMAP_FREE
    ]
    impl_roots = list(g1["outs"]) + [latches1[i][0] for i in checked_impl_latches]  # type: ignore[arg-type]
    impl_mapped = emit_cone(impl_vmap, g1["gates"], impl_roots)  # type: ignore[arg-type]
    impl_outs_m = impl_mapped[:O1]
    impl_next_m = impl_mapped[O1:]

    outs_m: list[tuple[int, int]] = list(zip(gold_outs_m, impl_outs_m))
    for k_pos, l_idx in enumerate(checked_impl_latches):
        entry = latch_map[l_idx]
        if entry == _rmap_mod.FD_RMAP_CONST0:
            g_nx = 0
        elif entry == _rmap_mod.FD_RMAP_CONST1:
            g_nx = 1
        else:
            g_nx = gold_next_m[entry >> 1] ^ (entry & 1)
        outs_m.append((g_nx, impl_next_m[k_pos]))

    if n_pi_m + 1 + len(miter_gates) >= CEC_MAX_NODES or not (1 <= len(outs_m) <= CEC_MAX_OUT):
        raise ValueError("AIGER step-miter dimensions exceed CEC2 limits")
    return n_pi_m, miter_gates, outs_m, rmap_bytes


def create_shards(
    prob_path: pathlib.Path,
    out_dir: pathlib.Path,
    shards: int | None,
    shard_size: int | None,
    prefix: str,
    trim_coi: bool,
    groups: str | pathlib.Path | list | None = None,
    auto_shards: bool = False,
) -> list[dict[str, object]]:
    n_pi, gates, outs = read_cec2(prob_path)
    if groups is not None:
        parsed = parse_groups(groups, len(outs))
        shard_index_lists = pack_groups(parsed, shard_size, shards, len(outs))
    elif auto_shards:
        clusters = auto_cluster_outputs(n_pi, gates, outs)
        shard_index_lists = pack_groups(
            clusters, shard_size, shards, len(outs), balance=(shard_size is None)
        )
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


def _normalize_shard_timeout(shard_timeout: float | None) -> float | None:
    if shard_timeout is None or shard_timeout <= 0:
        return None
    return float(shard_timeout)


def _run_stage_with_timeout(
    cmd: list[str],
    stage: str,
    shard_timeout: float | None,
    deadline: float | None,
) -> tuple[subprocess.CompletedProcess[str] | None, str]:
    rem: float | None = None
    if shard_timeout is not None:
        if deadline is not None:
            rem = deadline - time.monotonic()
            if rem <= 0:
                return None, f"{stage} timed out after {shard_timeout:g}s"
        else:
            rem = shard_timeout
    try:
        res = subprocess.run(
            cmd, capture_output=True, text=True, check=False, timeout=rem
        )
    except subprocess.TimeoutExpired:
        limit_desc = f"{shard_timeout:g}s" if shard_timeout is not None else "timeout"
        return None, f"{stage} timed out after {limit_desc}"
    return res, ""


def _run_one_shard(
    entry: dict[str, object],
    sweeper: str,
    cec_cli: str,
    cec_hyb_cli: str | None,
    work_mb: int | None,
    extra_sweeper_args: list[str],
    shard_timeout: float | None = DEFAULT_SHARD_TIMEOUT_SEC,
) -> tuple[object, int, str]:
    idx = entry["index"]
    prob = pathlib.Path(str(entry["path"]))
    hints = prob.with_suffix(".ceh2")
    eff_timeout = _normalize_shard_timeout(shard_timeout)
    deadline = (time.monotonic() + eff_timeout) if eff_timeout is not None else None
    sw_cmd = [*shlex.split(sweeper), str(prob), str(hints), *extra_sweeper_args]
    sw_res, sw_err = _run_stage_with_timeout(sw_cmd, "sweeper", eff_timeout, deadline)
    if sw_res is None:
        return idx, 0, sw_err
    if sw_res.returncode != 0:
        return idx, 0, f"sweeper failed rc={sw_res.returncode}: {sw_res.stderr.strip()}"
    use_cli = cec_hyb_cli if (cec_hyb_cli and ceh2_has_art_cut(hints)) else cec_cli
    cli_cmd = [*shlex.split(use_cli), str(prob), str(hints)]
    if work_mb is not None:
        cli_cmd.extend(["--work-mb", str(work_mb)])
    cli_res, cli_err = _run_stage_with_timeout(cli_cmd, "solver", eff_timeout, deadline)
    if cli_res is None:
        return idx, 0, cli_err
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


def _resolve_problem_path(args: argparse.Namespace, work_dir: pathlib.Path) -> tuple[pathlib.Path, pathlib.Path | None]:
    has_pair = (getattr(args, "aig0", None) is not None or getattr(args, "aig1", None) is not None)
    if has_pair:
        if args.aig0 is None or args.aig1 is None:
            raise ValueError("--aig0 and --aig1 must be specified together")
        if args.problem is not None:
            raise ValueError("cannot pass both a <problem.cec2> positional and --aig0/--aig1")
        n_pi_m, miter_gates, outs_m, rmap_bytes = build_aiger_pair_cec2(
            args.aig0,
            args.aig1,
            rmap_path=args.rmap,
            match_mode=args.match_mode,
            allow_free_impl=args.allow_free_impl,
            pi_consts=args.const,
            const_latches=args.const_latch,
            free_latches=args.free_latch,
        )
        work_dir.mkdir(parents=True, exist_ok=True)
        miter_path = work_dir / "aiger_step_miter.cec2"
        rmap_out = work_dir / "aiger_step_rmap.bin"
        write_cec2(miter_path, n_pi_m, miter_gates, outs_m)
        rmap_out.write_bytes(rmap_bytes)
        return miter_path, rmap_out
    if args.problem is None:
        raise ValueError("must provide either <problem.cec2> or --aig0 + --aig1")
    return args.problem, None


def cmd_split(args: argparse.Namespace) -> int:
    prob_path, _ = _resolve_problem_path(args, args.out_dir)
    target_shards = args.shards
    manifest = create_shards(
        prob_path,
        args.out_dir,
        target_shards,
        args.shard_size,
        args.prefix,
        args.trim_coi,
        groups=args.groups,
        auto_shards=args.auto_shards,
    )
    print(f"wrote {len(manifest)} shard(s) into {args.out_dir}")
    return 0


def _run_direct_aiger_pair(
    aig0: pathlib.Path,
    aig1: pathlib.Path,
    rmap_path: pathlib.Path,
    miter_path: pathlib.Path,
    sweeper: str,
    cec_pair_cli: str,
    work_mb: int | None,
    extra_sweeper_args: list[str],
    shard_timeout: float | None = DEFAULT_SHARD_TIMEOUT_SEC,
) -> tuple[int, str]:
    hints = miter_path.with_suffix(".ceh2")
    eff_timeout = _normalize_shard_timeout(shard_timeout)
    deadline = (time.monotonic() + eff_timeout) if eff_timeout is not None else None
    sw_cmd = [*shlex.split(sweeper), str(miter_path), str(hints), *extra_sweeper_args]
    sw_res, sw_err = _run_stage_with_timeout(sw_cmd, "sweeper", eff_timeout, deadline)
    if sw_res is None:
        return 0, sw_err
    if sw_res.returncode != 0:
        return 0, f"sweeper failed rc={sw_res.returncode}: {sw_res.stderr.strip()}"
    cli_cmd = [*shlex.split(cec_pair_cli), str(aig0), str(aig1), str(rmap_path), str(hints)]
    if work_mb is not None:
        cli_cmd.extend(["--work-mb", str(work_mb)])
    cli_res, cli_err = _run_stage_with_timeout(cli_cmd, "solver", eff_timeout, deadline)
    if cli_res is None:
        return 0, cli_err
    return cli_res.returncode, (cli_res.stderr.strip() or cli_res.stdout.strip())


def cmd_run(args: argparse.Namespace) -> int:
    has_pair = (args.aig0 is not None or args.aig1 is not None)
    if not args.cec_cli and not (has_pair and args.cec_pair_cli and args.shards == 1):
        print("cec_shard.py: --cec-cli <path> is required for sharded verification", file=sys.stderr)
        return 2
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
        prob_path, rmap_out = _resolve_problem_path(args, work_dir)
        extra = ["--mode", args.sweep_mode] if args.sweep_mode else []
        if args.art_cut:
            extra.append("--art-cut")

        if has_pair and args.cec_pair_cli and args.shards == 1 and not args.cec_cli:
            rc, info = _run_direct_aiger_pair(
                args.aig0, args.aig1, rmap_out, prob_path,  # type: ignore[arg-type]
                args.sweeper, args.cec_pair_cli, args.work_mb, extra,
                shard_timeout=args.shard_timeout,
            )
            if rc == 20:
                print("s EQUIVALENT (direct AIGER pair verified)")
                return 20
            if rc == 10:
                print("s COUNTEREXAMPLE (direct AIGER pair)", flush=True)
                return 10
            print(f"c direct pair: rc={rc} {info}", file=sys.stderr)
            print("s UNKNOWN")
            return 0

        eff_shards = args.shards
        if eff_shards is None and args.shard_size is None and args.auto_shards and args.jobs:
            eff_shards = args.jobs
        manifest = create_shards(
            prob_path,
            work_dir,
            eff_shards,
            args.shard_size,
            "shard",
            args.trim_coi,
            groups=args.groups,
            auto_shards=args.auto_shards,
        )
        jobs = args.jobs or min(len(manifest), os.cpu_count() or 4)
        results: dict[object, tuple[int, str]] = {}
        cex_found = False
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            futs = {
                pool.submit(
                    _run_one_shard,
                    entry,
                    args.sweeper,
                    args.cec_cli,
                    hyb_cli,
                    args.work_mb,
                    extra,
                    args.shard_timeout,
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

        # Neighbor merge fallback if enabled and no groups/auto-shards supplied
        if (
            args.retry_merge_unknown
            and args.groups is None
            and not args.auto_shards
            and not (cex_found and not args.keep_going)
        ):
            n_pi, gates, outs = read_cec2(prob_path)
            unknown_indices = [
                int(entry["index"])
                for entry in manifest
                if entry["index"] in results and results[entry["index"]][0] not in (10, 20)
            ]
            if unknown_indices:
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
                                args.shard_timeout,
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


def _add_pair_and_cluster_args(p: argparse.ArgumentParser) -> None:
    p.add_argument("--auto-shards", action="store_true",
                   help="Automatically cluster outputs by shared COI / arithmetic cones")
    p.add_argument("--aig0", type=pathlib.Path, default=None,
                   help="Gold combinational/sequential AIGER file (.aig or .aag)")
    p.add_argument("--aig1", type=pathlib.Path, default=None,
                   help="Impl combinational/sequential AIGER file (.aig or .aag)")
    p.add_argument("--rmap", type=pathlib.Path, default=None,
                   help="Optional prebuilt RMAP1 binary map for --aig0/--aig1")
    p.add_argument("--match-mode", choices=("auto", "name", "order"), default="auto",
                   help="Latch matching mode when generating RMAP1 for --aig0/--aig1")
    p.add_argument("--allow-free-impl", action="store_true",
                   help="Map unmatched impl latches to FD_RMAP_FREE")
    p.add_argument("--const", action="append", default=[], metavar="PI=0|1",
                   help="Constrain shared PI to 0 or 1")
    p.add_argument("--const-latch", action="append", default=[], metavar="LATCH=0|1",
                   help="Constrain impl latch as FD_RMAP_CONST0/1")
    p.add_argument("--free-latch", action="append", default=[], metavar="LATCH",
                   help="Mark impl latch as FD_RMAP_FREE")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Shard multi-output CEC2 and AIGER 1.9 miters.")
    sub = ap.add_subparsers(dest="cmd", required=True)

    sp = sub.add_parser("split", help="Split a CEC2 file or AIGER pair into shard CEC2 files")
    sp.add_argument("problem", type=pathlib.Path, nargs="?", default=None)
    sp.add_argument("-o", "--out-dir", type=pathlib.Path, required=True)
    sp.add_argument("--shards", type=int, default=None)
    sp.add_argument("--shard-size", type=int, default=None)
    sp.add_argument("--prefix", default="shard")
    sp.add_argument("--trim-coi", action="store_true")
    sp.add_argument("--groups", default=None,
                    help="JSON list of output-index groups (or file path)")
    _add_pair_and_cluster_args(sp)
    sp.set_defaults(func=cmd_split)

    rn = sub.add_parser("run", help="Split and verify a CEC2 or AIGER pair across parallel shards")
    rn.add_argument("problem", type=pathlib.Path, nargs="?", default=None)
    rn.add_argument("--cec-cli", default=None)
    rn.add_argument("--cec-pair-cli", default=None,
                    help="Optional cec_pair_cli path for direct unsharded AIGER pair verification (--shards 1)")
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
    rn.add_argument("--shard-timeout", type=float, default=DEFAULT_SHARD_TIMEOUT_SEC,
                    help=f"Per-shard subprocess timeout in seconds (0 disables; default: {DEFAULT_SHARD_TIMEOUT_SEC:g})")
    _add_pair_and_cluster_args(rn)
    rn.set_defaults(func=cmd_run)

    args = ap.parse_args(argv)
    if args.cmd == "run" and args.shard_timeout is not None and args.shard_timeout < 0:
        ap.error("--shard-timeout must be non-negative")
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
