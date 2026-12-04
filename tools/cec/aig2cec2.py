#!/usr/bin/env python3
"""Convert combinational binary/ASCII AIGER 1.0/1.9 (B/J/F skipped, C rejected) to CEC2.

Supports:
  1. Two combinational AIGER circuits compared pointwise:
       aig2cec2.py --aig0 left.aig --aig1 right.aig -o miter.cec2
  2. A single combinational AIGER miter (each output compared against 0):
       aig2cec2.py --miter miter.aig -o miter.cec2
"""

from __future__ import annotations

import argparse
import pathlib
import struct
import sys

CEC2_MAGIC = 0x32434543
CEC2_VER = 2
CEC_MAX_NODES = 0x04000000
CEC_MAX_OUT = 65536


def _read_uleb128(data: bytes, pos: int) -> tuple[int, int]:
    val = 0
    shift = 0
    while True:
        if pos >= len(data):
            raise ValueError("unexpected EOF while decoding binary AIGER gate")
        b = data[pos]
        pos += 1
        val |= (b & 0x7F) << shift
        if (b & 0x80) == 0:
            return val, pos
        shift += 7


def _hdr19_counts(hdr: list[str], path: pathlib.Path) -> tuple[int, int, int, int]:
    """Return AIGER 1.9 (B, C, J, F); omitted trailing fields default to 0."""
    if len(hdr) > 10:
        raise ValueError(f"{path}: AIGER header has {len(hdr) - 1} fields (max 9)")
    nb, nc, nj, nf = (int(x) for x in (hdr[6:10] + ["0"] * 4)[:4])
    if nb < 0 or nc < 0 or nj < 0 or nf < 0:
        raise ValueError(
            f"{path}: negative AIGER 1.9 property count (B={nb}, C={nc}, J={nj}, F={nf})"
        )
    if nc != 0:
        # Policy (matches verified cec_check_aiger19_pair): constraints are not modelled.
        raise ValueError(f"{path}: AIGER invariant constraints (C={nc}) are not supported")
    return nb, nc, nj, nf


def _prop_lines(sizes: list[int], nb: int, nc: int, nf: int) -> int:
    """Lines occupied by B, C, J (sizes + literals) and F sections."""
    return nb + nc + len(sizes) + sum(sizes) + nf


def read_aiger(path: pathlib.Path) -> tuple[int, list[int], dict[int, tuple[int, int]], list[int]]:
    """Parse combinational ASCII (.aag) or binary (.aig) AIGER file.

    Returns (n_in, pi_vars, gates_by_var, out_lits) where pi_vars are AIGER
    variable indices (lit >> 1) and gates_by_var maps gate var -> (rhs0, rhs1).
    """
    data = path.read_bytes()
    try:
        nl = data.index(b"\n")
    except ValueError as exc:
        raise ValueError(f"{path}: missing newline in AIGER header") from exc
    hdr = data[:nl].decode("ascii").split()
    if len(hdr) < 6:
        raise ValueError(f"{path}: malformed AIGER header")
    kind = hdr[0]
    if kind not in ("aag", "aig"):
        raise ValueError(f"{path}: unsupported AIGER magic '{kind}'")
    n_in, n_lat, n_out, n_and = int(hdr[2]), int(hdr[3]), int(hdr[4]), int(hdr[5])
    if n_lat != 0:
        raise ValueError(f"{path}: expected combinational AIGER (L=0), got L={n_lat}")
    if n_out <= 0:
        raise ValueError(f"{path}: expected at least 1 output, got O={n_out}")
    nb, nc, nj, nf = _hdr19_counts(hdr, path)

    if kind == "aag":
        lines = data[nl + 1 :].decode("ascii").splitlines()
        base = n_in + n_out + nb + nc
        if len(lines) < base + nj:
            raise ValueError(f"{path}: truncated .aag property sections")
        sizes: list[int] = []
        for j in range(nj):
            toks = lines[base + j].split()
            if not toks:
                raise ValueError(f"{path}: empty .aag justice size line at {base + j}")
            sz = int(toks[0])
            if sz < 0:
                raise ValueError(f"{path}: negative .aag justice size {sz}")
            sizes.append(sz)
        gate0 = n_in + n_out + _prop_lines(sizes, nb, nc, nf)
        if len(lines) < gate0 + n_and:
            raise ValueError(f"{path}: truncated .aag body ({len(lines)} < {gate0 + n_and} lines)")
        pis = [int(lines[i].split()[0]) // 2 for i in range(n_in)]
        outs = [int(lines[n_in + i].split()[0]) for i in range(n_out)]
        raw_gates: dict[int, tuple[int, int]] = {}
        for i in range(n_and):
            toks = lines[gate0 + i].split()
            lhs, r0, r1 = int(toks[0]), int(toks[1]), int(toks[2])
            raw_gates[lhs // 2] = (r0, r1)
        return n_in, pis, raw_gates, outs

    pos = nl + 1

    def _next_line(p: int) -> tuple[str, int]:
        try:
            e = data.index(b"\n", p)
        except ValueError as exc:
            raise ValueError(f"{path}: truncated .aig literal/property section") from exc
        return data[p:e].decode("ascii"), e + 1

    outs = []
    for _ in range(n_out):
        s, pos = _next_line(pos)
        outs.append(int(s.strip()))
    # Skip AIGER 1.9 B, C sections, read J sizes, skip J literals and F section.
    for _ in range(nb + nc):
        _, pos = _next_line(pos)
    sizes = []
    for _ in range(nj):
        s, pos = _next_line(pos)
        sz = int(s.strip())
        if sz < 0:
            raise ValueError(f"{path}: negative .aig justice size {sz}")
        sizes.append(sz)
    for _ in range(sum(sizes) + nf):
        _, pos = _next_line(pos)

    raw_gates = {}
    for k in range(n_and):
        lhs = 2 * (n_in + 1 + k)
        d0, pos = _read_uleb128(data, pos)
        d1, pos = _read_uleb128(data, pos)
        r0 = lhs - d0
        r1 = r0 - d1
        if r0 < 0 or r1 < 0 or r0 >= lhs or r1 > r0:
            raise ValueError(f"{path}: invalid binary delta gate at lhs={lhs}")
        raw_gates[lhs // 2] = (r0, r1)
    return n_in, list(range(1, n_in + 1)), raw_gates, outs


def _copy_cone(
    n_pi: int,
    pis: list[int],
    raw_gates: dict[int, tuple[int, int]],
    outs: list[int],
    gates: list[tuple[int, int]],
) -> list[int]:
    vmap: dict[int, int] = {0: 0}
    for idx, pv in enumerate(pis):
        vmap[pv] = idx + 1

    for o in outs:
        stk = [o >> 1]
        while stk:
            cur = stk[-1]
            if cur in vmap:
                stk.pop()
                continue
            if cur not in raw_gates:
                raise ValueError(f"dangling AIGER node reference {cur}")
            l0, l1 = raw_gates[cur]
            v0, v1 = l0 >> 1, l1 >> 1
            if v0 not in vmap or v1 not in vmap:
                if v0 not in vmap:
                    stk.append(v0)
                if v1 not in vmap and v1 != v0:
                    stk.append(v1)
            else:
                stk.pop()
                nid = n_pi + 1 + len(gates)
                gates.append((
                    (vmap[v0] << 1) | (l0 & 1),
                    (vmap[v1] << 1) | (l1 & 1),
                ))
                vmap[cur] = nid

    return [(vmap[o >> 1] << 1) | (o & 1) for o in outs]


def build_cec2_from_pair(
    p0: pathlib.Path, p1: pathlib.Path
) -> tuple[int, list[tuple[int, int]], list[tuple[int, int]]]:
    n0, pis0, g0, outs0 = read_aiger(p0)
    n1, pis1, g1, outs1 = read_aiger(p1)
    if n0 != n1:
        raise ValueError(f"PI count mismatch: {p0} has {n0}, {p1} has {n1}")
    if len(outs0) != len(outs1):
        raise ValueError(f"output count mismatch: {p0} has {len(outs0)}, {p1} has {len(outs1)}")
    gates: list[tuple[int, int]] = []
    m0 = _copy_cone(n0, pis0, g0, outs0, gates)
    m1 = _copy_cone(n0, pis1, g1, outs1, gates)
    return n0, gates, list(zip(m0, m1))


def build_cec2_from_miter(
    p: pathlib.Path, invert_outs: bool = False
) -> tuple[int, list[tuple[int, int]], list[tuple[int, int]]]:
    n_pi, pis, g, outs = read_aiger(p)
    gates: list[tuple[int, int]] = []
    mo = _copy_cone(n_pi, pis, g, outs, gates)
    ref_lit = 1 if invert_outs else 0
    return n_pi, gates, [(o, ref_lit) for o in mo]


def encode_cec2(
    n_pi: int, gates: list[tuple[int, int]], outs: list[tuple[int, int]]
) -> bytes:
    orig_len = n_pi + 1 + len(gates)
    if orig_len >= CEC_MAX_NODES:
        raise ValueError(f"node count {orig_len} >= CEC2 limit {CEC_MAX_NODES}")
    if not (1 <= len(outs) <= CEC_MAX_OUT):
        raise ValueError(f"output count {len(outs)} outside [1, {CEC_MAX_OUT}]")
    words = [CEC2_MAGIC, CEC2_VER, n_pi, len(gates), len(outs)]
    for l0, l1 in gates:
        words.append(l0)
        words.append(l1)
    for ol, or_ in outs:
        words.append(ol)
        words.append(or_)
    return struct.pack(f"<{len(words)}I", *words)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Convert combinational AIGER (.aig/.aag) pair or miter to CEC2."
    )
    ap.add_argument("--aig0", type=pathlib.Path, help="First circuit (.aig/.aag)")
    ap.add_argument("--aig1", type=pathlib.Path, help="Second circuit (.aig/.aag)")
    ap.add_argument("--miter", type=pathlib.Path, help="Single miter circuit (.aig/.aag)")
    ap.add_argument("--invert-outs", action="store_true",
                    help="Compare single-miter outputs against constant 1 instead of 0")
    ap.add_argument("-o", "--out", type=pathlib.Path, required=True,
                    help="Output .cec2 problem path")
    args = ap.parse_args(argv)

    if args.miter is not None:
        if args.aig0 is not None or args.aig1 is not None:
            ap.error("--miter cannot be combined with --aig0/--aig1")
        n_pi, gates, outs = build_cec2_from_miter(args.miter, invert_outs=args.invert_outs)
    elif args.aig0 is not None and args.aig1 is not None:
        n_pi, gates, outs = build_cec2_from_pair(args.aig0, args.aig1)
    else:
        ap.error("provide either (--aig0 and --aig1) or --miter")

    blob = encode_cec2(n_pi, gates, outs)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_bytes(blob)
    print(
        f"wrote {args.out}: n_pi={n_pi} n_gates={len(gates)} "
        f"n_out={len(outs)} bytes={len(blob)}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
