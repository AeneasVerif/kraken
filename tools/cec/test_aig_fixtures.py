#!/usr/bin/env python3
"""Shared AIG / AIGER / CEC2 / CEH2 circuit builders and binary codec helpers for `tools/cec` tests."""
from __future__ import annotations

import pathlib
import struct
from typing import Iterable, Sequence

CEC2_MAGIC = 0x32434543
CEH2_MAGIC = 0x32484543


class Aig:
    """Minimal combinational AIG builder with optional constant folding and structural hashing."""

    def __init__(self, n_pi: int, *, simplify: bool = True, strash: bool = False) -> None:
        self.n_pi = n_pi
        self.simplify = simplify
        self.strash = strash
        self.gates: list[tuple[int, int]] = []
        self._ht: dict[tuple[int, int], int] = {}

    def pi(self, i: int) -> int:
        return 2 * (i + 1)

    def mk_and(self, a: int, b: int) -> int:
        if self.simplify:
            if a == 0 or b == 0 or a == (b ^ 1):
                return 0
            if a == 1 or a == b:
                return b
            if b == 1:
                return a
        key = (a, b) if (not self.strash or a <= b) else (b, a)
        if self.strash and key in self._ht:
            return self._ht[key]
        nid = self.n_pi + 1 + len(self.gates)
        self.gates.append(key)
        lit = nid * 2
        if self.strash:
            self._ht[key] = lit
        return lit

    def mk_or(self, a: int, b: int) -> int:
        return self.mk_and(a ^ 1, b ^ 1) ^ 1

    def mk_xor(self, a: int, b: int, alt: bool = False) -> int:
        if alt:
            return self.mk_and(self.mk_or(a, b), self.mk_and(a, b) ^ 1)
        return self.mk_and(self.mk_and(a, b) ^ 1, self.mk_and(a ^ 1, b ^ 1) ^ 1)

    def mk_ha(self, a: int, b: int) -> tuple[int, int]:
        return self.mk_xor(a, b), self.mk_and(a, b)

    def mk_fa(self, a: int, b: int, c: int) -> tuple[int, int]:
        p = self.mk_xor(a, b)
        return self.mk_xor(p, c), self.mk_or(self.mk_and(a, b), self.mk_and(p, c))

    def mk_mux(self, sel: int, t: int, f: int) -> int:
        return self.mk_or(self.mk_and(sel, t), self.mk_and(sel ^ 1, f))

    def mk_mux_xor(self, sel: int, t: int, f: int) -> int:
        return self.mk_xor(f, self.mk_and(sel, self.mk_xor(t, f)))

    def xor_tree(self, lits: Sequence[int], *, alt: bool = False, rev: bool = False) -> int:
        cur = lits[-1] if rev else lits[0]
        seq = list(reversed(lits[:-1])) if rev else lits[1:]
        for lit in seq:
            cur = self.mk_xor(lit if rev else cur, cur if rev else lit, alt=alt)
        return cur


def add_ripple(g: Aig, xs: Sequence[int], ys: Sequence[int], c: int = 0, *, include_carry: bool = False) -> list[int]:
    sums: list[int] = []
    for x, y in zip(xs, ys):
        s, c = g.mk_fa(x, y, c)
        sums.append(s)
    return [*sums, c] if include_carry else sums


def add_cla(
    g: Aig, xs: Sequence[int], ys: Sequence[int], c: int = 0, *,
    bug: str = "", alt_xor: bool = False, include_carry: bool = False,
) -> list[int]:
    sums: list[int] = []
    w = len(xs)
    for off in range(0, w, 4):
        blk = min(4, w - off)
        ps = [g.mk_or(xs[off + j], ys[off + j]) for j in range(blk)]
        gs = [g.mk_and(xs[off + j], ys[off + j]) for j in range(blk)]
        cs = [c]
        for j in range(blk):
            term, cur_g = c, gs[j]
            for k in range(j, -1, -1):
                term = g.mk_and(ps[k], term)
            for m in range(j):
                acc = gs[m]
                for k in range(j, m, -1):
                    acc = g.mk_and(ps[k], acc)
                cur_g = g.mk_or(cur_g, acc)
            bad = bug == "carry" and off + blk == w and j == blk - 1
            cs.append(cur_g if bad else g.mk_or(cur_g, term))
        for j in range(blk):
            sums.append(g.mk_xor(g.mk_xor(xs[off + j], ys[off + j], alt_xor), cs[j], alt_xor))
        c = cs[blk]
    if bug == "rare":
        cond = 1
        for k in range(w):
            px = xs[k] ^ (((0x5A3C >> (k % 16)) & 1) ^ 1)
            py = ys[k] ^ (((0x3C5A >> (k % 16)) & 1) ^ 1)
            cond = g.mk_and(cond, g.mk_and(px, py))
        sums[-1] = g.mk_xor(sums[-1], cond)
    return [*sums, c] if include_carry else sums


def mul_array(g: Aig, xs: Sequence[int], ys: Sequence[int], out_w: int | None = None, *, bug: bool = False, bug_bit: int = -1) -> list[int]:
    w = len(xs)
    eff_w = (2 * w) if out_w is None else out_w
    acc = [0] * eff_w
    for i in range(w):
        c = 0
        for j in range(w):
            if i + j >= eff_w:
                break
            pp = 0 if (bug and i == w - 1 and j == w - 1) else g.mk_and(xs[i], ys[j])
            if bug_bit >= 0 and i == w - 1 and j == bug_bit:
                pp ^= 1
            acc[i + j], c = g.mk_fa(acc[i + j], pp, c)
        if i + w < eff_w:
            acc[i + w] = c
    return acc


def csa_reduce_2row(g: Aig, cols: list[list[int]], out_w: int) -> tuple[list[int], list[int]]:
    """Wallace 3:2 / 2:2 CSA reduction down to two partial-product rows of width `out_w`."""
    while any(len(c) > 2 for c in cols):
        nxt: list[list[int]] = [[] for _ in range(out_w)]
        for k in range(out_w):
            col, idx = cols[k], 0
            while idx + 3 <= len(col):
                s, c = g.mk_fa(col[idx], col[idx + 1], col[idx + 2])
                nxt[k].append(s)
                if k + 1 < out_w:
                    nxt[k + 1].append(c)
                idx += 3
            while idx + 2 <= len(col):
                s, c = g.mk_ha(col[idx], col[idx + 1])
                nxt[k].append(s)
                if k + 1 < out_w:
                    nxt[k + 1].append(c)
                idx += 2
            while idx < len(col):
                nxt[k].append(col[idx])
                idx += 1
        cols = nxt
    return (
        [cols[k][0] if len(cols[k]) >= 1 else 0 for k in range(out_w)],
        [cols[k][1] if len(cols[k]) >= 2 else 0 for k in range(out_w)],
    )


def booth_r4_cols(g: Aig, xs: Sequence[int], ys: Sequence[int], out_w: int, *, bug: bool = False) -> list[list[int]]:
    """Generate unsigned radix-4 Booth partial-product bit columns."""
    n = len(xs)
    cols: list[list[int]] = [[] for _ in range(out_w)]
    ext_y = [0, *ys, 0, 0]
    for k in range(0, n + 1, 2):
        ym, y0, yp = ext_y[k], ext_y[k + 1], ext_y[k + 2]
        neg = yp
        one = g.mk_xor(y0, ym)
        two = 0 if (bug and k == 2) else g.mk_or(g.mk_and(yp, g.mk_and(y0 ^ 1, ym ^ 1)), g.mk_and(yp ^ 1, g.mk_and(y0, ym)))
        for i in range(n + 1):
            if k + i >= out_w:
                break
            xi, xm = (xs[i] if i < n else 0), (xs[i - 1] if i > 0 else 0)
            cols[k + i].append(g.mk_xor(g.mk_or(g.mk_and(one, xi), g.mk_and(two, xm)), neg))
        if k < out_w:
            cols[k].append(neg)
        for j in range(k + n + 1, out_w):
            cols[j].append(neg)
    return cols


def mul_wallace(g: Aig, xs: Sequence[int], ys: Sequence[int], out_w: int) -> list[int]:
    cols: list[list[int]] = [[] for _ in range(out_w)]
    for i, x in enumerate(xs):
        for j, y in enumerate(ys):
            if i + j < out_w:
                cols[i + j].append(g.mk_and(x, y))
    return add_cla(g, *csa_reduce_2row(g, cols, out_w))


def mul_booth_r4(g: Aig, xs: Sequence[int], ys: Sequence[int], out_w: int, *, bug: bool = False) -> list[int]:
    return add_cla(g, *csa_reduce_2row(g, booth_r4_cols(g, xs, ys, out_w, bug=bug), out_w))


def prune_aig_coi(
    n_pi: int, gates: Sequence[tuple[int, int]], out_pairs: Sequence[tuple[int, int]]
) -> tuple[list[tuple[int, int]], list[tuple[int, int]]]:
    """Reachability-prune dead AIG gates not in the cone of `out_pairs`."""
    used: set[int] = set()
    stk = [l >> 1 for ol, or_ in out_pairs for l in (ol, or_) if l >= 2]
    while stk:
        nd = stk.pop()
        if nd <= n_pi or nd in used:
            continue
        used.add(nd)
        l0, l1 = gates[nd - (n_pi + 1)]
        stk.extend((l0 >> 1, l1 >> 1))
    remap = {i: i for i in range(n_pi + 1)}
    cgates: list[tuple[int, int]] = []
    for nd in sorted(used):
        l0, l1 = gates[nd - (n_pi + 1)]
        remap[nd] = n_pi + 1 + len(cgates)
        cgates.append(((remap[l0 >> 1] << 1) | (l0 & 1), (remap[l1 >> 1] << 1) | (l1 & 1)))
    return cgates, [((remap[a >> 1] << 1) | (a & 1), (remap[b >> 1] << 1) | (b & 1)) for a, b in out_pairs]


def enc_uleb(v: int) -> bytes:
    out = bytearray()
    while True:
        b = v & 0x7F
        v >>= 7
        if not v:
            out.append(b)
            return bytes(out)
        out.append(b | 0x80)


def write_aag(
    path: pathlib.Path, n_pi: int, outs: Sequence[int], ands: Sequence[tuple[int, int]], *,
    latches: Sequence[tuple[int, int]] = (), syms: Sequence[str] | None = None, comment: str | None = "pair-test",
) -> None:
    lines = [f"aag {n_pi + len(latches) + len(ands)} {n_pi} {len(latches)} {len(outs)} {len(ands)}"]
    lines.extend(str(2 * (1 + i)) for i in range(n_pi))
    for idx, (nxt, rst) in enumerate(latches):
        v = 2 * (1 + n_pi + idx)
        lines.append(f"{v} {nxt}" if rst == 0 else f"{v} {nxt} {rst}")
    lines.extend(str(o) for o in outs)
    for idx, (r0, r1) in enumerate(ands):
        lines.append(f"{2 * (1 + n_pi + len(latches) + idx)} {r0} {r1}")
    if syms:
        lines.extend(syms)
        if comment:
            lines.extend(("c", comment))
    path.write_text("\n".join(lines) + "\n", encoding="ascii")


def write_aig(
    path: pathlib.Path, n_pi: int, outs: Sequence[int], ands: Sequence[tuple[int, int]], *,
    latches: Sequence[tuple[int, int]] = (), syms: Sequence[str] | None = None, comment: str | None = "pair-test",
    bad: Sequence[int] = (), constr: Sequence[int] = (), just: Sequence[Sequence[int]] = (),
    explicit_latch_reset: bool = False,
) -> None:
    M = n_pi + len(latches) + len(ands)
    hdr = f"aig {M} {n_pi} {len(latches)} {len(outs)} {len(ands)}"
    if bad or constr or just:
        hdr += f" {len(bad)} {len(constr)} {len(just)} 0"
    lines = [hdr + "\n"]
    for nxt, rst in latches:
        lines.append(f"{nxt} {rst}\n" if (explicit_latch_reset or rst != 0) else f"{nxt}\n")
    lines.extend(f"{o}\n" for o in outs)
    lines.extend(f"{b}\n" for b in bad)
    lines.extend(f"{c}\n" for c in constr)
    lines.extend(f"{len(j)}\n" for j in just)
    lines.extend(f"{jl}\n" for j in just for jl in j)
    blob = bytearray("".join(lines).encode("ascii"))
    for idx, (r0, r1) in enumerate(ands):
        lhs = 2 * (1 + n_pi + len(latches) + idx)
        hi, lo = (r0, r1) if r0 >= r1 else (r1, r0)
        assert lhs > hi >= lo
        blob.extend(enc_uleb(lhs - hi))
        blob.extend(enc_uleb(hi - lo))
    if syms:
        tail = "".join(f"{s}\n" for s in syms) + (f"c\n{comment}\n" if comment else "")
        blob.extend(tail.encode("ascii"))
    path.write_bytes(bytes(blob))


def read_cec2(path: pathlib.Path) -> tuple[int, list[tuple[int, int]], list[tuple[int, int]]]:
    b = path.read_bytes()
    magic, ver, n_pi, n_gates, n_out = struct.unpack_from("<5I", b, 0)
    assert magic == CEC2_MAGIC and ver == 2, f"bad cec2 header: {hex(magic)} v{ver}"
    words = struct.unpack_from(f"<{2 * (n_gates + n_out)}I", b, 20)
    gates = [(words[2 * i], words[2 * i + 1]) for i in range(n_gates)]
    off = 2 * n_gates
    outs = [(words[off + 2 * i], words[off + 2 * i + 1]) for i in range(n_out)]
    return n_pi, gates, outs


def parse_ceh2(data: bytes) -> list[tuple[int, tuple[int, ...]]]:
    magic, n_ops = struct.unpack_from("<2I", data, 0)
    assert magic == CEH2_MAGIC, f"bad ceh2 magic {hex(magic)}"
    pos, recs = 8, []
    for _ in range(n_ops):
        tag, plen = struct.unpack_from("<2I", data, pos)
        pos += 8
        recs.append((tag, struct.unpack_from(f"<{plen // 4}I", data, pos)))
        pos += plen
    assert pos == len(data), "trailing bytes in ceh2"
    return recs


def enc_ceh2(recs: Iterable[tuple[int, Sequence[int] | bytes | bytearray]]) -> bytes:
    rec_list = list(recs)
    body = bytearray()
    for tag, payload in rec_list:
        raw = payload if isinstance(payload, (bytes, bytearray)) else struct.pack(f"<{len(payload)}I", *payload)
        body.extend(struct.pack("<2I", tag, len(raw)))
        body.extend(raw)
    return struct.pack("<2I", CEH2_MAGIC, len(rec_list)) + bytes(body)


def write_cex_hints(path: pathlib.Path, pi_bits: Sequence[int]) -> None:
    n_words = max(1, (len(pi_bits) + 31) // 32)
    words = [0] * n_words
    for idx, bit in enumerate(pi_bits):
        if bit:
            words[idx // 32] |= 1 << (idx % 32)
    path.write_bytes(enc_ceh2([(5, [n_words, *words])]))


def create_mock_miter(
    path: pathlib.Path, write_cec2_fn, n_pi: int = 4, n_out: int = 6
) -> tuple[int, list[tuple[int, int]], list[tuple[int, int]]]:
    """Create a deterministic synthetic CEC2 miter with non-trivial gate logic."""
    gates = [
        (2, 4), (6, 8), ((n_pi + 1) << 1, (n_pi + 2) << 1),
        (2, 7), (4, 9), ((n_pi + 4) << 1, (n_pi + 5) << 1),
    ]
    all_lits = [(n_pi + 1 + i) << 1 for i in range(6)]
    outs = [(all_lits[i % len(all_lits)], all_lits[i % len(all_lits)]) for i in range(n_out)]
    write_cec2_fn(path, n_pi, gates, outs)
    return n_pi, gates, outs


def eval_cec2(
    n_pi: int, gates: Sequence[tuple[int, int]], outs: Sequence[tuple[int, int]], inputs: Sequence[int]
) -> list[int]:
    """Evaluate a CEC2 circuit on boolean PI assignments and return per-output XOR values."""
    vals = [0] * (n_pi + 1 + len(gates))
    for i, b in enumerate(inputs):
        vals[1 + i] = 1 if b else 0
    for idx, (l0, l1) in enumerate(gates):
        vals[n_pi + 1 + idx] = ((vals[l0 >> 1] ^ (l0 & 1)) & (vals[l1 >> 1] ^ (l1 & 1))) & 1
    return [((vals[ol >> 1] ^ (ol & 1)) ^ (vals[or_ >> 1] ^ (or_ & 1))) & 1 for ol, or_ in outs]
