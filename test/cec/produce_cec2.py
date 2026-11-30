#!/usr/bin/env python3
"""Untrusted CEC2/CEH2 producer for LeanQbe CEC v2 (Stage P0).

Reads an AIGER pair (.aig / .aag) or builds synthetic miters (ripple vs CLA
adders, Wallace vs array multipliers, BV identities, and buggy designs), runs
simulation-guided equivalence discovery + working-AIG strash matching
`cec_mk_and` + cone extraction, and emits `CEC2` (`prob`) and `CEH2` (`hints`).
"""

from __future__ import annotations

import argparse
import pathlib
import random
import struct
import sys

CEC2_MAGIC, CEC2_VER, CEH2_MAGIC = 0x32434543, 2, 0x32484543
OP_STRASH, OP_EQUIV_SAT, OP_OUTPUT_SAT, OP_CEX_PI = 1, 2, 4, 5


class Aig:
    """AIG over `n_pi` inputs; `strash=True` matches `cec_mk_and` exactly."""

    def __init__(self, n_pi: int, strash: bool = False) -> None:
        self.n_pi, self.strash = n_pi, strash
        self.gates: list[tuple[int, int]] = []
        self.ht: dict[tuple[int, int], int] = {}

    @property
    def n_len(self) -> int:
        return self.n_pi + 1 + len(self.gates)

    def pi(self, i: int) -> int: return 2 * (i + 1)

    def mk_and(self, a: int, b: int) -> int:
        if a == 0 or b == 0 or a == (b ^ 1): return 0
        if a == 1 or a == b: return b
        if b == 1: return a
        pair = (b, a) if (self.strash and a > b) else (a, b)
        if self.strash and pair in self.ht: return self.ht[pair] * 2
        nid = self.n_len
        self.gates.append(pair)
        if self.strash: self.ht[pair] = nid
        return nid * 2

    def mk_or(self, a: int, b: int) -> int: return self.mk_and(a ^ 1, b ^ 1) ^ 1

    def mk_xor(self, a: int, b: int, alt: bool = False) -> int:
        if alt: return self.mk_and(self.mk_or(a, b), self.mk_and(a, b) ^ 1)
        return self.mk_and(self.mk_and(a, b) ^ 1, self.mk_and(a ^ 1, b ^ 1) ^ 1)


def _add_ripple(g: Aig, xs: list[int], ys: list[int], c: int) -> list[int]:
    sums = []
    for x, y in zip(xs, ys):
        p = g.mk_xor(x, y)
        sums.append(g.mk_xor(p, c))
        c = g.mk_or(g.mk_and(x, y), g.mk_and(p, c))
    return sums + [c]


def _add_cla(g: Aig, xs: list[int], ys: list[int], c: int, bug: str = "") -> list[int]:
    sums, w = [], len(xs)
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
        sums.extend(g.mk_xor(g.mk_xor(xs[off + j], ys[off + j], True), cs[j], True) for j in range(blk))
        c = cs[blk]
    if bug == "rare":
        cond = 1
        for k in range(w):
            cond = g.mk_and(cond, g.mk_and(xs[k] ^ (((0x5A3C >> k) & 1) ^ 1), ys[k] ^ (((0x3C5A >> k) & 1) ^ 1)))
        sums[-1] = g.mk_xor(sums[-1], cond)
    return sums + [c]


def _mul_array(g: Aig, xs: list[int], ys: list[int], bug: bool = False) -> list[int]:
    w = len(xs)
    pp = [[g.mk_and(xs[i], ys[j]) for j in range(w)] for i in range(w)]
    if bug:
        pp[w - 1][w - 1] = 0
    acc = [0] * (2 * w)
    for i in range(w):
        c = 0
        for j in range(w):
            a0, s1 = acc[i + j], g.mk_xor(acc[i + j], pp[i][j])
            acc[i + j] = g.mk_xor(s1, c)
            c = g.mk_or(g.mk_and(a0, pp[i][j]), g.mk_and(c, s1))
        acc[i + w] = c
    return acc


def _mul_wallace(g: Aig, xs: list[int], ys: list[int]) -> list[int]:
    w = len(xs)
    cols: list[list[int]] = [[] for _ in range(2 * w)]
    for i in range(w):
        for j in range(w):
            cols[i + j].append(g.mk_and(xs[i], ys[j]))
    while any(len(col) > 2 for col in cols):
        nxt: list[list[int]] = [[] for _ in range(2 * w)]
        for k, col in enumerate(cols):
            idx = 0
            while idx + 3 <= len(col):
                x, y, z = col[idx], col[idx + 1], col[idx + 2]
                xy = g.mk_xor(x, y, True)
                nxt[k].append(g.mk_xor(xy, z, True))
                if k + 1 < 2 * w:
                    nxt[k + 1].append(g.mk_or(g.mk_and(x, y), g.mk_and(z, xy)))
                idx += 3
            nxt[k].extend(col[idx:])
        cols = nxt
    return _add_ripple(g, [c[0] if c else 0 for c in cols], [c[1] if len(c) > 1 else 0 for c in cols], 0)[: 2 * w]


def build_synthetic(name: str, w: int) -> tuple[int, list[tuple[int, int]], list[tuple[int, int]]]:
    nv = 3 if name in ("bv_add_assoc", "bv_dist_xor") else 2
    g = Aig(nv * w + (1 if "adder" in name else 0))
    vecs = [[g.pi(v * w + i) for i in range(w)] for v in range(nv)]
    if name in ("adder_eq", "adder_bug", "adder_rare_bug"):
        bug = "carry" if name == "adder_bug" else ("rare" if name == "adder_rare_bug" else "")
        outs = zip(_add_ripple(g, vecs[0], vecs[1], g.pi(2 * w)), _add_cla(g, vecs[0], vecs[1], g.pi(2 * w), bug))
    elif name in ("mul_eq", "mul_bug"):
        outs = zip(_mul_wallace(g, vecs[0], vecs[1]), _mul_array(g, vecs[0], vecs[1], name == "mul_bug"))
    elif name == "bv_add_assoc":
        o0 = _add_ripple(g, _add_ripple(g, vecs[0], vecs[1], 0)[:w], vecs[2], 0)[:w]
        o1 = _add_cla(g, vecs[0], _add_cla(g, vecs[1], vecs[2], 0)[:w], 0)[:w]
        outs = zip(o0, o1)
    elif name == "bv_mul_comm":
        outs = zip(_mul_wallace(g, vecs[0], vecs[1]), _mul_array(g, vecs[1], vecs[0]))
    elif name == "bv_dist_xor":
        o0 = [g.mk_and(g.mk_xor(vecs[0][i], vecs[1][i]), vecs[2][i]) for i in range(w)]
        o1 = [g.mk_xor(g.mk_and(vecs[0][i], vecs[2][i]), g.mk_and(vecs[1][i], vecs[2][i]), True) for i in range(w)]
        outs = zip(o0, o1)
    else:
        raise ValueError(f"unknown circuit '{name}'")
    return g.n_pi, g.gates, list(outs)


def read_aiger(path: pathlib.Path) -> tuple[int, list[int], dict[int, tuple[int, int]], list[int]]:
    data = path.read_bytes()
    nl = data.index(b"\n")
    hdr = data[:nl].decode("ascii").split()
    kind, n_in, n_lat, n_out, n_and = hdr[0], int(hdr[2]), int(hdr[3]), int(hdr[4]), int(hdr[5])
    if kind not in ("aag", "aig") or n_lat != 0 or n_out == 0:
        raise ValueError(f"{path}: expected combinational aag/aig with O>0")
    if kind == "aag":
        lns = data[nl + 1 :].decode("ascii").splitlines()
        pis = [int(lns[i].split()[0]) // 2 for i in range(n_in)]
        outs = [int(lns[n_in + i].split()[0]) for i in range(n_out)]
        raw_g = {int(ln.split()[0]) // 2: tuple(map(int, ln.split()[1:3])) for ln in lns[n_in + n_out : n_in + n_out + n_and]}
        return n_in, pis, raw_g, outs  # type: ignore[return-value]
    pos, outs, raw_g = nl + 1, [], {}
    for _ in range(n_out):
        end = data.index(b"\n", pos)
        outs.append(int(data[pos:end].decode("ascii").strip()))
        pos = end + 1
    for k in range(n_and):
        lhs, ds = 2 * (n_in + 1 + k), []
        for _ in range(2):
            x, sh = 0, 0
            while True:
                b = data[pos]; pos += 1; x |= (b & 0x7F) << sh
                if not (b & 0x80):
                    break
                sh += 7
            ds.append(x)
        raw_g[lhs // 2] = (lhs - ds[0], lhs - ds[0] - ds[1])
    return n_in, list(range(1, n_in + 1)), raw_g, outs


def merge_aiger_pair(p0: pathlib.Path, p1: pathlib.Path) -> tuple[int, list[tuple[int, int]], list[tuple[int, int]]]:
    n0, pis0, g0, outs0 = read_aiger(p0)
    n1, pis1, g1, outs1 = read_aiger(p1)
    if n0 != n1 or len(outs0) != len(outs1):
        raise ValueError("AIGER pair PI/PO count mismatch")
    gates: list[tuple[int, int]] = []

    def copy_ckt(pis: list[int], raw_g: dict[int, tuple[int, int]], outs: list[int]) -> list[int]:
        vmap = {0: 0, **{pv: i + 1 for i, pv in enumerate(pis)}}
        for o in outs:
            stk = [o >> 1]
            while stk:
                cur = stk[-1]
                if cur in vmap:
                    stk.pop(); continue
                l0, l1 = raw_g[cur]
                if (l0 >> 1) not in vmap or (l1 >> 1) not in vmap:
                    stk.extend(l >> 1 for l in (l0, l1) if (l >> 1) not in vmap)
                else:
                    stk.pop(); nid = n0 + 1 + len(gates)
                    gates.append(((vmap[l0 >> 1] << 1) | (l0 & 1), (vmap[l1 >> 1] << 1) | (l1 & 1)))
                    vmap[cur] = nid
        return [(vmap[o >> 1] << 1) | (o & 1) for o in outs]

    return n0, gates, list(zip(copy_ckt(pis0, g0, outs0), copy_ckt(pis1, g1, outs1)))


def extract_cone(waig: Aig, roots: list[int], stop_shared: bool = False) -> list[int]:
    def dfs(start: list[int], blocked: set[int]) -> set[int]:
        vis, stk = set(), [r >> 1 for r in start if (r >> 1) > waig.n_pi]
        while stk:
            nd = stk.pop()
            if nd > waig.n_pi and nd not in vis and nd not in blocked:
                vis.add(nd)
                l0, l1 = waig.gates[nd - (waig.n_pi + 1)]
                stk.extend((l0 >> 1, l1 >> 1))
        return vis

    shared = (dfs([roots[0]], set()) & dfs([roots[1]], set())) if stop_shared and len(roots) == 2 else set()
    return sorted(dfs(roots, shared))


def dpll_refute(waig: Aig, cone: list[int], lhs: int, rhs: int, budget: int = 500) -> tuple[str, dict[int, int] | None]:
    if lhs == rhs:
        return "UNSAT", None
    if lhs == (rhs ^ 1):
        return "SAT", {}
    vmap: dict[int, int] = {}
    mlit = lambda l: (vmap.setdefault(l >> 1, len(vmap)) << 1) | (l & 1)
    for nd in cone:
        mlit(nd << 1)
    clauses: list[tuple[int, ...]] = []
    for nd in cone:
        l0, l1 = waig.gates[nd - (waig.n_pi + 1)]
        vo, va, vb = vmap[nd] << 1, mlit(l0), mlit(l1)
        clauses.extend(((vo ^ 1, va), (vo ^ 1, vb), (vo, va ^ 1, vb ^ 1)))
    tl = mlit(lhs)
    clauses.append((tl ^ (rhs & 1),)) if rhs <= 1 else clauses.extend(((tl, mlit(rhs)), (tl ^ 1, mlit(rhs) ^ 1)))
    nv = len(vmap)
    val, trail, units, occ = [-1] * nv, [], [], [[] for _ in range(2 * nv)]
    for c in clauses:
        units.append(c[0]) if len(c) == 1 else [occ[x].append(c) for x in c]
    lval = lambda lit: -1 if val[lit >> 1] < 0 else (val[lit >> 1] ^ (lit & 1))

    def prop(q: list[int]) -> bool:
        for lit in q:
            if (lv := lval(lit)) == 0: return False
            if lv == -1:
                val[lit >> 1] = (lit & 1) ^ 1; trail.append(lit >> 1)
                for c in occ[lit ^ 1]:
                    un = -1
                    for x in c:
                        if (xv := lval(x)) == 1 or (xv == -1 and un != -1): un = -2; break
                        if xv == -1: un = x
                    if un == -1: return False
                    if un >= 0: q.append(un)
        return True

    if not prop(units): return "UNSAT", None
    order, steps = list(range(len(cone) - 1, -1, -1)) + list(range(len(cone), nv)), [0]

    def search() -> str:
        steps[0] += 1
        if steps[0] > budget: return "UNKNOWN"
        if (pick := next((v for v in order if val[v] < 0), -1)) < 0: return "SAT"
        for pol in (0, 1):
            mark = len(trail)
            if prop([(pick << 1) | pol]) and (res := search()) != "UNSAT": return res
            while len(trail) > mark: val[trail.pop()] = -1
        return "UNSAT"

    res = search()
    return ("SAT", {nd: val[v] for nd, v in vmap.items() if nd <= waig.n_pi and val[v] >= 0}) if res == "SAT" else (res, None)


def sim_aig(n_pi: int, gates: list[tuple[int, int]], pis: list[int], mask: int) -> list[int]:
    vals = [0] + pis + [0] * len(gates)
    for i, (l0, l1) in enumerate(gates):
        vals[n_pi + 1 + i] = (vals[l0 >> 1] ^ (mask if l0 & 1 else 0)) & (vals[l1 >> 1] ^ (mask if l1 & 1 else 0))
    return vals


def encode_u32(ws: list[int]) -> bytes:
    return struct.pack(f"<{len(ws)}I", *ws)


def encode_ceh2(ops: list[tuple[int, list[int]]]) -> bytes:
    return encode_u32([CEH2_MAGIC, len(ops), *[x for tag, pl in ops for x in (tag, 4 * len(pl), *pl)]])


def produce(
    n_pi: int, gates: list[tuple[int, int]], outs: list[tuple[int, int]],
    mode: str = "fraig", seed: int = 0x5EED2026, flags1: bool = False,
) -> tuple[bytes, bytes, str]:
    prob = encode_u32([CEC2_MAGIC, CEC2_VER, n_pi, len(gates), len(outs), *[x for p in (*gates, *outs) for x in p]])
    if mode == "empty":
        return prob, b"", "empty"
    w = (1 << n_pi) if n_pi <= 10 else 1024
    mask, rng = (1 << w) - 1, random.Random(seed)
    base = [0, (1 << n_pi) - 1] + [1 << k for k in range(n_pi)] + [((1 << n_pi) - 1) ^ (1 << k) for k in range(n_pi)]
    pis = ([sum(1 << m for m in range(w) if (m >> k) & 1) for k in range(n_pi)] if n_pi <= 10 else
           [sum(1 << m for m in range(min(w, len(base))) if (base[m] >> k) & 1)
            | sum((1 << m) for m in range(len(base), w) if rng.getrandbits(1)) for k in range(n_pi)])
    sims = sim_aig(n_pi, gates, pis, mask)
    for ol, or_ in outs:
        if (diff := (sims[ol >> 1] ^ (mask if ol & 1 else 0)) ^ (sims[or_ >> 1] ^ (mask if or_ & 1 else 0))):
            pat, ws = (diff & -diff).bit_length() - 1, [0] * max(1, (n_pi + 31) // 32)
            for k in range(n_pi):
                if (sims[1 + k] >> pat) & 1:
                    ws[k >> 5] |= 1 << (k & 31)
            return prob, encode_ceh2([(OP_CEX_PI, [len(ws), *ws])]), "cex_sim"

    orig_len, waig = n_pi + 1 + len(gates), Aig(n_pi, strash=True)
    subst = [0] + [2 * i for i in range(1, n_pi + 1)] + [0] * len(gates)
    sig_map = {0: 0, **{sims[i] ^ mask if sims[i] & 1 else sims[i]: (2 * i) ^ (sims[i] & 1) for i in range(1, n_pi + 1)}}
    orig_ref = {0: 0, **{2 * i: 2 * i for i in range(1, n_pi + 1)}}
    ops: list[tuple[int, list[int]]] = []
    cur = n_pi + 1
    for g in range(n_pi + 1, orig_len):
        l0, l1 = gates[g - (n_pi + 1)]
        t_w = waig.mk_and(subst[l0 >> 1] ^ (l0 & 1), subst[l1 >> 1] ^ (l1 & 1))
        subst[g] = t_w
        sg = sims[g]
        key = sg ^ mask if (sg & 1) else sg
        r_w = None if (br := sig_map.get(key)) is None else (br ^ (sg & 1))
        merged = False
        if mode == "fraig" and r_w is not None and r_w != t_w:
            cone = extract_cone(waig, [t_w, r_w], stop_shared=True)
            st, _ = dpll_refute(waig, cone, t_w, r_w, budget=400)
            if st == "SAT":
                cone = extract_cone(waig, [t_w, r_w], stop_shared=False)
                st, _ = dpll_refute(waig, cone, t_w, r_w, budget=400)
            if st == "UNSAT":
                if cur < g + 1:
                    ops.append((OP_STRASH, [g + 1])); cur = g + 1
                bo = orig_ref.get(r_w ^ (r_w & 1))
                use_f1 = flags1 and bo is not None and (subst[bo >> 1] ^ (r_w & 1)) == r_w
                ref_arg = (bo ^ (r_w & 1)) if use_f1 and bo is not None else r_w
                ops.append((OP_EQUIV_SAT, [g, ref_arg, 1 if use_f1 else 0, len(cone), *cone]))
                subst[g], merged = r_w, True
        if not merged:
            sig_map.setdefault(key, t_w ^ (sg & 1))
            orig_ref.setdefault(t_w, 2 * g)

    if cur < orig_len:
        ops.append((OP_STRASH, [orig_len]))
    acc = 0
    for ol, or_ in outs:
        acc = waig.mk_or(acc, waig.mk_xor(subst[ol >> 1] ^ (ol & 1), subst[or_ >> 1] ^ (or_ & 1)))
    if acc == 0:
        return prob, encode_ceh2(ops + [(OP_OUTPUT_SAT, [0])]), "equiv_strash"
    out_cone = extract_cone(waig, [acc], stop_shared=False)
    st, model = dpll_refute(waig, out_cone, acc, 0, budget=500)
    if st == "SAT" and model is not None:
        ws = [0] * max(1, (n_pi + 31) // 32)
        for nd, v in model.items():
            if 1 <= nd <= n_pi and v:
                ws[(nd - 1) >> 5] |= 1 << ((nd - 1) & 31)
        ev = sim_aig(n_pi, gates, [(ws[k >> 5] >> (k & 31)) & 1 for k in range(n_pi)], 1)
        if any((ev[ol >> 1] ^ (ol & 1)) != (ev[or_ >> 1] ^ (or_ & 1)) for ol, or_ in outs):
            return prob, encode_ceh2([(OP_CEX_PI, [len(ws), *ws])]), "cex_sat"
    return prob, encode_ceh2(ops + [(OP_OUTPUT_SAT, [len(out_cone), *out_cone])]), "equiv_sat"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Produce CEC2 problem & CEH2 hints buffers.")
    ap.add_argument("--aig0", type=pathlib.Path); ap.add_argument("--aig1", type=pathlib.Path)
    ap.add_argument("--circuit", default="adder_eq"); ap.add_argument("--width", type=int, default=8)
    ap.add_argument("--mode", choices=("fraig", "mono", "empty"), default="fraig")
    ap.add_argument("--seed", type=int, default=0x5EED2026); ap.add_argument("--flags1", action="store_true")
    ap.add_argument("--prob-out", type=pathlib.Path, required=True); ap.add_argument("--hints-out", type=pathlib.Path, required=True)
    args = ap.parse_args(argv)
    if (args.aig0 is None) != (args.aig1 is None):
        ap.error("--aig0 and --aig1 must be passed together")
    n_pi, gates, outs = merge_aiger_pair(args.aig0, args.aig1) if args.aig0 else build_synthetic(args.circuit, args.width)
    prob, hints, kind = produce(n_pi, gates, outs, args.mode, args.seed, args.flags1)
    args.prob_out.parent.mkdir(parents=True, exist_ok=True); args.hints_out.parent.mkdir(parents=True, exist_ok=True)
    args.prob_out.write_bytes(prob); args.hints_out.write_bytes(hints)
    print(f"produced {kind}: n_pi={n_pi} n_gates={len(gates)} n_out={len(outs)} prob={len(prob)}B hints={len(hints)}B")
    return 0


if __name__ == "__main__":
    sys.exit(main())
