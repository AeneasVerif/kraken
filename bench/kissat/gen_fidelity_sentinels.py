#!/usr/bin/env python3
"""Deterministic 22-sentinel Tier-1 fidelity & anti-degradation CNF generator.

Generates all 22 synthetic Tier-1 sentinels (s01..s22) on-the-fly into a target
directory or a content-hashed `/tmp/kissat-fid-sentinels-v1/<sha>/` cache so
zero `.cnf` blobs are stored in git.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import sys
import tempfile
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from cnf_families import (  # noqa: E402
    encode_xor_lits,
    gen_graph_kcol,
    gen_pebbling_pyramid,
    gen_php,
    make_prism_edges,
    write_cnf,
)


class _Circuit:
    def __init__(self, n_inputs: int) -> None:
        self.nvars = n_inputs
        self.clauses: list[list[int]] = []

    def fresh(self) -> int:
        self.nvars += 1
        return self.nvars

    def add_and(self, a: int, b: int) -> int:
        y = self.fresh()
        self.clauses.extend([[-y, a], [-y, b], [y, -a, -b]])
        return y

    def add_or(self, a: int, b: int) -> int:
        y = self.fresh()
        self.clauses.extend([[y, -a], [y, -b], [-y, a, b]])
        return y

    def add_xor(self, a: int, b: int) -> int:
        y = self.fresh()
        self.clauses.extend(encode_xor_lits([a, b, y], 0))
        return y

    def add_ite(self, c: int, t: int, e: int) -> int:
        y = self.fresh()
        self.clauses.extend([[-c, -t, y], [-c, t, -y], [c, -e, y], [c, e, -y]])
        return y


def _build_adder(
    cb: _Circuit, width: int, xs: list[int], ys: list[int], flip_or: bool
) -> list[int]:
    carry: int | None = None
    sums: list[int] = []
    for i in range(width):
        axb = cb.add_xor(xs[i], ys[i])
        if carry is None:
            s_bit = axb
            cout = cb.add_and(xs[i], ys[i])
        else:
            s_bit = cb.add_xor(axb, carry)
            g1 = cb.add_and(xs[i], ys[i])
            g2 = cb.add_and(axb, carry)
            cout = (-cb.add_and(-g1, -g2)) if flip_or else cb.add_or(g1, g2)
        sums.append(s_bit)
        carry = cout
    assert carry is not None
    sums.append(carry)
    return sums


def _gen_vdw(n_nums: int = 27, v_off: int = 0) -> tuple[int, list[list[int]]]:
    def var(x: int, col: int) -> int:
        return v_off + (x - 1) * 3 + col + 1

    cls: list[list[int]] = []
    for x in range(1, n_nums + 1):
        cls.append([var(x, 0), var(x, 1), var(x, 2)])
        cls.extend([
            [-var(x, 0), -var(x, 1)],
            [-var(x, 0), -var(x, 2)],
            [-var(x, 1), -var(x, 2)],
        ])
    for a in range(1, n_nums + 1):
        for d in range(1, (n_nums - a) // 2 + 1):
            b, c = a + d, a + 2 * d
            for col in range(3):
                cls.append([-var(a, col), -var(b, col), -var(c, col)])
    return n_nums * 3, cls


def _gen_prism_tseitin(n_half: int, v_off: int = 0) -> tuple[int, list[list[int]]]:
    nv_v = 2 * n_half
    edges = make_prism_edges(n_half)
    inc: list[list[int]] = [[] for _ in range(nv_v)]
    for eidx, (u, v) in enumerate(edges):
        var = v_off + eidx + 1
        inc[u].append(var)
        inc[v].append(var)
    cls: list[list[int]] = []
    for u in range(nv_v):
        cls.extend(encode_xor_lits(inc[u], 1 if u == 0 else 0))
    return len(edges), cls


def _gen_urquhart_pure3(m: int) -> tuple[int, list[list[int]]]:
    edges: list[tuple[int, int]] = []
    inc: list[list[int]] = [[] for _ in range(m * m)]
    for r in range(m):
        for c in range(m):
            u = r * m + c
            vh = r * m + ((c + 1) % m)
            vv = ((r + 1) % m) * m + c
            eh = len(edges) + 1
            edges.append((u, vh))
            inc[u].append(eh)
            inc[vh].append(eh)
            ev = len(edges) + 1
            edges.append((u, vv))
            inc[u].append(ev)
            inc[vv].append(ev)
    nxt = len(edges) + 1
    cls: list[list[int]] = []
    for u in range(m * m):
        e0, e1, e2, e3 = inc[u]
        t = nxt
        nxt += 1
        cls.extend(encode_xor_lits([e0, e1, t], 0))
        cls.extend(encode_xor_lits([t, e2, e3], 1 if u == 0 else 0))
    return nxt - 1, cls


def _gen_planted_3sat(nv: int, nc: int, seed: int) -> tuple[list[bool], list[list[int]]]:
    rng = random.Random(seed)
    sol = [False] + [bool(rng.getrandbits(1)) for _ in range(nv)]
    cls: list[list[int]] = []
    while len(cls) < nc:
        vs = rng.sample(range(1, nv + 1), 3)
        lits = [v if rng.getrandbits(1) else -v for v in vs]
        sat_cnt = sum(1 for l in lits if (l > 0) == sol[abs(l)])
        if sat_cnt in (1, 2):
            cls.append(lits)
    return sol, cls


def generator_sha256() -> str:
    h = hashlib.sha256()
    h.update(Path(__file__).read_bytes())
    h.update((HERE / "cnf_families.py").read_bytes())
    return h.hexdigest()


def _gen_s01() -> tuple[int, list[list[int]]]:
    rng = random.Random(101)
    nv = 500
    cls: list[list[int]] = []
    for _ in range(1500):
        vs = rng.sample(range(1, nv + 1), 3)
        cl = [
            vs[0],
            vs[1] if rng.getrandbits(1) else -vs[1],
            vs[2] if rng.getrandbits(1) else -vs[2],
        ]
        rng.shuffle(cl)
        cls.append(cl)
    return nv, cls


def _gen_s02() -> tuple[int, list[list[int]]]:
    rng = random.Random(102)
    nv = 400
    cls: list[list[int]] = [[1, 2], [1, -2], [-1, 3], [-1, -3]]
    while len(cls) < 1200:
        vs = rng.sample(range(4, nv + 1), 3)
        cls.append([v if rng.getrandbits(1) else -v for v in vs])
    return nv, cls


def _gen_s03() -> tuple[int, list[list[int]]]:
    cb = _Circuit(44)
    s1 = _build_adder(cb, 22, list(range(1, 23)), list(range(23, 45)), False)
    s2 = _build_adder(cb, 22, list(range(23, 45)), list(range(1, 23)), True)
    diffs = [cb.add_xor(x, y) for x, y in zip(s1, s2)]
    mout = diffs[0]
    for dx in diffs[1:]:
        mout = cb.add_or(mout, dx)
    return cb.nvars, cb.clauses + [[mout]]


def _gen_s04() -> tuple[int, list[list[int]]]:
    rng = random.Random(104)
    core_nv, core_cls = gen_php(7, 6)
    ring_sz = 19
    nv = core_nv * ring_sz
    cls: list[list[int]] = []
    for cvar in range(1, core_nv + 1):
        ring = [(cvar - 1) * ring_sz + k + 1 for k in range(ring_sz)]
        for k in range(ring_sz):
            cls.append([-ring[k], ring[(k + 1) % ring_sz]])
    for idx, cl in enumerate(core_cls):
        cls.append([
            ((abs(l) - 1) * ring_sz + ((idx + abs(l)) % ring_sz) + 1)
            * (1 if l > 0 else -1)
            for l in cl
        ])
    while len(cls) < 2500:
        row = rng.randrange(7)
        c1 = rng.randrange(1, core_nv + 1)
        v1 = (c1 - 1) * ring_sz + rng.randrange(ring_sz) + 1
        base_row = [row * 6 + h + 1 for h in range(6)]
        mapped_row = [((v - 1) * ring_sz + rng.randrange(ring_sz) + 1) for v in base_row]
        cls.append(mapped_row + [v1 if rng.getrandbits(1) else -v1])
    return nv, cls


def _gen_s05() -> tuple[int, list[list[int]]]:
    rng = random.Random(105)
    nv_core, cls = _gen_vdw(27, 0)
    gvars = list(range(nv_core + 1, nv_core + 140))
    tvar = nv_core + 140
    triples: list[list[int]] = []
    for i in range(60):
        c_lit = (1 + (i % nv_core)) * (1 if i % 2 == 0 else -1)
        g1, g2 = rng.sample(gvars, 2)
        t = [c_lit, g1, -g2]
        triples.append(t)
        cls.extend([t + [tvar], t + [-tvar]])
    for idx in range(220):
        t = triples[idx % len(triples)]
        tv = {abs(x) for x in t}
        rs = rng.sample([x for x in gvars if x not in tv], 3)
        cls.append(t + [r * (1 if rng.getrandbits(1) else -1) for r in rs])
    return tvar, cls


def _gen_s06() -> tuple[int, list[list[int]]]:
    rng = random.Random(300150)
    cb = _Circuit(18)
    w1, w2 = list(range(1, 19)), list(range(1, 19))
    for layer in range(54):
        i1, i2, i3 = rng.sample(range(len(w1)), 3)
        a1, b1, c1 = w1[i1], w1[i2], w1[i3]
        a2, b2, c2 = w2[i1], w2[i2], w2[i3]
        kind = layer % 4
        if kind == 0:
            y1 = cb.add_and(a1, b1)
            y2 = cb.add_and(
                cb.add_or(a2, c2), cb.add_ite(a2, b2, cb.add_and(a2, -c2))
            )
        elif kind == 1:
            y1 = cb.add_xor(a1, b1)
            y2 = cb.add_or(cb.add_and(a2, -b2), cb.add_and(-a2, b2))
        elif kind == 2:
            y1 = cb.add_ite(c1, a1, b1)
            y2 = cb.add_or(cb.add_and(c2, a2), cb.add_and(-c2, b2))
        else:
            y1 = cb.add_or(a1, cb.add_and(b1, c1))
            y2 = cb.add_and(cb.add_or(a2, b2), cb.add_or(a2, c2))
        w1.append(y1)
        w2.append(y2)
    return cb.nvars, cb.clauses + [[w1[-1], w2[-1]], [-w1[-1], -w2[-1]]]


def _gen_s07() -> tuple[int, list[list[int]]]:
    rng = random.Random(900550)
    cls: list[list[int]] = []
    dec_m = [False] + [bool(rng.getrandbits(1)) for _ in range(99)]
    for _ in range(220):
        vs = rng.sample(range(1, 100), 3)
        cls.append(
            [vs[0] if dec_m[vs[0]] else -vs[0]]
            + [v if rng.getrandbits(1) else -v for v in vs[1:]]
        )
    dag_vars = list(range(100, 260))
    dag_lits = [v if rng.getrandbits(1) else -v for v in dag_vars]
    for i in range(len(dag_lits) - 1):
        cls.append([-dag_lits[i], dag_lits[i + 1]])
    edges: set[tuple[int, int]] = set()
    while len(edges) < 1500:
        i = rng.randrange(len(dag_lits) - 1)
        j = rng.randrange(i + 1, len(dag_lits))
        if j > i + 1 and (i, j) not in edges:
            edges.add((i, j))
            cls.append([-dag_lits[i], dag_lits[j]])
    bb_lits: list[int] = []
    nxt = 260
    for _ in range(72):
        b, u, v, w = nxt, nxt + 1, nxt + 2, nxt + 3
        nxt += 4
        bl = b if rng.getrandbits(1) else -b
        cls.extend([[bl, u], [bl, v], [-u, -v, w], [-u, -v, -w]])
        bb_lits.append(bl)
    for mask in range(8):
        cl = [-dag_vars[bit] if ((mask >> bit) & 1) else dag_vars[bit] for bit in range(3)]
        guards = [-bb_lits[(mask * 3 + g) % len(bb_lits)] for g in range(3)]
        cls.append(guards + cl)
    return nxt - 1, cls


def _gen_s08() -> tuple[int, list[list[int]]]:
    nv_core, cls = _gen_prism_tseitin(58, 0)
    inp = list(range(nv_core + 1, nv_core + 65))
    for i in range(len(inp)):
        a, b, c = inp[i], inp[(i + 1) % len(inp)], inp[(i + 5) % len(inp)]
        cls.extend([[a, b, -c], [-a, -b, c]])
    nxt = nv_core + 65
    for idx in range(460):
        y = nxt
        nxt += 1
        i0 = inp[(idx * 7) % len(inp)]
        i1 = inp[(idx * 7 + 13) % len(inp)]
        i2 = inp[(idx * 7 + 29) % len(inp)]
        i3 = inp[(idx * 7 + 43) % len(inp)]
        cls.extend([[-y, i0, -i1], [y, i1, i2], [y, -i2, i3]])
        if idx % 2 == 0:
            cls.append([y, i1, i2, -i3])
    return nxt - 1, cls


def _gen_s09() -> tuple[int, list[list[int]]]:
    nv_php, cls = gen_php(9, 8)
    m_lits, k_cube = 6, 4
    ls = list(range(nv_php + 1, nv_php + m_lits + 1))
    vs = list(range(nv_php + m_lits + 1, nv_php + m_lits + k_cube + 1))
    cube = [
        [-v if ((mask >> b) & 1) else v for b, v in enumerate(vs)]
        for mask in range(1 << k_cube)
    ]
    for l in ls:
        for kcl in cube[:-1]:
            cls.append([l] + kcl)
    return nv_php + m_lits + k_cube, cls


def _gen_s10() -> tuple[int, list[list[int]]]:
    _, cls = _gen_planted_3sat(320, 1365, seed=10107)
    return 320, cls


def _gen_s11() -> tuple[int, list[list[int]]]:
    n_dead = 3000
    cls: list[list[int]] = []
    for v in range(1, 1201):
        s = 1 if (v % 2 == 0) else -1
        cls.append([s * v])
        if v > 2:
            cls.append([s * v, v - 1, -(v - 2)])
    for k in range(1201, 2201, 2):
        cls.extend([[-k, k + 1], [k, -(k + 1)]])
        cls.append([k, (k % 1200) + 1, -((k + 7) % 1200 + 1)])
    for k in range(2201, 3001):
        a = 1201 + ((2 * k) % 1000)
        b = 1201 + ((2 * k + 2) % 1000)
        cls.extend([[-k, a], [-k, b], [k, -a, -b]])
    nv_core, cls_core = _gen_vdw(27, n_dead)
    cls.extend(cls_core)
    for k in range(1, 1588):
        cls.append([2, k, k + 1])
    return n_dead + nv_core, cls


def _gen_s12() -> tuple[int, list[list[int]]]:
    rng = random.Random(112)
    depth = 165
    cls: list[list[int]] = []
    comp_sz = depth // 3
    for c in range(3):
        base = c * comp_sz + 1
        comp = list(range(base, base + comp_sz))
        for _ in range(comp_sz * 3):
            vs = rng.sample(comp, 3)
            cls.append([vs[0], vs[1], -vs[2]])
    n_m, edges_m = 2, [(0, 1)]
    for _ in range(2, 5):
        old_n = n_m
        new_e = list(edges_m)
        w_m = 2 * old_n
        for u_m, v_m in edges_m:
            new_e.extend([(u_m, old_n + v_m), (v_m, old_n + u_m)])
        for i_m in range(old_n):
            new_e.append((old_n + i_m, w_m))
        n_m = 2 * old_n + 1
        edges_m = new_e
    nv_kcol, cls_kcol = gen_graph_kcol(n_m, edges_m, 4)
    shifted = [[(abs(l) + depth) * (1 if l > 0 else -1) for l in cl] for cl in cls_kcol]
    for k in range(80):
        v_lo = 1 + (k % 20)
        v_hi = depth - (k % 25)
        cv = depth + 1 + (k % nv_kcol)
        cls.extend([[v_lo, -v_hi, cv], [v_lo, -v_hi, -cv]])
    cls.extend(shifted)
    return depth + nv_kcol, cls


def _gen_s13() -> tuple[int, list[list[int]]]:
    rng = random.Random(113)
    core_nv, core_cls = gen_php(7, 6)
    nxt = core_nv + 1
    cls: list[list[int]] = []
    head_lit: dict[int, int] = {}
    for v in range(1, core_nv + 1):
        for pol in (1, -1):
            target = pol * v
            cur = target
            for _ in range(6):
                w = nxt
                nxt += 1
                cls.append([-w, cur])
                cur = w
            head_lit[target] = cur
    for cl in core_cls:
        cls.append([head_lit[l] for l in cl])
    bg_start = nxt
    n_bg = 29000
    nv = bg_start + n_bg - 1
    for i in range(25500):
        u = bg_start + (i % (n_bg - 20))
        v = u + 1 + (i % 17)
        cls.append([-u, v])
    while len(cls) < 105000:
        idx_a = bg_start + rng.randrange(n_bg - 10)
        cls.append([idx_a, idx_a + 3, -(idx_a + 7)])
    return nv, cls


def _gen_s14() -> tuple[int, list[list[int]]]:
    rng = random.Random(11423)
    nv_core = 305
    sol_core, cls = _gen_planted_3sat(nv_core, 1305, seed=11423)
    nv = 900
    sol = sol_core + [bool(rng.getrandbits(1)) for _ in range(nv - nv_core)]
    dag_vars = list(range(nv_core + 1, nv + 1))
    rng.shuffle(dag_vars)
    dag_lits = [v if sol[v] else -v for v in dag_vars]
    edges: set[tuple[int, int]] = set()
    for i in range(len(dag_lits)):
        for step in range(1, 20):
            j = i + step * 2 - (step % 2)
            if j < len(dag_lits):
                edges.add((i, j))
    for i, j in sorted(edges):
        cls.append([-dag_lits[i], dag_lits[j]])
    for k in range(250):
        cv = 1 + (k % nv_core)
        dv1 = dag_vars[(k * 7) % len(dag_vars)]
        dv2 = dag_vars[(k * 7 + 25) % len(dag_vars)]
        cls.append([
            -cv if sol[cv] else cv,
            -dv1 if sol[dv1] else dv1,
            dv2 if sol[dv2] else -dv2,
        ])
    return nv, cls


def _gen_s15() -> tuple[int, list[list[int]]]:
    nv_core, cls = _gen_urquhart_pure3(5)
    n_bus, n_anc = 36, 200
    bus = list(range(nv_core + 1, nv_core + 1 + n_bus))
    anc = list(range(nv_core + 1 + n_bus, nv_core + 1 + n_bus + n_anc))
    for i in range(n_anc):
        a, b, c = anc[i], anc[(i + 1) % n_anc], anc[(i + 3) % n_anc]
        cls.extend([[a, b, -c], [-a, b, c]])
    nxt = nv_core + 1 + n_bus + n_anc
    for g in range(1800):
        y = nxt
        nxt += 1
        b_sub1 = [bus[(g + k) % n_bus] for k in range(11)]
        b_sub2 = [bus[(g + 7 + k) % n_bus] for k in range(11)]
        b_sub3 = [bus[(g + 15 + k) % n_bus] for k in range(11)]
        a1 = anc[g % n_anc]
        a2 = anc[(g * 7 + 3) % n_anc]
        a3 = anc[(g * 13 + 11) % n_anc]
        b_piv = bus[g % n_bus]
        rest1 = [b * (1 if (g + idx) % 2 == 0 else -1) for idx, b in enumerate(b_sub1[1:])]
        rest2 = [
            b * (1 if (g + idx) % 2 == 0 else -1)
            for idx, b in enumerate(b_sub2[1:])
            if b != b_piv
        ][:10]
        rest3 = [
            b * (1 if (g + idx + 1) % 2 == 0 else -1)
            for idx, b in enumerate(b_sub3[1:])
            if b != b_piv
        ][:10]
        cls.append([y, b_piv] + rest1 + [a1])
        cls.append([-y, -b_piv] + rest2 + [-a2])
        cls.append([-y, -b_piv] + rest3 + [a3])
    for k in range(4200):
        bs = [bus[(k + j * 3) % n_bus] * (1 if (k + j) % 2 == 0 else -1) for j in range(7)]
        cls.append(bs + [anc[k % n_anc]])
    return nxt - 1, cls


def _gen_s16() -> tuple[int, list[list[int]]]:
    rng = random.Random(150000 + 270 * 100 + 8)
    nv_a, nc_a = 270, int(270 * 4.28)
    nv_b, nc_b = 180, 768
    sol = [False] + [bool(rng.getrandbits(1)) for _ in range(1200)]
    cls: list[list[int]] = []
    ca = 0
    while ca < nc_a:
        vs = rng.sample(range(1, nv_a + 1), 3)
        lits = [v if rng.getrandbits(1) else -v for v in vs]
        if sum(1 for l in lits if (l > 0) == sol[abs(l)]) in (1, 2):
            cls.append(lits)
            ca += 1
    nxt = nv_a + 1
    for _ in range(160):
        sv = rng.sample(range(1, nv_a + 1), 7)
        anc_v = sv[6]
        anc_lit = -anc_v if sol[anc_v] else anc_v
        l_lits = [v if sol[v] else -v for v in sv[:3]]
        r_lits = [-v if sol[v] else v for v in sv[3:6]]
        for ll in l_lits:
            for rl in r_lits:
                cls.append([ll, rl, anc_lit])
    for _ in range(4):
        sv = rng.sample(range(1, nv_a + 1), 11)
        ls_v, rs_v, anc_v = sv[:5], sv[5:10], sv[10]
        anc_lit = -anc_v if sol[anc_v] else anc_v
        l_lits = [v if sol[v] else -v for v in ls_v]
        r_lits = [-v if sol[v] else v for v in rs_v]
        for i in range(5):
            for j in range(5):
                d1 = nxt
                nxt += 1
                cls.append([l_lits[i], -d1])
                cls.append([l_lits[i], r_lits[j], anc_lit, d1])
    b_start = nxt
    nxt += nv_b
    cb = 0
    while cb < nc_b:
        vs = rng.sample(range(b_start, b_start + nv_b), 3)
        lits = [v if rng.getrandbits(1) else -v for v in vs]
        if sum(1 for l in lits if (l > 0) == sol[abs(l)]) in (1, 2):
            cls.append(lits)
            cb += 1
    return nxt - 1, cls


def _gen_s17() -> tuple[int, list[list[int]]]:
    nv_core = 295
    sol_base, cls = _gen_planted_3sat(nv_core, 1262, seed=11705)
    sol = list(sol_base) + [False] * 2000
    nxt = nv_core + 1
    for k in range(150):
        a = (k % nv_core) + 1
        b = nxt
        nxt += 1
        sol[b] = sol[a]
        sa = a if sol[a] else -a
        sb = b if sol[b] else -b
        cls.extend([[-sa, sb], [sa, -sb]])
    for g in range(1250):
        y = nxt
        nxt += 1
        sol[y] = False
        u1, u2, u3, u4, u5 = [1 + ((g * 13 + k * 29) % nv_core) for k in range(5)]
        cls.extend([
            [-y, -u1 if sol[u1] else u1, -u5 if sol[u5] else u5],
            [y, u2 if sol[u2] else -u2, -u3 if sol[u3] else u3],
            [y, u4 if sol[u4] else -u4, u5 if sol[u5] else -u5],
        ])
    ls = [nxt + i for i in range(6)]
    rs = [nxt + 6 + j for j in range(6)]
    nxt += 12
    for ll in ls:
        for rl in rs:
            cls.append([ll, rl, -(1 if sol[1] else -1)])
    return nxt - 1, cls


def _gen_s18() -> tuple[int, list[list[int]]]:
    _, cls = _gen_planted_3sat(305, 1300, seed=11803)
    return 305, cls


def _gen_s19() -> tuple[int, list[list[int]]]:
    nv_a, cls = gen_pebbling_pyramid(10)
    nv_b, cls_b = gen_php(7, 6, v_off=nv_a)
    cls.extend(cls_b)
    return nv_a + nv_b, cls


def _gen_s20() -> tuple[int, list[list[int]]]:
    cb = _Circuit(64)
    s_a = _build_adder(cb, 32, list(range(1, 33)), list(range(33, 65)), False)
    s_b = _build_adder(cb, 32, list(range(33, 65)), list(range(1, 33)), True)
    for k in range(500):
        u, v = 1 + (k % 32), 33 + ((k * 7 + 3) % 32)
        s_a.append(cb.add_and(u, v))
        s_b.append(cb.add_and(v, u))
    diffs = [cb.add_xor(x, y) for x, y in zip(s_a[:33], s_b[:33])]
    mout = diffs[0]
    for dx in diffs[1:]:
        mout = cb.add_or(mout, dx)
    while cb.nvars < 56000:
        if cb.nvars > 15000:
            bu = 10000 + (cb.nvars % 4500)
            bv = 10000 + ((cb.nvars * 13 + 7) % 4500)
            w = 10000 + (cb.nvars % 64)
        else:
            bu = 1 + (cb.nvars % 64)
            bv = 1 + ((cb.nvars + 17) % 64)
            w = 1 + (cb.nvars % 64)
        cb.add_ite(w, bu, bv)
    cls = list(cb.clauses)
    for k in range(50000):
        b0 = 40000 + ((k * 17) % 15990)
        cls.append([b0, -(b0 + 1), b0 + 2, -(b0 + 3), b0 + 4, -(b0 + 5)])
    cls.append([mout])
    return cb.nvars, cls


def _gen_s21() -> tuple[int, list[list[int]]]:
    cb = _Circuit(32)
    s_a = _build_adder(cb, 16, list(range(1, 17)), list(range(17, 33)), False)
    s_b = _build_adder(cb, 16, list(range(17, 33)), list(range(1, 17)), True)
    diffs = [cb.add_xor(x, y) for x, y in zip(s_a, s_b)]
    mout = diffs[0]
    for dx in diffs[1:]:
        mout = cb.add_or(mout, dx)
    while cb.nvars < 5200:
        u = 1 + (cb.nvars % 32)
        v = 1 + ((cb.nvars * 7 + 3) % max(32, cb.nvars - 1))
        w = 1 + ((cb.nvars * 11 + 5) % 32)
        cb.add_ite(u, v, w)
    cls = list(cb.clauses)
    while len(cls) < 46000:
        k = len(cls)
        b0 = 200 + ((k * 13) % 4900)
        cls.append([b0, -(b0 + 1), b0 + 2, -(b0 + 3), b0 + 4])
    cls.append([mout])
    return cb.nvars, cls


def _gen_s22() -> tuple[int, list[list[int]]]:
    nv_core, cls = _gen_prism_tseitin(52, 0)
    hub = list(range(nv_core + 1, nv_core + 201))
    for i in range(len(hub)):
        a, b, c = hub[i], hub[(i + 1) % len(hub)], hub[(i + 7) % len(hub)]
        cls.extend([[a, b, -c], [-a, -b, c]])
    nxt = nv_core + 201
    for idx in range(3400):
        v = nxt
        nxt += 1
        hs = [hub[(idx * 13 + k * 11) % len(hub)] for k in range(15)]
        t0, t1, t2 = hs[0], hs[1], hs[2]
        a0, a1, a2, a3, a4, a5 = hs[3:9]
        b0, b1, b2, b3, b4, b5 = hs[9:15]
        cls.extend([
            [v, t0, a0, a1],
            [v, t1, a2, a3],
            [v, t2, a4, a5],
            [-v, -t0, b0, b1],
            [-v, -t1, b2, b3],
            [-v, -t2, b4, b5],
        ])
    return nxt - 1, cls


SENTINEL_SPECS: tuple[dict[str, Any], ...] = (
    {
        "id": "s01",
        "name": "s01_lucky_sat",
        "gen": _gen_s01,
        "expected_status": 10,
        "rc_guarded": "Baseline",
        "target_passes": "Lucky.lean (forward/backward lucky SAT)",
        "exact_counters": {"conflicts": 0},
    },
    {
        "id": "s02",
        "name": "s02_lucky_unsat",
        "gen": _gen_s02,
        "expected_status": 20,
        "rc_guarded": "Baseline",
        "target_passes": "Lucky.lean + root-level UNSAT",
        "exact_counters": {"conflicts": 0},
    },
    {
        "id": "s03",
        "name": "s03_congruence_miter",
        "gen": _gen_s03,
        "expected_status": 20,
        "rc_guarded": "RC-1",
        "target_passes": "Congruence.lean (AND/XOR/OR adder miter)",
        "min_counters": {"cong": 30},
    },
    {
        "id": "s04",
        "name": "s04_substitute_scc_rings",
        "gen": _gen_s04,
        "expected_status": 20,
        "rc_guarded": "Baseline",
        "target_passes": "Substitute.lean (Tarjan SCC binary equiv rings + PHP core)",
        "min_counters": {"subst": 200},
    },
    {
        "id": "s05",
        "name": "s05_vivify_irred_red",
        "gen": _gen_s05,
        "expected_status": 20,
        "rc_guarded": "Baseline",
        "target_passes": "Vivify.lean (irred + tier1/tier2 clause strengthening)",
        "min_counters": {"viv": 10},
    },
    {
        "id": "s06",
        "name": "s06_sweep_algebraic",
        "gen": _gen_s06,
        "expected_status": 20,
        "rc_guarded": "RC-1",
        "target_passes": "Sweep.lean + Kitten.lean (non-structural algebraic cone miter)",
        "min_counters": {"sweep": 10},
    },
    {
        "id": "s07",
        "name": "s07_backbone_dag",
        "gen": _gen_s07,
        "expected_status": 20,
        "rc_guarded": "Baseline",
        "target_passes": "Backbone.lean (BIG DAG + forced backbone units)",
        "min_counters": {"backbone_comps": 1},
    },
    {
        "id": "s08",
        "name": "s08_bve_gates_fwd",
        "gen": _gen_s08,
        "expected_status": 20,
        "rc_guarded": "RC-4",
        "target_passes": "Eliminate + Gates + Definition + Forward (BVE + subsumption)",
        "min_counters": {"bve": 50, "eliminations": 1},
    },
    {
        "id": "s09",
        "name": "s09_factor_bva_php",
        "gen": _gen_s09,
        "expected_status": 20,
        "rc_guarded": "RC-5",
        "target_passes": "Factor.lean (PHP(9,8) + size-5 product BVA matrix)",
        "min_counters": {"bva": 10},
    },
    {
        "id": "s10",
        "name": "s10_walk_rephase",
        "gen": _gen_s10,
        "expected_status": 10,
        "rc_guarded": "RC-1",
        "target_passes": "Walk.lean + Rephase (medium planted SAT crossing rephase/walk)",
        "min_counters": {"walks": 1, "rephased": 1},
    },
    {
        "id": "s11",
        "name": "s11_compact_collect_reduce",
        "gen": _gen_s11,
        "expected_status": 20,
        "rc_guarded": "RC-1",
        "target_passes": "Compact + Collect + Reduce + Reorder (3k dead vars + hard core)",
        "min_counters": {"reductions": 1},
        "require_compacted": True,
    },
    {
        "id": "s12",
        "name": "s12_chrono_otfs_hbr",
        "gen": _gen_s12,
        "expected_status": 20,
        "rc_guarded": "Baseline",
        "target_passes": "PropSearch + Backtrack + Analyze (depth > 100, OTFS, mode switch)",
        "min_counters": {"restarts": 5, "switched": 1, "otfs": 1},
    },
    {
        "id": "s13",
        "name": "s13_bigbig_jumpreasons",
        "gen": _gen_s13,
        "expected_status": 20,
        "rc_guarded": "RC-2",
        "target_passes": (
            "Internal.lean C14/UPBUG-1 99.0% bigbig fix >100k clauses "
            "(~25% binary < 99.0% => bigbig=0; intentional C1 divergence vs upstream 0.99% bug)"
        ),
        "require_bigbig": 0,
        "allow_c1_divergence": "C14/UPBUG-1",
        "min_counters": {"conflicts": 100},
    },
    {
        "id": "s14",
        "name": "s14_transitive_tick_budget",
        "gen": _gen_s14,
        "expected_status": 10,
        "rc_guarded": "RC-3",
        "target_passes": "Transitive.lean dense mixed-polarity binary graph hitting tick budget",
        "min_counters": {"trans": 1},
    },
    {
        "id": "s15",
        "name": "s15_bve_high_fanout_gates",
        "gen": _gen_s15,
        "expected_status": 20,
        "rc_guarded": "RC-4",
        "target_passes": "Gates.lean high-fanout bus network exercising O(1) occ_cnt BVE",
        "min_counters": {"bve": 500, "eliminations": 1},
        "max_ms_per_1k_bve": 240.0,
    },
    {
        "id": "s16",
        "name": "s16_factor_stable_vsids_heap",
        "gen": _gen_s16,
        "expected_status": 10,
        "rc_guarded": "RC-5",
        "target_passes": "Internal/Factor fresh BVA vars activated in stable mode VSIDS heap",
        "min_counters": {"bva": 5, "switched": 1},
    },
    {
        "id": "s17",
        "name": "s17_sat_model_bve_compact",
        "gen": _gen_s17,
        "expected_status": 10,
        "rc_guarded": "Soundness",
        "target_passes": "Extend.lean SAT model reconstruction after BVE + Substitute + Factor",
        "min_counters": {"bve": 100, "ext_len": 1},
    },
    {
        "id": "s18",
        "name": "s18_sat_multi_restart",
        "gen": _gen_s18,
        "expected_status": 10,
        "rc_guarded": "Baseline",
        "target_passes": "Multi-mode focused<->stable SAT with reductions + restarts + retiering",
        "min_counters": {"switched": 1, "reductions": 1},
    },
    {
        "id": "s19",
        "name": "s19_tiny_cnf_no_thp_fast",
        "gen": _gen_s19,
        "expected_status": 20,
        "rc_guarded": "RC-1",
        "target_passes": "Small <16 KiB CNF verifying 16 MiB fast workspace path",
        "min_work_init_mb": 16,
        "max_work_init_mb": 16,
        "max_cnf_bytes": 16384,
    },
    {
        "id": "s20",
        "name": "s20_large_cnf_6mb_sizing",
        "gen": _gen_s20,
        "expected_status": 20,
        "rc_guarded": "RC-1",
        "target_passes": "work_sizing.h ~6.3 MB congruence CNF verifying >=256 MiB initial work",
        "min_work_init_mb": 256,
        "min_counters": {"cong": 500},
        "min_cnf_bytes": 6_000_000,
    },
    {
        "id": "s21",
        "name": "s21_oom_retry_dense_cong",
        "gen": _gen_s21,
        "expected_status": 20,
        "rc_guarded": "RC-1",
        "target_passes": "Dense/Congruence forced 4 MiB -> 16 MiB OOM retry parity",
        "force_init_mb": 4,
        "max_work_mb": 64,
        "require_oom_retries": 1,
        "min_work_final_mb": 16,
        "require_unretried_parity": True,
        "min_counters": {"cong": 500},
    },
    {
        "id": "s22",
        "name": "s22_oom_retry_elim_fit",
        "gen": _gen_s22,
        "expected_status": 20,
        "rc_guarded": "RC-1b",
        "target_passes": "Eliminate.lean forced 4 MiB -> 16 MiB OOM retry BVE parity",
        "force_init_mb": 4,
        "max_work_mb": 64,
        "require_oom_retries": 1,
        "min_work_final_mb": 16,
        "require_unretried_parity": True,
        "min_counters": {"bve": 500, "eliminations": 1},
    },
)


def default_cache_dir() -> Path:
    tmp_base = Path(os.environ.get("TMPDIR") or tempfile.gettempdir())
    return tmp_base / "kissat-fid-sentinels-v1" / generator_sha256()[:16]


def generate_sentinels(
    out_dir: Path,
    only: set[str] | None = None,
    use_cache: bool = True,
) -> dict[str, Any]:
    out_dir = Path(out_dir)
    gen_sha = generator_sha256()
    manifest_path = out_dir / "manifest.json"

    selected_specs = [
        sp for sp in SENTINEL_SPECS
        if only is None or sp["id"] in only or sp["name"] in only
    ]
    if not selected_specs:
        raise ValueError(f"No sentinels matched filter {sorted(only or ())}")

    if use_cache and only is None and manifest_path.is_file():
        cached = json.loads(manifest_path.read_text(encoding="utf-8"))
        if (
            cached.get("generator_sha256") == gen_sha
            and len(cached.get("sentinels", [])) == len(SENTINEL_SPECS)
            and all((out_dir / s["file"]).is_file() for s in cached["sentinels"])
        ):
            return cached

    out_dir.mkdir(parents=True, exist_ok=True)
    entries: list[dict[str, Any]] = []
    for sp in selected_specs:
        fname = f"{sp['name']}.cnf"
        fpath = out_dir / fname
        nvars, clauses = sp["gen"]()
        stats = write_cnf(
            str(fpath),
            nvars,
            clauses,
            comment=f"{sp['id']} ({sp['rc_guarded']}): {sp['target_passes']}",
        )
        entry: dict[str, Any] = {
            "id": sp["id"],
            "name": sp["name"],
            "file": fname,
            "bytes": fpath.stat().st_size,
            "expected_status": sp["expected_status"],
            "rc_guarded": sp["rc_guarded"],
            "target_passes": sp["target_passes"],
            "stats": stats,
        }
        for opt_key in (
            "exact_counters",
            "min_counters",
            "require_compacted",
            "require_bigbig",
            "allow_c1_divergence",
            "max_ms_per_1k_bve",
            "min_work_init_mb",
            "max_work_init_mb",
            "min_work_final_mb",
            "min_cnf_bytes",
            "max_cnf_bytes",
            "force_init_mb",
            "max_work_mb",
            "require_oom_retries",
            "require_unretried_parity",
        ):
            if opt_key in sp:
                entry[opt_key] = sp[opt_key]
        entries.append(entry)

    doc = {
        "schema_version": 1,
        "generator_sha256": gen_sha,
        "total_sentinels": len(entries),
        "sentinels": entries,
    }
    if only is None:
        manifest_path.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
    return doc


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Generate the 22 deterministic Tier-1 Kissat fidelity sentinels."
    )
    ap.add_argument(
        "out_dir",
        nargs="?",
        default=None,
        help="Target directory (default: content-hashed /tmp cache dir)",
    )
    ap.add_argument(
        "--cache-dir",
        default=None,
        help="Explicit cache root directory (uses <cache-dir>/<sha16>/)",
    )
    ap.add_argument(
        "--no-cache",
        action="store_true",
        help="Force regeneration even if cached manifest matches",
    )
    ap.add_argument(
        "--only",
        default=None,
        help="Comma-separated sentinel IDs or names (e.g. s13,s15)",
    )
    ap.add_argument(
        "--summary",
        action="store_true",
        help="Print per-sentinel vars/clauses/bytes table",
    )
    return ap


def main(argv: list[str] | None = None) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    if args.out_dir:
        target = Path(args.out_dir)
    elif args.cache_dir:
        target = Path(args.cache_dir) / generator_sha256()[:16]
    else:
        target = default_cache_dir()

    only_set: set[str] | None = None
    if args.only:
        only_set = {tok.strip() for tok in args.only.split(",") if tok.strip()}

    doc = generate_sentinels(target, only=only_set, use_cache=not args.no_cache)
    if args.summary:
        for s in doc["sentinels"]:
            st = s["stats"]
            v_lbl = "SAT" if s["expected_status"] == 10 else "UNSAT"
            print(
                f"{s['id']}  {s['name']:30s}  {v_lbl:5s}  "
                f"{st['vars']:6d}v  {st['clauses']:7d}c  {s['bytes']/1024.0:8.1f} KiB  "
                f"[{s['rc_guarded']}]"
            )
    print(
        f"Generated {doc['total_sentinels']} sentinel(s) in {target} "
        f"(sha256={doc['generator_sha256'][:12]})"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
