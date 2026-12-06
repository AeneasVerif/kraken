#!/usr/bin/env python3
"""Generate deterministic C0 benchmark workloads into an output directory.

Zero binary files in git; generates realistic multi-millisecond inputs on the fly:
  1. LRAT chain (`lrat_chain.cnf`, `lrat_chain.lrat`, M=2000 RUP+del steps -> rc=1)
  2. Arisca unsigned array multiplier (`u_array_16.aig`, `u_array_16.art` -> rc=20)
  3. Bitblast `BVP1` 8-bit distributivity UNSAT (`bv_mul_dist8.bvp` -> rc=20)
  4. CEC v2 6-bit Wallace-vs-array multiplier (`cec_mul6_fraig.{prob,hints}` -> rc=20)
"""
from __future__ import annotations

import argparse
import pathlib
import subprocess
import struct
import sys


def enc_uleb(v: int) -> bytes:
    out = bytearray()
    while True:
        b = v & 0x7F
        v >>= 7
        if v:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def enc_lrat_lit(lit: int) -> bytes:
    if lit == 0:
        return b"\x00"
    u = ((abs(lit)) << 1) | (1 if lit < 0 else 0)
    return enc_uleb(u)


def gen_lrat_chain(out_dir: pathlib.Path, steps: int = 2000) -> None:
    """Generate a deterministic M-step unit-propagation + deletion DIMACS+LRAT chain."""
    mv = 5 + steps
    clauses: list[list[int]] = [
        [1],
        [2],
        [3],
        [4],
        [5],
    ]
    for s in range(1, steps + 1):
        clauses.append([-1, -2, -3, -4, -(4 + s), 5 + s])
    clauses.append([-1, -2, -3, -4, -(5 + steps)])
    nc = len(clauses)  # 6 + steps

    lines = [f"p cnf {mv} {nc}"]
    for cl in clauses:
        lines.append(" ".join(str(x) for x in cl) + " 0")
    (out_dir / "lrat_chain.cnf").write_bytes(("\n".join(lines) + "\n").encode("ascii"))

    prf = bytearray()
    first_id = nc + 1
    for s in range(1, steps + 1):
        cid = first_id + (s - 1)
        prev_unit = 5 if s == 1 else (cid - 1)
        orig_imp = 5 + s
        prf.append(ord("a"))
        prf.extend(enc_uleb(cid << 1))
        prf.extend(enc_lrat_lit(5 + s))
        prf.append(0)
        for h in (1, 2, 3, 4, prev_unit, orig_imp):
            prf.extend(enc_uleb(h << 1))
        prf.append(0)
        if s >= 2:
            prf.append(ord("d"))
            prf.extend(enc_uleb((cid - 1) << 1))
            prf.extend(enc_uleb((orig_imp - 1) << 1))
            prf.append(0)

    emp_id = first_id + steps
    last_unit = first_id + steps - 1
    final_neg = 6 + steps
    prf.append(ord("a"))
    prf.extend(enc_uleb(emp_id << 1))
    prf.append(0)
    for h in (1, 2, 3, 4, last_unit, final_neg):
        prf.extend(enc_uleb(h << 1))
    prf.append(0)
    (out_dir / "lrat_chain.lrat").write_bytes(bytes(prf))


def gen_arisca_u_array(out_dir: pathlib.Path, w: int = 16) -> None:
    """Generate binary AIGER + ART v1 certificate for `w x w` unsigned array multiplier."""
    n_in = 2 * w
    gates_aig: list[tuple[int, int]] = []

    def mk_and_lit(l0: int, l1: int) -> int:
        nid = n_in + 1 + len(gates_aig)
        hi, lo = (l0, l1) if l0 >= l1 else (l1, l0)
        gates_aig.append((hi, lo))
        return nid * 2

    def mk_or_lit(l0: int, l1: int) -> int:
        return mk_and_lit(l0 ^ 1, l1 ^ 1) ^ 1

    def mk_xor_lit(l0: int, l1: int) -> int:
        c0 = mk_and_lit(l0, l1 ^ 1)
        c1 = mk_and_lit(l0 ^ 1, l1)
        return mk_or_lit(c0, c1)

    # Net table: nets 0..2*w-1 are PIs a[0..w-1], b[0..w-1].
    bind: list[int] = [2 * (i + 1) for i in range(n_in)]
    art_gates: list[list[int]] = []
    subst_order: list[int] = []

    def add_net(aig_lit: int) -> int:
        net_id = len(bind)
        bind.append(aig_lit)
        return net_id

    a_nets = list(range(0, w))
    b_nets = list(range(w, 2 * w))

    pp_nets: list[list[int]] = [[0] * w for _ in range(w)]
    for i in range(w):
        for j in range(w):
            alit = bind[a_nets[i]]
            blit = bind[b_nets[j]]
            glit = mk_and_lit(alit, blit)
            nid = add_net(glit)
            pp_nets[i][j] = nid
            art_gates.append([1, nid, 2 * a_nets[i], 2 * b_nets[j]])
            subst_order.append(nid)

    # Unsigned ripple-carry array accumulation matching `mul2ArtBytes` structure:
    acc: list[int | None] = [pp_nets[0][j] for j in range(w)] + [None] * w
    for i in range(1, w):
        carry: int | None = None
        for j in range(w):
            col = i + j
            p_net = pp_nets[i][j]
            a_net = acc[col]
            if a_net is None and carry is None:
                acc[col] = p_net
            elif carry is None:
                assert a_net is not None
                la, lp = bind[a_net], bind[p_net]
                slit = mk_xor_lit(la, lp)
                clit = mk_and_lit(la, lp)
                c_net = add_net(clit)
                s_net = add_net(slit)
                art_gates.append([6, c_net, s_net, 2 * a_net, 2 * p_net])
                subst_order.extend([c_net, s_net])
                acc[col] = s_net
                carry = c_net
            elif a_net is None:
                la, lc = bind[p_net], bind[carry]
                slit = mk_xor_lit(la, lc)
                clit = mk_and_lit(la, lc)
                c_net = add_net(clit)
                s_net = add_net(slit)
                art_gates.append([6, c_net, s_net, 2 * p_net, 2 * carry])
                subst_order.extend([c_net, s_net])
                acc[col] = s_net
                carry = c_net
            else:
                la, lp, lc = bind[a_net], bind[p_net], bind[carry]
                x1 = mk_xor_lit(la, lp)
                slit = mk_xor_lit(x1, lc)
                ab = mk_and_lit(la, lp)
                xc = mk_and_lit(x1, lc)
                clit = mk_or_lit(ab, xc)
                c_net = add_net(clit)
                s_net = add_net(slit)
                art_gates.append([7, c_net, s_net, 2 * a_net, 2 * p_net, 2 * carry])
                subst_order.extend([c_net, s_net])
                acc[col] = s_net
                carry = c_net
        acc[i + w] = carry

    out_nets = [acc[k] for k in range(2 * w)]
    assert all(x is not None for x in out_nets)
    out_lits = [bind[x] for x in out_nets if x is not None]
    out_refs = [2 * x for x in out_nets if x is not None]

    # Write binary AIGER
    m_tot = n_in + len(gates_aig)
    hdr_b = f"aig {m_tot} {n_in} 0 {2 * w} {len(gates_aig)}\n".encode("ascii")
    out_b = "".join(f"{lit}\n" for lit in out_lits).encode("ascii")
    body = bytearray()
    for idx, (hi, lo) in enumerate(gates_aig):
        lhs = 2 * (n_in + 1 + idx)
        body.extend(enc_uleb(lhs - hi))
        body.extend(enc_uleb(hi - lo))
    (out_dir / f"u_array_{w}.aig").write_bytes(hdr_b + out_b + bytes(body))

    # Write ART v1 certificate (reverse topological substitution order)
    main_ops = [2 * nid for nid in reversed(subst_order)]
    in_nets = list(range(n_in))
    gate_words = [w32 for g in art_gates for w32 in g]
    n_nets = len(bind)
    n_gates = len(art_gates)
    n_main = len(main_ops)
    nw = 10 + n_nets + n_in + (2 * w) + len(gate_words) + n_main
    words = (
        [0x31545241, 1, 0, n_in, 2 * w, n_nets, n_gates, 0, n_main, nw]
        + bind
        + in_nets
        + out_refs
        + gate_words
        + main_ops
    )
    assert len(words) == nw
    (out_dir / f"u_array_{w}.art").write_bytes(struct.pack(f"<{nw}I", *words))


def gen_bv_mul_dist(out_dir: pathlib.Path, w: int = 5) -> None:
    """Generate BVP1 bytecode for UNSAT `a * (b + c) != a * b + a * c` on width `w`."""
    # Header: magic, ver=1, nVars=3, nNodes=10, nCwords=0, root=9, r0=0, r1=0
    words: list[int] = [0x31505642, 1, 3, 10, 0, 9, 0, 0]
    # 3 variables of width w
    words.extend([0, w, 1, w, 2, w])
    # 10 DAG nodes (5 words each: [op, w, a, b, c])
    nodes = [
        [0, w, 0, 0, 0],   # 0: var a
        [0, w, 1, 0, 0],   # 1: var b
        [0, w, 2, 0, 0],   # 2: var c
        [6, w, 1, 2, 0],   # 3: b + c
        [7, w, 0, 3, 0],   # 4: a * (b + c)
        [7, w, 0, 1, 0],   # 5: a * b
        [7, w, 0, 2, 0],   # 6: a * c
        [6, w, 5, 6, 0],   # 7: a * b + a * c
        [22, 1, 4, 7, 0],  # 8: eq(lhs, rhs)
        [26, 1, 8, 0, 0],  # 9: bnot(eq(lhs, rhs))
    ]
    for nd in nodes:
        words.extend(nd)
    (out_dir / f"bv_mul_dist{w}.bvp").write_bytes(struct.pack(f"<{len(words)}I", *words))


def gen_cec_mul5(root: pathlib.Path, out_dir: pathlib.Path) -> None:
    """Invoke `test/cec/produce_cec2.py` to generate deterministic `mul_eq_5_fraig`."""
    subprocess.run(
        [
            sys.executable,
            "-B",
            str(root / "test/cec/produce_cec2.py"),
            "--circuit",
            "mul_eq",
            "--width",
            "5",
            "--mode",
            "fraig",
            "--prob-out",
            str(out_dir / "cec_mul5_fraig.prob"),
            "--hints-out",
            str(out_dir / "cec_mul5_fraig.hints"),
        ],
        check=True,
        stdout=subprocess.DEVNULL,
    )


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", type=pathlib.Path, required=True)
    ap.add_argument("--out-dir", type=pathlib.Path, required=True)
    args = ap.parse_args()
    root = args.root.resolve()
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    gen_lrat_chain(out_dir, steps=2000)
    gen_arisca_u_array(out_dir, w=16)
    gen_bv_mul_dist(out_dir, w=5)
    gen_cec_mul5(root, out_dir)
    return 0


if __name__ == "__main__":
    sys.exit(main())
