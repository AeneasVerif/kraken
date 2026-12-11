#!/usr/bin/env python3
"""Deterministic parametric scalability & checker throughput microbenchmarks (`SUN-ROAD-3`).

Emits ~45 deterministic curves isolating asymptotic solver scaling and standalone
`cpc_check_sundance_core_bytes` throughput independent of search heuristics:
- Solver curves (31): E-graph chains/diamonds (N=100..20k), sparse/dense Simplex
  (N=20..400), ORD1 negative cycles (N=16..1024), B&B depth trees (D=4..14),
  modular BitVec ring polynomials (w=8..64, deg=2..6).
- Standalone `cpc_check_sundance_core_bytes` binary `CPC1`/`CPCP` curves (14):
  `LRAT`, `CC01`, `LFK1`, `ORD1`, `B&B`, `BVP1(64)`, `DT`, `Quant`.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import sys
from typing import Sequence

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
_SCRIPTS_DIR = _REPO_ROOT / "scripts" / "sundance"
if str(_SCRIPTS_DIR) not in sys.path:
  sys.path.insert(0, str(_SCRIPTS_DIR))

import fuzz_cert_adversarial as fca  # noqa: E402


@dataclass(frozen=True)
class MicroCase:
  """Single parametric microbenchmark entry (solver SMT-LIB2 + optional binary proof)."""

  case_id: str
  family: str
  theory: str
  param: str
  expected_status: str
  smt2: str
  prob_bytes: bytes | None = None
  cert_bytes: bytes | None = None


def _gen_egraph_chain(n: int) -> MicroCase:
  decls = "\n".join(f"(declare-const a{i} U)" for i in range(n))
  eqs = "\n".join(f"(assert (= a{i} a{i + 1}))" for i in range(n - 1))
  smt2 = (
      "(set-logic QF_UF)\n"
      "(declare-sort U 0)\n"
      "(declare-fun f (U) U)\n"
      f"{decls}\n{eqs}\n"
      f"(assert (not (= (f a0) (f a{n - 1}))))\n"
      "(check-sat)\n"
  )
  return MicroCase(f"micro_egraph_chain_{n}", "egraph_chain", "QF_UF", f"N={n}", "unsat", smt2)


def _gen_egraph_diamond(n: int) -> MicroCase:
  decls = ["(declare-const u0 U)"]
  decls.extend(f"(declare-const l{i} U)\n(declare-const r{i} U)" for i in range(n))
  eqs = ["(assert (= l0 u0))", "(assert (= r0 u0))"]
  for i in range(1, n):
    eqs.append(f"(assert (= l{i} (g l{i - 1} r{i - 1})))")
    eqs.append(f"(assert (= r{i} (g r{i - 1} l{i - 1})))")
  smt2 = (
      "(set-logic QF_UF)\n"
      "(declare-sort U 0)\n"
      "(declare-fun g (U U) U)\n"
      + "\n".join(decls)
      + "\n"
      + "\n".join(eqs)
      + f"\n(assert (not (= l{n - 1} r{n - 1})))\n(check-sat)\n"
  )
  return MicroCase(
      f"micro_egraph_diamond_{n}", "egraph_diamond", "QF_UF", f"N={n}", "unsat", smt2
  )


def _gen_simplex_sparse(n: int) -> MicroCase:
  decls = "\n".join(f"(declare-const x{i} Real)" for i in range(n))
  rows = ["(assert (<= x0 0.0))"]
  for i in range(n - 1):
    rows.append(f"(assert (<= (- x{i + 1} (* 2.0 x{i})) 0.0))")
  rows.append(f"(assert (>= x{n - 1} 1.0))")
  smt2 = "(set-logic QF_LRA)\n" + decls + "\n" + "\n".join(rows) + "\n(check-sat)\n"
  return MicroCase(
      f"micro_simplex_sparse_{n}", "simplex_sparse", "QF_LRA", f"N={n}", "unsat", smt2
  )


def _gen_simplex_dense(n: int) -> MicroCase:
  decls = "\n".join(f"(declare-const x{i} Real)" for i in range(n))
  k = min(n, 24)
  sum_terms = " ".join(f"(* {(j % 5) + 1}.0 x{j})" for j in range(k))
  rows = [f"(assert (<= x{j} 1.0))" for j in range(k)]
  rows.append(f"(assert (>= (+ {sum_terms}) {float(10 * k):.1f}))")
  smt2 = "(set-logic QF_LRA)\n" + decls + "\n" + "\n".join(rows) + "\n(check-sat)\n"
  return MicroCase(
      f"micro_simplex_dense_{n}", "simplex_dense", "QF_LRA", f"N={n}", "unsat", smt2
  )


def _gen_ord_cycle(n: int) -> MicroCase:
  decls = "\n".join(f"(declare-const x{i} Int)" for i in range(n))
  edges = [f"(assert (<= (- x{i} x{i + 1}) 1))" for i in range(n - 1)]
  edges.append(f"(assert (<= (- x{n - 1} x0) (- {n})))")
  smt2 = "(set-logic QF_IDL)\n" + decls + "\n" + "\n".join(edges) + "\n(check-sat)\n"
  return MicroCase(f"micro_ord_cycle_{n}", "ord_cycle", "QF_IDL", f"N={n}", "unsat", smt2)


def _gen_bb_tree(depth: int) -> MicroCase:
  decls = "\n".join(f"(declare-const x{i} Int)" for i in range(depth))
  bounds = "\n".join(f"(assert (and (<= 0 x{i}) (<= x{i} 1)))" for i in range(depth))
  twos = " ".join(f"(* 2 x{i})" for i in range(depth))
  smt2 = (
      "(set-logic QF_LIA)\n"
      + decls
      + "\n"
      + bounds
      + f"\n(assert (= (+ {twos}) 1))\n(check-sat)\n"
  )
  return MicroCase(f"micro_bb_tree_{depth}", "bb_tree", "QF_LIA", f"D={depth}", "unsat", smt2)


def _gen_bvpoly_ring(width: int, deg: int) -> MicroCase:
  decls = "\n".join(f"(declare-const x{i} (_ BitVec {width}))" for i in range(deg))
  lhs = "x0"
  rhs = "x0"
  for i in range(1, deg):
    lhs = f"(bvadd {lhs} (bvmul x{i} (bvadd x{i} (_ bv1 {width}))))"
    rhs = f"(bvadd (bvmul x{i} x{i}) (bvadd x{i} {rhs}))"
  smt2 = (
      "(set-logic QF_BV)\n"
      + decls
      + f"\n(assert (not (= {lhs} {rhs})))\n(check-sat)\n"
  )
  return MicroCase(
      f"micro_bvpoly_w{width}_d{deg}",
      "bvpoly_ring",
      "QF_BV",
      f"w={width},deg={deg}",
      "unsat",
      smt2,
  )


def _gen_chk_lrat(n: int) -> MicroCase:
  syms = [fca.SymRec(i, fca.SYM_FUN, 0, 0) for i in range(n)]
  nodes = [fca.NodeRec(fca.NOP_SYM_REF, fca.AR_SYMREF, 0, i, 0) for i in range(n)]
  neg_ids: list[int] = []
  for i in range(n):
    nid = len(nodes)
    nodes.append(fca.NodeRec(fca.NOP_NOT, fca.AR_INLINE1, 0, i, 0))
    neg_ids.append(nid)
  or_ids: list[int] = []
  for i in range(n - 1):
    oid = len(nodes)
    nodes.append(fca.NodeRec(fca.NOP_OR, fca.AR_INLINE2, 0, neg_ids[i], i + 1))
    or_ids.append(oid)
  false_id = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_BOOL_FALSE, fca.AR_INLINE0, 0, 0, 0))
  asserts = [0, *or_ids, neg_ids[n - 1]]
  prob = fca.ProbSpec(sorts=[fca.SortRec(0, fca.SORT_BOOL)], syms=syms, nodes=nodes, asserts=asserts).encode()

  lit_entries = [(i + 1, i) for i in range(n)]
  lm = fca.pad8_bytes(fca.encode_lit_map(lit_entries))
  dim_lines = [f"p cnf {n} {len(asserts)}", "1 0"]
  dim_lines.extend(f"-{i + 1} {i + 2} 0" for i in range(n - 1))
  dim_lines.append(f"-{n} 0")
  dim_raw = ("\n".join(dim_lines) + "\n").encode("ascii")
  dim = fca.pad8_bytes(dim_raw)
  hints = list(range(1, len(asserts) + 1))
  lrat = fca.encode_lrat([("a", len(asserts) + 1, [], hints)])
  steps = [fca.StepRec(fca.STEP_ASSUME, aid, (), (i,)) for i, aid in enumerate(asserts)]
  steps.append(
      fca.StepRec(
          fca.STEP_SUB_LRAT,
          false_id,
          tuple(range(len(asserts))),
          (0, n, len(lm), len(dim_raw), len(lm) + len(dim), len(lrat)),
      )
  )
  cert = fca.CertSpec(steps=steps, aux=lm + dim + fca.pad8_bytes(lrat)).encode()

  decls = "\n".join(f"(declare-const p{i} Bool)" for i in range(n))
  ors = "\n".join(f"(assert (or (not p{i}) p{i + 1}))" for i in range(n - 1))
  smt2 = f"(set-logic QF_BOOL)\n{decls}\n(assert p0)\n{ors}\n(assert (not p{n - 1}))\n(check-sat)\n"
  return MicroCase(f"micro_chk_lrat_{n}", "chk_lrat", "QF_BOOL", f"N={n}", "unsat", smt2, prob, cert)


def _gen_chk_cc01(n: int) -> MicroCase:
  syms = [fca.SymRec(i, fca.SYM_FUN, 0, 1, 0) for i in range(n)]
  syms.append(fca.SymRec(n, fca.SYM_FUN, 1, 1, 0))
  pool = [1, 2, 0, n, n - 1]
  nodes = [fca.NodeRec(fca.NOP_SYM_REF, fca.AR_SYMREF, 1, i, 0) for i in range(n)]
  fa0_id = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_SYM_APP, fca.AR_SYMAPP, 1, 1, 2))
  fan_id = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_SYM_APP, fca.AR_SYMAPP, 1, 3, 2))
  eq_ids: list[int] = []
  for i in range(n - 1):
    nid = len(nodes)
    nodes.append(fca.NodeRec(fca.NOP_EQ, fca.AR_INLINE2, 0, i, i + 1))
    eq_ids.append(nid)
  f_eq_id = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_EQ, fca.AR_INLINE2, 0, fa0_id, fan_id))
  diseq_id = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_NOT, fca.AR_INLINE1, 0, f_eq_id, 0))
  false_id = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_BOOL_FALSE, fca.AR_INLINE0, 0, 0, 0))
  asserts = [*eq_ids, diseq_id]
  prob = fca.ProbSpec(
      sorts=[fca.SortRec(0, fca.SORT_BOOL), fca.SortRec(1, fca.SORT_USORT, 0)],
      syms=syms,
      pool=pool,
      nodes=nodes,
      asserts=asserts,
  ).encode()

  cc_nodes = [(0, i, 0, 0) for i in range(n)]
  cc_nodes.append((1, n, 0, 0))
  cc_nodes.append((1, n, n - 1, 0))
  cc_blob = fca.encode_cc01(
      cc_nodes, [(i, i + 1) for i in range(n - 1)], [(n, n + 1)]
  )
  cc_pad = fca.pad8_bytes(cc_blob)
  cc_map = fca.u32s_to_bytes([*range(n), fa0_id, fan_id])
  steps = [fca.StepRec(fca.STEP_ASSUME, aid, (), (i,)) for i, aid in enumerate(asserts)]
  steps.append(
      fca.StepRec(
          fca.STEP_SUB_CC,
          false_id,
          tuple(range(len(asserts))),
          (0, len(cc_blob), len(cc_pad), n + 2),
      )
  )
  cert = fca.CertSpec(
      steps=steps, aux=cc_pad + fca.pad8_bytes(cc_map), scratch_bytes=16384
  ).encode()
  smt2 = _gen_egraph_chain(n).smt2.replace("a", "u")
  return MicroCase(f"micro_chk_cc01_{n}", "chk_cc01", "QF_UF", f"N={n}", "unsat", smt2, prob, cert)


def _gen_chk_lfk1(n: int) -> MicroCase:
  syms = [fca.SymRec(i, fca.SYM_FUN, 0, 1, 0) for i in range(n)]
  nodes = [fca.NodeRec(fca.NOP_SYM_REF, fca.AR_SYMREF, 1, i, 0) for i in range(n)]
  zero_id = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_REAL_LIT, fca.AR_LITERAL, 1, 0, 0))
  neg1_id = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_REAL_NEGOP, fca.AR_LITERAL, 1, 1, 0))
  asserts: list[int] = []
  hyps: list[tuple[int, list[tuple[int, int]]]] = []
  # 0 - x0 <= 0, x0 - x1 <= 0, ..., x_{n-2} - x_{n-1} <= 0, x_{n-1} + 1 <= 0
  aid = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_REAL_LE, fca.AR_INLINE2, 0, zero_id, 0))
  asserts.append(aid)
  hyps.append((0, [(1, -1), (0, 0)]))
  for i in range(n - 1):
    aid = len(nodes)
    nodes.append(fca.NodeRec(fca.NOP_REAL_LE, fca.AR_INLINE2, 0, i, i + 1))
    asserts.append(aid)
    hyps.append((0, [(i + 1, 1), (i + 2, -1)]))
  aid = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_REAL_LE, fca.AR_INLINE2, 0, n - 1, neg1_id))
  asserts.append(aid)
  hyps.append((0, [(n, 1), (0, 1)]))
  false_id = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_BOOL_FALSE, fca.AR_INLINE0, 0, 0, 0))

  prob = fca.ProbSpec(
      sorts=[fca.SortRec(0, fca.SORT_BOOL), fca.SortRec(1, fca.SORT_REAL)],
      syms=syms,
      lits=[0, 1],
      nodes=nodes,
      asserts=asserts,
  ).encode()
  lp = fca.encode_lfk1_prob(n + 1, hyps)
  lc = fca.encode_lfk1_cert_i64([1] * len(hyps))
  lp_pad, lc_pad = fca.pad8_bytes(lp), fca.pad8_bytes(lc)
  vmap = fca.u32s_to_bytes([1, 0, *range(n)])
  steps = [fca.StepRec(fca.STEP_ASSUME, aid, (), (i,)) for i, aid in enumerate(asserts)]
  steps.append(
      fca.StepRec(
          fca.STEP_SUB_LFK, false_id, tuple(range(len(asserts))), (0, len(lp), len(lp_pad), len(lc))
      )
  )
  cert = fca.CertSpec(steps=steps, aux=lp_pad + lc_pad + vmap, scratch_bytes=16384).encode()
  decls = "\n".join(f"(declare-const x{i} Real)" for i in range(n))
  rows = ["(assert (<= 0.0 x0))"] + [f"(assert (<= x{i} x{i + 1}))" for i in range(n - 1)]
  rows.append(f"(assert (<= x{n - 1} (- 1.0)))")
  smt2 = "(set-logic QF_LRA)\n" + decls + "\n" + "\n".join(rows) + "\n(check-sat)\n"
  return MicroCase(f"micro_chk_lfk1_{n}", "chk_lfk1", "QF_LRA", f"N={n}", "unsat", smt2, prob, cert)


def _gen_chk_ord1(n: int) -> MicroCase:
  syms = [fca.SymRec(i, fca.SYM_FUN, 0, 1, 0) for i in range(n)]
  nodes = [fca.NodeRec(fca.NOP_SYM_REF, fca.AR_SYMREF, 1, i, 0) for i in range(n)]
  k1_id = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_INT_POS, fca.AR_LITERAL, 1, 0, 1))
  kn_id = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_INT_NEG, fca.AR_LITERAL, 1, 1, 1))
  asserts: list[int] = []
  edges: list[tuple[int, int, int]] = []
  for i in range(n - 1):
    rhs_id = len(nodes)
    nodes.append(fca.NodeRec(fca.NOP_INT_ADD, fca.AR_INLINE2, 1, i + 1, k1_id))
    aid = len(nodes)
    nodes.append(fca.NodeRec(fca.NOP_INT_LE, fca.AR_INLINE2, 0, i, rhs_id))
    asserts.append(aid)
    edges.append((i, i + 1, 1))
  rhs_last = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_INT_ADD, fca.AR_INLINE2, 1, 0, kn_id))
  aid_last = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_INT_LE, fca.AR_INLINE2, 0, n - 1, rhs_last))
  asserts.append(aid_last)
  edges.append((n - 1, 0, -n))
  false_id = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_BOOL_FALSE, fca.AR_INLINE0, 0, 0, 0))

  prob = fca.ProbSpec(
      sorts=[fca.SortRec(0, fca.SORT_BOOL), fca.SortRec(1, fca.SORT_INT)],
      syms=syms,
      lits=[1, n],
      nodes=nodes,
      asserts=asserts,
  ).encode()
  op_blob = fca.encode_ord1_prob(n, edges)
  op_pad = fca.pad8_bytes(op_blob)
  vmap = fca.u32s_to_bytes([0, *range(n)])
  steps = [fca.StepRec(fca.STEP_ASSUME, aid, (), (i,)) for i, aid in enumerate(asserts)]
  steps.append(
      fca.StepRec(fca.STEP_SUB_LFK, false_id, tuple(range(len(asserts))), (0, len(op_blob), 0, 0), flags=1)
  )
  cert = fca.CertSpec(steps=steps, aux=op_pad + vmap, scratch_bytes=16384).encode()
  smt2 = _gen_ord_cycle(n).smt2
  return MicroCase(f"micro_chk_ord1_{n}", "chk_ord1", "QF_IDL", f"N={n}", "unsat", smt2, prob, cert)


def _gen_chk_bb(depth: int) -> MicroCase:
  seed = next(s for s in fca.build_valid_seeds() if s.name == "lia_bb")
  # Build a right-leaning split ladder of `depth` internal nodes ending in valid Farkas leaves.
  l_left = fca.encode_lfk1_prob(2, [(2, [(1, 2), (0, -1)]), (0, [(1, 1), (0, 0)])])
  l_right = fca.encode_lfk1_prob(2, [(2, [(1, 2), (0, -1)]), (0, [(1, -1), (0, 1)])])
  lc_l = fca.encode_lfk1_cert_i64([-1, 2])
  lc_r = fca.encode_lfk1_cert_i64([1, 2])
  vmap = fca.pad8_bytes(fca.u32s_to_bytes([0, 0, 0]))
  n_nodes = 2 * depth + 1
  payload = bytearray()
  tree_bytes_len = n_nodes * 24

  def append_leaf(lp: bytes, lc: bytes) -> tuple[int, int]:
    off_p = tree_bytes_len + len(payload)
    payload.extend(fca.pad8_bytes(lp))
    off_c = tree_bytes_len + len(payload)
    payload.extend(fca.pad8_bytes(lc))
    payload.extend(vmap)
    return off_p, off_c

  tree: list[tuple[int, int, int, int, int, int]] = []
  # Node 0 is left leaf (x <= 0), Node 1 is right leaf (x >= 1), cascaded through splits.
  op0, oc0 = append_leaf(l_left, lc_l)
  tree.append((0, op0, len(l_left), oc0, len(lc_l), 0))
  op1, oc1 = append_leaf(l_right, lc_r)
  tree.append((0, op1, len(l_right), oc1, len(lc_r), 0))
  cur = 1
  for d in range(depth):
    if d > 0:
      opl, ocl = append_leaf(l_left, lc_l)
      left_idx = len(tree)
      tree.append((0, opl, len(l_left), ocl, len(lc_l), 0))
    else:
      left_idx = 0
    tree.append((1, 0, 0, 0, left_idx, cur))
    cur = len(tree) - 1
  root_idx = cur
  cert = fca.CertSpec(
      steps=[fca.StepRec(fca.STEP_ASSUME, 4, (), (0,)), fca.StepRec(fca.STEP_SUB_LIA, 5, (0,), (0, len(tree), root_idx), flags=0)],
      aux=fca.encode_bb_tree(tree) + bytes(payload),
  ).encode()
  smt2 = "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (= (* 2 x) 1))\n(check-sat)\n"
  return MicroCase(f"micro_chk_bb_d{depth}", "chk_bb", "QF_LIA", f"D={depth}", "unsat", smt2, seed.prob, cert)


def _gen_chk_bvp1(deg: int) -> MicroCase:
  hyps = [[(1, 0, 0)] for _ in range(deg)]
  cof = [[(1, 0, 0)]]
  bp = fca.encode_bvp1_64_prob(64, 1, [], [], hyps)
  bc = fca.encode_bvp1_64_cert(cof)
  bp_pad, bc_pad = fca.pad8_bytes(bp), fca.pad8_bytes(bc)
  prob = fca.ProbSpec(
      sorts=[fca.SortRec(0, fca.SORT_BOOL), fca.SortRec(1, fca.SORT_BV, 64)],
      lits=[0, 1],
      nodes=[
          fca.NodeRec(fca.NOP_BV_LIT, fca.AR_LITERAL, 1, 1, 1),
          fca.NodeRec(fca.NOP_BV_LIT, fca.AR_LITERAL, 1, 0, 1),
          fca.NodeRec(fca.NOP_EQ, fca.AR_INLINE2, 0, 0, 1),
          fca.NodeRec(fca.NOP_BOOL_FALSE, fca.AR_INLINE0, 0, 0, 0),
      ],
      asserts=[2],
  ).encode()
  cert = fca.CertSpec(
      steps=[
          fca.StepRec(fca.STEP_ASSUME, 2, (), (0,)),
          fca.StepRec(fca.STEP_SUB_BVP, 3, (0,), (0, len(bp), len(bp_pad), len(bc))),
      ],
      aux=bp_pad + bc_pad + fca.u32s_to_bytes([0]),
      scratch_bytes=8192,
  ).encode()
  smt2 = f"(set-logic QF_BV)\n(assert (= (_ bv1 64) (_ bv0 64)))\n; deg={deg}\n(check-sat)\n"
  return MicroCase(f"micro_chk_bvp1_d{deg}", "chk_bvp1", "QF_BV", f"deg={deg}", "unsat", smt2, prob, cert)


def _gen_chk_dt() -> MicroCase:
  seed = next(s for s in fca.build_valid_seeds() if s.name == "dt_clash")
  smt2 = (
      "(set-logic QF_DT)\n"
      "(declare-datatype Nat ((Zero) (Succ (pred Nat))))\n"
      "(assert (= Zero (Succ Zero)))\n(check-sat)\n"
  )
  return MicroCase("micro_chk_dt", "chk_dt", "QF_DT", "clash=1", "unsat", smt2, seed.prob, seed.cert)


def _gen_chk_quant() -> MicroCase:
  seed = next(s for s in fca.build_valid_seeds() if s.name == "quant_inst")
  smt2 = (
      "(set-logic UF)\n(declare-fun P (Int) Bool)\n"
      "(assert (forall ((x Int)) (P x)))\n(assert (not (P 0)))\n(check-sat)\n"
  )
  return MicroCase("micro_chk_quant", "chk_quant", "UF", "inst=1", "unsat", smt2, seed.prob, seed.cert)


def generate_micro_suite() -> list[MicroCase]:
  """Generate all 45 deterministic parametric scalability & checker curves."""
  cases: list[MicroCase] = []
  for n in (100, 500, 2000, 8000, 20000):
    cases.append(_gen_egraph_chain(n))
  for n in (50, 200, 1000, 4000):
    cases.append(_gen_egraph_diamond(n))
  for n in (20, 60, 120, 240, 400):
    cases.append(_gen_simplex_sparse(n))
  for n in (20, 60, 120, 250):
    cases.append(_gen_simplex_dense(n))
  for n in (16, 64, 256, 1024):
    cases.append(_gen_ord_cycle(n))
  for d in (4, 6, 8, 10, 14):
    cases.append(_gen_bb_tree(d))
  for w, deg in ((8, 2), (16, 3), (32, 4), (64, 6)):
    cases.append(_gen_bvpoly_ring(w, deg))
  for n in (64, 512):
    cases.append(_gen_chk_lrat(n))
  for n in (50, 400):
    cases.append(_gen_chk_cc01(n))
  for n in (20, 120):
    cases.append(_gen_chk_lfk1(n))
  for n in (32, 256):
    cases.append(_gen_chk_ord1(n))
  for d in (2, 4):
    cases.append(_gen_chk_bb(d))
  for deg in (2, 4):
    cases.append(_gen_chk_bvp1(deg))
  cases.append(_gen_chk_dt())
  cases.append(_gen_chk_quant())
  return cases


def main(argv: Sequence[str] | None = None) -> int:
  ap = argparse.ArgumentParser(description="Generate Sundance scalability & checker micro suite")
  ap.add_argument("--out-dir", type=Path, default=None, help="Write .smt2 and .prob/.cert outputs")
  ap.add_argument("--verify-certs", action="store_true", help="Validate generated CPC1 binaries")
  args = ap.parse_args(argv)

  cases = generate_micro_suite()
  if args.verify_certs:
    for c in cases:
      if c.prob_bytes is not None and c.cert_bytes is not None:
        ok_p, rp = fca.validate_prob_bytes(c.prob_bytes)
        ok_c, rc = fca.validate_cert_bytes(c.prob_bytes, c.cert_bytes)
        ok_s, rs = fca.validate_cert_semantics(c.prob_bytes, c.cert_bytes)
        if not (ok_p and ok_c and ok_s):
          raise AssertionError(f"{c.case_id} invalid CPC1 pair: {(rp, rc, rs)}")

  if args.out_dir is not None:
    args.out_dir.mkdir(parents=True, exist_ok=True)
    manifest = []
    for c in cases:
      rel = Path("micro") / f"{c.case_id}.smt2"
      p = args.out_dir / rel
      p.parent.mkdir(parents=True, exist_ok=True)
      p.write_text(c.smt2, encoding="utf-8")
      row = {
          "id": c.case_id,
          "family": c.family,
          "theory": c.theory,
          "param": c.param,
          "expected_status": c.expected_status,
          "rel_path": str(rel),
          "smt2_sha256": hashlib.sha256(c.smt2.encode("utf-8")).hexdigest(),
      }
      if c.prob_bytes is not None and c.cert_bytes is not None:
        prob_rel = Path("micro") / f"{c.case_id}.prob"
        cert_rel = Path("micro") / f"{c.case_id}.cert"
        (args.out_dir / prob_rel).write_bytes(c.prob_bytes)
        (args.out_dir / cert_rel).write_bytes(c.cert_bytes)
        row["prob_rel"] = str(prob_rel)
        row["cert_rel"] = str(cert_rel)
      manifest.append(row)
    (args.out_dir / "micro_manifest.json").write_text(
        json.dumps({"total": len(manifest), "entries": manifest}, indent=2) + "\n", encoding="utf-8"
    )

  summary = {
      "total": len(cases),
      "solver_curves": sum(1 for c in cases if c.prob_bytes is None),
      "checker_curves": sum(1 for c in cases if c.prob_bytes is not None),
  }
  print(json.dumps(summary))
  return 0


if __name__ == "__main__":
  raise SystemExit(main())
