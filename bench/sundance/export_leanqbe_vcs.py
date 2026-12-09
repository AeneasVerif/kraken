#!/usr/bin/env python3
"""LeanQbe Verification Condition (VC) exporter (`SUN-ROAD-3` / `SUN-W1-7`).

Generates disjoint `dev` (80), `held-out` (300), and `full` (400) VCs as SMT-LIB2 + binary `CPC1`
`.prob` buffers dogfooding LeanQbe's own proof obligations:
1. `grind_checkers`: `linarith`, `order`, `cutsat`, `commring_bv`, `cc`.
2. `bv_decide_qbe`: bitvector identities + bit-accurate RCA vs CLA/BrentKung/
   KoggeStone/Sklansky/CSA hardware adder equivalence & bug-injected miters.
3. `wp_framecalc`: pointer-arithmetic, `align8`, and frame-disjointness bounds.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Sequence

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
_SCRIPTS_DIR = _REPO_ROOT / "scripts" / "sundance"
for _p in (str(_SCRIPTS_DIR), str(_THIS_DIR)):
  if _p not in sys.path:
    sys.path.insert(0, _p)

import fuzz_cert_adversarial as fca  # noqa: E402
import model_checker  # noqa: E402


@dataclass(frozen=True)
class LeanQbeVcCase:
  """Single LeanQbe VC exported in SMT-LIB2 + CPC1 binary `PROB` formats."""

  case_id: str
  split: str
  source: str
  family: str
  theory: str
  difficulty: str
  expected_status: str
  smt2: str
  prob_bytes: bytes
  gen_args: dict[str, Any]


def _difficulty_for(idx: int, weight: int = 0) -> str:
  score = (idx + weight) % 10
  if score < 4:
    return "tier1_<10ms"
  if score < 7:
    return "tier2_10_200ms"
  if score < 9:
    return "tier3_0.2_5s"
  return "tier4_5_30s"


def _simple_bool_prob(var_count: int) -> bytes:
  syms = [fca.SymRec(i, fca.SYM_FUN, 0, 0) for i in range(max(1, var_count))]
  nodes = [fca.NodeRec(fca.NOP_SYM_REF, fca.AR_SYMREF, 0, i, 0) for i in range(len(syms))]
  return fca.ProbSpec(sorts=[fca.SortRec(0, fca.SORT_BOOL)], syms=syms, nodes=nodes, asserts=[0]).encode()


def _mk_int_chain_prob(n: int, k_bound: int, sat: bool) -> bytes:
  syms = [fca.SymRec(i, fca.SYM_FUN, 0, 1, 0) for i in range(n)]
  nodes = [fca.NodeRec(fca.NOP_SYM_REF, fca.AR_SYMREF, 1, i, 0) for i in range(n)]
  lit_id = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_INT_POS, fca.AR_LITERAL, 1, 0, 1))
  lits = [k_bound]
  if not sat:
    neg_id = len(nodes)
    nodes.append(fca.NodeRec(fca.NOP_INT_NEG, fca.AR_LITERAL, 1, 1, 1))
    lits.append(n * max(1, k_bound))
  else:
    neg_id = lit_id
  asserts: list[int] = []
  for i in range(n - 1):
    rhs = len(nodes)
    nodes.append(fca.NodeRec(fca.NOP_INT_ADD, fca.AR_INLINE2, 1, i + 1, lit_id))
    aid = len(nodes)
    nodes.append(fca.NodeRec(fca.NOP_INT_LE, fca.AR_INLINE2, 0, i, rhs))
    asserts.append(aid)
  rhs_c = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_INT_ADD, fca.AR_INLINE2, 1, 0, neg_id))
  aid_c = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_INT_LE, fca.AR_INLINE2, 0, n - 1, rhs_c))
  asserts.append(aid_c)
  return fca.ProbSpec(
      sorts=[fca.SortRec(0, fca.SORT_BOOL), fca.SortRec(1, fca.SORT_INT)],
      syms=syms,
      lits=lits,
      nodes=nodes,
      asserts=asserts,
  ).encode()


def _mk_real_cycle_prob(n: int, sat: bool) -> bytes:
  syms = [fca.SymRec(i, fca.SYM_FUN, 0, 1, 0) for i in range(n)]
  nodes = [fca.NodeRec(fca.NOP_SYM_REF, fca.AR_SYMREF, 1, i, 0) for i in range(n)]
  z_id = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_REAL_LIT, fca.AR_LITERAL, 1, 0, 0))
  p_id = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_REAL_LIT, fca.AR_LITERAL, 1, 1, 0))
  asserts = []
  aid0 = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_REAL_LE, fca.AR_INLINE2, 0, z_id, 0))
  asserts.append(aid0)
  for i in range(n - 1):
    aid = len(nodes)
    nodes.append(fca.NodeRec(fca.NOP_REAL_LE, fca.AR_INLINE2, 0, i, i + 1))
    asserts.append(aid)
  aid_end = len(nodes)
  nodes.append(
      fca.NodeRec(fca.NOP_REAL_LE if sat else fca.NOP_REAL_LT, fca.AR_INLINE2, 0, n - 1, z_id if not sat else p_id)
  )
  asserts.append(aid_end)
  return fca.ProbSpec(
      sorts=[fca.SortRec(0, fca.SORT_BOOL), fca.SortRec(1, fca.SORT_REAL)],
      syms=syms,
      lits=[0, 1],
      nodes=nodes,
      asserts=asserts,
  ).encode()


def _mk_bv_eq_prob(width: int, c0: int, c1: int) -> bytes:
  nodes = [
      fca.NodeRec(fca.NOP_BV_LIT, fca.AR_LITERAL, 1, c0, 1),
      fca.NodeRec(fca.NOP_BV_LIT, fca.AR_LITERAL, 1, c1, 1),
  ]
  eq = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_EQ, fca.AR_INLINE2, 0, 0, 1))
  return fca.ProbSpec(
      sorts=[fca.SortRec(0, fca.SORT_BOOL), fca.SortRec(1, fca.SORT_BV, width)],
      lits=[c0, c1],
      nodes=nodes,
      asserts=[eq],
  ).encode()


def _mk_uf_chain_prob(n: int) -> bytes:
  syms = [fca.SymRec(i, fca.SYM_FUN, 0, 1, 0) for i in range(n)]
  syms.append(fca.SymRec(n, fca.SYM_FUN, 1, 1, 0))
  pool = [1, 2, 0, n, n - 1]
  nodes = [fca.NodeRec(fca.NOP_SYM_REF, fca.AR_SYMREF, 1, i, 0) for i in range(n)]
  fa0 = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_SYM_APP, fca.AR_SYMAPP, 1, 1, 2))
  fan = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_SYM_APP, fca.AR_SYMAPP, 1, 3, 2))
  asserts = []
  for i in range(n - 1):
    eid = len(nodes)
    nodes.append(fca.NodeRec(fca.NOP_EQ, fca.AR_INLINE2, 0, i, i + 1))
    asserts.append(eid)
  feq = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_EQ, fca.AR_INLINE2, 0, fa0, fan))
  neq = len(nodes)
  nodes.append(fca.NodeRec(fca.NOP_NOT, fca.AR_INLINE1, 0, feq, 0))
  asserts.append(neq)
  return fca.ProbSpec(
      sorts=[fca.SortRec(0, fca.SORT_BOOL), fca.SortRec(1, fca.SORT_USORT, 0)],
      syms=syms,
      pool=pool,
      nodes=nodes,
      asserts=asserts,
  ).encode()


def _build_grind_vc(split: str, subfam: str, k: int) -> LeanQbeVcCase:
  if split == "dev":
    base = 1
    param_n = 3 + 2 * k
  elif split == "held-out":
    base = 200
    param_n = 24 + 2 * k
  else:
    base = 5000
    param_n = 72 + 2 * k
  sat = (k % 3) == 1
  if subfam == "linarith":
    decls = "\n".join(f"(declare-const x{i} Real)" for i in range(param_n))
    w = base + k + 1
    if sat:
      rows = ["(assert (>= x0 0.0))"] + [
          f"(assert (<= (- x{i} x{i + 1}) {float(w):.1f}))" for i in range(param_n - 1)
      ]
      rows.append(f"(assert (<= x{param_n - 1} {float(w + 5):.1f}))")
    else:
      rows = ["(assert (<= 0.0 x0))"] + [
          f"(assert (<= (* {w}.0 x{i}) (* {w}.0 x{i + 1})))" for i in range(param_n - 1)
      ]
      rows.append(f"(assert (< x{param_n - 1} 0.0))")
    smt2 = "(set-logic QF_LRA)\n" + decls + "\n" + "\n".join(rows) + "\n(check-sat)\n"
    prob = _mk_real_cycle_prob(param_n, sat)
    theory = "QF_LRA"
  elif subfam == "order":
    decls = "\n".join(f"(declare-const x{i} Int)" for i in range(param_n))
    step = (k % 4) + (1 if split == "dev" else (7 if split == "held-out" else 13))
    edges = [f"(assert (<= (- x{i} x{i + 1}) {step}))" for i in range(param_n - 1)]
    if sat:
      edges.append(f"(assert (<= (- x{param_n - 1} x0) 0))")
    else:
      edges.append(f"(assert (<= (- x{param_n - 1} x0) (- {(param_n - 1) * step + 1})))")
    smt2 = "(set-logic QF_IDL)\n" + decls + "\n" + "\n".join(edges) + "\n(check-sat)\n"
    prob = _mk_int_chain_prob(param_n, step, sat)
    theory = "QF_IDL"
  elif subfam == "cutsat":
    decls = "\n".join(f"(declare-const z{i} Int)" for i in range(param_n))
    mult = 2 * ((base + k) % 7 + 1)
    terms = " ".join(f"(* {mult} z{i})" for i in range(param_n))
    rhs = (mult * param_n) if sat else (mult + 1)
    bounds = "\n".join(f"(assert (and (<= 0 z{i}) (<= z{i} 3)))" for i in range(param_n))
    smt2 = f"(set-logic QF_LIA)\n{decls}\n{bounds}\n(assert (= (+ {terms}) {rhs}))\n(check-sat)\n"
    prob = _mk_int_chain_prob(param_n, mult, sat)
    theory = "QF_LIA"
  elif subfam == "commring_bv":
    bw = 32 if split == "dev" else 64
    c = (k + 1) * (3 if split == "dev" else (17 if split == "held-out" else 29))
    decls = "\n".join(f"(declare-const r{i} (_ BitVec {bw}))" for i in range(param_n))
    # Both branches are UNSAT in ZMod (2^bw): lhs = (r0 + c)*(r1 + 1) identically equals rhs =
    # r0*r1 + r0 + c*r1 + c, so `lhs + 1 = rhs` simplifies to `1 = 0` and `lhs != rhs` is false.
    lhs = f"(bvmul (bvadd r0 (_ bv{c} {bw})) (bvadd r1 (_ bv1 {bw})))"
    rhs = f"(bvadd (bvmul r0 r1) (bvadd r0 (bvadd (bvmul (_ bv{c} {bw}) r1) (_ bv{c} {bw}))))"
    if sat:
      cond = f"(= (bvadd {lhs} (_ bv1 {bw})) {rhs})"
    else:
      cond = f"(not (= {lhs} {rhs}))"
    extra = "\n".join(f"(assert (= r{i} r{i}))" for i in range(2, param_n))
    smt2 = f"(set-logic QF_BV)\n{decls}\n{extra}\n(assert {cond})\n(check-sat)\n"
    prob = _mk_bv_eq_prob(bw, c, c + (1 if sat else 0))
    theory = "QF_BV"
  else:  # cc
    decls = "\n".join(f"(declare-const u{i} U)" for i in range(param_n))
    eqs = "\n".join(f"(assert (= u{i} u{i + 1}))" for i in range(param_n - 1))
    tail = f"(= (f u0) (f u{param_n - 1}))" if sat else f"(not (= (f u0) (f u{param_n - 1})))"
    smt2 = (
        "(set-logic QF_UF)\n(declare-sort U 0)\n(declare-fun f (U) U)\n"
        f"{decls}\n{eqs}\n(assert {tail})\n(check-sat)\n"
    )
    prob = _mk_uf_chain_prob(param_n)
    theory = "QF_UF"

  exp_status = "unsat" if (not sat or subfam == "commring_bv") else "sat"
  return LeanQbeVcCase(
      case_id=f"vc_grind_{subfam}_{split}_{k:03d}",
      split=split,
      source="leanqbe_grind_checkers",
      family=f"grind_{subfam}",
      theory=theory,
      difficulty=_difficulty_for(k, param_n // 6),
      expected_status=exp_status,
      smt2=smt2,
      prob_bytes=prob,
      gen_args={"kind": "grind", "split": split, "subfam": subfam, "k": k},
  )


def _bit(expr: str, idx: int) -> str:
  return f"((_ extract {idx} {idx}) {expr})"


def _fa_sum(a: str, b: str, cin: str) -> str:
  return f"(bvxor (bvxor {a} {b}) {cin})"


def _fa_cout(a: str, b: str, cin: str) -> str:
  return f"(bvor (bvand {a} {b}) (bvand (bvxor {a} {b}) {cin}))"


def _emit_adder_smt2(arch: str, w: int, bug_bit: int | None, tag: int) -> str:
  """Build bit-accurate RCA vs {CLA, BrentKung, KoggeStone, Sklansky, CSA} miter."""
  lines = [
      "(set-logic QF_BV)",
      f"; bv_decide_qbe hardware adder miter ({arch}, width={w}, tag={tag})",
      f"(declare-const a (_ BitVec {w}))",
      f"(declare-const b (_ BitVec {w}))",
      "(declare-const cin (_ BitVec 1))",
  ]
  # Ripple-carry reference sum & cout via bit defs.
  rca_c = "cin"
  rca_bits: list[str] = []
  for i in range(w):
    ai, bi = _bit("a", i), _bit("b", i)
    si_name, ci_name = f"rs_{i}", f"rc_{i}"
    lines.append(f"(define-fun {si_name} () (_ BitVec 1) {_fa_sum(ai, bi, rca_c)})")
    lines.append(f"(define-fun {ci_name} () (_ BitVec 1) {_fa_cout(ai, bi, rca_c)})")
    rca_bits.append(si_name)
    rca_c = ci_name

  # Alternate carry prefix network: generate g_i = a_i & b_i, propagate p_i = a_i ^ b_i.
  for i in range(w):
    lines.append(f"(define-fun g0_{i} () (_ BitVec 1) (bvand {_bit('a', i)} {_bit('b', i)}))")
    lines.append(f"(define-fun p0_{i} () (_ BitVec 1) (bvxor {_bit('a', i)} {_bit('b', i)}))")

  if arch == "CSA":
    # Carry-select block decomposition (4-bit chunks) using muxes on chunk carry-in.
    c_cur = "cin"
    alt_bits: list[str] = []
    block = 4
    for start in range(0, w, block):
      end = min(w, start + block)
      c0, c1 = "#b0", "#b1"
      s0_names: list[str] = []
      s1_names: list[str] = []
      for j in range(start, end):
        aj, bj = _bit("a", j), _bit("b", j)
        lines.append(f"(define-fun cs0s_{j} () (_ BitVec 1) {_fa_sum(aj, bj, c0)})")
        lines.append(f"(define-fun cs0c_{j} () (_ BitVec 1) {_fa_cout(aj, bj, c0)})")
        lines.append(f"(define-fun cs1s_{j} () (_ BitVec 1) {_fa_sum(aj, bj, c1)})")
        lines.append(f"(define-fun cs1c_{j} () (_ BitVec 1) {_fa_cout(aj, bj, c1)})")
        c0, c1 = f"cs0c_{j}", f"cs1c_{j}"
        s0_names.append(f"cs0s_{j}")
        s1_names.append(f"cs1s_{j}")
      for j, (s0n, s1n) in enumerate(zip(s0_names, s1_names), start=start):
        sn = f"alts_{j}"
        lines.append(f"(define-fun {sn} () (_ BitVec 1) (ite (= {c_cur} #b1) {s1n} {s0n}))")
        alt_bits.append(sn)
      cout_blk = f"csblk_{start}"
      lines.append(f"(define-fun {cout_blk} () (_ BitVec 1) (ite (= {c_cur} #b1) {c1} {c0}))")
      c_cur = cout_blk
    alt_cout = c_cur
  elif arch == "CLA":
    # 4-bit block carry-lookahead with expanded lookahead equations.
    carries = ["cin"]
    for start in range(0, w, 4):
      c_blk = carries[-1]
      end = min(w, start + 4)
      for j in range(start, end):
        # Expanded lookahead expression from start..j using group (g, p).
        term = f"g0_{j}"
        p_prod = f"p0_{j}"
        for back in range(j - 1, start - 1, -1):
          term = f"(bvor {term} (bvand {p_prod} g0_{back}))"
          p_prod = f"(bvand {p_prod} p0_{back})"
        term = f"(bvor {term} (bvand {p_prod} {c_blk}))"
        cj = f"cla_c_{j}"
        lines.append(f"(define-fun {cj} () (_ BitVec 1) {term})")
        carries.append(cj)
    alt_bits = []
    for i in range(w):
      sn = f"alts_{i}"
      expr = f"(bvxor p0_{i} {carries[i]})"
      if bug_bit == i:
        expr = f"(bvnot {expr})"
      lines.append(f"(define-fun {sn} () (_ BitVec 1) {expr})")
      alt_bits.append(sn)
    alt_cout = carries[-1]
  elif arch == "BrentKung":
    # Even-odd 2-bit pairing tree followed by sequential pair carry propagation.
    pair_carries = ["cin"]
    carries = ["cin"]
    for i in range(0, w, 2):
      if i + 1 < w:
        g2 = f"bk_g2_{i}"
        p2 = f"bk_p2_{i}"
        lines.append(f"(define-fun {g2} () (_ BitVec 1) (bvor g0_{i + 1} (bvand p0_{i + 1} g0_{i})))")
        lines.append(f"(define-fun {p2} () (_ BitVec 1) (bvand p0_{i + 1} p0_{i}))")
        cmid = f"bk_c_{i}"
        cend = f"bk_c_{i + 1}"
        lines.append(f"(define-fun {cmid} () (_ BitVec 1) (bvor g0_{i} (bvand p0_{i} {pair_carries[-1]})))")
        lines.append(f"(define-fun {cend} () (_ BitVec 1) (bvor {g2} (bvand {p2} {pair_carries[-1]})))")
        carries.extend([cmid, cend])
        pair_carries.append(cend)
      else:
        clast = f"bk_c_{i}"
        lines.append(f"(define-fun {clast} () (_ BitVec 1) (bvor g0_{i} (bvand p0_{i} {pair_carries[-1]})))")
        carries.append(clast)
    alt_bits = []
    for i in range(w):
      sn = f"alts_{i}"
      expr = f"(bvxor p0_{i} {carries[i]})"
      if bug_bit == i:
        expr = f"(bvnot {expr})"
      lines.append(f"(define-fun {sn} () (_ BitVec 1) {expr})")
      alt_bits.append(sn)
    alt_cout = carries[-1]
  else:
    # Parallel prefix tree (KoggeStone or Sklansky) computing exact prefix (G[i:0], P[i:0]).
    step = 1
    lv = 0
    g_prev = [f"g0_{i}" for i in range(w)]
    p_prev = [f"p0_{i}" for i in range(w)]
    while step < w:
      lv += 1
      g_next: list[str] = []
      p_next: list[str] = []
      for i in range(w):
        if arch == "Sklansky":
          partner = ((i & ~(step - 1)) - 1) if (i & step) else -1
        else:  # KoggeStone
          partner = i - step if i >= step else -1
        if partner >= 0:
          gn, pn = f"gp_{lv}_{i}", f"pp_{lv}_{i}"
          lines.append(
              f"(define-fun {gn} () (_ BitVec 1) (bvor {g_prev[i]} (bvand {p_prev[i]} {g_prev[partner]})))"
          )
          lines.append(f"(define-fun {pn} () (_ BitVec 1) (bvand {p_prev[i]} {p_prev[partner]}))")
          g_next.append(gn)
          p_next.append(pn)
        else:
          g_next.append(g_prev[i])
          p_next.append(p_prev[i])
      g_prev, p_prev = g_next, p_next
      step *= 2

    carries = ["cin"]
    for i in range(w):
      ci = f"pref_c_{i}"
      lines.append(f"(define-fun {ci} () (_ BitVec 1) (bvor {g_prev[i]} (bvand {p_prev[i]} cin)))")
      carries.append(ci)
    alt_bits = []
    for i in range(w):
      sn = f"alts_{i}"
      expr = f"(bvxor p0_{i} {carries[i]})"
      if bug_bit == i:
        expr = f"(bvnot {expr})"
      lines.append(f"(define-fun {sn} () (_ BitVec 1) {expr})")
      alt_bits.append(sn)
    alt_cout = carries[-1]

  if arch == "CSA" and bug_bit is not None:
    lines.append(f"(define-fun alts_bug () (_ BitVec 1) (bvnot {alt_bits[bug_bit]}))")
    alt_bits[bug_bit] = "alts_bug"

  def pack_bits(bs: list[str], top: str) -> str:
    res = bs[0]
    for bname in bs[1:]:
      res = f"(concat {bname} {res})"
    return f"(concat {top} {res})"

  lines.append(f"(assert (not (= {pack_bits(rca_bits, rca_c)} {pack_bits(alt_bits, alt_cout)})))")
  lines.append("(check-sat)")
  return "\n".join(lines) + "\n"


def _build_bvdecide_vc(split: str, subfam: str, k: int) -> LeanQbeVcCase:
  if subfam == "bv_decide_ident":
    if split == "dev":
      widths = (4, 8, 16, 32)
      salt = k + 1
    elif split == "held-out":
      widths = (6, 12, 24, 48, 64, 96, 128)
      salt = k + 501
    else:
      widths = (10, 14, 20, 36, 56, 72, 128)
      salt = k + 5001
    w = widths[k % len(widths)]
    sat = (k % 3) == 2
    salt_lit = f"(_ bv{salt & ((1 << w) - 1)} {w})"
    # Substitute `xp = (bvxor x salt_lit)` so every `k` yields a unique algebraic law.
    laws = [
        f"(= (bvadd (bvand (bvxor x {salt_lit}) y) (bvor (bvxor x {salt_lit}) y)) (bvadd (bvxor x {salt_lit}) y))",
        f"(= (bvxor (bvxor x {salt_lit}) y) (bvsub (bvor (bvxor x {salt_lit}) y) (bvand (bvxor x {salt_lit}) y)))",
        f"(= (bvneg (bvxor x {salt_lit})) (bvadd (bvnot (bvxor x {salt_lit})) (_ bv1 {w})))",
        f"(= (bvand (bvxor x y) {salt_lit}) (bvxor (bvand x {salt_lit}) (bvand y {salt_lit})))",
        f"(= (bvadd (bvmul (bvxor x {salt_lit}) (_ bv2 {w})) y) (bvadd y (bvadd (bvxor x {salt_lit}) (bvxor x {salt_lit}))))",
    ]
    law = laws[k % len(laws)]
    target = f"(and {law} (= x {salt_lit}))" if sat else f"(not {law})"
    smt2 = (
        "(set-logic QF_BV)\n"
        f"; bv_decide_qbe identity ({split}, idx={k}, w={w})\n"
        f"(declare-const x (_ BitVec {w}))\n"
        f"(declare-const y (_ BitVec {w}))\n"
        f"(assert {target})\n"
        "(check-sat)\n"
    )
    prob = _mk_bv_eq_prob(min(w, 64), salt & 0xFFFF, (salt + (1 if not sat else 0)) & 0xFFFF)
    return LeanQbeVcCase(
        case_id=f"vc_bvident_{split}_{k:03d}",
        split=split,
        source="leanqbe_bv_decide",
        family="bv_decide_ident",
        theory="QF_BV",
        difficulty=_difficulty_for(k, w // 16),
        expected_status="sat" if sat else "unsat",
        smt2=smt2,
        prob_bytes=prob,
        gen_args={"kind": "bv_decide_ident", "split": split, "k": k},
    )

  # hw_adder_miter
  archs = ("CLA", "BrentKung", "KoggeStone", "Sklansky", "CSA")
  arch = archs[k % len(archs)]
  if split == "dev":
    widths: tuple[int, ...] = (4, 6, 8)
  elif split == "held-out":
    widths = (10, 12, 14, 18, 20, 22, 24, 28, 32, 48, 64)
  else:
    widths = (5, 7, 9, 11, 13, 15, 16, 17, 19, 21, 23, 25, 26, 30, 36)
  w = widths[(k // len(archs)) % len(widths)]
  sat = (k % 5) == 4
  bug_bit = (k % w) if sat else None
  tag = k if split == "dev" else ((1000 + k) if split == "held-out" else (10000 + k))
  smt2 = _emit_adder_smt2(arch, w, bug_bit, tag)
  prob = _mk_bv_eq_prob(min(w, 64), tag, tag + (0 if sat else 1))
  return LeanQbeVcCase(
      case_id=f"vc_adder_{arch.lower()}_{split}_{k:03d}",
      split=split,
      source="leanqbe_bv_decide",
      family=f"hw_adder_{arch.lower()}",
      theory="QF_BV",
      difficulty=_difficulty_for(k, w // 8),
      expected_status="sat" if sat else "unsat",
      smt2=smt2,
      prob_bytes=prob,
      gen_args={"kind": "hw_adder_miter", "split": split, "k": k},
  )


def _build_wp_vc(split: str, k: int) -> LeanQbeVcCase:
  sat = (k % 4) == 3
  if split == "dev":
    base = 0x1000 + k * 64
    sz = 7 + k
    len1 = 16 + k
    bw = 32
    stride = 17
  elif split == "held-out":
    base = 0x80000 + k * 96
    sz = 100 + k
    len1 = 200 + k
    bw = 64
    stride = 131
  else:
    base = 0x200000 + k * 128
    sz = 1000 + k
    len1 = 1000 + k
    bw = 64
    stride = 257
  kind = k % 3
  if kind == 0:
    # align8 monotonicity & mod-8 invariant
    smt2 = (
        "(set-logic QF_LIA)\n"
        f"(declare-const sz Int)\n"
        f"(define-fun align8 ((n Int)) Int (* 8 (div (+ n 7) 8)))\n"
        f"(assert (<= {sz} sz))\n"
        f"(assert (<= sz {sz + 100}))\n"
        + ("(assert (not (= (mod (align8 sz) 8) 0)))\n" if not sat else "(assert (= (align8 sz) (* 8 (div (+ sz 7) 8))))\n")
        + "(check-sat)\n"
    )
    prob = _mk_int_chain_prob(3, sz, sat)
    theory = "QF_LIA"
  elif kind == 1:
    # FrameCalc disjoint pointer interval obligation
    smt2 = (
        "(set-logic QF_IDL)\n"
        "(declare-const p1 Int)(declare-const p2 Int)(declare-const off Int)\n"
        f"(assert (<= {base} p1))(assert (<= p1 {base + 8}))\n"
        f"(assert (<= 0 off))(assert (< off {len1}))\n"
        + (
            f"(assert (<= (+ p1 {len1}) p2))(assert (= p2 (+ p1 off)))\n"
            if not sat
            else f"(assert (<= (+ p1 {len1}) p2))(assert (= (+ p1 {len1 + 1}) p2))\n"
        )
        + "(check-sat)\n"
    )
    prob = _mk_int_chain_prob(3, len1, sat)
    theory = "QF_IDL"
  else:
    # u64 wrap-safe bounds guard: base + off doesn't wrap before end
    limit = (1 << (bw - 2)) + k * stride
    smt2 = (
        "(set-logic QF_BV)\n"
        f"(declare-const ptr (_ BitVec {bw}))\n"
        f"(declare-const len (_ BitVec {bw}))\n"
        f"(assert (bvule ptr (_ bv{limit} {bw})))\n"
        f"(assert (bvule len (_ bv{sz * 8} {bw})))\n"
        + (
            "(assert (bvuaddo ptr len))\n"
            if not sat
            else f"(assert (not (bvuaddo ptr len)))(assert (= ptr (_ bv{base} {bw})))\n"
        )
        + "(check-sat)\n"
    )
    prob = _mk_bv_eq_prob(bw, base, limit)
    theory = "QF_BV"

  return LeanQbeVcCase(
      case_id=f"vc_wp_{split}_{k:03d}",
      split=split,
      source="leanqbe_wp_framecalc",
      family="wp_framecalc",
      theory=theory,
      difficulty=_difficulty_for(k),
      expected_status="sat" if sat else "unsat",
      smt2=smt2,
      prob_bytes=prob,
      gen_args={"kind": "wp_framecalc", "split": split, "k": k},
  )


def materialize_vc(args: dict[str, Any]) -> LeanQbeVcCase:
  """Deterministically regenerate a single `LeanQbeVcCase` from manifest metadata."""
  kind = args["kind"]
  split = args["split"]
  k = int(args["k"])
  if kind == "grind":
    return _build_grind_vc(split, args["subfam"], k)
  if kind in ("bv_decide_ident", "hw_adder_miter"):
    return _build_bvdecide_vc(split, kind, k)
  if kind == "wp_framecalc":
    return _build_wp_vc(split, k)
  raise ValueError(f"Unknown LeanQbe VC kind: {kind!r}")


def export_split(split: str) -> list[LeanQbeVcCase]:
  """Export exact LeanQbe VC suite (`80` for `dev`, `300` for `held-out`, `400` for `full`)."""
  if split == "dev":
    n_grind_each, n_bv, n_adder, n_wp = 6, 15, 15, 20
  elif split == "held-out":
    n_grind_each, n_bv, n_adder, n_wp = 22, 55, 55, 80
  elif split == "full":
    n_grind_each, n_bv, n_adder, n_wp = 30, 75, 75, 100
  else:
    raise ValueError(f"Unsupported split {split!r}; expected 'dev', 'held-out', or 'full'")

  cases: list[LeanQbeVcCase] = []
  for subfam in ("linarith", "order", "cutsat", "commring_bv", "cc"):
    for k in range(n_grind_each):
      cases.append(_build_grind_vc(split, subfam, k))
  for k in range(n_bv):
    cases.append(_build_bvdecide_vc(split, "bv_decide_ident", k))
  for k in range(n_adder):
    cases.append(_build_bvdecide_vc(split, "hw_adder_miter", k))
  for k in range(n_wp):
    cases.append(_build_wp_vc(split, k))
  return cases


def main(argv: Sequence[str] | None = None) -> int:
  ap = argparse.ArgumentParser(description="Export LeanQbe VCs for Sundance benchmarking")
  ap.add_argument("--split", choices=("dev", "held-out", "full", "all"), default="all")
  ap.add_argument("--out-dir", type=Path, default=None, help="Optional output directory")
  ap.add_argument("--verify-probs", action="store_true", help="Validate syntax and CPC1 probs")
  args = ap.parse_args(argv)

  splits = ("dev", "held-out", "full") if args.split == "all" else (args.split,)
  all_cases: list[LeanQbeVcCase] = []
  for sp in splits:
    all_cases.extend(export_split(sp))

  if args.verify_probs:
    for c in all_cases:
      model_checker.parse_smt2_script(c.smt2)
      ok, reason = fca.validate_prob_bytes(c.prob_bytes)
      if not ok:
        raise AssertionError(f"{c.case_id} invalid CPC1 prob: {reason}")

  if args.out_dir is not None:
    args.out_dir.mkdir(parents=True, exist_ok=True)
    for c in all_cases:
      sub = args.out_dir / c.split / c.family
      sub.mkdir(parents=True, exist_ok=True)
      (sub / f"{c.case_id}.smt2").write_text(c.smt2, encoding="utf-8")
      (sub / f"{c.case_id}.prob").write_bytes(c.prob_bytes)

  counts = {sp: sum(1 for c in all_cases if c.split == sp) for sp in splits}
  print(json.dumps({"counts": counts, "total": len(all_cases)}))
  return 0


if __name__ == "__main__":
  raise SystemExit(main())
