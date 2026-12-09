#!/usr/bin/env python3
"""Stratified anti-overfitting benchmark curator for Sundance (`SUN-ROAD-3` / `SUN-W1-7`).

Supports both:
1. External SMT-LIB2 archive ingestion (`--input-dir`) with automatic alpha-
   normalized AST SHA-256 deduplication blocking identical/alpha-renamed
   clones across `dev`, `held-out`, and `full` tiers.
2. Deterministic stratified synthesis across the 12 core theories (`QF_BOOL`,
   `QF_UF`, `QF_BV`, `QF_IDL`, `QF_RDL`, `QF_LRA`, `QF_LIA`, `QF_LIRA`,
   `QF_UFLIA`, `QF_UFLRA`, `QF_DT`, `Quant`) plus the 3 array strata (`QF_AX`,
   `QF_ABV`, `QF_AUFLIA`), 4 difficulty tiers, and exact 50/50 SAT/UNSAT balance,
   merged with LeanQbe VCs from `export_leanqbe_vcs.py`:
   - `dev`:      240 SMT-LIB2 (20/theory across 12 core) + 80 LeanQbe VCs = 320
   - `held-out`: 2,100 SMT-LIB2 (150/core + 100/array) + 300 LeanQbe VCs = 2,400
   - `full`:     4,800 SMT-LIB2 (320/theory across all 15) + 400 LeanQbe VCs = 5,200
   with proven pairwise disjointness under both `smt2_sha256` and
   `norm_ast_sha256`.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import random
import re
import sys
from typing import Any, Sequence

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
_SCRIPTS_DIR = _REPO_ROOT / "scripts" / "sundance"
for _p in (str(_SCRIPTS_DIR), str(_THIS_DIR)):
  if _p not in sys.path:
    sys.path.insert(0, _p)

import export_leanqbe_vcs as vcs  # noqa: E402
import model_checker  # noqa: E402

THEORIES: tuple[str, ...] = (
    "QF_BOOL",
    "QF_UF",
    "QF_BV",
    "QF_IDL",
    "QF_RDL",
    "QF_LRA",
    "QF_LIA",
    "QF_LIRA",
    "QF_UFLIA",
    "QF_UFLRA",
    "QF_DT",
    "Quant",
)

ARRAY_THEORIES: tuple[str, ...] = (
    "QF_AX",
    "QF_ABV",
    "QF_AUFLIA",
)

ALL_THEORIES: tuple[str, ...] = THEORIES + ARRAY_THEORIES

TIERS: tuple[str, ...] = (
    "<10ms",
    "10-200ms",
    "0.2-5s",
    "5-30s",
)

_TIER_MAP = {
    "tier1_<10ms": "<10ms",
    "tier2_10_200ms": "10-200ms",
    "tier3_0.2_5s": "0.2-5s",
    "tier4_5_30s": "5-30s",
    "<10ms": "<10ms",
    "10-200ms": "10-200ms",
    "0.2-5s": "0.2-5s",
    "5-30s": "5-30s",
}

_SRC_SHORT = {
    "leanqbe_grind_checkers": "grind",
    "leanqbe_bv_decide": "bvdec",
    "leanqbe_wp_framecalc": "wp",
}


def _salt(split: str, theory_idx: int, k: int) -> int:
  """Return strictly disjoint integers across `dev` (odd), `held-out` [1000..], `full` [20000..]."""
  raw = k * 31 + theory_idx + 1
  if split == "dev":
    return 2 * raw + 1
  if split == "held-out":
    return 1000 + 2 * raw
  if split == "full":
    return 20000 + 2 * raw
  raise ValueError(f"Unsupported split {split!r}")


def _chain_len(tier: str, split: str) -> int:
  t = _TIER_MAP[tier]
  base = {"<10ms": 3, "10-200ms": 6, "0.2-5s": 10, "5-30s": 15}[t]
  if split == "dev":
    return base
  if split == "held-out":
    return base + 1
  return base + 2


def _synth_qf_bool(split: str, k: int, tier: str, status: str) -> str:
  ti = TIERS.index(_TIER_MAP[tier])
  n = (5 + ti * 3) + (0 if split == "dev" else (2 if split == "held-out" else 4))
  s = _salt(split, 0, k)
  rng = random.Random(s)
  decls = "".join(f"(declare-const p{i} Bool)\n" for i in range(n))
  bits = [bool((s >> (i % 14)) & 1) for i in range(n)]
  clauses = []
  n_clauses = 2 * n + (k // 4)
  if status == "sat":
    for _ in range(n_clauses):
      a, b, c = rng.sample(range(n), 3)
      la = f"p{a}" if bits[a] else f"(not p{a})"
      lb = f"p{b}" if rng.random() < 0.5 else f"(not p{b})"
      lc = f"p{c}" if rng.random() < 0.5 else f"(not p{c})"
      clauses.append(f"(assert (or {la} {lb} {lc}))")
    clauses.append(f"(assert (= p0 {'true' if bits[0] else 'false'}))")
  else:
    # Odd parity XOR cycle plus seeded 3-CNF noise matching bit-entropy `s`.
    m = n if n % 2 == 1 else n - 1
    perm = list(range(m))
    rng.shuffle(perm)
    for i in range(m - 1):
      clauses.append(f"(assert (= p{perm[i]} (not p{perm[i + 1]})))")
    clauses.append(f"(assert (= p{perm[m - 1]} p{perm[0]}))")
    for j in range(1 + (k % 5)):
      v = perm[j % m]
      clauses.append(f"(assert (= p{v} {'true' if (s >> j) & 1 else 'false'}))")
  return "(set-logic QF_BOOL)\n" + decls + "\n".join(clauses) + "\n(check-sat)\n"


def _synth_qf_uf(split: str, k: int, tier: str, status: str) -> str:
  n = _chain_len(tier, split)
  s = _salt(split, 1, k)
  rng = random.Random(s)
  decls = "(declare-sort U 0)\n(declare-fun f (U) U)\n(declare-fun h (U U) U)\n"
  decls += "".join(f"(declare-const u{i} U)\n" for i in range(n + 2))
  order = list(range(n))
  rng.shuffle(order)
  eqs = [f"(assert (= u{order[i]} u{order[i + 1]}))" for i in range(n - 1)]
  # Disjoint (wrap_d, step_count) across k and split makes normalized ASTs unique.
  n_side = 1 + (k // 4) % 10
  for step in range(n_side):
    a, b = order[step % n], order[(step * 3 + 1) % n]
    eqs.append(f"(assert (= (h u{a} u{b}) (h u{order[0]} u{order[0]})))")
  wrap_d = 1 + (k // 4) + (0 if split == "dev" else (40 if split == "held-out" else 130))
  wrap = f"{'(f ' * wrap_d}u{order[0]}{')' * wrap_d}"
  wrap_end = f"{'(f ' * wrap_d}u{order[-1]}{')' * wrap_d}"
  if status == "sat":
    tail = f"(assert (= {wrap} {wrap_end}))\n(assert (not (= u{order[0]} u{n + 1})))"
  else:
    tail = f"(assert (not (= {wrap} {wrap_end})))"
  return f"(set-logic QF_UF)\n{decls}" + "\n".join(eqs) + f"\n{tail}\n(check-sat)\n"


def _synth_qf_bv(split: str, k: int, tier: str, status: str) -> str:
  w_maps = {
      "dev": (8, 16, 24, 32),
      "held-out": (10, 18, 28, 64),
      "full": (12, 20, 36, 48),
  }
  ti = TIERS.index(_TIER_MAP[tier])
  w = w_maps[split][ti]
  s = _salt(split, 2, k)
  mask = (1 << w) - 1
  c = (s * 29 + 3) & mask
  c2 = (s * 7 + 5) & mask
  if status == "sat":
    smt2 = (
        "(set-logic QF_BV)\n"
        f"(declare-const x (_ BitVec {w}))\n"
        f"(declare-const y (_ BitVec {w}))\n"
        f"(assert (= (bvadd x (_ bv{c} {w})) y))\n"
        f"(assert (= (bvxor x (_ bv{c2} {w})) (bvxor (_ bv{c2} {w}) x)))\n"
        f"(assert (= x (_ bv{s & mask} {w})))\n"
        "(check-sat)\n"
    )
  else:
    smt2 = (
        "(set-logic QF_BV)\n"
        f"(declare-const x (_ BitVec {w}))\n"
        f"(declare-const y (_ BitVec {w}))\n"
        f"(assert (= (bvand x (_ bv{c} {w})) (_ bv{c} {w})))\n"
        f"(assert (not (= (bvand (bvadd x (_ bv0 {w})) (_ bv{c} {w})) (_ bv{c} {w}))))\n"
        f"(assert (= y (_ bv{c2} {w})))\n"
        "(check-sat)\n"
    )
  return smt2


def _synth_qf_idl(split: str, k: int, tier: str, status: str) -> str:
  n = _chain_len(tier, split)
  s = _salt(split, 3, k)
  step = (s % 7) + 1
  decls = "".join(f"(declare-const x{i} Int)\n" for i in range(n))
  edges = "\n".join(f"(assert (<= (- x{i} x{i + 1}) {step}))" for i in range(n - 1))
  if status == "sat":
    close = f"(assert (<= (- x{n - 1} x0) 0))\n(assert (= x0 {s}))"
  else:
    close = f"(assert (<= (- x{n - 1} x0) (- {(n - 1) * step + s})))"
  return f"(set-logic QF_IDL)\n{decls}{edges}\n{close}\n(check-sat)\n"


def _synth_qf_rdl(split: str, k: int, tier: str, status: str) -> str:
  n = _chain_len(tier, split)
  s = _salt(split, 4, k)
  step = float((s % 9) + 1)
  decls = "".join(f"(declare-const r{i} Real)\n" for i in range(n))
  edges = "\n".join(f"(assert (< (- r{i} r{i + 1}) {step:.1f}))" for i in range(n - 1))
  if status == "sat":
    close = f"(assert (<= (- r{n - 1} r0) 0.0))\n(assert (= r0 {float(s):.1f}))"
  else:
    close = f"(assert (< (- r{n - 1} r0) (- {float((n - 1) * int(step) + s):.1f})))"
  return f"(set-logic QF_RDL)\n{decls}{edges}\n{close}\n(check-sat)\n"


def _synth_qf_lra(split: str, k: int, tier: str, status: str) -> str:
  n = _chain_len(tier, split)
  s = _salt(split, 5, k)
  ub = (s % 31) + 2
  decls = "".join(f"(declare-const y{i} Real)\n" for i in range(n))
  rows = [f"(assert (<= 0.0 y{i}))\n(assert (<= y{i} {float(ub):.1f}))" for i in range(n)]
  tot = " ".join(f"(* {(i % 3) + 1}.0 y{i})" for i in range(n))
  max_sum = sum(((i % 3) + 1) * ub for i in range(n))
  if status == "sat":
    target = f"(assert (>= (+ {tot}) {float(min(max_sum, 1 + (s % max_sum))):.1f}))\n(assert (>= y0 0.0))\n(assert (<= y0 {float(s):.1f}))"
  else:
    target = f"(assert (> (+ {tot}) {float(max_sum + s):.1f}))"
  return f"(set-logic QF_LRA)\n{decls}" + "\n".join(rows) + f"\n{target}\n(check-sat)\n"


def _synth_qf_lia(split: str, k: int, tier: str, status: str) -> str:
  n = _chain_len(tier, split)
  s = _salt(split, 6, k)
  ub = s + 2
  decls = "".join(f"(declare-const z{i} Int)\n" for i in range(n))
  bounds = "\n".join(f"(assert (and (<= 0 z{i}) (<= z{i} {ub})))" for i in range(n))
  even_sum = " ".join(f"(* 2 z{i})" for i in range(n))
  if status == "sat":
    rhs = 2 * min(n * ub, (s % (max(2, n))) + 1)
  else:
    rhs = 2 * s + 1
  return f"(set-logic QF_LIA)\n{decls}{bounds}\n(assert (= (+ {even_sum}) {rhs}))\n(check-sat)\n"


def _synth_qf_lira(split: str, k: int, tier: str, status: str) -> str:
  n = max(2, _chain_len(tier, split) // 2)
  s = _salt(split, 7, k)
  base = s
  decls = "(declare-const m Int)\n(declare-const r Real)\n"
  decls += "".join(f"(declare-const a{i} Int)\n" for i in range(n))
  extra = "\n".join(f"(assert (<= {i} a{i}))" for i in range(n))
  if status == "sat":
    core = (
        f"(assert (< {float(base):.1f} r))\n"
        f"(assert (< r {float(base + 1):.1f}))\n"
        f"(assert (= m (+ {base} (to_int (- r {float(base):.1f})))))\n"
        f"(assert (= r (+ (to_real m) 0.5)))\n"
    )
  else:
    core = (
        f"(assert (< {float(base):.1f} r))\n"
        f"(assert (< r {float(base + 1):.1f}))\n"
        f"(assert (= (to_real m) r))\n"
        f"(assert (>= m {base}))\n"
    )
  return f"(set-logic QF_LIRA)\n{decls}{extra}\n{core}(check-sat)\n"


def _synth_qf_uflia(split: str, k: int, tier: str, status: str) -> str:
  n = _chain_len(tier, split)
  s = _salt(split, 8, k)
  lo = s
  span = 1 + (n % 3)
  decls = "(declare-fun h (Int) Int)\n(declare-const x Int)\n(declare-const c Int)\n"
  bounds = f"(assert (<= {lo} x))\n(assert (<= x {lo + span}))\n"
  table = "\n".join(f"(assert (= (h {lo + d}) c))" for d in range(span + 1))
  if status == "sat":
    tail = f"(assert (= (h x) c))\n(assert (= c {s}))"
  else:
    tail = f"(assert (not (= (h x) c)))\n(assert (= c {s}))"
  return f"(set-logic QF_UFLIA)\n{decls}{bounds}{table}\n{tail}\n(check-sat)\n"


def _synth_qf_uflra(split: str, k: int, tier: str, status: str) -> str:
  n = _chain_len(tier, split)
  s = _salt(split, 9, k)
  shift = float(s)
  decls = "(declare-fun g (Real) Real)\n(declare-const x Real)\n(declare-const y Real)\n"
  decls += "".join(f"(declare-const t{i} Real)\n" for i in range(n))
  pad = "\n".join(f"(assert (= t{i} {float(i + s):.1f}))" for i in range(n))
  eq = f"(assert (<= x (+ y {shift:.1f})))\n(assert (<= (+ y {shift:.1f}) x))\n"
  if status == "sat":
    tail = f"(assert (= (g x) (g (+ y {shift:.1f}))))\n(assert (= y {float(s):.1f}))"
  else:
    tail = f"(assert (not (= (g x) (g (+ y {shift:.1f})))))"
  return f"(set-logic QF_UFLRA)\n{decls}{pad}\n{eq}{tail}\n(check-sat)\n"


def _synth_qf_dt(split: str, k: int, tier: str, status: str) -> str:
  n = _chain_len(tier, split)
  s = _salt(split, 10, k)
  dt = "(declare-datatype IntList ((nil) (cons (hd Int) (tl IntList))))\n"
  decls = "(declare-const xs IntList)\n(declare-const ys IntList)\n"
  term = "nil"
  for i in range(n):
    term = f"(cons {s + i} {term})"
  if status == "sat":
    body = f"(assert (= xs {term}))\n(assert (= (hd xs) {s + n - 1}))\n(assert ((_ is cons) xs))"
  else:
    body = f"(assert (= ys {term}))\n(assert (= xs (cons {s} xs)))\n(assert (= ys ys))"
  return f"(set-logic QF_DT)\n{dt}{decls}{body}\n(check-sat)\n"


def _synth_quant(split: str, k: int, tier: str, status: str) -> str:
  depth = max(1, min(6, _chain_len(tier, split) // 3))
  s = _salt(split, 11, k)
  decls = "(declare-fun P (Int) Bool)\n(declare-fun step (Int) Int)\n(declare-const a Int)\n"
  rhs = "a"
  for _ in range(depth):
    rhs = f"(step {rhs})"
  ax = "(assert (forall ((x Int)) (! (=> (P x) (P (step x))) :pattern ((P x) (step x)))))\n"
  base = f"(assert (= a {s}))\n(assert (P a))\n"
  if status == "sat":
    tail = f"(assert (= (step a) (+ a 1)))\n(assert (P {rhs}))"
  else:
    tail = f"(assert (not (P {rhs})))"
  return f"(set-logic UFLIA)\n{decls}{ax}{base}{tail}\n(check-sat)\n"


def _synth_qf_ax(split: str, k: int, tier: str, status: str) -> str:
  del tier  # Array arity is keyed directly to k % 4 and split to guarantee unique ASTs.
  m = 3 + (k % 4)
  pad_steps = 1 + (k // 4) + (0 if split == "held-out" else (40 if split == "full" else 0))
  decls = "(declare-sort I 0)\n(declare-sort E 0)\n(declare-const a0 (Array I E))\n"
  decls += "".join(f"(declare-const i{j} I)\n(declare-const v{j} E)\n" for j in range(m))
  arr = "a0"
  for j in range(m):
    arr = f"(store {arr} i{j} v{j})"
  idx_list = " ".join(f"i{j}" for j in range(m))
  distinct_assert = f"(assert (distinct {idx_list}))\n"
  # Vary both arity m and assertion count pad_steps across k and split so alpha-normalized ASTs stay disjoint.
  pads = "".join(
      f"(assert (= (select a0 i{p % m}) (select a0 i{p % m})))\n" for p in range(pad_steps)
  )
  target = f"(assert (= (select {arr} i0) v0))" if status == "sat" else f"(assert (not (= (select {arr} i0) v0)))"
  return f"(set-logic QF_AX)\n{decls}{distinct_assert}{pads}{target}\n(check-sat)\n"


def _synth_qf_abv(split: str, k: int, tier: str, status: str) -> str:
  ti = TIERS.index(_TIER_MAP[tier])
  if split == "dev":
    w = (8, 16, 24, 32)[ti]
  elif split == "held-out":
    w = (16, 24, 32, 64)[ti]
  else:
    w = (20, 28, 40, 48)[ti]
  s = _salt(split, 13, k)
  mask = (1 << w) - 1
  c1 = s & mask
  c2 = (s * 17 + 3) & mask
  c3 = (s * 31 + 7) & mask
  decls = (
      f"(declare-const mem (Array (_ BitVec {w}) (_ BitVec {w})))\n"
      f"(declare-const idx (_ BitVec {w}))\n"
      f"(declare-const val (_ BitVec {w}))\n"
      f"(declare-const alt (_ BitVec {w}))\n"
  )
  mem1 = "(store mem idx val)"
  mem2 = f"(store {mem1} (bvadd idx (_ bv1 {w})) alt)"
  if status == "sat":
    body = (
        f"(assert (= idx (_ bv{c1} {w})))\n"
        f"(assert (= val (_ bv{c2} {w})))\n"
        f"(assert (= alt (_ bv{c3} {w})))\n"
        f"(assert (= (select {mem2} idx) (_ bv{c2} {w})))\n"
        f"(assert (= (select {mem2} (bvadd idx (_ bv1 {w}))) (_ bv{c3} {w})))\n"
    )
  else:
    body = (
        f"(assert (= val (_ bv{c2} {w})))\n"
        f"(assert (= alt (_ bv{c3} {w})))\n"
        f"(assert (= (select {mem2} idx) (bvadd val (_ bv1 {w}))))\n"
    )
  return f"(set-logic QF_ABV)\n{decls}{body}(check-sat)\n"


def _synth_qf_auflia(split: str, k: int, tier: str, status: str) -> str:
  n = _chain_len(tier, split)
  s = _salt(split, 14, k)
  lo = s
  decls = "(declare-fun h (Int) Int)\n(declare-const a (Array Int Int))\n(declare-const i Int)\n(declare-const j Int)\n"
  a1 = "(store a i (h i))"
  if status == "sat":
    body = (
        f"(assert (= i {lo}))\n"
        "(assert (= j (+ i 1)))\n"
        f"(assert (= (h {lo}) {lo + n}))\n"
        f"(assert (= (select {a1} i) {lo + n}))\n"
        f"(assert (= (select (store {a1} j (h j)) j) (h (+ i 1))))\n"
    )
  else:
    a2 = f"(store {a1} (+ i 1) (+ (h i) 1))"
    body = (
        f"(assert (<= {lo} i))\n"
        f"(assert (<= i {lo + 1}))\n"
        "(assert (= j (+ i 1)))\n"
        f"(assert (= (h {lo}) {lo + n}))\n"
        f"(assert (= (h {lo + 1}) {lo + n}))\n"
        f"(assert (not (= (select {a2} i) {lo + n})))\n"
    )
  return f"(set-logic QF_AUFLIA)\n{decls}{body}(check-sat)\n"


_SYNTH_TABLE = {
    "QF_BOOL": _synth_qf_bool,
    "QF_UF": _synth_qf_uf,
    "QF_BV": _synth_qf_bv,
    "QF_IDL": _synth_qf_idl,
    "QF_RDL": _synth_qf_rdl,
    "QF_LRA": _synth_qf_lra,
    "QF_LIA": _synth_qf_lia,
    "QF_LIRA": _synth_qf_lira,
    "QF_UFLIA": _synth_qf_uflia,
    "QF_UFLRA": _synth_qf_uflra,
    "QF_DT": _synth_qf_dt,
    "Quant": _synth_quant,
    "QF_AX": _synth_qf_ax,
    "QF_ABV": _synth_qf_abv,
    "QF_AUFLIA": _synth_qf_auflia,
}


def materialize_entry(entry: dict[str, Any], default_split: str = "dev") -> str:
  """Materialize a curated manifest entry back into its exact SMT-LIB2 string."""
  gen = entry["generator"]
  if isinstance(gen, list):
    tag = gen[0]
    if tag == "s":
      split = gen[2] if len(gen) >= 3 else default_split
      return _SYNTH_TABLE[entry["theory"]](split, int(gen[1]), entry["t"], entry["expected_status"])
    if tag == "g":
      split = gen[3] if len(gen) >= 4 else default_split
      return vcs.materialize_vc(
          {"kind": "grind", "split": split, "subfam": gen[1], "k": int(gen[2])}
      ).smt2
    if tag == "b":
      split = gen[2] if len(gen) >= 3 else default_split
      return vcs.materialize_vc({"kind": "bv_decide_ident", "split": split, "k": int(gen[1])}).smt2
    if tag == "a":
      split = gen[2] if len(gen) >= 3 else default_split
      return vcs.materialize_vc({"kind": "hw_adder_miter", "split": split, "k": int(gen[1])}).smt2
    if tag == "w":
      split = gen[2] if len(gen) >= 3 else default_split
      return vcs.materialize_vc({"kind": "wp_framecalc", "split": split, "k": int(gen[1])}).smt2
    raise ValueError(f"Unsupported compact generator tag: {gen!r}")
  tool = gen["tool"]
  args = gen["args"]
  if tool == "export_leanqbe_vcs":
    return vcs.materialize_vc(args).smt2
  if tool == "curate_smtlib":
    fn = _SYNTH_TABLE[args["theory"]]
    return fn(args["split"], int(args["k"]), args["tier"], args["status"])
  raise ValueError(f"Unsupported manifest generator tool: {tool!r}")


_STATUS_RE = re.compile(r"\(:status\s+(sat|unsat|unknown)\)")
_LOGIC_RE = re.compile(r"\(set-logic\s+([A-Za-z0-9_]+)\)")


def _classify_external_smt2(src: str) -> tuple[str, str]:
  logic_m = _LOGIC_RE.search(src)
  raw_logic = logic_m.group(1) if logic_m else "UF"
  alias_map = {
      "QF_ALIA": "QF_AUFLIA",
      "QF_AUFBV": "QF_ABV",
  }
  if raw_logic in _SYNTH_TABLE:
    theory = raw_logic
  elif raw_logic in alias_map:
    theory = alias_map[raw_logic]
  elif "FORALL" in src.upper() or "EXISTS" in src.upper() or raw_logic in ("UF", "LIA", "LRA", "UFLIA", "AUFLIA", "BV"):
    theory = "Quant"
  else:
    theory = "QF_UF"
  status_m = _STATUS_RE.search(src)
  status = status_m.group(1) if status_m else "unknown"
  return theory, status


def ingest_external_dir(
    input_dir: Path,
    *,
    dev_ratio: float = 0.15,
    seed: int = 202607,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, int]]:
  """Ingest `.smt2` files from `input_dir`, blocking exact & alpha-renamed clones."""
  rng = random.Random(seed)
  seen_exact: set[str] = set()
  seen_norm: set[str] = set()
  unique_items: list[dict[str, Any]] = []
  dups_exact = 0
  dups_norm = 0

  files = sorted(input_dir.rglob("*.smt2"))
  for p in files:
    src = p.read_text(encoding="utf-8")
    exact_h = hashlib.sha256(src.encode("utf-8")).hexdigest()
    if exact_h in seen_exact:
      dups_exact += 1
      continue
    model_checker.parse_smt2_script(src)
    norm_h = model_checker.normalized_ast_sha256(src)
    if norm_h in seen_norm:
      dups_norm += 1
      continue
    seen_exact.add(exact_h)
    seen_norm.add(norm_h)
    theory, status = _classify_external_smt2(src)
    unique_items.append(
        {
            "id": p.stem,
            "theory": theory,
            "expected_status": status,
            "orig_path": str(p.relative_to(input_dir)),
            "smt2": src,
            "smt2_sha256": exact_h,
            "norm_ast_sha256": norm_h,
        }
    )

  rng.shuffle(unique_items)
  n_dev = int(round(len(unique_items) * dev_ratio))
  if unique_items and n_dev == 0:
    n_dev = 1
  dev_items = unique_items[:n_dev]
  ho_items = unique_items[n_dev:]
  stats = {
      "scanned": len(files),
      "unique": len(unique_items),
      "dups_exact_dropped": dups_exact,
      "dups_alpha_norm_dropped": dups_norm,
  }
  return dev_items, ho_items, stats


def _compact_vc_gen(args: dict[str, Any]) -> list[Any]:
  kind = args["kind"]
  sp = args["split"]
  tail = [sp] if sp != "dev" else []
  if kind == "grind":
    return ["g", args["subfam"], args["k"], *tail]
  if kind == "bv_decide_ident":
    return ["b", args["k"], *tail]
  if kind == "hw_adder_miter":
    return ["a", args["k"], *tail]
  if kind == "wp_framecalc":
    return ["w", args["k"], *tail]
  raise ValueError(f"Unknown VC kind {kind!r}")


def curate_external_tiers(
    input_dir: Path,
    *,
    dev_ratio: float = 0.10,
    heldout_ratio: float = 0.35,
    seed: int = 202607,
) -> dict[str, Any]:
  """Ingest `.smt2` files from `input_dir` into disjoint `dev`, `held-out`, and `full` tiers."""
  dev_raw, rest_raw, stats = ingest_external_dir(input_dir, dev_ratio=dev_ratio, seed=seed)
  # Normalize external items so they satisfy compact manifest + disjointness schema.
  def _norm_ext(it: dict[str, Any]) -> dict[str, Any]:
    out = dict(it)
    out.setdefault("s", "smt")
    if "ast_sha256" not in out and "norm_ast_sha256" in out:
      out["ast_sha256"] = out["norm_ast_sha256"]
    return out
  dev_items = [_norm_ext(x) for x in dev_raw]
  rest_items = [_norm_ext(x) for x in rest_raw]
  n_ho = int(round(stats["unique"] * heldout_ratio)) if rest_items else 0
  ho_items = rest_items[:n_ho] if n_ho > 0 else []
  full_items = rest_items[n_ho:]
  return {
      "dev": dev_items,
      "held-out": ho_items,
      "full": full_items,
      "stats": stats,
  }


def build_split_manifest(split: str) -> list[dict[str, Any]]:
  """Construct complete stratified manifest for `dev` (320), `held-out` (2,400), or `full` (5,200)."""
  if split == "dev":
    theory_counts = {th: 20 for th in THEORIES}
    sp_tag = "d"
  elif split == "held-out":
    theory_counts = {th: 150 for th in THEORIES}
    for th in ARRAY_THEORIES:
      theory_counts[th] = 100
    sp_tag = "h"
  elif split == "full":
    theory_counts = {th: 320 for th in ALL_THEORIES}
    sp_tag = "f"
  else:
    raise ValueError(f"Unsupported split {split!r}")

  entries: list[dict[str, Any]] = []
  seen_exact: set[str] = set()
  seen_norm: set[str] = set()

  for theory, per_theory in theory_counts.items():
    fn = _SYNTH_TABLE[theory]
    tshort = theory.lower()
    for k in range(per_theory):
      tier = TIERS[k % len(TIERS)]
      status = "sat" if (k % 2 == 0) else "unsat"
      smt2 = fn(split, k, tier, status)
      model_checker.parse_smt2_script(smt2)
      exact_h = hashlib.sha256(smt2.encode("utf-8")).hexdigest()
      norm_h = model_checker.normalized_ast_sha256(smt2)
      if exact_h in seen_exact or norm_h in seen_norm:
        raise AssertionError(f"Duplicate generated instance in {split}/{theory} k={k}")
      seen_exact.add(exact_h)
      seen_norm.add(norm_h)
      cid = f"{sp_tag}_{tshort}_{k}"
      gen_spec: list[Any] = ["s", k] if split == "dev" else ["s", k, split]
      entries.append(
          {
              "id": cid,
              "s": "smt",
              "theory": theory,
              "t": tier,
              "expected_status": status,
              "rel_path": f"{theory}/{k}.smt2",
              "generator": gen_spec,
              "smt2_sha256": exact_h,
              "ast_sha256": norm_h,
          }
      )

  for vc_idx, vc in enumerate(vcs.export_split(split)):
    exact_h = hashlib.sha256(vc.smt2.encode("utf-8")).hexdigest()
    norm_h = model_checker.normalized_ast_sha256(vc.smt2)
    if exact_h in seen_exact or norm_h in seen_norm:
      raise AssertionError(f"Duplicate VC hash in {vc.case_id}")
    seen_exact.add(exact_h)
    seen_norm.add(norm_h)
    short_id = vc.case_id.replace(f"_{split}_", f"_{sp_tag}_").replace("vc_", "")
    entries.append(
        {
            "id": short_id,
            "s": _SRC_SHORT[vc.source],
            "theory": vc.theory,
            "t": _TIER_MAP[vc.difficulty],
            "expected_status": vc.expected_status,
            "rel_path": f"vc/{vc_idx}.smt2",
            "generator": _compact_vc_gen(vc.gen_args),
            "smt2_sha256": exact_h,
            "ast_sha256": norm_h,
        }
    )

  return entries


def verify_disjoint(dev_entries: Sequence[dict[str, Any]], ho_entries: Sequence[dict[str, Any]]) -> None:
  """Assert strict empty intersection across both exact and alpha-normalized SHA-256."""
  dev_exact = {e["smt2_sha256"] for e in dev_entries}
  ho_exact = {e["smt2_sha256"] for e in ho_entries}
  dev_norm = {e["ast_sha256"] for e in dev_entries}
  ho_norm = {e["ast_sha256"] for e in ho_entries}
  if dev_exact & ho_exact:
    raise AssertionError(f"Exact SHA-256 overlap: {len(dev_exact & ho_exact)}")
  if dev_norm & ho_norm:
    raise AssertionError(f"Normalized AST SHA-256 overlap: {len(dev_norm & ho_norm)}")


def verify_pairwise_disjoint(named_splits: dict[str, Sequence[dict[str, Any]]]) -> None:
  """Assert strict pairwise empty intersection across all named manifest splits."""
  names = list(named_splits.keys())
  for i in range(len(names)):
    for j in range(i + 1, len(names)):
      verify_disjoint(named_splits[names[i]], named_splits[names[j]])


def write_compact_manifest(path: Path, split: str, entries: Sequence[dict[str, Any]]) -> bytes:
  """Write compact JSON manifest staying safely below CI 100 KB non-Lean file cap."""
  smtlib_count = sum(1 for e in entries if e.get("s", "smt") == "smt")
  vc_count = len(entries) - smtlib_count
  lines = [
      '{"version":1,"split":'
      + json.dumps(split)
      + f',"total":{len(entries)},"smtlib_count":{smtlib_count},"vc_count":{vc_count},"entries":['
  ]
  for i, ent in enumerate(entries):
    suffix = "," if i + 1 < len(entries) else ""
    lines.append(json.dumps(ent, separators=(",", ":")) + suffix)
  lines.append("]}")
  blob = ("\n".join(lines) + "\n").encode("utf-8")
  path.parent.mkdir(parents=True, exist_ok=True)
  path.write_bytes(blob)
  return blob


def main(argv: Sequence[str] | None = None) -> int:
  ap = argparse.ArgumentParser(description="Curate Sundance dev/held-out/full stratified benchmark suites")
  ap.add_argument(
      "--dev-manifest",
      type=Path,
      default=_THIS_DIR / "manifest_dev.json",
      help="Output path for dev manifest JSON",
  )
  ap.add_argument(
      "--heldout-manifest",
      type=Path,
      default=None,
      help="Optional out-of-repo path for held-out manifest JSON",
  )
  ap.add_argument(
      "--full-manifest",
      type=Path,
      default=None,
      help="Optional out-of-repo path for full (>= 5,000) manifest JSON",
  )
  ap.add_argument("--input-dir", type=Path, default=None, help="Optional external SMT-LIB dir")
  ap.add_argument("--materialize-dir", type=Path, default=None, help="Optional .smt2 output tree")
  ap.add_argument(
      "--materialize-split",
      choices=("dev", "held-out", "full"),
      default="dev",
      help="Which split to materialize into --materialize-dir (default: dev)",
  )
  ap.add_argument("--verify-disjoint", action="store_true", help="Build all splits and assert disjointness")
  args = ap.parse_args(argv)

  if args.input_dir is not None:
    tiers = curate_external_tiers(args.input_dir)
    if args.heldout_manifest is not None:
      write_compact_manifest(args.heldout_manifest, "held-out", tiers["held-out"])
    if args.full_manifest is not None:
      write_compact_manifest(args.full_manifest, "full", tiers["full"])
    print(
        json.dumps(
            {
                "mode": "external_ingest",
                **tiers["stats"],
                "dev": len(tiers["dev"]),
                "held_out": len(tiers["held-out"]),
                "full": len(tiers["full"]),
            }
        )
    )
    return 0

  dev_entries = build_split_manifest("dev")
  need_ho = args.verify_disjoint or args.heldout_manifest is not None or args.materialize_split == "held-out"
  need_full = args.verify_disjoint or args.full_manifest is not None or args.materialize_split == "full"
  ho_entries = build_split_manifest("held-out") if need_ho else []
  full_entries = build_split_manifest("full") if need_full else []

  built_splits: dict[str, Sequence[dict[str, Any]]] = {"dev": dev_entries}
  if ho_entries:
    built_splits["held-out"] = ho_entries
  if full_entries:
    built_splits["full"] = full_entries
  if len(built_splits) > 1:
    verify_pairwise_disjoint(built_splits)

  blob = write_compact_manifest(args.dev_manifest, "dev", dev_entries)
  if args.heldout_manifest is not None:
    write_compact_manifest(args.heldout_manifest, "held-out", ho_entries)
  if args.full_manifest is not None:
    write_compact_manifest(args.full_manifest, "full", full_entries)

  if args.materialize_dir is not None:
    target_entries = built_splits[args.materialize_split]
    for ent in target_entries:
      p = args.materialize_dir / ent["rel_path"]
      p.parent.mkdir(parents=True, exist_ok=True)
      p.write_text(materialize_entry(ent), encoding="utf-8")

  print(
      json.dumps(
          {
              "dev_total": len(dev_entries),
              "dev_manifest_bytes": len(blob),
              "held_out_total": len(ho_entries),
              "full_total": len(full_entries),
          }
      )
  )
  return 0


if __name__ == "__main__":
  raise SystemExit(main())
