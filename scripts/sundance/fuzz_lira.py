#!/usr/bin/env python3
"""Deterministic seeded QF_LIA/QF_LRA/QF_LIRA fuzzer targeting Sundance LIRA edges.

Covers:
- Strict vs non-strict QDelta bounds (<=, <, >=, >) on Int and Real
- Multi-limb (>2^62 / >128-bit) coefficients, denominators & >18-digit decimals
- Degenerate pivoting / Bland anti-cycling (Klee-Minty / cycling LP)
- Deep B&B integer infeasibility (2x + 4y = 1, tilted parallelograms, Cooper
  thin bands, mixed to_real / to_int / is_int / abs / ite)
- ORD1 negative cycles vs Int/Real strict diff-logic traps (x - y < 1)
- Boute Euclidean div/mod across all 4 sign quadrants, div/mod by 0, divisible
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import random
import sys
from typing import Sequence

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

import diff_oracle  # noqa: E402

FuzzCase = diff_oracle.FuzzCase


def _smt_int(n: int) -> str:
    return str(n) if n >= 0 else f"(- {-n})"


def _smt_real(q: Fraction) -> str:
    if q.denominator == 1:
        v = q.numerator
        return f"{v}.0" if v >= 0 else f"(- {-v}.0)"
    num = abs(q.numerator)
    body = f"(/ {num}.0 {q.denominator}.0)"
    return body if q.numerator >= 0 else f"(- {body})"


def _make_qdelta_case(idx: int, rng: random.Random) -> FuzzCase:
    is_int = idx % 2 == 0
    logic = "QF_LIA" if is_int else "QF_LRA"
    sort_name = "Int" if is_int else "Real"
    k = rng.randint(-50, 50)
    if idx % 4 == 0:
        # UNSAT strict/non-strict QDelta boundary: x <= k and x > k (Int/Real)
        lit = _smt_int(k) if is_int else _smt_real(Fraction(k, 3))
        smt2 = (
            f"(set-logic {logic})\n"
            f"(declare-const x {sort_name})\n"
            f"(assert (<= x {lit}))\n"
            f"(assert (> x {lit}))\n"
            "(check-sat)\n"
        )
        return FuzzCase(f"lira_qdelta_{idx}", logic, "qdelta_strict", "unsat", smt2)
    if idx % 4 == 1:
        # Real open interval (SAT) vs Int same interval (UNSAT): k < x < k + 1
        lo, hi = _smt_real(Fraction(k)), _smt_real(Fraction(k + 1))
        val = Fraction(2 * k + 1, 2)
        smt2 = (
            "(set-logic QF_LRA)\n"
            "(declare-const x Real)\n"
            f"(assert (< {lo} x))\n"
            f"(assert (< x {hi}))\n"
            "(check-sat)\n"
        )
        model = f"(model (define-fun x () Real {_smt_real(val)}))\n"
        return FuzzCase(f"lira_qdelta_{idx}", "QF_LRA", "qdelta_strict", "sat", smt2, model)
    if idx % 4 == 2:
        # Int strict gap: x > k and x < k + 1 -> UNSAT via Int tightening
        smt2 = (
            "(set-logic QF_LIA)\n"
            "(declare-const x Int)\n"
            f"(assert (> x {_smt_int(k)}))\n"
            f"(assert (< x {_smt_int(k + 1)}))\n"
            "(check-sat)\n"
        )
        return FuzzCase(f"lira_qdelta_{idx}", "QF_LIA", "qdelta_strict", "unsat", smt2)
    # Real SAT with strict lower + non-strict upper and negated <=
    v = Fraction(k * 7 + 1, 7)
    smt2 = (
        "(set-logic QF_LRA)\n"
        "(declare-const x Real)\n"
        f"(assert (not (<= x {_smt_real(Fraction(k))})))\n"
        f"(assert (<= x {_smt_real(Fraction(k + 1))}))\n"
        "(check-sat)\n"
    )
    model = f"(model (define-fun x () Real {_smt_real(v)}))\n"
    return FuzzCase(f"lira_qdelta_{idx}", "QF_LRA", "qdelta_strict", "sat", smt2, model)


def _make_bignum_case(idx: int, rng: random.Random) -> FuzzCase:
    big = (1 << 66) + rng.randrange(1, 1 << 40)
    big_dec = f"{(1 << 70) + idx}.125"
    if idx % 3 == 0:
        # >64-bit integer + multi-limb BigInt equality (SAT)
        smt2 = (
            "(set-logic QF_LIA)\n"
            "(declare-const x Int)\n"
            "(declare-const y Int)\n"
            f"(assert (= (- (* {big} x) (* {big - 1} y)) 1))\n"
            f"(assert (>= x 0))\n"
            "(check-sat)\n"
        )
        model = (
            "(model\n"
            "  (define-fun x () Int 1)\n"
            "  (define-fun y () Int 1)\n"
            ")\n"
        )
        return FuzzCase(f"lira_big_{idx}", "QF_LIA", "bignum_multilimb", "sat", smt2, model)
    if idx % 3 == 1:
        # >18-digit decimal precision regression (Parser truncation guard!)
        # If truncated after 18 digits, x == big_dec could collide with floor/truncated prefix.
        hi_dec = f"{(1 << 70) + idx}.12500000000000000009"
        smt2 = (
            "(set-logic QF_LRA)\n"
            "(declare-const x Real)\n"
            f"(assert (< {big_dec} x))\n"
            f"(assert (< x {hi_dec}))\n"
            "(check-sat)\n"
        )
        mid = Fraction(hi_dec) - Fraction(1, 10 ** 22)
        model = f"(model (define-fun x () Real {_smt_real(mid)}))\n"
        return FuzzCase(f"lira_bigdec_{idx}", "QF_LRA", "bignum_decimal", "sat", smt2, model)
    # Multi-limb Farkas UNSAT: c * x <= -1 and c * x >= 1
    smt2 = (
        "(set-logic QF_LRA)\n"
        "(declare-const x Real)\n"
        f"(assert (<= (* {big_dec} x) (- 1.0)))\n"
        f"(assert (>= (* {big_dec} x) 1.0))\n"
        "(check-sat)\n"
    )
    return FuzzCase(f"lira_bigunsat_{idx}", "QF_LRA", "bignum_multilimb", "unsat", smt2)


def _make_bland_cycling_case(idx: int, rng: random.Random) -> FuzzCase:
    # Degenerate Klee-Minty / cycling LP tableau (3..6 vars)
    dim = 3 + (idx % 4)
    decls = "\n".join(f"(declare-const x{i} Real)" for i in range(dim))
    bounds = [f"(assert (>= x{i} 0.0))" for i in range(dim)]
    for i in range(dim):
        lhs_terms = [f"(* {2 ** (i - j + 1)}.0 x{j})" for j in range(i)] + [f"x{i}"]
        lhs = f"(+ {' '.join(lhs_terms)})" if len(lhs_terms) > 1 else lhs_terms[0]
        rhs = f"{5 ** (i + 1)}.0"
        bounds.append(f"(assert (<= {lhs} {rhs}))")
    if idx % 2 == 0:
        # Feasible corner
        smt2 = (
            "(set-logic QF_LRA)\n"
            f"{decls}\n"
            + "\n".join(bounds)
            + f"\n(assert (>= x{dim - 1} {5 ** dim - 1}.0))\n(check-sat)\n"
        )
        mlines = ["(model"]
        for i in range(dim - 1):
            mlines.append(f"  (define-fun x{i} () Real 0.0)")
        mlines.append(f"  (define-fun x{dim - 1} () Real {5 ** dim}.0)")
        mlines.append(")")
        return FuzzCase(
            f"lira_km_{idx}", "QF_LRA", "bland_cycling", "sat", smt2, "\n".join(mlines)
        )
    # Infeasible bound exceeding Klee-Minty upper bound
    smt2 = (
        "(set-logic QF_LRA)\n"
        f"{decls}\n"
        + "\n".join(bounds)
        + f"\n(assert (> x{dim - 1} {5 ** dim}.0))\n(check-sat)\n"
    )
    return FuzzCase(f"lira_km_{idx}", "QF_LRA", "bland_cycling", "unsat", smt2)


def _make_bb_and_lira_ops_case(idx: int, rng: random.Random) -> FuzzCase:
    kind = idx % 4
    if kind == 0:
        # Deep parity/B&B infeasibility: 2x + 4y = 2m + 1
        rhs = 2 * rng.randint(1, 20) + 1
        smt2 = (
            "(set-logic QF_LIA)\n"
            "(declare-const x Int)\n"
            "(declare-const y Int)\n"
            f"(assert (= (+ (* 2 x) (* 4 y)) {rhs}))\n"
            "(check-sat)\n"
        )
        return FuzzCase(f"lira_bb_{idx}", "QF_LIA", "bb_infeasible", "unsat", smt2)
    if kind == 1:
        # Mixed LIRA: to_real(x) = r and 0 < r < 1 (UNSAT)
        k = rng.randint(-10, 10)
        smt2 = (
            "(set-logic QF_LIRA)\n"
            "(declare-const x Int)\n"
            "(declare-const r Real)\n"
            "(assert (= (to_real x) r))\n"
            f"(assert (< {k}.0 r))\n"
            f"(assert (< r {k + 1}.0))\n"
            "(check-sat)\n"
        )
        return FuzzCase(f"lira_mix_{idx}", "QF_LIRA", "lira_to_real", "unsat", smt2)
    if kind == 2:
        # LIRA to_int / is_int / abs / ite (SAT with exact Fraction model)
        r_val = Fraction(rng.randint(-15, 15) * 2 + 1, 2)
        k_val = int(r_val.__floor__())
        smt2 = (
            "(set-logic QF_LIRA)\n"
            "(declare-const r Real)\n"
            "(declare-const k Int)\n"
            "(declare-const b Bool)\n"
            "(assert (= k (to_int r)))\n"
            "(assert (= b (is_int r)))\n"
            "(assert (not b))\n"
            "(assert (= (ite (< r 0.0) (- r) r) (abs r)))\n"
            f"(assert (= r {_smt_real(r_val)}))\n"
            "(check-sat)\n"
        )
        model = (
            "(model\n"
            f"  (define-fun r () Real {_smt_real(r_val)})\n"
            f"  (define-fun k () Int {_smt_int(k_val)})\n"
            "  (define-fun b () Bool false)\n"
            ")\n"
        )
        return FuzzCase(f"lira_ops_{idx}", "QF_LIRA", "to_int_is_int_abs_ite", "sat", smt2, model)
    # Cooper thin band: 2 <= x <= k-1, k*y <= (k+1)*x, (k+1)*x - 1 <= k*y (UNSAT)
    k = 4 + (idx % 4)
    smt2 = (
        "(set-logic QF_LIA)\n"
        "(declare-const x Int)\n"
        "(declare-const y Int)\n"
        "(assert (>= x 2))\n"
        f"(assert (<= x {k - 1}))\n"
        f"(assert (<= (* {k} y) (* {k + 1} x)))\n"
        f"(assert (<= (- (* {k + 1} x) 1) (* {k} y)))\n"
        "(check-sat)\n"
    )
    return FuzzCase(f"lira_cooper_{idx}", "QF_LIA", "bb_infeasible", "unsat", smt2)


def _make_ord_and_divmod_case(idx: int, rng: random.Random) -> FuzzCase:
    if idx % 2 == 0:
        # ORD1 negative cycle (UNSAT) vs tight SAT cycle
        n = 4 + (idx % 5)
        decls = "\n".join(f"(declare-const x{i} Int)" for i in range(n))
        if idx % 4 == 0:
            edges = [f"(assert (<= (- x{i} x{i + 1}) 1))" for i in range(n - 1)]
            edges.append(f"(assert (<= (- x{n - 1} x0) (- {n})))")
            smt2 = "(set-logic QF_IDL)\n" + decls + "\n" + "\n".join(edges) + "\n(check-sat)\n"
            return FuzzCase(f"lira_ord_{idx}", "QF_IDL", "ord_neg_cycle", "unsat", smt2)
        edges = [f"(assert (< (- x{i} x{i + 1}) 2))" for i in range(n - 1)]
        edges.append(f"(assert (<= (- x{n - 1} x0) 0))")
        smt2 = "(set-logic QF_IDL)\n" + decls + "\n" + "\n".join(edges) + "\n(check-sat)\n"
        mlines = ["(model"] + [f"  (define-fun x{i} () Int 0)" for i in range(n)] + [")"]
        return FuzzCase(
            f"lira_ord_{idx}", "QF_IDL", "ord_sat_cycle", "sat", smt2, "\n".join(mlines)
        )

    # Euclidean div/mod across all 4 sign quadrants + divisible + div by 0
    quads = ((7, 3), (-7, 3), (7, -3), (-7, -3))
    a, b = quads[(idx // 2) % 4]
    q = a // b if b > 0 else -(a // (-b))
    r = a % abs(b)
    if idx % 3 == 0:
        # Uninterpretedness at divisor 0: must not assume a/0 = 0 globally
        smt2 = (
            "(set-logic QF_LIA)\n"
            "(declare-const a Int)\n"
            "(declare-const z Int)\n"
            "(assert (= z 0))\n"
            f"(assert (= (div a z) (div {_smt_int(a)} 0)))\n"
            f"(assert (= a {_smt_int(a)}))\n"
            "(check-sat)\n"
        )
        model = (
            "(model\n"
            f"  (define-fun a () Int {_smt_int(a)})\n"
            "  (define-fun z () Int 0)\n"
            ")\n"
        )
        return FuzzCase(f"lira_div0_{idx}", "QF_LIA", "euclidean_div_mod", "sat", smt2, model)

    smt2 = (
        "(set-logic QF_LIA)\n"
        "(declare-const a Int)\n"
        "(declare-const b Int)\n"
        "(declare-const q Int)\n"
        "(declare-const r Int)\n"
        f"(assert (= a {_smt_int(a)}))\n"
        f"(assert (= b {_smt_int(b)}))\n"
        "(assert (= q (div a b)))\n"
        "(assert (= r (mod a b)))\n"
        "(assert (= (+ (* b q) r) a))\n"
        "(assert (<= 0 r))\n"
        "(assert (< r (abs b)))\n"
        f"(assert ((_ divisible {abs(b)}) (- a r)))\n"
        "(check-sat)\n"
    )
    model = (
        "(model\n"
        f"  (define-fun a () Int {_smt_int(a)})\n"
        f"  (define-fun b () Int {_smt_int(b)})\n"
        f"  (define-fun q () Int {_smt_int(q)})\n"
        f"  (define-fun r () Int {_smt_int(r)})\n"
        ")\n"
    )
    return FuzzCase(f"lira_divmod_{idx}", "QF_LIA", "euclidean_div_mod", "sat", smt2, model)


def generate_suite(seed: int = 202602, count: int = 40) -> list[FuzzCase]:
    """Generate `count` deterministic seeded LIRA/IDL/RDL fuzz cases."""
    rng = random.Random(seed)
    builders = (
        _make_qdelta_case,
        _make_bignum_case,
        _make_bland_cycling_case,
        _make_bb_and_lira_ops_case,
        _make_ord_and_divmod_case,
    )
    return [builders[i % len(builders)](i // len(builders), rng) for i in range(count)]


def main(argv: Sequence[str] | None = None) -> int:
    return diff_oracle.run_fuzzer_cli("fuzz_lira", 202602, generate_suite, argv)


if __name__ == "__main__":
    sys.exit(main())
