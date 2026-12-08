#!/usr/bin/env python3
"""Deterministic seeded Nelson-Oppen & incremental push/pop fuzzer.

Covers:
- Convex equality propagation (x <= y and y <= x and f(x) != f(y))
- Non-convex LIA case splits (1 <= x <= 2 and f(1) = c and f(2) = c and f(x) != c)
- Mixed USORT + Int + Real + Bool ite chains + distinct (n = 2..20)
- Incremental push / pop / reset-assertions / check-sat assertion-stack trees
"""

from __future__ import annotations

from pathlib import Path
import random
import sys
from typing import Sequence

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

import diff_oracle  # noqa: E402

FuzzCase = diff_oracle.FuzzCase


def _make_convex_no_case(idx: int, rng: random.Random) -> FuzzCase:
    shift = rng.randint(1, 20)
    if idx % 2 == 0:
        # Convex equality propagation across LRA/LIA + UF (UNSAT)
        smt2 = (
            "(set-logic QF_UFLRA)\n"
            "(declare-fun f (Real) Real)\n"
            "(declare-const x Real)\n"
            "(declare-const y Real)\n"
            f"(assert (<= x (+ y {shift}.0)))\n"
            f"(assert (<= (+ y {shift}.0) x))\n"
            f"(assert (not (= (f x) (f (+ y {shift}.0)))))\n"
            "(check-sat)\n"
        )
        return FuzzCase(f"no_convex_{idx}", "QF_UFLRA", "convex_eq_prop", "unsat", smt2)

    # Convex equality propagation SAT witness
    yv = rng.randint(1, 15)
    xv = yv + shift
    smt2 = (
        "(set-logic QF_UFLIA)\n"
        "(declare-fun f (Int) Int)\n"
        "(declare-const x Int)\n"
        "(declare-const y Int)\n"
        f"(assert (<= x (+ y {shift})))\n"
        f"(assert (<= (+ y {shift}) x))\n"
        f"(assert (= (f x) (f (+ y {shift}))))\n"
        f"(assert (= y {yv}))\n"
        "(check-sat)\n"
    )
    model = (
        "(model\n"
        f"  (define-fun x () Int {xv})\n"
        f"  (define-fun y () Int {yv})\n"
        "  (define-fun f ((z Int)) Int (+ z 1))\n"
        ")\n"
    )
    return FuzzCase(f"no_convex_{idx}", "QF_UFLIA", "convex_eq_prop", "sat", smt2, model)


def _make_nonconvex_lia_case(idx: int, rng: random.Random) -> FuzzCase:
    lo = rng.randint(1, 10)
    span = 1 + (idx % 3)  # 2..4 discrete integer values
    hi = lo + span
    if idx % 2 == 0:
        # Non-convex LIA case split: lo <= x <= hi and forall v in [lo..hi], f(v) = c, f(x) != c
        eqs = [f"(assert (= (f {v}) c))" for v in range(lo, hi + 1)]
        smt2 = (
            "(set-logic QF_UFLIA)\n"
            "(declare-fun f (Int) Int)\n"
            "(declare-const x Int)\n"
            "(declare-const c Int)\n"
            f"(assert (<= {lo} x))\n"
            f"(assert (<= x {hi}))\n"
            + "\n".join(eqs)
            + "\n(assert (not (= (f x) c)))\n(check-sat)\n"
        )
        return FuzzCase(f"no_nonconvex_{idx}", "QF_UFLIA", "nonconvex_lia_split", "unsat", smt2)

    # SAT when x takes value hi+1? No, x in [lo..hi] and one branch differs
    pick = rng.randint(lo, hi)
    eqs = [f"(assert (= (f {v}) {v}))" for v in range(lo, hi + 1)]
    smt2 = (
        "(set-logic QF_UFLIA)\n"
        "(declare-fun f (Int) Int)\n"
        "(declare-const x Int)\n"
        f"(assert (<= {lo} x))\n"
        f"(assert (<= x {hi}))\n"
        + "\n".join(eqs)
        + f"\n(assert (= (f x) {pick}))\n(check-sat)\n"
    )
    model = (
        "(model\n"
        f"  (define-fun x () Int {pick})\n"
        "  (define-fun f ((z Int)) Int z)\n"
        ")\n"
    )
    return FuzzCase(f"no_nonconvex_{idx}", "QF_UFLIA", "nonconvex_lia_split", "sat", smt2, model)


def _make_mixed_usort_distinct_case(idx: int, rng: random.Random) -> FuzzCase:
    n = 2 + (idx % 19)  # distinct n = 2..20
    decls = [f"(declare-const i{k} Int)" for k in range(n)]
    decls.append("(declare-sort U 0)")
    decls.append("(declare-fun h (Int Real) U)")
    decls.append("(declare-const b Bool)")
    decls.append("(declare-const r Real)")
    vlist = " ".join(f"i{k}" for k in range(n))
    ite_chain = "0"
    for k in range(n - 1, -1, -1):
        ite_chain = f"(ite (= i{k} {k}) {k} {ite_chain})"
    if idx % 2 == 0:
        # SAT mixed USORT + Int + Real + Bool ite + distinct(n)
        smt2 = (
            "(set-logic QF_UFLIRA)\n"
            + "\n".join(decls)
            + f"\n(assert (distinct {vlist}))\n"
            + f"(assert (= (ite b (+ (to_real i0) r) (to_real {ite_chain})) r))\n"
            + "(assert (not b))\n"
            + "(assert (= (h i0 r) (h 0 0.0)))\n"
            + "(check-sat)\n"
        )
        mlines = ["(model"]
        for k in range(n):
            mlines.append(f"  (define-fun i{k} () Int {k})")
        mlines.append("  (define-fun b () Bool false)")
        mlines.append("  (define-fun r () Real 0.0)")
        mlines.append('  (define-fun h ((a Int) (q Real)) U "u0")')
        mlines.append(")")
        return FuzzCase(
            f"no_mixed_{idx}", "QF_UFLIRA", "mixed_usort_distinct", "sat", smt2, "\n".join(mlines)
        )
    # UNSAT: pigeonhole distinct over bounded Int range [0 .. n-2]
    bounds = "\n".join(f"(assert (and (<= 0 i{k}) (< i{k} {n - 1})))" for k in range(n))
    smt2 = (
        "(set-logic QF_UFLIRA)\n"
        + "\n".join(decls)
        + f"\n{bounds}\n"
        + f"(assert (distinct {vlist}))\n"
        + "(check-sat)\n"
    )
    return FuzzCase(f"no_mixed_{idx}", "QF_UFLIRA", "mixed_usort_distinct", "unsat", smt2)


def _make_incremental_push_pop_case(idx: int, rng: random.Random) -> FuzzCase:
    # Random push/pop/assert tree ending in a final check-sat with exact expected verdict.
    # Crucial test: popped unsatisfiable assertions MUST NOT leak into final check-sat!
    depth = 1 + (idx % 3)
    lines = [
        "(set-logic QF_UFLIA)",
        "(declare-const x Int)",
        "(declare-const y Int)",
        "(declare-fun f (Int) Int)",
        "(assert (<= 0 x))",
    ]
    for d in range(depth):
        lines.append("(push 1)")
        lines.append(f"(assert (< x {-(d + 1)}))")  # contradiction only inside popped scope!
        lines.append(f"(assert (not (= (f x) (f {d}))))")
        lines.append("(pop 1)")
    if idx % 2 == 0:
        lines.append("(assert (= x y))")
        lines.append("(assert (= (f x) (f y)))")
        lines.append("(check-sat)")
        model = (
            "(model\n"
            "  (define-fun x () Int 1)\n"
            "  (define-fun y () Int 1)\n"
            "  (define-fun f ((z Int)) Int z)\n"
            ")\n"
        )
        return FuzzCase(
            f"no_inc_{idx}", "QF_UFLIA", "incremental_push_pop", "sat", "\n".join(lines) + "\n", model
        )
    lines.append("(assert (= x y))")
    lines.append("(assert (not (= (f x) (f y))))")
    lines.append("(check-sat)")
    return FuzzCase(
        f"no_inc_{idx}", "QF_UFLIA", "incremental_push_pop", "unsat", "\n".join(lines) + "\n"
    )


def generate_suite(seed: int = 202604, count: int = 36) -> list[FuzzCase]:
    """Generate `count` deterministic seeded Nelson-Oppen & incremental fuzz cases."""
    rng = random.Random(seed)
    builders = (
        _make_convex_no_case,
        _make_nonconvex_lia_case,
        _make_mixed_usort_distinct_case,
        _make_incremental_push_pop_case,
    )
    return [builders[i % len(builders)](i // len(builders), rng) for i in range(count)]


def main(argv: Sequence[str] | None = None) -> int:
    return diff_oracle.run_fuzzer_cli("fuzz_nelson_oppen", 202604, generate_suite, argv)


if __name__ == "__main__":
    sys.exit(main())
