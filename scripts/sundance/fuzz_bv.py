#!/usr/bin/env python3
"""Deterministic seeded QF_BV / ArithBvConv fuzzer targeting Sundance BV edges.

Covers:
- Widths {1, 2, 3, 7, 8, 15, 16, 31, 32, 33, 63, 64, 65, 96, 128}
- Shift boundaries (0, w-1, w, >w) for bvshl, bvlshr, bvashr
- Structural indexed ops: repeat, rotate_left/right (k > w), extract (hi==lo,
  hi==w-1), zero_extend/sign_extend (0 bits and cross-64-bit boundary)
- Total div/rem/smod by 0 and signed INT_MIN / -1 (bvudiv, bvurem, bvsdiv,
  bvsrem, bvsmod, bvsdivo, bvnego)
- All 7 binary overflow predicates + bvnego
- BvPolyEmit boundaries (16 vs 17 vars, mixed ring+bitwise, int2bv/ubv_to_int/sbv_to_int)
"""

from __future__ import annotations

import argparse
from pathlib import Path
import random
import sys
from typing import Sequence

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

import diff_oracle  # noqa: E402
import model_checker  # noqa: E402

FuzzCase = diff_oracle.FuzzCase
TARGET_WIDTHS: tuple[int, ...] = (1, 2, 3, 7, 8, 15, 16, 31, 32, 33, 63, 64, 65, 96, 128)


def _bv_lit(val: int, w: int) -> str:
    return f"(_ bv{val & ((1 << w) - 1)} {w})"


def _eval_term_quick(smt2_body: str, decls: list[tuple[str, int]], env: dict[str, int]) -> object:
    script_lines = ["(set-logic QF_BV)"]
    for v, w in decls:
        script_lines.append(f"(declare-const {v} (_ BitVec {w}))")
    script_lines.append(f"(assert (= out {smt2_body}))")
    script = model_checker.parse_smt2_script(
        "\n".join(script_lines + ["(declare-const out Bool)"])
    )
    interp = model_checker.ModelInterpretation()
    for v, w in decls:
        interp.defs[v] = model_checker.FunDef(
            v, [], model_checker.sort_bv(w), ["_", f"bv{env[v]}", str(w)]
        )
    ev = model_checker.Evaluator(script, interp)
    return ev.eval_term(model_checker.parse_sexprs(smt2_body)[0], {})


def _make_shift_boundary_case(idx: int, rng: random.Random) -> FuzzCase:
    w = TARGET_WIDTHS[idx % len(TARGET_WIDTHS)]
    shift_choices = (0, max(0, w - 1), w, w + 5)
    sh = shift_choices[(idx // len(TARGET_WIDTHS)) % len(shift_choices)]
    op = ("bvshl", "bvlshr", "bvashr")[idx % 3]
    x_val = rng.randrange(0, 1 << w) | (1 << (w - 1) if rng.random() < 0.5 else 0)
    x_val &= (1 << w) - 1
    decls = [("x", w), ("s", w)]
    expr = f"({op} x s)"
    res = _eval_term_quick(expr, decls, {"x": x_val, "s": sh})
    assert isinstance(res, model_checker.BvVal)
    if idx % 2 == 0:
        smt2 = (
            "(set-logic QF_BV)\n"
            f"(declare-const x (_ BitVec {w}))\n"
            f"(declare-const s (_ BitVec {w}))\n"
            f"(assert (= s {_bv_lit(sh, w)}))\n"
            f"(assert (= ({op} x s) {_bv_lit(res.value, w)}))\n"
            "(check-sat)\n"
        )
        model = (
            f"(model\n"
            f"  (define-fun x () (_ BitVec {w}) {_bv_lit(x_val, w)})\n"
            f"  (define-fun s () (_ BitVec {w}) {_bv_lit(sh, w)})\n"
            f")\n"
        )
        return FuzzCase(f"bv_shift_{idx}", "QF_BV", "shift_boundary", "sat", smt2, model)
    # UNSAT property: shifting left or unsigned-right by >= w yields 0
    if op == "bvashr":
        prop = (
            f"(let ((msb ((_ extract {w - 1} {w - 1}) x))) "
            f"(not (= ({op} x {_bv_lit(w, w)}) "
            f"(ite (= msb #b1) {_bv_lit((1 << w) - 1, w)} {_bv_lit(0, w)}))))"
        )
    else:
        prop = f"(not (= ({op} x {_bv_lit(w + 1, w)}) {_bv_lit(0, w)}))"
    smt2 = (
        "(set-logic QF_BV)\n"
        f"(declare-const x (_ BitVec {w}))\n"
        f"(assert {prop})\n"
        "(check-sat)\n"
    )
    return FuzzCase(f"bv_shift_{idx}", "QF_BV", "shift_boundary", "unsat", smt2)


def _make_div_overflow_case(idx: int, rng: random.Random) -> FuzzCase:
    w = TARGET_WIDTHS[(idx + 3) % len(TARGET_WIDTHS)]
    ops = ("bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod")
    op = ops[idx % len(ops)]
    int_min = 1 << (w - 1)
    all_ones = (1 << w) - 1
    if idx % 3 == 0:
        # Total division by zero exact semantics
        x_val = rng.randrange(0, 1 << w)
        if op == "bvudiv":
            expected = all_ones
            lhs_rhs = f"(not (= (bvudiv x {_bv_lit(0, w)}) {_bv_lit(all_ones, w)}))"
        elif op in ("bvurem", "bvsrem", "bvsmod"):
            expected = x_val
            lhs_rhs = f"(not (= ({op} x {_bv_lit(0, w)}) x))"
        else:
            expected = 1 if (x_val & int_min) else all_ones
            lhs_rhs = (
                f"(not (= (bvsdiv x {_bv_lit(0, w)}) "
                f"(ite (bvslt x {_bv_lit(0, w)}) {_bv_lit(1, w)} {_bv_lit(all_ones, w)})))"
            )
        if idx % 2 == 0:
            smt2 = (
                "(set-logic QF_BV)\n"
                f"(declare-const x (_ BitVec {w}))\n"
                f"(assert (= ({op} x {_bv_lit(0, w)}) {_bv_lit(expected, w)}))\n"
                "(check-sat)\n"
            )
            model = f"(model (define-fun x () (_ BitVec {w}) {_bv_lit(x_val, w)}))\n"
            return FuzzCase(f"bv_div0_{idx}", "QF_BV", "total_div_zero", "sat", smt2, model)
        smt2 = (
            "(set-logic QF_BV)\n"
            f"(declare-const x (_ BitVec {w}))\n"
            f"(assert {lhs_rhs})\n"
            "(check-sat)\n"
        )
        return FuzzCase(f"bv_div0_{idx}", "QF_BV", "total_div_zero", "unsat", smt2)

    # All 7 binary overflow predicates + bvnego + INT_MIN / -1
    preds = (
        "bvuaddo",
        "bvsaddo",
        "bvumulo",
        "bvsmulo",
        "bvusubo",
        "bvssubo",
        "bvsdivo",
        "bvnego",
    )
    sub_idx = idx - (idx // 3 + 1)
    pred = preds[sub_idx % len(preds)]
    if pred == "bvnego":
        x_val = int_min
        smt2 = (
            "(set-logic QF_BV)\n"
            f"(declare-const x (_ BitVec {w}))\n"
            "(assert (bvnego x))\n"
            f"(assert (= x {_bv_lit(int_min, w)}))\n"
            "(check-sat)\n"
        )
        model = f"(model (define-fun x () (_ BitVec {w}) {_bv_lit(x_val, w)}))\n"
        return FuzzCase(f"bv_ovf_{idx}", "QF_BV", "overflow_pred", "sat", smt2, model)

    if pred == "bvsdivo":
        x_val, y_val = int_min, all_ones
    else:
        x_val = rng.randrange(0, 1 << w)
        y_val = rng.randrange(0, 1 << w)
    expr = f"({pred} x y)"
    ovf_res = _eval_term_quick(expr, [("x", w), ("y", w)], {"x": x_val, "y": y_val})
    assert isinstance(ovf_res, bool)
    want_expr = expr if ovf_res else f"(not {expr})"
    smt2 = (
        "(set-logic QF_BV)\n"
        f"(declare-const x (_ BitVec {w}))\n"
        f"(declare-const y (_ BitVec {w}))\n"
        f"(assert {want_expr})\n"
        f"(assert (= x {_bv_lit(x_val, w)}))\n"
        "(check-sat)\n"
    )
    model = (
        f"(model\n"
        f"  (define-fun x () (_ BitVec {w}) {_bv_lit(x_val, w)})\n"
        f"  (define-fun y () (_ BitVec {w}) {_bv_lit(y_val, w)})\n"
        f")\n"
    )
    return FuzzCase(f"bv_ovf_{idx}", "QF_BV", "overflow_pred", "sat", smt2, model)


def _make_structural_case(idx: int, rng: random.Random) -> FuzzCase:
    w = TARGET_WIDTHS[(idx + 5) % len(TARGET_WIDTHS)]
    x_val = rng.randrange(0, 1 << w)
    rot_k = w + 3
    rep_k = 2 if w <= 64 else 1
    ext_k = 65 if w < 64 else 1
    hi = w - 1
    lo = 0 if idx % 2 == 0 else w - 1

    # Compose extract, rotate_left/right, zero_extend/sign_extend, repeat, bvcomp, bvnand/nor/xnor
    body = (
        f"(let ((r1 ((_ rotate_left {rot_k}) x)) "
        f"(r2 ((_ rotate_right {rot_k}) x))) "
        f"(let ((e1 ((_ extract {hi} {lo}) r1)) "
        f"(z1 ((_ zero_extend {ext_k}) r2)) "
        f"(s1 ((_ sign_extend {ext_k}) x))) "
        f"(let ((p1 ((_ repeat {rep_k}) e1))) "
        f"(and (= (bvcomp (bvxnor z1 s1) (bvxnor z1 s1)) #b1) "
        f"(= p1 ((_ repeat {rep_k}) ((_ extract {hi} {lo}) ((_ rotate_left {rot_k}) x))))))))"
    )
    if idx % 2 == 0:
        res = _eval_term_quick(body, [("x", w)], {"x": x_val})
        assert res is True
        smt2 = (
            "(set-logic QF_BV)\n"
            f"(declare-const x (_ BitVec {w}))\n"
            f"(assert {body})\n"
            "(check-sat)\n"
        )
        model = f"(model (define-fun x () (_ BitVec {w}) {_bv_lit(x_val, w)}))\n"
        return FuzzCase(f"bv_struct_{idx}", "QF_BV", "structural_indexed", "sat", smt2, model)
    # UNSAT rotate roundtrip
    smt2 = (
        "(set-logic QF_BV)\n"
        f"(declare-const x (_ BitVec {w}))\n"
        f"(assert (not (= ((_ rotate_right {rot_k}) ((_ rotate_left {rot_k}) x)) x)))\n"
        "(check-sat)\n"
    )
    return FuzzCase(f"bv_struct_{idx}", "QF_BV", "structural_indexed", "unsat", smt2)


def _make_bvpoly_boundary_case(idx: int, rng: random.Random) -> FuzzCase:
    n_vars = 16 if idx % 2 == 0 else 17  # Exact <=16 vs 17 BvPolyEmit variable threshold
    w = (8, 16, 32, 64)[idx % 4]
    decls = "\n".join(f"(declare-const x{i} (_ BitVec {w}))" for i in range(n_vars))
    if idx % 3 == 0:
        # Mixed ring + bitwise purification boundary (SAT with explicit model)
        vals = [rng.randrange(0, 1 << w) for _ in range(n_vars)]
        sum_expr = "x0"
        for i in range(1, n_vars):
            op = "bvadd" if i % 2 == 1 else "bvmul"
            sum_expr = f"({op} {sum_expr} x{i})"
        mixed = f"(bvxor {sum_expr} (bvand x0 {_bv_lit((1 << w) - 1, w)}))"
        res = _eval_term_quick(
            mixed,
            [(f"x{i}", w) for i in range(n_vars)],
            {f"x{i}": vals[i] for i in range(n_vars)},
        )
        assert isinstance(res, model_checker.BvVal)
        smt2 = (
            "(set-logic QF_BV)\n"
            f"{decls}\n"
            f"(assert (= {mixed} {_bv_lit(res.value, w)}))\n"
            "(check-sat)\n"
        )
        model_lines = ["(model"]
        for i in range(n_vars):
            model_lines.append(
                f"  (define-fun x{i} () (_ BitVec {w}) {_bv_lit(vals[i], w)})"
            )
        model_lines.append(")")
        return FuzzCase(
            f"bv_poly_{idx}", "QF_BV", "bvpoly_boundary", "sat", smt2, "\n".join(model_lines)
        )
    if idx % 3 == 1:
        # UNSAT modular ring identity across 16 vs 17 variables
        lhs = f"(bvadd x0 (bvmul {_bv_lit(2, w)} x1))"
        rhs = f"(bvadd x1 (bvadd x0 x1))"
        smt2 = (
            "(set-logic QF_BV)\n"
            f"{decls}\n"
            f"(assert (= x{n_vars - 1} x{n_vars - 1}))\n"
            f"(assert (not (= {lhs} {rhs})))\n"
            "(check-sat)\n"
        )
        return FuzzCase(f"bv_poly_{idx}", "QF_BV", "bvpoly_boundary", "unsat", smt2)

    # ArithBvConv boundary: int2bv / ubv_to_int / sbv_to_int (QF_BVLIA / ALL)
    x_val = rng.randrange(0, 1 << w)
    smt2 = (
        "(set-logic ALL)\n"
        f"(declare-const x (_ BitVec {w}))\n"
        f"(declare-const k Int)\n"
        f"(assert (= k (ubv_to_int x)))\n"
        f"(assert (= ((_ int2bv {w}) k) x))\n"
        f"(assert (>= (sbv_to_int x) (- {1 << (w - 1)})))\n"
        "(check-sat)\n"
    )
    model = (
        f"(model\n"
        f"  (define-fun x () (_ BitVec {w}) {_bv_lit(x_val, w)})\n"
        f"  (define-fun k () Int {x_val})\n"
        f")\n"
    )
    return FuzzCase(f"bv_conv_{idx}", "ALL", "arith_bv_conv", "sat", smt2, model)


def generate_suite(seed: int = 202601, count: int = 40) -> list[FuzzCase]:
    """Generate `count` deterministic seeded QF_BV fuzz cases across all edge categories."""
    rng = random.Random(seed)
    builders = (
        _make_shift_boundary_case,
        _make_div_overflow_case,
        _make_structural_case,
        _make_bvpoly_boundary_case,
    )
    cases: list[FuzzCase] = []
    for i in range(count):
        fn = builders[i % len(builders)]
        cases.append(fn(i // len(builders), rng))
    return cases


def main(argv: Sequence[str] | None = None) -> int:
    return diff_oracle.run_fuzzer_cli("fuzz_bv", 202601, generate_suite, argv)


if __name__ == "__main__":
    sys.exit(main())
