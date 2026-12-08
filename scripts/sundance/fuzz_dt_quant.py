#!/usr/bin/env python3
"""Deterministic seeded QF_DT / UF / Quant fuzzer targeting Sundance CDCL(T) edges.

Covers:
- Mutually recursive datatypes (Tree/Forest, Even/Odd) & parametric `(par (T U) ...)`
- Multi-hop diamond occurs-check cycles across UF + DT (`ProofForest` LCA + `dtCycle`)
- Finite-domain/enum cardinality conflicts (`distinct x y z` on 2-ctor enum)
- Wrong-constructor selector safety (`head(nil)` unconstrained, never clash)
- Quantifier polarity flips (forall/exists under not, =>, xor, ite, =)
- Duplicate & shadowed bound variable names (`(forall ((x ...)) (exists ((x ...)) ...))`)
- Multi-trigger E-matching `:pattern`, matching loops & nested Skolem capture avoidance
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


def _make_mutual_par_dt_case(idx: int, rng: random.Random) -> FuzzCase:
    if idx % 2 == 0:
        # Mutually recursive Tree/Forest SAT + wrong-ctor selector safety
        val = rng.randint(1, 99)
        smt2 = (
            "(set-logic QF_DT)\n"
            "(declare-datatypes ((Tree 0) (Forest 0)) (\n"
            "  ((leaf (tval Int)) (node (children Forest)))\n"
            "  ((fnil) (fcons (fhead Tree) (ftail Forest)))\n"
            "))\n"
            "(declare-const t Tree)\n"
            "(declare-const f Forest)\n"
            "(declare-const u Int)\n"
            "(assert (= f (fcons (leaf 7) fnil)))\n"
            "(assert (= t (node f)))\n"
            f"(assert (= (tval (node fnil)) {val}))\n"
            "(assert (= u (tval (fhead f))))\n"
            "(check-sat)\n"
        )
        model = (
            "(model\n"
            "  (define-fun f () Forest (fcons (leaf 7) fnil))\n"
            "  (define-fun t () Tree (node (fcons (leaf 7) fnil)))\n"
            "  (define-fun u () Int 7)\n"
            f"  (define-fun tval ((x Tree)) Int (ite ((_ is leaf) x) (match x (((leaf v) v) ((node _) {val}))) {val}))\n"
            ")\n"
        )
        return FuzzCase(f"dt_mutual_{idx}", "QF_DT", "mutual_dt_selector", "sat", smt2, model)

    # Parametric (par (T U) ...) monomorphization collision check: (Pair Int Bool) vs (Pair Bool Int)
    smt2 = (
        "(set-logic QF_DT)\n"
        "(declare-datatypes ((Pair 2)) (\n"
        "  (par (T U) ((mkpair (fst T) (snd U))))\n"
        "))\n"
        "(declare-const p1 (Pair Int Bool))\n"
        "(declare-const p2 (Pair Bool Int))\n"
        "(assert (= p1 (mkpair 3 true)))\n"
        "(assert (= (snd p1) (fst p2)))\n"
        "(assert (not (= (fst p2) true)))\n"
        "(check-sat)\n"
    )
    return FuzzCase(f"dt_par_{idx}", "QF_DT", "parametric_dt", "unsat", smt2)


def _make_cycle_and_enum_case(idx: int, rng: random.Random) -> FuzzCase:
    if idx % 3 == 0:
        # Multi-hop diamond occurs-check cycle: x = cons(1, y), y = f(z), z = cons(2, x) -> UNSAT
        hops = 2 + (idx % 4)
        decls = [f"(declare-const x{i} IntList)" for i in range(hops)]
        decls.append("(declare-fun f (IntList) IntList)")
        eqs = ["(assert (= x0 (cons 1 x1)))"]
        for i in range(1, hops - 1):
            eqs.append(f"(assert (= x{i} (f x{i + 1})))")
        eqs.append(f"(assert (= x{hops - 1} (cons 2 x0)))")
        if hops >= 3:
            eqs.append(f"(assert (= x1 x2))")
        smt2 = (
            "(set-logic QF_UFDT)\n"
            "(declare-datatype IntList ((nil) (cons (hd Int) (tl IntList))))\n"
            + "\n".join(decls)
            + "\n"
            + "\n".join(eqs)
            + "\n(check-sat)\n"
        )
        return FuzzCase(f"dt_cycle_{idx}", "QF_UFDT", "occurs_check_cycle", "unsat", smt2)

    if idx % 3 == 1:
        # Finite-domain enum cardinality conflict: Enum = E0 | E1 with distinct x y z (UNSAT)
        n_ctors = 2 + (idx % 2)
        n_vars = n_ctors + 1
        ctors = " ".join(f"(E{i})" for i in range(n_ctors))
        decls = "\n".join(f"(declare-const e{i} Enum)" for i in range(n_vars))
        vlist = " ".join(f"e{i}" for i in range(n_vars))
        smt2 = (
            "(set-logic QF_DT)\n"
            f"(declare-datatype Enum ({ctors}))\n"
            f"{decls}\n"
            f"(assert (distinct {vlist}))\n"
            "(check-sat)\n"
        )
        return FuzzCase(f"dt_enum_{idx}", "QF_DT", "finite_dt_card", "unsat", smt2)

    # Wrong-constructor selector application (SAT: hd(nil) is unconstrained)
    target = rng.randint(10, 50)
    smt2 = (
        "(set-logic QF_DT)\n"
        "(declare-datatype IntList ((nil) (cons (hd Int) (tl IntList))))\n"
        "(declare-const xs IntList)\n"
        "(declare-const y Int)\n"
        "(assert (= xs nil))\n"
        f"(assert (= (hd xs) {target}))\n"
        f"(assert (= y {target}))\n"
        "(check-sat)\n"
    )
    model = (
        "(model\n"
        "  (define-fun xs () IntList nil)\n"
        f"  (define-fun y () Int {target})\n"
        f"  (define-fun hd ((l IntList)) Int (match l ((nil {target}) ((cons h _) h))))\n"
        ")\n"
    )
    return FuzzCase(f"dt_wrong_sel_{idx}", "QF_DT", "wrong_ctor_selector", "sat", smt2, model)


def _make_quant_polarity_shadow_case(idx: int, rng: random.Random) -> FuzzCase:
    kind = idx % 3
    if kind == 0:
        # Quantifier polarity flips: not/=>/xor/ite/=, plus Bool domain quantifiers (SAT checkable)
        b_pick = idx % 2 == 0
        smt2 = (
            "(set-logic UF)\n"
            "(declare-fun P (Bool) Bool)\n"
            "(declare-const c Bool)\n"
            "(assert (=> c (forall ((x Bool)) (P x))))\n"
            "(assert (xor (not (exists ((y Bool)) (not (P y)))) (not c)))\n"
            "(assert (ite c (P true) (not (P false))))\n"
            f"(assert (= c {'true' if b_pick else 'false'}))\n"
            "(check-sat)\n"
        )
        p_body = "true" if b_pick else "x"
        model = (
            "(model\n"
            f"  (define-fun c () Bool {'true' if b_pick else 'false'})\n"
            f"  (define-fun P ((x Bool)) Bool {p_body})\n"
            ")\n"
        )
        return FuzzCase(f"quant_pol_{idx}", "UF", "polarity_flips", "sat", smt2, model)

    if kind == 1:
        # Duplicate & shadowed bound variable names: inner x shadows outer x
        smt2 = (
            "(set-logic UF)\n"
            "(declare-fun R (Bool Bool) Bool)\n"
            "(assert (forall ((x Bool)) (exists ((x Bool)) (R x true))))\n"
            "(assert (not (exists ((y Bool)) (R y true))))\n"
            "(check-sat)\n"
        )
        return FuzzCase(f"quant_shadow_{idx}", "UF", "shadowed_binders", "unsat", smt2)

    # Multi-trigger :pattern E-matching + matching-loop fuel bound + Skolem capture
    k = 1 + (idx % 4)
    smt2 = (
        "(set-logic UF)\n"
        "(declare-sort U 0)\n"
        "(declare-fun f (U) U)\n"
        "(declare-fun g (U) U)\n"
        "(declare-fun P (U) Bool)\n"
        "(declare-const a U)\n"
        "(assert (forall ((x U)) (! (=> (P x) (P (f x))) :pattern ((P x) (f x)))))\n"
        "(assert (forall ((x U)) (! (= (g (f x)) x) :pattern ((g (f x))))))\n"
        "(assert (P a))\n"
        f"(assert (not (P {'(f ' * k}a{')' * k})))\n"
        "(check-sat)\n"
    )
    return FuzzCase(f"quant_pat_{idx}", "UF", "multitrigger_ematch", "unsat", smt2)


def generate_suite(seed: int = 202603, count: int = 36) -> list[FuzzCase]:
    """Generate `count` deterministic seeded QF_DT/UF/Quant fuzz cases."""
    rng = random.Random(seed)
    builders = (
        _make_mutual_par_dt_case,
        _make_cycle_and_enum_case,
        _make_quant_polarity_shadow_case,
    )
    return [builders[i % len(builders)](i // len(builders), rng) for i in range(count)]


def main(argv: Sequence[str] | None = None) -> int:
    return diff_oracle.run_fuzzer_cli("fuzz_dt_quant", 202603, generate_suite, argv)


if __name__ == "__main__":
    sys.exit(main())
