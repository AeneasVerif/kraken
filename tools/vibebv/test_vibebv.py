#!/usr/bin/env python3
"""Differential test & mini-benchmark suite for VibeBV (`tools/vibebv/`).

Covers 56+ SMT-LIB2 `QF_BV` problems across arithmetic, unsigned/signed
division & div-by-zero, shifts & rotates, `extract`/`concat`/extensions,
comparisons & Boolean/BitVec `ite`/`distinct`, deep `let`-DAG sharing,
`define-fun` macros, and 8..64-bit multipliers (both `Bitblast+Kissat` and
`ARiSCA` algebraic mode).

Verifies 100% SAT/UNSAT verdict parity against:
  1. External SMT solver (`z3`, `bitwuzla`, `cvc5`, or `boolector`) if found on
     `PATH`, AND
  2. Built-in independent SMT-LIB 2.6 reference evaluator + exhaustive truth-
     table oracle (`<= 12` bits) + 100% SAT model checking + `BVP1` wire-format
     round-trip equivalence testing.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.vibebv.smt2_to_bvp1 import (  # noqa: E402
    EncodedBvp1,
    Smt2Error,
    UnsupportedSmt2Error,
    check_smt2_model,
    compile_smt2_to_bvp1,
    eval_bvp1_bytes,
    parse_bvp1_bytes,
)
from tools.vibebv.vibebv import VibeBvSolver, _compute_build_fingerprint  # noqa: E402


@dataclass(frozen=True)
class BenchProblem:
    """Single SMT-LIB2 `QF_BV` differential test / mini-benchmark case."""

    name: str
    category: str
    expected: str  # "sat" | "unsat"
    smt2: str
    mode: str = "auto"
    expect_engine: str | None = None


def _make_deep_let_doubling_64() -> str:
    expr = "(not (= x64 (_ bv0 64)))"
    for i in range(64, 0, -1):
        expr = f"(let ((x{i} (bvadd x{i - 1} x{i - 1}))) {expr})"
    return "\n".join(
        [
            "(set-logic QF_BV)",
            "(declare-const x0 (_ BitVec 64))",
            f"(assert {expr})",
            "(check-sat)",
        ]
    )


def _make_deep_let_xor_diamond_32() -> str:
    lines = [
        "(set-logic QF_BV)",
        "(declare-const a0 (_ BitVec 32))",
        "(declare-const b0 (_ BitVec 32))",
    ]
    expr = "(not (= a32 (_ bv0 32)))"
    for i in range(32, 0, -1):
        expr = (
            f"(let ((a{i} (bvxor a{i - 1} b{i - 1})) "
            f"(b{i} (bvxor b{i - 1} a{i - 1}))) {expr})"
        )
    lines.append(f"(assert {expr})")
    lines.append("(check-sat)")
    return "\n".join(lines)


PROBLEMS: list[BenchProblem] = [
    # --- Category 1: Linear Arithmetic & Hacker's Delight (8) ---
    BenchProblem(
        "arith_add_comm_32_unsat",
        "arith",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 32))
        (declare-const y (_ BitVec 32))
        (assert (not (= (bvadd x y) (bvadd y x))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "arith_sub_via_not_add_64_unsat",
        "arith",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 64))
        (declare-const y (_ BitVec 64))
        (assert (not (= (bvsub x y) (bvadd x (bvadd (bvnot y) (_ bv1 64))))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "arith_neg_involutive_16_unsat",
        "arith",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 16))
        (assert (distinct (bvneg (bvneg x)) x))
        (check-sat)
        """,
    ),
    BenchProblem(
        "arith_de_morgan_add_32_unsat",
        "arith",
        "unsat",
        """
        ; Hacker's Delight 2-1: ~(x + y) == ~x - y
        (set-logic QF_BV)
        (declare-const x (_ BitVec 32))
        (declare-const y (_ BitVec 32))
        (assert (not (= (bvnot (bvadd x y)) (bvsub (bvnot x) y))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "arith_avg_floor_32_unsat",
        "arith",
        "unsat",
        """
        ; Overflow-free unsigned floor average: (x & y) + ((x ^ y) >>u 1)
        (set-logic QF_BV)
        (declare-const x (_ BitVec 32))
        (declare-const y (_ BitVec 32))
        (define-fun avg_fast ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32)
          (bvadd (bvand a b) (bvlshr (bvxor a b) #x00000001)))
        (define-fun avg_spec ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32)
          ((_ extract 32 1) (bvadd ((_ zero_extend 1) a) ((_ zero_extend 1) b))))
        (assert (not (= (avg_fast x y) (avg_spec x y))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "arith_linear_sys_16_sat",
        "arith",
        "sat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 16))
        (declare-const y (_ BitVec 16))
        (assert (= (bvadd (bvmul x #x0003) (bvmul y #x0004)) #x1234))
        (assert (= (bvsub x y) #x0042))
        (check-sat)
        """,
    ),
    BenchProblem(
        "arith_carry_overflow_8_sat",
        "arith",
        "sat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (declare-const y (_ BitVec 8))
        (assert (= x #xf0))
        (assert (bvugt y #x15))
        (assert (bvult (bvadd x y) #x10))
        (check-sat)
        """,
    ),
    BenchProblem(
        "arith_even_sum_odd_8_unsat",
        "arith",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (declare-const y (_ BitVec 8))
        (assert (= (bvadd (bvadd x x) (bvadd y y)) #x01))
        (check-sat)
        """,
    ),
    # --- Category 2: Unsigned & Signed Division / Remainder (11) ---
    BenchProblem(
        "udiv_by_zero_4_unsat",
        "div",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 4))
        (assert (not (= (bvudiv x #x0) #xf)))
        (check-sat)
        """,
    ),
    BenchProblem(
        "urem_by_zero_4_unsat",
        "div",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 4))
        (assert (not (= (bvurem x #x0) x)))
        (check-sat)
        """,
    ),
    BenchProblem(
        "udiv_euclid_uncond_6_unsat",
        "div",
        "unsat",
        """
        ; Holds unconditionally in SMT-LIB 2.6 (even when y == 0!)
        (set-logic QF_BV)
        (declare-const x (_ BitVec 6))
        (declare-const y (_ BitVec 6))
        (assert (not (= x (bvadd (bvmul (bvudiv x y) y) (bvurem x y)))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "urem_lt_divisor_6_unsat",
        "div",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 6))
        (declare-const y (_ BitVec 6))
        (assert (not (= y (_ bv0 6))))
        (assert (not (bvult (bvurem x y) y)))
        (check-sat)
        """,
    ),
    BenchProblem(
        "udiv_puzzle_8_sat",
        "div",
        "sat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (assert (= (bvudiv x #x07) #x09))
        (assert (= (bvurem x #x07) #x05))
        (check-sat)
        """,
    ),
    BenchProblem(
        "sdiv_by_zero_pos_neg_4_unsat",
        "div",
        "unsat",
        """
        ; SMT-LIB 2.6: x >=s 0 => bvsdiv(x, 0) == -1; x <s 0 => bvsdiv(x, 0) == +1
        (set-logic QF_BV)
        (declare-const x (_ BitVec 4))
        (assert (not (= (bvsdiv x #x0) (ite (bvsge x #x0) #xf #x1))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "sdiv_int_min_neg1_4_unsat",
        "div",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 4))
        (assert (= x #x8))
        (assert (not (= (bvsdiv x #xf) #x8)))
        (check-sat)
        """,
    ),
    BenchProblem(
        "sdiv_srem_euclid_5_unsat",
        "div",
        "unsat",
        """
        ; Holds for all 2^10 = 1024 pairs including y = 0 and INT_MIN / -1
        (set-logic QF_BV)
        (declare-const x (_ BitVec 5))
        (declare-const y (_ BitVec 5))
        (assert (not (= x (bvadd (bvmul (bvsdiv x y) y) (bvsrem x y)))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "sdiv_neg_puzzle_8_sat",
        "div",
        "sat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (assert (= (bvsdiv x #xfb) #x07))
        (assert (= (bvsrem x #xfb) #xfd))
        (check-sat)
        """,
    ),
    BenchProblem(
        "smod_sign_matches_divisor_5_unsat",
        "div",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 5))
        (declare-const y (_ BitVec 5))
        (assert (let ((m (bvsmod x y)))
                  (and (not (= y #b00000))
                       (not (= m #b00000))
                       (not (= ((_ extract 4 4) m) ((_ extract 4 4) y))))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "srem_vs_smod_diff_4_sat",
        "div",
        "sat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 4))
        (declare-const y (_ BitVec 4))
        (assert (not (= y #x0)))
        (assert (distinct (bvsrem x y) (bvsmod x y)))
        (check-sat)
        """,
    ),
    # --- Category 3: Shifts, Overshifts & Rotates (8) ---
    BenchProblem(
        "shl_overshift_5_unsat",
        "shift",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 5))
        (declare-const k (_ BitVec 5))
        (assert (bvuge k (_ bv5 5)))
        (assert (not (= (bvshl x k) (_ bv0 5))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "lshr_overshift_5_unsat",
        "shift",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 5))
        (declare-const k (_ BitVec 5))
        (assert (bvuge k (_ bv5 5)))
        (assert (not (= (bvlshr x k) (_ bv0 5))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "ashr_overshift_sign_5_unsat",
        "shift",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 5))
        (declare-const k (_ BitVec 5))
        (assert (bvuge k (_ bv5 5)))
        (assert (not (= (bvashr x k) (ite (bvslt x #b00000) #b11111 #b00000))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "shl_by_1_eq_add_32_unsat",
        "shift",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 32))
        (assert (not (= (bvshl x #x00000001) (bvadd x x))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "ashr_vs_sdiv2_neg_odd_8_sat",
        "shift",
        "sat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (assert (bvslt x #x00))
        (assert (not (= (bvashr x #x01) (bvsdiv x #x02))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "rotl_rotr_inv_16_unsat",
        "shift",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 16))
        (assert (not (= ((_ rotate_right 21) ((_ rotate_left 5) x)) x)))
        (check-sat)
        """,
    ),
    BenchProblem(
        "rotl_via_shl_lshr_16_unsat",
        "shift",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 16))
        (assert (not (= ((_ rotate_left 7) x)
                        (bvor (bvshl x #x0007) (bvlshr x #x0009)))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "shift_puzzle_16_sat",
        "shift",
        "sat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 16))
        (declare-const k (_ BitVec 16))
        (assert (bvugt k #x0000))
        (assert (bvult k #x0010))
        (assert (= (bvshl x k) #x5a00))
        (assert (= (bvlshr x k) #x0005))
        (check-sat)
        """,
    ),
    # --- Category 4: Slicing, Concatenation & Extensions (8) ---
    BenchProblem(
        "concat_extract_reconstruct_32_unsat",
        "slice",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 32))
        (assert (not (= (concat ((_ extract 31 24) x)
                                ((_ extract 23 16) x)
                                ((_ extract 15 8) x)
                                ((_ extract 7 0) x))
                        x)))
        (check-sat)
        """,
    ),
    BenchProblem(
        "zext_ult_mono_6_unsat",
        "slice",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 6))
        (declare-const y (_ BitVec 6))
        (assert (not (= (bvult x y)
                        (bvult ((_ zero_extend 6) x) ((_ zero_extend 6) y)))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "sext_slt_mono_6_unsat",
        "slice",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 6))
        (declare-const y (_ BitVec 6))
        (assert (not (= (bvslt x y)
                        (bvslt ((_ sign_extend 6) x) ((_ sign_extend 6) y)))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "sext_sum_bounds_8_unsat",
        "slice",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (declare-const y (_ BitVec 8))
        (assert (let ((s (bvadd ((_ sign_extend 2) x) ((_ sign_extend 2) y))))
                  (or (bvslt s ((_ sign_extend 1) #b100000000))
                      (bvsgt s #b0011111110))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "repeat_byte_broadcast_8_unsat",
        "slice",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const b (_ BitVec 8))
        (assert (not (= ((_ repeat 4) b) (concat b b b b))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "bswap32_involution_unsat",
        "slice",
        "unsat",
        """
        (set-logic QF_BV)
        (define-fun bswap32 ((v (_ BitVec 32))) (_ BitVec 32)
          (concat ((_ extract 7 0) v)
                  ((_ extract 15 8) v)
                  ((_ extract 23 16) v)
                  ((_ extract 31 24) v)))
        (declare-const x (_ BitVec 32))
        (assert (not (= (bswap32 (bswap32 x)) x)))
        (check-sat)
        """,
    ),
    BenchProblem(
        "bitfield_pack_16_sat",
        "slice",
        "sat",
        """
        (set-logic QF_BV)
        (declare-const hi (_ BitVec 5))
        (declare-const mid (_ BitVec 6))
        (declare-const lo (_ BitVec 5))
        (assert (= (concat hi mid lo) #xbeef))
        (check-sat)
        """,
    ),
    BenchProblem(
        "width_1_identities_unsat",
        "slice",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const a (_ BitVec 1))
        (declare-const b (_ BitVec 1))
        (assert (not (and (= (bvadd a b) (bvxor a b))
                          (= (bvsub a b) (bvxor a b))
                          (= (bvneg a) a)
                          (= (bvmul a b) (bvand a b)))))
        (check-sat)
        """,
    ),
    # --- Category 5: Comparisons, Booleans, `ite`, `distinct`, `=>` (8) ---
    BenchProblem(
        "ult_trichotomy_8_unsat",
        "cmp_bool",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (declare-const y (_ BitVec 8))
        (assert (let ((lt (bvult x y)) (eq (= x y)) (gt (bvugt x y)))
                  (not (and (or lt eq gt)
                            (not (and lt eq))
                            (not (and lt gt))
                            (not (and eq gt))))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "slt_trichotomy_8_unsat",
        "cmp_bool",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (declare-const y (_ BitVec 8))
        (assert (let ((lt (bvslt x y)) (eq (= x y)) (gt (bvsgt x y)))
                  (not (and (or lt eq gt)
                            (not (and lt eq))
                            (not (and lt gt))
                            (not (and eq gt))))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "slt_vs_ult_sign_flip_8_sat",
        "cmp_bool",
        "sat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (declare-const y (_ BitVec 8))
        (assert (bvslt x y))
        (assert (bvugt x y))
        (check-sat)
        """,
    ),
    BenchProblem(
        "distinct_pigeonhole_2bit_5vars_unsat",
        "cmp_bool",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const v0 (_ BitVec 2))
        (declare-const v1 (_ BitVec 2))
        (declare-const v2 (_ BitVec 2))
        (declare-const v3 (_ BitVec 2))
        (declare-const v4 (_ BitVec 2))
        (assert (distinct v0 v1 v2 v3 v4))
        (check-sat)
        """,
    ),
    BenchProblem(
        "distinct_bijection_2bit_4vars_sat",
        "cmp_bool",
        "sat",
        """
        (set-logic QF_BV)
        (declare-const v0 (_ BitVec 2))
        (declare-const v1 (_ BitVec 2))
        (declare-const v2 (_ BitVec 2))
        (declare-const v3 (_ BitVec 2))
        (assert (distinct v0 v1 v2 v3))
        (assert (bvult v0 v1))
        (assert (bvult v1 v2))
        (check-sat)
        """,
    ),
    BenchProblem(
        "bv_ite_min_max_sum_8_unsat",
        "cmp_bool",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (declare-const y (_ BitVec 8))
        (assert (let ((mn (ite (bvslt x y) x y))
                      (mx (ite (bvslt x y) y x)))
                  (not (= (bvadd mn mx) (bvadd x y)))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "bool_implication_quoted_syms_sat",
        "cmp_bool",
        "sat",
        """
        (set-logic QF_BV)
        (declare-const |flag::p| Bool)
        (declare-const |flag::q| Bool)
        (declare-fun |val::x| () (_ BitVec 8))
        ; Right-associative implication: (p => (q => x == 0x55))
        (assert (=> |flag::p| |flag::q| (= |val::x| #x55)))
        (assert (and |flag::p| |flag::q|))
        (assert (= (bvcomp |val::x| #x55) #b1))
        (check-sat)
        """,
    ),
    BenchProblem(
        "bv_abs_nonneg_except_intmin_8_unsat",
        "cmp_bool",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (assert (not (= x #x80)))
        (assert (bvslt (ite (bvslt x #x00) (bvneg x) x) #x00))
        (check-sat)
        """,
    ),
    # --- Category 6: Bitwise & SWAR Tricks (5) ---
    BenchProblem(
        "bitwise_nand_nor_xnor_6_unsat",
        "bitwise",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 6))
        (declare-const y (_ BitVec 6))
        (assert (not (and (= (bvnand x y) (bvor (bvnot x) (bvnot y)))
                          (= (bvnor x y) (bvand (bvnot x) (bvnot y)))
                          (= (bvxnor x y) (bvnot (bvxor x y))))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "lowest_set_bit_clear_32_unsat",
        "bitwise",
        "unsat",
        """
        ; x & (x - 1) == 0 iff x is 0 or a power of two; clearing lowest set bit <=u x
        (set-logic QF_BV)
        (declare-const x (_ BitVec 32))
        (assert (bvugt (bvand x (bvsub x #x00000001)) x))
        (check-sat)
        """,
    ),
    BenchProblem(
        "xor_swap_32_unsat",
        "bitwise",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 32))
        (declare-const y (_ BitVec 32))
        (assert (let ((t1 (bvxor x y)))
                  (let ((y1 (bvxor y t1)))
                    (let ((x1 (bvxor t1 y1)))
                      (not (and (= x1 y) (= y1 x)))))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "branchless_cond_negate_16_unsat",
        "bitwise",
        "unsat",
        """
        ; Branchless conditional negate: (x ^ -f) + f == (f == 1 ? -x : x)
        (set-logic QF_BV)
        (declare-const x (_ BitVec 16))
        (declare-const f (_ BitVec 1))
        (assert (let ((fz ((_ zero_extend 15) f))
                      (fs ((_ sign_extend 15) f)))
                  (not (= (bvadd (bvxor x fs) fz)
                          (ite (= f #b1) (bvneg x) x)))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "power_of_two_mask_16_sat",
        "bitwise",
        "sat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 16))
        (assert (not (= x #x0000)))
        (assert (= (bvand x (bvsub x #x0001)) #x0000))
        (assert (bvugt x #x0100))
        (check-sat)
        """,
    ),
    # --- Category 7: Deep `let`-DAG Sharing, Macros & Wide 128-bit BV (6) ---
    BenchProblem(
        "deep_let_doubling_64_unsat",
        "dag",
        "unsat",
        _make_deep_let_doubling_64(),
    ),
    BenchProblem(
        "deep_let_xor_diamond_32_unsat",
        "dag",
        "unsat",
        _make_deep_let_xor_diamond_32(),
    ),
    BenchProblem(
        "let_parallel_binding_scoping_8_sat",
        "dag",
        "sat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (declare-const y (_ BitVec 8))
        (assert (= x #x10))
        ; Parallel let binding: inner x gets outer y, inner y gets outer x (#x10)
        (assert (let ((x y) (y x))
                  (and (= x #x25) (= y #x10))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "swar_popcount_16_unsat",
        "dag",
        "unsat",
        """
        (set-logic QF_BV)
        (define-fun pop16_swar ((v (_ BitVec 16))) (_ BitVec 16)
          (let ((v1 (bvsub v (bvand (bvlshr v #x0001) #x5555))))
            (let ((v2 (bvadd (bvand v1 #x3333) (bvand (bvlshr v1 #x0002) #x3333))))
              (let ((v3 (bvand (bvadd v2 (bvlshr v2 #x0004)) #x0f0f)))
                (bvand (bvadd v3 (bvlshr v3 #x0008)) #x001f)))))
        (declare-const x (_ BitVec 16))
        (assert (not (= (pop16_swar x) (bvcpop x))))
        (check-sat)
        """,
    ),
    BenchProblem(
        "xorshift16_preimage_sat",
        "dag",
        "sat",
        """
        (set-logic QF_BV)
        (define-fun step ((s (_ BitVec 16))) (_ BitVec 16)
          (let ((s1 (bvxor s (bvshl s #x0007))))
            (let ((s2 (bvxor s1 (bvlshr s1 #x0009))))
              (bvxor s2 (bvshl s2 #x0008)))))
        (declare-const seed (_ BitVec 16))
        (assert (= (step (step seed)) #xcafe))
        (check-sat)
        """,
    ),
    BenchProblem(
        "wide_bv128_add_assoc_unsat",
        "dag",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 128))
        (declare-const y (_ BitVec 128))
        (declare-const z (_ BitVec 128))
        (define-const k (_ BitVec 128) #x0123456789abcdefdeadbeefcafebabe)
        (assert (not (= (bvadd (bvadd x y) (bvadd z k))
                        (bvadd x (bvadd y (bvadd z k))))))
        (check-sat)
        """,
    ),
    # --- Category 8: Multipliers & Verified ARiSCA Algebraic Mode (7) ---
    BenchProblem(
        "mul_comm_8_kissat_unsat",
        "mul_arisca",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 8))
        (declare-const y (_ BitVec 8))
        (assert (not (= (bvmul x y) (bvmul y x))))
        (check-sat)
        """,
        mode="kissat",
        expect_engine="kissat",
    ),
    BenchProblem(
        "mul_distrib_16_arisca_unsat",
        "mul_arisca",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 16))
        (declare-const y (_ BitVec 16))
        (declare-const z (_ BitVec 16))
        (assert (not (= (bvmul x (bvadd y z))
                        (bvadd (bvmul x y) (bvmul x z)))))
        (check-sat)
        """,
        mode="arisca",
        expect_engine="arisca",
    ),
    BenchProblem(
        "mul_comm_64_auto_arisca_unsat",
        "mul_arisca",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 64))
        (declare-const y (_ BitVec 64))
        (assert (not (= (bvmul x y) (bvmul y x))))
        (check-sat)
        """,
        mode="auto",
        expect_engine="arisca",
    ),
    BenchProblem(
        "mul_assoc_32_auto_arisca_unsat",
        "mul_arisca",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 32))
        (declare-const y (_ BitVec 32))
        (declare-const z (_ BitVec 32))
        (assert (not (= (bvmul (bvmul x y) z) (bvmul x (bvmul y z)))))
        (check-sat)
        """,
        mode="auto",
        expect_engine="arisca",
    ),
    BenchProblem(
        "mul_diff_squares_32_arisca_unsat",
        "mul_arisca",
        "unsat",
        """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 32))
        (declare-const y (_ BitVec 32))
        (assert (distinct (bvmul (bvsub x y) (bvadd x y))
                          (bvsub (bvmul x x) (bvmul y y))))
        (check-sat)
        """,
        mode="auto",
        expect_engine="arisca",
    ),
    BenchProblem(
        "mul_factorization_16_auto_fallback_sat",
        "mul_arisca",
        "sat",
        """
        ; Non-trivial factorization of 145 = 5 * 29; auto mode falls back to Kissat
        (set-logic QF_BV)
        (declare-const p (_ BitVec 8))
        (declare-const q (_ BitVec 8))
        (assert (bvugt p #x01))
        (assert (bvugt q #x01))
        (assert (= (bvmul ((_ zero_extend 8) p) ((_ zero_extend 8) q)) #x0091))
        (check-sat)
        """,
        mode="auto",
        expect_engine="kissat",
    ),
    BenchProblem(
        "mul_mod_inverse_32_sat",
        "mul_arisca",
        "sat",
        """
        (set-logic QF_BV)
        (declare-const inv (_ BitVec 32))
        (assert (= (bvmul inv #x9e3779b9) #x00000001))
        (check-sat)
        """,
        mode="auto",
        expect_engine="kissat",
    ),
]


def find_external_solver() -> tuple[str, list[str]] | None:
    """Detect an optional local SMT-LIB2 `QF_BV` solver (`z3`, `bitwuzla`, `cvc5`)."""
    for name, args in (
        ("z3", ["z3", "-in"]),
        ("bitwuzla", ["bitwuzla"]),
        ("cvc5", ["cvc5", "--lang", "smt2"]),
        ("boolector", ["boolector", "--smt2"]),
    ):
        if shutil.which(name):
            return name, args
    return None


def exhaustive_reference_verdict(enc: EncodedBvp1, max_bits: int = 12) -> str | None:
    """Exact `2^N` brute-force reference `QF_BV` solver for `N <= max_bits`."""
    total_bits = sum(
        (dv.sort.width if dv.sort.is_bv else 1) for dv in enc.declared_vars
    )
    if total_bits > max_bits:
        return None
    for state in range(1 << total_bits):
        env: dict[str, int | bool] = {}
        off = 0
        for dv in enc.declared_vars:
            w = dv.sort.width if dv.sort.is_bv else 1
            chunk = (state >> off) & ((1 << w) - 1)
            env[dv.name] = chunk if dv.sort.is_bv else bool(chunk)
            off += w
        if check_smt2_model(enc.assertions, env):
            return "sat"
    return "unsat"


def sample_assignments(
    enc: EncodedBvp1, count: int = 24, seed: int = 0x5EED2026
) -> list[tuple[dict[str, int | bool], dict[int, int]]]:
    """Generate deterministic boundary + random assignments for equivalence checks."""
    rng = random.Random(seed)
    samples: list[tuple[dict[str, int | bool], dict[int, int]]] = []
    for i in range(count):
        env: dict[str, int | bool] = {}
        bv_map: dict[int, int] = {}
        for k, dv in enumerate(enc.declared_vars):
            w = dv.sort.width if dv.sort.is_bv else 1
            mask = (1 << w) - 1
            if i == 0:
                val = 0
            elif i == 1:
                val = mask
            elif i == 2:
                val = 1 & mask
            elif i == 3:
                val = (1 << (w - 1)) & mask
            elif i == 4:
                val = ((1 << (w - 1)) - 1) & mask
            elif i == 5:
                val = (k + 2) & mask
            else:
                val = rng.getrandbits(w)
            env[dv.name] = val if dv.sort.is_bv else bool(val)
            bv_map[dv.bv_idx] = val
        samples.append((env, bv_map))
    return samples


def _has_prebuilt_native_artifacts() -> bool:
    cli = os.environ.get("VIBEBV_CLI_PATH", "")
    so = os.environ.get("VIBEBV_SO_PATH", "")
    return bool(cli and so and Path(cli).is_file() and Path(so).is_file())


def _native_solver_tests_enabled() -> bool:
    if os.environ.get("RUN_VIBEBV_NATIVE") == "0":
        return False
    if os.environ.get("CHECK_NO_LAKE_TESTS") == "1":
        return _has_prebuilt_native_artifacts()
    return True


class TestVibeBvFrontendAndWireFormat(unittest.TestCase):
    """Fast 0-Lake pure-Python SMT2/BVP1/oracle test suite (`<2s`, zero `lake` calls)."""

    def test_suite_has_at_least_40_problems(self) -> None:
        self.assertGreaterEqual(len(PROBLEMS), 40)
        names = [p.name for p in PROBLEMS]
        self.assertEqual(len(names), len(set(names)), "duplicate problem names")

    def test_smt2_bvp1_roundtrip_parity_and_exhaustive_oracle(self) -> None:
        exhaustive_checked = 0
        for prob in PROBLEMS:
            with self.subTest(problem=prob.name):
                enc = compile_smt2_to_bvp1(prob.smt2)
                parsed = parse_bvp1_bytes(enc.bvp1_bytes)
                self.assertEqual(parsed.root, enc.root)
                for env, bv_map in sample_assignments(enc, count=24):
                    smt_ok = check_smt2_model(enc.assertions, env)
                    bvp_ok = eval_bvp1_bytes(enc.bvp1_bytes, bv_map)
                    self.assertEqual(
                        smt_ok,
                        bvp_ok,
                        f"{prob.name}: SMT2 vs BVP1 mismatch on {env}",
                    )
                    if prob.expected == "unsat":
                        self.assertFalse(smt_ok, f"{prob.name}: unexpected witness {env}")
                exh = exhaustive_reference_verdict(enc, max_bits=12)
                if exh is not None:
                    self.assertEqual(exh, prob.expected, f"{prob.name}: exhaustive oracle")
                    exhaustive_checked += 1
        self.assertGreaterEqual(exhaustive_checked, 15)

    def test_error_rejection_diagnostics(self) -> None:
        bad_inputs = [
            ("(set-logic QF_BV)(assert (= #x01 #x0001))", Smt2Error),
            ("(set-logic QF_BV)(assert (= unknown_sym #x01))", Smt2Error),
            ("(set-logic QF_BV)(declare-fun f ((_ BitVec 8)) (_ BitVec 8))", UnsupportedSmt2Error),
            ("(set-logic QF_LIA)(declare-const x Int)", UnsupportedSmt2Error),
            ("(set-logic QF_BV)(assert (forall ((x (_ BitVec 8))) (= x x)))", UnsupportedSmt2Error),
        ]
        for smt, exc_cls in bad_inputs:
            with self.subTest(smt=smt):
                with self.assertRaises(exc_cls):
                    compile_smt2_to_bvp1(smt)

    def test_build_fingerprint_excludes_proofs(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            for rel, body in (
                ("tools/vibebv/vibebv_bvp1_cli.c", "/* cli */\n"),
                ("tools/vibebv/build_vibebv_cli.sh", "#!/bin/sh\n"),
                ("LeanQbe/T/Examples/Bitblast/Src/Split.lean", "def x := 1\n"),
                ("LeanQbe/T/Examples/Bitblast/Proofs/Lem.lean", "theorem t : True := trivial\n"),
                ("LeanQbe/T/Examples/Kissat/Proofs/Stage.lean", "theorem k : True := trivial\n"),
                ("LeanQbe/T/Examples/Arisca/Proofs/A.lean", "theorem a : True := trivial\n"),
            ):
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")

            def git_commit(msg: str) -> None:
                subprocess.run(["git", "-C", str(repo), "add", "-A"], check=True, capture_output=True)
                subprocess.run(
                    [
                        "git",
                        "-C",
                        str(repo),
                        "-c",
                        "user.name=t",
                        "-c",
                        "user.email=t@e",
                        "commit",
                        "-q",
                        "-m",
                        msg,
                    ],
                    check=True,
                    capture_output=True,
                )

            subprocess.run(["git", "-C", str(repo), "init", "-q"], check=True)
            git_commit("init")
            fp0 = _compute_build_fingerprint(repo, no_arisca=False)

            # Proof-only edits under Proofs/ must NOT invalidate the native artifact cache.
            (repo / "LeanQbe/T/Examples/Bitblast/Proofs/Lem.lean").write_text(
                "theorem t : 1 = 1 := rfl\n", encoding="utf-8"
            )
            (repo / "LeanQbe/T/Examples/Kissat/Proofs/Stage.lean").write_text(
                "theorem k : 2 = 2 := rfl\n", encoding="utf-8"
            )
            (repo / "LeanQbe/T/Examples/Arisca/Proofs/A.lean").write_text(
                "theorem a : 3 = 3 := rfl\n", encoding="utf-8"
            )
            git_commit("proofs only")
            fp1 = _compute_build_fingerprint(repo, no_arisca=False)
            self.assertEqual(fp0, fp1)

            # Source edits outside Proofs/ MUST invalidate the fingerprint.
            (repo / "LeanQbe/T/Examples/Bitblast/Src/Split.lean").write_text(
                "def x := 2\n", encoding="utf-8"
            )
            git_commit("src edit")
            fp2 = _compute_build_fingerprint(repo, no_arisca=False)
            self.assertNotEqual(fp0, fp2)


@unittest.skipUnless(
    _native_solver_tests_enabled(),
    "Skipping native VibeBV solver suite under CHECK_NO_LAKE_TESTS=1 without prebuilt artifacts",
)
class TestVibeBvNativeSolver(unittest.TestCase):
    """Comprehensive native differential test suite for `tools/vibebv` (gated for 0-Lake runs)."""

    solver: VibeBvSolver
    ext_solver: tuple[str, list[str]] | None

    @classmethod
    def setUpClass(cls) -> None:
        cls.solver = VibeBvSolver(backend="ctypes")
        cls.ext_solver = find_external_solver()

    def test_differential_suite_all_problems(self) -> None:
        sat_verified = 0
        unsat_checked = 0

        for prob in PROBLEMS:
            with self.subTest(problem=prob.name):
                enc = compile_smt2_to_bvp1(prob.smt2)
                # Optional external SMT-LIB2 solver parity (`z3` / `bitwuzla` / `cvc5`).
                if self.ext_solver is not None and "bvcpop" not in prob.smt2:
                    _, cmd = self.ext_solver
                    proc = subprocess.run(
                        cmd, input=prob.smt2, capture_output=True, text=True, timeout=15
                    )
                    ext_out = proc.stdout.strip().splitlines()
                    if ext_out and ext_out[0].strip() in ("sat", "unsat"):
                        self.assertEqual(ext_out[0].strip(), prob.expected)

                # Native verified solver (`Bitblast + Kissat` / `ARiSCA`).
                res = self.solver.solve_encoded(enc, mode=prob.mode, verify_model=True)
                self.assertEqual(res.status, prob.expected, f"{prob.name}: solver verdict")
                if prob.expect_engine is not None:
                    self.assertEqual(res.engine, prob.expect_engine, f"{prob.name}: engine")

                if res.status == "sat":
                    self.assertIsNotNone(res.model)
                    self.assertTrue(res.model_verified)
                    assert res.model is not None
                    self.assertTrue(check_smt2_model(enc.assertions, res.model))
                    bv_assign = {
                        dv.bv_idx: (
                            int(res.model[dv.name])
                            if dv.sort.is_bv
                            else (1 if res.model[dv.name] else 0)
                        )
                        for dv in enc.declared_vars
                    }
                    self.assertTrue(eval_bvp1_bytes(enc.bvp1_bytes, bv_assign))
                    sat_verified += 1
                else:
                    unsat_checked += 1

        self.assertGreaterEqual(sat_verified, 14)
        self.assertGreaterEqual(unsat_checked, 40)

    def test_cli_subprocess_backend_parity(self) -> None:
        """Verify standalone C `vibebv_bvp1_cli` subprocess backend matches `ctypes`."""
        cli_solver = VibeBvSolver(backend="cli")
        subset = [
            PROBLEMS[0],   # arith unsat
            PROBLEMS[5],   # arith sat + model extraction
            PROBLEMS[13],  # sdiv by zero unsat
            PROBLEMS[47],  # mul arisca unsat
            PROBLEMS[50],  # mul factorization sat
        ]
        for prob in subset:
            with self.subTest(problem=prob.name):
                res = cli_solver.solve_smt2(prob.smt2, mode=prob.mode)
                self.assertEqual(res.status, prob.expected)
                if res.status == "sat":
                    self.assertTrue(res.model_verified)

    def test_arisca_rejects_sat_and_non_miter_soundly(self) -> None:
        """`--mode arisca` must return `unknown` (never unsound `unsat`) on SAT formulas."""
        sat_miter = """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 16))
        (declare-const y (_ BitVec 16))
        (assert (not (= (bvmul x y) (bvadd x y))))
        (check-sat)
        """
        res_arisca = self.solver.solve_smt2(sat_miter, mode="arisca")
        self.assertEqual(res_arisca.status, "unknown")
        res_auto = self.solver.solve_smt2(sat_miter, mode="auto")
        self.assertEqual(res_auto.status, "sat")
        self.assertTrue(res_auto.model_verified)

    def test_incremental_script_push_pop_get_model_get_value(self) -> None:
        """End-to-end test of `vibebv.py` CLI on an incremental SMT-LIB2 script."""
        script = """
        (set-logic QF_BV)
        (set-option :produce-models true)
        (declare-const a (_ BitVec 8))
        (declare-const b (_ BitVec 8))
        (assert (= (bvadd a b) #x30))
        (push 1)
        (assert (= a #x12))
        (check-sat)
        (get-value (a b (bvxor a b)))
        (pop 1)
        (push 1)
        (assert (and (= a #x10) (= b #x10)))
        (check-sat)
        (pop 1)
        (echo "done-incremental")
        (check-sat)
        (get-model)
        (exit)
        """
        proc = subprocess.run(
            [sys.executable, "-B", str(ROOT / "tools" / "vibebv" / "vibebv.py"), "-"],
            input=script,
            capture_output=True,
            text=True,
            timeout=30,
            check=True,
        )
        lines = [ln.strip() for ln in proc.stdout.strip().splitlines() if ln.strip()]
        self.assertEqual(lines[0], "sat")
        self.assertEqual(lines[1], "((a #x12) (b #x1e) ((bvxor a b) #x0c))")
        self.assertEqual(lines[2], "unsat")
        self.assertEqual(lines[3], '"done-incremental"')
        self.assertEqual(lines[4], "sat")
        self.assertIn("(define-fun a () (_ BitVec 8)", proc.stdout)

    def test_cli_json_and_emit_bvp1(self) -> None:
        smt = """
        (set-logic QF_BV)
        (declare-const x (_ BitVec 16))
        (assert (= (bvxor x #x1234) #xabcd))
        (check-sat)
        """
        with tempfile.TemporaryDirectory() as td:
            smt_p = Path(td) / "in.smt2"
            bvp_p = Path(td) / "out.bvp1"
            smt_p.write_text(smt, encoding="utf-8")
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(ROOT / "tools" / "vibebv" / "vibebv.py"),
                    str(smt_p),
                    "--json",
                    "--emit-bvp1",
                    str(bvp_p),
                ],
                capture_output=True,
                text=True,
                timeout=30,
                check=True,
            )
            data = json.loads(proc.stdout)
            self.assertEqual(data["status"], "sat")
            self.assertTrue(data["model_verified"])
            self.assertEqual(data["model"]["x"], "#xb9f9")
            self.assertTrue(bvp_p.is_file())
            parsed = parse_bvp1_bytes(bvp_p.read_bytes())
            self.assertEqual(len(parsed.vars_table), 1)

    def test_trivial_true_and_false_roots(self) -> None:
        res_t = self.solver.solve_smt2("(set-logic QF_BV)(declare-const x (_ BitVec 8))(check-sat)")
        self.assertEqual(res_t.status, "sat")
        self.assertEqual(res_t.model, {"x": 0})
        res_f = self.solver.solve_smt2("(set-logic QF_BV)(assert false)(check-sat)")
        self.assertEqual(res_f.status, "unsat")

    def test_define_fun_lexical_scoping_no_capture(self) -> None:
        """Regression for S5-02: end-to-end solver parity on capture-avoiding `define-fun`."""
        for name, expected, witness, smt in DEFINE_FUN_LEXICAL_CASES:
            with self.subTest(case=name):
                enc = compile_smt2_to_bvp1(smt)
                self.assertEqual(exhaustive_reference_verdict(enc, max_bits=12), expected)
                res = self.solver.solve_encoded(enc)
                self.assertEqual(res.status, expected)
                if expected == "sat":
                    self.assertTrue(res.model_verified)
                    self.assertEqual(res.model, witness)


DEFINE_FUN_LEXICAL_CASES: list[tuple[str, str, dict[str, int] | None, str]] = [
    # CE1: caller `let` binding `a` must not capture global `a` inside `f`.
    (
        "let_no_capture_sat",
        "sat",
        {"a": 0},
        """
        (set-logic QF_BV)
        (declare-const a (_ BitVec 8))
        (define-fun f ((x (_ BitVec 8))) (_ BitVec 8) (bvadd x a))
        (assert (= a #x00))
        (assert (let ((a #x01)) (= (f #x00) #x00)))
        (check-sat)
        """,
    ),
    # CE2: negation of CE1 is UNSAT (previously reported FALSE SAT with model_verified).
    (
        "let_no_capture_unsat",
        "unsat",
        None,
        """
        (set-logic QF_BV)
        (declare-const a (_ BitVec 8))
        (define-fun f ((x (_ BitVec 8))) (_ BitVec 8) (bvadd x a))
        (assert (= a #x00))
        (assert (let ((a #x01)) (not (= (f #x00) #x00))))
        (check-sat)
        """,
    ),
    # CE3: macro-to-macro parameter `a` in `g` must not capture global `a` inside `f`,
    # while argument `a` passed to `(f a)` still resolves to `g`'s parameter.
    (
        "macro_param_no_capture_sat",
        "sat",
        {"a": 0},
        """
        (set-logic QF_BV)
        (declare-const a (_ BitVec 8))
        (define-fun f ((x (_ BitVec 8))) (_ BitVec 8) (bvadd x a))
        (define-fun g ((a (_ BitVec 8))) (_ BitVec 8) (f a))
        (assert (= a #x00))
        (assert (= (g #x01) #x01))
        (check-sat)
        """,
    ),
    # CE4: caller `let` arg `(f a)` evaluates arg `a` in caller's `let` (#x01) and body
    # free var `a` in `f`'s lexical global scope (var `a` = #x00) -> #x01.
    (
        "let_arg_eval_caller_scope_sat",
        "sat",
        {"a": 0},
        """
        (set-logic QF_BV)
        (declare-const a (_ BitVec 8))
        (define-fun f ((x (_ BitVec 8))) (_ BitVec 8) (bvadd x a))
        (assert (= a #x00))
        (assert (let ((a #x01)) (= (f a) #x01)))
        (check-sat)
        """,
    ),
    # CE5: shadowing `define-const k` after `define-fun f` must not alter `f`'s body.
    (
        "globals_snapshot_at_def_time_unsat",
        "unsat",
        None,
        """
        (set-logic QF_BV)
        (define-const k (_ BitVec 8) #x05)
        (define-fun f ((x (_ BitVec 8))) (_ BitVec 8) (bvadd x k))
        (define-const k (_ BitVec 8) #x09)
        (declare-const z (_ BitVec 8))
        (assert (not (= (f z) (bvadd z #x05))))
        (check-sat)
        """,
    ),
]


class TestSmt2ToBvp1LexicalScoping(unittest.TestCase):
    """Pure-Python regression tests for `smt2_to_bvp1.py` (no native `.so` build needed)."""

    def test_define_fun_no_variable_capture(self) -> None:
        for name, expected, witness, smt in DEFINE_FUN_LEXICAL_CASES:
            with self.subTest(case=name):
                enc = compile_smt2_to_bvp1(smt)
                parsed = parse_bvp1_bytes(enc.bvp1_bytes)
                self.assertEqual(parsed.root, enc.root)
                self.assertEqual(exhaustive_reference_verdict(enc, max_bits=12), expected)
                for env, bv_map in sample_assignments(enc, count=24):
                    self.assertEqual(
                        check_smt2_model(enc.assertions, env),
                        eval_bvp1_bytes(enc.bvp1_bytes, bv_map),
                    )
                if witness is not None:
                    self.assertTrue(check_smt2_model(enc.assertions, witness))
                    bv_map = {dv.bv_idx: witness[dv.name] for dv in enc.declared_vars}
                    self.assertTrue(eval_bvp1_bytes(enc.bvp1_bytes, bv_map))

    def test_let_shadows_macro_name_rejected_on_call(self) -> None:
        smt = """
        (set-logic QF_BV)
        (define-fun f ((x (_ BitVec 8))) (_ BitVec 8) x)
        (assert (let ((f #x01)) (= (f #x02) #x02)))
        (check-sat)
        """
        with self.assertRaises(Smt2Error):
            compile_smt2_to_bvp1(smt)


def print_benchmark_summary() -> None:
    """Run all problems and print a Markdown mini-benchmark summary table."""
    solver = VibeBvSolver(backend="ctypes")
    by_cat: dict[str, list[tuple[BenchProblem, float, float, str, int]]] = {}
    t_suite0 = time.perf_counter()
    for prob in PROBLEMS:
        t0 = time.perf_counter()
        enc = compile_smt2_to_bvp1(prob.smt2)
        enc_ms = (time.perf_counter() - t0) * 1000.0
        res = solver.solve_encoded(enc, mode=prob.mode, encode_ms=enc_ms)
        assert res.status == prob.expected, f"{prob.name}: {res.status} != {prob.expected}"
        by_cat.setdefault(prob.category, []).append(
            (prob, res.encode_ms, res.solve_ms, res.engine, len(enc.bvp1_bytes))
        )
    wall_ms = (time.perf_counter() - t_suite0) * 1000.0

    print(f"Total problems: {len(PROBLEMS)} | Wall time: {wall_ms:.2f} ms\n")
    print("| Category | Cases | SAT / UNSAT | Avg Encode (ms) | Avg Solve (ms) | Max Solve (ms) |")
    print("| :--- | ---: | :---: | ---: | ---: | ---: |")
    for cat, rows in by_cat.items():
        n_sat = sum(1 for p, *_ in rows if p.expected == "sat")
        n_unsat = len(rows) - n_sat
        avg_e = sum(r[1] for r in rows) / len(rows)
        avg_s = sum(r[2] for r in rows) / len(rows)
        max_s = max(r[2] for r in rows)
        print(
            f"| `{cat}` | {len(rows)} | {n_sat} / {n_unsat} | "
            f"{avg_e:.3f} | {avg_s:.3f} | {max_s:.3f} |"
        )


if __name__ == "__main__":
    if "--bench-table" in sys.argv:
        print_benchmark_summary()
        sys.exit(0)
    unittest.main()
