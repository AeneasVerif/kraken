/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.SepTree
import LeanQbe.T.Native.Std3Guard
meta import Kraken.Mem
meta import Lean.Elab.Command

/-!
# `LimbGrindV2Test`: Unit Tests for Auto-Wired `LimbGrind V2`, `@[fc_limb]`, & `c0_limb`

Tests verifying:
1. Auto-wiring into `C0Grind` with ZERO extra `LimbGrind` import and ZERO `open scoped`.
2. Generic multi-radix `evalRadix` / `radixPow` / `RadixBound` and `limbsVal` compatibility.
3. `@[fc_limb]` `SimpleScopedEnvExtension` registration of downstream evaluators (`evalSat64`,
   `eval56Mock`), opaque bases (`mockP256`), and bridges without dependency inversion.
4. `c0_limb` under realistic spatial/AST noise (`Mem 64`, `array64`, `⋆`, `wp`, `Env`, `Expr`),
   closing symbolic `2^(64*(i+j))` schoolbook/MAC carry chains, 4-step Montgomery chains,
   Karatsuba `Nat`-subtraction identities, and bounded product-sum column inequalities.
5. `limbBitLen` / `radixLen` / `trimLen` bridges + `#grind_lint check` + strict `<= std3` axioms.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LimbGrindV2Test

open LeanQbe.T LeanQbe.T.C0Grind LeanQbe.T.LimbGrind Std.ExtHashMap

section

/-! ## 1. Downstream Suite Mock Evaluators Registered via `@[fc_limb]` -/

def evalSat64 : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2 ^ 64 * evalSat64 xs

def eval56Mock : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2 ^ 56 * eval56Mock xs

def MockLimbs64 (n : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧ ∀ x ∈ xs, x < 2 ^ 64

def mockP256 : Nat := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

def mockBitLen (n : Nat) : Nat :=
  if n = 0 then 0 else 1 + mockBitLen (n / 2)
termination_by n

@[local fc_limb] theorem evalSat64_eq_evalRadix (xs : List Nat) :
    evalSat64 xs = evalRadix (2 ^ 64) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [evalSat64, evalRadix, ih]

@[local fc_limb] theorem eval56Mock_eq_evalRadix (xs : List Nat) :
    eval56Mock xs = evalRadix (2 ^ 56) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [eval56Mock, evalRadix, ih]

@[local fc_limb] theorem mockBitLen_eq_bitLen (n : Nat) : mockBitLen n = limbBitLen n :=
  bitLen_eq_of_div2_rec (fun k => by conv => lhs; unfold mockBitLen) n

attribute [local fc_limb base] mockP256

/-! ## 2. Auto-Wired `C0Grind` Homomorphisms (Zero Extra Import, Zero `open scoped`) -/

theorem test_autowired_c0_grind_evalRadix_and_limbsVal
    (m : Mem 64) (p : BitVec 64) (xs : List (BitVec 64)) (R : Mem 64 → Prop)
    (_hm : (array64 p xs ⋆ R) m)
    (a b : BitVec 64) (u v : Nat) :
    limbsVal [a, b] = a.toNat + 2 ^ 64 * b.toNat ∧
    evalRadix (2 ^ 56) [u, v] = u + 2 ^ 56 * v ∧
    limbsVal (List.replicate 4 (0#64)) = 0 := by
  c0_grind

/-! ## 3. `c0_limb` Under Spatial/AST Noise: Symbolic Carry & Schoolbook MAC Chains -/

theorem test_symbolic_mul1_inv_step
    (m : Mem 64) (out a b : BitVec 64) (aXs bXs outXs : List (BitVec 64)) (R : Mem 64 → Prop)
    (_hm : (array64 out outXs ⋆ array64 a aXs ⋆ array64 b bXs ⋆ R) m)
    (Γ : Env) (Q : Post [i64]) (X : XPost) (k : Expr Val Cont [i64]) (_hwp : wp Γ Q X k m)
    {step outP bP a0 carry s cy bj j : Nat}
    (hInv : outP + 2 ^ (64 * j) * carry = bP * a0)
    (hStep : s + 2 ^ (64 * step) * cy = bj * a0 + carry) :
    (outP + 2 ^ (64 * j) * s) + 2 ^ (64 * (j + step)) * cy =
      (bP + 2 ^ (64 * j) * bj) * a0 := by
  c0_limb

theorem test_symbolic_addmul1_inv_step
    (m : Mem 64) (out a b : BitVec 64) (aXs bXs outXs : List (BitVec 64)) (R : Mem 64 → Prop)
    (_hm : (array64 out outXs ⋆ array64 a aXs ⋆ array64 b bXs ⋆ R) m)
    {step outPre outNew aPrev carry cy ai cur o bj bPre i j : Nat}
    (hSwap : outNew + 2 ^ (64 * (i + j)) * cur = outPre + 2 ^ (64 * (i + j)) * o)
    (hStep : o + 2 ^ (64 * step) * cy = cur + bj * ai + carry)
    (hInv : outPre + 2 ^ (64 * (i + j)) * carry = aPrev + 2 ^ (64 * i) * (bPre * ai)) :
    outNew + 2 ^ (64 * (i + (j + step))) * cy =
      aPrev + 2 ^ (64 * i) * ((bPre + 2 ^ (64 * j) * bj) * ai) := by
  c0_limb

theorem test_limbsVal_take_set_row0_step
    (m : Mem 64) (out b : BitVec 64) (outXs bXs : List (BitVec 64)) (R : Mem 64 → Prop)
    (_hm : (array64 out outXs ⋆ array64 b bXs ⋆ R) m)
    {j : Nat} {av0 carry0 s cy : BitVec 64}
    (hjO : j < outXs.length) (hjB : j < bXs.length)
    (hInv : limbsVal (outXs.take j) + 2 ^ (64 * j) * carry0.toNat =
      limbsVal (bXs.take j) * av0.toNat)
    (hStep : s.toNat + 2 ^ 64 * cy.toNat = (bXs[j]'hjB).toNat * av0.toNat + carry0.toNat) :
    limbsVal ((outXs.set j s).take (j + 1)) + 2 ^ (64 * (j + 1)) * cy.toNat =
      limbsVal (bXs.take (j + 1)) * av0.toNat := by
  c0_limb

/-! ## 4. `@[fc_limb]` Multi-Radix Evaluators, Montgomery Chains, & `RadixBound` -/

theorem test_fc_limb_mont4_chain
    {S0 S1 S2 S3 S4 Q0 Q1 Q2 Q3 : Nat}
    (h1 : 2 ^ 64 * S1 = S0 + Q0 * mockP256)
    (h2 : 2 ^ 64 * S2 = S1 + Q1 * mockP256)
    (h3 : 2 ^ 64 * S3 = S2 + Q2 * mockP256)
    (h4 : 2 ^ 64 * S4 = S3 + Q3 * mockP256) :
    2 ^ 256 * S4 = S0 + mockP256 * evalSat64 [Q0, Q1, Q2, Q3] := by
  c0_limb

theorem test_fc_limb_evalSat64_split5 (u0 u1 u2 u3 u4 : Nat) :
    evalSat64 [u0, u1, u2, u3, u4] = evalSat64 [u0, u1, u2, u3] + 2 ^ 256 * u4 := by
  c0_limb

theorem test_fc_limb_eval56_borrow_chain
    {d0 d1 w0 w1 a0 a1 b0 b1 : Nat}
    (h0 : d0 + b0 = a0 + w0 * 2 ^ 56)
    (h1 : d1 + b1 + w0 = a1 + w1 * 2 ^ 56) :
    eval56Mock [d0, d1] + eval56Mock [b0, b1] =
      eval56Mock [a0, a1] + w1 * (2 ^ 56 * 2 ^ 56) := by
  c0_limb

theorem test_fc_limb_karatsuba_nat_sub (a0 a4 b0 b4 : Nat) :
    (a0 + a4) * (b0 + b4) - a0 * b0 = a0 * b4 + a4 * b0 + a4 * b4 := by
  c0_limb

theorem test_radixBound_and_prod_sum_bound
    {a0 a1 b0 b1 : Nat}
    (ha0 : a0 < 2 ^ 57) (ha1 : a1 < 2 ^ 57) (hb0 : b0 < 2 ^ 57) (hb1 : b1 < 2 ^ 57) :
    MockLimbs64 4 [0xffffffffffffffff, 0x00000000ffffffff, 0, 1] ∧
    RadixBound 2 (2 ^ 119) [a0 * b0, a0 * b1 + a1 * b0] := by
  constructor <;> c0_limb

theorem test_bitLen_bridge (n : Nat) (hn : n ≠ 0) (k : Nat) :
    mockBitLen (n * 2 ^ k) = mockBitLen n + k := by
  c0_limb [bitLen_mul_two_pow hn k]

/-! ## 4b. Concurrent `Elab.async` Cache & `try`-Rollback Regression Tests -/

private def asyncLimbUnfold : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2 ^ 64 * asyncLimbUnfold xs

attribute [local fc_limb unfold] asyncLimbUnfold

theorem test_limb_async_race_early
    (a b : BitVec 64) (hab : b.toNat ≤ a.toNat) (u0 u1 : Nat) :
    (BitVec.ult a b = false) ∧ (asyncLimbUnfold [u0, u1] = u0 + 2 ^ 64 * u1) := by
  have _d1 : (List.range 60).length = 60 := by decide
  have _d2 : (List.range 60).length = 60 := by decide
  constructor
  · try (c0_limb; fail)
    c0_limb
  · try (c0_limb; fail)
    c0_limb

theorem test_limb_async_race_late
    (a b : BitVec 64) (hab : b.toNat ≤ a.toNat) (u0 u1 : Nat) :
    (BitVec.ult a b = false) ∧ (asyncLimbUnfold [u0, u1] = u0 + 2 ^ 64 * u1) := by
  constructor <;> c0_limb

/-! ## 5. Strict `<= std3` Axiom & E-Match Lint Checks -/

#grind_lint check in LeanQbe.T.LimbGrind

#assert_std3 test_limb_async_race_early
#assert_std3 test_limb_async_race_late

#assert_std3 test_autowired_c0_grind_evalRadix_and_limbsVal
#assert_std3 test_symbolic_mul1_inv_step
#assert_std3 test_symbolic_addmul1_inv_step
#assert_std3 test_limbsVal_take_set_row0_step
#assert_std3 test_fc_limb_mont4_chain
#assert_std3 test_fc_limb_evalSat64_split5
#assert_std3 test_fc_limb_eval56_borrow_chain
#assert_std3 test_fc_limb_karatsuba_nat_sub
#assert_std3 test_radixBound_and_prod_sum_bound
#assert_std3 test_bitLen_bridge

meta section
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
  for (declName, _) in env.constants.map₂.toList do
    let n := declName.toString
    if (hasSub n "test_limb_async_race_early" ||
        hasSub n "test_limb_async_race_late") && hasSub n "_simp_" then
      throwError "async cache regression: unexpected `_simp_` aux lemma minted: {n}"
end

end

end LeanQbeTest.T.LimbGrindV2Test
