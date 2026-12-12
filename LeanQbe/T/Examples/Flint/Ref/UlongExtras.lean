/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Init.Omega

/-!
# Pure Mathematical Reference for FLINT `ulong_extras`, `nmod`, & `nmod_vec`
  (`Flint/Ref/UlongExtras.lean`)

Zero-C0, zero-Kraken, zero-tactic pure `Nat` reference definitions matching upstream FLINT 3:
* `mollerInv d`: exact Möller–Granlund 2-by-1 reciprocal `⌊(2^128 - 1) / d⌋ - 2^64`
* `nmodNorm n`: leading-zero normalization shift `63 - Nat.log2 n` (`< 64` for `1 ≤ n < 2^64`)
* `shoupPrecomp w n`: Shoup precomputed quotient `⌊(w * 2^64) / n⌋`
* `nmodVecDot n xs ys`: exact modular dot product `(∑ x_i * y_i) % n`
* `NmodExecValid`: top-level specification predicate for `flint_nmod_exec`
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Flint.Ref

/-- Machine word modulus `B = 2^64`. -/
abbrev wordBase : Nat := 2 ^ 64

/-- Exact Möller–Granlund 2-by-1 precomputed reciprocal for normalized `2^63 ≤ d < 2^64`. -/
def mollerInv (d : Nat) : Nat :=
  (2 ^ 128 - 1) / d - 2 ^ 64

/-- Leading-zero normalization shift matching `c0_clz64(n)` for `1 ≤ n < 2^64`. -/
def nmodNorm (n : Nat) : Nat :=
  if n = 0 then 64 else 63 - Nat.log2 n

/-- Exact Shoup precomputed multiplier `⌊(w * 2^64) / n⌋`. -/
def shoupPrecomp (w n : Nat) : Nat :=
  (w * 2 ^ 64) / n

/-- Exact modular addition `(a + b) % n`. -/
def nmodAddRef (a b n : Nat) : Nat := (a + b) % n

/-- Exact modular subtraction `(a + n - b) % n` (for `a, b < n`). -/
def nmodSubRef (a b n : Nat) : Nat := (a + n - b) % n

/-- Exact modular negation `(n - a) % n` (for `a < n`). -/
def nmodNegRef (a n : Nat) : Nat := if a = 0 then 0 else n - a

/-- Exact modular multiplication `(a * b) % n`. -/
def nmodMulRef (a b n : Nat) : Nat := (a * b) % n

/-- Exact modular exponentiation `(a ^ e) % n`. -/
def nmodPowRef (a e n : Nat) : Nat := (a ^ e) % n

/-- Raw integer dot product `∑_{i < k} xs[i] * ys[i]`. -/
def rawVecDot : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + rawVecDot xs ys

/-- Exact modular vector dot product `(∑ x_i * y_i) % n`. -/
def nmodVecDotRef (n : Nat) (xs ys : List Nat) : Nat :=
  rawVecDot xs ys % n

/-- Exact elementwise modular vector addition. -/
def nmodVecAddRef (n : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => ((x + y) % n) :: nmodVecAddRef n xs ys

/-- Exact elementwise modular vector subtraction. -/
def nmodVecSubRef (n : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => ((x + n - y) % n) :: nmodVecSubRef n xs ys

/-- Exact elementwise modular vector negation. -/
def nmodVecNegRef (n : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => nmodNegRef x n :: nmodVecNegRef n xs

/-- Exact elementwise modular scalar multiplication. -/
def nmodVecScalarMulRef (n c : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => ((x * c) % n) :: nmodVecScalarMulRef n c xs

/-- Command tags for `flint_nmod_exec`. -/
abbrev flintNmodOpPow : Nat := 0
abbrev flintNmodOpGcdinv : Nat := 1
abbrev flintNmodOpVecDot : Nat := 2
abbrev flintNmodOpVecAdd : Nat := 3
abbrev flintNmodOpVecShoup : Nat := 4

/-- Semantic validity predicate for `flint_nmod_exec` on decoded 64-bit word lists. -/
def NmodExecValid (inWs auxWs outWs : List Nat) : Prop :=
  3 ≤ inWs.length ∧ 4 ≤ outWs.length ∧
  let op := inWs.getD 0 0
  let n := inWs.getD 1 0
  0 < n ∧
  ((op = flintNmodOpPow ∧ 4 ≤ inWs.length ∧
      let a := inWs.getD 2 0
      let e := inWs.getD 3 0
      a < n ∧ outWs.getD 0 0 = (a ^ e) % n) ∨
   (op = flintNmodOpGcdinv ∧ 5 ≤ outWs.length ∧
      let a := inWs.getD 2 0
      let g := outWs.getD 0 0
      let s := outWs.getD 1 0
      a < n ∧ g = Nat.gcd a n ∧ s < n ∧ (s * a) % n = g % n) ∨
   (op = flintNmodOpVecDot ∧
      let len := inWs.getD 2 0
      len ≤ inWs.length - 3 ∧ len ≤ auxWs.length ∧
      let v1 := (inWs.drop 3).take len
      let v2 := auxWs.take len
      (∀ x ∈ v1, x < n) ∧ (∀ y ∈ v2, y < n) ∧
      outWs.getD 0 0 = nmodVecDotRef n v1 v2) ∨
   (op = flintNmodOpVecAdd ∧
      let len := inWs.getD 2 0
      len ≤ inWs.length - 3 ∧ len ≤ auxWs.length ∧ len ≤ outWs.length - 3 ∧
      let v1 := (inWs.drop 3).take len
      let v2 := auxWs.take len
      (∀ x ∈ v1, x < n) ∧ (∀ y ∈ v2, y < n) ∧
      outWs.take len = nmodVecAddRef n v1 v2) ∨
   (op = flintNmodOpVecShoup ∧ 4 ≤ inWs.length ∧ n ≤ 2 ^ 63 ∧
      let len := inWs.getD 2 0
      let c := inWs.getD 3 0
      c < n ∧ len ≤ inWs.length - 4 ∧ len ≤ outWs.length - 3 ∧
      let v1 := (inWs.drop 4).take len
      outWs.take len = nmodVecScalarMulRef n c v1))

end LeanQbe.T.Examples.Flint.Ref
