/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Sem
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Polynomial Pure Definitions (`Arisca.Spec.Poly.Base`)

Shared monomial word-count, permutation, exclusion-sum, symbol-bound, and `addQSyms` definitions
(`monoTotalWords`, `PermN`, `strictIncBelow`, `nonBxRangeSum`, `nonBxTermSum`, `SymsBound`,
`addQSyms`).
Zero `: Spec` contracts, zero `Src.*` imports, zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Spec

/-- Sum of stored monomial slice word lengths `(pool[tm[i]] + 1)` for `i < n`. -/
@[expose] def monoTotalWords (pool tm : List (BitVec 32)) (n : Nat) : Nat :=
  (List.range n).foldl
    (fun acc i => acc + ((pool.getD (tm.getD i 0#32).toNat 0#32).toNat + 1)) 0

/-- `xs[0..n)` is a permutation of `0..n`. -/
@[expose] def PermN (xs : List (BitVec 32)) (n : Nat) : Prop :=
  ((List.range n).map (fun i => (xs.getD i 0#32).toNat)).Perm (List.range n)

/-- `bx[0..nb)` is strictly increasing with all entries `< n`. -/
@[expose] def strictIncBelow (bx : List (BitVec 32)) (nb n : Nat) : Prop :=
  (∀ p < nb, (bx.getD p 0#32).toNat < n) ∧
  (∀ p, p + 1 < nb → (bx.getD p 0#32).toNat < (bx.getD (p + 1) 0#32).toNat)

/-- Sum of `termEval` over `i ∈ [lo, lo + len)` excluding indices appearing in `bx[0..nb)`. -/
@[expose] def nonBxRangeSum (nOut : Nat) (σ : Nat → Bool) (pool tm : List (BitVec 32))
    (tl th : List (BitVec 64)) (bx : List (BitVec 32)) (nb lo len : Nat) : BitVec nOut :=
  (List.range len).foldl (fun acc d =>
    let i := lo + d
    if (bx.take nb).any (fun x => x.toNat == i) then acc
    else acc + termEval nOut σ pool tm tl th i) 0#nOut

/-- Sum of non-`bx` terms in `[0, n)`. -/
@[expose] def nonBxTermSum (nOut : Nat) (σ : Nat → Bool) (pool tm : List (BitVec 32))
    (tl th : List (BitVec 64)) (bx : List (BitVec 32)) (nb n : Nat) : BitVec nOut :=
  nonBxRangeSum nOut σ pool tm tl th bx nb 0 n

/-- Every symbol appearing in monomial slices `0 .. n - 1` has wire index `x / 2 < bd`. -/
@[expose] def SymsBound (pool mOff : List (BitVec 32)) (n bd : Nat) : Prop :=
  ∀ i < n, ∀ x ∈ symListAt pool (mOff.getD i 0#32).toNat, x / 2 < bd

/-- Expected symbol list for `ar_add_q(cx, len, s0, s1, l, h)`. -/
@[expose] def addQSyms (len s0 s1 : Nat) : List Nat :=
  if len = 0 then [] else if len = 1 then [s0] else [s0, s1]

end LeanQbe.T.Examples.Arisca.Spec.Poly

end
