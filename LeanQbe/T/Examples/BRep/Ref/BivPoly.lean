/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly

/-!
# Pure Mathematical Reference Model for Bivariate Polynomials `ℤ[s][t]` & BKS Walls
  (`BRep/Ref/BivPoly.lean`)

Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` C0/Spec/Proof imports, zero Mathlib).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-- Bivariate polynomial `∑_{j=0}^{len-1} c_j(s) * t^j ∈ ℤ[s][t]`. -/
abbrev BivZPoly := List FmpzPoly

/-- Normalized `ℤ[s][t]` polynomial: every coefficient is normalized in `ℤ[s]` and
the leading `t`-coefficient (if nonempty) is nonzero. -/
def bivIsNormal (F : BivZPoly) : Prop :=
  (∀ c ∈ F, zPolyIsNormal c) ∧
  match F.reverse with
  | [] => True
  | c :: _ => c ≠ []

/-- Strip trailing empty `ℤ[s]` coefficients. -/
def bivNormalise (F : BivZPoly) : BivZPoly :=
  (F.reverse.dropWhile fun c => c.isEmpty).reverse

/-- Exact `CReal` evaluation of univariate `ℤ[s]` polynomial at `x : CReal` (Horner). -/
def evalZPolyCReal : FmpzPoly → CReal → CReal
  | [], _ => (0 : CReal)
  | c :: rest, x => CReal.ofRat (Rat.ofInt c) + x * evalZPolyCReal rest x

/-- Exact `CReal` evaluation of bivariate `ℤ[s][t]` polynomial at `(s, t) : CReal × CReal`. -/
def evalBivZPolyCReal : BivZPoly → CReal → CReal → CReal
  | [], _, _ => (0 : CReal)
  | c :: rest, s, t => evalZPolyCReal c s + t * evalBivZPolyCReal rest s t

/-- Formal partial derivative `∂F / ∂t` in `ℤ[s][t]`. -/
def bivDerivTAux (k : Nat) : BivZPoly → BivZPoly
  | [] => []
  | c :: rest => zPolyNormalise (c.map (· * Int.ofNat k)) :: bivDerivTAux (k + 1) rest

def bivDerivT : BivZPoly → BivZPoly
  | [] => []
  | _ :: rest => bivNormalise (bivDerivTAux 1 rest)

/-- Maximum `s`-degree across all nonzero `t`-coefficients of `F`. -/
def bivMaxDegS : BivZPoly → Nat
  | [] => 0
  | c :: rest => max (if c.isEmpty then 0 else c.length - 1) (bivMaxDegS rest)

/-- Integer power in `CReal`. -/
def crealPow : CReal → Nat → CReal
  | _, 0 => (1 : CReal)
  | x, n + 1 => x * crealPow x n

/-- Specialize bivariate polynomial `F ∈ ℤ[s][t]` at integer `s = n : Int`,
yielding `F(n, t) ∈ ℤ[t]`. -/
def bivEvalSInt (F : BivZPoly) (n : Int) : FmpzPoly :=
  F.map fun c => evalZPolyInt c n

/-- Exact vertical content characterization in `ℤ[s]`: `C` is a GCD of all `t`-coefficients of `F`
(`C = []` iff `F = []` when `F` is normalized). -/
def bivIsContentS (F : BivZPoly) (C : FmpzPoly) : Prop :=
  (F = [] → C = []) ∧
  (F ≠ [] → C ≠ []) ∧
  (∀ c ∈ F, zPolyDivides C c) ∧
  (∀ d : FmpzPoly, (∀ c ∈ F, zPolyDivides d c) → zPolyDivides d C)

/-- Exact vertical primitivity in `ℤ[s]`: every common divisor `d ∈ ℤ[s]` of all
`t`-coefficients of `Prim` is a unit (`d ∣ 1`, so `d.length ≤ 1` when normalized). -/
def bivIsPrimitiveS (Prim : BivZPoly) : Prop :=
  ∀ d : FmpzPoly, (∀ p ∈ Prim, zPolyDivides d p) →
    zPolyDivides d zPolyOne ∧ (zPolyIsNormal d → d.length ≤ 1)

/-- Exact bivariate Sylvester resultant specification in `ℤ[s]`:
`Res` agrees with the exact univariate integer resultant `zPolyResultant (F(n, ·)) (G(n, ·))`
at every integer `n` where the leading `t`-coefficients of `F` and `G` do not vanish
(uniquely determining `Res ∈ ℤ[s]`). -/
def bivIsResultantT (F G : BivZPoly) (Res : FmpzPoly) : Prop :=
  ∀ n : Int,
    (F = [] ∨ evalZPolyInt (F.getD (F.length - 1) []) n ≠ 0) →
    (G = [] ∨ evalZPolyInt (G.getD (G.length - 1) []) n ≠ 0) →
    evalZPolyInt Res n = zPolyResultant (bivEvalSInt F n) (bivEvalSInt G n)

end

end LeanQbe.T.Examples.BRep.Ref
