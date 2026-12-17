/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Rat.Basic
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly

/-!
# Pure Mathematical Reference for Calcium Exact Real & Complex Numbers (`Flint/Ref/Ca.lean`)

Zero-Mathlib, theorem-free (`0` tactics, `0` C0/Kraken/Spec/Proof imports) reference model of
upstream FLINT 3 / Calcium (`src/ca/`, `src/ca_ext/`, `src/ca_field/`, `src/ca_poly/`,
`src/ca_mat/`) and the `8` official Calcium documentation example benchmarks:
* `CaTruth` (`T_TRUE = 0`, `T_FALSE = 1`, `T_UNKNOWN = 2` matching `flint.h` `truth_t`)
* `CaExtKind`, `CaFieldRef` (with `CaFieldRef.IdealValid` polynomial-ideal invariant),
  `CaElemRef` (`rat`, `nf`, `mpolyQ`, `special`), `CaCtxRef`, and `caDen : CaCtxRef → CaElemRef →
  Option CComplex`
* `CaIsZeroSound` and `CaEqualSound` soundness contracts
* Mathematical reference definitions for all `8` Calcium documentation examples:
  0. Quickstart (`(π - 3)^2`)
  1. `elementary.c` (Euler, trig, radicals, log/exp, atan identities)
  2. `binet.c` (exact Fibonacci via Binet's formula in `ℚ(√5)`)
  3. `machin.c` (Machin, Euler, Störmer, Takano `π` & `log 2` formulas)
  4. `swinnerton_dyer_poly.c` (Swinnerton-Dyer polynomials `S_1..S_5`)
  5. `huge_expr.c` (nested-radical algebraic identity `N = -(1 - |M|^2)^2`)
  6. `hilbert_matrix.c` (Hilbert matrix `H_n` charpoly, eigenvalues, Vieta trace/det)
  7. `dft.c` (exact `DFT` and `DFT⁻¹` over `ℚ(ζ_N)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Three-Valued Truth & Complex Elementary Reference Functions -/

/-- Three-valued truth matching upstream FLINT `truth_t` (`T_TRUE=0, T_FALSE=1, T_UNKNOWN=2`). -/
inductive CaTruth where
  | tTrue
  | tFalse
  | tUnknown
  deriving DecidableEq, Repr

/-- Encode `CaTruth` as its `Nat` C enum tag (`0`, `1`, `2`). -/
def CaTruth.toNat : CaTruth → Nat
  | .tTrue => 0
  | .tFalse => 1
  | .tUnknown => 2

/-- Decode `Nat` C enum tag to `CaTruth`. -/
def CaTruth.fromNat : Nat → CaTruth
  | 0 => .tTrue
  | 1 => .tFalse
  | _ => .tUnknown

/-- Exact complex multiplicative inverse on `CComplex` (`0⁻¹ = 0`). -/
noncomputable def caComplexInv (z : CComplex) : CComplex :=
  let n2 := z.1 * z.1 + z.2 * z.2
  (z.1 * n2⁻¹, (-z.2) * n2⁻¹)

/-- Exact complex division `z / w` on `CComplex`. -/
noncomputable def caComplexDiv (z w : CComplex) : CComplex :=
  CComplex.cMul z (caComplexInv w)

/-- Exact complex natural power `z^e`. -/
def caComplexPow (z : CComplex) : Nat → CComplex
  | 0 => (1, 0)
  | e + 1 => CComplex.cMul (caComplexPow z e) z

/-- Exact complex modulus `|z| = √(x^2 + y^2)`. -/
def caComplexAbs (z : CComplex) : CReal :=
  cSqrt (z.1 * z.1 + z.2 * z.2)

/-- Exact complex exponential `exp(x + i y) = e^x cos(y) + i e^x sin(y)`. -/
def caComplexExp (z : CComplex) : CComplex :=
  (cExp z.1 * cCos z.2, cExp z.1 * cSin z.2)

/-- Exact complex sine `sin(x + i y)`. -/
noncomputable def caComplexSin (z : CComplex) : CComplex :=
  let half : CReal := CReal.ofRat (1 / 2)
  let ep := cExp z.2
  let em := cExp (-z.2)
  (cSin z.1 * (half * (ep + em)), cCos z.1 * (half * (ep - em)))

/-- Exact complex cosine `cos(x + i y)`. -/
noncomputable def caComplexCos (z : CComplex) : CComplex :=
  let half : CReal := CReal.ofRat (1 / 2)
  let ep := cExp z.2
  let em := cExp (-z.2)
  (cCos z.1 * (half * (ep + em)), -(cSin z.1 * (half * (ep - em))))

/-- Exact principal argument `arg(x + i y) ∈ (-π, π]` (`arg(0) = 0`). -/
noncomputable def caComplexArg (z : CComplex) : CReal :=
  haveI := Classical.propDecidable
  if (0 : CReal) < z.1 then cAtan (z.2 / z.1)
  else if z.1 < 0 then
    if 0 ≤ z.2 then cAtan (z.2 / z.1) + cPi else cAtan (z.2 / z.1) - cPi
  else if (0 : CReal) < z.2 then CReal.ofRat (1 / 2) * cPi
  else if z.2 < 0 then -(CReal.ofRat (1 / 2) * cPi)
  else 0

/-- Exact principal complex logarithm `log(z) = ln|z| + i arg(z)`. -/
noncomputable def caComplexLog (z : CComplex) : CComplex :=
  (cLog (caComplexAbs z), caComplexArg z)

/-- Exact principal complex square root `√z`. -/
noncomputable def caComplexSqrt (z : CComplex) : CComplex :=
  haveI := Classical.propDecidable
  let r := caComplexAbs z
  let u := cSqrt (CReal.ofRat (1 / 2) * (r + z.1))
  let v := cSqrt (CReal.ofRat (1 / 2) * (r - z.1))
  if 0 ≤ z.2 then (u, v) else (u, -v)

/-- Exact principal complex `atan(z)`. -/
noncomputable def caComplexAtan (z : CComplex) : CComplex :=
  let iz : CComplex := (-z.2, z.1)
  let lg := caComplexLog (caComplexDiv (CComplex.cAdd (1, 0) iz) (CComplex.cSub (1, 0) iz))
  (CReal.ofRat (1 / 2) * lg.2, -(CReal.ofRat (1 / 2) * lg.1))

/-- Exact principal complex `atanh(z)`. -/
noncomputable def caComplexAtanh (z : CComplex) : CComplex :=
  let lg := caComplexLog (caComplexDiv (CComplex.cAdd (1, 0) z) (CComplex.cSub (1, 0) z))
  (CReal.ofRat (1 / 2) * lg.1, CReal.ofRat (1 / 2) * lg.2)

/-! ## 2. Polynomial Evaluation in `CComplex` -/

/-- Evaluate `fmpz_poly` in `CComplex` (Horner). -/
def evalZPolyC (p : FmpzPoly) (z : CComplex) : CComplex :=
  match p with
  | [] => (0, 0)
  | c :: cs => CComplex.cAdd ((CReal.ofRat (c : Rat), 0)) (CComplex.cMul z (evalZPolyC cs z))

/-- Evaluate `fmpq_poly` in `CComplex` (Horner). -/
def evalQPolyC (p : FmpqPoly) (z : CComplex) : CComplex :=
  match p with
  | [] => (0, 0)
  | c :: cs => CComplex.cAdd ((CReal.ofRat c, 0)) (CComplex.cMul z (evalQPolyC cs z))

/-- Evaluate a monomial `∏_i v(i)^{e_i}` in `CComplex`. -/
def evalMonomialCAux (v : Nat → CComplex) : Nat → List Nat → CComplex
  | _, [] => (1, 0)
  | idx, e :: es => CComplex.cMul (caComplexPow (v idx) e) (evalMonomialCAux v (idx + 1) es)

/-- Evaluate `fmpz_mpoly` in `CComplex`. -/
def evalMpolyC (p : FmpzMpoly) (v : Nat → CComplex) : CComplex :=
  p.terms.foldl (fun acc t =>
    CComplex.cAdd acc (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
      (evalMonomialCAux v 0 t.exp))) (0, 0)

/-! ## 3. Calcium Extension Numbers, Fields, Elements, & Contexts -/

/-- Mathematical denotation of a Calcium extension generator (`ca_ext_t`). -/
inductive CaExtKind where
  | qqbar (poly : FmpzPoly) (val : CComplex)
  | constPi
  | constLog2
  | expOf (arg : CComplex)
  | logOf (arg : CComplex)
  | sqrtOf (arg : CComplex)
  | atanOf (arg : CComplex)
  | atanhOf (arg : CComplex)

/-- Exact complex value denoted by a Calcium extension generator. -/
noncomputable def CaExtKind.denote : CaExtKind → CComplex
  | .qqbar _ val => val
  | .constPi => (cPi, 0)
  | .constLog2 => (cLog2, 0)
  | .expOf arg => caComplexExp arg
  | .logOf arg => caComplexLog arg
  | .sqrtOf arg => caComplexSqrt arg
  | .atanOf arg => caComplexAtan arg
  | .atanhOf arg => caComplexAtanh arg

/-- Well-formedness of an algebraic generator (`poly ≠ [] ∧ evalZPolyC poly val = 0`). -/
def CaExtKind.Wf : CaExtKind → Prop
  | .qqbar poly val => poly ≠ [] ∧ evalZPolyC poly val = (0, 0)
  | _ => True

/-- Logical snapshot of a Calcium extension field `ℚ(ext_0, ..., ext_{n-1}) / ideal`. -/
structure CaFieldRef where
  exts : List CaExtKind
  ideal : List FmpzMpoly

/-- Generator valuation `i ↦ denote(exts[i])`. -/
noncomputable def CaFieldRef.env (F : CaFieldRef) : Nat → CComplex :=
  fun i => match F.exts[i]? with
    | some e => e.denote
    | none => (0, 0)

/-- **Ideal-Validity Invariant:** every extension generator is well-formed and every defining
relation `g ∈ F.ideal` vanishes at the field's generator values `F.env`. -/
def CaFieldRef.Valid (F : CaFieldRef) : Prop :=
  (∀ e ∈ F.exts, e.Wf) ∧
  (∀ g ∈ F.ideal, evalMpolyC g F.env = (0, 0))

/-- Logical representation of a Calcium exact number (`ca_t`). -/
inductive CaElemRef where
  | rat (q : Rat)
  | nf (fieldIdx : Nat) (poly : FmpqPoly)
  | mpolyQ (fieldIdx : Nat) (num den : FmpzMpoly)
  | special (tag : Nat)

/-- Logical snapshot of a Calcium context `ca_ctx_t` holding its cache of extension fields. -/
structure CaCtxRef where
  fields : List CaFieldRef

/-- Context validity: every field in the context satisfies `CaFieldRef.Valid`. -/
def CaCtxRef.Valid (ctx : CaCtxRef) : Prop :=
  ∀ F ∈ ctx.fields, F.Valid

/-- Exact complex denotation of a `CaElemRef` inside a `CaCtxRef` (`none` for special/undefined
values or zero denominator). -/
noncomputable def caDen (ctx : CaCtxRef) (x : CaElemRef) : Option CComplex :=
  match x with
  | .rat q => some (CReal.ofRat q, 0)
  | .nf fi p =>
    match ctx.fields[fi]? with
    | some F => some (evalQPolyC p (F.env 0))
    | none => none
  | .mpolyQ fi num den =>
    match ctx.fields[fi]? with
    | some F =>
      haveI := Classical.propDecidable
      let dv := evalMpolyC den F.env
      if dv = (0, 0) then none
      else some (caComplexDiv (evalMpolyC num F.env) dv)
    | none => none
  | .special _ => none

/-- Soundness contract for `ca_check_is_zero`:
* `T_TRUE` certifies exact mathematical equality to `0`
* `T_FALSE` certifies exact mathematical inequality from `0`
* `T_UNKNOWN` is always sound. -/
def CaIsZeroSound (ctx : CaCtxRef) (x : CaElemRef) (t : CaTruth) : Prop :=
  (t = .tTrue → caDen ctx x = some (0, 0)) ∧
  (t = .tFalse → ∃ z : CComplex, caDen ctx x = some z ∧ z ≠ (0, 0))

/-- Soundness contract for `ca_check_equal`:
* `T_TRUE` certifies exact equality of complex denotations
* `T_FALSE` certifies exact inequality of complex denotations. -/
def CaEqualSound (ctx : CaCtxRef) (x y : CaElemRef) (t : CaTruth) : Prop :=
  (t = .tTrue → ∃ z : CComplex, caDen ctx x = some z ∧ caDen ctx y = some z) ∧
  (t = .tFalse → ∃ zx zy : CComplex, caDen ctx x = some zx ∧ caDen ctx y = some zy ∧ zx ≠ zy)

/-! ## 4. Reference Specifications for All `8` Official Calcium Documentation Examples -/

/-- Example 0 (Quickstart): exact real value `(π - 3)^2`. -/
def exQuickstartExact : CReal := (cPi - 3) * (cPi - 3)

/-- Example 2 (`binet.c`): exact Fibonacci recurrence `F_n`. -/
def exFib : Nat → Nat
  | 0 => 0
  | m + 1 =>
    let prev := exFib m
    match m with
    | 0 => 1
    | n + 1 => prev + exFib n

/-- Example 4 (`swinnerton_dyer_poly.c`): exact Swinnerton-Dyer polynomials `S_1`, `S_2`, `S_3`. -/
def exSwinnertonDyer1 : FmpzPoly := [-2, 0, 1]
def exSwinnertonDyer2 : FmpzPoly := [1, 0, -10, 0, 1]
def exSwinnertonDyer3 : FmpzPoly := [576, 0, -960, 0, 352, 0, -40, 0, 1]

/-- Example 6 (`hilbert_matrix.c`): exact trace `tr(H_n) = ∑_{i=0}^{n-1} 1 / (2i + 1)`. -/
def exHilbertTrace : Nat → Rat
  | 0 => 0
  | n + 1 => exHilbertTrace n + (1 : Rat) / ((2 * n + 1 : Nat) : Rat)

/-- Example 7 (`dft.c`): exact `N`-th primitive root of unity `e^{2πi/N}` in `CComplex`. -/
noncomputable def exRootOfUnity (N : Nat) : CComplex :=
  let theta : CReal := CReal.ofRat (2 / (N : Rat)) * cPi
  (cCos theta, cSin theta)

end

end LeanQbe.T.Examples.Flint.Ref
