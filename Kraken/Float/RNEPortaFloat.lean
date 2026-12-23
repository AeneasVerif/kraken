/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetFloatCore

/-!
# RNEPortaFloat: Portable Round-to-Nearest-Even Gradual-Underflow Specification

Zero-dependency (`Init` + `NondetFloatCore` only) specification of the portable intersection of
x86-64 SSE/AVX/FMA3, AArch64 scalar FP, and RISC-V RV64GC (`F`/`D`) under RNE with gradual
underflow (`DAZ = FTZ = FZ = FZ16 = 0`, arbitrary AArch64 `FPCR.DN`): pure functions for
deterministic ops (`neg`, `abs`, `copysign`, `compare`, `cmpPred`, `toIntOpt`, `intRoundRNE`,
`toInt?`, `toIntTrunc?`) and declarative `WP`s only where 3-ISA nondeterminism exists.
-/

@[expose] public section

namespace RNEPortaFloat

open NondetFloatCore

/-- Half an ULP at `maxFinite f`: `2^(emax f - m - 1)`. -/
def halfMaxUlp (f : Format) : Rat := (2 : Rat) ^ (emax f - f.mantissaBitsWithoutImplicit - 1)
/-- Exact RNE sign rule (opposite-sign zero cancellation yields `+0`). -/
def signRNE (q : Rat) (zs : Option Bool) : Bool :=
  if q < 0 then true else if 0 < q then false else zs.getD false
/-- RNE overflow threshold: `|q| ≥ maxFinite f + halfMaxUlp f`. -/
def Overflows (f : Format) (q : Rat) : Prop := maxFinite f + halfMaxUlp f ≤ q.abs

/-- Declarative RNE (ties-to-even, gradual underflow) rounding of `q : Rat`. -/
def Rounds (f : Format) (q : Rat) (zs : Option Bool) (r : Bits f) : Prop :=
  match r.val with
  | .nan => False
  | .inf s => s = signRNE q zs ∧ Overflows f q
  | .fin s rv => let d := (rv - q).abs; s = signRNE q zs ∧ ¬Overflows f q ∧
      ∀ y, Representable f y → d ≤ (y - q).abs ∧ ((y - q).abs = d → rv ≠ y → r.mant.toNat % 2 = 0)

/-- Declarative RNE square root of `x : Rat` (`0 < x ≤ (maxFinite f)^2`). -/
def SqrtRounds (f : Format) (x : Rat) (r : Bits f) : Prop :=
  match r.val with
  | .fin false rv => 0 ≤ rv ∧ ∀ y, Representable f y → 0 ≤ y →
      let m := (rv + y) * (rv + y)
      (y < rv → m ≤ 4 * x) ∧ (rv < y → 4 * x ≤ m) ∧ (y ≠ rv → m = 4 * x → r.mant.toNat % 2 = 0)
  | _ => False

/-- Exact ties-to-even integer rounding of `q : Rat`. -/
def intRoundRNE (q : Rat) : Int :=
  let fl := q.floor; let r := q - fl
  if r < 1 / 2 then fl else if 1 / 2 < r then fl + 1 else if fl % 2 == 0 then fl else fl + 1

/-- Realize an `Ideal` under portable RNE gradual underflow (any quiet NaN on `.nan`). -/
def realize (f : Format) : Ideal → WP (Bits f)
  | .nan, Q => qnan Q
  | .inf s, Q => Q (Bits.inf f s)
  | .fin q zs, Q => ∀ r, Rounds f q zs r → Q r
  | .sqrt x, Q => ∀ r, SqrtRounds f x r → Q r

section Ops
variable {f : Format}

def add (a b : Bits f) := realize f (a.val.add b.val)
abbrev sub (a b : Bits f) := add a b.neg
def mul (a b : Bits f) := realize f (a.val.mul b.val)
abbrev nmul (a b : Bits f) := mul a.neg b
def div (a b : Bits f) := realize f (a.val.div b.val)
def sqrt (a : Bits f) := realize f a.val.sqrt
def fma (x y z : Bits f) := realize f ((x.val.mul y.val).add z.val)
def convert {src dst : Format} (a : Bits src) := realize dst a.val
def ofRat (q : Rat) := realize f (.fin q (some false))
abbrev ofInt (n : Int) : WP (Bits f) := ofRat n

abbrev neg (a : Bits f) : Bits f := a.neg
abbrev abs (a : Bits f) : Bits f := a.abs
abbrev copysign (x y : Bits f) : Bits f := x.copysign y
def compare (a b : Bits f) : Option Ordering := a.val.cmp b.val
def cmpPred (p : CmpPred) (a b : Bits f) : Bool := p.holds (compare a b)

def toIntOpt (lo hi : Int) (a : Bits f) : Option Int :=
  a.toRat?.bind fun q => let t := ratTrunc q; if lo ≤ t ∧ t ≤ hi then some t else none

def toIntBy? (rnd : Rat → Int) (signed : Bool) (w : Nat) (a : Bits f) : Option (BitVec w) :=
  a.toRat?.bind fun q => let t := rnd q; if InRange signed w t then some (BitVec.ofInt w t) else none
abbrev toInt? (signed : Bool) (w : Nat) (a : Bits f) := toIntBy? intRoundRNE signed w a
abbrev toIntTrunc? (signed : Bool) (w : Nat) (a : Bits f) := toIntBy? ratTrunc signed w a

abbrev toInt (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) := fun Q => (toInt? signed w a).elim (∀ r, Q r) Q
abbrev toIntTrunc (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) := fun Q => (toIntTrunc? signed w a).elim (∀ r, Q r) Q

/-- Portable 3-ISA `min`/`max`: exact join of `minimum`, `minimumNumber`, and x86 SSE `min`/`max`. -/
def minMax (max : Bool) (a b : Bits f) : WP (Bits f) := fun Q =>
  if a.isNaN || b.isNaN then qnan Q ∧ Q b ∧ (a.isNaN = false → Q a)
  else match compare a b with
    | some .lt => Q (if max then b else a)
    | some .gt => Q (if max then a else b)
    | _ => Q a ∧ Q b
abbrev min (a b : Bits f) := minMax false a b
abbrev max (a b : Bits f) := minMax true a b

end Ops

end RNEPortaFloat

end
