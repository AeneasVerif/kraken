/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Init.Data.Float.Model
public import Init.Data.Rat

/-!
# RNEPortaFloatStandalone: Single-File Portable RNE Specification

Zero-dependency (`Init` only) portable intersection of x86-64 SSE/AVX/FMA3, AArch64 scalar FP,
and RISC-V RV64GC (`F`/`D`) under RNE gradual underflow (`DAZ = FTZ = FZ = FZ16 = 0`, arbitrary
AArch64 `FPCR.DN`): pure functions where deterministic, declarative `WP`s where ISAs diverge.
-/

namespace RNEPortaFloatStandalone
@[expose] public section
open Float.Model UnpackedFloat

/-! ## Carriers -/
abbrev Format := Float.Model.Format
structure Bits (f : Format) where raw : BitVec f.numBits deriving DecidableEq, Inhabited
abbrev F32 := Bits .binary32
abbrev F64 := Bits .binary64
inductive Val | nan | inf (s : Bool) | fin (s : Bool) (q : Rat)
inductive Ideal | nan | inf (s : Bool) | fin (q : Rat) (zeroSign : Option Bool) | sqrt (x : Rat)

/-! ## Exact Algebra -/
namespace Val
def exact : Val → Ideal | .nan => .nan | .inf s => .inf s | .fin s q => .fin q (some s)
instance : Coe Val Ideal := ⟨exact⟩
def mul : Val → Val → Val
  | .inf s, .inf t => .inf (s ^^ t)
  | .inf s, .fin t y | .fin t y, .inf s => if y = 0 then .nan else .inf (s ^^ t)
  | .fin s x, .fin t y => .fin (s ^^ t) (x * y)
  | _, _ => .nan
def add : Val → Val → Ideal
  | .nan, _ | _, .nan => .nan
  | .inf s, .inf t => if s = t then .inf s else .nan
  | .inf s, _ | _, .inf s => .inf s
  | .fin s x, .fin t y => .fin (x + y) (if s = t then some s else none)
def div : Val → Val → Val
  | .inf s, .fin t _ => .inf (s ^^ t)
  | .fin s _, .inf t => .fin (s ^^ t) 0
  | .fin s x, .fin t y =>
      if y = 0 then if x = 0 then .nan else .inf (s ^^ t) else .fin (s ^^ t) (x / y)
  | _, _ => .nan
def sqrt : Val → Ideal
  | .inf false => .inf false
  | .fin s x => if x = 0 then .fin 0 (some s) else if s then .nan else .sqrt x
  | _ => .nan
def cmp : Val → Val → Option Ordering
  | .nan, _ | _, .nan => none
  | .fin _ x, .fin _ y => some (if x < y then .lt else if y < x then .gt else .eq)
  | .inf s, .inf t => some (if s = t then .eq else if s then .lt else .gt)
  | .inf s, _ => some (if s then .lt else .gt)
  | _, .inf t => some (if t then .gt else .lt)
end Val

/-! ## Bit Encodings & Decoder -/
namespace Bits
variable {f : Format} (a : Bits f)
def sign := a.raw.msb
def exp := unpackExponent a.raw
def mant := unpackMantissa a.raw
def isNaN := a.exp == -1 && a.mant != 0
def neg := mk (a.raw ^^^ .intMin _)
def abs := if a.sign then a.neg else a
def copysign (x y : Bits f) := if x.sign = y.sign then x else x.neg
/-- Full IEEE 754 decoder (gradual subnormals via `f.minExponent`). -/
def val : Val :=
  let s := a.sign; let e := a.exp
  if a.isNaN then .nan else if e = -1 then .inf s else
    let sig := (if e = 0 then 0 else 2 ^ (f.mantissaBits - 1)) + a.mant.toNat
    let q : Rat := sig * 2 ^ (f.minExponent + e.toNat.pred)
    .fin s (if s then -q else q)
def toRat? := match a.val with | .fin _ q => some q | _ => none
end Bits

/-! ## Weakest Preconditions & RNE Rounding -/
abbrev WP (α : Type) := (α → Prop) → Prop
def WP.Allows {α : Type} (w : WP α) (r : α) := ∀ Q, w Q → Q r
def qnan {f : Format} : WP (Bits f) := fun Q => ∀ r, r.isNaN = true → r.mant.msb = true → Q r
abbrev InRange (signed : Bool) (w : Nat) (t : Int) :=
  if signed then w ≠ 0 ∧ -2 ^ (w - 1) ≤ t ∧ t < 2 ^ (w - 1) else 0 ≤ t ∧ t < 2 ^ w
/-- RNE sign rule (opposite-sign cancellation yields `+0`). -/
def signRNE (q : Rat) (zs : Option Bool) := if q = 0 then zs.getD false else decide (q < 0)
/-- Ties-to-even integer rounding of `q`. -/
def intRoundRNE (q : Rat) :=
  let fl := q.floor; let r := q - fl
  if r < 1 / 2 ∨ r = 1 / 2 ∧ fl % 2 = 0 then fl else fl + 1
variable (f : Format)
/-- RNE overflow threshold `maxFinite f + halfMaxUlp f = 2^(emax+1) - 2^(emax-p)`. -/
def overflowBound : Rat := let e : Int := f.exponentBias; 2 ^ (e + 1) - 2 ^ (e - f.mantissaBits)
def Representable (q : Rat) := ∃ a : Bits f, a.toRat? = some q
/-- Declarative RNE gradual-underflow rounding of `q`. -/
def Rounds (q : Rat) (zs : Option Bool) (r : Bits f) :=
  match r.val with
  | .nan => False
  | .inf s => s = signRNE q zs ∧ overflowBound f ≤ q.abs
  | .fin s rv => let d := (rv - q).abs; s = signRNE q zs ∧ q.abs < overflowBound f ∧
      ∀ y, Representable f y → d ≤ (y - q).abs ∧ ((y - q).abs = d → rv ≠ y → r.mant.toNat % 2 = 0)
/-- Declarative RNE square root of `x` (`0 < x ≤ (maxFinite f)^2`). -/
def SqrtRounds (x : Rat) (r : Bits f) :=
  match r.val with
  | .fin false rv => 0 ≤ rv ∧ ∀ y, Representable f y → 0 ≤ y → let m := (rv + y) ^ 2
      (y < rv → m ≤ 4 * x) ∧ (rv < y → 4 * x ≤ m) ∧ (y ≠ rv → m = 4 * x → r.mant.toNat % 2 = 0)
  | _ => False
/-- Realize `Ideal` under portable RNE (any quiet NaN on `.nan`). -/
def realize : Ideal → WP (Bits f)
  | .nan, Q => qnan Q
  | .inf s, Q => Q ⟨packedInfinity f (if s then .negative else .positive)⟩
  | .fin q zs, Q => ∀ r, Rounds f q zs r → Q r
  | .sqrt x, Q => ∀ r, SqrtRounds f x r → Q r

/-! ## Portable Operations -/
export Bits (neg abs copysign)
variable {f : Format}
section
variable (a b : Bits f)
def add := realize f (a.val.add b.val)
abbrev sub := add a b.neg
def mul := realize f (a.val.mul b.val)
abbrev nmul := mul a.neg b
def div := realize f (a.val.div b.val)
def sqrt := realize f a.val.sqrt
def compare := a.val.cmp b.val
end
def fma (x y z : Bits f) := realize f ((x.val.mul y.val).add z.val)
def convert {src dst : Format} (a : Bits src) := realize dst a.val
def ofRat (q : Rat) := realize f (.fin q (some false))
abbrev ofInt (n : Int) := ofRat (f := f) n
/-- Portable 3-ISA `min`/`max`: join of `minimum`, `minimumNumber`, and x86 SSE `min`/`max`. -/
def minMax (max : Bool) (a b : Bits f) : WP (Bits f) := fun Q =>
  if a.isNaN || b.isNaN then qnan Q ∧ Q b ∧ (a.isNaN = false → Q a)
  else match compare a b with
    | some .lt => Q (if max then b else a)
    | some .gt => Q (if max then a else b)
    | _ => Q a ∧ Q b
abbrev min := minMax (f := f) false
abbrev max := minMax (f := f) true
def toIntBy? (rnd : Rat → Int) (signed : Bool) (w : Nat) (a : Bits f) :=
  ((a.toRat?.map rnd).filter fun t => decide (InRange signed w t)).map (BitVec.ofInt w)
abbrev toInt? := toIntBy? (f := f) intRoundRNE
abbrev toIntTrunc? := toIntBy? (f := f) fun q => if 0 ≤ q then q.floor else q.ceil
variable (signed : Bool) (w : Nat) (a : Bits f)
abbrev toInt : WP (BitVec w) := fun Q => (toInt? signed w a).elim (∀ r, Q r) Q
abbrev toIntTrunc : WP (BitVec w) := fun Q => (toIntTrunc? signed w a).elim (∀ r, Q r) Q
end
public section
deriving instance Repr for Bits
end
end RNEPortaFloatStandalone
