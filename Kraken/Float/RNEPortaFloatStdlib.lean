/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Init.Data.Float.Model

/-!
# RNEPortaFloatStdlib: Portable RNE Specification on `Init.Data.Float.Model`

Zero-dependency (`Init.Data.Float.Model` only, no `Rat`) portable intersection of x86-64
SSE/AVX/FMA3, AArch64 scalar FP, and RISC-V RV64GC (`F`/`D`) under RNE gradual underflow.
Delegates deterministic arithmetic to `UnpackedFloat`, using `WP`s only where ISAs diverge.
-/

namespace RNEPortaFloatStdlib
@[expose] public section

open Float.Model UnpackedFloat

/-! ## Carriers -/

abbrev Format := Float.Model.Format
structure Bits (f : Format) where raw : BitVec f.numBits deriving DecidableEq, Inhabited, Repr
abbrev F32 := Bits .binary32
abbrev F64 := Bits .binary64
abbrev WP (α : Type) := (α → Prop) → Prop
def WP.Allows {α : Type} (w : WP α) (r : α) : Prop := ∀ Q, w Q → Q r

/-! ## Bitwise Operations & NaN Predicates -/

namespace Bits
variable {f : Format}

def unpack (a : Bits f) : UnpackedFloat := UnpackedFloat.unpack f a.raw
def isNaN (a : Bits f) : Bool := a.unpack.isNaN
def isQNaN (a : Bits f) : Bool := a.isNaN && (unpackMantissa a.raw).msb
def neg (a : Bits f) : Bits f := ⟨a.raw ^^^ .intMin _⟩
def abs (a : Bits f) : Bits f := if a.raw.msb then a.neg else a
def copysign (x y : Bits f) : Bits f := if x.raw.msb = y.raw.msb then x else x.neg

end Bits
export Bits (neg abs copysign)

/-! ## Nondeterminism Lift & Integer-Rounding Helpers -/

def qnan {f : Format} : WP (Bits f) := fun Q => ∀ r, r.isQNaN = true → Q r

/-- Lift a deterministic `UnpackedFloat` result to a portable `WP` (any quiet NaN on NaN). -/
def lift (f : Format) : UnpackedFloat → WP (Bits f)
  | .notANumber, Q => qnan Q
  | u, Q => Q ⟨pack f u⟩

abbrev InRange (signed : Bool) (w : Nat) (t : Int) : Prop :=
  if signed then w ≠ 0 ∧ -2 ^ (w - 1) ≤ t ∧ t < 2 ^ (w - 1) else 0 ≤ t ∧ t < 2 ^ w

/-- Round `±m · 2^e` to nearest integer (ties to even), complementing `UnpackedFloat.roundToInt`. -/
def roundToIntRNE (s : Sign) (m : Nat) (e : Int) : Int :=
  let (m, e) := decreaseExponent m e 0
  s.apply (shiftToExponent m e .exact 0).1.roundedMantissa

/-! ## Portable Operations -/

variable {f : Format}

def add (a b : Bits f) : WP (Bits f) := lift f (.add f a.unpack b.unpack)
def sub (a b : Bits f) : WP (Bits f) := lift f (.sub f a.unpack b.unpack)
def mul (a b : Bits f) : WP (Bits f) := lift f (.mul f a.unpack b.unpack)
abbrev nmul (a b : Bits f) : WP (Bits f) := mul a.neg b
def div (a b : Bits f) : WP (Bits f) := lift f (.div f a.unpack b.unpack)
def sqrt (a : Bits f) : WP (Bits f) := lift f (.sqrt f a.unpack)
def fma (x y z : Bits f) : WP (Bits f) := lift f (.fma f x.unpack y.unpack z.unpack)
def convert {src dst : Format} (a : Bits src) : WP (Bits dst) :=
  lift dst (match a.unpack with | .finite s m e _ => round dst s m e | u => u)
def ofInt (n : Int) : Bits f := ⟨pack f (.ofInt f n)⟩
def compare (a b : Bits f) : Option Ordering := UnpackedFloat.compare a.unpack b.unpack

/-- Portable 3-ISA `min`/`max`: join of `minimum`, `minimumNumber`, and x86 SSE `min`/`max`. -/
def minMax (max : Bool) (a b : Bits f) : WP (Bits f) := fun Q =>
  if a.isNaN || b.isNaN then qnan Q ∧ Q b ∧ (a.isNaN = false → Q a)
  else match compare a b with
    | some .lt => Q (if max then b else a)
    | some .gt => Q (if max then a else b)
    | _ => Q a ∧ Q b
abbrev min (a b : Bits f) : WP (Bits f) := minMax false a b
abbrev max (a b : Bits f) : WP (Bits f) := minMax true a b

def toIntBy? (rnd : Sign → Nat → Int → Int) (signed : Bool) (w : Nat) (a : Bits f) :
    Option (BitVec w) :=
  let to? (t : Int) := if InRange signed w t then some (BitVec.ofInt w t) else none
  match a.unpack with
  | .zero _ => to? 0
  | .finite s m e _ => to? (rnd s m e)
  | _ => none
abbrev toInt? (signed : Bool) (w : Nat) (a : Bits f) := toIntBy? roundToIntRNE signed w a
abbrev toIntTrunc? (signed : Bool) (w : Nat) (a : Bits f) :=
  toIntBy? UnpackedFloat.roundToInt signed w a
abbrev toInt (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) :=
  fun Q => (toInt? signed w a).elim (∀ r, Q r) Q
abbrev toIntTrunc (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) :=
  fun Q => (toIntTrunc? signed w a).elim (∀ r, Q r) Q

end
end RNEPortaFloatStdlib
