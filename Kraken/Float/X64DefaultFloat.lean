/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.ArchFloatCore

/-!
# X64DefaultFloat: Defaults-Only Relational Specification of x86-64 SSE/AVX/FMA3

Zero-external-dependency declarative `WP` specification of x86-64 scalar floating-point
instructions under the standard default MXCSR state (`MXCSR = 0x1F80`: round-to-nearest-even,
`DAZ = 0`, `FTZ = 0`, all exceptions masked). Specialization of `X64ParamFloat` at `Cfg.default`
with zero flush/tininess/mode parameters.
-/

@[expose] public section

namespace X64DefaultFloat

open NondetFloatCore ArchFloatCore

abbrev defaultNaN (f : Format) : Bits f := Bits.defaultNaN f true

def propagateNaN {f : Format} (ops : List (Bits f)) : Option (Bits f) :=
  (ops.find? Bits.isNaN).map Bits.quiet

def intIndefinite (w : Nat) : BitVec w := BitVec.ofNat w (2 ^ (w - 1))

def realize (f : Format) : Ideal → WP (Bits f)
  | .nan, Q => Q (defaultNaN f)
  | .inf s, Q => Q (Bits.inf f s)
  | .fin q zs, Q => ∀ r, RoundsMode f .rne q zs r → Q r
  | .sqrt x, Q => ∀ r, SqrtRoundsMode f .rne x r → Q r

section Ops
variable {f : Format}

def withNaN (ops : List (Bits f)) (k : WP (Bits f)) : WP (Bits f) :=
  fun Q => match propagateNaN ops with
    | some n => Q n
    | none => k Q

def add (a b : Bits f) : WP (Bits f) := withNaN [a, b] (realize f (a.val.add b.val))
def sub (a b : Bits f) : WP (Bits f) := withNaN [a, b] (realize f (a.val.add b.neg.val))
def mul (a b : Bits f) : WP (Bits f) := withNaN [a, b] (realize f (a.val.mul b.val))
def div (a b : Bits f) : WP (Bits f) := withNaN [a, b] (realize f (a.val.div b.val))
def sqrt (a : Bits f) : WP (Bits f) := withNaN [a] (realize f a.val.sqrt)
def fma (x y z : Bits f) : WP (Bits f) := withNaN [x, y, z] (realize f ((x.val.mul y.val).add z.val))

abbrev fmadd132 (a b c : Bits f) : WP (Bits f) := fma a c b
abbrev fmadd213 (a b c : Bits f) : WP (Bits f) := fma b a c
abbrev fmadd231 (a b c : Bits f) : WP (Bits f) := fma b c a

def convert {src dst : Format} (a : Bits src) : WP (Bits dst) :=
  fun Q => if a.isNaN then Q (Bits.convertNaN src dst a) else realize dst a.val Q

abbrev neg (a : Bits f) : WP (Bits f) := NondetFloatCore.neg a
abbrev abs (a : Bits f) : WP (Bits f) := NondetFloatCore.abs a
abbrev copysign (x y : Bits f) : WP (Bits f) := NondetFloatCore.copysign x y

def ofRat (q : Rat) : WP (Bits f) := realize f (.fin q (some false))
abbrev ofInt (n : Int) : WP (Bits f) := ofRat (f := f) n

def minMax (max : Bool) (a b : Bits f) : WP (Bits f) :=
  fun Q => Q (if a.val.cmp b.val == some (if max then .gt else .lt) then a else b)

abbrev min (a b : Bits f) : WP (Bits f) := minMax false a b
abbrev max (a b : Bits f) : WP (Bits f) := minMax true a b

def compare (a b : Bits f) : WP (Option Ordering) := fun Q => Q (a.val.cmp b.val)
def cmpPred (p : CmpPred) (a b : Bits f) : WP Bool := fun Q => compare a b fun c => Q (p.holds c)

def toInt (w : Nat) (a : Bits f) : WP (BitVec w) :=
  toIntCore .rne true w (fun _ => intIndefinite w) a

def toIntTrunc (w : Nat) (a : Bits f) : WP (BitVec w) :=
  toIntCore .rtz true w (fun _ => intIndefinite w) a

end Ops

end X64DefaultFloat

end
