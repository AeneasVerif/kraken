/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.ArchFloatCore

/-!
# RV64GCDefaultFloat: Defaults-Only Relational Specification of RISC-V RV64GC (`F`/`D`)

Zero-external-dependency declarative `WP` specification of RISC-V RV64GC `F`/`D` floating-point
instructions under default `frm = RNE` (`000`), gradual underflow, canonical `+qNaN`, IEEE-2008
`fmin`/`fmax`, saturating `fcvt` (`NaN → INT_MAX`/`UINT_MAX`), and 64-bit NaN-boxing for `F32`.
Specialization of `RV64GCParamFloat` at `Cfg.default` with zero mode parameters.
-/

@[expose] public section

namespace RV64GCDefaultFloat

open NondetFloatCore ArchFloatCore

abbrev canonicalQNaN (f : Format) : Bits f := Bits.defaultNaN f false

def unboxF32 (reg : BitVec 64) : F32 :=
  if (reg >>> 32).truncate 32 == BitVec.allOnes 32 then ⟨reg.truncate 32⟩
  else canonicalQNaN Float.Model.Format.binary32

def boxF32 (a : F32) : BitVec 64 := (BitVec.allOnes 32 ++ a.raw)

def saturate {f : Format} (signed : Bool) (w : Nat) (a : Bits f) : BitVec w :=
  if !a.isNaN && a.sign then (if signed then BitVec.ofInt w (-(2 ^ (w - 1) : Int)) else 0)
  else (if signed then BitVec.ofNat w (2 ^ (w - 1) - 1) else BitVec.allOnes w)

def realize (f : Format) : Ideal → WP (Bits f)
  | .nan, Q => Q (canonicalQNaN f)
  | .inf s, Q => Q (Bits.inf f s)
  | .fin q zs, Q => ∀ r, RoundsMode f .rne q zs r → Q r
  | .sqrt x, Q => ∀ r, SqrtRoundsMode f .rne x r → Q r

section Ops
variable {f : Format}

def fadd (a b : Bits f) : WP (Bits f) := realize f (a.val.add b.val)
def fsub (a b : Bits f) : WP (Bits f) := realize f (a.val.add b.neg.val)
def fmul (a b : Bits f) : WP (Bits f) := realize f (a.val.mul b.val)
def fdiv (a b : Bits f) : WP (Bits f) := realize f (a.val.div b.val)
def fsqrt (a : Bits f) : WP (Bits f) := realize f a.val.sqrt
def fmadd (x y z : Bits f) : WP (Bits f) := realize f ((x.val.mul y.val).add z.val)

abbrev fmsub (x y z : Bits f) : WP (Bits f) := fmadd x y z.neg
abbrev fnmsub (x y z : Bits f) : WP (Bits f) := fmadd x.neg y z
abbrev fnmadd (x y z : Bits f) : WP (Bits f) := fmadd x.neg y z.neg

abbrev fsgnj (x y : Bits f) : WP (Bits f) := NondetFloatCore.copysign x y
abbrev fsgnjn (x y : Bits f) : WP (Bits f) := NondetFloatCore.copysign x y.neg
def fsgnjx (x y : Bits f) : WP (Bits f) := fun Q => Q (if y.sign then x.neg else x)
abbrev fneg (a : Bits f) : WP (Bits f) := NondetFloatCore.neg a
abbrev fabs (a : Bits f) : WP (Bits f) := NondetFloatCore.abs a

def fcvt {src dst : Format} (a : Bits src) : WP (Bits dst) := realize dst a.val
def ofRat (q : Rat) : WP (Bits f) := realize f (.fin q (some false))
abbrev ofInt (n : Int) : WP (Bits f) := ofRat (f := f) n

def minMax (max : Bool) (a b : Bits f) : WP (Bits f) :=
  fun Q =>
    if a.isNaN && b.isNaN then Q (canonicalQNaN f)
    else if a.isNaN then Q b
    else if b.isNaN then Q a
    else
      match a.val.cmp b.val with
      | some .lt => Q (if max then b else a)
      | some .gt => Q (if max then a else b)
      | some .eq =>
          match a.val with
          | .fin _ q =>
              if q == 0 then Q (Bits.zero f (if max then a.sign && b.sign else a.sign || b.sign))
              else Q a
          | _ => Q a
      | none => Q (canonicalQNaN f)

abbrev fmin (a b : Bits f) : WP (Bits f) := minMax false a b
abbrev fmax (a b : Bits f) : WP (Bits f) := minMax true a b

def compare (a b : Bits f) : WP (Option Ordering) := fun Q => Q (a.val.cmp b.val)
def cmpPred (p : CmpPred) (a b : Bits f) : WP Bool := fun Q => compare a b fun c => Q (p.holds c)

abbrev feq (a b : Bits f) : WP Bool := cmpPred .eq a b
abbrev flt (a b : Bits f) : WP Bool := cmpPred .lt a b
abbrev fle (a b : Bits f) : WP Bool := cmpPred .le a b

def toInt (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) :=
  toIntCore .rne signed w (saturate signed w) a

def toIntTrunc (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) :=
  toIntCore .rtz signed w (saturate signed w) a

end Ops

end RV64GCDefaultFloat

end
