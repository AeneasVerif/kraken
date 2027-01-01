/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.ArchFloatCore

/-!
# AArch64DefaultFloat: Defaults-Only Relational Specification of AArch64 Scalar FP

Zero-external-dependency declarative `WP` specification of A64 scalar floating-point
instructions under the default FPCR state (`FPCR = 0`: round-to-nearest-even, `FZ = FZ16 = DN =
AH = AHP = FIZ = NEP = 0`, traps ignored). Specialization of `AArch64ParamFloat` at `Cfg.default`
with zero flush/tininess/mode/DN parameters.
-/

@[expose] public section

namespace AArch64DefaultFloat

open NondetFloatCore ArchFloatCore

abbrev defaultNaN (f : Format) : Bits f := Bits.defaultNaN f false

def selectNaN {f : Format} (ops : List (Bits f)) : Option (Bits f) :=
  match ops.find? Bits.isSNaN with
  | some n => some (ArchFloatCore.Bits.quiet n)
  | none => (ops.find? Bits.isNaN).map ArchFloatCore.Bits.quiet

def saturate {f : Format} (signed : Bool) (w : Nat) (a : Bits f) : BitVec w :=
  if a.isNaN then 0
  else if a.sign then (if signed then BitVec.ofInt w (-(2 ^ (w - 1) : Int)) else 0)
  else (if signed then BitVec.ofNat w (2 ^ (w - 1) - 1) else BitVec.allOnes w)

def realize (f : Format) : Ideal → WP (Bits f)
  | .nan, Q => Q (defaultNaN f)
  | .inf s, Q => Q (Bits.inf f s)
  | .fin q zs, Q => ∀ r, RoundsMode f .rne q zs r → Q r
  | .sqrt x, Q => ∀ r, SqrtRoundsMode f .rne x r → Q r

section Ops
variable {f : Format}

def withNaN (ops : List (Bits f)) (k : WP (Bits f)) : WP (Bits f) :=
  fun Q => match selectNaN ops with
    | some n => Q n
    | none => k Q

def fadd (a b : Bits f) : WP (Bits f) := withNaN [a, b] (realize f (a.val.add b.val))
def fsub (a b : Bits f) : WP (Bits f) := withNaN [a, b] (realize f (a.val.add b.neg.val))
def fmul (a b : Bits f) : WP (Bits f) := withNaN [a, b] (realize f (a.val.mul b.val))
def fnmul (a b : Bits f) : WP (Bits f) := fun Q => fmul a b fun r => Q r.neg
def fdiv (a b : Bits f) : WP (Bits f) := withNaN [a, b] (realize f (a.val.div b.val))
def fsqrt (a : Bits f) : WP (Bits f) := withNaN [a] (realize f a.val.sqrt)

def fmadd (x y z : Bits f) : WP (Bits f) :=
  let zeroInf :=
    (match x.val, y.val with
      | .fin _ qx, .inf _ => qx == 0
      | .inf _, .fin _ qy => qy == 0
      | _, _ => false)
  fun Q => match selectNaN [z, x, y] with
    | some n => if zeroInf && z.isQNaN && !x.isNaN && !y.isNaN then Q (defaultNaN f) else Q n
    | none => realize f ((x.val.mul y.val).add z.val) Q

abbrev fmsub (x y z : Bits f) : WP (Bits f) := fmadd x.neg y z
abbrev fnmadd (x y z : Bits f) : WP (Bits f) := fmadd x.neg y z.neg
abbrev fnmsub (x y z : Bits f) : WP (Bits f) := fmadd x y z.neg

abbrev fneg (a : Bits f) : WP (Bits f) := NondetFloatCore.neg a
abbrev fabs (a : Bits f) : WP (Bits f) := NondetFloatCore.abs a

def fcvt {src dst : Format} (a : Bits src) : WP (Bits dst) :=
  fun Q => if a.isNaN then Q (Bits.convertNaN src dst a) else realize dst a.val Q

/-- `bfcvt` (`FPConvertBF`): single to bfloat16 under default FPCR. -/
def bfcvt (a : F32) : WP BF16 := fcvt a

def ofRat (q : Rat) : WP (Bits f) := realize f (.fin q (some false))
abbrev ofInt (n : Int) : WP (Bits f) := ofRat (f := f) n

def minMax (max : Bool) (a b : Bits f) : WP (Bits f) :=
  withNaN [a, b] fun Q =>
    let c := a.val.cmp b.val
    let r := if c == some (if max then .gt else .lt) then a else b
    match r.val with
    | .inf _ => Q r
    | .fin _ q =>
        if q == 0 then Q (Bits.zero f (if max then a.sign && b.sign else a.sign || b.sign))
        else Q r
    | .nan => Q (defaultNaN f)

abbrev fmin (a b : Bits f) : WP (Bits f) := minMax false a b
abbrev fmax (a b : Bits f) : WP (Bits f) := minMax true a b

def minMaxNum (max : Bool) (a b : Bits f) : WP (Bits f) :=
  let a' := if a.isQNaN && !b.isQNaN then Bits.inf f max else a
  let b' := if !a.isQNaN && b.isQNaN then Bits.inf f max else b
  minMax max a' b'

abbrev fminnm (a b : Bits f) : WP (Bits f) := minMaxNum false a b
abbrev fmaxnm (a b : Bits f) : WP (Bits f) := minMaxNum true a b

def compare (a b : Bits f) : WP (Option Ordering) := fun Q => Q (a.val.cmp b.val)
def cmpPred (p : CmpPred) (a b : Bits f) : WP Bool := fun Q => compare a b fun c => Q (p.holds c)

def toFixed (irm : Mode) (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) :=
  toIntCore irm signed w (saturate signed w) a

abbrev fcvtzs (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed .rtz true w a
abbrev fcvtzu (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed .rtz false w a
abbrev fcvtns (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed .rne true w a
abbrev fcvtnu (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed .rne false w a
abbrev fcvtas (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed .rna true w a
abbrev fcvtau (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed .rna false w a
abbrev fcvtms (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed .rdn true w a
abbrev fcvtmu (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed .rdn false w a
abbrev fcvtps (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed .rup true w a
abbrev fcvtpu (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed .rup false w a

end Ops

end AArch64DefaultFloat

end
