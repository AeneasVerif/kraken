/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetFloatCore

/-!
# NondetFloat: All-Modes IEEE 754 Gradual-Underflow Specification (`DAZ = FTZ = 0`)

Zero-external-dependency weakest-precondition (`WP`) specification of standard IEEE 754
floating-point operations with **gradual underflow** (`DAZ = FTZ = FZ = FZ16 = FIZ = 0`),
valid simultaneously across all 6 rounding modes (five IEEE 754 directions RNE, RNA, RUP, RDN,
RTZ plus round-to-odd RTO), all NaN propagation/default-NaN payload rules, and both tininess rules.

Sound on standard IEEE 754, default x86-64 (`MXCSR.DAZ = FTZ = 0`), default AArch64 modelled
states (`FPCR.FZ = FZ16 = AHP = AH = FIZ = NEP = 0`), x87 with `PC ≥ target` stored per op
(excluding sNaN operands on bit-level ops `neg`/`abs`/`copysign`/`minMaxSSE`, which `fld` quiets),
C11 Annex F, and Lean core `Float`/`Float32` (excluding `-(NaN)` canonicalization).

Out of scope: exception flags, traps, specific NaN payloads, cross-op shared-mode correlation,
`DAZ`/`FTZ`/`FZ`/`FZ16`/`FIZ` flushing, `FPCR.AH = 1`, `FPCR.AHP = 1`, x86 `vcvtneps2bf16`
(always-DAZ), raw 80-bit x87 / `PC < target`, OCP FP8 E4M3, and RISC-V NaN-boxing.
-/

@[expose] public section

namespace NondetFloat

open NondetFloatCore

abbrev Brackets (f : Format) := BracketsOn (Representable f)

abbrev RoundsVal (f : Format) (q : Rat) (zs : Option Bool) : Val → Prop :=
  RoundsFullVal f q zs

abbrev Rounds (f : Format) (q : Rat) (zs : Option Bool) (r : Bits f) : Prop :=
  RoundsVal f q zs r.val

def SqrtRounds (f : Format) (x : Rat) (r : Bits f) : Prop :=
  ∃ rv : Rat, r.val = .fin false rv ∧
    Brackets f (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y => 0 ≤ y ∧ x ≤ y * y) rv

def realize (f : Format) : Ideal → WP (Bits f)
  | .nan, Q => qnan Q
  | .inf s, Q => Q (Bits.inf f s)
  | .fin q zs, Q => ∀ r, Rounds f q zs r → Q r
  | .sqrt x, Q => ∀ r, SqrtRounds f x r → Q r

section Ops
variable {f : Format}

def add (a b : Bits f) : WP (Bits f) := realize f (a.val.add b.val)
abbrev sub (a b : Bits f) : WP (Bits f) := add a b.neg
def mul (a b : Bits f) : WP (Bits f) := realize f (a.val.mul b.val)
abbrev nmul (a b : Bits f) : WP (Bits f) := mul a.neg b
def div (a b : Bits f) : WP (Bits f) := realize f (a.val.div b.val)
def sqrt (a : Bits f) : WP (Bits f) := realize f a.val.sqrt
def fma (x y z : Bits f) : WP (Bits f) := realize f ((x.val.mul y.val).add z.val)
def convert {src dst : Format} (a : Bits src) : WP (Bits dst) := realize dst a.val

abbrev neg (a : Bits f) : WP (Bits f) := NondetFloatCore.neg a
abbrev abs (a : Bits f) : WP (Bits f) := NondetFloatCore.abs a
abbrev copysign (x y : Bits f) : WP (Bits f) := NondetFloatCore.copysign x y

def ofRat (q : Rat) : WP (Bits f) := realize f (.fin q (some false))
abbrev ofInt (n : Int) : WP (Bits f) := ofRat (f := f) n

def toIntBy (rnd : IntRnd) (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) :=
  fun Q => match a.toRat? with
    | none => ∀ r, Q r
    | some q => ∀ t : Int, rnd q t → if InRange signed w t then Q (BitVec.ofInt w t) else ∀ r, Q r
abbrev toInt (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) := toIntBy .dyn signed w a
abbrev toIntTrunc (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) := toIntBy .trunc signed w a

def toIntOpt (lo hi : Int) (a : Bits f) : WP (Option Int) :=
  fun Q => Q <| match a.toRat? with
    | none => none
    | some q => let t := ratTrunc q; if lo ≤ t ∧ t ≤ hi then some t else none

def compare (a b : Bits f) : WP (Option Ordering) := fun Q => Q (a.val.cmp b.val)
def cmpPred (p : CmpPred) (a b : Bits f) : WP Bool := fun Q => compare a b fun c => Q (p.holds c)

def minMax (max : Bool) (key : Bits f → Bits f) : Bits f → Bits f → WP (Bits f) :=
  minMaxCore compare max key

def minMaxNum (max : Bool) (key : Bits f → Bits f) : Bits f → Bits f → WP (Bits f) :=
  minMaxNumCore compare max key

def minMaxSSE (max : Bool) : Bits f → Bits f → WP (Bits f) :=
  minMaxSSECore compare max

end Ops

end NondetFloat

end
