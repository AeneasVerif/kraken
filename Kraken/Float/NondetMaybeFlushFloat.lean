/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetFloatCore

/-!
# NondetMaybeFlushFloat: All-Modes Full-Grid Flush-Oblivious Specification

Zero-external-dependency weakest-precondition (`WP`) specification valid simultaneously across:
- **all** 6 rounding modes (five IEEE 754 directions RNE, RNA, RUP, RDN, RTZ plus round-to-odd RTO),
- **all** NaN-propagation and default-NaN payload rules,
- **both** tininess-before-rounding and tininess-after-rounding rules, and
- **with or without** subnormal flushing (`DAZ`/`FTZ`/`FZ`/`FZ16` on, off, or mixed).

Sound on all 65,536 x86-64 MXCSR states (non-faulting writes), all 4,096 modelled AArch64 FPCR
states (`AH = FIZ = NEP = 0`; `AHP = 0` for `binary16` `fcvt`, i.e. all 2,048 states with
`AHP = 0`, non-faulting writes), x87 with `PC ≥ target` stored per op (excluding sNaN on bit-level
ops), C11 Annex F, and Lean core `Float`/`Float32` (excluding `-(NaN)` canonicalization).

Tightest flush-oblivious model: keeps full subnormal `[RD(q), RU(q)]` bracketing and explicitly
unions in `±0` FTZ and `∀ d : Bool, a.flush d` DAZ. For the simpler normal-grid flush-oblivious
model without subnormal mantissa arithmetic, see `NondetNormalFloat`.

Out of scope: exception flags, traps, specific NaN payloads, cross-op shared-mode correlation,
`FPCR.AH = 1` (FEAT_AFP), `FPCR.AHP = 1` (on `binary16` `fcvt`), raw 80-bit x87 / `PC < target`,
OCP FP8 E4M3, and RISC-V NaN-boxing.
-/

@[expose] public section

namespace NondetMaybeFlushFloat

open NondetFloatCore

abbrev Brackets (f : Format) := BracketsOn (Representable f)

def RoundsVal (f : Format) (q : Rat) (zs : Option Bool) : Val → Prop
  | .nan => False
  | .inf s => SignOk q zs s ∧ (q < -maxFinite f ∨ maxFinite f < q)
  | .fin s rv => SignOk q zs s ∧
      (Brackets f (· ≤ q) (q ≤ ·) rv ∨ (rv = 0 ∧ q.abs < minNormal f))

abbrev Rounds (f : Format) (q : Rat) (zs : Option Bool) (r : Bits f) : Prop :=
  RoundsVal f q zs r.val

def SqrtRounds (f : Format) (x : Rat) (r : Bits f) : Prop :=
  ∃ rv : Rat, r.val = .fin false rv ∧
    (Brackets f (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y => 0 ≤ y ∧ x ≤ y * y) rv ∨
     (rv = 0 ∧ x < minNormal f * minNormal f))

def realize (f : Format) : Ideal → WP (Bits f)
  | .nan, Q => qnan Q
  | .inf s, Q => Q (Bits.inf f s)
  | .fin q zs, Q => ∀ r, Rounds f q zs r → Q r
  | .sqrt x, Q => ∀ r, SqrtRounds f x r → Q r

section Ops
variable {f : Format}

def round1 {dst : Format} (op : Val → Ideal) : Bits f → WP (Bits dst) :=
  fl1 fun a => realize dst (op a.val)
def round2 (op : Val → Val → Ideal) : Bits f → Bits f → WP (Bits f) :=
  fl2 fun a b => realize f (op a.val b.val)
def round3 (op : Val → Val → Val → Ideal) (a b c : Bits f) : WP (Bits f) :=
  fun Q => ∀ d, realize f (op (a.flush d).val (b.flush d).val (c.flush d).val) Q

def add (a b : Bits f) : WP (Bits f) := round2 Val.add a b
abbrev sub (a b : Bits f) : WP (Bits f) := add a b.neg
def mul (a b : Bits f) : WP (Bits f) := round2 (fun x y => x.mul y) a b
abbrev nmul (a b : Bits f) : WP (Bits f) := mul a.neg b
def div (a b : Bits f) : WP (Bits f) := round2 (fun x y => x.div y) a b
def sqrt (a : Bits f) : WP (Bits f) := round1 Val.sqrt a
def fma (x y z : Bits f) : WP (Bits f) := round3 (fun a b c => (a.mul b).add c) x y z
def convert {src dst : Format} (a : Bits src) : WP (Bits dst) := round1 Val.exact a

abbrev neg (a : Bits f) : WP (Bits f) := NondetFloatCore.neg a
abbrev abs (a : Bits f) : WP (Bits f) := NondetFloatCore.abs a
abbrev copysign (x y : Bits f) : WP (Bits f) := NondetFloatCore.copysign x y

def ofRat (q : Rat) : WP (Bits f) := realize f (.fin q (some false))
abbrev ofInt (n : Int) : WP (Bits f) := ofRat (f := f) n

def toIntBy (rnd : IntRnd) (signed : Bool) (w : Nat) : Bits f → WP (BitVec w) :=
  fl1 fun a Q => match a.toRat? with
    | none => ∀ r, Q r
    | some q => ∀ t : Int, rnd q t → if InRange signed w t then Q (BitVec.ofInt w t) else ∀ r, Q r
abbrev toInt (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) := toIntBy .dyn signed w a
abbrev toIntTrunc (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) := toIntBy .trunc signed w a

/-- Truncating integer conversion (keeps `fl1` for uniformity; extensionally equal to the
non-flushed version since `ratTrunc q = 0` on all subnormals). -/
def toIntOpt (lo hi : Int) : Bits f → WP (Option Int) :=
  fl1 fun a Q => Q <| match a.toRat? with
    | none => none
    | some q => let t := ratTrunc q; if lo ≤ t ∧ t ≤ hi then some t else none

def compare : Bits f → Bits f → WP (Option Ordering) := fl2 fun a b Q => Q (a.val.cmp b.val)
def cmpPred (p : CmpPred) (a b : Bits f) : WP Bool := fun Q => compare a b fun c => Q (p.holds c)

def minMax (max : Bool) (key : Bits f → Bits f) : Bits f → Bits f → WP (Bits f) :=
  fl2 (minMaxCore (fun a b Q => Q (a.val.cmp b.val)) max key)

def minMaxNum (max : Bool) (key : Bits f → Bits f) : Bits f → Bits f → WP (Bits f) :=
  fl2 (minMaxNumCore (fun a b Q => Q (a.val.cmp b.val)) max key)

def minMaxSSE (max : Bool) : Bits f → Bits f → WP (Bits f) :=
  fl2 (minMaxSSECore (fun a b Q => Q (a.val.cmp b.val)) max)

end Ops

end NondetMaybeFlushFloat

end
