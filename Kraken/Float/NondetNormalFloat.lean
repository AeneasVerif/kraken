/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetFloatCore

/-!
# NondetNormalFloat: All-Modes Normal-Grid Flush-Oblivious Specification

Zero-external-dependency weakest-precondition (`WP`) specification valid simultaneously across
all 6 rounding modes (five IEEE 754 directions plus round-to-odd), all NaN payload rules, both
tininess rules, and **with or without** subnormal flushing (all 65,536 x86-64 MXCSR states, all
4,096 modelled AArch64 FPCR states with `AH = FIZ = NEP = 0` and `AHP = 0` for `binary16` `fcvt`
— i.e. all 2,048 states with `AHP = 0` — on non-faulting writes, x87 with `PC ≥ target` stored per
op excluding sNaN on bit-level ops, C11 Annex F, and Lean core `Float`/`Float32` excluding `-(NaN)`
canonicalization).

Uses **zero subnormal mantissa arithmetic** and **zero explicit `FTZ` disjuncts** (retaining
`Bits.flush` only where `minMax*` return raw input bits):
- **Inputs (`InVal`):** exact on `NaN`/`±∞`/`±0`/normals; a sign-`s` subnormal denotes any
  rational in `[0, minNormal)` or `(-minNormal, 0]`, covering both `DAZ = 0` and `DAZ = 1`
  without havocing subnormal accumulators in branchless FMA loops.
- **Outputs (`Rounds`/`SqrtRounds`):** brackets against `NormalRep` (normals and `0`), matching
  full IEEE on `q = 0` and `|q| ≥ minNormal` and widening `0 < |q| < minNormal` to the connected
  band `{±0, sign-s subnormals, ±minNormal}`.

Out of scope: exception flags, traps, specific NaN payloads, cross-op mode correlation, subnormal
ULP tightness below `minNormal`, `FPCR.AH = 1` (FEAT_AFP), `FPCR.AHP = 1` (on `binary16` `fcvt`),
raw 80-bit x87 / `PC < target`, OCP FP8 E4M3, and RISC-V NaN-boxing.
-/

@[expose] public section

namespace NondetNormalFloat

open NondetFloatCore

abbrev Brackets (f : Format) := BracketsOn (NormalRep f)

def InVal {f : Format} (a : Bits f) (v : Val) : Prop :=
  match a.normVal? with
  | some u => v = u
  | none => ∃ q : Rat, v = .fin a.sign q ∧
      (if a.sign then -minNormal f < q ∧ q ≤ 0 else 0 ≤ q ∧ q < minNormal f)

def Rounds (f : Format) (q : Rat) (zs : Option Bool) (r : Bits f) : Prop :=
  match r.normVal? with
  | some .nan => False
  | some (.inf s) => SignOk q zs s ∧ (q < -maxFinite f ∨ maxFinite f < q)
  | some (.fin s rv) => SignOk q zs s ∧ Brackets f (· ≤ q) (q ≤ ·) rv
  | none => if r.sign then -minNormal f < q ∧ q < 0 else 0 < q ∧ q < minNormal f

def SqrtRounds (f : Format) (x : Rat) (r : Bits f) : Prop :=
  match r.normVal? with
  | some (.fin false rv) =>
      Brackets f (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y => 0 ≤ y ∧ x ≤ y * y) rv
  | none => r.sign = false ∧ 0 < x ∧ x < minNormal f * minNormal f
  | _ => False

def realize (f : Format) : Ideal → WP (Bits f)
  | .nan, Q => qnan Q
  | .inf s, Q => Q (Bits.inf f s)
  | .fin q zs, Q => ∀ r, Rounds f q zs r → Q r
  | .sqrt x, Q => ∀ r, SqrtRounds f x r → Q r

section Ops
variable {f : Format}

def round1 {dst : Format} (op : Val → Ideal) (a : Bits f) : WP (Bits dst) :=
  fun Q => ∀ va, InVal a va → realize dst (op va) Q
def round2 (op : Val → Val → Ideal) (a b : Bits f) : WP (Bits f) :=
  fun Q => ∀ va vb, InVal a va → InVal b vb → realize f (op va vb) Q
def round3 (op : Val → Val → Val → Ideal) (a b c : Bits f) : WP (Bits f) :=
  fun Q => ∀ va vb vc, InVal a va → InVal b vb → InVal c vc → realize f (op va vb vc) Q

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

def toIntBy (rnd : IntRnd) (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) :=
  fun Q => ∀ va, InVal a va → match va with
    | .fin _ q => ∀ t : Int, rnd q t → if InRange signed w t then Q (BitVec.ofInt w t) else ∀ r, Q r
    | _ => ∀ r, Q r
abbrev toInt (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) := toIntBy .dyn signed w a
abbrev toIntTrunc (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) := toIntBy .trunc signed w a

/-- Pure truncating integer conversion: exact on subnormals (`none => 0`) because `f.he : 2 ≤ f.exponentBits`
implies `emin f ≤ 0` and `minNormal f ≤ 1`, so `ratTrunc q = 0` for every subnormal `q`. -/
def toIntOpt (lo hi : Int) (a : Bits f) : WP (Option Int) :=
  fun Q => Q <| match a.normVal? with
    | some (.fin _ q) => let t := ratTrunc q; if lo ≤ t ∧ t ≤ hi then some t else none
    | none => if lo ≤ 0 ∧ 0 ≤ hi then some 0 else none
    | _ => none

def compare (a b : Bits f) : WP (Option Ordering) :=
  fun Q => ∀ va vb, InVal a va → InVal b vb → Q (va.cmp vb)
def cmpPred (p : CmpPred) (a b : Bits f) : WP Bool := fun Q => compare a b fun c => Q (p.holds c)

def minMax (max : Bool) (key : Bits f → Bits f) : Bits f → Bits f → WP (Bits f) :=
  fl2 (minMaxCore compare max key)

def minMaxNum (max : Bool) (key : Bits f → Bits f) : Bits f → Bits f → WP (Bits f) :=
  fl2 (minMaxNumCore compare max key)

def minMaxSSE (max : Bool) : Bits f → Bits f → WP (Bits f) :=
  fl2 (minMaxSSECore compare max)

end Ops

end NondetNormalFloat

end
