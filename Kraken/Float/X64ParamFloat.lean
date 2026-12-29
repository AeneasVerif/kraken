/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.ArchFloatCore

/-!
# X64ParamFloat: Parametrized Relational Specification of x86-64 SSE/AVX/FMA3

Zero-external-dependency (`Init` + `NondetFloatCore` + `ArchFloatCore` only) declarative `WP`
specification of x86-64 scalar floating-point instructions parameterized by `Cfg`
(`rm`, `daz`, `ftz`; all exceptions masked / non-faulting writes):
- **Rounding modes:** all 4 MXCSR modes (`rne`, `rup`, `rdn`, `rtz`; generalized over `Mode`),
  with tininess-after-rounding (`isTinyAfter` / `isSqrtTinyAfter`) when `ftz = true`.
- **NaN rules (Intel SDM Vol. 1 §4.8.3.5 & Table 14-17):** arithmetic ops return the *first* NaN
  operand quieted; invalid ops without NaN produce `-qNaN` (`Bits.defaultNaN f true`);
  `0 × ∞ + qNaN` returns `z` quieted (`fmaZeroInfQNaN = false`); `convert` transfers sign and
  shifted payload with quiet bit set.
- **Min/Max (`min`, `max`):** SSE `minss`/`maxss`/`minsd`/`maxsd` returning the second operand
  unchanged on NaN or `±0` tie (after `daz`).
- **Float-to-int (`toInt`, `toIntTrunc`):** returns `intIndefinite w` (`0x80…0`) on NaN, `±∞`,
  or out-of-range.

Out of scope: unmasked MXCSR trap faults, sticky exception flags, x87 80-bit `PC`/`RC` stack.
For the defaults-only specialization (`rne`, `daz = false`, `ftz = false`), see `X64DefaultFloat`.
-/

@[expose] public section

namespace X64ParamFloat

open NondetFloatCore ArchFloatCore

/-- x86-64 MXCSR rounding and flushing configuration (`MXCSR.{RC, DAZ, FTZ}`). -/
structure Cfg where
  rm : Mode := .rne
  daz : Bool := false
  ftz : Bool := false
  deriving DecidableEq, Inhabited, Repr

/-- Default x86-64 MXCSR rounding/flushing state (`RC = RNE`, `DAZ = 0`, `FTZ = 0`). -/
abbrev Cfg.default : Cfg := {}

/-- x86-64 default NaN (*QNaN floating-point indefinite*): sign 1, quiet bit set, payload 0. -/
abbrev defaultNaN (f : Format) : Bits f := Bits.defaultNaN f true

/-- First NaN in source-operand order, quieted. -/
def propagateNaN {f : Format} (ops : List (Bits f)) : Option (Bits f) :=
  (ops.find? Bits.isNaN).map Bits.quiet

/-- x86-64 `w`-bit integer indefinite value `0x80…0`. -/
def intIndefinite (w : Nat) : BitVec w := BitVec.ofNat w (2 ^ (w - 1))

/-- Realize an `Ideal` under x86-64 config `cfg` (tininess after rounding, `-qNaN` default). -/
def realize (f : Format) (cfg : Cfg) : Ideal → WP (Bits f) :=
  realizeMode f cfg.rm cfg.ftz false (defaultNaN f)

section Ops
variable {f : Format} (cfg : Cfg)

def withNaN (ops : List (Bits f)) (k : WP (Bits f)) : WP (Bits f) :=
  fun Q => match propagateNaN ops with
    | some n => Q n
    | none => k Q

def add (a b : Bits f) : WP (Bits f) :=
  let a := a.flush cfg.daz; let b := b.flush cfg.daz
  withNaN [a, b] (realize f cfg (a.val.add b.val))

def sub (a b : Bits f) : WP (Bits f) :=
  let a := a.flush cfg.daz; let b := b.flush cfg.daz
  withNaN [a, b] (realize f cfg (a.val.add b.neg.val))

def mul (a b : Bits f) : WP (Bits f) :=
  let a := a.flush cfg.daz; let b := b.flush cfg.daz
  withNaN [a, b] (realize f cfg (a.val.mul b.val))

def div (a b : Bits f) : WP (Bits f) :=
  let a := a.flush cfg.daz; let b := b.flush cfg.daz
  withNaN [a, b] (realize f cfg (a.val.div b.val))

def sqrt (a : Bits f) : WP (Bits f) :=
  let a := a.flush cfg.daz
  withNaN [a] (realize f cfg a.val.sqrt)

/-- `vfmadd`: `x * y + z` (NaN priority `[x, y, z]`; `0 × ∞ + qNaN` returns quieted `z`). -/
def fma (x y z : Bits f) : WP (Bits f) :=
  let x := x.flush cfg.daz; let y := y.flush cfg.daz; let z := z.flush cfg.daz
  withNaN [x, y, z] (realize f cfg ((x.val.mul y.val).add z.val))

abbrev fmadd132 (a b c : Bits f) : WP (Bits f) := fma cfg a c b
abbrev fmadd213 (a b c : Bits f) : WP (Bits f) := fma cfg b a c
abbrev fmadd231 (a b c : Bits f) : WP (Bits f) := fma cfg b c a

/-- `cvtss2sd` / `cvtsd2ss` (and F16C via `convertWith`). -/
def convertWith (flushIn flushOut : Bool) {src dst : Format} (a : Bits src) : WP (Bits dst) :=
  let a := a.flush flushIn
  fun Q => if a.isNaN then Q (Bits.convertNaN src dst a)
    else realizeMode dst cfg.rm flushOut false (defaultNaN dst) a.val Q

abbrev convert {src dst : Format} (a : Bits src) : WP (Bits dst) :=
  convertWith cfg cfg.daz cfg.ftz a

abbrev neg (a : Bits f) : WP (Bits f) := NondetFloatCore.neg a
abbrev abs (a : Bits f) : WP (Bits f) := NondetFloatCore.abs a
abbrev copysign (x y : Bits f) : WP (Bits f) := NondetFloatCore.copysign x y

def ofRat (q : Rat) : WP (Bits f) := realize f cfg (.fin q (some false))
abbrev ofInt (n : Int) : WP (Bits f) := ofRat (f := f) cfg n

/-- `minss`/`minsd` (`max = false`) and `maxss`/`maxsd` (`max = true`). -/
def minMax (max : Bool) (a b : Bits f) : WP (Bits f) :=
  let a := a.flush cfg.daz; let b := b.flush cfg.daz
  fun Q => Q (if a.val.cmp b.val == some (if max then .gt else .lt) then a else b)

abbrev min (a b : Bits f) : WP (Bits f) := minMax cfg false a b
abbrev max (a b : Bits f) : WP (Bits f) := minMax cfg true a b

def compare (a b : Bits f) : WP (Option Ordering) :=
  let a := a.flush cfg.daz; let b := b.flush cfg.daz
  fun Q => Q (a.val.cmp b.val)

def cmpPred (p : CmpPred) (a b : Bits f) : WP Bool :=
  fun Q => compare cfg a b fun c => Q (p.holds c)

/-- `cvts*2si` (rounding in `cfg.rm`, signed `w`-bit, returning `intIndefinite w` on invalid). -/
def toInt (w : Nat) (a : Bits f) : WP (BitVec w) :=
  toIntCore cfg.rm true w (fun _ => intIndefinite w) (a.flush cfg.daz)

/-- `cvtts*2si` (truncating toward zero, signed `w`-bit, returning `intIndefinite w` on invalid). -/
def toIntTrunc (w : Nat) (a : Bits f) : WP (BitVec w) :=
  toIntCore .rtz true w (fun _ => intIndefinite w) (a.flush cfg.daz)

end Ops

end X64ParamFloat

end
