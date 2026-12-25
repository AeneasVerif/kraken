/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.ArchFloatCore

/-!
# AArch64ParamFloat: Parametrized Relational Specification of AArch64 Scalar FP

Zero-external-dependency (`Init` + `NondetFloatCore` + `ArchFloatCore` only) declarative `WP`
specification of A64 scalar floating-point instructions parameterized by `Cfg`
(`rm`, `fz`, `fz16`, `dn`; `AH = AHP = FIZ = NEP = 0`, traps ignored / non-faulting):
- **Flushing:** tininess-before-rounding (`isTinyBefore` / `isSqrtTinyBefore`); `fz16` governs
  `binary16`, `fz` governs all other formats (`fcvt` ignores `fz16` on both sides).
- **NaN rules (Arm ARM `FPProcessNaNs` / `FPProcessNaNs3`):** first signalling NaN in operand
  order, else first quiet NaN; quieted or replaced by `+qNaN` (`Bits.defaultNaN f false`) when
  `dn = true`. `fmadd x y z` searches `[z, x, y]` and `0 × ∞ + qNaN` produces `defaultNaN`
  (`fmaZeroInfQNaN = true`).
- **`fnmul`:** rounds `a * b` then flips the sign bit (even on NaN / `defaultNaN`).
- **`fmin`/`fmax` & `fminnm`/`fmaxnm`:** `-0 < +0` exact; `fminnm`/`fmaxnm` replace a lone quiet
  NaN with `+∞`/`-∞` before `fmin`/`fmax`.
- **`toFixed` / `fcvtzs` / `fcvtzu`:** saturating (`NaN → 0`, negative → `INT_MIN`/`0`, positive
  → `INT_MAX`/`UINT_MAX`).

Out of scope: `FPCR.AH = 1` (FEAT_AFP), `FPCR.AHP = 1`, `FPCR.FIZ = 1`, trapped exceptions,
FPSR cumulative flags, and `F128` (ignores `FZ`). For defaults-only (`rm = rne`, `fz = fz16 = dn = false`),
see `AArch64DefaultFloat`.
-/

@[expose] public section

namespace AArch64ParamFloat

open NondetFloatCore ArchFloatCore

/-- AArch64 FPCR rounding, flushing, and default-NaN configuration (`AH = AHP = FIZ = NEP = 0`). -/
structure Cfg where
  rm : Mode := .rne
  fz : Bool := false
  fz16 : Bool := false
  dn : Bool := false
  deriving DecidableEq, Inhabited, Repr

abbrev Cfg.default : Cfg := {}

/-- AArch64 default NaN (`FPDefaultNaN`): sign 0, quiet bit set, payload 0. -/
abbrev defaultNaN (f : Format) : Bits f := Bits.defaultNaN f false

/-- Whether format `f` flushes subnormals under `cfg` (`fz16` for `binary16`, `fz` otherwise). -/
def flushes (cfg : Cfg) (f : Format) : Bool :=
  if f.exponentBits == 5 && f.mantissaBitsWithoutImplicit == 10 then cfg.fz16 else cfg.fz

/-- `FPProcessNaN`: quieted, or `defaultNaN` when `dn = true`. -/
def processNaN {f : Format} (dn : Bool) (a : Bits f) : Bits f :=
  if dn then defaultNaN f else ArchFloatCore.Bits.quiet a

/-- `FPProcessNaNs`: first sNaN in `ops`, else first qNaN, processed under `dn`. -/
def selectNaN {f : Format} (dn : Bool) (ops : List (Bits f)) : Option (Bits f) :=
  match ops.find? Bits.isSNaN with
  | some n => some (processNaN dn n)
  | none => (ops.find? Bits.isNaN).map (processNaN dn)

/-- `FPConvertNaN`: transfer NaN payload across formats, or `defaultNaN` when `dn = true`. -/
def convertNaN (dn : Bool) (src dst : Format) (a : Bits src) : Bits dst :=
  if dn then defaultNaN dst else Bits.convertNaN src dst a

/-- AArch64 `FPToFixed` saturation (`NaN → 0`, negative → `INT_MIN`/`0`, positive → `INT_MAX`/`UINT_MAX`). -/
def saturate {f : Format} (signed : Bool) (w : Nat) (a : Bits f) : BitVec w :=
  if a.isNaN then 0
  else if a.sign then (if signed then BitVec.ofInt w (-(2 ^ (w - 1) : Int)) else 0)
  else (if signed then BitVec.ofNat w (2 ^ (w - 1) - 1) else BitVec.allOnes w)

/-- Realize an `Ideal` under AArch64 config `cfg` (tininess before rounding, `+qNaN` default). -/
def realize (f : Format) (cfg : Cfg) : Ideal → WP (Bits f) :=
  realizeMode f cfg.rm (flushes cfg f) true (defaultNaN f)

section Ops
variable {f : Format} (cfg : Cfg)

def withNaN (ops : List (Bits f)) (k : WP (Bits f)) : WP (Bits f) :=
  fun Q => match selectNaN cfg.dn ops with
    | some n => Q n
    | none => k Q

def fadd (a b : Bits f) : WP (Bits f) :=
  let d := flushes cfg f; let a := a.flush d; let b := b.flush d
  withNaN cfg [a, b] (realize f cfg (a.val.add b.val))

def fsub (a b : Bits f) : WP (Bits f) :=
  let d := flushes cfg f; let a := a.flush d; let b := b.flush d
  withNaN cfg [a, b] (realize f cfg (a.val.add b.neg.val))

def fmul (a b : Bits f) : WP (Bits f) :=
  let d := flushes cfg f; let a := a.flush d; let b := b.flush d
  withNaN cfg [a, b] (realize f cfg (a.val.mul b.val))

/-- `fnmul`: rounds `a * b` (including NaN selection) then flips the sign bit. -/
def fnmul (a b : Bits f) : WP (Bits f) :=
  fun Q => fmul cfg a b fun r => Q r.neg

def fdiv (a b : Bits f) : WP (Bits f) :=
  let d := flushes cfg f; let a := a.flush d; let b := b.flush d
  withNaN cfg [a, b] (realize f cfg (a.val.div b.val))

def fsqrt (a : Bits f) : WP (Bits f) :=
  let a := a.flush (flushes cfg f)
  withNaN cfg [a] (realize f cfg a.val.sqrt)

/-- `fmadd x y z`: `z + x * y` (NaN order `[z, x, y]`, `0 × ∞ + qNaN → defaultNaN`). -/
def fmadd (x y z : Bits f) : WP (Bits f) :=
  let d := flushes cfg f; let x := x.flush d; let y := y.flush d; let z := z.flush d
  let zeroInf :=
    (match x.val, y.val with
      | .fin _ qx, .inf _ => qx == 0
      | .inf _, .fin _ qy => qy == 0
      | _, _ => false)
  fun Q => match selectNaN cfg.dn [z, x, y] with
    | some n =>
        if zeroInf && z.isQNaN && !x.isNaN && !y.isNaN then Q (defaultNaN f) else Q n
    | none => realize f cfg ((x.val.mul y.val).add z.val) Q

abbrev fmsub (x y z : Bits f) : WP (Bits f) := fmadd cfg x.neg y z
abbrev fnmadd (x y z : Bits f) : WP (Bits f) := fmadd cfg x.neg y z.neg
abbrev fnmsub (x y z : Bits f) : WP (Bits f) := fmadd cfg x y z.neg

abbrev fneg (a : Bits f) : WP (Bits f) := NondetFloatCore.neg a
abbrev fabs (a : Bits f) : WP (Bits f) := NondetFloatCore.abs a

/-- `fcvt` (`FPConvert`, `AHP = 0`): ignores `fz16` on both `src` and `dst`; `fz` applies to
non-`binary16` sides. -/
def fcvt {src dst : Format} (a : Bits src) : WP (Bits dst) :=
  let cfg' := { cfg with fz16 := false }
  let a := a.flush (flushes cfg' src)
  fun Q => if a.isNaN then Q (convertNaN cfg.dn src dst a)
    else realize dst cfg' a.val Q

/-- `bfcvt` (`FPConvertBF`): single to bfloat16 using full `cfg`. -/
def bfcvt (a : F32) : WP BF16 :=
  let a := a.flush (flushes cfg Float.Model.Format.binary32)
  fun Q => if a.isNaN then Q (convertNaN cfg.dn Float.Model.Format.binary32 bfloat16 a)
    else realize bfloat16 cfg a.val Q

def ofRat (q : Rat) : WP (Bits f) := realize f cfg (.fin q (some false))
abbrev ofInt (n : Int) : WP (Bits f) := ofRat (f := f) cfg n

/-- `FPMin` (`max = false`) / `FPMax` (`max = true`): `-0 < +0`, after input flushing and NaN. -/
def minMax (max : Bool) (a b : Bits f) : WP (Bits f) :=
  let d := flushes cfg f; let a := a.flush d; let b := b.flush d
  withNaN cfg [a, b] fun Q =>
    let c := a.val.cmp b.val
    let r := if c == some (if max then .gt else .lt) then a else b
    match r.val with
    | .inf _ => Q r
    | .fin _ q =>
        if q == 0 then Q (Bits.zero f (if max then a.sign && b.sign else a.sign || b.sign))
        else Q r
    | .nan => Q (defaultNaN f)

abbrev fmin (a b : Bits f) : WP (Bits f) := minMax cfg false a b
abbrev fmax (a b : Bits f) : WP (Bits f) := minMax cfg true a b

/-- `FPMinNum` / `FPMaxNum`: lone qNaN becomes `+∞` (min) or `-∞` (max), then `minMax`. -/
def minMaxNum (max : Bool) (a b : Bits f) : WP (Bits f) :=
  let a' := if a.isQNaN && !b.isQNaN then Bits.inf f max else a
  let b' := if !a.isQNaN && b.isQNaN then Bits.inf f max else b
  minMax cfg max a' b'

abbrev fminnm (a b : Bits f) : WP (Bits f) := minMaxNum cfg false a b
abbrev fmaxnm (a b : Bits f) : WP (Bits f) := minMaxNum cfg true a b

def compare (a b : Bits f) : WP (Option Ordering) :=
  let d := flushes cfg f; let a := a.flush d; let b := b.flush d
  fun Q => Q (a.val.cmp b.val)

def cmpPred (p : CmpPred) (a b : Bits f) : WP Bool :=
  fun Q => compare cfg a b fun c => Q (p.holds c)

/-- `FPToFixed` (0 fraction bits) rounding in instruction mode `irm` (`fcvtzs`, `fcvtns`, etc.). -/
def toFixed (irm : Mode) (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) :=
  toIntCore irm signed w (saturate signed w) (a.flush (flushes cfg f))

abbrev fcvtzs (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed cfg .rtz true w a
abbrev fcvtzu (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed cfg .rtz false w a
abbrev fcvtns (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed cfg .rne true w a
abbrev fcvtnu (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed cfg .rne false w a
abbrev fcvtas (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed cfg .rna true w a
abbrev fcvtau (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed cfg .rna false w a
abbrev fcvtms (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed cfg .rdn true w a
abbrev fcvtmu (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed cfg .rdn false w a
abbrev fcvtps (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed cfg .rup true w a
abbrev fcvtpu (w : Nat) (a : Bits f) : WP (BitVec w) := toFixed cfg .rup false w a

end Ops

end AArch64ParamFloat

end
