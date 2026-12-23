/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.ArchFloatCore

/-!
# RV64GCParamFloat: Parametrized Relational Specification of RISC-V RV64GC (`F`/`D`)

Zero-external-dependency (`Init` + `NondetFloatCore` + `ArchFloatCore` only) declarative `WP`
specification of the RISC-V `F` and `D` standard floating-point extensions (RISC-V Unprivileged
ISA Spec v2.2), parameterized by `Cfg` (`rm : Mode`, covering all 5 RISC-V rounding modes
`RNE = 000`, `RTZ = 001`, `RDN = 010`, `RUP = 011`, `RMM = 100` [`Mode.rna`]):
- **Gradual underflow only:** RISC-V has no `DAZ` or `FTZ` modes.
- **Canonical qNaN:** every NaN-producing operation (`fadd`, `fsub`, `fmul`, `fdiv`, `fsqrt`,
  `fmadd`..`fnmadd`, `fcvt`, `fmin`/`fmax` on two NaNs) returns the canonical positive quiet NaN
  `canonicalQNaN f := Bits.defaultNaN f false` (`0x7fc00000` for `F32`, `0x7ff8000000000000` for
  `F64`).
- **`fmin`/`fmax` (RISC-V `F`/`D` v2.2):** IEEE 754-2008 `minNum`/`maxNum` semantics — if both
  operands are NaN, returns `canonicalQNaN`; if exactly one is NaN (quiet or signalling), returns
  the other operand; `-0 < +0` exact.
- **`fcvt.{w,l,wu,lu}.{s,d}`:** saturates out-of-range inputs; **NaN saturates to `+∞` (`INT_MAX`
  for signed, `UINT_MAX` for unsigned)**, contrasting with AArch64 (`0`) and x86-64 (`INT_MIN`).
  Note: on RV64, 32-bit `fcvt.w.*`/`fcvt.wu.*` sign-extend the 32-bit result to `XLEN = 64` in
  the integer register; `toInt` models the exact `w`-bit architectural result.
- **64-bit NaN-boxing (`unboxF32` / `boxF32`):** models `F` values stored in 64-bit `D` registers
  (upper 32 bits must be all ones, else treated as canonical `F32` qNaN).

Out of scope: `fflags` cumulative exception flags (note RISC-V uses tininess-before-rounding for
the `UF` flag only; numerical results are unaffected). For the defaults-only specialization
(`rm = rne`), see `RV64GCDefaultFloat`.
-/

@[expose] public section

namespace RV64GCParamFloat

open NondetFloatCore ArchFloatCore

/-- RISC-V `fcsr.frm` / instruction rounding mode (`rne`, `rtz`, `rdn`, `rup`, `rna` = `RMM`). -/
structure Cfg where
  rm : Mode := .rne
  deriving DecidableEq, Inhabited, Repr

abbrev Cfg.default : Cfg := {}

/-- RISC-V canonical quiet NaN (`0x7fc00000` for `F32`, `0x7ff8000000000000` for `F64`). -/
abbrev canonicalQNaN (f : Format) : Bits f := Bits.defaultNaN f false

/-- Unbox an `F32` stored in a 64-bit `D` register (`f[i][63:32] == 0xFFFFFFFF`, else canonical `F32` qNaN). -/
def unboxF32 (reg : BitVec 64) : F32 :=
  if (reg >>> 32).truncate 32 == BitVec.allOnes 32 then ⟨reg.truncate 32⟩
  else canonicalQNaN Float.Model.Format.binary32

/-- NaN-box an `F32` result into a 64-bit `D` register by setting bits `[63:32]` to `0xFFFFFFFF`. -/
def boxF32 (a : F32) : BitVec 64 :=
  (BitVec.allOnes 32 ++ a.raw)

/-- RISC-V `fcvt.{w,l,wu,lu}` saturation: **NaN saturates to `INT_MAX` / `UINT_MAX`** (like `+∞`),
negative overflow to `INT_MIN` / `0`, positive overflow to `INT_MAX` / `UINT_MAX`. -/
def saturate {f : Format} (signed : Bool) (w : Nat) (a : Bits f) : BitVec w :=
  if !a.isNaN && a.sign then (if signed then BitVec.ofInt w (-(2 ^ (w - 1) : Int)) else 0)
  else (if signed then BitVec.ofNat w (2 ^ (w - 1) - 1) else BitVec.allOnes w)

/-- Realize an `Ideal` under RISC-V rounding mode `cfg.rm` (gradual underflow, canonical `+qNaN`). -/
def realize (f : Format) (cfg : Cfg) : Ideal → WP (Bits f) :=
  realizeMode f cfg.rm false true (canonicalQNaN f)

section Ops
variable {f : Format} (cfg : Cfg)

def fadd (a b : Bits f) : WP (Bits f) := realize f cfg (a.val.add b.val)
def fsub (a b : Bits f) : WP (Bits f) := realize f cfg (a.val.add b.neg.val)
def fmul (a b : Bits f) : WP (Bits f) := realize f cfg (a.val.mul b.val)
def fdiv (a b : Bits f) : WP (Bits f) := realize f cfg (a.val.div b.val)
def fsqrt (a : Bits f) : WP (Bits f) := realize f cfg a.val.sqrt

/-- `fmadd`: `(x * y) + z`. Note `Val.mul`/`Val.add` yield `.nan` on any NaN or `0 × ∞`, which
`realize` maps to `canonicalQNaN f` — matching RISC-V's canonical-NaN semantics identically! -/
def fmadd (x y z : Bits f) : WP (Bits f) := realize f cfg ((x.val.mul y.val).add z.val)
/-- `fmsub`: `(x * y) - z`. -/
abbrev fmsub (x y z : Bits f) : WP (Bits f) := fmadd cfg x y z.neg
/-- `fnmsub`: `-(x * y) + z`. -/
abbrev fnmsub (x y z : Bits f) : WP (Bits f) := fmadd cfg x.neg y z
/-- `fnmadd`: `-(x * y) - z`. -/
abbrev fnmadd (x y z : Bits f) : WP (Bits f) := fmadd cfg x.neg y z.neg

/-- `fsgnj`: copy sign bit of `y` onto `x` (bit-exact, no NaN canonicalization). -/
abbrev fsgnj (x y : Bits f) : WP (Bits f) := NondetFloatCore.copysign x y
/-- `fsgnjn`: copy negated sign bit of `y` onto `x` (`fneg x = fsgnjn x x`). -/
abbrev fsgnjn (x y : Bits f) : WP (Bits f) := NondetFloatCore.copysign x y.neg
/-- `fsgnjx`: XOR sign bit of `x` with sign bit of `y` (`fabs x = fsgnjx x x`). -/
def fsgnjx (x y : Bits f) : WP (Bits f) :=
  fun Q => Q (if y.sign then x.neg else x)
abbrev fneg (a : Bits f) : WP (Bits f) := NondetFloatCore.neg a
abbrev fabs (a : Bits f) : WP (Bits f) := NondetFloatCore.abs a

/-- `fcvt.s.d` / `fcvt.d.s`: FP→FP conversion (NaN maps to `canonicalQNaN dst`). -/
def fcvt {src dst : Format} (a : Bits src) : WP (Bits dst) := realize dst cfg a.val

def ofRat (q : Rat) : WP (Bits f) := realize f cfg (.fin q (some false))
abbrev ofInt (n : Int) : WP (Bits f) := ofRat (f := f) cfg n

/-- RISC-V `fmin`/`fmax` (v2.2): both NaN → `canonicalQNaN`; one NaN → the other operand;
`-0 < +0` exact. -/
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

/-- `fcvt.{w,l,wu,lu}.{s,d}` in mode `cfg.rm` (saturating, `NaN → INT_MAX/UINT_MAX`). -/
def toInt (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) :=
  toIntCore cfg.rm signed w (saturate signed w) a

/-- `fcvt.{w,l,wu,lu}.{s,d}` with static `RTZ` rounding mode. -/
def toIntTrunc (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) :=
  toIntCore .rtz signed w (saturate signed w) a

end Ops

end RV64GCParamFloat

end
