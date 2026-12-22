/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetFloatCore

/-!
# NondetFlushFloat: All-Modes Always-Flushing Specification (`DAZ = FTZ = 1`)

Zero-external-dependency weakest-precondition (`WP`) specification for hardware with **effective
input AND output subnormal flushing enabled**, valid across all 6 rounding modes (five IEEE 754
directions plus round-to-odd), all NaN payload rules, and both tininess rules (tininess-before-
rounding on AArch64 `FZ = 1`, tininess-after-rounding on x86-64 `FTZ = 1`). All core flushing ops
use **zero subnormal mantissa arithmetic** (`normVal?` + `NormalRep`; `convertWith` uses `Bits.val`
and `Representable` only when a side is explicitly `false`):
- **Inputs:** every subnormal operand is deterministically flushed to `Bits.zero f a.sign` (`DAZ = 1`).
- **Outputs:** rounded ops never output a subnormal (`r.normVal? = none` is `False`). For
  `0 < |q| ≤ afterTinyBound f` (`2^emin - 2^(emin - m - 1)`), **both** tininess rules flush to
  `Bits.zero f s` in all 6 modes; in `(afterTinyBound f, minNormal f)`, tininess-before-rounding
  flushes to `±0` while tininess-after-rounding may round up to `±minNormal`.

**Hardware scope (strict preconditions — UNSOUND on default `DAZ = FTZ = 0` IEEE/x86/Arm/C11/Lean!):**
- **x86-64:** SSE/AVX/FMA3 `F32`/`F64` (and `vcvtneps2bf16`) with `MXCSR.DAZ = FTZ = 1`
  (non-faulting writes). On x86-64, only `minMaxSSE` models an instruction (`minss`/`maxss`/
  `minsd`/`maxsd`); `minMax`/`minMaxNum` model AArch64 `fmin`/`fmax`/`fminnm`/`fmaxnm` under
  `FZ = 1`. For x86 F16C conversions (`vcvtph2ps` ignores both DAZ/FTZ; `vcvtps2ph` honors source
  DAZ and ignores destination FTZ), use `convertWith false false` / `convertWith true false`.
- **AArch64:** `F32`/`F64`/`BF16` with `FPCR.FZ = 1` (`AH = AHP = 0`), and `F16` non-`fcvt` ops
  with `FPCR.FZ16 = 1`. **Excludes** `F128` (ignores `FZ`), `F16` with `FZ16 = 0`, and AArch64
  `fcvt` involving `binary16` (ignores `FZ16` on the `binary16` side — use `convertWith` with
  `false` on any `binary16` side, or `NondetNormalFloat` / `NondetMaybeFlushFloat`).

Out of scope: default `DAZ = FTZ = 0` hardware, exception flags, traps, specific NaN payloads,
cross-op mode correlation, `FPCR.AH = 1` (FEAT_AFP), `FPCR.AHP = 1`, AArch64 `F128`, AVX512-FP16,
raw 80-bit x87, OCP FP8 E4M3, and RISC-V NaN-boxing.
-/

@[expose] public section

namespace NondetFlushFloat

open NondetFloatCore

abbrev Brackets (f : Format) := BracketsOn (NormalRep f)

def flushVal {f : Format} (a : Bits f) : Val := a.normVal?.getD (.fin a.sign 0)

def Rounds (f : Format) (q : Rat) (zs : Option Bool) (r : Bits f) : Prop :=
  match r.normVal? with
  | some .nan | none => False
  | some (.inf s) => SignOk q zs s ∧ (q < -maxFinite f ∨ maxFinite f < q)
  | some (.fin s rv) => SignOk q zs s ∧
      ((afterTinyBound f < q.abs ∧ Brackets f (· ≤ q) (q ≤ ·) rv) ∨
       (rv = 0 ∧ q.abs < minNormal f))

def SqrtRounds (f : Format) (x : Rat) (r : Bits f) : Prop :=
  match r.normVal? with
  | some (.fin false rv) =>
      ((afterTinyBound f * afterTinyBound f < x ∧
        Brackets f (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y => 0 ≤ y ∧ x ≤ y * y) rv) ∨
       (rv = 0 ∧ x < minNormal f * minNormal f))
  | _ => False

def realize (f : Format) : Ideal → WP (Bits f)
  | .nan, Q => qnan Q
  | .inf s, Q => Q (Bits.inf f s)
  | .fin q zs, Q => ∀ r, Rounds f q zs r → Q r
  | .sqrt x, Q => ∀ r, SqrtRounds f x r → Q r

section Ops
variable {f : Format}

def add (a b : Bits f) : WP (Bits f) := realize f ((flushVal a).add (flushVal b))
abbrev sub (a b : Bits f) : WP (Bits f) := add a b.neg
def mul (a b : Bits f) : WP (Bits f) := realize f ((flushVal a).mul (flushVal b))
abbrev nmul (a b : Bits f) : WP (Bits f) := mul a.neg b
def div (a b : Bits f) : WP (Bits f) := realize f ((flushVal a).div (flushVal b))
def sqrt (a : Bits f) : WP (Bits f) := realize f (flushVal a).sqrt
def fma (x y z : Bits f) : WP (Bits f) :=
  realize f (((flushVal x).mul (flushVal y)).add (flushVal z))

/-- FP→FP conversion parameterized by whether hardware flushes the source (`flushIn`) and
destination (`flushOut`): `true true` for `F32 ↔ F64` under `DAZ=FTZ=1`/`FZ=1`; `false` on any
`binary16` side (AArch64 `fcvt` ignores `FZ16`; x86 F16C `vcvtph2ps` uses `false false`,
`vcvtps2ph` uses `true false`). Uses `Bits.val`/`RoundsFullVal` only on `false` sides. -/
def convertWith (flushIn flushOut : Bool) {src dst : Format} (a : Bits src) : WP (Bits dst) :=
  fun Q => match (if flushIn then flushVal a else a.val) with
    | .nan => qnan Q
    | .inf s => Q (Bits.inf dst s)
    | .fin s q =>
        if flushOut then ∀ r, Rounds dst q (some s) r → Q r
        else ∀ r, RoundsFullVal dst q (some s) r.val → Q r

abbrev convert {src dst : Format} (a : Bits src) : WP (Bits dst) := convertWith true true a

abbrev neg (a : Bits f) : WP (Bits f) := NondetFloatCore.neg a
abbrev abs (a : Bits f) : WP (Bits f) := NondetFloatCore.abs a
abbrev copysign (x y : Bits f) : WP (Bits f) := NondetFloatCore.copysign x y

def ofRat (q : Rat) : WP (Bits f) := realize f (.fin q (some false))
abbrev ofInt (n : Int) : WP (Bits f) := ofRat (f := f) n

def toIntBy (rnd : IntRnd) (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) :=
  fun Q => match flushVal a with
    | .fin _ q => ∀ t : Int, rnd q t → if InRange signed w t then Q (BitVec.ofInt w t) else ∀ r, Q r
    | _ => ∀ r, Q r
abbrev toInt (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) := toIntBy .dyn signed w a
abbrev toIntTrunc (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) := toIntBy .trunc signed w a

def toIntOpt (lo hi : Int) (a : Bits f) : WP (Option Int) :=
  fun Q => Q <| match flushVal a with
    | .fin _ q => let t := ratTrunc q; if lo ≤ t ∧ t ≤ hi then some t else none
    | _ => none

def compare (a b : Bits f) : WP (Option Ordering) := fun Q => Q ((flushVal a).cmp (flushVal b))
def cmpPred (p : CmpPred) (a b : Bits f) : WP Bool := fun Q => compare a b fun c => Q (p.holds c)

def daz2 (op : Bits f → Bits f → WP (Bits f)) (a b : Bits f) : WP (Bits f) :=
  op (a.flush true) (b.flush true)

def minMax (max : Bool) (key : Bits f → Bits f) : Bits f → Bits f → WP (Bits f) :=
  daz2 (minMaxCore (fun a b Q => Q (a.val.cmp b.val)) max key)

def minMaxNum (max : Bool) (key : Bits f → Bits f) : Bits f → Bits f → WP (Bits f) :=
  daz2 (minMaxNumCore (fun a b Q => Q (a.val.cmp b.val)) max key)

def minMaxSSE (max : Bool) : Bits f → Bits f → WP (Bits f) :=
  daz2 (minMaxSSECore compare max)

end Ops

end NondetFlushFloat

end
