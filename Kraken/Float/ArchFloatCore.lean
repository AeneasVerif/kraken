/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetFloatCore

/-!
# ArchFloatCore: Declarative Relational Rounding & NaN Primitives for Concrete ISA Specs

Zero-external-dependency (`Init` + `NondetFloatCore` only) declarative `Prop`/`WP` primitives
shared across the six concrete architecture models (`X64ParamFloat`, `X64DefaultFloat`,
`AArch64ParamFloat`, `AArch64DefaultFloat`, `RV64GCParamFloat`, `RV64GCDefaultFloat`):
- **All 6 IEEE 754 / hardware rounding modes** (`Mode`: `rne`, `rna`, `rup`, `rdn`, `rtz`, `rto`)
  specified purely relationally over `Rat` (`RoundsMode`, `SqrtRoundsMode`, `IntRoundMode`),
  with zero constructive binade-shifting or `Nat.sqrt` algorithms.
- **Exact tininess predicates** (`isTinyBefore`, `isTinyAfter`, `isSqrtTinyBefore`,
  `isSqrtTinyAfter`) matching both tininess-before-rounding (AArch64 `FZ`/`FZ16`) and
  tininess-after-rounding (x86-64 `FTZ`) across all 6 modes and every IEEE `Format`.
- **Exact bit-level NaN primitives** (`Bits.quiet`, `Bits.defaultNaN`, `Bits.convertNaN`) and
  uniform `realizeMode` / `toIntCore` building blocks.
-/

@[expose] public section

namespace ArchFloatCore

open NondetFloatCore

/-- Hardware / IEEE 754 rounding mode (`rne` = ties-to-even, `rna` = ties-away / RISC-V `RMM`,
`rup` = toward `+∞`, `rdn` = toward `-∞`, `rtz` = toward `0`, `rto` = round-to-odd). -/
inductive Mode where
  | rne | rna | rup | rdn | rtz | rto
  deriving DecidableEq, Inhabited, Repr

/-- Half an ULP at `maxFinite f`: `2^(emax f - m - 1)`. Nearest modes overflow iff
`|q| ≥ maxFinite f + halfMaxUlp f`. -/
def halfMaxUlp (f : Format) : Rat :=
  (2 : Rat) ^ (emax f - (f.mantissaBitsWithoutImplicit : Int) - 1)

/-- Exact midpoint `2^emin - 2^(minExponent - 2)` between `afterTinyBound f` and `minNormal f`. -/
def halfTinyBound (f : Format) : Rat :=
  minNormal f - (2 : Rat) ^ (f.minExponent - 2)

/-- Tininess before rounding: `0 < |q| < minNormal f`. -/
def isTinyBefore (f : Format) (q : Rat) : Bool :=
  decide (0 < q.abs ∧ q.abs < minNormal f)

/-- Tininess after rounding (unbounded exponent): exact across all 6 modes and every `Format`. -/
def isTinyAfter (f : Format) (rm : Mode) (q : Rat) : Bool :=
  decide (0 < q.abs) && match rm with
    | .rne | .rna => decide (q.abs < halfTinyBound f)
    | .rup => if 0 < q then decide (q.abs ≤ afterTinyBound f) else decide (q.abs < minNormal f)
    | .rdn => if q < 0 then decide (q.abs ≤ afterTinyBound f) else decide (q.abs < minNormal f)
    | .rtz | .rto => decide (q.abs < minNormal f)

/-- Square-root tininess before rounding: `0 < x < minNormal(f)^2`. -/
def isSqrtTinyBefore (f : Format) (x : Rat) : Bool :=
  decide (0 < x ∧ x < minNormal f * minNormal f)

/-- Square-root tininess after rounding (unbounded exponent): exact across all 6 modes. -/
def isSqrtTinyAfter (f : Format) (rm : Mode) (x : Rat) : Bool :=
  decide (0 < x) && match rm with
    | .rne | .rna => decide (x < halfTinyBound f * halfTinyBound f)
    | .rup => decide (x ≤ afterTinyBound f * afterTinyBound f)
    | .rdn | .rtz | .rto => decide (x < minNormal f * minNormal f)

/-- Exact zero-sign rule for mode `rm`: preserves `some s`, resolves cancellation/opposite-sign
`none` to `-0` iff `rm = .rdn`. -/
def zeroSign (rm : Mode) (zs : Option Bool) : Bool :=
  zs.getD (rm == .rdn)

/-- Exact sign condition for finite or infinite result `r` in mode `rm`. -/
def SignExact (rm : Mode) (q : Rat) (zs : Option Bool) (s : Bool) : Prop :=
  s = if q < 0 then true else if 0 < q then false else zeroSign rm zs

/-- True when `q` overflows to `±∞` (rather than clamping to `±maxFinite`) in mode `rm`.
Both `rtz` and `rto` clamp to `±maxFinite` (never overflow to `±∞`, matching IEEE 754 /
`IEEEFloat.overflowValue .odd`). -/
def OverflowsToInf (f : Format) (rm : Mode) (q : Rat) : Prop :=
  match rm with
  | .rne | .rna => maxFinite f + halfMaxUlp f ≤ q.abs
  | .rup => maxFinite f < q
  | .rdn => q < -maxFinite f
  | .rtz | .rto => False

/-- Declarative rounding of a rational `q` to a finite bit-pattern `r` in mode `rm` (no FTZ). -/
def RoundsMode (f : Format) (rm : Mode) (q : Rat) (zs : Option Bool) (r : Bits f) : Prop :=
  match r.val with
  | .nan => False
  | .inf s => SignExact rm q zs s ∧ OverflowsToInf f rm q
  | .fin s rv =>
      SignExact rm q zs s ∧ ¬ OverflowsToInf f rm q ∧
      match rm with
      | .rne => ∀ y : Bits f, ∀ yv : Rat, y.toRat? = some yv →
          (rv - q).abs ≤ (yv - q).abs ∧
          ((rv - q).abs = (yv - q).abs → rv ≠ yv → r.mant.toNat % 2 = 0)
      | .rna => ∀ y : Bits f, ∀ yv : Rat, y.toRat? = some yv →
          (rv - q).abs ≤ (yv - q).abs ∧
          ((rv - q).abs = (yv - q).abs → rv ≠ yv → yv.abs ≤ rv.abs)
      | .rup => q ≤ rv ∧
          ∀ y : Rat, Representable f y → q ≤ y → rv ≤ y
      | .rdn => rv ≤ q ∧
          ∀ y : Rat, Representable f y → y ≤ q → y ≤ rv
      | .rtz => rv.abs ≤ q.abs ∧
          ∀ y : Rat, Representable f y → y.abs ≤ q.abs → y.abs ≤ rv.abs
      | .rto => BracketsOn (Representable f) (· ≤ q) (q ≤ ·) rv ∧
          (¬ Representable f q → r.mant.toNat % 2 = 1)

/-- Declarative rounding of `√x` (`0 < x ≤ (maxFinite f)^2`) to a finite non-negative
bit-pattern `r` in mode `rm` (purely in `Rat`, no `Real.sqrt`, no FTZ). -/
def SqrtRoundsMode (f : Format) (rm : Mode) (x : Rat) (r : Bits f) : Prop :=
  match r.val with
  | .fin false rv =>
      0 ≤ rv ∧
      match rm with
      | .rne => ∀ y : Bits f, ∀ yv : Rat, y.toRat? = some yv → 0 ≤ yv →
          (yv < rv → (rv + yv) * (rv + yv) ≤ 4 * x ∧
            ((rv + yv) * (rv + yv) = 4 * x → r.mant.toNat % 2 = 0)) ∧
          (rv < yv → 4 * x ≤ (rv + yv) * (rv + yv) ∧
            ((rv + yv) * (rv + yv) = 4 * x → r.mant.toNat % 2 = 0))
      | .rna => ∀ y : Bits f, ∀ yv : Rat, y.toRat? = some yv → 0 ≤ yv →
          (yv < rv → (rv + yv) * (rv + yv) ≤ 4 * x) ∧
          (rv < yv → 4 * x ≤ (rv + yv) * (rv + yv) ∧ (rv + yv) * (rv + yv) ≠ 4 * x)
      | .rup => x ≤ rv * rv ∧
          ∀ y : Rat, Representable f y → 0 ≤ y → x ≤ y * y → rv ≤ y
      | .rdn | .rtz => rv * rv ≤ x ∧
          ∀ y : Rat, Representable f y → 0 ≤ y → y * y ≤ x → y ≤ rv
      | .rto => BracketsOn (Representable f)
            (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y => 0 ≤ y ∧ x ≤ y * y) rv ∧
          (rv * rv ≠ x → r.mant.toNat % 2 = 1)
  | _ => False

/-- Rounding `q` in mode `rm` with optional output flushing (`flushOut`, `tininessBefore`). -/
def RoundsWithFlush (f : Format) (rm : Mode) (flushOut tininessBefore : Bool)
    (q : Rat) (zs : Option Bool) (r : Bits f) : Prop :=
  if flushOut && (if tininessBefore then isTinyBefore f q else isTinyAfter f rm q) then
    r = Bits.zero f (decide (q < 0))
  else
    RoundsMode f rm q zs r

/-- Square-root rounding of `x > 0` in mode `rm` with optional output flushing. -/
def SqrtRoundsWithFlush (f : Format) (rm : Mode) (flushOut tininessBefore : Bool)
    (x : Rat) (r : Bits f) : Prop :=
  if flushOut && (if tininessBefore then isSqrtTinyBefore f x else isSqrtTinyAfter f rm x) then
    r = Bits.zero f false
  else
    SqrtRoundsMode f rm x r

/-- Exact integer rounding predicate in mode `rm` (pure `Rat` / `Int`). -/
def IntRoundMode (rm : Mode) (q : Rat) (t : Int) : Prop :=
  match rm with
  | .rne => (t : Rat) - q |> Rat.abs |> fun d =>
      (∀ k : Int, d ≤ ((k : Rat) - q).abs) ∧
      (∀ k : Int, ((k : Rat) - q).abs = d → k ≠ t → t % 2 = 0)
  | .rna => (t : Rat) - q |> Rat.abs |> fun d =>
      (∀ k : Int, d ≤ ((k : Rat) - q).abs) ∧
      (∀ k : Int, ((k : Rat) - q).abs = d → k ≠ t → k.natAbs ≤ t.natAbs)
  | .rup => t = q.ceil
  | .rdn => t = q.floor
  | .rtz => t = ratTrunc q
  | .rto => (t = q.floor ∨ t = q.ceil) ∧ ((t : Rat) ≠ q → t % 2 ≠ 0)

/-! ## Bit-Level NaN Primitives -/

namespace Bits

/-- Quiet bit mask `1 << (m - 1)` in the mantissa field (bit `m - 1` of the packed word). -/
def quietMask (f : Format) : BitVec f.numBits :=
  (1#f.numBits) <<< (f.mantissaBitsWithoutImplicit - 1)

/-- Quiet a NaN by setting the quiet bit, preserving sign and payload. -/
def quiet {f : Format} (a : Bits f) : Bits f :=
  ⟨a.raw ||| quietMask f⟩

/-- Canonical quiet NaN of sign `s` (sign `s`, all-ones exponent, quiet bit set, payload `0`). -/
def defaultNaN (f : Format) (s : Bool) : Bits f :=
  ⟨(Bits.inf f s).raw ||| quietMask f⟩

/-- Format-converting NaN payload transfer (x86 `cvtss2sd`/`cvtsd2ss` & AArch64 `FPConvertNaN`):
preserves sign, shifts fraction to destination width, sets quiet bit. -/
def convertNaN (src dst : Format) (a : Bits src) : Bits dst :=
  let m := a.mant.toNat
  let m' :=
    if src.mantissaBitsWithoutImplicit ≤ dst.mantissaBitsWithoutImplicit then
      m * 2 ^ (dst.mantissaBitsWithoutImplicit - src.mantissaBitsWithoutImplicit)
    else
      m / 2 ^ (src.mantissaBitsWithoutImplicit - dst.mantissaBitsWithoutImplicit)
  let qbit := 2 ^ (dst.mantissaBitsWithoutImplicit - 1)
  let raw := (Bits.inf dst a.sign).raw ||| BitVec.ofNat dst.numBits (m' ||| qbit)
  ⟨raw⟩

end Bits

/-! ## Shared Realization & Integer-Conversion Building Blocks -/

/-- Realize an `Ideal` under rounding mode `rm`, output flushing, and deterministic default NaN. -/
def realizeMode (f : Format) (rm : Mode) (flushOut tininessBefore : Bool) (defNaN : Bits f) :
    Ideal → WP (Bits f)
  | .nan, Q => Q defNaN
  | .inf s, Q => Q (Bits.inf f s)
  | .fin q zs, Q => ∀ r, RoundsWithFlush f rm flushOut tininessBefore q zs r → Q r
  | .sqrt x, Q => ∀ r, SqrtRoundsWithFlush f rm flushOut tininessBefore x r → Q r

/-- Exact float-to-integer conversion in mode `rm` with architecture-specific out-of-range/NaN
result `onInvalid` (already unpacked / flushed input `a`). -/
def toIntCore {f : Format} (rm : Mode) (signed : Bool) (w : Nat)
    (onInvalid : Bits f → BitVec w) (a : Bits f) : WP (BitVec w) :=
  fun Q => match a.val with
    | .fin _ q => ∀ t : Int, IntRoundMode rm q t →
        Q (if InRange signed w t then BitVec.ofInt w t else onInvalid a)
    | _ => Q (onInvalid a)

end ArchFloatCore

end
