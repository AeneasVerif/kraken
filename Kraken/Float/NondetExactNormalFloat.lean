/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetFloatCore

/-!
# NondetExactNormalFloat: Direct Bit-Level Exact Normal-or-Zero Operations (Flush-Oblivious)

Zero-external-dependency specification of exact **normal-or-zero** floating-point operations
(unconditionally immune to `DAZ`/`FTZ`/`FZ`/`FZ16`/`FIZ` subnormal flushing) directly on
`Bits f`, returning a deterministic-up-to-`±0` weakest precondition `WP`:
- **Pinned value ops (`ofRat`, `ofInt`, `add`..`convert`, `min`/`max`):** when inputs are
  normal-or-zero (`a.toNormalRat? = some qa`) and the exact result is normal-or-zero representable
  (`NormalRep f q`), `pin` requires `Q r` for every normal-or-zero encoding `r` of that value
  (unique for `q ≠ 0`, `{+0, -0}` for `q = 0`); otherwise `False`. Uses zero subnormal mantissa
  arithmetic.
- **Comparisons (`compare`, `cmpPred`):** succeed deterministically on normal-or-zero inputs,
  otherwise `False`.
- **Integer conversions:** `toInt` requires an exact integral normal-or-zero input in range;
  `toIntTrunc` truncates any normal-or-zero input whose truncated integer is in range; `toIntOpt`
  succeeds on every normal-or-zero input (returning `none` when out of `[lo, hi]`), and `False`
  on subnormals/`NaN`/`±∞`.
- **Bit-exact sign ops (`neg`, `abs`, `copysign`):** total IEEE 754 §5.5.1 sign manipulations
  preserving exact bits even on `NaN`, `±∞`, and subnormals.
- Applying `havoc` replaces any `False` failure with `∀ r, Q r`.

Out of scope: `FPCR.AH = 1` (FEAT_AFP), `FPCR.AHP = 1`, x87 with `PC < target` (or unspilled
intermediates), Lean core `-(NaN)` canonicalization. For the full-finite (`DAZ = FTZ = 0`) twin,
see `NondetExactFloat`.
-/

@[expose] public section

namespace NondetExactNormalFloat

open NondetFloatCore

/-- Deterministic-up-to-`±0` exact normal-or-zero pin: succeeds iff `NormalRep f q`, requiring
`Q r` for every normal-or-zero encoding `r` of `q` (unique for `q ≠ 0`, `{+0, -0}` for `q = 0`). -/
def pin (f : Format) (q : Rat) : WP (Bits f) :=
  fun Q => NormalRep f q ∧ ∀ r : Bits f, r.toNormalRat? = some q → Q r

section Ops
variable {f : Format}

def ofRat (q : Rat) : WP (Bits f) := pin f q
abbrev ofInt (n : Int) : WP (Bits f) := ofRat (f := f) n

def lift2 (op : Rat → Rat → Rat) (a b : Bits f) : WP (Bits f) :=
  fun Q => ∃ qa qb, a.toNormalRat? = some qa ∧ b.toNormalRat? = some qb ∧ pin f (op qa qb) Q

def add (a b : Bits f) : WP (Bits f) := lift2 (· + ·) a b
abbrev sub (a b : Bits f) : WP (Bits f) := add a b.neg
def mul (a b : Bits f) : WP (Bits f) := lift2 (· * ·) a b
abbrev nmul (a b : Bits f) : WP (Bits f) := mul a.neg b

def div (a b : Bits f) : WP (Bits f) :=
  fun Q => ∃ qa qb, a.toNormalRat? = some qa ∧ b.toNormalRat? = some qb ∧ qb ≠ 0 ∧ pin f (qa / qb) Q

def fma (x y z : Bits f) : WP (Bits f) :=
  fun Q => ∃ qx qy qz,
    x.toNormalRat? = some qx ∧ y.toNormalRat? = some qy ∧ z.toNormalRat? = some qz ∧
    pin f (qx * qy + qz) Q

def sqrt (a : Bits f) : WP (Bits f) :=
  fun Q => ∃ qa r, a.toNormalRat? = some qa ∧ 0 ≤ r ∧ r * r = qa ∧ pin f r Q

def convert {src dst : Format} (a : Bits src) : WP (Bits dst) :=
  fun Q => ∃ qa, a.toNormalRat? = some qa ∧ pin dst qa Q

abbrev neg (a : Bits f) : WP (Bits f) := NondetFloatCore.neg a
abbrev abs (a : Bits f) : WP (Bits f) := NondetFloatCore.abs a
abbrev copysign (x y : Bits f) : WP (Bits f) := NondetFloatCore.copysign x y

def min (a b : Bits f) : WP (Bits f) := lift2 (fun x y => if x ≤ y then x else y) a b
def max (a b : Bits f) : WP (Bits f) := lift2 (fun x y => if x ≤ y then y else x) a b

def compare (a b : Bits f) : WP (Option Ordering) :=
  fun Q => ∃ qa qb, a.toNormalRat? = some qa ∧ b.toNormalRat? = some qb ∧
    Q (some (if qa < qb then .lt else if qb < qa then .gt else .eq))

def cmpPred (p : CmpPred) (a b : Bits f) : WP Bool :=
  fun Q => compare a b fun c => Q (p.holds c)

def toInt (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) :=
  fun Q => ∃ t : Int, a.toNormalRat? = some (t : Rat) ∧ InRange signed w t ∧ Q (BitVec.ofInt w t)

def toIntTrunc (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) :=
  fun Q => ∃ qa, a.toNormalRat? = some qa ∧
    let t := ratTrunc qa; InRange signed w t ∧ Q (BitVec.ofInt w t)

def toIntOpt (lo hi : Int) (a : Bits f) : WP (Option Int) :=
  fun Q => ∃ qa, a.toNormalRat? = some qa ∧
    let t := ratTrunc qa; Q (if lo ≤ t ∧ t ≤ hi then some t else none)

end Ops

end NondetExactNormalFloat

end
