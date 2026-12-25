/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetFloatCore

/-!
# NondetExactFloat: Direct Bit-Level Exact Finite IEEE 754 Operations (`DAZ = FTZ = 0`)

Zero-external-dependency specification of exact **finite** IEEE 754 operations (zero,
subnormals, and normals; `DAZ = FTZ = FZ = FZ16 = FIZ = 0`) directly on `Bits f`, returning a
deterministic-up-to-`±0` weakest precondition `WP`:
- **Pinned value ops (`ofRat`, `ofInt`, `add`..`convert`, `min`/`max`):** when inputs are finite
  (`a.toRat? = some qa`) and the exact result is representable, `pin` requires `Q r` for every
  bit encoding `r` of that value (unique for `q ≠ 0`, `{+0, -0}` for `q = 0`); otherwise `False`.
- **Comparisons (`compare`, `cmpPred`):** succeed deterministically on finite inputs (`Q (some ...)`
  / `Q (p.holds ...)`), otherwise `False`.
- **Integer conversions:** `toInt` requires an exact integral finite input in range; `toIntTrunc`
  truncates any finite input whose truncated integer is in range; `toIntOpt` succeeds on every
  finite input (returning `none` when out of `[lo, hi]`), and `False` on `NaN`/`±∞`.
- **Bit-exact sign ops (`neg`, `abs`, `copysign`):** total IEEE 754 §5.5.1 sign manipulations
  preserving exact bits even on `NaN`, `±∞`, and subnormals.
- Applying `havoc` replaces any `False` failure with `∀ r, Q r`.

Out of scope: `DAZ`/`FTZ`/`FZ`/`FZ16`/`FIZ` flushing, `FPCR.AH = 1`, `FPCR.AHP = 1`, x87 with
`PC < target` (or unspilled intermediates), Lean core `-(NaN)` canonicalization, `vcvtneps2bf16`.
For the normal-or-zero (flush-oblivious) twin, see `NondetExactNormalFloat`.
-/

@[expose] public section

namespace NondetExactFloat

open NondetFloatCore

/-- Deterministic-up-to-`±0` exact finite pin: succeeds iff `Representable f q`, requiring `Q r`
for every finite encoding `r` of `q` (unique for `q ≠ 0`, `{+0, -0}` for `q = 0`). -/
def pin (f : Format) (q : Rat) : WP (Bits f) :=
  fun Q => Representable f q ∧ ∀ r : Bits f, r.toRat? = some q → Q r

section Ops
variable {f : Format}

def ofRat (q : Rat) : WP (Bits f) := pin f q
abbrev ofInt (n : Int) : WP (Bits f) := ofRat (f := f) n

def lift2 (op : Rat → Rat → Rat) (a b : Bits f) : WP (Bits f) :=
  fun Q => ∃ qa qb, a.toRat? = some qa ∧ b.toRat? = some qb ∧ pin f (op qa qb) Q

def add (a b : Bits f) : WP (Bits f) := lift2 (· + ·) a b
abbrev sub (a b : Bits f) : WP (Bits f) := add a b.neg
def mul (a b : Bits f) : WP (Bits f) := lift2 (· * ·) a b
abbrev nmul (a b : Bits f) : WP (Bits f) := mul a.neg b

def div (a b : Bits f) : WP (Bits f) :=
  fun Q => ∃ qa qb, a.toRat? = some qa ∧ b.toRat? = some qb ∧ qb ≠ 0 ∧ pin f (qa / qb) Q

def fma (x y z : Bits f) : WP (Bits f) :=
  fun Q => ∃ qx qy qz,
    x.toRat? = some qx ∧ y.toRat? = some qy ∧ z.toRat? = some qz ∧ pin f (qx * qy + qz) Q

def sqrt (a : Bits f) : WP (Bits f) :=
  fun Q => ∃ qa r, a.toRat? = some qa ∧ 0 ≤ r ∧ r * r = qa ∧ pin f r Q

def convert {src dst : Format} (a : Bits src) : WP (Bits dst) :=
  fun Q => ∃ qa, a.toRat? = some qa ∧ pin dst qa Q

abbrev neg (a : Bits f) : WP (Bits f) := NondetFloatCore.neg a
abbrev abs (a : Bits f) : WP (Bits f) := NondetFloatCore.abs a
abbrev copysign (x y : Bits f) : WP (Bits f) := NondetFloatCore.copysign x y

def min (a b : Bits f) : WP (Bits f) := lift2 (fun x y => if x ≤ y then x else y) a b
def max (a b : Bits f) : WP (Bits f) := lift2 (fun x y => if x ≤ y then y else x) a b

def compare (a b : Bits f) : WP (Option Ordering) :=
  fun Q => ∃ qa qb, a.toRat? = some qa ∧ b.toRat? = some qb ∧
    Q (some (if qa < qb then .lt else if qb < qa then .gt else .eq))

def cmpPred (p : CmpPred) (a b : Bits f) : WP Bool :=
  fun Q => compare a b fun c => Q (p.holds c)

def toInt (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) :=
  fun Q => ∃ t : Int, a.toRat? = some (t : Rat) ∧ InRange signed w t ∧ Q (BitVec.ofInt w t)

def toIntTrunc (signed : Bool) (w : Nat) (a : Bits f) : WP (BitVec w) :=
  fun Q => ∃ qa, a.toRat? = some qa ∧
    let t := ratTrunc qa; InRange signed w t ∧ Q (BitVec.ofInt w t)

def toIntOpt (lo hi : Int) (a : Bits f) : WP (Option Int) :=
  fun Q => ∃ qa, a.toRat? = some qa ∧
    let t := ratTrunc qa; Q (if lo ≤ t ∧ t ≤ hi then some t else none)

end Ops

end NondetExactFloat

end
