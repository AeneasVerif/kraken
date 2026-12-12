/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.Flint.Ref.Real

/-!
# FrameCalc Heap Predicates & WP Specs for FLINT / Arb `mag` (`Flint/Spec/Mag.lean`)

Arch-free, exit-insensitive (`Spec.XFree`) separation-logic heap predicates and aliasing-safe
function contracts for all `30` functions in `Flint/Src/Mag.lean`:
* `MagWord.Wf`, `MagWord.val : BitVec 64 → BitVec 64 → Option Rat` (`none` denotes `+∞`,
  `some q` denotes exact dyadic rational `man * 2^(exp - 30) ≥ 0`)
* `MagAt p v` & `MagSlot p` matching `mag_t { ulong man@0; slong exp@8 }` (`16` B)
* Aliasing-safe upward/downward rounding contracts (`magLe`) for `mag_zero`..`mag_geom_series`
* Canonical `flintMagSpecs` and `flintMagEnv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. `mag_t` Value Model & Heap Predicates (`flint_arb_types.h`) -/

/-- `MAG_LIMB_MIN = 2^29`. -/
def magLimbMin : Nat := 0x20000000

/-- `MAG_LIMB_TOP = 2^30`. -/
def magLimbTop : Nat := 0x40000000

/-- `MAG_INF_MAN = 0xFFFFFFFF`. -/
def magInfMan : BitVec 64 := 0xFFFFFFFF#64

/-- `MAG_EXP_BOUND = 2^58`. -/
def magExpBound : Int := 0x0400000000000000

/-- Structural invariant on a 16-byte `mag_t` word pair `(man, exp)`:
either `0 = (0, 0)`, `+inf = (MAG_INF_MAN, 0)`, or normalized finite
`man ∈ [2^29, 2^30)` with `exp ∈ [-2^58, 2^58]`. -/
def MagWord.Wf (man exp : BitVec 64) : Prop :=
  (man = 0#64 ∧ exp = 0#64) ∨
  (man = magInfMan ∧ exp = 0#64) ∨
  (magLimbMin ≤ man.toNat ∧ man.toNat < magLimbTop ∧
    -magExpBound ≤ exp.toInt ∧ exp.toInt ≤ magExpBound)

/-- Exact mathematical value of a `mag_t` in `[0, +∞]` (`none` = `+∞`). -/
def MagWord.val (man exp : BitVec 64) : Option Rat :=
  if man = magInfMan then none
  else if man = 0#64 then some 0
  else some (dyadicVal (man.toNat : Int) (exp.toInt - 30))

/-- Extended non-negative ordering `a ≤ b` on `[0, +∞]`. -/
def magLe : Option Rat → Option Rat → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => a ≤ b

/-- Exact extended addition on `[0, +∞]`. -/
def magAddOpt : Option Rat → Option Rat → Option Rat
  | some a, some b => some (a + b)
  | _, _ => none

/-- Exact extended truncated subtraction `max(a - b, 0)` on `[0, +∞]` (`+∞ - +∞ = 0`). -/
def magSubLowerOpt : Option Rat → Option Rat → Option Rat
  | _, none => some 0
  | none, some _ => none
  | some a, some b => some (max 0 (a - b))

/-- Exact extended multiplication on `[0, +∞]` (`0 * +∞ = 0`). -/
def magMulOpt : Option Rat → Option Rat → Option Rat
  | some a, some b => some (a * b)
  | some a, none => if a = 0 then some 0 else none
  | none, some b => if b = 0 then some 0 else none
  | none, none => none

/-- Exact extended division on `[0, +∞]` (`x / 0 = +∞`, `+∞ / y = +∞`, `finite / +∞ = 0`). -/
def magDivOpt : Option Rat → Option Rat → Option Rat
  | none, _ => none
  | some a, some b => if b = 0 then none else some (a / b)
  | some _, none => some 0

/-- Exact extended power `x^e` on `[0, +∞]` (`x^0 = 1`). -/
def magPowOpt (x : Option Rat) (e : Nat) : Option Rat :=
  if e = 0 then some 1
  else match x with
    | none => none
    | some a => some (a ^ e)

/-- Exact extended scaling `x * 2^e` on `[0, +∞]`. -/
def magMul2ExpOpt (x : Option Rat) (e : Int) : Option Rat :=
  match x with
  | none => none
  | some a =>
    if a = 0 then some 0
    else some (a * dyadicVal 1 e)

/-- Exact extended geometric tail `x^n / (1 - x)` for `x < 1`, else `+∞` (and `0^0 = 1`). -/
def magGeomOpt (x : Option Rat) (n : Nat) : Option Rat :=
  match x with
  | none => none
  | some a =>
    if a = 0 then some (if n = 0 then 1 else 0)
    else if a < 1 then some (a ^ n / (1 - a))
    else none

/-- Extended square-root upper-bound predicate `√x ≤ z` (equivalently `x ≤ z^2`). -/
def magSqrtUpper (x z : Option Rat) : Prop :=
  match x, z with
  | _, none => True
  | none, some _ => False
  | some a, some b => a ≤ b * b

/-- Total 3-way comparison on `[0, +∞]` returning `-1`, `0`, or `1`. -/
def magCmpVal : Option Rat → Option Rat → Int
  | none, none => 0
  | none, some _ => 1
  | some _, none => -1
  | some a, some b => if a < b then -1 else if b < a then 1 else 0

/-- 16-byte `mag_t { man@0, exp@8 }` at `p` denoting well-formed `v : Option Rat`. -/
def MagAt (p : BitVec 64) (v : Option Rat) : Mem 64 → Prop :=
  fun m => ∃ man exp : BitVec 64,
    MagWord.Wf man exp ∧
    MagWord.val man exp = v ∧
    (cell64 p man ⋆ cell64 (p + 8#64) exp) m

/-- Writable 16-byte `mag_t` output slot at `p`. -/
def MagSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ w0 w1 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1) m

/-! ## 2. Constructors, Predicates, & Normalization Specs (`mag_*`) -/

/-- `mag_zero(x)`: sets `*x = 0`. -/
def magZeroSpec : Spec [i64] [] := fun (x, ()) m Q _ =>
  ∃ R : Mem 64 → Prop, (MagSlot x ⋆ R) m ∧
    ∀ m', (MagAt x (some 0) ⋆ R) m' → Q () m'

/-- `mag_one(x)`: sets `*x = 1`. -/
def magOneSpec : Spec [i64] [] := fun (x, ()) m Q _ =>
  ∃ R : Mem 64 → Prop, (MagSlot x ⋆ R) m ∧
    ∀ m', (MagAt x (some 1) ⋆ R) m' → Q () m'

/-- `mag_inf(x)`: sets `*x = +∞`. -/
def magInfSpec : Spec [i64] [] := fun (x, ()) m Q _ =>
  ∃ R : Mem 64 → Prop, (MagSlot x ⋆ R) m ∧
    ∀ m', (MagAt x none ⋆ R) m' → Q () m'

/-- `mag_is_zero(x) -> {0, 1}`: returns `1` iff `*x == 0`. -/
def magIsZeroSpec : Spec [i64] [i64] := fun (x, ()) m Q _ =>
  ∃ (v : Option Rat) (R : Mem 64 → Prop), (MagAt x v ⋆ R) m ∧
    Q ((if v = some 0 then 1#64 else 0#64), ()) m

/-- `mag_is_inf(x) -> {0, 1}`: returns `1` iff `*x == +∞`. -/
def magIsInfSpec : Spec [i64] [i64] := fun (x, ()) m Q _ =>
  ∃ (v : Option Rat) (R : Mem 64 → Prop), (MagAt x v ⋆ R) m ∧
    Q ((if v = none then 1#64 else 0#64), ()) m

/-- `mag_is_finite(x) -> {0, 1}`: returns `1` iff `*x < +∞`. -/
def magIsFiniteSpec : Spec [i64] [i64] := fun (x, ()) m Q _ =>
  ∃ (v : Option Rat) (R : Mem 64 → Prop), (MagAt x v ⋆ R) m ∧
    Q ((if v ≠ none then 1#64 else 0#64), ()) m

/-- `mag_set(res, x)`: aliasing-safe copy `*res = *x`. -/
def magSetSpec : Spec [i64, i64] [] := fun (res, x, ()) m Q _ =>
  ∃ (xm xe : BitVec 64) (R : Mem 64 → Prop),
    loadVal m i64 x = some xm ∧ loadVal m i64 (x + 8#64) = some xe ∧
    MagWord.Wf xm xe ∧
    (MagSlot res ⋆ R) m ∧
    ∀ m', (MagAt res (MagWord.val xm xe) ⋆ R) m' → Q () m'

/-- `mag_norm_u64_up(res, x, exp_shift)`: upward-rounded `*res >= x * 2^exp_shift`. -/
def magNormU64UpSpec : Spec [i64, i64, i64] [] := fun (res, x, esh, ()) m Q _ =>
  ∃ R : Mem 64 → Prop,
    -(2 ^ 60 : Int) ≤ esh.toInt ∧ esh.toInt ≤ (2 ^ 60 : Int) ∧
    (MagSlot res ⋆ R) m ∧
    ∀ (v : Option Rat) (m' : Mem 64),
      magLe (some (dyadicVal (x.toNat : Int) esh.toInt)) v →
      (x = 0#64 → v = some 0) →
      (MagAt res v ⋆ R) m' → Q () m'

/-- `mag_norm_u64_down(res, x, exp_shift)`: downward-rounded `*res <= x * 2^exp_shift`. -/
def magNormU64DownSpec : Spec [i64, i64, i64] [] := fun (res, x, esh, ()) m Q _ =>
  ∃ R : Mem 64 → Prop,
    -(2 ^ 60 : Int) ≤ esh.toInt ∧ esh.toInt ≤ (2 ^ 60 : Int) ∧
    (MagSlot res ⋆ R) m ∧
    ∀ (v : Option Rat) (m' : Mem 64),
      magLe v (some (dyadicVal (x.toNat : Int) esh.toInt)) →
      (MagAt res v ⋆ R) m' → Q () m'

/-- `mag_set_ui(res, x)`: upward-rounded `*res >= x`. -/
def magSetUiSpec : Spec [i64, i64] [] := fun (res, x, ()) m Q _ =>
  ∃ R : Mem 64 → Prop, (MagSlot res ⋆ R) m ∧
    ∀ (v : Option Rat) (m' : Mem 64),
      magLe (some (x.toNat : Rat)) v →
      (x = 0#64 → v = some 0) →
      (MagAt res v ⋆ R) m' → Q () m'

/-- `mag_set_ui_2exp_si(res, x, e)`: upward-rounded `*res >= x * 2^e`. -/
def magSetUi2ExpSiSpec : Spec [i64, i64, i64] [] := fun (res, x, e, ()) m Q _ =>
  ∃ R : Mem 64 → Prop, (MagSlot res ⋆ R) m ∧
    ∀ (v : Option Rat) (m' : Mem 64),
      magLe (some (dyadicVal (x.toNat : Int) e.toInt)) v →
      (x = 0#64 → v = some 0) →
      (MagAt res v ⋆ R) m' → Q () m'

/-- `mag_set_ui_lower(res, x)`: downward-rounded `*res <= x`. -/
def magSetUiLowerSpec : Spec [i64, i64] [] := fun (res, x, ()) m Q _ =>
  ∃ R : Mem 64 → Prop, (MagSlot res ⋆ R) m ∧
    ∀ (v : Option Rat) (m' : Mem 64),
      magLe v (some (x.toNat : Rat)) →
      (MagAt res v ⋆ R) m' → Q () m'

/-! ## 3. Ordering & Arithmetic Specs (`mag_cmp`..`mag_geom_series`) -/

/-- `mag_cmp(x, y) -> {-1, 0, 1}`: exact total order on `[0, +∞]` (aliasing-safe). -/
def magCmpSpec : Spec [i64, i64] [i64] := fun (x, y, ()) m Q _ =>
  ∃ (xm xe ym ye : BitVec 64),
    loadVal m i64 x = some xm ∧ loadVal m i64 (x + 8#64) = some xe ∧
    loadVal m i64 y = some ym ∧ loadVal m i64 (y + 8#64) = some ye ∧
    MagWord.Wf xm xe ∧ MagWord.Wf ym ye ∧
    Q (BitVec.ofInt 64 (magCmpVal (MagWord.val xm xe) (MagWord.val ym ye)), ()) m

/-- `mag_max(z, x, y)`: exact maximum `*z = max(*x, *y)` (aliasing-safe). -/
def magMaxSpec : Spec [i64, i64, i64] [] := fun (z, x, y, ()) m Q _ =>
  ∃ (xm xe ym ye : BitVec 64) (R : Mem 64 → Prop),
    loadVal m i64 x = some xm ∧ loadVal m i64 (x + 8#64) = some xe ∧
    loadVal m i64 y = some ym ∧ loadVal m i64 (y + 8#64) = some ye ∧
    MagWord.Wf xm xe ∧ MagWord.Wf ym ye ∧
    (MagSlot z ⋆ R) m ∧
    ∀ (vz : Option Rat) (m' : Mem 64),
      magLe (MagWord.val xm xe) vz → magLe (MagWord.val ym ye) vz →
      (vz = MagWord.val xm xe ∨ vz = MagWord.val ym ye) →
      (MagAt z vz ⋆ R) m' → Q () m'

/-- `mag_min(z, x, y)`: exact minimum `*z = min(*x, *y)` (aliasing-safe). -/
def magMinSpec : Spec [i64, i64, i64] [] := fun (z, x, y, ()) m Q _ =>
  ∃ (xm xe ym ye : BitVec 64) (R : Mem 64 → Prop),
    loadVal m i64 x = some xm ∧ loadVal m i64 (x + 8#64) = some xe ∧
    loadVal m i64 y = some ym ∧ loadVal m i64 (y + 8#64) = some ye ∧
    MagWord.Wf xm xe ∧ MagWord.Wf ym ye ∧
    (MagSlot z ⋆ R) m ∧
    ∀ (vz : Option Rat) (m' : Mem 64),
      magLe vz (MagWord.val xm xe) → magLe vz (MagWord.val ym ye) →
      (vz = MagWord.val xm xe ∨ vz = MagWord.val ym ye) →
      (MagAt z vz ⋆ R) m' → Q () m'

/-- `mag_mul_2exp_si(z, x, e)`: upward-rounded `*z >= *x * 2^e` (aliasing-safe). -/
def magMul2ExpSiSpec : Spec [i64, i64, i64] [] := fun (z, x, e, ()) m Q _ =>
  ∃ (xm xe : BitVec 64) (R : Mem 64 → Prop),
    loadVal m i64 x = some xm ∧ loadVal m i64 (x + 8#64) = some xe ∧
    MagWord.Wf xm xe ∧
    (MagSlot z ⋆ R) m ∧
    ∀ (vz : Option Rat) (m' : Mem 64),
      magLe (magMul2ExpOpt (MagWord.val xm xe) e.toInt) vz →
      (MagAt z vz ⋆ R) m' → Q () m'

/-- `mag_add_raw(z, xm, xe, ym, ye)`: scalar upward-rounded `*z >= (xm,xe) + (ym,ye)`. -/
def magAddRawSpec : Spec [i64, i64, i64, i64, i64] [] := fun (z, xm, xe, ym, ye, ()) m Q _ =>
  ∃ R : Mem 64 → Prop,
    MagWord.Wf xm xe ∧ MagWord.Wf ym ye ∧
    (MagSlot z ⋆ R) m ∧
    ∀ (vz : Option Rat) (m' : Mem 64),
      magLe (magAddOpt (MagWord.val xm xe) (MagWord.val ym ye)) vz →
      (MagAt z vz ⋆ R) m' → Q () m'

/-- `mag_add(z, x, y)`: upward-rounded `*z >= *x + *y` (aliasing-safe). -/
def magAddSpec : Spec [i64, i64, i64] [] := fun (z, x, y, ()) m Q _ =>
  ∃ (xm xe ym ye : BitVec 64) (R : Mem 64 → Prop),
    loadVal m i64 x = some xm ∧ loadVal m i64 (x + 8#64) = some xe ∧
    loadVal m i64 y = some ym ∧ loadVal m i64 (y + 8#64) = some ye ∧
    MagWord.Wf xm xe ∧ MagWord.Wf ym ye ∧
    (MagSlot z ⋆ R) m ∧
    ∀ (vz : Option Rat) (m' : Mem 64),
      magLe (magAddOpt (MagWord.val xm xe) (MagWord.val ym ye)) vz →
      (MagAt z vz ⋆ R) m' → Q () m'

/-- `mag_add_ui_2exp_si(z, x, c, e)`: upward-rounded `*z >= *x + c * 2^e` (aliasing-safe). -/
def magAddUi2ExpSiSpec : Spec [i64, i64, i64, i64] [] := fun (z, x, c, e, ()) m Q _ =>
  ∃ (xm xe : BitVec 64) (R : Mem 64 → Prop),
    loadVal m i64 x = some xm ∧ loadVal m i64 (x + 8#64) = some xe ∧
    MagWord.Wf xm xe ∧
    (MagSlot z ⋆ R) m ∧
    ∀ (vz : Option Rat) (m' : Mem 64),
      magLe (magAddOpt (MagWord.val xm xe) (some (dyadicVal (c.toNat : Int) e.toInt))) vz →
      (MagAt z vz ⋆ R) m' → Q () m'

/-- `mag_sub_lower_raw(z, xm, xe, ym, ye)`: downward-rounded `*z <= max((xm,xe) - (ym,ye), 0)`. -/
def magSubLowerRawSpec : Spec [i64, i64, i64, i64, i64] [] := fun (z, xm, xe, ym, ye, ()) m Q _ =>
  ∃ R : Mem 64 → Prop,
    MagWord.Wf xm xe ∧ MagWord.Wf ym ye ∧
    (MagSlot z ⋆ R) m ∧
    ∀ (vz : Option Rat) (m' : Mem 64),
      magLe vz (magSubLowerOpt (MagWord.val xm xe) (MagWord.val ym ye)) →
      (MagAt z vz ⋆ R) m' → Q () m'

/-- `mag_sub_lower(z, x, y)`: downward-rounded `*z <= max(*x - *y, 0)` (aliasing-safe). -/
def magSubLowerSpec : Spec [i64, i64, i64] [] := fun (z, x, y, ()) m Q _ =>
  ∃ (xm xe ym ye : BitVec 64) (R : Mem 64 → Prop),
    loadVal m i64 x = some xm ∧ loadVal m i64 (x + 8#64) = some xe ∧
    loadVal m i64 y = some ym ∧ loadVal m i64 (y + 8#64) = some ye ∧
    MagWord.Wf xm xe ∧ MagWord.Wf ym ye ∧
    (MagSlot z ⋆ R) m ∧
    ∀ (vz : Option Rat) (m' : Mem 64),
      magLe vz (magSubLowerOpt (MagWord.val xm xe) (MagWord.val ym ye)) →
      (MagAt z vz ⋆ R) m' → Q () m'

/-- `mag_mul_raw(z, xm, xe, ym, ye)`: scalar upward-rounded `*z >= (xm,xe) * (ym,ye)`. -/
def magMulRawSpec : Spec [i64, i64, i64, i64, i64] [] := fun (z, xm, xe, ym, ye, ()) m Q _ =>
  ∃ R : Mem 64 → Prop,
    MagWord.Wf xm xe ∧ MagWord.Wf ym ye ∧
    (MagSlot z ⋆ R) m ∧
    ∀ (vz : Option Rat) (m' : Mem 64),
      magLe (magMulOpt (MagWord.val xm xe) (MagWord.val ym ye)) vz →
      (MagAt z vz ⋆ R) m' → Q () m'

/-- `mag_mul(z, x, y)`: upward-rounded `*z >= *x * *y` (aliasing-safe). -/
def magMulSpec : Spec [i64, i64, i64] [] := fun (z, x, y, ()) m Q _ =>
  ∃ (xm xe ym ye : BitVec 64) (R : Mem 64 → Prop),
    loadVal m i64 x = some xm ∧ loadVal m i64 (x + 8#64) = some xe ∧
    loadVal m i64 y = some ym ∧ loadVal m i64 (y + 8#64) = some ye ∧
    MagWord.Wf xm xe ∧ MagWord.Wf ym ye ∧
    (MagSlot z ⋆ R) m ∧
    ∀ (vz : Option Rat) (m' : Mem 64),
      magLe (magMulOpt (MagWord.val xm xe) (MagWord.val ym ye)) vz →
      (MagAt z vz ⋆ R) m' → Q () m'

/-- `mag_div_raw(z, xm, xe, ym, ye)`: scalar upward-rounded `*z >= (xm,xe) / (ym,ye)`. -/
def magDivRawSpec : Spec [i64, i64, i64, i64, i64] [] := fun (z, xm, xe, ym, ye, ()) m Q _ =>
  ∃ R : Mem 64 → Prop,
    MagWord.Wf xm xe ∧ MagWord.Wf ym ye ∧
    (MagSlot z ⋆ R) m ∧
    ∀ (vz : Option Rat) (m' : Mem 64),
      magLe (magDivOpt (MagWord.val xm xe) (MagWord.val ym ye)) vz →
      (MagAt z vz ⋆ R) m' → Q () m'

/-- `mag_div(z, x, y)`: upward-rounded `*z >= *x / *y` (aliasing-safe). -/
def magDivSpec : Spec [i64, i64, i64] [] := fun (z, x, y, ()) m Q _ =>
  ∃ (xm xe ym ye : BitVec 64) (R : Mem 64 → Prop),
    loadVal m i64 x = some xm ∧ loadVal m i64 (x + 8#64) = some xe ∧
    loadVal m i64 y = some ym ∧ loadVal m i64 (y + 8#64) = some ye ∧
    MagWord.Wf xm xe ∧ MagWord.Wf ym ye ∧
    (MagSlot z ⋆ R) m ∧
    ∀ (vz : Option Rat) (m' : Mem 64),
      magLe (magDivOpt (MagWord.val xm xe) (MagWord.val ym ye)) vz →
      (MagAt z vz ⋆ R) m' → Q () m'

/-- `mag_isqrt_ceil(u) -> s`: exact ceiling `s = ceil(sqrt(u))` for `u ∈ [2^59, 2^61)`. -/
def magIsqrtCeilSpec : Spec [i64] [i64] := fun (u, ()) m Q _ =>
  2 ^ 59 ≤ u.toNat ∧ u.toNat < 2 ^ 61 ∧
  ∀ s : BitVec 64,
    u.toNat ≤ s.toNat * s.toNat ∧ (s.toNat - 1) * (s.toNat - 1) < u.toNat ∧
    s.toNat < 2 ^ 31 → Q (s, ()) m

/-- `mag_sqrt(z, x)`: upward-rounded `*z >= sqrt(*x)` (aliasing-safe). -/
def magSqrtSpec : Spec [i64, i64] [] := fun (z, x, ()) m Q _ =>
  ∃ (xm xe : BitVec 64) (R : Mem 64 → Prop),
    loadVal m i64 x = some xm ∧ loadVal m i64 (x + 8#64) = some xe ∧
    MagWord.Wf xm xe ∧
    (MagSlot z ⋆ R) m ∧
    ∀ (vz : Option Rat) (m' : Mem 64),
      magSqrtUpper (MagWord.val xm xe) vz →
      (MagAt z vz ⋆ R) m' → Q () m'

/-- `mag_pow_ui_raw(z, xm, xe, e)`: scalar upward-rounded `*z >= (xm,xe)^e`. -/
def magPowUiRawSpec : Spec [i64, i64, i64, i64] [] := fun (z, xm, xe, e, ()) m Q _ =>
  ∃ R : Mem 64 → Prop,
    MagWord.Wf xm xe ∧
    (MagSlot z ⋆ R) m ∧
    ∀ (vz : Option Rat) (m' : Mem 64),
      magLe (magPowOpt (MagWord.val xm xe) e.toNat) vz →
      (MagAt z vz ⋆ R) m' → Q () m'

/-- `mag_pow_ui(z, x, e)`: upward-rounded `*z >= (*x)^e` (aliasing-safe). -/
def magPowUiSpec : Spec [i64, i64, i64] [] := fun (z, x, e, ()) m Q _ =>
  ∃ (xm xe : BitVec 64) (R : Mem 64 → Prop),
    loadVal m i64 x = some xm ∧ loadVal m i64 (x + 8#64) = some xe ∧
    MagWord.Wf xm xe ∧
    (MagSlot z ⋆ R) m ∧
    ∀ (vz : Option Rat) (m' : Mem 64),
      magLe (magPowOpt (MagWord.val xm xe) e.toNat) vz →
      (MagAt z vz ⋆ R) m' → Q () m'

/-- `mag_geom_series(res, x, n)`: upward-rounded `*res >= (*x)^n / (1 - *x)` (aliasing-safe). -/
def magGeomSeriesSpec : Spec [i64, i64, i64] [] := fun (res, x, n, ()) m Q _ =>
  ∃ (xm xe : BitVec 64) (R : Mem 64 → Prop),
    loadVal m i64 x = some xm ∧ loadVal m i64 (x + 8#64) = some xe ∧
    MagWord.Wf xm xe ∧
    (MagSlot res ⋆ R) m ∧
    ∀ (vz : Option Rat) (m' : Mem 64),
      magLe (magGeomOpt (MagWord.val xm xe) n.toNat) vz →
      (MagAt res vz ⋆ R) m' → Q () m'

/-! ## 4. Canonical `SpecEntry` Table & Environment (`30` `mag` Functions) -/

/-- Canonical `SpecEntry` table for all `30` functions in `Flint/Src/Mag.lean`. -/
def flintMagSpecs : List SpecEntry :=
  [ ⟨"mag_zero", [i64], [], magZeroSpec, true⟩
  , ⟨"mag_one", [i64], [], magOneSpec, true⟩
  , ⟨"mag_inf", [i64], [], magInfSpec, true⟩
  , ⟨"mag_is_zero", [i64], [i64], magIsZeroSpec, true⟩
  , ⟨"mag_is_inf", [i64], [i64], magIsInfSpec, true⟩
  , ⟨"mag_is_finite", [i64], [i64], magIsFiniteSpec, true⟩
  , ⟨"mag_set", [i64, i64], [], magSetSpec, true⟩
  , ⟨"mag_norm_u64_up", [i64, i64, i64], [], magNormU64UpSpec, true⟩
  , ⟨"mag_norm_u64_down", [i64, i64, i64], [], magNormU64DownSpec, true⟩
  , ⟨"mag_set_ui", [i64, i64], [], magSetUiSpec, true⟩
  , ⟨"mag_set_ui_2exp_si", [i64, i64, i64], [], magSetUi2ExpSiSpec, true⟩
  , ⟨"mag_set_ui_lower", [i64, i64], [], magSetUiLowerSpec, true⟩
  , ⟨"mag_cmp", [i64, i64], [i64], magCmpSpec, true⟩
  , ⟨"mag_max", [i64, i64, i64], [], magMaxSpec, true⟩
  , ⟨"mag_min", [i64, i64, i64], [], magMinSpec, true⟩
  , ⟨"mag_mul_2exp_si", [i64, i64, i64], [], magMul2ExpSiSpec, true⟩
  , ⟨"mag_add_raw", [i64, i64, i64, i64, i64], [], magAddRawSpec, true⟩
  , ⟨"mag_add", [i64, i64, i64], [], magAddSpec, true⟩
  , ⟨"mag_add_ui_2exp_si", [i64, i64, i64, i64], [], magAddUi2ExpSiSpec, true⟩
  , ⟨"mag_sub_lower_raw", [i64, i64, i64, i64, i64], [], magSubLowerRawSpec, true⟩
  , ⟨"mag_sub_lower", [i64, i64, i64], [], magSubLowerSpec, true⟩
  , ⟨"mag_mul_raw", [i64, i64, i64, i64, i64], [], magMulRawSpec, true⟩
  , ⟨"mag_mul", [i64, i64, i64], [], magMulSpec, true⟩
  , ⟨"mag_div_raw", [i64, i64, i64, i64, i64], [], magDivRawSpec, true⟩
  , ⟨"mag_div", [i64, i64, i64], [], magDivSpec, true⟩
  , ⟨"mag_isqrt_ceil", [i64], [i64], magIsqrtCeilSpec, true⟩
  , ⟨"mag_sqrt", [i64, i64], [], magSqrtSpec, true⟩
  , ⟨"mag_pow_ui_raw", [i64, i64, i64, i64], [], magPowUiRawSpec, true⟩
  , ⟨"mag_pow_ui", [i64, i64, i64], [], magPowUiSpec, true⟩
  , ⟨"mag_geom_series", [i64, i64, i64], [], magGeomSeriesSpec, true⟩
  ]

/-- Canonical FrameCalc environment for `flintMagMod`. -/
def flintMagEnv : Env := Env.ofTable flintMagSpecs

end

end LeanQbe.T.Examples.Flint.Spec
