/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Init.Data.Float.Model
public import Init.Data.Rat

/-!
# NondetFloatCore: Shared Zero-Dependency Primitives for the Six `Nondet*Float` Models

Shared carrier types and format-free exact IEEE 754 algebra used across all six `WP`-based
floating-point models (`NondetExactFloat`, `NondetExactNormalFloat`, `NondetFloat`,
`NondetNormalFloat`, `NondetMaybeFlushFloat`, `NondetFlushFloat`):
- **Single `Bits f` carrier** (`BitVec f.numBits`) so cross-model lattice implications require
  zero bit-wrapper casts.
- **Two cleanly separated decoders**: `Bits.normVal?` / `Bits.toNormalRat?` / `NormalRep`
  (normal-or-zero only, zero subnormal mantissa arithmetic) vs. `Bits.val` / `Bits.toRat?` /
  `Representable` (full finite IEEE grid using `f.minExponent`).
- **Monad-free `WP α := (α → Prop) → Prop`** with `WP.Defined` (`w (fun _ => True)`),
  `WP.Allows` (`∀ Q, w Q → Q r`), `WP.Total` (`w.Defined ∧ ∃ r, w.Allows r`), and `[Nonempty α]`
  `havoc`.
- **IEEE 754 §5.5.1 bit-exact sign ops** (`neg`, `abs`, `copysign` — total on all bit patterns,
  out of scope for `FPCR.AH = 1` FEAT_AFP and Lean core `-(NaN)` canonicalization), `Val`,
  `Ideal`, `SignOk`, `qnan`, `ratTrunc`, `IntRnd`, `InRange`, and 4-bit `CmpPred`.
-/

@[expose] public section

namespace NondetFloatCore

open Float.Model UnpackedFloat

abbrev Format := Float.Model.Format
abbrev binary16 : Format := { mantissaBitsWithoutImplicit := 10, exponentBits := 5 }
abbrev bfloat16 : Format := { mantissaBitsWithoutImplicit := 7, exponentBits := 8 }
abbrev binary128 : Format := { mantissaBitsWithoutImplicit := 112, exponentBits := 15 }

def emin (f : Format) : Int := 1 - (f.exponentBias : Int)
def emax (f : Format) : Int := f.exponentBias
def minNormal (f : Format) : Rat := (2 : Rat) ^ emin f
def maxFinite (f : Format) : Rat :=
  ((2 ^ f.mantissaBits - 1 : Nat) : Rat) *
    (2 : Rat) ^ (emax f - (f.mantissaBitsWithoutImplicit : Int))

/-- Exact unbounded-exponent tininess threshold `2^emin - 2^(emin - m - 1)` at or below which
both tininess-before-rounding and tininess-after-rounding flush to `±0` across all 6 rounding
modes (five IEEE 754 directions plus round-to-odd). -/
def afterTinyBound (f : Format) : Rat :=
  minNormal f - (2 : Rat) ^ (f.minExponent - 1)

structure Bits (f : Format) where
  raw : BitVec f.numBits
  deriving DecidableEq, Inhabited

abbrev F16 := Bits binary16
abbrev BF16 := Bits bfloat16
abbrev F32 := Bits Format.binary32
abbrev F64 := Bits Format.binary64
abbrev F128 := Bits binary128

/-! ## Format-Free Exact Algebra -/

inductive Val where
  | nan
  | inf (s : Bool)
  | fin (s : Bool) (q : Rat)
  deriving DecidableEq, Inhabited

inductive Ideal where
  | nan
  | inf (s : Bool)
  | fin (q : Rat) (zeroSign : Option Bool)
  | sqrt (x : Rat)
  deriving DecidableEq, Inhabited

namespace Val

def exact : Val → Ideal
  | .nan => .nan | .inf s => .inf s | .fin s q => .fin q (some s)
instance : Coe Val Ideal := ⟨exact⟩

def mul : Val → Val → Val
  | .nan, _ | _, .nan => .nan
  | .inf s, .inf t => .inf (s ^^ t)
  | .inf s, .fin t y | .fin t y, .inf s => if y = 0 then .nan else .inf (s ^^ t)
  | .fin s x, .fin t y => .fin (s ^^ t) (x * y)

def add : Val → Val → Ideal
  | .nan, _ | _, .nan => .nan
  | .inf s, .inf t => if s = t then .inf s else .nan
  | .inf s, .fin .. | .fin .., .inf s => .inf s
  | .fin s x, .fin t y => .fin (x + y) (if s = t then some s else none)

def div : Val → Val → Val
  | .nan, _ | _, .nan | .inf _, .inf _ => .nan
  | .inf s, .fin t _ => .inf (s ^^ t)
  | .fin s _, .inf t => .fin (s ^^ t) 0
  | .fin s x, .fin t y =>
      if y = 0 then if x = 0 then .nan else .inf (s ^^ t) else .fin (s ^^ t) (x / y)

def sqrt : Val → Ideal
  | .nan | .inf true => .nan
  | .inf false => .inf false
  | .fin s x => if x = 0 then .fin 0 (some s) else if s then .nan else .sqrt x

def cmp : Val → Val → Option Ordering
  | .nan, _ | _, .nan => none
  | .inf s, .inf t => some (if s = t then .eq else if s then .lt else .gt)
  | .inf s, .fin .. => some (if s then .lt else .gt)
  | .fin .., .inf t => some (if t then .gt else .lt)
  | .fin _ x, .fin _ y => some (if x < y then .lt else if y < x then .gt else .eq)

end Val

/-! ## Bit Encodings, Normal & Full Decoders, & Sign Operations -/

namespace Bits
variable {f : Format}

def sign (a : Bits f) : Bool := a.raw.msb
def exp (a : Bits f) : BitVec f.exponentBits := unpackExponent a.raw
def mant (a : Bits f) : BitVec f.mantissaBitsWithoutImplicit := unpackMantissa a.raw

def isNaN (a : Bits f) : Bool := a.exp == -1#_ && a.mant != 0#_
def isQNaN (a : Bits f) : Bool := a.isNaN && a.mant.msb
def isSNaN (a : Bits f) : Bool := a.isNaN && !a.mant.msb
def isSubnormal (a : Bits f) : Bool := a.exp == 0#_ && a.mant != 0#_

def signMask (f : Format) : Bits f := ⟨BitVec.intMin f.numBits⟩
def zero (f : Format) (s : Bool) : Bits f := if s then signMask f else ⟨0⟩
def inf (f : Format) (s : Bool) : Bits f :=
  ⟨packedInfinity f (if s then .negative else .positive)⟩

def neg (a : Bits f) : Bits f := ⟨a.raw ^^^ (signMask f).raw⟩
def abs (a : Bits f) : Bits f := ⟨a.raw &&& ~~~(signMask f).raw⟩
def copysign (x y : Bits f) : Bits f := ⟨x.abs.raw ||| (y.raw &&& (signMask f).raw)⟩
def flush (d : Bool) (a : Bits f) : Bits f := if d && a.isSubnormal then zero f a.sign else a

/-- Normal-or-zero decoder: exact on `NaN`, `±∞`, `±0`, and normals; `none` on subnormals
(zero subnormal mantissa arithmetic). -/
def normVal? (a : Bits f) : Option Val :=
  if a.exp == -1#_ then some (if a.mant == 0#_ then .inf a.sign else .nan)
  else if a.exp == 0#_ then if a.mant == 0#_ then some (.fin a.sign 0) else none
  else
    let m : Rat := ((2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat : Nat) : Rat) *
      (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit)
    some (.fin a.sign (if a.sign then -m else m))

def toNormalRat? (a : Bits f) : Option Rat :=
  match a.normVal? with | some (.fin _ q) => some q | _ => none

/-- Full IEEE 754 decoder (including gradual subnormals via `f.minExponent`). -/
def val (a : Bits f) : Val :=
  if a.exp == -1#_ then if a.mant == 0#_ then .inf a.sign else .nan
  else
    let m : Rat :=
      if a.exp == 0#_ then (a.mant.toNat : Rat) * (2 : Rat) ^ f.minExponent
      else ((2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat : Nat) : Rat) *
        (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit)
    .fin a.sign (if a.sign then -m else m)

def toRat? (a : Bits f) : Option Rat :=
  match a.val with | .fin _ q => some q | _ => none

end Bits

/-! ## Weakest-Precondition Transformer (`WP`), Rounding & Comparison Primitives -/

abbrev WP (α : Type) := (α → Prop) → Prop

def WP.Defined {α : Type} (w : WP α) : Prop := w (fun _ => True)
def WP.Allows {α : Type} (w : WP α) (r : α) : Prop := ∀ Q, w Q → Q r
def WP.Total {α : Type} (w : WP α) : Prop := w.Defined ∧ ∃ r, w.Allows r

/-- Lift any upward-closed nontotal `WP` on a nonempty carrier to its havoc fallback (`∀ r, Q r`).
Leaves `WP.Allows` unchanged (`havoc_allows`), so soundness statements must include `Defined`/`Total`;
`[Nonempty α]` is unused by the body and guards against degenerate `Empty` carriers. -/
def havoc {α : Type} [Nonempty α] (w : WP α) : WP α := fun Q => w Q ∨ ∀ r, Q r

def Representable (f : Format) (q : Rat) : Prop := ∃ a : Bits f, a.toRat? = some q
def NormalRep (f : Format) (q : Rat) : Prop := ∃ a : Bits f, a.toNormalRat? = some q

def BracketsOn (grid : Rat → Prop) (below above : Rat → Prop) (rv : Rat) : Prop :=
  ∀ y : Rat, grid y → (below y → y ≤ rv) ∧ (above y → rv ≤ y)

def SignOk (q : Rat) (zs : Option Bool) (s : Bool) : Prop :=
  (q < 0 → s = true) ∧ (0 < q → s = false) ∧ (q = 0 → ∀ z ∈ zs, s = z)

/-- Full IEEE 754 gradual-underflow rounding predicate on decoded values `Val` (shared by
`NondetFloat.RoundsVal` and the non-flushing destination path of `NondetFlushFloat.convertWith`). -/
def RoundsFullVal (f : Format) (q : Rat) (zs : Option Bool) : Val → Prop
  | .nan => False
  | .inf s => SignOk q zs s ∧ (q < -maxFinite f ∨ maxFinite f < q)
  | .fin s rv => SignOk q zs s ∧ BracketsOn (Representable f) (· ≤ q) (q ≤ ·) rv

def qnan {f : Format} : WP (Bits f) := fun Q => ∀ r : Bits f, r.isQNaN = true → Q r

def neg {f : Format} (a : Bits f) : WP (Bits f) := fun Q => Q a.neg
def abs {f : Format} (a : Bits f) : WP (Bits f) := fun Q => Q a.abs
def copysign {f : Format} (x y : Bits f) : WP (Bits f) := fun Q => Q (x.copysign y)

def fl1 {f : Format} {α : Type} (op : Bits f → WP α) (a : Bits f) : WP α :=
  fun Q => ∀ d, op (a.flush d) Q

def fl2 {f : Format} {α : Type} (op : Bits f → Bits f → WP α) (a b : Bits f) : WP α :=
  fun Q => ∀ d, op (a.flush d) (b.flush d) Q

def ratTrunc (q : Rat) : Int := if 0 ≤ q then q.floor else q.ceil
abbrev IntRnd := Rat → Int → Prop
def IntRnd.dyn : IntRnd := fun q t => t = q.floor ∨ t = q.ceil
def IntRnd.trunc : IntRnd := fun q t => t = ratTrunc q

def InRange (signed : Bool) (w : Nat) (t : Int) : Prop :=
  if signed then w ≠ 0 ∧ -(2 ^ (w - 1) : Int) ≤ t ∧ t < 2 ^ (w - 1) else 0 ≤ t ∧ t < 2 ^ w

instance (signed : Bool) (w : Nat) (t : Int) : Decidable (InRange signed w t) := by
  unfold InRange; split <;> infer_instance

structure CmpPred where
  (onLt onEq onGt onUn : Bool)
  deriving DecidableEq, Inhabited

namespace CmpPred
def holds (p : CmpPred) : Option Ordering → Bool
  | some .lt => p.onLt | some .eq => p.onEq | some .gt => p.onGt | none => p.onUn

def eq : CmpPred := ⟨false, true, false, false⟩
def ne : CmpPred := ⟨true, false, true, true⟩
def lt : CmpPred := ⟨true, false, false, false⟩
def le : CmpPred := ⟨true, true, false, false⟩
def gt : CmpPred := ⟨false, false, true, false⟩
def ge : CmpPred := ⟨false, true, true, false⟩
def ult : CmpPred := ⟨true, false, false, true⟩
def ule : CmpPred := ⟨true, true, false, true⟩
def ugt : CmpPred := ⟨false, false, true, true⟩
def uge : CmpPred := ⟨false, true, true, true⟩
def unordered : CmpPred := ⟨false, false, false, true⟩
def ordered : CmpPred := ⟨true, true, true, false⟩
end CmpPred

/-- NaN-propagating IEEE 754 `minimum`/`maximum` kernel parameterized by comparison WP `cmp`
(`key` must preserve `isNaN` and `isSubnormal`, e.g. `id` or `Bits.abs`). -/
def minMaxCore {f : Format} (cmp : Bits f → Bits f → WP (Option Ordering))
    (max : Bool) (key : Bits f → Bits f) (a b : Bits f) : WP (Bits f) :=
  fun Q => if a.isNaN || b.isNaN then qnan Q else
    cmp (key a) (key b) fun
      | some .lt => Q (if max then b else a)
      | some .gt => Q (if max then a else b)
      | _ => Q a ∧ Q b

/-- IEEE 754-2019 `minimumNumber`/`maximumNumber` + AArch64 `fminnm`/`fmaxnm` kernel parameterized
by comparison WP `cmp` (`key` must preserve `isNaN` and `isSubnormal`, e.g. `id` or `Bits.abs`). -/
def minMaxNumCore {f : Format} (cmp : Bits f → Bits f → WP (Option Ordering))
    (max : Bool) (key : Bits f → Bits f) (a b : Bits f) : WP (Bits f) :=
  fun Q =>
    if a.isNaN && b.isNaN then qnan Q
    else if a.isNaN then Q b ∧ (a.isSNaN = true → qnan Q)
    else if b.isNaN then Q a ∧ (b.isSNaN = true → qnan Q)
    else cmp (key a) (key b) fun
      | some .lt => Q (if max then b else a)
      | some .gt => Q (if max then a else b)
      | _ => Q a ∧ Q b

/-- x86 SSE/AVX `minss`/`maxss`/`minsd`/`maxsd` kernel (`a > b` / `a < b` yields `a`, else `b`). -/
def minMaxSSECore {f : Format} (cmp : Bits f → Bits f → WP (Option Ordering))
    (max : Bool) (a b : Bits f) : WP (Bits f) :=
  fun Q => cmp a b fun c => Q (if c == some (if max then .gt else .lt) then a else b)

end NondetFloatCore

end

public section
namespace NondetFloatCore
deriving instance Repr for Bits, Val, Ideal, CmpPred
end NondetFloatCore
end
