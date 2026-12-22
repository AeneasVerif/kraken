/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.ExactFloat

/-!
# ExactNormalFloat: Self-Contained Exact Normal-or-Zero Floating-Point Model (`Option`)

Zero-dependency `Option`-based model of the rational numbers **exactly representable**
as zero or a **normal** floating-point number in a given `Float.Model.Format`:
an operation returns `some r` when its exact mathematical result is zero or normal
(unconditionally immune to `DAZ`/`FTZ`/`FZ`/`FIZ` subnormal flushing), and `none` otherwise.

Built directly as a subtype restriction of `ExactFloat` (adding `q = 0 ∨ minNormal f ≤ q.abs`),
reusing `ExactFloat`'s `Decidable` instance with zero additional decidability proofs.
For the full finite IEEE 754 model including subnormals (valid when `DAZ = FTZ = FZ = FIZ = 0`),
see `ExactFloat`. For direct predicate-transformer (`WP`) views, see `ExactNormalFloat.WP`.
-/

open Float.Model

@[expose] public section

/-- A rational `q` is exactly representable as zero or a normal float in format `f`
(immune to `DAZ`/`FTZ` subnormal flushing). -/
def ExactNormalFloat.Representable (f : Format) (q : Rat) : Prop :=
  ExactFloat.Representable f q ∧ (q = 0 ∨ ExactFloat.minNormal f ≤ q.abs)

/-- A rational number exactly representable as zero or a normal float in format `f`. -/
structure ExactNormalFloat (f : Format) where
  val : Rat
  exact : ExactNormalFloat.Representable f val

namespace ExactNormalFloat

abbrev Format := Float.Model.Format

abbrev binary16 : Format := ExactFloat.binary16
abbrev bfloat16 : Format := ExactFloat.bfloat16
abbrev binary128 : Format := ExactFloat.binary128

abbrev F16 := ExactNormalFloat binary16
abbrev BF16 := ExactNormalFloat bfloat16
abbrev F32 := ExactNormalFloat Format.binary32
abbrev F64 := ExactNormalFloat Format.binary64
abbrev F128 := ExactNormalFloat binary128

/-- Smallest positive normal value `2^emin`. -/
abbrev minNormal (f : Format) : Rat := ExactFloat.minNormal f

/-- Largest finite value `(2^(p+1) - 1) * 2^(emax - p)`. -/
abbrev maxFinite (f : Format) : Rat := ExactFloat.maxFinite f

instance (f : Format) (q : Rat) : Decidable (Representable f q) := by
  unfold Representable; infer_instance

instance {f : Format} : DecidableEq (ExactNormalFloat f) := fun a b =>
  if h : a.val = b.val then
    isTrue (by cases a; cases b; cases h; rfl)
  else
    isFalse (fun heq => h (congrArg ExactNormalFloat.val heq))

/-- Canonical inclusion of normal-or-zero `ExactNormalFloat f` into all-finite `ExactFloat f`. -/
def toExactFloat {f : Format} (a : ExactNormalFloat f) : ExactFloat f :=
  ⟨a.val, a.exact.1⟩

def ofRat? (f : Format) (q : Rat) : Option (ExactNormalFloat f) :=
  if h : Representable f q then some ⟨q, h⟩ else none

abbrev ofInt? (f : Format) (n : Int) : Option (ExactNormalFloat f) :=
  ofRat? f n

abbrev ratTrunc := ExactFloat.ratTrunc
abbrev InRange := ExactFloat.InRange

section Ops
variable {f : Format}

def zero : ExactNormalFloat f := ⟨0, ExactFloat.zero_representable f, Or.inl rfl⟩

def neg (a : ExactNormalFloat f) : ExactNormalFloat f :=
  ⟨-a.val,
    (a.toExactFloat.neg).exact,
    a.exact.2.elim (fun h0 => Or.inl (by rw [h0]; rfl))
      (fun hge => Or.inr (by rwa [Rat.abs_neg]))⟩

def abs (a : ExactNormalFloat f) : ExactNormalFloat f :=
  if 0 ≤ a.val then a else a.neg

def add (a b : ExactNormalFloat f) : Option (ExactNormalFloat f) := ofRat? f (a.val + b.val)
def sub (a b : ExactNormalFloat f) : Option (ExactNormalFloat f) := ofRat? f (a.val - b.val)
def mul (a b : ExactNormalFloat f) : Option (ExactNormalFloat f) := ofRat? f (a.val * b.val)
def div (a b : ExactNormalFloat f) : Option (ExactNormalFloat f) :=
  if b.val = 0 then none else ofRat? f (a.val / b.val)
def fma (a b c : ExactNormalFloat f) : Option (ExactNormalFloat f) :=
  ofRat? f (a.val * b.val + c.val)
def convert (dst : Format) (a : ExactNormalFloat f) : Option (ExactNormalFloat dst) :=
  ofRat? dst a.val

def compare (a b : ExactNormalFloat f) : Ordering :=
  if a.val < b.val then .lt else if b.val < a.val then .gt else .eq

def min (a b : ExactNormalFloat f) : ExactNormalFloat f := if a.val ≤ b.val then a else b
def max (a b : ExactNormalFloat f) : ExactNormalFloat f := if a.val ≤ b.val then b else a

/-- Dynamic-rounding integer conversion: exact iff `a.val` is already an integer in range. -/
def toInt? (signed : Bool) (w : Nat) (a : ExactNormalFloat f) : Option (BitVec w) :=
  a.toExactFloat.toInt? signed w

/-- Truncating integer conversion: exact iff `ratTrunc a.val` is in range. -/
def toIntTrunc? (signed : Bool) (w : Nat) (a : ExactNormalFloat f) : Option (BitVec w) :=
  a.toExactFloat.toIntTrunc? signed w

/-- Exact non-negative square root (`some r` iff `0 ≤ r.val ∧ r.val * r.val = a.val`). -/
def sqrt (a : ExactNormalFloat f) : Option (ExactNormalFloat f) :=
  match ExactFloat.exactRatSqrt? a.val with
  | some r => ofRat? f r
  | none => none

end Ops

end ExactNormalFloat

end

public section

deriving instance Repr for ExactNormalFloat

end
