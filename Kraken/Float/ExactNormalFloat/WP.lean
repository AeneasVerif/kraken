/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.ExactNormalFloat.Lemmas

/-!
# ExactNormalFloat.WP: Direct Deterministic Predicate-Transformer Views of `ExactNormalFloat`

Provides **both** WP embeddings of `ExactNormalFloat` (zero + normals, unconditionally immune
to `DAZ`/`FTZ`/`FZ`/`FIZ`), showing how a pure predicate-transformer formulation avoids
computable decision procedures (`Dyadic`, `Nat.sqrt`) altogether:

1. **Deterministic, nontotal WP (`Partial`)**: failing/inexact operations yield `False`.
2. **Havoc / total-fallback WP (`Havoc`)**: failing/inexact operations yield `∀ r, Q r`.

Every direct WP operation is proved **logically equivalent (`↔`)** to wrapping the
corresponding computable `Option`-based `ExactNormalFloat` operation.
-/

open Float.Model

namespace ExactNormalFloat.WP

@[expose] public section

abbrev WP (α : Type) := (α → Prop) → Prop

/-- Lift an `Option` result to a **deterministic, nontotal** WP (`none ↦ False`). -/
def ofOption {α : Type} (o : Option α) : WP α :=
  fun Q => match o with
    | some r => Q r
    | none => False

/-- Lift an `Option` result to a **havoc / total-fallback** WP (`none ↦ ∀ r, Q r`). -/
def ofOptionHavoc {α : Type} (o : Option α) : WP α :=
  fun Q => match o with
    | some r => Q r
    | none => ∀ r, Q r

/-! ## Direct Deterministic Nontotal WP (`none ↦ False`, Zero Decidability Proof Needed) -/

def ofRat (f : Format) (q : Rat) : WP (ExactNormalFloat f) :=
  fun Q => ∃ h : Representable f q, Q ⟨q, h⟩

abbrev ofInt (f : Format) (n : Int) : WP (ExactNormalFloat f) := ofRat f n

section Direct
variable {f : Format}

def add (a b : ExactNormalFloat f) : WP (ExactNormalFloat f) := ofRat f (a.val + b.val)
def sub (a b : ExactNormalFloat f) : WP (ExactNormalFloat f) := ofRat f (a.val - b.val)
def mul (a b : ExactNormalFloat f) : WP (ExactNormalFloat f) := ofRat f (a.val * b.val)
def div (a b : ExactNormalFloat f) : WP (ExactNormalFloat f) :=
  fun Q => b.val ≠ 0 ∧ ofRat f (a.val / b.val) Q
def fma (a b c : ExactNormalFloat f) : WP (ExactNormalFloat f) := ofRat f (a.val * b.val + c.val)
def sqrt (a : ExactNormalFloat f) : WP (ExactNormalFloat f) :=
  fun Q => ∃ r : ExactNormalFloat f, 0 ≤ r.val ∧ r.val * r.val = a.val ∧ Q r
def convert (dst : Format) (a : ExactNormalFloat f) : WP (ExactNormalFloat dst) := ofRat dst a.val

def toInt (signed : Bool) (w : Nat) (a : ExactNormalFloat f) : WP (BitVec w) :=
  fun Q => ∃ t : Int, (t : Rat) = a.val ∧ InRange signed w t ∧ Q (BitVec.ofInt w t)

def toIntTrunc (signed : Bool) (w : Nat) (a : ExactNormalFloat f) : WP (BitVec w) :=
  fun Q => InRange signed w (ratTrunc a.val) ∧ Q (BitVec.ofInt w (ratTrunc a.val))

/-! ## Direct Havoc WP (`none ↦ ∀ r, Q r`, Zero Decidability Proof Needed) -/

def ofRatHavoc (f : Format) (q : Rat) : WP (ExactNormalFloat f) :=
  fun Q => (∀ h : Representable f q, Q ⟨q, h⟩) ∧ (¬ Representable f q → ∀ r, Q r)

def addHavoc (a b : ExactNormalFloat f) : WP (ExactNormalFloat f) := ofRatHavoc f (a.val + b.val)
def subHavoc (a b : ExactNormalFloat f) : WP (ExactNormalFloat f) := ofRatHavoc f (a.val - b.val)
def mulHavoc (a b : ExactNormalFloat f) : WP (ExactNormalFloat f) := ofRatHavoc f (a.val * b.val)
def divHavoc (a b : ExactNormalFloat f) : WP (ExactNormalFloat f) :=
  fun Q => if b.val = 0 then ∀ r, Q r else ofRatHavoc f (a.val / b.val) Q
def fmaHavoc (a b c : ExactNormalFloat f) : WP (ExactNormalFloat f) :=
  ofRatHavoc f (a.val * b.val + c.val)
def sqrtHavoc (a : ExactNormalFloat f) : WP (ExactNormalFloat f) :=
  fun Q =>
    (∀ r : ExactNormalFloat f, 0 ≤ r.val → r.val * r.val = a.val → Q r) ∧
    ((¬ ∃ r : ExactNormalFloat f, 0 ≤ r.val ∧ r.val * r.val = a.val) → ∀ r, Q r)
def convertHavoc (dst : Format) (a : ExactNormalFloat f) : WP (ExactNormalFloat dst) :=
  ofRatHavoc dst a.val

end Direct

end

attribute [local grind =] ofOption.eq_def ofOptionHavoc.eq_def
  ofRat ofRatHavoc div divHavoc sqrt sqrtHavoc toInt toIntTrunc
  ofRat? ExactNormalFloat.div toInt? toIntTrunc?
  ExactFloat.toInt? ExactFloat.toIntTrunc? toExactFloat Rat.floor_intCast

public section

/-! ## Structural Properties: Monotonicity, Determinism, & Equivalence with `Option` -/

variable {f : Format} (q) (a b c : ExactNormalFloat f) (Q)

theorem ofRat_iff_ofOption : ofRat f q Q ↔ ofOption (ofRat? f q) Q := by grind
theorem ofRatHavoc_iff_ofOptionHavoc :
    ofRatHavoc f q Q ↔ ofOptionHavoc (ofRat? f q) Q := by grind

local macro "byWP" : term => `(by
  first
    | apply ofRat_iff_ofOption
    | apply ofRatHavoc_iff_ofOptionHavoc
    | grind [_=_ sqrt_eq_some_iff])

theorem add_iff_ofOption : add a b Q ↔ ofOption (a.add b) Q := byWP
theorem sub_iff_ofOption : sub a b Q ↔ ofOption (a.sub b) Q := byWP
theorem mul_iff_ofOption : mul a b Q ↔ ofOption (a.mul b) Q := byWP
theorem div_iff_ofOption : div a b Q ↔ ofOption (a.div b) Q := byWP
theorem fma_iff_ofOption : fma a b c Q ↔ ofOption (a.fma b c) Q := byWP
theorem sqrt_iff_ofOption : sqrt a Q ↔ ofOption a.sqrt Q := byWP
theorem addHavoc_iff_ofOptionHavoc : addHavoc a b Q ↔ ofOptionHavoc (a.add b) Q := byWP
theorem subHavoc_iff_ofOptionHavoc : subHavoc a b Q ↔ ofOptionHavoc (a.sub b) Q := byWP
theorem mulHavoc_iff_ofOptionHavoc : mulHavoc a b Q ↔ ofOptionHavoc (a.mul b) Q := byWP
theorem divHavoc_iff_ofOptionHavoc : divHavoc a b Q ↔ ofOptionHavoc (a.div b) Q := byWP
theorem fmaHavoc_iff_ofOptionHavoc : fmaHavoc a b c Q ↔ ofOptionHavoc (a.fma b c) Q := byWP
theorem sqrtHavoc_iff_ofOptionHavoc : sqrtHavoc a Q ↔ ofOptionHavoc a.sqrt Q := byWP

variable (signed w) (a : ExactNormalFloat f) (Q : _)
theorem toInt_iff_ofOption : toInt signed w a Q ↔ ofOption (a.toInt? signed w) Q := byWP
theorem toIntTrunc_iff_ofOption :
    toIntTrunc signed w a Q ↔ ofOption (a.toIntTrunc? signed w) Q := byWP

variable {src dst : Format} (a : ExactNormalFloat src) (Q : _)
theorem convert_iff_ofOption : convert dst a Q ↔ ofOption (a.convert dst) Q := byWP
theorem convertHavoc_iff_ofOptionHavoc :
    convertHavoc dst a Q ↔ ofOptionHavoc (a.convert dst) Q := byWP

variable {α : Type} {o : Option α} {P Q : α → Prop} (h : ∀ x, P x → Q x)
theorem ofOption_imp_havoc (h : ofOption o Q) : ofOptionHavoc o Q := byWP
theorem ofOption_or : ofOption o (fun r => P r ∨ Q r) ↔ ofOption o P ∨ ofOption o Q := byWP
theorem ofOption_and : ofOption o (fun r => P r ∧ Q r) ↔ ofOption o P ∧ ofOption o Q := byWP
include h
theorem ofOption_mono (ho : ofOption o P) : ofOption o Q := byWP
theorem ofOptionHavoc_mono (ho : ofOptionHavoc o P) : ofOptionHavoc o Q := byWP
