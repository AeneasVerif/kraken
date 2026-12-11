/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SundanceTactic.Datatypes
public import LeanQbe.T.Examples.Sundance.Tactic.DatatypeSound
meta import LeanQbe.T.Examples.Sundance.Tactic.Encode
meta import LeanQbe.T.Examples.Sundance.Spec.SmtExt

/-!
# Datatypes for `by sundance` (`SundanceTacticTest/Datatypes.lean`)

The datatype side condition `Goal.DtOk` of a reified goal holds by an `SmtDatatype` instance:
the instance's `laws` has the type of `DtSpec.Ok` for the constructors and selectors of the
instance stored in the context, up to definitional unfolding.
-/

set_option autoImplicit false

open LeanQbe.T.Examples.Sundance.Tactic LeanQbe.T.Examples.Sundance.Spec SundanceTactic

public section

-- `Bool` as an enumeration (test fixture only: a reified `Bool` is not a datatype).
deriving instance SmtDatatype for Bool

/-! ## `Option Int` and `Int × Int` in one goal -/

/-- Slot 0 is `Option Int`, slot 1 is `Int × Int`. -/
def tab : UTab := [⟨Option Int, none⟩, ⟨Int × Int, (0, 0)⟩]

def ctx : Ctx where
  sorts := tab
  funs := [⟨⟨[], .dt 0⟩, (none : Option Int)⟩, ⟨⟨[.int], .dt 0⟩, (some : Int → Option Int)⟩,
    ⟨⟨[.dt 0], .int⟩, (Option.smtSel_some_0 : Option Int → Int)⟩,
    ⟨⟨[.int, .int], .dt 1⟩, (Prod.mk : Int → Int → Int × Int)⟩,
    ⟨⟨[.dt 1], .int⟩, (Prod.smtSel_mk_0 : Int × Int → Int)⟩,
    ⟨⟨[.dt 1], .int⟩, (Prod.smtSel_mk_1 : Int × Int → Int)⟩]
  vals := .leaf ⟨.bool, True⟩

def goal : Goal where
  funs := [⟨[], .dt 0⟩, ⟨[.int], .dt 0⟩, ⟨[.dt 0], .int⟩, ⟨[.int, .int], .dt 1⟩, ⟨[.dt 1], .int⟩,
    ⟨[.dt 1], .int⟩]
  nodes := [.tt, .ff]
  srts := .leaf .bool
  roots := []
  dts := [⟨0, [⟨0, [], []⟩, ⟨1, [.int], [2]⟩]⟩, ⟨1, [⟨3, [.int, .int], [4, 5]⟩]⟩]

theorem goal_dtsOk : goal.dtsOk = true := by decide

theorem goal_dtOk : goal.DtOk ctx :=
  ⟨UTab.rank tab (sizeOf, sizeOf, PUnit.unit), SmtDatatype.laws (α := Option Int),
    SmtDatatype.laws (α := Int × Int), trivial⟩

theorem goal_encDtOk : goal.EncDtOk ctx := goal_dtOk.encDtOk

/--
info: 'goal_encDtOk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms goal_encDtOk

/-! ## Encoding of `goal` -/

-- The encoded problem is well-formed for the spec (`checkDtDeclsWf`), declares slots 0 and 1 as
-- datatypes, and gives constructors and selectors their kinds.
#guard (encode goal).map checkDtDeclsWf == some true
example : (encode goal).map (fun p => p.sorts.toList.map (·.kind)) =
    some [.bool, .int, .real, .dt, .dt] := by decide
example : (encode goal).map (fun p => p.syms.toList.map (·.kind)) =
    some [.ctorSym, .ctorSym, .selSym, .ctorSym, .selSym, .selSym] := by decide
example : (encode goal).map (fun p => p.dts.size) = some 2 := by decide

-- Rejected declarations: a selector shared by two constructors, a slot declared twice, an empty
-- constructor list, and a missing selector.
example : ({ goal with dts := [⟨0, [⟨0, [], []⟩, ⟨1, [.int], [2]⟩, ⟨1, [.int], [2]⟩]⟩] }).dtsOk =
    false := by decide
example : ({ goal with dts := [⟨0, [⟨0, [], []⟩]⟩, ⟨0, [⟨1, [.int], [2]⟩]⟩] }).dtsOk = false := by
  decide
example : ({ goal with dts := [⟨0, []⟩] }).dtsOk = false := by decide
example : (encode { goal with dts := [⟨0, [⟨0, [], []⟩, ⟨1, [.int], []⟩]⟩] }).isNone := by decide

/-! ## `Bool ⊕ Int` -/

def tab2 : UTab := [⟨Bool, false⟩, ⟨Bool ⊕ Int, .inl false⟩]

def ctx2 : Ctx where
  sorts := tab2
  funs := [⟨⟨[], .dt 0⟩, false⟩, ⟨⟨[], .dt 0⟩, true⟩,
    ⟨⟨[.dt 0], .dt 1⟩, (Sum.inl : Bool → Bool ⊕ Int)⟩,
    ⟨⟨[.int], .dt 1⟩, (Sum.inr : Int → Bool ⊕ Int)⟩,
    ⟨⟨[.dt 1], .dt 0⟩, (Sum.smtSel_inl_0 : Bool ⊕ Int → Bool)⟩,
    ⟨⟨[.dt 1], .int⟩, (Sum.smtSel_inr_0 : Bool ⊕ Int → Int)⟩]
  vals := .leaf ⟨.bool, True⟩

def goal2 : Goal where
  funs := [⟨[], .dt 0⟩, ⟨[], .dt 0⟩, ⟨[.dt 0], .dt 1⟩, ⟨[.int], .dt 1⟩, ⟨[.dt 1], .dt 0⟩,
    ⟨[.dt 1], .int⟩]
  nodes := [.tt, .ff]
  srts := .leaf .bool
  roots := []
  dts := [⟨0, [⟨0, [], []⟩, ⟨1, [], []⟩]⟩,
    ⟨1, [⟨2, [.dt 0], [4]⟩, ⟨3, [.int], [5]⟩]⟩]

theorem goal2_dtsOk : goal2.dtsOk = true := by decide

#guard (encode goal2).map checkDtDeclsWf == some true

theorem goal2_dtOk : goal2.DtOk ctx2 :=
  ⟨UTab.rank tab2 (sizeOf, sizeOf, PUnit.unit), SmtDatatype.laws (α := Bool),
    SmtDatatype.laws (α := Bool ⊕ Int), trivial⟩

/--
info: 'goal2_dtOk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms goal2_dtOk

/-! ## `deriving SmtDatatype` on user types -/

inductive Shape where
  | circle (r : Int)
  | rect (w h : Int)
  | empty
  deriving SmtDatatype

structure Pt where
  x : Int
  y : Int
  deriving SmtDatatype

inductive Tree where
  | leaf
  | node (l : Tree) (v : Int) (r : Tree)
  deriving SmtDatatype

noncomputable example : SmtDatatype (Int × Pt) := inferInstance
noncomputable example : SmtDatatype (Option Tree) := inferInstance
example : Shape.smtSel_rect_1 (.rect 1 2) = 2 := rfl
example : Tree.smtSel_node_0 .leaf = .leaf := rfl
example : (SmtDatatype.ctors (α := Shape)).length = 3 := rfl

/-! ## Unsupported types -/

inductive Vec : Nat → Type where
  | nil : Vec 0

inductive Rose where
  | node (cs : List Rose)

structure HasProp where
  x : Int
  h : x = x

structure HasFun where
  f : Int → Int

/-- error: cannot derive `SmtDatatype` for `Vec`: indexed families are not supported -/
#guard_msgs in
deriving instance SmtDatatype for Vec

/-- error: cannot derive `SmtDatatype` for `Rose`: nested inductives are not supported -/
#guard_msgs in
deriving instance SmtDatatype for Rose

/--
error: cannot derive `SmtDatatype` for `HasProp`: field of constructor `HasProp.mk` is a proposition
-/
#guard_msgs in
deriving instance SmtDatatype for HasProp

/--
error: cannot derive `SmtDatatype` for `HasFun`: field of constructor `HasFun.mk` is a function
-/
#guard_msgs in
deriving instance SmtDatatype for HasFun

/-! ## Field types without `Inhabited` -/

inductive E0 where
  | p | q

inductive F0 where
  | c (e : E0)
  | d

/-- field type `E0` of constructor `F0.c` has no `Inhabited` instance -/
#guard_msgs (substring := true) in
deriving instance SmtDatatype for F0

/-! ## Deriving inside a namespace -/

namespace Foo
inductive Bar where
  | a
  | b (x : Int)
  deriving SmtDatatype
end Foo

example : Foo.Bar → Nat := Foo.Bar.smtTag
example : Foo.Bar → Int := Foo.Bar.smtSel_b_0
noncomputable example : SmtDatatype Foo.Bar := inferInstance

/-! ## A wrong constructor order is rejected -/

/-- `goal` with the constructors of slot 0 swapped. -/
def goalSwap : Goal := { goal with
  dts := [⟨0, [⟨1, [.int], [2]⟩, ⟨0, [], []⟩]⟩, ⟨1, [⟨3, [.int, .int], [4, 5]⟩]⟩] }

/-- DtLaws (Option Int) sizeOf SmtDatatype.ctors -/
#guard_msgs (substring := true) in
example : goalSwap.DtOk ctx :=
  ⟨UTab.rank tab (sizeOf, sizeOf, PUnit.unit), SmtDatatype.laws (α := Option Int),
    SmtDatatype.laws (α := Int × Int), trivial⟩

end
