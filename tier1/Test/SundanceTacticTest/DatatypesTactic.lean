/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SundanceTactic
public import SundanceTacticTest.AxiomCheck
public meta import SundanceTactic.Tactic
public meta import SundanceTacticTest.AxiomCheck
public meta import Lean

/-!
# End-to-end datatype tests for `by sundance` (`SundanceTacticTest/DatatypesTactic.lean`)

Types with a `SmtDatatype` instance (the library's `Option`, `Prod`, `Sum`, `List`, and user
types with `deriving SmtDatatype`) are reified as datatypes; their constructors and selectors are
function symbols. A type without an instance stays an uninterpreted sort, and the failure message
names it.
-/

set_option autoImplicit false

open LeanQbe.T.Examples.Sundance.Tactic

universe u

/-- `by sundance` with datatypes and without the retry (test only). -/
elab "sundance_dtonly" : tactic =>
  Lean.Elab.Tactic.liftMetaFinishingTactic fun g => do
    let g ← SundanceTactic.negateGoal g
    g.withContext do
    let r ← SundanceTactic.reifyWithNatPreprocess g
    discard <| SundanceTactic.sundanceWith g r (retry := false)

inductive Shape where
  | circle (r : Int)
  | rect (w h : Int)
  | empty
  deriving SmtDatatype

inductive Tree where
  | leaf
  | node (l : Tree) (v : Int) (r : Tree)
  deriving SmtDatatype

inductive NoInst where
  | a | b

/-! ## Library instances -/

theorem option_some_ne_none (x : Option Int) (h : x = some 3) : x ≠ none := by sundance
#assert_sundance_axioms option_some_ne_none

theorem prod_inj (a b : Int) (h : (a, b) = (1, 2)) : a = 1 := by sundance
#assert_sundance_axioms prod_inj

theorem sum_disj (x : Int ⊕ Int) (a b : Int) (h : x = .inl a) : x ≠ .inr b := by sundance
#assert_sundance_axioms sum_disj

theorem option_nested (x : Option (Option Int)) (h : x = some none) : x ≠ some (some 0) := by
  sundance
#assert_sundance_axioms option_nested

/-! ## Derived instances -/

theorem shape_disj (s : Shape) (h : s = .rect 1 2) : s ≠ .circle 1 := by sundance
#assert_sundance_axioms shape_disj

-- Acyclicity of a recursive type.
theorem tree_acyclic (t : Tree) : t ≠ .node t 0 t := by sundance
#assert_sundance_axioms tree_acyclic

theorem tree_inj (l r l' r' : Tree) (v v' : Int) (h : Tree.node l v r = .node l' v' r') :
    v = v' := by sundance
#assert_sundance_axioms tree_inj

/-! ## Lists -/

theorem list_ne_nil (xs : List Int) (h : xs = [1, 2]) : xs ≠ [] := by sundance
#assert_sundance_axioms list_ne_nil

theorem list_acyclic (xs : List Int) : xs ≠ 0 :: xs := by sundance
#assert_sundance_axioms list_acyclic

theorem list_cons_inj (xs ys : List Int) (h : 1 :: xs = 1 :: ys) : xs = ys := by sundance
#assert_sundance_axioms list_cons_inj

theorem list_of_tree (xs : List Tree) (t : Tree) (h : xs = [t]) : xs ≠ [.node t 0 t] := by
  sundance
#assert_sundance_axioms list_of_tree

/-! ## Library datatypes used opaquely with arithmetic -/

-- With datatypes, the solver extends the problem in a way the kernel prefix check rejects;
-- `by sundance` retries with every type as an uninterpreted sort.
theorem r1d (p : Int × Int) (h : p.1 = 3) : p.1 + 1 = 4 := by sundance
#assert_sundance_axioms r1d

theorem r1f (f : Int × Int → Int) (p : Int × Int) (a b : Int) (h : p = (a, b))
    (h2 : f (a, b) < 3) : f p < 4 := by sundance
#assert_sundance_axioms r1f

theorem r1h (o : Option Int) (g : Option Int → Int) (h : g o = 3) : g o + 1 = 4 := by sundance
#assert_sundance_axioms r1h

/-! ## `if-then-else` at a datatype sort -/

theorem ite_dt (c : Bool) (x y : Option Int) (h : x = some 1) (h2 : y = some 1) :
    (if c then x else y) ≠ none := by sundance
#assert_sundance_axioms ite_dt

/-! ## Expected failures: case splits on a datatype

These goals need appended-assertion support (see `asserts.M0`-`M3`, parked). The solver proves
them with datatypes but appends a tester case split `dtTester x C ∨ ¬dtTester x C` to the
problem, which the exact kernel prefix check `checkProbPrefixExtNat` rejects. `by sundance` then
retries without datatypes, where they are satisfiable. -/

structure P2 where
  x : Int
  y : Int
  deriving SmtDatatype

/-- note: retried without datatypes -/
#guard_msgs (substring := true) in
example (p : Int × Int) : p = (p.1, p.2) := by sundance

/-- not accepted by the kernel check `checkProbPrefixExtNat` -/
#guard_msgs (substring := true) in
example (p : Int × Int) : p = (p.1, p.2) := by sundance_dtonly

/-- note: retried without datatypes -/
#guard_msgs (substring := true) in
example (p q : P2) (h1 : p.x = q.x) (h2 : p.y = q.y) : p = q := by sundance

/-- not accepted by the kernel check `checkProbPrefixExtNat` -/
#guard_msgs (substring := true) in
example (p q : P2) (h1 : p.x = q.x) (h2 : p.y = q.y) : p = q := by sundance_dtonly

/-- note: retried without datatypes -/
#guard_msgs (substring := true) in
example (a b c d : Int) (h : Shape.rect a b = .rect c d) : a + b = c + d := by sundance

/-- not accepted by the kernel check `checkProbPrefixExtNat` -/
#guard_msgs (substring := true) in
example (a b c d : Int) (h : Shape.rect a b = .rect c d) : a + b = c + d := by sundance_dtonly

/-! ## Parametric, universe-polymorphic and alias types -/

inductive W (α : Type u) where
  | mk (a : α)
  | e
  deriving SmtDatatype

theorem w_disj (x : W Int) (h : x = .mk 1) : x ≠ .e := by sundance
#assert_sundance_axioms w_disj

structure Pair (α β : Type) where
  a : α
  b : β
  deriving SmtDatatype

theorem pair_inj (p : Pair Int (Option Int)) (h : p = ⟨1, some 2⟩) : p.b ≠ none := by sundance
#assert_sundance_axioms pair_inj

theorem ite_clash (c : Bool) (x : Option Int) (h : (if c then x else none) = some 2) :
    x ≠ none := by sundance
#assert_sundance_axioms ite_clash

-- Natural-number preprocessing, then the retry without datatypes.
theorem nat_retry (p : Int × Int) (n : Nat) (h : p.1 = n) : p.1 + 1 > 0 := by sundance
#assert_sundance_axioms nat_retry

/-! ## Mutual inductives -/

mutual
inductive EvenT where
  | zero
  | succ (o : OddT)
inductive OddT where
  | succ (e : EvenT)
end

deriving instance SmtDatatype for EvenT, OddT

mutual
inductive Expr' where
  | lit (n : Int)
  | neg (e : Expr')
  | blk (s : Stmt)
  deriving SmtDatatype
inductive Stmt where
  | skip
  | ret (e : Expr')
  deriving SmtDatatype
end

theorem even_ne_zero (e : EvenT) (o : OddT) (h : e = .succ o) : e ≠ .zero := by sundance
#assert_sundance_axioms even_ne_zero

theorem odd_acyclic (o : OddT) : o ≠ .succ (.succ o) := by sundance
#assert_sundance_axioms odd_acyclic

theorem expr_stmt_acyclic (e : Expr') (s : Stmt) (h : e = .blk s) (h2 : s = .ret e) : False := by
  sundance
#assert_sundance_axioms expr_stmt_acyclic

theorem expr_inj (a b : Int) (h : Expr'.neg (.lit a) = .neg (.lit b)) : a = b := by sundance
#assert_sundance_axioms expr_inj

mutual
inductive MA (α : Type) where
  | a (x : α)
  | b (y : MB α)
inductive MB (α : Type) where
  | c (z : MA α)
end
deriving instance SmtDatatype for MA, MB

theorem ma_acyclic (x : MA Int) : x ≠ .b (.c x) := by sundance
#assert_sundance_axioms ma_acyclic

/-! ## Satisfiable goals -/

-- Datatype values in counterexamples are constructor terms (`v!k`: an `Int` class without a
-- value in the model).
/--
counterexample:
  xs := [v!
-/
#guard_msgs (substring := true) in
example (xs : List Int) (h : xs ≠ []) : xs = [0] := by sundance

/--
counterexample:
  t := Tree.node Tree.leaf v!
-/
#guard_msgs (substring := true) in
example (t : Tree) (h : t ≠ .leaf) : t = .node .leaf 0 .leaf := by sundance


/-- sundance: the hypotheses and the negated goal are satisfiable -/
#guard_msgs (substring := true) in
example (x : Option Int) : x = none := by sundance

-- A type without `SmtDatatype` instance is an uninterpreted sort.
/-- uninterpreted sorts without `SmtDatatype` instance: NoInst -/
#guard_msgs (substring := true) in
example (x y : NoInst) : x = y := by sundance

-- `Bool` is not listed (it is not a datatype for `by sundance`).
/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment:
2 hypotheses, 8 nodes)
counterexample:
  b := u!3
  true := u!3
  c := u!4
-/
#guard_msgs (whitespace := lax) in
example (b c : Bool) (h : b = true) : b = c := by sundance

-- A selector on another constructor is unconstrained (Lean's `default` is not assumed).
/-- sundance: the hypotheses and the negated goal are satisfiable -/
#guard_msgs (substring := true) in
example : Shape.smtSel_rect_0 (.circle 1) ≠ 0 := by sundance

/-- sundance: the hypotheses and the negated goal are satisfiable -/
#guard_msgs (substring := true) in
example (o : Option Int) (h : o = none) : o.getD 5 ≠ 5 := by sundance

-- A custom `SizeOf` instance: an uninterpreted sort, with its own note.
inductive CS where
  | k (n : Int)
  | z
  deriving SmtDatatype

instance (priority := high) customSz : SizeOf CS := ⟨fun _ => 0⟩

/-- note: uninterpreted sorts with a custom `SizeOf` instance (unsupported by `SmtDatatype`): CS -/
#guard_msgs (substring := true) in
example (x : CS) (h : x = .k 1) : x ≠ .z := by sundance

-- A `SmtDatatype` instance whose constructors do not reduce: an uninterpreted sort, with a note.
structure HQ where
  n : Int
  deriving SmtDatatype

@[irreducible] noncomputable def hiddenHQ : SmtDatatype HQ := inferInstance
attribute [-instance] instSmtDatatypeHQ
noncomputable instance : SmtDatatype HQ := hiddenHQ

theorem hq_congr (x y : HQ) (h : x = y) : x.n = y.n := by sundance
#assert_sundance_axioms hq_congr

/-- note: uninterpreted sorts whose `SmtDatatype` instance could not be read: HQ -/
#guard_msgs (substring := true) in
example (x y : HQ) (h : x.n = y.n) : x = y := by sundance
