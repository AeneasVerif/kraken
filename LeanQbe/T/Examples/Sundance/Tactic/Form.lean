/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Reified goals for `by sundance` (`Sundance/Tactic/Form.lean`)

The Lean-side syntax that the `sundance` tactic reifies hypotheses into, and its semantics.

A reified goal is a hash-consed DAG (`Goal`): a list of `Node`s whose children are indices of
earlier nodes, plus the indices of the asserted nodes (the hypotheses). Sharing is decided once,
by the reifier (pointer equality of maximally shared `Expr`s), so the encoder is a linear map
from nodes to Sundance nodes.

The semantics is *per node*: a `Ctx` assigns a value `c.vals[k]` to every node `k` (the reifier
uses the original Lean subterm), and `Goal.Holds g c` says that every node's value is related to
its children's values by the node's operation (`Node.Holds`) and that every root is true. The
tactic proves it by `⟨⟨p₀, p₁, …, trivial⟩, ⟨h₁, …, trivial⟩⟩`, where `pₖ` is `rfl` (or a small
local rewrite such as `Int.mul_comm a k`) and `hᵢ` are the hypotheses. The kernel therefore checks
each shared node once, with `O(log n)` lookups (`Lean.RArray`), and never re-evaluates the
denotation of a shared subterm.

* `Srt`: `bool` (denoting `Prop`), `int` (`Int`), uninterpreted sorts `usort j` (`UTab`),
  fixed-width bitvectors `bv w` (`BitVec w`), and datatypes `dt j` (carrier `UTab` slot `j`,
  declared in `Goal.dts`).
* `Node`: the operations; `atom s` is an unconstrained node of sort `s`, `app f args` applies the
  `f`-th function symbol (`Goal.funs`, `Ctx.funs`). `ite s c a b` holds when its value equals
  `a` if `c` holds and `b` otherwise; stating this as two implications avoids fixing a
  `Decidable` instance, so `ite_eq_left`/`ite_eq_right` prove it for any instance.
* `Ctx`: carriers of the uninterpreted sorts (with inhabitants), values of the function symbols,
  and the node values. Lookups at the wrong sort or out of range return defaults, so everything
  is total.

This file fixes the interface shared by the encoder (`Encode*.lean`), the final refutation
theorem (`Refute.lean`) and the tactic front end; it imports nothing from Sundance.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Tactic

@[expose] public section

/-- Goal sorts. -/
inductive Srt where
  | bool
  | int
  | usort (j : Nat)
  | bv (w : Nat)
  /-- An algebraic datatype; its carrier is uninterpreted-sort slot `j` (see `Goal.dts`). -/
  | dt (j : Nat)
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Carrier of a sort, given carriers `U` of the uninterpreted sorts. -/
abbrev Srt.carrier (U : Nat → Type) : Srt → Type
  | .bool => Prop
  | .int => Int
  | .usort j => U j
  | .bv w => BitVec w
  | .dt j => U j

/-- Signature of a function symbol: argument sorts and result sort. -/
structure FnSig where
  args : List Srt
  ret : Srt
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Curried carrier of a function with arguments `args` and result `ret`. -/
abbrev FnSig.funCarrier (U : Nat → Type) : List Srt → Srt → Type
  | [], r => r.carrier U
  | a :: as, r => a.carrier U → FnSig.funCarrier U as r

/-- Semantic value of a symbol of signature `sig`. -/
abbrev FnSig.Val (U : Nat → Type) (sig : FnSig) : Type :=
  FnSig.funCarrier U sig.args sig.ret

mutual
/-- A term under quantifiers (a tree). Bound variables are de Bruijn *levels* (`bvar 0` is the
outermost bound variable); closed subterms are ground nodes `gnd k` of the enclosing `Goal`. -/
inductive QTerm where
  | gnd (k : Nat)
  | bvar (i : Nat)
  | app (f : Nat) (args : QArgs)
  | not (a : QTerm)
  | and (a b : QTerm)
  | or (a b : QTerm)
  | imp (a b : QTerm)
  | iff (a b : QTerm)
  | eq (s : Srt) (a b : QTerm)
  | add (a b : QTerm)
  | sub (a b : QTerm)
  | neg (a : QTerm)
  | mulLit (k : Int) (a : QTerm)
  | le (a b : QTerm)
  | lt (a b : QTerm)
  /-- `∀` over variables of sorts `ss` (the next levels). -/
  | qall (ss : List Srt) (body : QTerm)
  /-- `∃` over variables of sorts `ss` (the next levels). -/
  | qex (ss : List Srt) (body : QTerm)
/-- Argument lists of `QTerm.app`. -/
inductive QArgs where
  | nil
  | cons (a : QTerm) (as : QArgs)
end

deriving instance DecidableEq, Repr, Inhabited, Hashable for QTerm, QArgs

/-- One DAG node. Children are indices of earlier nodes of the same `Goal`. -/
inductive Node where
  /-- An unconstrained value of sort `s` (an atom of the goal). -/
  | atom (s : Srt)
  /-- Function symbol `f` (signature `Goal.funs[f]`) applied to the nodes `args`. -/
  | app (f : Nat) (args : List Nat)
  | tt
  | ff
  | not (a : Nat)
  | and (a b : Nat)
  | or (a b : Nat)
  | imp (a b : Nat)
  | iff (a b : Nat)
  /-- Equality at a non-`bool` sort `s` (use `iff` for `Prop`). -/
  | eq (s : Srt) (a b : Nat)
  | intLit (k : Int)
  | add (a b : Nat)
  | sub (a b : Nat)
  | neg (a : Nat)
  /-- Multiplication by an integer literal (the fragment is linear). -/
  | mulLit (k : Int) (a : Nat)
  | le (a b : Nat)
  | lt (a b : Nat)
  | bvLit (w val : Nat)
  | bvnot (w a : Nat)
  | bvneg (w a : Nat)
  | bvand (w a b : Nat)
  | bvor (w a b : Nat)
  | bvxor (w a b : Nat)
  | bvadd (w a b : Nat)
  | bvsub (w a b : Nat)
  | bvmul (w a b : Nat)
  | bvudiv (w a b : Nat)
  | bvurem (w a b : Nat)
  | bvsdiv (w a b : Nat)
  | bvsrem (w a b : Nat)
  | bvsmod (w a b : Nat)
  | bvshl (w a b : Nat)
  | bvlshr (w a b : Nat)
  | bvashr (w a b : Nat)
  | bvconcat (w₁ w₂ a b : Nat)
  | bvult (w a b : Nat)
  | bvule (w a b : Nat)
  | bvslt (w a b : Nat)
  | bvsle (w a b : Nat)
  /-- `if c then a else b` at sort `s` (`c` a `bool` node). -/
  | ite (s : Srt) (c a b : Nat)
  /-- `∀ x₁ … xₙ, body` with `xᵢ` of sort `ss[i]` (a closed formula). `pos`/`neg`: whether the
  node may occur positively/negatively below the roots. They select which axioms the encoder
  emits and affect completeness only: soundness holds for every value. -/
  | qall (pos neg : Bool) (ss : List Srt) (body : QTerm)
  /-- `∃ x₁ … xₙ, body` with `xᵢ` of sort `ss[i]` (a closed formula), with polarity hints as for
  `qall`. -/
  | qex (pos neg : Bool) (ss : List Srt) (body : QTerm)
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- A datatype constructor: function symbol `fn` of the goal with argument sorts `args`, and one
selector function symbol per argument. -/
structure CtorSpec where
  fn : Nat
  args : List Srt
  sels : List Nat
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- A datatype declaration for the sort `.dt slot`. -/
structure DtSpec where
  slot : Nat
  ctors : List CtorSpec
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- A reified goal: a hash-consed DAG of nodes and the asserted (root) nodes.

Conventions established by the reifier (the encoder may check them and fail otherwise):
node `0` is `tt`, node `1` is `ff`, every child index is smaller than its parent's index,
no two nodes are equal, and `srts.get k` is the sort of node `k` (a lookup hint so that the
encoder can check the sorts of children in `O(log n)`; the semantics does not use it). -/
structure Goal where
  /-- Signatures of the function symbols. -/
  funs : List FnSig
  /-- The nodes, in topological order. -/
  nodes : List Node
  /-- Sort of every node. -/
  srts : Lean.RArray Srt
  /-- Asserted nodes (the reified hypotheses). -/
  roots : List Nat
  /-- Declared `BitVec` widths (in sort-table order after uninterpreted sorts). -/
  bvWidths : List Nat := []
  /-- Datatype declarations (constructors and selectors are function symbols of `funs`). -/
  dts : List DtSpec := []

/-- Carriers of the uninterpreted sorts, each with an inhabitant. -/
abbrev UTab := List (Σ α : Type, α)

/-- Carrier of uninterpreted sort `j` (`PUnit` past the end of the table). -/
abbrev UTab.U (tab : UTab) (j : Nat) : Type :=
  (tab.getD j ⟨PUnit, PUnit.unit⟩).1

/-- The inhabitant of uninterpreted sort `j`. -/
def UTab.dflt (tab : UTab) (j : Nat) : tab.U j :=
  (tab.getD j ⟨PUnit, PUnit.unit⟩).2

/-- Default value of a sort. -/
def Srt.dflt (tab : UTab) : (s : Srt) → s.carrier tab.U
  | .bool => False
  | .int => 0
  | .usort j => tab.dflt j
  | .bv w => 0#w
  | .dt j => tab.dflt j

/-- Default (constant) function of a signature. -/
def FnSig.dfltFun (tab : UTab) : (args : List Srt) → (r : Srt) → FnSig.funCarrier tab.U args r
  | [], r => r.dflt tab
  | _ :: as, r => fun _ => FnSig.dfltFun tab as r

/-- A sorted value. -/
abbrev SVal (U : Nat → Type) : Type := Σ s : Srt, s.carrier U

/-- Interpretation of a reified goal: uninterpreted sorts, function symbols, node values. -/
structure Ctx where
  sorts : UTab
  funs : List (Σ sig : FnSig, sig.Val sorts.U)
  vals : Lean.RArray (SVal sorts.U)

/-- Value of node `k` at sort `s` (the default if node `k` has another sort). -/
def Ctx.get (c : Ctx) (k : Nat) (s : Srt) : s.carrier c.sorts.U :=
  match c.vals.get k with
  | ⟨s', v⟩ => if h : s' = s then h ▸ v else s.dflt c.sorts

/-- Value of function symbol `f` at signature `sig`: its table entry if the signatures agree,
else the default function. -/
def Ctx.funVal (c : Ctx) (f : Nat) (sig : FnSig) : sig.Val c.sorts.U :=
  match c.funs[f]? with
  | some ⟨sig', v⟩ => if h : sig' = sig then h ▸ v else FnSig.dfltFun c.sorts sig.args sig.ret
  | none => FnSig.dfltFun c.sorts sig.args sig.ret

/-- Apply a curried function to the values of the nodes `args` (defaults for missing ones). -/
def Ctx.applyArgs (c : Ctx) {r : Srt} : (ss : List Srt) → List Nat →
    FnSig.funCarrier c.sorts.U ss r → r.carrier c.sorts.U
  | [], _, v => v
  | s :: ss, a :: as, v => c.applyArgs ss as (v (c.get a s))
  | s :: ss, [], v => c.applyArgs ss [] (v (s.dflt c.sorts))

/-- Value of bound variable `i` of `env` at sort `s` (the default at another sort or past the
end). -/
def UTab.envGet (tab : UTab) (env : List (SVal tab.U)) (i : Nat) (s : Srt) : s.carrier tab.U :=
  match env[i]? with
  | some ⟨s', v⟩ => if h : s' = s then h ▸ v else s.dflt tab
  | none => s.dflt tab

/-- `∀` over values of the sorts `ss`, appended to `env`, curried. -/
def UTab.qAll (tab : UTab) : List Srt → (List (SVal tab.U) → Prop) → List (SVal tab.U) → Prop
  | [], P, env => P env
  | s :: ss, P, env => ∀ x : s.carrier tab.U, tab.qAll ss P (env ++ [⟨s, x⟩])

/-- `∃` over values of the sorts `ss`, appended to `env`, curried. -/
def UTab.qEx (tab : UTab) : List Srt → (List (SVal tab.U) → Prop) → List (SVal tab.U) → Prop
  | [], P, env => P env
  | s :: ss, P, env => ∃ x : s.carrier tab.U, tab.qEx ss P (env ++ [⟨s, x⟩])

mutual

/-- Value at sort `s` of the term `t` under the bound-variable values `env` (the default if `t`
has another sort). -/
def QTerm.eval (c : Ctx) (funs : List FnSig) (env : List (SVal c.sorts.U)) :
    (s : Srt) → QTerm → s.carrier c.sorts.U
  | s, .gnd k => c.get k s
  | s, .bvar i => c.sorts.envGet env i s
  | s, .app f args =>
    if h : (funs.getD f default).ret = s then
      h ▸ QTerm.evalArgs c funs env (funs.getD f default).args args
        (c.funVal f (funs.getD f default))
    else s.dflt c.sorts
  | .bool, .not a => ¬ QTerm.eval c funs env .bool a
  | .bool, .and a b => QTerm.eval c funs env .bool a ∧ QTerm.eval c funs env .bool b
  | .bool, .or a b => QTerm.eval c funs env .bool a ∨ QTerm.eval c funs env .bool b
  | .bool, .imp a b => QTerm.eval c funs env .bool a → QTerm.eval c funs env .bool b
  | .bool, .iff a b => (QTerm.eval c funs env .bool a ↔ QTerm.eval c funs env .bool b)
  | .bool, .eq s a b => QTerm.eval c funs env s a = QTerm.eval c funs env s b
  | .int, .add a b => QTerm.eval c funs env .int a + QTerm.eval c funs env .int b
  | .int, .sub a b => QTerm.eval c funs env .int a - QTerm.eval c funs env .int b
  | .int, .neg a => - QTerm.eval c funs env .int a
  | .int, .mulLit z a => z * QTerm.eval c funs env .int a
  | .bool, .le a b => QTerm.eval c funs env .int a ≤ QTerm.eval c funs env .int b
  | .bool, .lt a b => QTerm.eval c funs env .int a < QTerm.eval c funs env .int b
  | .bool, .qall ss b => c.sorts.qAll ss (fun env' => QTerm.eval c funs env' .bool b) env
  | .bool, .qex ss b => c.sorts.qEx ss (fun env' => QTerm.eval c funs env' .bool b) env
  | s, _ => s.dflt c.sorts
  termination_by structural _ t => t

/-- Apply a curried function to the values of the terms `args` (as `Ctx.applyArgs`). -/
def QTerm.evalArgs (c : Ctx) (funs : List FnSig) (env : List (SVal c.sorts.U)) {r : Srt} :
    (ss : List Srt) → QArgs → FnSig.funCarrier c.sorts.U ss r → r.carrier c.sorts.U
  | [], _, v => v
  | s :: ss, .cons a as, v => QTerm.evalArgs c funs env ss as (v (QTerm.eval c funs env s a))
  | s :: ss, .nil, v => c.applyArgs (s :: ss) [] v
  termination_by structural _ as => as

end

/-- Node `k`, carrying operation `n`, is consistent with its children in `c`. -/
def Node.Holds (c : Ctx) (funs : List FnSig) (k : Nat) : Node → Prop
  | .atom _ => True
  | .app f args =>
    c.get k (funs.getD f default).ret =
      c.applyArgs (funs.getD f default).args args (c.funVal f (funs.getD f default))
  | .tt => c.get k .bool = True
  | .ff => c.get k .bool = False
  | .not a => c.get k .bool = ¬ c.get a .bool
  | .and a b => c.get k .bool = (c.get a .bool ∧ c.get b .bool)
  | .or a b => c.get k .bool = (c.get a .bool ∨ c.get b .bool)
  | .imp a b => c.get k .bool = (c.get a .bool → c.get b .bool)
  | .iff a b => c.get k .bool = (c.get a .bool ↔ c.get b .bool)
  | .eq s a b => c.get k .bool = (c.get a s = c.get b s)
  | .intLit z => c.get k .int = z
  | .add a b => c.get k .int = c.get a .int + c.get b .int
  | .sub a b => c.get k .int = c.get a .int - c.get b .int
  | .neg a => c.get k .int = - c.get a .int
  | .mulLit z a => c.get k .int = z * c.get a .int
  | .le a b => c.get k .bool = (c.get a .int ≤ c.get b .int)
  | .lt a b => c.get k .bool = (c.get a .int < c.get b .int)
  | .bvLit w val => c.get k (.bv w) = BitVec.ofNat w val
  | .bvnot w a => c.get k (.bv w) = ~~~ c.get a (.bv w)
  | .bvneg w a => c.get k (.bv w) = - c.get a (.bv w)
  | .bvand w a b => c.get k (.bv w) = (c.get a (.bv w) &&& c.get b (.bv w))
  | .bvor w a b => c.get k (.bv w) = (c.get a (.bv w) ||| c.get b (.bv w))
  | .bvxor w a b => c.get k (.bv w) = (c.get a (.bv w) ^^^ c.get b (.bv w))
  | .bvadd w a b => c.get k (.bv w) = c.get a (.bv w) + c.get b (.bv w)
  | .bvsub w a b => c.get k (.bv w) = c.get a (.bv w) - c.get b (.bv w)
  | .bvmul w a b => c.get k (.bv w) = c.get a (.bv w) * c.get b (.bv w)
  | .bvudiv w a b => c.get k (.bv w) = BitVec.smtUDiv (c.get a (.bv w)) (c.get b (.bv w))
  | .bvurem w a b => c.get k (.bv w) = BitVec.umod (c.get a (.bv w)) (c.get b (.bv w))
  | .bvsdiv w a b => c.get k (.bv w) = BitVec.smtSDiv (c.get a (.bv w)) (c.get b (.bv w))
  | .bvsrem w a b => c.get k (.bv w) = BitVec.srem (c.get a (.bv w)) (c.get b (.bv w))
  | .bvsmod w a b => c.get k (.bv w) = BitVec.smod (c.get a (.bv w)) (c.get b (.bv w))
  | .bvshl w a b => c.get k (.bv w) = (c.get a (.bv w) <<< (c.get b (.bv w)).toNat)
  | .bvlshr w a b => c.get k (.bv w) = (c.get a (.bv w) >>> (c.get b (.bv w)).toNat)
  | .bvashr w a b => c.get k (.bv w) = (c.get a (.bv w)).sshiftRight (c.get b (.bv w)).toNat
  | .bvconcat w₁ w₂ a b => c.get k (.bv (w₁ + w₂)) = c.get a (.bv w₁) ++ c.get b (.bv w₂)
  | .bvult w a b => c.get k .bool = ((c.get a (.bv w)).ult (c.get b (.bv w)) = true)
  | .bvule w a b => c.get k .bool = ((c.get a (.bv w)).ule (c.get b (.bv w)) = true)
  | .bvslt w a b => c.get k .bool = ((c.get a (.bv w)).slt (c.get b (.bv w)) = true)
  | .bvsle w a b => c.get k .bool = ((c.get a (.bv w)).sle (c.get b (.bv w)) = true)
  | .ite s p a b =>
    (c.get p .bool → c.get k s = c.get a s) ∧ (¬ c.get p .bool → c.get k s = c.get b s)
  | .qall _ _ ss b => c.get k .bool = c.sorts.qAll ss (fun env => b.eval c funs env .bool) []
  | .qex _ _ ss b => c.get k .bool = c.sorts.qEx ss (fun env => b.eval c funs env .bool) []

/-- Nodes `k, k+1, …` (the list `ns`) are all consistent, as a right-nested conjunction. -/
def NodesHold (c : Ctx) (funs : List FnSig) : Nat → List Node → Prop
  | _, [] => True
  | k, n :: ns => n.Holds c funs k ∧ NodesHold c funs (k + 1) ns

/-- All root nodes are true, as a right-nested conjunction. -/
def RootsHold (c : Ctx) : List Nat → Prop
  | [] => True
  | r :: rs => c.get r .bool ∧ RootsHold c rs

/-- `c` is a model of the reified goal `g`: all nodes are consistent and all roots hold. -/
def Goal.Holds (g : Goal) (c : Ctx) : Prop :=
  NodesHold c g.funs 0 g.nodes ∧ RootsHold c g.roots

end

end LeanQbe.T.Examples.Sundance.Tactic
