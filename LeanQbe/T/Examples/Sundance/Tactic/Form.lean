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
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option backward.match.sparseCases false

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
  deriving DecidableEq, Inhabited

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
  deriving DecidableEq, Inhabited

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

instance : Inhabited QTerm := ⟨.gnd 0⟩
instance : Inhabited QArgs := ⟨.nil⟩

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

instance : Inhabited Node := ⟨.tt⟩

/-- A datatype constructor: function symbol `fn` of the goal with argument sorts `args`, and one
selector function symbol per argument. -/
structure CtorSpec where
  fn : Nat
  args : List Srt
  sels : List Nat
  deriving Inhabited

/-- A datatype declaration for the sort `.dt slot`. -/
structure DtSpec where
  slot : Nat
  ctors : List CtorSpec
  deriving Inhabited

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
noncomputable def QTerm.eval (c : Ctx) (funs : List FnSig) (env : List (SVal c.sorts.U)) :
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
noncomputable def QTerm.evalArgs (c : Ctx) (funs : List FnSig) (env : List (SVal c.sorts.U))
    {r : Srt} :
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

/-! ## Non-exposed `O(N)` `DecidableEq`, `BEq`, `Hashable`, and `Repr` instances -/

public section

deriving instance Repr, Hashable for Srt
deriving instance Repr, Hashable for FnSig
deriving instance DecidableEq, Repr, Hashable for CtorSpec
deriving instance DecidableEq, Repr, Hashable for DtSpec

private abbrev QKey := (Nat × Nat × Int) × (Srt × List Srt)

private theorem beq_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with | true => rfl | false => exact Bool.noConfusion h

private theorem beq_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with | true => exact h | false => exact Bool.noConfusion h

private def QTerm.qkey : QTerm → QKey
  | .gnd k => ((0, k, 0), (.bool, []))
  | .bvar i => ((1, i, 0), (.bool, []))
  | .app f _ => ((2, f, 0), (.bool, []))
  | .not _ => ((3, 0, 0), (.bool, []))
  | .and _ _ => ((4, 0, 0), (.bool, []))
  | .or _ _ => ((5, 0, 0), (.bool, []))
  | .imp _ _ => ((6, 0, 0), (.bool, []))
  | .iff _ _ => ((7, 0, 0), (.bool, []))
  | .eq s _ _ => ((8, 0, 0), (s, []))
  | .add _ _ => ((9, 0, 0), (.bool, []))
  | .sub _ _ => ((10, 0, 0), (.bool, []))
  | .neg _ => ((11, 0, 0), (.bool, []))
  | .mulLit k _ => ((12, 0, k), (.bool, []))
  | .le _ _ => ((13, 0, 0), (.bool, []))
  | .lt _ _ => ((14, 0, 0), (.bool, []))
  | .qall ss _ => ((15, 0, 0), (.bool, ss))
  | .qex ss _ => ((16, 0, 0), (.bool, ss))

private def QTerm.c0? : QTerm → Option QTerm
  | .not a | .and a _ | .or a _ | .imp a _ | .iff a _ | .eq _ a _ | .add a _ | .sub a _
  | .neg a | .mulLit _ a | .le a _ | .lt a _ | .qall _ a | .qex _ a => some a
  | _ => none

private def QTerm.c1? : QTerm → Option QTerm
  | .and _ b | .or _ b | .imp _ b | .iff _ b | .eq _ _ b | .add _ b | .sub _ b
  | .le _ b | .lt _ b => some b
  | _ => none

private def QTerm.qa? : QTerm → Option QArgs
  | .app _ args => some args
  | _ => none

private noncomputable def QTerm.ofView (k : QKey)
    (c0 c1 : Option QTerm) (qa : Option QArgs) : Option QTerm :=
  let ((tag, n0, z0), (s0, ss)) := k
  (([
    some (.gnd n0), some (.bvar n0), qa.map (.app n0), c0.map .not,
    c0.bind (fun a => c1.map (.and a)), c0.bind (fun a => c1.map (.or a)),
    c0.bind (fun a => c1.map (.imp a)), c0.bind (fun a => c1.map (.iff a)),
    c0.bind (fun a => c1.map (.eq s0 a)), c0.bind (fun a => c1.map (.add a)),
    c0.bind (fun a => c1.map (.sub a)), c0.map .neg, c0.map (.mulLit z0),
    c0.bind (fun a => c1.map (.le a)), c0.bind (fun a => c1.map (.lt a)),
    c0.map (.qall ss), c0.map (.qex ss)
  ] : List (Option QTerm))[tag]?).join

private theorem QTerm.ofView_self (t : QTerm) :
    QTerm.ofView t.qkey t.c0? t.c1? t.qa? = some t := by
  cases t <;> rfl

mutual

private def QTerm.beqAux (a b : QTerm) : Bool :=
  (a.qkey == b.qkey) &&
    match a with
    | .gnd _ | .bvar _ => true
    | .app _ args => match b.qa? with | some args' => QArgs.beqAux args args' | none => false
    | .not x | .neg x | .mulLit _ x | .qall _ x | .qex _ x =>
      match b.c0? with | some x' => QTerm.beqAux x x' | none => false
    | .and x y | .or x y | .imp x y | .iff x y | .eq _ x y
    | .add x y | .sub x y | .le x y | .lt x y =>
      match b.c0?, b.c1? with
      | some x', some y' => QTerm.beqAux x x' && QTerm.beqAux y y'
      | _, _ => false
termination_by structural a

private def QArgs.beqAux : QArgs → QArgs → Bool
  | .nil, .nil => true
  | .cons a as, .cons b bs => QTerm.beqAux a b && QArgs.beqAux as bs
  | _, _ => false
termination_by structural a => a

end

public def QTerm.beq (a b : QTerm) : Bool := QTerm.beqAux a b
public def QArgs.beq (a b : QArgs) : Bool := QArgs.beqAux a b

private theorem QTerm.eq_of_beq_nullary {a b : QTerm}
    (hk : (a.qkey == b.qkey) = true)
    (hview : QTerm.ofView a.qkey b.c0? b.c1? b.qa? = some a) : a = b := by
  have h1 : a.qkey = b.qkey := LawfulBEq.eq_of_beq hk
  have hb := QTerm.ofView_self b
  rw [← h1, hview] at hb
  exact Option.some.inj hb

private theorem QTerm.eq_of_beq_unary {a b x : QTerm}
    (hk : (a.qkey == b.qkey) = true)
    (hsub : (match b.c0? with | some x' => QTerm.beqAux x x' | none => false) = true)
    (ih : ∀ y, QTerm.beqAux x y = true → x = y)
    (hview : QTerm.ofView a.qkey (some x) b.c1? b.qa? = some a) : a = b := by
  have h1 : a.qkey = b.qkey := LawfulBEq.eq_of_beq hk
  have hb := QTerm.ofView_self b
  rcases hc0 : b.c0? with _ | x'
  · rw [hc0] at hsub; exact Bool.noConfusion hsub
  · rw [hc0] at hsub
    have heq := ih x' hsub
    rw [← h1, hc0, ← heq, hview] at hb
    exact Option.some.inj hb

private theorem QTerm.eq_of_beq_binary {a b x y : QTerm}
    (hk : (a.qkey == b.qkey) = true)
    (hsub : (match b.c0?, b.c1? with
      | some x', some y' => QTerm.beqAux x x' && QTerm.beqAux y y'
      | _, _ => false) = true)
    (ihx : ∀ x', QTerm.beqAux x x' = true → x = x')
    (ihy : ∀ y', QTerm.beqAux y y' = true → y = y')
    (hview : QTerm.ofView a.qkey (some x) (some y) b.qa? = some a) : a = b := by
  have h1 : a.qkey = b.qkey := LawfulBEq.eq_of_beq hk
  have hb := QTerm.ofView_self b
  rcases hc0 : b.c0? with _ | x'
  · rw [hc0] at hsub; exact Bool.noConfusion hsub
  · rcases hc1 : b.c1? with _ | y'
    · rw [hc0, hc1] at hsub; exact Bool.noConfusion hsub
    · rw [hc0, hc1] at hsub
      have hx := ihx x' (beq_and_left hsub)
      have hy := ihy y' (beq_and_right hsub)
      rw [← h1, hc0, hc1, ← hx, ← hy, hview] at hb
      exact Option.some.inj hb

private theorem QTerm.eq_of_beqAux : ∀ {a b : QTerm}, QTerm.beqAux a b = true → a = b := by
  intro a
  induction a using QTerm.rec
    (motive_2 := fun as => ∀ bs, QArgs.beqAux as bs = true → as = bs) with
  | gnd _ | bvar _ =>
    intro b h
    exact QTerm.eq_of_beq_nullary (beq_and_left h) rfl
  | app _ _ ih =>
    intro b h
    have h1 : (QTerm.app _ _).qkey = b.qkey := LawfulBEq.eq_of_beq (beq_and_left h)
    have h2 := beq_and_right h
    have hb := QTerm.ofView_self b
    rcases hqa : b.qa? with _ | args'
    · rw [hqa] at h2; exact Bool.noConfusion h2
    · rw [hqa] at h2; have heq := ih args' h2
      rw [← h1, hqa, ← heq] at hb; exact Option.some.inj hb
  | not _ ih | neg _ ih | mulLit _ _ ih | qall _ _ ih | qex _ _ ih =>
    intro b h
    exact QTerm.eq_of_beq_unary (beq_and_left h) (beq_and_right h) (fun y => ih (b := y)) rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 | iff _ _ ih1 ih2 | eq _ _ _ ih1 ih2
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | le _ _ ih1 ih2 | lt _ _ ih1 ih2 =>
    intro b h
    exact QTerm.eq_of_beq_binary (beq_and_left h) (beq_and_right h)
      (fun y => ih1 (b := y)) (fun y => ih2 (b := y)) rfl
  | nil bs h =>
    cases bs <;> first | rfl | exact Bool.noConfusion h
  | cons _ _ iha ihas bs h =>
    cases bs with
    | nil => exact Bool.noConfusion h
    | cons _ _ =>
      rw [iha (beq_and_left h), ihas _ (beq_and_right h)]

private theorem QArgs.eq_of_beqAux : ∀ {a b : QArgs}, QArgs.beqAux a b = true → a = b
  | .nil, .nil, _ => rfl
  | .nil, .cons _ _, h => Bool.noConfusion h
  | .cons _ _, .nil, h => Bool.noConfusion h
  | .cons _ _, .cons _ _, h => by
    rw [QTerm.eq_of_beqAux (beq_and_left h), QArgs.eq_of_beqAux (beq_and_right h)]

private theorem QTerm.beqAux_self (a : QTerm) : QTerm.beqAux a a = true := by
  induction a using QTerm.rec (motive_2 := fun as => QArgs.beqAux as as = true) with
  | gnd _ | bvar _ =>
    change ((_ == _) && true) = true; rw [beq_self_eq_true]; rfl
  | app _ args ih =>
    change ((_ == _) && QArgs.beqAux args args) = true; rw [beq_self_eq_true, ih]; rfl
  | not x ih | neg x ih | mulLit _ x ih | qall _ x ih | qex _ x ih =>
    change ((_ == _) && QTerm.beqAux x x) = true; rw [beq_self_eq_true, ih]; rfl
  | and x y ih1 ih2 | or x y ih1 ih2 | imp x y ih1 ih2 | iff x y ih1 ih2
  | eq _ x y ih1 ih2 | add x y ih1 ih2 | sub x y ih1 ih2 | le x y ih1 ih2 | lt x y ih1 ih2 =>
    change ((_ == _) && (QTerm.beqAux x x && QTerm.beqAux y y)) = true
    rw [beq_self_eq_true, ih1, ih2]; rfl
  | nil => rfl
  | cons x xs ih1 ih2 =>
    change (QTerm.beqAux x x && QArgs.beqAux xs xs) = true
    rw [ih1, ih2]; rfl

private theorem QArgs.beqAux_self : ∀ a : QArgs, QArgs.beqAux a a = true
  | .nil => rfl
  | .cons x xs => by
    change (_ && _) = true
    rw [QTerm.beqAux_self x, QArgs.beqAux_self xs]; rfl

public def QTerm.decEq (a b : QTerm) : Decidable (a = b) :=
  if h : QTerm.beqAux a b = true then isTrue (QTerm.eq_of_beqAux h)
  else isFalse (fun hEq => h (by subst hEq; exact QTerm.beqAux_self a))

public def QArgs.decEq (a b : QArgs) : Decidable (a = b) :=
  if h : QArgs.beqAux a b = true then isTrue (QArgs.eq_of_beqAux h)
  else isFalse (fun hEq => h (by subst hEq; exact QArgs.beqAux_self a))

public instance : DecidableEq QTerm := QTerm.decEq
public instance : DecidableEq QArgs := QArgs.decEq
public instance : BEq QTerm := ⟨QTerm.beq⟩
public instance : BEq QArgs := ⟨QArgs.beq⟩
public instance : LawfulBEq QTerm where
  eq_of_beq h := QTerm.eq_of_beqAux h
  rfl := QTerm.beqAux_self _
public instance : LawfulBEq QArgs where
  eq_of_beq h := QArgs.eq_of_beqAux h
  rfl := QArgs.beqAux_self _

mutual

private def QTerm.hashAux (t : QTerm) : UInt64 :=
  let kh := hash t.qkey
  match t with
  | .gnd _ | .bvar _ => kh
  | .app _ args => mixHash kh (QArgs.hashAux args)
  | .not a | .neg a | .mulLit _ a | .qall _ a | .qex _ a => mixHash kh (QTerm.hashAux a)
  | .and a b | .or a b | .imp a b | .iff a b | .eq _ a b
  | .add a b | .sub a b | .le a b | .lt a b =>
    mixHash kh (mixHash (QTerm.hashAux a) (QTerm.hashAux b))
termination_by structural t

private def QArgs.hashAux : QArgs → UInt64
  | .nil => 7
  | .cons a as => mixHash (QTerm.hashAux a) (QArgs.hashAux as)
termination_by structural a => a

end

public def QTerm.hash (t : QTerm) : UInt64 := QTerm.hashAux t
public def QArgs.hash (a : QArgs) : UInt64 := QArgs.hashAux a
public instance : Hashable QTerm := ⟨QTerm.hash⟩
public instance : Hashable QArgs := ⟨QArgs.hash⟩

private def qtermNamesArr : Array String :=
  ("gnd,bvar,app,not,and,or,imp,iff,eq,add,sub,neg,mulLit,le,lt,qall,qex".splitOn ",").toArray

private def fmtApp (pfx nm : String) (args : List Std.Format) (prec : Nat) : Std.Format :=
  let head := Std.Format.text (pfx ++ nm)
  if args.isEmpty then head
  else Repr.addAppParen (Std.Format.group (Std.Format.nest 2
    (Std.Format.joinSep (head :: args) Std.Format.line))) prec

mutual

private def QTerm.reprPrecAux (t : QTerm) (prec : Nat) : Std.Format :=
  let nm := qtermNamesArr.getD t.qkey.1.1 "?"
  let pfx := "LeanQbe.T.Examples.Sundance.Tactic.QTerm."
  let args : List Std.Format :=
    match t with
    | .gnd n | .bvar n => [reprArg n]
    | .app f as => [reprArg f, QArgs.reprPrecAux as max_prec]
    | .not a | .neg a => [QTerm.reprPrecAux a max_prec]
    | .mulLit z a => [reprArg z, QTerm.reprPrecAux a max_prec]
    | .qall ss a | .qex ss a => [reprArg ss, QTerm.reprPrecAux a max_prec]
    | .eq s a b => [reprArg s, QTerm.reprPrecAux a max_prec, QTerm.reprPrecAux b max_prec]
    | .and a b | .or a b | .imp a b | .iff a b
    | .add a b | .sub a b | .le a b | .lt a b =>
      [QTerm.reprPrecAux a max_prec, QTerm.reprPrecAux b max_prec]
  fmtApp pfx nm args prec
termination_by structural t

private def QArgs.reprPrecAux (as : QArgs) (prec : Nat) : Std.Format :=
  match as with
  | .nil => Std.Format.text "LeanQbe.T.Examples.Sundance.Tactic.QArgs.nil"
  | .cons a rest =>
    fmtApp "LeanQbe.T.Examples.Sundance.Tactic.QArgs." "cons"
      [QTerm.reprPrecAux a max_prec, QArgs.reprPrecAux rest max_prec] prec
termination_by structural as

end

public def QTerm.reprPrec (t : QTerm) (prec : Nat) : Std.Format := QTerm.reprPrecAux t prec
public def QArgs.reprPrec (as : QArgs) (prec : Nat) : Std.Format := QArgs.reprPrecAux as prec
public instance : Repr QTerm := ⟨QTerm.reprPrec⟩
public instance : Repr QArgs := ⟨QArgs.reprPrec⟩

private abbrev NodeKey :=
  ((Nat × Nat × Nat) × (Nat × Nat × Int)) ×
  ((Srt × List Nat × Bool) × (Bool × List Srt × Option QTerm))

@[noinline] private def mkNK (tag : Nat) (n0 n1 n2 n3 : Nat := 0) (z0 : Int := 0)
    (s0 : Srt := .bool) (ns : List Nat := []) (b0 b1 : Bool := false)
    (ss : List Srt := []) (qt : Option QTerm := none) : NodeKey :=
  (((tag, n0, n1), (n2, n3, z0)), ((s0, ns, b0), (b1, ss, qt)))

@[noinline] private def nk1 (tag n0 : Nat) : NodeKey :=
  (((tag, n0, 0), (0, 0, 0)), ((.bool, [], false), (false, [], none)))
@[noinline] private def nk2 (tag n0 n1 : Nat) : NodeKey :=
  (((tag, n0, n1), (0, 0, 0)), ((.bool, [], false), (false, [], none)))
@[noinline] private def nk3 (tag n0 n1 n2 : Nat) : NodeKey :=
  (((tag, n0, n1), (n2, 0, 0)), ((.bool, [], false), (false, [], none)))

private def Node.toKey (n : Node) : NodeKey :=
  Node.casesOn (motive := fun _ => NodeKey) n
    (fun x0 => mkNK 0 (s0 := x0)) (fun x0 x1 => mkNK 1 (n0 := x0) (ns := x1))
    (mkNK 2) (mkNK 3) (nk1 4) (nk2 5) (nk2 6) (nk2 7) (nk2 8)
    (fun x0 x1 x2 => mkNK 9 (s0 := x0) (n0 := x1) (n1 := x2))
    (fun x0 => mkNK 10 (z0 := x0)) (nk2 11) (nk2 12) (nk1 13)
    (fun x0 x1 => mkNK 14 (z0 := x0) (n0 := x1)) (nk2 15) (nk2 16) (nk2 17) (nk2 18) (nk2 19)
    (nk3 20) (nk3 21) (nk3 22) (nk3 23) (nk3 24) (nk3 25) (nk3 26) (nk3 27) (nk3 28) (nk3 29)
    (nk3 30) (nk3 31) (nk3 32) (nk3 33)
    (fun x0 x1 x2 x3 => mkNK 34 x0 x1 x2 x3) (nk3 35) (nk3 36)
    (nk3 37) (nk3 38) (fun x0 x1 x2 x3 => mkNK 39 x1 x2 x3 0 0 x0)
    (fun x0 x1 x2 x3 => mkNK 40 (b0 := x0) (b1 := x1) (ss := x2) (qt := some x3))
    (fun x0 x1 x2 x3 => mkNK 41 (b0 := x0) (b1 := x1) (ss := x2) (qt := some x3))

private noncomputable def Node.ofKey (k : NodeKey) : Option Node :=
  let (((tag, n0, n1), (n2, n3, z0)), ((s0, ns, b0), (b1, ss, qt))) := k
  ([
    .atom s0, .app n0 ns, .tt, .ff, .not n0, .and n0 n1, .or n0 n1,
    .imp n0 n1, .iff n0 n1, .eq s0 n0 n1, .intLit z0, .add n0 n1,
    .sub n0 n1, .neg n0, .mulLit z0 n0, .le n0 n1, .lt n0 n1, .bvLit n0 n1,
    .bvnot n0 n1, .bvneg n0 n1, .bvand n0 n1 n2, .bvor n0 n1 n2,
    .bvxor n0 n1 n2, .bvadd n0 n1 n2, .bvsub n0 n1 n2, .bvmul n0 n1 n2,
    .bvudiv n0 n1 n2, .bvurem n0 n1 n2, .bvsdiv n0 n1 n2,
    .bvsrem n0 n1 n2, .bvsmod n0 n1 n2, .bvshl n0 n1 n2, .bvlshr n0 n1 n2,
    .bvashr n0 n1 n2, .bvconcat n0 n1 n2 n3, .bvult n0 n1 n2,
    .bvule n0 n1 n2, .bvslt n0 n1 n2, .bvsle n0 n1 n2, .ite s0 n0 n1 n2,
    .qall b0 b1 ss (qt.getD default), .qex b0 b1 ss (qt.getD default)
  ] : List Node)[tag]?

private theorem Node.ofKey_toKey (n : Node) : Node.ofKey n.toKey = some n := by
  cases n <;> rfl

public def Node.beqFull (a b : Node) : Bool :=
  if a.ctorIdx == b.ctorIdx then a.toKey == b.toKey else false

private theorem Node.eq_of_beqFull {a b : Node} (h : Node.beqFull a b = true) : a = b := by
  unfold Node.beqFull at h
  split at h
  · have heq : a.toKey = b.toKey := LawfulBEq.eq_of_beq h
    have h1 := Node.ofKey_toKey a
    have h2 := Node.ofKey_toKey b
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  · exact Bool.noConfusion h

private theorem Node.beqFull_self (a : Node) : Node.beqFull a a = true := by
  simp [Node.beqFull]

@[expose] public def Node.isTt (n : Node) : Bool := n.ctorIdx == 2

@[expose] public def Node.isFf (n : Node) : Bool := n.ctorIdx == 3

@[expose] public def Node.beq (a b : Node) : Bool :=
  if b.isTt then a.isTt
  else if b.isFf then a.isFf
  else Node.beqFull a b

public instance : BEq Node := ⟨Node.beq⟩

private theorem Node.toKey_tag (x : Node) : x.toKey.1.1.1 = x.ctorIdx := by
  cases x <;> rfl

private theorem Node.ofKey_tag2 (k : NodeKey) (h : k.1.1.1 = 2) : Node.ofKey k = some .tt := by
  rcases k with ⟨⟨⟨t, _, _⟩, _⟩, _⟩; dsimp only at h; subst h; rfl

private theorem Node.ofKey_tag3 (k : NodeKey) (h : k.1.1.1 = 3) : Node.ofKey k = some .ff := by
  rcases k with ⟨⟨⟨t, _, _⟩, _⟩, _⟩; dsimp only at h; subst h; rfl

private theorem Node.eq_tt_of_isTt {x : Node} (h : x.isTt = true) : x = .tt := by
  have hk : x.toKey.1.1.1 = 2 := (Node.toKey_tag x).trans (LawfulBEq.eq_of_beq h)
  exact Option.some.inj ((Node.ofKey_toKey x).symm.trans (Node.ofKey_tag2 x.toKey hk))

private theorem Node.eq_ff_of_isFf {x : Node} (h : x.isFf = true) : x = .ff := by
  have hk : x.toKey.1.1.1 = 3 := (Node.toKey_tag x).trans (LawfulBEq.eq_of_beq h)
  exact Option.some.inj ((Node.ofKey_toKey x).symm.trans (Node.ofKey_tag3 x.toKey hk))

private theorem Node.eq_of_beq {a b : Node} (h : Node.beq a b = true) : a = b := by
  unfold Node.beq at h
  split at h
  · next hbt => rw [Node.eq_tt_of_isTt h, Node.eq_tt_of_isTt hbt]
  · split at h
    · next hbf => rw [Node.eq_ff_of_isFf h, Node.eq_ff_of_isFf hbf]
    · exact Node.eq_of_beqFull h

private theorem Node.beq_self (a : Node) : Node.beq a a = true := by
  unfold Node.beq
  split
  · assumption
  · split
    · assumption
    · exact Node.beqFull_self a

public instance : LawfulBEq Node where
  eq_of_beq h := Node.eq_of_beq h
  rfl := Node.beq_self _

public def Node.decEq (a b : Node) : Decidable (a = b) :=
  if h : Node.beq a b = true then isTrue (Node.eq_of_beq h)
  else isFalse (fun hEq => h (by subst hEq; exact Node.beq_self a))

public instance : DecidableEq Node := Node.decEq

public def Node.hash (n : Node) : UInt64 := Hashable.hash n.toKey
public instance : Hashable Node := ⟨Node.hash⟩

private def nodeReprCsv : String :=
  "atom:s,app:al,tt:,ff:,not:a,and:ab,or:ab,imp:ab,iff:ab,eq:sab,intLit:z,add:ab,sub:ab," ++
  "neg:a,mulLit:za,le:ab,lt:ab,bvLit:ab,bvnot:ab,bvneg:ab,bvand:abc,bvor:abc,bvxor:abc," ++
  "bvadd:abc,bvsub:abc,bvmul:abc,bvudiv:abc,bvurem:abc,bvsdiv:abc,bvsrem:abc,bvsmod:abc," ++
  "bvshl:abc,bvlshr:abc,bvashr:abc,bvconcat:abcd,bvult:abc,bvule:abc,bvslt:abc,bvsle:abc," ++
  "ite:sabc,qall:pqrt,qex:pqrt"

private def nodeReprSpecs : Array (String × ByteArray) :=
  ((nodeReprCsv.splitOn ",").map fun entry =>
    match entry.splitOn ":" with
    | [nm, flds] => (nm, flds.toUTF8)
    | _ => (entry, ByteArray.empty)).toArray

private def fmtNodeKeyField (k : NodeKey) (code : UInt8) : Std.Format :=
  let (((_, n0, n1), (n2, n3, z0)), ((s0, ns, b0), (b1, ss, qt))) := k
  match code with
  | 0x61 => reprArg n0
  | 0x62 => reprArg n1
  | 0x63 => reprArg n2
  | 0x64 => reprArg n3
  | 0x7A => reprArg z0
  | 0x73 => reprArg s0
  | 0x6C => reprArg ns
  | 0x70 => reprArg b0
  | 0x71 => reprArg b1
  | 0x72 => reprArg ss
  | _ => reprArg (qt.getD default)

public def Node.reprPrec (n : Node) (prec : Nat) : Std.Format :=
  let k := n.toKey
  let (nm, flds) := nodeReprSpecs.getD k.1.1.1 ("?", ByteArray.empty)
  let args := Id.run do
    let mut out : Array Std.Format := Array.emptyWithCapacity flds.size
    for i in [0:flds.size] do
      out := out.push (fmtNodeKeyField k (flds.get! i))
    return out.toList
  fmtApp "LeanQbe.T.Examples.Sundance.Tactic.Node." nm args prec

public instance : Repr Node := ⟨Node.reprPrec⟩

end

end LeanQbe.T.Examples.Sundance.Tactic
