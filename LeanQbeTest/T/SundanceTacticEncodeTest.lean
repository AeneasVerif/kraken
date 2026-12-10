/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Sundance.Tactic.EncodeSound

/-!
# Tests for `Sundance/Tactic/Encode.lean` and `EncodeSound.lean`

1. Layout of `encode` on hand-built goals, by `decide +kernel`: propositional atoms, uninterpreted
   functions and sorts (symbol table, pool), `mulLit` literal nodes (node ids shifted by the
   number of `mulLit` nodes), integer literals, and pooled `ite` nodes.
2. `encode` rejects goals that break the conventions of `Goal`.
2b. Quantifier nodes: assertion, node, symbol and bound-variable counts for `∀`, nested `∀∃`, a
   usort binder and all four polarity flag combinations, and rejected quantifier nodes (including
   datatype binders and constructor/selector applications under a quantifier).
3. Standard-axiom audit of `encode_sound` (`#print axioms`).
-/

open LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Tactic

namespace LeanQbeTest.T.SundanceTacticEncodeTest

/-- A sort table holding `ss` at indices `i, i + 1, …`. -/
def srtsOf : List Srt → Nat → Lean.RArray Srt
  | [], _ => .leaf .bool
  | [s], _ => .leaf s
  | s :: ss, i => .branch (i + 1) (.leaf s) (srtsOf ss (i + 1))

/-- The goal with function signatures `funs`, nodes `tt :: ff :: ns` of sorts `bool, bool, ss`,
and roots `roots`. -/
def mkGoal (funs : List FnSig) (ns : List Node) (ss : List Srt) (roots : List Nat) : Goal :=
  { funs, nodes := .tt :: .ff :: ns, srts := srtsOf (.bool :: .bool :: ss) 0, roots }

/-- Layout summary of a problem. -/
structure Shape where
  nSorts : Nat
  nSyms : Nat
  nNodes : Nat
  pool : List UInt32
  lits : List UInt64
  asserts : List UInt32
  deriving DecidableEq

/-- Layout summary of the encoding of `g`. -/
def shape (g : Goal) : Option Shape :=
  (encode g).map fun p =>
    ⟨p.sorts.size, p.syms.size, p.nodes.size, p.pool.toList, p.lits.toList, p.asserts.toList⟩

/-! ## 1. Layout -/

/-- `p ∨ q, ¬p, ¬q`. -/
def propOr : Goal :=
  mkGoal [] [.atom .bool, .atom .bool, .or 2 3, .not 2, .not 3] [.bool, .bool, .bool, .bool, .bool]
    [4, 5, 6]

theorem propOr_shape : shape propOr = some ⟨3, 2, 7, [], [], [4, 5, 6]⟩ := by decide +kernel

theorem propOr_or_node :
    (encode propOr).map (·.nodes[4]?) = some (some (mkNodeRec .or .inline2 2 3 .bool)) := by
  decide +kernel

/-- `P x c, x = y, ¬ P y c` with `P : U₀ → U₁ → Prop` and a constant `c : U₁`. -/
def ufPred2 : Goal :=
  mkGoal [⟨[.usort 0, .usort 1], .bool⟩, ⟨[], .usort 1⟩]
    [.atom (.usort 0), .atom (.usort 0), .app 1 [], .app 0 [2, 4],
      .eq (.usort 0) 2 3, .app 0 [3, 4],
      .not 7]
    [.usort 0, .usort 0, .usort 1, .bool, .bool, .bool, .bool] [5, 6, 8]

/-- Sorts `Bool, Int, Real, U₀, U₁`; symbols `P, c, x, y`; pool = argument sorts of `P`, then the
segments `[P, x, c]` and `[P, y, c]` of the applications. -/
theorem ufPred2_shape :
    shape ufPred2 = some ⟨5, 4, 9, [3, 4, 0, 2, 4, 0, 3, 4], [], [5, 6, 8]⟩ := by
  decide +kernel

theorem ufPred2_const_node :
    (encode ufPred2).map (·.nodes[4]?) =
      some (some (mkNodeRec .symRef .symRef 1 0 (.usort 1))) := by
  decide +kernel

/-- `2 * x ≤ 3 * y, 3 * y < 2 * x`: literal nodes `2`, `3` at ids `2`, `3`, goal node `k ≥ 2` at
id `k + 2`. -/
def liaMul : Goal :=
  mkGoal [] [.atom .int, .atom .int, .mulLit 2 2, .mulLit 3 3, .le 4 5, .lt 5 4]
    [.int, .int, .int, .int, .bool, .bool] [6, 7]

theorem liaMul_shape : shape liaMul = some ⟨3, 2, 10, [], [2, 3], [8, 9]⟩ := by decide +kernel

theorem liaMul_mul_node :
    (encode liaMul).map (·.nodes[6]?) = some (some (mkNodeRec .intMul .inline2 2 4 .int)) := by
  decide +kernel

/-- `x - (-3) ≤ 0`: a negative literal is `intNeg` of its magnitude, `0` has no limbs. -/
def liaLit : Goal :=
  mkGoal [] [.atom .int, .intLit (-3), .sub 2 3, .intLit 0, .le 4 5] [.int, .int, .int, .int, .bool]
    [6]

theorem liaLit_shape : shape liaLit = some ⟨3, 1, 7, [], [3], [6]⟩ := by decide +kernel

theorem liaLit_nodes :
    (encode liaLit).map (fun p => (p.nodes[3]?, p.nodes[5]?)) =
      some (some (mkNodeRec .intNeg .literal 0 1 .int),
        some (mkNodeRec .intPos .literal 1 0 .int)) := by
  decide +kernel

/-- `ite c x y = x` at `Int`: one pooled `ite` node with pool segment `[c, x, y]`. -/
def intIte : Goal :=
  mkGoal [] [.atom .bool, .atom .int, .atom .int, .ite .int 2 3 4, .eq .int 5 3]
    [.bool, .int, .int, .int, .bool] [6]

theorem intIte_shape : shape intIte = some ⟨3, 3, 7, [2, 3, 4], [], [6]⟩ := by decide +kernel

theorem intIte_node :
    (encode intIte).map (·.nodes[5]?) = some (some (mkNodeRec .ite .pooled 0 3 .int)) := by
  decide +kernel

/-- `ite c x y = x` at `BitVec 8`. -/
def bvIte : Goal :=
  { mkGoal [] [.atom .bool, .atom (.bv 8), .atom (.bv 8), .ite (.bv 8) 2 3 4, .eq (.bv 8) 5 3]
      [.bool, .bv 8, .bv 8, .bv 8, .bool] [6] with bvWidths := [8] }

theorem bvIte_shape : shape bvIte = some ⟨4, 3, 7, [2, 3, 4], [], [6]⟩ := by decide +kernel

theorem bvIte_node :
    (encode bvIte).map (·.nodes[5]?) =
      some (some (mkNodeRec .ite .pooled 0 3 (.bv 8) 0 [8])) := by
  decide +kernel

/-- `ite c p q` at `Prop`. -/
def boolIte : Goal :=
  mkGoal [] [.atom .bool, .atom .bool, .atom .bool, .ite .bool 2 3 4]
    [.bool, .bool, .bool, .bool] [5]

theorem boolIte_shape : shape boolIte = some ⟨3, 3, 6, [2, 3, 4], [], [5]⟩ := by decide +kernel

theorem boolIte_node :
    (encode boolIte).map (·.nodes[5]?) = some (some (mkNodeRec .ite .pooled 0 3 .bool)) := by
  decide +kernel

/-- `ite` whose condition is not a `bool` node is rejected. -/
theorem rejects_ite_cond_sort :
    encode (mkGoal [] [.atom .bool, .atom .int, .atom .int, .ite .int 3 3 4, .eq .int 5 3]
      [.bool, .int, .int, .int, .bool] [6]) = none := by
  decide +kernel

/-- `ite` whose sort hint differs from its sort is rejected. -/
theorem rejects_ite_node_sort :
    encode (mkGoal [] [.atom .bool, .atom .int, .atom .int, .ite .int 2 3 4, .eq .int 5 3]
      [.bool, .int, .int, .bool, .bool] [6]) = none := by
  decide +kernel

/-- `ite` whose branch has the wrong sort is rejected. -/
theorem rejects_ite_branch_sort :
    encode (mkGoal [] [.atom .bool, .atom .int, .atom .bool, .ite .int 2 3 4, .eq .int 5 3]
      [.bool, .int, .bool, .int, .bool] [6]) = none := by
  decide +kernel

/-! ## 2. Rejected goals -/

/-- Node `0` must be `tt`. -/
theorem rejects_no_tt :
    encode { propOr with nodes := .ff :: .tt :: propOr.nodes.drop 2 } = none := by decide +kernel

/-- Children precede their parent. -/
theorem rejects_forward_child :
    encode (mkGoal [] [.not 3, .atom .bool] [.bool, .bool] [2]) = none := by decide +kernel

/-- Children have the sort the operation expects. -/
theorem rejects_child_sort :
    encode (mkGoal [] [.atom .int, .not 2] [.int, .bool] [3]) = none := by decide +kernel

/-- The sort hint of a node matches its operation. -/
theorem rejects_sort_hint :
    encode (mkGoal [] [.atom .int, .not 2] [.bool, .bool] [3]) = none := by decide +kernel

/-- Applications have the arity of their function. -/
theorem rejects_arity :
    encode (mkGoal [⟨[.int], .bool⟩] [.app 0 []] [.bool] [2]) = none := by decide +kernel

/-- Applied functions exist. -/
theorem rejects_unknown_fun :
    encode (mkGoal [] [.atom .int, .app 0 [2]] [.int, .bool] [3]) = none := by decide +kernel

/-- Roots are Boolean nodes. -/
theorem rejects_int_root :
    encode (mkGoal [] [.atom .int] [.int] [2]) = none := by decide +kernel

/-- Integer literals have at most `maxLimbs` limbs. -/
theorem rejects_big_literal :
    encode (mkGoal [] [.intLit (2 ^ 1024), .atom .int, .le 2 3]
      [.int, .int, .bool] [4]) = none := by
  decide +kernel

/-! ## 2b. Quantifiers -/

/-- Assertion, node, symbol and `varSym` counts of the encoding of `g`. -/
def qInfo (g : Goal) : Option (Nat × Nat × Nat × Nat) :=
  (encode g).map fun p => (p.asserts.size, p.nodes.size, p.syms.size,
    (p.syms.toList.filter (·.kind == .varSym)).length)

/-- `∀ x, x < f x` with flags `pos neg`, asserted (or its negation if `negRoot`). -/
def fAll (pos neg negRoot : Bool) : Goal :=
  mkGoal [⟨[.int], .int⟩]
    ([.qall pos neg [.int] (.lt (.bvar 0) (.app 0 (.cons (.bvar 0) .nil)))] ++
      if negRoot then [.not 2] else [])
    ([.bool] ++ if negRoot then [.bool] else []) [if negRoot then 3 else 2]

/-- Both axioms: `∀x. q ⇒ x < f x` (one bound variable) and `(sk < f sk) ⇒ q`. -/
theorem fAll_both : qInfo (fAll true true false) = some (3, 12, 4, 1) := by decide +kernel

/-- Positive only: `∀x. q ⇒ x < f x`. -/
theorem fAll_pos : qInfo (fAll true false false) = some (2, 8, 3, 1) := by decide +kernel

/-- Negative only, under `¬`: `(sk < f sk) ⇒ q` with a Skolem constant, no bound variable. -/
theorem fAll_neg : qInfo (fAll false true true) = some (2, 8, 3, 0) := by decide +kernel

/-- No flags: the quantifier is a free atom. -/
theorem fAll_none : qInfo (fAll false false false) = some (1, 3, 2, 0) := by decide +kernel

/-- `∀ x, ∃ y, f y = x` (positive): a nested `Q(x)` with its own axioms. -/
def fAllEx : Goal :=
  mkGoal [⟨[.int], .int⟩]
    [.qall true false [.int] (.qex [.int] (.eq .int (.app 0 (.cons (.bvar 1) .nil)) (.bvar 0)))]
    [.bool] [2]

theorem fAllEx_info : qInfo fAllEx = some (3, 14, 6, 2) := by decide +kernel

/-- `∀ x y : U, x = y` and `a ≠ b`. -/
def uAll : Goal :=
  mkGoal [] [.qall true false [.usort 0, .usort 0] (.eq (.usort 0) (.bvar 0) (.bvar 1)),
      .atom (.usort 0), .atom (.usort 0), .eq (.usort 0) 3 4, .not 5]
    [.bool, .usort 0, .usort 0, .bool, .bool] [2, 6]

theorem uAll_info : qInfo uAll = some (3, 12, 5, 2) := by decide +kernel

/-- A quantifier binds at least one variable. -/
theorem rejects_empty_binders :
    encode (mkGoal [] [.qall true false [] (.gnd 0)] [.bool] [2]) = none := by decide +kernel

/-- Bound variables are in range. -/
theorem rejects_unbound_var :
    encode (mkGoal [] [.qall true false [.int] (.le (.bvar 1) (.bvar 0))] [.bool] [2]) = none := by
  decide +kernel

/-- Binder sorts are declared by the goal. -/
theorem rejects_undeclared_binder_sort :
    encode (mkGoal [] [.qall true false [.usort 0] (.eq (.usort 0) (.bvar 0) (.bvar 0))]
      [.bool] [2]) = none := by
  decide +kernel

/-- A datatype `D` (slot 0) with constructor `mk : Int → D` (fn 0) and selector
`get : D → Int` (fn 1), a UF `f : Int → Int` (fn 2), an atom `d : D`, and the quantifier `q`. -/
def dtQ (q : Node) : Goal :=
  { mkGoal [⟨[.int], .dt 0⟩, ⟨[.dt 0], .int⟩, ⟨[.int], .int⟩] [.atom (.dt 0), q]
      [.dt 0, .bool] [3] with
    dts := [⟨0, [⟨0, [.int], [1]⟩]⟩] }

/-- Control: a datatype-free quantifier in a goal with datatypes is encoded. -/
theorem dtQ_accepts_dt_free :
    (encode (dtQ (.qall true false [.int]
      (.le (.bvar 0) (.app 2 (.cons (.bvar 0) .nil)))))).isSome = true := by
  decide +kernel

/-- Datatype binders are rejected. -/
theorem rejects_dt_binder :
    encode (dtQ (.qall true false [.dt 0] (.eq (.dt 0) (.bvar 0) (.bvar 0)))) = none := by
  decide +kernel

/-- A binder of uninterpreted sort `j` with `j` a datatype slot is rejected. -/
theorem rejects_usort_binder_on_dt_slot :
    encode (dtQ (.qall true false [.usort 0] (.eq (.usort 0) (.bvar 0) (.bvar 0)))) = none := by
  decide +kernel

/-- Constructor applications under a quantifier are rejected. -/
theorem rejects_ctor_under_quant :
    encode (dtQ (.qall true false [.int] (.eq (.dt 0) (.app 0 (.cons (.bvar 0) .nil)) (.gnd 2))))
      = none := by
  decide +kernel

/-- Selector applications under a quantifier are rejected. -/
theorem rejects_sel_under_quant :
    encode (dtQ (.qall true false [.int] (.le (.app 1 (.cons (.gnd 2) .nil)) (.bvar 0))))
      = none := by
  decide +kernel

/-! ## 3. Axiom audit -/

/-- info: 'LeanQbe.T.Examples.Sundance.Tactic.encode_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encode_sound

end LeanQbeTest.T.SundanceTacticEncodeTest
