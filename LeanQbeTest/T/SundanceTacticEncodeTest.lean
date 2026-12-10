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

/-! ## 3. Axiom audit -/

/-- info: 'LeanQbe.T.Examples.Sundance.Tactic.encode_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encode_sound

end LeanQbeTest.T.SundanceTacticEncodeTest
