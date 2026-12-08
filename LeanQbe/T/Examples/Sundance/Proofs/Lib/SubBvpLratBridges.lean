/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Lib.DagEval
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Spec
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.CheckSound
import Init.Omega

/-!
# Pure Soundness Bridges for `BVP1` (64-Bit) & `subLrat` (`SubBvpLratBridges`)

Pure `<= std3` semantic bridges connecting `sc_check_sub_bvp` and `sc_check_sub_lrat` directly
to `Sundance.Spec.StepSound`:
1. **BitVec DAG Evaluation & SWAR Monomial Bridges:** `evalBvNode`, `evalBvNode_{of_typed,lit,ops}`,
   `evalBoolNode_bv_eq_distinct`, single-variable SWAR monomial lane updates (`evalMonom_add_var`),
   product/sum worklist stack conservation, negated polynomial accumulation, and Mode 0 / Mode 1
   `BvPolyValid` → `evalBoolNode concl` bridges.
2. **ASCII DIMACS Parser & Clause-Entailment Bridges:** exact byte-level correspondence between
   `sc_lrat_{is_ws,skip_ws_comments,parse_nat,parse_clause}` and `LratBytes.{isDimacsWs,
   skipWsComments,parseNat,parseClause,parseClauses,parseDimacs}`, unique `LitMap` lookup,
   typing-free Boolean elimination (`not` / `or` / `and`), and `subLrat_of_check` → `False`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.Lib

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.LratBytes

@[expose] public section

/-! ## 1. BitVec Evaluation & Worklist Helpers (`BVP1` 64-Bit) -/

/-- Extract the `BitVec w` value of a DAG node (defaulting to `0#w` if not `.bv w`). -/
noncomputable def evalBvNode (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (w tid : Nat) : BitVec w :=
  match evalDagNode (probToDag prob) M ρ tid with
  | some ⟨.bv w', x⟩ => if h : w' = w then h ▸ x else 0#w
  | _ => 0#w

/-- `BvPoly` variable assignment `Nat → BitVec w` induced by `vmap` (`0 ..< n_vars`). -/
noncomputable def mkBvPolyEnv (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (w : Nat) (vmap : List UInt32) : Nat → BitVec w :=
  fun v => evalBvNode prob M ρ w (vmap.getD v 0).toNat

/-- Multiplicative worklist product `∏_{t ∈ stk} evalFn t` in `BitVec w`. -/
def evalBvProdStack {w : Nat} (evalFn : Nat → BitVec w) (stk : List Nat) : BitVec w :=
  stk.foldl (fun p t => p * evalFn t) 1#w

/-- Additive scaled worklist sum `∑_{(t, sc) ∈ stk} sc.truncate w * evalFn t` in `BitVec w`. -/
def evalBvSumStack {w : Nat} (evalFn : Nat → BitVec w) (stk : List (Nat × BitVec 64)) :
    BitVec w :=
  stk.foldl (fun s p => s + p.2.truncate w * evalFn p.1) 0#w

/-- Decode a C0 `sc_lrat_parse_clause` encoded literal `(v << 1) | is_neg` to `Std.Sat.Literal`. -/
def decodeClCode (c : BitVec 64) : Literal Nat :=
  (c.toNat >>> 1, (c.toNat &&& 1) == 0)

/-- Clause-entailment relation checked by `sc_lrat_lit_in_clause`: some code in `clCodes` matches
`tid` positively (`is_neg = 0`) or `inner` negatively (`tid = not inner`, `is_neg = 1`) via
`litMap`. -/
def ClCodesMatchLit (prob : SundanceProb) (litMap : Array LitMapEntry)
    (clCodes : List (BitVec 64)) (tid : TermId) : Prop :=
  ∃ c ∈ clCodes,
    let v := c.toNat >>> 1
    let isNeg := c.toNat &&& 1
    (isNeg = 0 ∧ litMapLookup litMap v = some tid) ∨
    (isNeg = 1 ∧ ∃ n, prob.nodes[tid.toNat]? = some n ∧
      n.op = NodeOp.not.toUInt16 ∧ n.ar = .inline1 ∧ litMapLookup litMap v = some n.a0)

end -- @[expose] public section

public section

/-! ## 2. BitVec DAG Evaluation & Operator Inversion -/

theorem evalBvNode_of_typed {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {w tid : Nat} {n : NodeRec} {sr : SortRec}
    (hwPos : 0 < w) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hbv : sr.kind = .bv) (hsw : sr.a.toNat = w) :
    evalDagNode (probToDag prob) M ρ tid = some ⟨.bv w, evalBvNode prob M ρ w tid⟩ := by
  have hiSz : tid < prob.nodes.size := by
    cases Nat.lt_or_ge tid prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have hσ : resolveSort prob.sorts n.sortId.toNat = some (.bv w) := by
    rw [← hsw]; exact resolveSort_kind_bv hsr hbv (by omega)
  obtain ⟨n', σ, v, hn', hσ', hev⟩ := evalDagNode_of_probTyped hwf htyp M ρ tid hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hσ, Option.some.injEq] at hσ'; subst hσ'
  unfold evalBvNode
  rw [hev]
  simp only [↓reduceDIte]

private theorem decodeLimbsNat_mod_two_pow {lits : Array UInt64} {a0 a1 w : Nat}
    (ha1 : 0 < a1) (hw : w ≤ 64) :
    decodeLimbsNat lits a0 a1 % 2 ^ w = (lits.getD a0 0).toNat % 2 ^ w := by
  cases a1 with
  | zero => omega
  | succ k =>
    unfold decodeLimbsNat
    have hdvd : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hw
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem evalBvNode_lit {prob : SundanceProb} (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    {w tid : Nat} {n : NodeRec} {sr : SortRec}
    (hwPos : 0 < w) (hw : w ≤ 64) (hn : prob.nodes[tid]? = some n)
    (hop : n.op = NodeOp.bvLit.toUInt16) (har : n.ar = .literal)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hbv : sr.kind = .bv) (hsw : sr.a.toNat = w) :
    (n.a1.toNat = 0 → evalBvNode prob M ρ w tid = 0#w) ∧
    (∀ w0 : UInt64, 0 < n.a1.toNat → prob.lits[n.a0.toNat]? = some w0 →
      evalBvNode prob M ρ w tid = w0.toBitVec.truncate w) := by
  have hiSz : tid < prob.nodes.size := by
    cases Nat.lt_or_ge tid prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have hlitLe : n.a0.toNat + n.a1.toNat ≤ prob.lits.size := by
    obtain ⟨n', hn', _, _, hbody⟩ := htyp.2 tid hiSz
    rw [hn, Option.some.injEq] at hn'; subst hn'
    rw [har] at hbody; exact hbody.1
  have hσ : resolveSort prob.sorts n.sortId.toNat = some (.bv w) := by
    rw [← hsw]; exact resolveSort_kind_bv hsr hbv (by omega)
  have hev : evalDagNode (probToDag prob) M ρ tid =
      some ⟨.bv w, BitVec.ofNat w (decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat)⟩ := by
    conv => lhs; unfold evalDagNode
    dsimp only [probToDag]
    rw [hn]; dsimp only
    rw [hop, NodeOp.ofUInt16?_toUInt16, hσ]; dsimp only
    rw [har]; simp [hlitLe]
  constructor
  · intro h0
    unfold evalBvNode; rw [hev, h0]; simp [decodeLimbsNat]
  · intro w0 hpos hl0
    unfold evalBvNode; rw [hev]; simp only [↓reduceDIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.truncate, BitVec.toNat_setWidth,
      decodeLimbsNat_mod_two_pow hpos hw, Array.getD_eq_getD_getElem?, hl0, Option.getD_some]
    rfl

/-- BitVec ring operator evaluation (`bvneg`, `bvadd`, `bvsub`, `bvmul`) + child sort preservation
from `ProbTyped`. -/
theorem evalBvNode_ops {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {w tid : Nat} {n : NodeRec} {sr : SortRec}
    (hwPos : 0 < w) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hbv : sr.kind = .bv) (hsw : sr.a.toNat = w) :
    (n.ar = .inline1 ∧ n.op = NodeOp.bvneg.toUInt16 →
      (∃ c0, prob.nodes[n.a0.toNat]? = some c0 ∧ c0.sortId = n.sortId) ∧
      evalBvNode prob M ρ w tid = -(evalBvNode prob M ρ w n.a0.toNat)) ∧
    (n.ar = .inline2 ∧ n.op = NodeOp.bvadd.toUInt16 →
      (∃ c0 c1, prob.nodes[n.a0.toNat]? = some c0 ∧ prob.nodes[n.a1.toNat]? = some c1 ∧
        c0.sortId = n.sortId ∧ c1.sortId = n.sortId) ∧
      evalBvNode prob M ρ w tid =
        evalBvNode prob M ρ w n.a0.toNat + evalBvNode prob M ρ w n.a1.toNat) ∧
    (n.ar = .inline2 ∧ n.op = NodeOp.bvsub.toUInt16 →
      (∃ c0 c1, prob.nodes[n.a0.toNat]? = some c0 ∧ prob.nodes[n.a1.toNat]? = some c1 ∧
        c0.sortId = n.sortId ∧ c1.sortId = n.sortId) ∧
      evalBvNode prob M ρ w tid =
        evalBvNode prob M ρ w n.a0.toNat - evalBvNode prob M ρ w n.a1.toNat) ∧
    (n.ar = .inline2 ∧ n.op = NodeOp.bvmul.toUInt16 →
      (∃ c0 c1, prob.nodes[n.a0.toNat]? = some c0 ∧ prob.nodes[n.a1.toNat]? = some c1 ∧
        c0.sortId = n.sortId ∧ c1.sortId = n.sortId) ∧
      evalBvNode prob M ρ w tid =
        evalBvNode prob M ρ w n.a0.toNat * evalBvNode prob M ρ w n.a1.toNat) := by
  have hiSz : tid < prob.nodes.size := by
    cases Nat.lt_or_ge tid prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have hσ : resolveSort (probToDag prob).sorts n.sortId.toNat = some (.bv w) := by
    rw [← hsw]; exact resolveSort_kind_bv hsr hbv (by omega)
  obtain ⟨n', hn', sr', hsr', hbody⟩ := htyp.2 tid hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  have hchLt := (hwf.1.2 tid hiSz n hn).2.2
  have hbv2_sorts : n.ar = .inline2 →
      (n.op = NodeOp.bvadd.toUInt16 ∨ n.op = NodeOp.bvsub.toUInt16 ∨
        n.op = NodeOp.bvmul.toUInt16) →
      ∃ c0 c1, prob.nodes[n.a0.toNat]? = some c0 ∧ prob.nodes[n.a1.toNat]? = some c1 ∧
        c0.sortId = n.sortId ∧ c1.sortId = n.sortId := by
    intro har hop
    rw [har] at hbody
    obtain ⟨c0, c1, hc0, hc1, _, _, _, _, hcases⟩ := hbody
    rcases hcases with ⟨ho, _, _, _⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ |
      ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨_, _, h01, h0n⟩
    · rcases hop with h | h | h <;>
        (rcases ho with ho | ho | ho | ho <;> (rw [h] at ho; cases ho))
    · rcases hop with h | h | h <;> (rcases ho with ho | ho <;> (rw [h] at ho; cases ho))
    · rcases hop with h | h | h <;> (rcases ho with ho | ho | ho <;> (rw [h] at ho; cases ho))
    · rcases hop with h | h | h <;>
        (rcases ho with ho | ho | ho | ho <;> (rw [h] at ho; cases ho))
    · rcases hop with h | h | h <;> (rcases ho with ho | ho | ho <;> (rw [h] at ho; cases ho))
    · rcases hop with h | h | h <;>
        (rcases ho with ho | ho | ho | ho <;> (rw [h] at ho; cases ho))
    · exact ⟨c0, c1, hc0, hc1, h0n, h01.symm.trans h0n⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨har, hop⟩
    rw [har] at hbody
    obtain ⟨c0, hc0, _, _, hcases⟩ := hbody
    have hcsid : c0.sortId = n.sortId := by
      rcases hcases with ⟨ho, _, _⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _⟩ | ⟨_, _, hsid⟩ | ⟨ho, _, _⟩
      · rw [hop] at ho; cases ho
      · rw [hop] at ho; cases ho
      · rw [hop] at ho; cases ho
      · exact hsid
      · rw [hop] at ho; cases ho
    have ha0Lt : n.a0.toNat < tid := hchLt n.a0.toNat (by simp [dagNodeChildIds, har])
    have hev0 := evalBvNode_of_typed hwf htyp M ρ hwPos hc0 (hcsid ▸ hsr) hbv hsw
    refine ⟨⟨c0, hc0, hcsid⟩, ?_⟩
    unfold evalBvNode
    rw [evalDagNode_inline1 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har ha0Lt, hev0]
    simp [evalUnaryOp, Bv.bvneg]
  · rintro ⟨har, hop⟩
    obtain ⟨c0, c1, hc0, hc1, hs0, hs1⟩ := hbv2_sorts har (Or.inl hop)
    have ha0Lt : n.a0.toNat < tid := hchLt n.a0.toNat (by simp [dagNodeChildIds, har])
    have ha1Lt : n.a1.toNat < tid := hchLt n.a1.toNat (by simp [dagNodeChildIds, har])
    have hev0 := evalBvNode_of_typed hwf htyp M ρ hwPos hc0 (hs0 ▸ hsr) hbv hsw
    have hev1 := evalBvNode_of_typed hwf htyp M ρ hwPos hc1 (hs1 ▸ hsr) hbv hsw
    refine ⟨⟨c0, c1, hc0, hc1, hs0, hs1⟩, ?_⟩
    unfold evalBvNode
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har ha0Lt ha1Lt, hev0, hev1]
    dsimp only
    have hbin : evalBinaryOp M .bvadd ⟨.bv w, evalBvNode prob M ρ w n.a0.toNat⟩
        ⟨.bv w, evalBvNode prob M ρ w n.a1.toNat⟩ =
        some ⟨.bv w, evalBvNode prob M ρ w n.a0.toNat + evalBvNode prob M ρ w n.a1.toNat⟩ := by
      unfold evalBinaryOp; dsimp only; simp only [↓reduceDIte]; rfl
    rw [hbin]; simp only [↓reduceDIte]
  · rintro ⟨har, hop⟩
    obtain ⟨c0, c1, hc0, hc1, hs0, hs1⟩ := hbv2_sorts har (Or.inr (Or.inl hop))
    have ha0Lt : n.a0.toNat < tid := hchLt n.a0.toNat (by simp [dagNodeChildIds, har])
    have ha1Lt : n.a1.toNat < tid := hchLt n.a1.toNat (by simp [dagNodeChildIds, har])
    have hev0 := evalBvNode_of_typed hwf htyp M ρ hwPos hc0 (hs0 ▸ hsr) hbv hsw
    have hev1 := evalBvNode_of_typed hwf htyp M ρ hwPos hc1 (hs1 ▸ hsr) hbv hsw
    refine ⟨⟨c0, c1, hc0, hc1, hs0, hs1⟩, ?_⟩
    unfold evalBvNode
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har ha0Lt ha1Lt, hev0, hev1]
    dsimp only
    have hbin : evalBinaryOp M .bvsub ⟨.bv w, evalBvNode prob M ρ w n.a0.toNat⟩
        ⟨.bv w, evalBvNode prob M ρ w n.a1.toNat⟩ =
        some ⟨.bv w, evalBvNode prob M ρ w n.a0.toNat - evalBvNode prob M ρ w n.a1.toNat⟩ := by
      unfold evalBinaryOp; dsimp only; simp only [↓reduceDIte]; rfl
    rw [hbin]; simp only [↓reduceDIte]
  · rintro ⟨har, hop⟩
    obtain ⟨c0, c1, hc0, hc1, hs0, hs1⟩ := hbv2_sorts har (Or.inr (Or.inr hop))
    have ha0Lt : n.a0.toNat < tid := hchLt n.a0.toNat (by simp [dagNodeChildIds, har])
    have ha1Lt : n.a1.toNat < tid := hchLt n.a1.toNat (by simp [dagNodeChildIds, har])
    have hev0 := evalBvNode_of_typed hwf htyp M ρ hwPos hc0 (hs0 ▸ hsr) hbv hsw
    have hev1 := evalBvNode_of_typed hwf htyp M ρ hwPos hc1 (hs1 ▸ hsr) hbv hsw
    refine ⟨⟨c0, c1, hc0, hc1, hs0, hs1⟩, ?_⟩
    unfold evalBvNode
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har ha0Lt ha1Lt, hev0, hev1]
    dsimp only
    have hbin : evalBinaryOp M .bvmul ⟨.bv w, evalBvNode prob M ρ w n.a0.toNat⟩
        ⟨.bv w, evalBvNode prob M ρ w n.a1.toNat⟩ =
        some ⟨.bv w, evalBvNode prob M ρ w n.a0.toNat * evalBvNode prob M ρ w n.a1.toNat⟩ := by
      unfold evalBinaryOp; dsimp only; simp only [↓reduceDIte]; rfl
    rw [hbin]; simp only [↓reduceDIte]

/-- BitVec equality and distinctness evaluation (`eq` / `distinct` on `.bv w` nodes). -/
theorem evalBoolNode_bv_eq_distinct {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {w : Nat} {tid : TermId} {n c0 : NodeRec} {sk0 : SortRec}
    (hwPos : 0 < w) (hn : prob.nodes[tid.toNat]? = some n) (har : n.ar = .inline2)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0) (hbv : sk0.kind = .bv)
    (hsw : sk0.a.toNat = w) :
    (n.op = NodeOp.eq.toUInt16 →
      (∃ c1, prob.nodes[n.a1.toNat]? = some c1 ∧ c1.sortId = c0.sortId) ∧
      (evalBoolNode (probToDag prob) M ρ tid ↔
        evalBvNode prob M ρ w n.a0.toNat = evalBvNode prob M ρ w n.a1.toNat)) ∧
    (n.op = NodeOp.distinct.toUInt16 →
      (∃ c1, prob.nodes[n.a1.toNat]? = some c1 ∧ c1.sortId = c0.sortId) ∧
      (evalBoolNode (probToDag prob) M ρ tid ↔
        evalBvNode prob M ρ w n.a0.toNat ≠ evalBvNode prob M ρ w n.a1.toNat)) := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0', c1, hc0', hc1, _, _, _, _, hcases⟩ := hbody
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  have hcsid_of : n.op = NodeOp.eq.toUInt16 ∨ n.op = NodeOp.distinct.toUInt16 →
      c1.sortId = c0.sortId := by
    intro hor
    rcases hcases with ⟨ho, _, _, _⟩ | ⟨_, hsame, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ |
      ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩
    · rcases hor with h | h <;> (rcases ho with ho | ho | ho | ho <;> (rw [h] at ho; cases ho))
    · exact hsame.symm
    · rcases hor with h | h <;> (rcases ho with ho | ho | ho <;> (rw [h] at ho; cases ho))
    · rcases hor with h | h <;> (rcases ho with ho | ho | ho | ho <;> (rw [h] at ho; cases ho))
    · rcases hor with h | h <;> (rcases ho with ho | ho | ho <;> (rw [h] at ho; cases ho))
    · rcases hor with h | h <;> (rcases ho with ho | ho | ho | ho <;> (rw [h] at ho; cases ho))
    · rcases hor with h | h <;> (rcases ho with ho | ho | ho <;> (rw [h] at ho; cases ho))
  constructor
  · intro hop
    have hsame := hcsid_of (Or.inl hop)
    have hev0 := evalBvNode_of_typed hwf htyp M ρ hwPos hc0 hsk0 hbv hsw
    have hev1 := evalBvNode_of_typed hwf htyp M ρ hwPos hc1 (hsame ▸ hsk0) hbv hsw
    refine ⟨⟨c1, hc1, hsame⟩, ?_⟩
    rw [evalBoolNode_eq_iff hwf htyp M ρ hn hop har, hev0, hev1]
    simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
  · intro hop
    have hsame := hcsid_of (Or.inr hop)
    have hev0 := evalBvNode_of_typed hwf htyp M ρ hwPos hc0 hsk0 hbv hsw
    have hev1 := evalBvNode_of_typed hwf htyp M ρ hwPos hc1 (hsame ▸ hsk0) hbv hsw
    refine ⟨⟨c1, hc1, hsame⟩, ?_⟩
    rw [evalBoolNode_distinct_iff hwf htyp M ρ hn hop har, hev0, hev1]
    simp only [ne_eq, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]

/-! ## 3. SWAR Single-Variable Lane Addition & Worklist Conservation -/

private theorem monomHiMask_unit_lane (k : Nat) (hk : k < 8) :
    ((1#64 <<< (8 * k)) &&& BvPoly.monomHiMask) = 0#64 := by
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem byteLane_unit_lane (k j : Nat) (hk : k < 8) (hj : j < 8) :
    BvPoly.byteLane (1#64 <<< (8 * k)) j = if j = k then 1 else 0 := by
  have hck : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  have hcj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hck with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hcj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem evalHalf_unit_lane {w : Nat} (k : Nat) (hk : k < 8)
    (env : Nat → BitVec w) (base : Nat) :
    BvPoly.evalHalf (1#64 <<< (8 * k)) env base = env (base + k) := by
  unfold BvPoly.evalHalf
  rw [byteLane_unit_lane k 0 hk (by omega), byteLane_unit_lane k 1 hk (by omega),
      byteLane_unit_lane k 2 hk (by omega), byteLane_unit_lane k 3 hk (by omega),
      byteLane_unit_lane k 4 hk (by omega), byteLane_unit_lane k 5 hk (by omega),
      byteLane_unit_lane k 6 hk (by omega), byteLane_unit_lane k 7 hk (by omega)]
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [BvPoly.bvPow]

/-- Adding one variable lane (`1ULL << (v * 8)` for `v < 8`, or `1ULL << ((v - 8) * 8)` for
`8 ≤ v < 16`) to a valid packed monomial multiplies `evalMonom` by `env v`. -/
theorem evalMonom_add_var_lo {w : Nat} {v : Nat} (hv : v < 8)
    {m0 m1 : BitVec 64} (hval : BvPoly.monomValid m0 m1) (env : Nat → BitVec w) :
    BvPoly.evalMonom (m0 + (1#64 <<< (8 * v))) m1 env =
      BvPoly.evalMonom m0 m1 env * env v := by
  have hu : BvPoly.monomValid (1#64 <<< (8 * v)) 0#64 :=
    ⟨monomHiMask_unit_lane v hv, by decide⟩
  have h1 := BvPoly.evalMonom_add m0 m1 (1#64 <<< (8 * v)) 0#64 hval hu env
  rw [BitVec.add_zero] at h1
  rw [h1]
  unfold BvPoly.evalMonom
  rw [evalHalf_unit_lane v hv env 0, BvPoly.evalHalf_zero, Nat.zero_add, BitVec.mul_one]

theorem evalMonom_add_var_hi {w : Nat} {v : Nat} (hv1 : 8 ≤ v) (hv2 : v < 16)
    {m0 m1 : BitVec 64} (hval : BvPoly.monomValid m0 m1) (env : Nat → BitVec w) :
    BvPoly.evalMonom m0 (m1 + (1#64 <<< (8 * (v - 8)))) env =
      BvPoly.evalMonom m0 m1 env * env v := by
  have hu : BvPoly.monomValid 0#64 (1#64 <<< (8 * (v - 8))) :=
    ⟨by decide, monomHiMask_unit_lane (v - 8) (by omega)⟩
  have h1 := BvPoly.evalMonom_add m0 m1 0#64 (1#64 <<< (8 * (v - 8))) hval hu env
  rw [BitVec.add_zero] at h1
  rw [h1]
  unfold BvPoly.evalMonom
  rw [BvPoly.evalHalf_zero, evalHalf_unit_lane (v - 8) (by omega) env 8,
    show 8 + (v - 8) = v by omega, BitVec.one_mul]

theorem evalBvProdStack_snoc {w : Nat} (evalFn : Nat → BitVec w) (stk : List Nat) (t : Nat) :
    evalBvProdStack evalFn (stk ++ [t]) = evalBvProdStack evalFn stk * evalFn t := by
  simp [evalBvProdStack, List.foldl_append]

theorem evalBvSumStack_snoc {w : Nat} (evalFn : Nat → BitVec w)
    (stk : List (Nat × BitVec 64)) (t : Nat) (sc : BitVec 64) :
    evalBvSumStack evalFn (stk ++ [(t, sc)]) =
      evalBvSumStack evalFn stk + sc.truncate w * evalFn t := by
  simp [evalBvSumStack, List.foldl_append]

/-- Negating every term's coefficient in `poly` negates `evalPoly env poly` in `BitVec w`. -/
theorem evalPoly_neg_map {w : Nat} (hw : w ≤ 64) (env : Nat → BitVec w)
    (poly : List BvPoly.BvTerm) :
    BvPoly.evalPoly env (poly.map fun t => ⟨0#64 - t.coeff, t.m0, t.m1⟩) =
      -(BvPoly.evalPoly env poly) := by
  induction poly with
  | nil => simp [BvPoly.evalPoly]
  | cons t ts ih =>
    simp only [List.map_cons, BvPoly.evalPoly, ih]
    unfold BvPoly.evalTerm
    have hneg : (0#64 - t.coeff).truncate w = -(t.coeff.truncate w) := by
      have h0 : (0#64 - t.coeff + t.coeff).truncate w = 0#w := by
        rw [BitVec.sub_add_cancel, BvPoly.truncate_zero]
      rw [BvPoly.truncate_add hw] at h0
      have h1 := congrArg (· + -(t.coeff.truncate w)) h0
      rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self,
        BitVec.add_zero, BitVec.zero_add] at h1
      exact h1
    rw [hneg, BitVec.neg_mul, ← BitVec.sub_eq_add_neg, ← BitVec.neg_add]

theorem bv_eq_of_sub_zero {w : Nat} {a b : BitVec w} (h : a - b = 0#w) : a = b := by
  have h1 := congrArg (· + b) h
  rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
  exact h1

theorem bv_sub_eq_of_add_neg_zero {w : Nat} {a b : BitVec w} (h : a + (-b) = 0#w) : a = b :=
  bv_eq_of_sub_zero (by rwa [BitVec.sub_eq_add_neg])

/-! ## 4. `BVP1` Wire Slice Reconstruction & Mode 0 / Mode 1 Soundness Bridges -/

theorem parsePolyAt_of_slice {ws : List (BitVec 64)} {pos endPos : Nat}
    {poly : List BvPoly.BvTerm}
    (h : BvPoly.parsePolyAt ws pos = some (poly, endPos)) :
    let sub := (ws.drop pos).take (endPos - pos)
    BvPoly.parsePolyAt sub 0 = some (poly, sub.length) ∧
    pos < endPos ∧ endPos ≤ ws.length ∧ sub.length = endPos - pos := by
  unfold BvPoly.parsePolyAt at h
  split at h
  · rename_i hlt
    dsimp only at h
    split at h
    · rename_i hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      let nt := (ws.getD pos 0#64).toNat
      let sub := (ws.drop pos).take (pos + 1 + 3 * nt - pos)
      have hsubLen : sub.length = 1 + 3 * nt := by
        simp only [sub, List.length_take, List.length_drop]; omega
      have hgetSub : ∀ k < 1 + 3 * nt, sub.getD k 0#64 = ws.getD (pos + k) 0#64 := by
        intro k hk
        dsimp only [sub]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      have hdec : ∀ (n off : Nat), off + 3 * n ≤ 1 + 3 * nt →
          BvPoly.decodeTermsAt sub off n = BvPoly.decodeTermsAt ws (pos + off) n := by
        intro n
        induction n with
        | zero => intro _ _; rfl
        | succ n ih =>
          intro off hoff
          unfold BvPoly.decodeTermsAt
          rw [hgetSub off (by omega), hgetSub (off + 1) (by omega),
            hgetSub (off + 2) (by omega),
            show pos + (off + 1) = pos + off + 1 by omega,
            show pos + (off + 2) = pos + off + 2 by omega,
            ih (off + 3) (by omega),
            show pos + (off + 3) = pos + off + 3 by omega]
      refine ⟨?_, by omega, by omega, by rw [hsubLen]; omega⟩
      change BvPoly.parsePolyAt sub 0 = some (BvPoly.decodeTermsAt ws (pos + 1) nt, sub.length)
      unfold BvPoly.parsePolyAt
      have hntEq : (sub.getD 0 0#64).toNat = nt := by
        rw [hgetSub 0 (by omega), Nat.add_zero]
      have h0 : 0 < 1 + 3 * nt := by omega
      have hcond' : nt ≤ 0x10000000 ∧ 3 * nt ≤ 1 + 3 * nt - 0 - 1 := ⟨hcond.1, by omega⟩
      rw [hsubLen]
      simp only [h0, ↓reduceIte]
      rw [hntEq]
      simp only [hcond', and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      exact ⟨hdec nt 1 (by omega), by simp⟩
    · cases h
  · cases h

theorem parsePairsAt_snoc {ws : List (BitVec 64)} {k pos pos1 pos2 pos3 : Nat}
    {pairs : List (List BvPoly.BvTerm × List BvPoly.BvTerm)} {a b : List BvPoly.BvTerm}
    (hp : BvPoly.parsePairsAt ws k pos = some (pairs, pos1))
    (ha : BvPoly.parsePolyAt ws pos1 = some (a, pos2))
    (hb : BvPoly.parsePolyAt ws pos2 = some (b, pos3)) :
    BvPoly.parsePairsAt ws (k + 1) pos = some (pairs ++ [(a, b)], pos3) := by
  induction k generalizing pos pairs with
  | zero =>
    simp only [BvPoly.parsePairsAt, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    simp [BvPoly.parsePairsAt, ha, hb]
  | succ k ih =>
    simp only [BvPoly.parsePairsAt, Option.bind_eq_bind] at hp
    cases h1 : BvPoly.parsePolyAt ws pos with
    | none => rw [h1] at hp; simp at hp
    | some p1 =>
      rcases p1 with ⟨a0, q1⟩; rw [h1, Option.bind_some] at hp
      cases h2 : BvPoly.parsePolyAt ws q1 with
      | none => rw [h2] at hp; simp at hp
      | some p2 =>
        rcases p2 with ⟨b0, q2⟩; rw [h2, Option.bind_some] at hp
        cases h3 : BvPoly.parsePairsAt ws k q2 with
        | none => rw [h3] at hp; simp at hp
        | some p3 =>
          rcases p3 with ⟨rest, q3⟩; rw [h3, Option.bind_some] at hp
          simp only [Option.some.injEq, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, rfl⟩
          conv => lhs; unfold BvPoly.parsePairsAt
          simp only [Option.bind_eq_bind, h1, h2, Option.bind_some]
          rw [ih h3]
          simp [List.cons_append]

theorem parsePolysAt_snoc {ws : List (BitVec 64)} {k pos pos1 pos2 : Nat}
    {polys : List (List BvPoly.BvTerm)} {p : List BvPoly.BvTerm}
    (hp : BvPoly.parsePolysAt ws k pos = some (polys, pos1))
    (h1 : BvPoly.parsePolyAt ws pos1 = some (p, pos2)) :
    BvPoly.parsePolysAt ws (k + 1) pos = some (polys ++ [p], pos2) := by
  induction k generalizing pos polys with
  | zero =>
    simp only [BvPoly.parsePolysAt, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    simp [BvPoly.parsePolysAt, h1]
  | succ k ih =>
    simp only [BvPoly.parsePolysAt, Option.bind_eq_bind] at hp
    cases ha : BvPoly.parsePolyAt ws pos with
    | none => rw [ha] at hp; simp at hp
    | some pa =>
      rcases pa with ⟨a0, q1⟩; rw [ha, Option.bind_some] at hp
      cases hr : BvPoly.parsePolysAt ws k q1 with
      | none => rw [hr] at hp; simp at hp
      | some pr =>
        rcases pr with ⟨rest, q2⟩; rw [hr, Option.bind_some] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        conv => lhs; unfold BvPoly.parsePolysAt
        simp only [Option.bind_eq_bind, ha, Option.bind_some]
        rw [ih hr]
        simp [List.cons_append]

/-- Mode-0 `subBvp` clause bridge: if `BvPolyValid p` (`mode = 0`), every hypothesis vanishes when
`¬ evalBoolNode concl`, and `¬ evalBoolNode concl` implies `evalSop lhsProds ≠ evalSop rhsProds`,
then `evalBoolNode concl` holds! -/
theorem subBvp_mode0_of_check {prob : SundanceProb} (M : Model (probToSig prob)) (ρ : VarEnv M)
    {p : BvPoly.BvPolyProb} {concl : TermId} {env : Nat → BitVec p.width}
    (hv : BvPoly.BvPolyValid p) (hmode : p.mode = 0)
    (hhyps : ¬ evalBoolNode (probToDag prob) M ρ concl → BvPoly.HypsZero env p.hyps)
    (hgoal : ¬ evalBoolNode (probToDag prob) M ρ concl →
      BvPoly.evalSop env p.lhsProds ≠ BvPoly.evalSop env p.rhsProds) :
    evalBoolNode (probToDag prob) M ρ concl := by
  apply Classical.byContradiction
  intro hnc
  exact hgoal hnc (subBvp_eq_sound rfl hv hmode env (hhyps hnc))

/-- Mode-1 `subBvp` clause bridge: if `BvPolyValid p` (`mode = 1`) and every hypothesis vanishes
when `¬ evalBoolNode concl`, then `evalBoolNode concl` holds! -/
theorem subBvp_mode1_of_check {prob : SundanceProb} (M : Model (probToSig prob)) (ρ : VarEnv M)
    {p : BvPoly.BvPolyProb} {concl : TermId} {env : Nat → BitVec p.width}
    (hv : BvPoly.BvPolyValid p) (hmode : p.mode = 1)
    (hhyps : ¬ evalBoolNode (probToDag prob) M ρ concl → BvPoly.HypsZero env p.hyps) :
    evalBoolNode (probToDag prob) M ρ concl := by
  apply Classical.byContradiction
  intro hnc
  exact subBvp_unsat_sound rfl hv hmode env (hhyps hnc)

/-! ## 5. ASCII DIMACS Scanner & Parser Equivalence (`subLrat`) -/

theorem dimacs_isWs_iff (b : UInt8) :
    (b.toNat = 32 ∨ (9 ≤ b.toNat ∧ b.toNat ≤ 13)) ↔ isDimacsWs b = true := by
  unfold isDimacsWs
  constructor
  · intro h
    rcases h with h32 | ⟨h9, h13⟩
    · have : b = 32 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h32)
      subst this; rfl
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      right; exact ⟨by change (9 : Nat) ≤ b.toNat; omega, by change b.toNat ≤ 13; omega⟩
  · intro h
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | ⟨h9, h13⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h9, h13⟩

theorem dimacs_isDigit_iff (b : UInt8) :
    (48 ≤ b.toNat ∧ b.toNat ≤ 57) ↔ isDimacsDigit b = true := by
  unfold isDimacsDigit
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rfl

private theorem isDimacsWs_eq_dimacs (b : UInt8) : isDimacsWs b = Dimacs.isDimacsWs b := rfl
private theorem isDimacsDigit_eq_dimacs (b : UInt8) :
    isDimacsDigit b = Dimacs.isDimacsDigit b := rfl
private theorem skipWsComments_eq_dimacs (bs : List UInt8) :
    skipWsComments bs = Dimacs.skipWsComments bs := rfl
private theorem parseNat_eq_dimacs (bs : List UInt8) :
    parseNat bs = Dimacs.parseNat bs := rfl
private theorem parseClause_eq_dimacs (mv : Nat) (bs : List UInt8) :
    parseClause mv bs = Dimacs.parseClause mv bs := rfl

theorem skipWsCommentsAux_step_inC (b : UInt8) (bs : List UInt8) :
    skipWsCommentsAux true (b :: bs) =
      if b.toNat = 10 then skipWsCommentsAux false bs else skipWsCommentsAux true bs := by
  by_cases h : b.toNat = 10
  · have hb : b = 10 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
    subst hb; simp [skipWsCommentsAux, Dimacs.skipWsCommentsAux]
  · simp only [h, ↓reduceIte]
    have hne : b ≠ 10 := fun heq => h (congrArg UInt8.toNat heq)
    dsimp only [skipWsCommentsAux]
    rw [Dimacs.skipWsCommentsAux.eq_3]; exact hne

theorem skipWsCommentsAux_step_normal (b : UInt8) (bs : List UInt8) :
    skipWsCommentsAux false (b :: bs) =
      if isDimacsWs b then skipWsCommentsAux false bs
      else if b.toNat = 99 then skipWsCommentsAux true bs
      else b :: bs := by
  dsimp only [skipWsCommentsAux, Dimacs.skipWsCommentsAux]
  rw [← isDimacsWs_eq_dimacs]
  by_cases hws : isDimacsWs b = true
  · simp [hws]
  · simp only [hws, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : b.toNat = 99
    · have hb : b = 99 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hc)
      subst hb; simp
    · have hne : (b == 99) = false := beq_false_of_ne (fun heq => hc (congrArg UInt8.toNat heq))
      simp [hc, hne]

theorem parseDigitsAux_cons_digit {acc : Nat} {b : UInt8} {bs : List UInt8}
    (hd : isDimacsDigit b = true) (hlt : acc * 10 + (b.toNat - 48) < dimacsBound) :
    parseDigitsAux acc (b :: bs) = parseDigitsAux (acc * 10 + (b.toNat - 48)) bs := by
  dsimp only [parseDigitsAux, Dimacs.parseDigitsAux]
  rw [← isDimacsDigit_eq_dimacs]
  have hlt' : acc * 10 + (b.toNat - 48) < Dimacs.dimacsBound := hlt
  simp [hd, hlt']

theorem parseDigitsAux_cons_ws {acc : Nat} {b : UInt8} {bs : List UInt8}
    (hws : isDimacsWs b = true) :
    parseDigitsAux acc (b :: bs) = some (acc, b :: bs) := by
  have hnd : isDimacsDigit b = false := by
    have h1 := (dimacs_isWs_iff b).mpr hws
    cases hd : isDimacsDigit b
    · rfl
    · have h2 := (dimacs_isDigit_iff b).mpr hd; omega
  dsimp only [parseDigitsAux, Dimacs.parseDigitsAux]
  rw [← isDimacsDigit_eq_dimacs, ← isDimacsWs_eq_dimacs]
  simp [hnd, hws]

theorem parseDigitsAux_nil (acc : Nat) :
    parseDigitsAux acc [] = some (acc, []) := rfl

theorem parseNat_cons_digit {b : UInt8} {bs : List UInt8} (hd : isDimacsDigit b = true) :
    parseNat (b :: bs) = parseDigitsAux (b.toNat - 48) bs := by
  simp [parseNat, hd]

theorem parseClauseAux_fuel_irrel :
    ∀ {f1 f2 mv : Nat} {acc : List (Literal Nat)} {bs : List UInt8} {res},
      f1 ≤ f2 → parseClauseAux f1 mv acc bs = some res →
      parseClauseAux f2 mv acc bs = some res
  | 0, _, _, _, _, _, _, h => by cases h
  | f1 + 1, 0, _, _, _, _, hle, _ => by omega
  | f1 + 1, f2 + 1, mv, acc, bs, res, hle, h => by
    dsimp only [parseClauseAux] at h ⊢
    rw [Dimacs.parseClauseAux.eq_2] at h ⊢
    split at h
    · cases h
    · rename_i rest hsw
      cases hn : Dimacs.parseNat rest with
      | none => rw [hn] at h; cases h
      | some p =>
        rcases p with ⟨v, rest'⟩; rw [hn] at h; dsimp only at h ⊢
        split at h
        · rename_i hc; simp only [hc, ↓reduceIte]
          exact parseClauseAux_fuel_irrel (by omega) h
        · cases h
    · rename_i b rest hne hsw
      cases hn : Dimacs.parseNat (b :: rest) with
      | none => rw [hn] at h; cases h
      | some p =>
        rcases p with ⟨v, rest'⟩; rw [hn] at h
        cases v with
        | zero => exact h
        | succ v' =>
          by_cases hc : (decide (1 ≤ v' + 1) && decide (v' + 1 ≤ mv)) = true
          · simp only [hc, ↓reduceIte] at h ⊢
            exact parseClauseAux_fuel_irrel (by omega) h
          · simp only [hc] at h; cases h

private theorem parseDigitsAux_len_le {acc : Nat} {bs rest : List UInt8} {v : Nat}
    (h : parseDigitsAux acc bs = some (v, rest)) : rest.length ≤ bs.length := by
  induction bs generalizing acc with
  | nil =>
    simp [parseDigitsAux, Dimacs.parseDigitsAux] at h
    rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
  | cons b bs ih =>
    dsimp only [parseDigitsAux, Dimacs.parseDigitsAux] at h
    split at h
    · split at h
      · exact Nat.le_trans (ih h) (Nat.le_succ _)
      · cases h
    · split at h
      · cases h; exact Nat.le_refl _
      · cases h

theorem parseNat_len_lt {bs rest : List UInt8} {v : Nat}
    (h : parseNat bs = some (v, rest)) : rest.length < bs.length := by
  cases bs with
  | nil => cases h
  | cons b bs =>
    unfold parseNat at h
    by_cases hd : isDimacsDigit b = true
    · simp only [hd, ↓reduceIte] at h
      exact Nat.lt_succ_of_le (parseDigitsAux_len_le h)
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem skipWsCommentsAux_len_le :
    ∀ (inC : Bool) (bs : List UInt8), (skipWsCommentsAux inC bs).length ≤ bs.length
  | true, [] => Nat.le_refl 0
  | true, b :: bs => by
    rw [skipWsCommentsAux_step_inC]
    split
    · exact Nat.le_trans (skipWsCommentsAux_len_le false bs) (Nat.le_succ _)
    · exact Nat.le_trans (skipWsCommentsAux_len_le true bs) (Nat.le_succ _)
  | false, [] => Nat.le_refl 0
  | false, b :: bs => by
    rw [skipWsCommentsAux_step_normal]
    split
    · exact Nat.le_trans (skipWsCommentsAux_len_le false bs) (Nat.le_succ _)
    · split
      · exact Nat.le_trans (skipWsCommentsAux_len_le true bs) (Nat.le_succ _)
      · exact Nat.le_refl _

theorem skipWsComments_len_le (bs : List UInt8) : (skipWsComments bs).length ≤ bs.length :=
  skipWsCommentsAux_len_le false bs

theorem parseClauseAux_step_zero {fuel mv : Nat} {acc : List (Literal Nat)}
    {bs rest rest' : List UInt8} {b : UInt8}
    (hsw : skipWsComments bs = b :: rest) (hne : b ≠ 45)
    (hnat : parseNat (b :: rest) = some (0, rest')) :
    parseClauseAux (fuel + 1) mv acc bs = some (CNF.Clause.ofLiterals acc.reverse, rest') := by
  dsimp only [parseClauseAux]
  rw [Dimacs.parseClauseAux.eq_2, ← skipWsComments_eq_dimacs, hsw]
  split
  · rename_i heq; cases heq
  · rename_i r heq; exact absurd (List.cons.inj heq).1 hne
  · rename_i b' r' _ heq
    have ⟨hb, hr⟩ := List.cons.inj heq; subst hb; subst hr
    rw [← parseNat_eq_dimacs, hnat]; rfl

theorem parseClauseAux_step_pos {fuel mv v : Nat} {acc : List (Literal Nat)}
    {bs rest rest' : List UInt8} {b : UInt8}
    (hsw : skipWsComments bs = b :: rest) (hne : b ≠ 45)
    (hnat : parseNat (b :: rest) = some (v, rest'))
    (hv1 : 1 ≤ v) (hvm : v ≤ mv) :
    parseClauseAux (fuel + 1) mv acc bs =
      parseClauseAux fuel mv ((v, true) :: acc) rest' := by
  dsimp only [parseClauseAux]
  rw [Dimacs.parseClauseAux.eq_2, ← skipWsComments_eq_dimacs, hsw]
  split
  · rename_i heq; cases heq
  · rename_i r heq; exact absurd (List.cons.inj heq).1 hne
  · rename_i b' r' _ heq
    have ⟨hb, hr⟩ := List.cons.inj heq; subst hb; subst hr
    rw [← parseNat_eq_dimacs, hnat]
    cases v with
    | zero => omega
    | succ v' => simp [hv1, hvm]

theorem parseClauseAux_step_neg {fuel mv v : Nat} {acc : List (Literal Nat)}
    {bs rest rest' : List UInt8}
    (hsw : skipWsComments bs = 45 :: rest)
    (hnat : parseNat rest = some (v, rest'))
    (hv1 : 1 ≤ v) (hvm : v ≤ mv) :
    parseClauseAux (fuel + 1) mv acc bs =
      parseClauseAux fuel mv ((v, false) :: acc) rest' := by
  dsimp only [parseClauseAux]
  rw [Dimacs.parseClauseAux.eq_2, ← skipWsComments_eq_dimacs, hsw]
  split
  · rename_i heq; cases heq
  · rename_i r heq
    have hr := (List.cons.inj heq).2; subst hr
    rw [← parseNat_eq_dimacs, hnat]
    simp [hv1, hvm]
  · rename_i b' r' hne heq
    exact absurd (List.cons.inj heq).1.symm hne

theorem parseClauses_step {mv k : Nat} {cnf : CNF Nat} {bs bs' : List UInt8}
    {cl : CNF.Clause Nat}
    (hcl : parseClause mv bs = some (cl, bs')) :
    parseClauses mv (k + 1) cnf bs = parseClauses mv k (cnf.add cl) bs' := by
  dsimp only [parseClauses, Dimacs.parseClauses]
  rw [← parseClause_eq_dimacs, hcl]; rfl

theorem parseClauses_done {mv : Nat} {cnf : CNF Nat} {bs : List UInt8}
    (hsw : skipWsComments bs = []) :
    parseClauses mv 0 cnf bs = some cnf := by
  dsimp only [parseClauses, Dimacs.parseClauses]
  rw [← skipWsComments_eq_dimacs, hsw]; rfl

/-! ## 6. Typing-Free Boolean Elimination, `LitMap` Uniqueness & `subLrat_of_check` -/

/-- Typing-free `not` elimination over `extendDag prob cert` (requires `CertDagWf` only,
NO `ProbTyped`!). -/
theorem evalBoolNode_not_elim {prob : SundanceProb} {cert : SundanceCert}
    (hwf : CertDagWf prob cert)
    (M : Model (dagToSig (extendDag prob cert))) (ρ : VarEnv M) {tid : TermId} {n : NodeRec}
    (hn : prob.nodes[tid.toNat]? = some n) (hop : n.op = NodeOp.not.toUInt16)
    (har : n.ar = .inline1) (htid : evalBoolNode (extendDag prob cert) M ρ tid) :
    ¬ evalBoolNode (extendDag prob cert) M ρ n.a0 := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have hnE : (extendDag prob cert).nodes[tid.toNat]? = some n := by
    simp [extendDag, Array.getElem?_append_left hiSz, hn]
  have ⟨_, hsidLt, hchLt⟩ := hwf.2.1.2 tid.toNat (by simp [extendDag]; omega) n hnE
  obtain ⟨σ, hσ, _⟩ := resolveSort_of_dagWf hwf.2.1 hsidLt
  have ha0Lt : n.a0.toNat < tid.toNat := hchLt n.a0.toNat (by simp [dagNodeChildIds, har])
  unfold evalBoolNode at htid ⊢
  rw [evalDagNode_inline1 (extendDag prob cert) M ρ hnE
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har ha0Lt] at htid
  cases hev0 : evalDagNode (extendDag prob cert) M ρ n.a0.toNat with
  | none => rw [hev0] at htid; exact htid.elim
  | some v0 =>
    rw [hev0] at htid
    rcases v0 with ⟨σ0, val0⟩
    cases σ0 with
    | bool => exact htid
    | _ => simp [evalUnaryOp] at htid

/-- Typing-free `or` (`inline2`) elimination over `extendDag prob cert`. -/
theorem evalBoolNode_or_inline2_elim {prob : SundanceProb} {cert : SundanceCert}
    (hwf : CertDagWf prob cert)
    (M : Model (dagToSig (extendDag prob cert))) (ρ : VarEnv M) {tid : TermId} {n : NodeRec}
    (hn : prob.nodes[tid.toNat]? = some n) (hop : n.op = NodeOp.or.toUInt16)
    (har : n.ar = .inline2) (htid : evalBoolNode (extendDag prob cert) M ρ tid) :
    evalBoolNode (extendDag prob cert) M ρ n.a0 ∨ evalBoolNode (extendDag prob cert) M ρ n.a1 := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have hnE : (extendDag prob cert).nodes[tid.toNat]? = some n := by
    simp [extendDag, Array.getElem?_append_left hiSz, hn]
  have ⟨_, hsidLt, hchLt⟩ := hwf.2.1.2 tid.toNat (by simp [extendDag]; omega) n hnE
  obtain ⟨σ, hσ, _⟩ := resolveSort_of_dagWf hwf.2.1 hsidLt
  have ha0Lt : n.a0.toNat < tid.toNat := hchLt n.a0.toNat (by simp [dagNodeChildIds, har])
  have ha1Lt : n.a1.toNat < tid.toNat := hchLt n.a1.toNat (by simp [dagNodeChildIds, har])
  unfold evalBoolNode at htid ⊢
  rw [evalDagNode_inline2 (extendDag prob cert) M ρ hnE
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har ha0Lt ha1Lt] at htid
  cases hev0 : evalDagNode (extendDag prob cert) M ρ n.a0.toNat with
  | none => rw [hev0] at htid; exact htid.elim
  | some v0 =>
    cases hev1 : evalDagNode (extendDag prob cert) M ρ n.a1.toNat with
    | none => rw [hev0, hev1] at htid; exact htid.elim
    | some v1 =>
      rw [hev0, hev1] at htid
      rcases v0 with ⟨σ0, val0⟩; rcases v1 with ⟨σ1, val1⟩
      cases σ0 with
      | bool =>
        cases σ1 with
        | bool => exact htid
        | _ => exact htid.elim
      | _ => exact htid.elim

/-- Typing-free `and` (`inline2`) elimination over `extendDag prob cert`. -/
theorem evalBoolNode_and_inline2_elim {prob : SundanceProb} {cert : SundanceCert}
    (hwf : CertDagWf prob cert)
    (M : Model (dagToSig (extendDag prob cert))) (ρ : VarEnv M) {tid : TermId} {n : NodeRec}
    (hn : prob.nodes[tid.toNat]? = some n) (hop : n.op = NodeOp.and.toUInt16)
    (har : n.ar = .inline2) (htid : evalBoolNode (extendDag prob cert) M ρ tid) :
    evalBoolNode (extendDag prob cert) M ρ n.a0 ∧ evalBoolNode (extendDag prob cert) M ρ n.a1 := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have hnE : (extendDag prob cert).nodes[tid.toNat]? = some n := by
    simp [extendDag, Array.getElem?_append_left hiSz, hn]
  have ⟨_, hsidLt, hchLt⟩ := hwf.2.1.2 tid.toNat (by simp [extendDag]; omega) n hnE
  obtain ⟨σ, hσ, _⟩ := resolveSort_of_dagWf hwf.2.1 hsidLt
  have ha0Lt : n.a0.toNat < tid.toNat := hchLt n.a0.toNat (by simp [dagNodeChildIds, har])
  have ha1Lt : n.a1.toNat < tid.toNat := hchLt n.a1.toNat (by simp [dagNodeChildIds, har])
  unfold evalBoolNode at htid ⊢
  rw [evalDagNode_inline2 (extendDag prob cert) M ρ hnE
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har ha0Lt ha1Lt] at htid
  cases hev0 : evalDagNode (extendDag prob cert) M ρ n.a0.toNat with
  | none => rw [hev0] at htid; exact htid.elim
  | some v0 =>
    cases hev1 : evalDagNode (extendDag prob cert) M ρ n.a1.toNat with
    | none => rw [hev0, hev1] at htid; exact htid.elim
    | some v1 =>
      rw [hev0, hev1] at htid
      rcases v0 with ⟨σ0, val0⟩; rcases v1 with ⟨σ1, val1⟩
      cases σ0 with
      | bool =>
        cases σ1 with
        | bool => exact htid
        | _ => exact htid.elim
      | _ => exact htid.elim

private theorem mapM_castVal?_bool_inv {sig : Sig} {M : Model sig} :
    ∀ {xs : List (Option (Σ σ : SmtSort, M.Val σ))} {ps : List Prop},
      xs.mapM (castVal? .bool) = some ps →
      ∃ (hlen : ps.length = xs.length),
      ∀ k (hk : k < xs.length), xs[k] = some ⟨.bool, ps[k]'(by omega)⟩
  | [], [], _ => ⟨rfl, fun _ hk => by simp at hk⟩
  | [], _ :: _, h => by cases h
  | x :: xs, ps, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hc : castVal? .bool x with
    | none => rw [hc] at h; simp at h
    | some p =>
      rw [hc, Option.bind_some] at h
      cases hr : xs.mapM (castVal? .bool) with
      | none => rw [hr] at h; simp at h
      | some rest =>
        rw [hr, Option.bind_some] at h
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hget⟩ := mapM_castVal?_bool_inv hr
        refine ⟨by simp [hlen], fun k hk => ?_⟩
        cases k with
        | zero =>
          cases x with
          | none => cases hc
          | some v =>
            rcases v with ⟨σ, val⟩
            dsimp only [castVal?] at hc
            split at hc
            · rename_i hσ; subst hσ; cases hc; rfl
            · cases hc
        | succ k => exact hget k (by simp at hk; omega)

/-- Typing-free `or` (`pooled`) elimination over `extendDag prob cert`. -/
theorem evalBoolNode_or_pooled_elim {prob : SundanceProb} {cert : SundanceCert}
    (hwf : CertDagWf prob cert)
    (M : Model (dagToSig (extendDag prob cert))) (ρ : VarEnv M) {tid : TermId} {n : NodeRec}
    (hn : prob.nodes[tid.toNat]? = some n) (hop : n.op = NodeOp.or.toUInt16)
    (har : n.ar = .pooled) (hpLe : n.a0.toNat + n.a1.toNat ≤ prob.pool.size)
    (htid : evalBoolNode (extendDag prob cert) M ρ tid) :
    ∃ k < n.a1.toNat, ∃ dk, prob.pool[n.a0.toNat + k]? = some dk ∧
      evalBoolNode (extendDag prob cert) M ρ dk := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have hnE : (extendDag prob cert).nodes[tid.toNat]? = some n := by
    simp [extendDag, Array.getElem?_append_left hiSz, hn]
  have hpLeE : n.a0.toNat + n.a1.toNat ≤ (extendDag prob cert).pool.size := by
    simp [extendDag]; omega
  have ⟨_, hsidLt, _⟩ := hwf.2.1.2 tid.toNat (by simp [extendDag]; omega) n hnE
  obtain ⟨σ, hσ, _⟩ := resolveSort_of_dagWf hwf.2.1 hsidLt
  unfold evalBoolNode at htid
  rw [evalDagNode_pooled_other (extendDag prob cert) M ρ hnE
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har hpLeE (by decide) (by decide)] at htid
  dsimp only [evalPooledOp] at htid
  have hextr : (extendDag prob cert).pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) =
      prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) :=
    array_extract_append_left prob.pool cert.poolX _ _ hpLe
  rw [hextr] at htid
  cases hm : List.mapM (castVal? .bool) _ with
  | none => rw [hm] at htid; exact htid.elim
  | some ps =>
    rw [hm] at htid
    obtain ⟨hlen, hget⟩ := mapM_castVal?_bool_inv hm
    have hor : Core.smtOrN ps := htid
    obtain ⟨p, hpMem, hp⟩ := (Core.orN_iff ps).mp hor
    obtain ⟨k, hkPs, rfl⟩ := List.mem_iff_getElem.mp hpMem
    have hlenIds :
        (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.length =
        n.a1.toNat := by simp; omega
    have hkLt : k < n.a1.toNat := by simp only [List.length_map] at hlen; omega
    have hltP : n.a0.toNat + k < prob.pool.size := by omega
    refine ⟨k, hkLt, prob.pool[n.a0.toNat + k], Array.getElem?_eq_getElem hltP, ?_⟩
    have hvk := hget k (by simp only [List.length_map]; omega)
    simp only [List.getElem_map, Array.getElem_toList, Array.getElem_extract] at hvk
    split at hvk
    · have hvk' : evalDagNode (extendDag prob cert) M ρ (prob.pool[n.a0.toNat + k]'hltP).toNat =
          some ⟨.bool, ps[k]⟩ := hvk
      unfold evalBoolNode; rw [hvk']; exact hp
    · cases hvk

/-- Typing-free `and` (`pooled`) projection over `extendDag prob cert`. -/
theorem evalBoolNode_and_pooled_proj {prob : SundanceProb} {cert : SundanceCert}
    (hwf : CertDagWf prob cert)
    (M : Model (dagToSig (extendDag prob cert))) (ρ : VarEnv M) {tid : TermId} {n : NodeRec}
    (hn : prob.nodes[tid.toNat]? = some n) (hop : n.op = NodeOp.and.toUInt16)
    (har : n.ar = .pooled) (hpLe : n.a0.toNat + n.a1.toNat ≤ prob.pool.size)
    (htid : evalBoolNode (extendDag prob cert) M ρ tid)
    {k : Nat} {ck : TermId} (hk : k < n.a1.toNat)
    (hck : prob.pool[n.a0.toNat + k]? = some ck) :
    evalBoolNode (extendDag prob cert) M ρ ck := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have hnE : (extendDag prob cert).nodes[tid.toNat]? = some n := by
    simp [extendDag, Array.getElem?_append_left hiSz, hn]
  have hpLeE : n.a0.toNat + n.a1.toNat ≤ (extendDag prob cert).pool.size := by
    simp [extendDag]; omega
  have ⟨_, hsidLt, _⟩ := hwf.2.1.2 tid.toNat (by simp [extendDag]; omega) n hnE
  obtain ⟨σ, hσ, _⟩ := resolveSort_of_dagWf hwf.2.1 hsidLt
  unfold evalBoolNode at htid
  rw [evalDagNode_pooled_other (extendDag prob cert) M ρ hnE
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har hpLeE (by decide) (by decide)] at htid
  dsimp only [evalPooledOp] at htid
  have hextr : (extendDag prob cert).pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) =
      prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat) :=
    array_extract_append_left prob.pool cert.poolX _ _ hpLe
  rw [hextr] at htid
  cases hm : List.mapM (castVal? .bool) _ with
  | none => rw [hm] at htid; exact htid.elim
  | some ps =>
    rw [hm] at htid
    obtain ⟨hlen, hget⟩ := mapM_castVal?_bool_inv hm
    have hand : Core.smtAndN ps := htid
    have hlenIds :
        (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.length =
        n.a1.toNat := by simp; omega
    have hkPs : k < ps.length := by simp only [List.length_map] at hlen; omega
    have hvk := hget k (by simp only [List.length_map]; omega)
    simp only [List.getElem_map, Array.getElem_toList, Array.getElem_extract] at hvk
    have hltP : n.a0.toNat + k < prob.pool.size := by omega
    rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hck
    change (if _ : (prob.pool[n.a0.toNat + k]'hltP).toNat < tid.toNat then _ else _) = _ at hvk
    rw [hck] at hvk
    split at hvk
    · unfold evalBoolNode; rw [hvk]
      exact (Core.andN_iff ps).mp hand ps[k] (List.getElem_mem hkPs)
    · cases hvk

/-- If `litMap` has pairwise-distinct `varId`s and `litMap[j]? = some e`, then
`litMapLookup litMap e.varId.toNat = some e.termId`. -/
theorem litMapLookup_of_unique_idx {litMap : Array LitMapEntry} {j : Nat} {e : LitMapEntry}
    (hj : litMap[j]? = some e)
    (huniq : ∀ a b, a < b → b < litMap.size →
      ∀ ea eb, litMap[a]? = some ea → litMap[b]? = some eb → ea.varId ≠ eb.varId) :
    litMapLookup litMap e.varId.toNat = some e.termId := by
  have hjLt : j < litMap.size := by
    cases Nat.lt_or_ge j litMap.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hj; cases hj
  have hjEq : litMap[j] = e := by
    rw [Array.getElem?_eq_getElem hjLt, Option.some.injEq] at hj; exact hj
  have hfind : litMap.find? (fun x => x.varId.toNat == e.varId.toNat) = some e := by
    rw [Array.find?_eq_some_iff_getElem]
    refine ⟨by simp, j, hjLt, hjEq, fun k hk => ?_⟩
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    intro hEq
    have hvar : litMap[k].varId = e.varId := by
      rw [← @UInt32.ofNat_toNat litMap[k].varId, ← @UInt32.ofNat_toNat e.varId, hEq]
    exact huniq k j hk hjLt litMap[k] e (Array.getElem?_eq_getElem (by omega)) hj hvar
  unfold litMapLookup; rw [hfind]; rfl

/-- If `tid` holds semantically in `extendDag prob cert` and matches some literal code in
`clCodes` via `litMap`, then the decoded DIMACS clause `cl` has a satisfied literal under
`dimacsLitHolds`. -/
theorem lrat_lit_holds_of_match {prob : SundanceProb} {cert : SundanceCert}
    (hwf : CertDagWf prob cert)
    (M : Model (dagToSig (extendDag prob cert))) (ρ : VarEnv M)
    {litMap : Array LitMapEntry} {clCodes : List (BitVec 64)} {cl : CNF.Clause Nat}
    {tid : TermId}
    (hcls : cl.literals = clCodes.map decodeClCode)
    (hmatch : ClCodesMatchLit prob litMap clCodes tid)
    (htid : evalBoolNode (extendDag prob cert) M ρ tid) :
    ∃ l ∈ cl.literals, dimacsLitHolds (extendDag prob cert) M ρ litMap l := by
  obtain ⟨c, hcMem, hcase⟩ := hmatch
  refine ⟨decodeClCode c, hcls ▸ List.mem_map.mpr ⟨c, hcMem, rfl⟩, ?_⟩
  unfold dimacsLitHolds decodeClCode
  dsimp only
  rcases hcase with ⟨h0, hlk⟩ | ⟨h1, n, hn, hop, har, hlk⟩
  · simp only [hlk, h0, beq_self_eq_true, ↓reduceIte]; exact htid
  · simp only [hlk, h1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact evalBoolNode_not_elim hwf M ρ hn hop har htid

theorem lrat_clause_holds_of_or_pooled {prob : SundanceProb} {cert : SundanceCert}
    (hwf : CertDagWf prob cert)
    (M : Model (dagToSig (extendDag prob cert))) (ρ : VarEnv M)
    {litMap : Array LitMapEntry} {clCodes : List (BitVec 64)} {cl : CNF.Clause Nat}
    {tid : TermId} {n : NodeRec}
    (hcls : cl.literals = clCodes.map decodeClCode)
    (hn : prob.nodes[tid.toNat]? = some n) (hop : n.op = NodeOp.or.toUInt16)
    (har : n.ar = .pooled) (hpLe : n.a0.toNat + n.a1.toNat ≤ prob.pool.size)
    (hall : ∀ k < n.a1.toNat, ∃ dk, prob.pool[n.a0.toNat + k]? = some dk ∧
      ClCodesMatchLit prob litMap clCodes dk)
    (htid : evalBoolNode (extendDag prob cert) M ρ tid) :
    ∃ l ∈ cl.literals, dimacsLitHolds (extendDag prob cert) M ρ litMap l := by
  obtain ⟨k, hk, dk, hdk, hdkHolds⟩ := evalBoolNode_or_pooled_elim hwf M ρ hn hop har hpLe htid
  obtain ⟨dk', hdk', hmatch⟩ := hall k hk
  rw [hdk, Option.some.injEq] at hdk'; subst hdk'
  exact lrat_lit_holds_of_match hwf M ρ hcls hmatch hdkHolds

theorem lrat_clause_holds_of_and_inline2 {prob : SundanceProb} {cert : SundanceCert}
    (hwf : CertDagWf prob cert)
    (M : Model (dagToSig (extendDag prob cert))) (ρ : VarEnv M)
    {litMap : Array LitMapEntry} {clCodes : List (BitVec 64)} {cl : CNF.Clause Nat}
    {tid : TermId} {n : NodeRec}
    (hcls : cl.literals = clCodes.map decodeClCode)
    (hn : prob.nodes[tid.toNat]? = some n) (hop : n.op = NodeOp.and.toUInt16)
    (har : n.ar = .inline2)
    (hmatch : ClCodesMatchLit prob litMap clCodes n.a0 ∨
      ClCodesMatchLit prob litMap clCodes n.a1)
    (htid : evalBoolNode (extendDag prob cert) M ρ tid) :
    ∃ l ∈ cl.literals, dimacsLitHolds (extendDag prob cert) M ρ litMap l := by
  have ⟨h0, h1⟩ := evalBoolNode_and_inline2_elim hwf M ρ hn hop har htid
  rcases hmatch with hm0 | hm1
  · exact lrat_lit_holds_of_match hwf M ρ hcls hm0 h0
  · exact lrat_lit_holds_of_match hwf M ρ hcls hm1 h1

theorem lrat_clause_holds_of_and_pooled {prob : SundanceProb} {cert : SundanceCert}
    (hwf : CertDagWf prob cert)
    (M : Model (dagToSig (extendDag prob cert))) (ρ : VarEnv M)
    {litMap : Array LitMapEntry} {clCodes : List (BitVec 64)} {cl : CNF.Clause Nat}
    {tid : TermId} {n : NodeRec} {k : Nat} {ck : TermId}
    (hcls : cl.literals = clCodes.map decodeClCode)
    (hn : prob.nodes[tid.toNat]? = some n) (hop : n.op = NodeOp.and.toUInt16)
    (har : n.ar = .pooled) (hpLe : n.a0.toNat + n.a1.toNat ≤ prob.pool.size)
    (hk : k < n.a1.toNat) (hck : prob.pool[n.a0.toNat + k]? = some ck)
    (hmatch : ClCodesMatchLit prob litMap clCodes ck)
    (htid : evalBoolNode (extendDag prob cert) M ρ tid) :
    ∃ l ∈ cl.literals, dimacsLitHolds (extendDag prob cert) M ρ litMap l := by
  have hckHolds := evalBoolNode_and_pooled_proj hwf M ρ hn hop har hpLe htid hk hck
  exact lrat_lit_holds_of_match hwf M ρ hcls hmatch hckHolds

/-- Top-level `sc_check_sub_lrat` refutation bridge over `extendDag prob cert`. -/
theorem subLrat_of_check {prob : SundanceProb} {cert : SundanceCert}
    (M : Model (dagToSig (extendDag prob cert))) (ρ : VarEnv M)
    {litMap : Array LitMapEntry} {dimacsBytes lratBytes : List UInt8} {workLen : Nat}
    {cnf : CNF Nat}
    (hparse : parseDimacs dimacsBytes = some cnf)
    (hrun : runLratCheckBytes dimacsBytes lratBytes workLen = true)
    (hclauses : ∀ cl ∈ cnf.clauses.toList,
      ∃ l ∈ cl.literals, dimacsLitHolds (extendDag prob cert) M ρ litMap l) :
    cnf.Unsat ∧ False := by
  obtain ⟨cnf', hparse', hunsat'⟩ := runLratCheckBytes_sound hrun
  have hEq : cnf = cnf' := Option.some.inj (hparse.symm.trans hparse')
  subst hEq
  exact ⟨hunsat',
    subLrat_sound (extendDag prob cert) M ρ litMap dimacsBytes cnf hparse hunsat' hclauses⟩

end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
