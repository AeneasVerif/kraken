/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Lib.WireCert
import Init.Omega

/-!
# Full SMT-LIB `ProbNodeTyped` & Fundamental `evalDagNode_of_probTyped` (`DagEvalTyped`)

Pure `<= std3` semantic typing specification matching `sc_check_node_typed_one` /
`sc_check_prob_typed` 1-to-1 across ALL supported `SmtExt.evalDagNode` operators:
- Core Bool, Eq/Distinct, ITE, Purify, SymRef, SymApp, Quantifiers (`forall`/`exists`),
- Int & Real arithmetic (`neg`/`abs`/`add`/`sub`/`mul`/`div`/`mod`/`divTotal`/`modTotal`/
  `le`/`lt`/`ge`/`gt`/`pow2`/`log2`/`isPow2`/`toReal`/`toInt`/`isInt`/`*DivByZero`),
- All 47 BitVec operators (`0x0040..0x006E`, including indexed `extract`/`zext`/`sext`/
  `repeat`/`rotl`/`rotr`/`intToBv` and variadic pooled forms),
- Theory of Arrays (`arraySelect`, `arrayStore`, `arrayConst`, `arrayDeqDiff`),
- Algebraic Datatypes (`dtTester`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.Lib

open LeanQbe.T
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check

@[expose] public section

/-! ## 1. `ProbNodeTyped` Matching `sc_check_node_typed_one` 1-to-1 -/

/-- Convenience: `SortKind` of `prob.sorts[sid]?`. -/
def probSortKind (prob : SundanceProb) (sid : Nat) : Option SortKind :=
  (prob.sorts[sid]?).map SortRec.kind

/-- Convenience: `sortId` of `prob.nodes[tid]?`. -/
def probNodeSortId (prob : SundanceProb) (tid : Nat) : Option Nat :=
  (prob.nodes[tid]?).map (fun n => n.sortId.toNat)

/-- Sum of BitVec widths of pool entries `prob.pool[off ..< off + count]`. -/
def poolBvWidthSum (prob : SundanceProb) (off : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let w :=
      match prob.pool[off]? with
      | some cid =>
        match prob.nodes[cid.toNat]? with
        | some cn =>
          match prob.sorts[cn.sortId.toNat]? with
          | some sr => sr.a.toNat
          | none => 0
        | none => 0
      | none => 0
    w + poolBvWidthSum prob (off + 1) k

/-- Exact typing condition verified by `sc_check_inline1_typed`. -/
def ProbInline1Typed (prob : SundanceProb) (n : NodeRec) (sr : SortRec) : Prop :=
  ∃ c0 : NodeRec, prob.nodes[n.a0.toNat]? = some c0 ∧
  ∃ sk0 : SortRec, prob.sorts[c0.sortId.toNat]? = some sk0 ∧
    match NodeOp.ofUInt16? n.op with
    | some .not => sk0.kind = .bool ∧ sr.kind = .bool
    | some .purify => c0.sortId = n.sortId
    | some .intNegOp | some .intAbs | some .intPow2 | some .intLog2
    | some .intDivByZero | some .modByZero => sk0.kind = .int ∧ sr.kind = .int
    | some .intIsPow2 => sk0.kind = .int ∧ sr.kind = .bool
    | some .toReal => sk0.kind = .int ∧ sr.kind = .real
    | some .toInt => sk0.kind = .real ∧ sr.kind = .int
    | some .isInt => sk0.kind = .real ∧ sr.kind = .bool
    | some .realNegOp | some .realAbs | some .realDivByZero =>
        sk0.kind = .real ∧ sr.kind = .real
    | some .bvnot | some .bvneg => sk0.kind = .bv ∧ c0.sortId = n.sortId
    | some .bvnego => sk0.kind = .bv ∧ sr.kind = .bool
    | some .ubvToInt | some .sbvToInt | some .bvSize => sk0.kind = .bv ∧ sr.kind = .int
    | some .arrayConst => sr.kind = .array ∧ c0.sortId = sr.b
    | some .dtTester =>
        sk0.kind = .dt ∧ sr.kind = .bool ∧
        ∃ dsym : SymRec, prob.syms[n.a1.toNat]? = some dsym ∧
          dsym.retSort.toNat < prob.sorts.size ∧
          dsym.argPoolOff.toNat + dsym.arity.toNat ≤ prob.pool.size ∧
          ∀ k < dsym.arity.toNat, ∃ asid, prob.pool[dsym.argPoolOff.toNat + k]? = some asid ∧
            asid.toNat < prob.sorts.size
    | _ => False

/-- Exact typing condition verified by `sc_check_inline2_typed`. -/
def ProbInline2Typed (prob : SundanceProb) (n : NodeRec) (sr : SortRec) : Prop :=
  ∃ c0 c1 : NodeRec, prob.nodes[n.a0.toNat]? = some c0 ∧ prob.nodes[n.a1.toNat]? = some c1 ∧
  ∃ sk0 sk1 : SortRec, prob.sorts[c0.sortId.toNat]? = some sk0 ∧
    prob.sorts[c1.sortId.toNat]? = some sk1 ∧
    match NodeOp.ofUInt16? n.op with
    | some .and | some .or | some .xor | some .implies =>
        sk0.kind = .bool ∧ sk1.kind = .bool ∧ sr.kind = .bool
    | some .eq | some .distinct =>
        c0.sortId = c1.sortId ∧ sr.kind = .bool
    | some .intAdd | some .intSub | some .intMul | some .intDiv | some .intMod
    | some .intDivTotal | some .intModTotal =>
        sk0.kind = .int ∧ sk1.kind = .int ∧ sr.kind = .int
    | some .intLe | some .intLt | some .intGe | some .intGt =>
        sk0.kind = .int ∧ sk1.kind = .int ∧ sr.kind = .bool
    | some .realAdd | some .realSub | some .realMul | some .realDiv | some .realDivTotal =>
        sk0.kind = .real ∧ sk1.kind = .real ∧ sr.kind = .real
    | some .realLe | some .realLt | some .realGe | some .realGt =>
        sk0.kind = .real ∧ sk1.kind = .real ∧ sr.kind = .bool
    | some .bvand | some .bvor | some .bvxor | some .bvnand | some .bvnor | some .bvxnor
    | some .bvadd | some .bvsub | some .bvmul | some .bvudiv | some .bvurem
    | some .bvsdiv | some .bvsrem | some .bvsmod | some .bvshl | some .bvlshr | some .bvashr =>
        sk0.kind = .bv ∧ c0.sortId = c1.sortId ∧ c0.sortId = n.sortId
    | some .bvcomp =>
        sk0.kind = .bv ∧ c0.sortId = c1.sortId ∧ sr.kind = .bv ∧ sr.a.toNat = 1
    | some .bvconcat =>
        sk0.kind = .bv ∧ sk1.kind = .bv ∧ sr.kind = .bv ∧
        sr.a.toNat = sk0.a.toNat + sk1.a.toNat
    | some .bvult | some .bvule | some .bvugt | some .bvuge
    | some .bvslt | some .bvsle | some .bvsgt | some .bvsge
    | some .bvuaddo | some .bvsaddo | some .bvumulo | some .bvsmulo
    | some .bvusubo | some .bvssubo | some .bvsdivo =>
        sk0.kind = .bv ∧ c0.sortId = c1.sortId ∧ sr.kind = .bool
    | some .intToBv =>
        ∃ k : Nat, dagNatLitAt? (probToDag prob) n.a0.toNat = some k ∧
          0 < k ∧ sk1.kind = .int ∧ sr.kind = .bv ∧ sr.a.toNat = k
    | some .bvZeroExtend | some .bvSignExtend =>
        ∃ k : Nat, dagNatLitAt? (probToDag prob) n.a0.toNat = some k ∧
          sk1.kind = .bv ∧ sr.kind = .bv ∧ sr.a.toNat = sk1.a.toNat + k
    | some .bvRepeat =>
        ∃ k : Nat, dagNatLitAt? (probToDag prob) n.a0.toNat = some k ∧
          0 < k ∧ sk1.kind = .bv ∧ sr.kind = .bv ∧ sr.a.toNat = sk1.a.toNat * k
    | some .bvRotateLeft | some .bvRotateRight =>
        ∃ k : Nat, dagNatLitAt? (probToDag prob) n.a0.toNat = some k ∧
          sk1.kind = .bv ∧ sr.kind = .bv ∧ sr.a.toNat = sk1.a.toNat
    | some .arraySelect =>
        sk0.kind = .array ∧ c1.sortId = sk0.a ∧ n.sortId = sk0.b
    | some .arrayDeqDiff =>
        sk0.kind = .array ∧ c0.sortId = c1.sortId ∧ n.sortId = sk0.a
    | _ => False

/-- Exact typing condition verified by `sc_check_pooled_typed`. -/
def ProbPooledTyped (prob : SundanceProb) (n : NodeRec) (sr : SortRec) : Prop :=
  n.a0.toNat + n.a1.toNat ≤ prob.pool.size ∧
  match NodeOp.ofUInt16? n.op with
  | some .forallOp | some .existsOp =>
      2 ≤ n.a1.toNat ∧ sr.kind = .bool ∧
      ∀ k < n.a1.toNat - 1, ∃ vtid, prob.pool[n.a0.toNat + k]? = some vtid ∧
        ∃ vn, prob.nodes[vtid.toNat]? = some vn ∧
          vn.ar = .symRef ∧ vn.op = NodeOp.symRef.toUInt16 ∧ vn.a1 = 0 ∧
          ∃ srec, prob.syms[vn.a0.toNat]? = some srec ∧
            srec.kind = .varSym ∧ srec.arity = 0 ∧ srec.retSort = vn.sortId
  | some .ite =>
      n.a1.toNat = 3 ∧
      ∃ p0 p1 p2, prob.pool[n.a0.toNat]? = some p0 ∧
        prob.pool[n.a0.toNat + 1]? = some p1 ∧ prob.pool[n.a0.toNat + 2]? = some p2 ∧
      ∃ c0 c1 c2, prob.nodes[p0.toNat]? = some c0 ∧
        prob.nodes[p1.toNat]? = some c1 ∧ prob.nodes[p2.toNat]? = some c2 ∧
      ∃ sk0, prob.sorts[c0.sortId.toNat]? = some sk0 ∧
        sk0.kind = .bool ∧ c1.sortId = n.sortId ∧ c2.sortId = n.sortId
  | some .arrayStore =>
      n.a1.toNat = 3 ∧ sr.kind = .array ∧
      ∃ p0 p1 p2, prob.pool[n.a0.toNat]? = some p0 ∧
        prob.pool[n.a0.toNat + 1]? = some p1 ∧ prob.pool[n.a0.toNat + 2]? = some p2 ∧
      ∃ c0 c1 c2, prob.nodes[p0.toNat]? = some c0 ∧
        prob.nodes[p1.toNat]? = some c1 ∧ prob.nodes[p2.toNat]? = some c2 ∧
      c0.sortId = n.sortId ∧ c1.sortId = sr.a ∧ c2.sortId = sr.b
  | some .bvextract =>
      n.a1.toNat = 3 ∧ sr.kind = .bv ∧
      ∃ p0 p1 p2, prob.pool[n.a0.toNat]? = some p0 ∧
        prob.pool[n.a0.toNat + 1]? = some p1 ∧ prob.pool[n.a0.toNat + 2]? = some p2 ∧
      ∃ hi lo, dagNatLitAt? (probToDag prob) p0.toNat = some hi ∧
        dagNatLitAt? (probToDag prob) p1.toNat = some lo ∧
      ∃ c2, prob.nodes[p2.toNat]? = some c2 ∧
      ∃ sk2, prob.sorts[c2.sortId.toNat]? = some sk2 ∧ sk2.kind = .bv ∧
        lo ≤ hi ∧ hi < sk2.a.toNat ∧ sr.a.toNat = hi - lo + 1
  | some .and | some .or | some .xor =>
      sr.kind = .bool ∧
      ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
        ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .bool
  | some .implies =>
      2 ≤ n.a1.toNat ∧ sr.kind = .bool ∧
      ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
        ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .bool
  | some .eq | some .distinct =>
      2 ≤ n.a1.toNat ∧ sr.kind = .bool ∧
      ∃ p0 c0, prob.pool[n.a0.toNat]? = some p0 ∧ prob.nodes[p0.toNat]? = some c0 ∧
        ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
          ∃ ck, prob.nodes[pk.toNat]? = some ck ∧ ck.sortId = c0.sortId
  | some .intAdd | some .intMul =>
      sr.kind = .int ∧
      ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
        ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .int
  | some .realAdd | some .realMul =>
      sr.kind = .real ∧
      ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
        ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .real
  | some .bvand | some .bvor | some .bvxor | some .bvadd | some .bvmul =>
      1 ≤ n.a1.toNat ∧ sr.kind = .bv ∧
      ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧ ck.sortId = n.sortId
  | some .bvconcat =>
      2 ≤ n.a1.toNat ∧ sr.kind = .bv ∧
      (∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
        ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .bv) ∧
      poolBvWidthSum prob n.a0.toNat n.a1.toNat = sr.a.toNat
  | _ => False

/-- Exact typing condition verified by `sc_check_node_typed_one(prob_ptr, i, ...)`. -/
def ProbNodeTyped (prob : SundanceProb) (i : Nat) : Prop :=
  ∃ n : NodeRec, prob.nodes[i]? = some n ∧
    ∃ sr : SortRec, prob.sorts[n.sortId.toNat]? = some sr ∧
      match n.ar with
      | .inline0 =>
        (n.op = NodeOp.boolTrue.toUInt16 ∨ n.op = NodeOp.boolFalse.toUInt16) ∧
          sr.kind = .bool ∧ n.a0 = 0 ∧ n.a1 = 0
      | .symRef =>
        n.op = NodeOp.symRef.toUInt16 ∧ n.a1 = 0 ∧
        ∃ sym : SymRec, prob.syms[n.a0.toNat]? = some sym ∧
          sym.arity = 0 ∧ sym.retSort = n.sortId
      | .literal =>
        n.a0.toNat + n.a1.toNat ≤ prob.lits.size ∧
        ((n.op = NodeOp.intPos.toUInt16 ∧ sr.kind = .int) ∨
         (n.op = NodeOp.intNeg.toUInt16 ∧ sr.kind = .int ∧
            0 < decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat) ∨
         (n.op = NodeOp.bvLit.toUInt16 ∧ sr.kind = .bv) ∨
         (n.op = NodeOp.realLit.toUInt16 ∧ sr.kind = .real ∧
            (limbsToRat?
              (prob.lits.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList).isSome = true))
      | .inline1 => ProbInline1Typed prob n sr
      | .inline2 => ProbInline2Typed prob n sr
      | .pooled => ProbPooledTyped prob n sr
      | .symApp =>
        1 ≤ n.a1.toNat ∧ n.a0.toNat + n.a1.toNat ≤ prob.pool.size ∧
        ∃ symId, prob.pool[n.a0.toNat]? = some symId ∧
        ∃ sym, prob.syms[symId.toNat]? = some sym ∧
          sym.arity.toNat = n.a1.toNat - 1 ∧ sym.retSort = n.sortId ∧
          sym.argPoolOff.toNat + sym.arity.toNat ≤ prob.pool.size ∧
          ∀ k < sym.arity.toNat,
            ∃ cid, prob.pool[n.a0.toNat + 1 + k]? = some cid ∧
            ∃ cn, prob.nodes[cid.toNat]? = some cn ∧
            prob.pool[sym.argPoolOff.toNat + k]? = some cn.sortId

/-- All nodes `0 ..< upto` in `prob` satisfy `ProbNodeTyped`. -/
def ProbTypedUpTo (prob : SundanceProb) (upto : Nat) : Prop :=
  upto ≤ prob.nodes.size ∧ ∀ i < upto, ProbNodeTyped prob i

/-- All nodes in `prob` satisfy `ProbNodeTyped` (postcondition of `sc_check_prob_typed`). -/
def ProbTyped (prob : SundanceProb) : Prop :=
  ProbTypedUpTo prob prob.nodes.size

end -- @[expose] public section

public section

/-! ## 2. Sort Resolution & Fundamental `evalDagNode_of_probTyped` Theorem -/

theorem resolveSort_kind_bool {sorts : Array SortRec} {id : Nat} {r : SortRec}
    (hr : sorts[id]? = some r) (hk : r.kind = .bool) :
    resolveSort sorts id = some .bool := by
  conv => lhs; unfold resolveSort
  simp [hr, hk]

theorem resolveSort_kind_int {sorts : Array SortRec} {id : Nat} {r : SortRec}
    (hr : sorts[id]? = some r) (hk : r.kind = .int) :
    resolveSort sorts id = some .int := by
  conv => lhs; unfold resolveSort
  simp [hr, hk]

theorem resolveSort_kind_real {sorts : Array SortRec} {id : Nat} {r : SortRec}
    (hr : sorts[id]? = some r) (hk : r.kind = .real) :
    resolveSort sorts id = some .real := by
  conv => lhs; unfold resolveSort
  simp [hr, hk]

theorem resolveSort_kind_bv {sorts : Array SortRec} {id : Nat} {r : SortRec}
    (hr : sorts[id]? = some r) (hk : r.kind = .bv) (hw : 0 < r.a.toNat) :
    resolveSort sorts id = some (.bv r.a.toNat) := by
  conv => lhs; unfold resolveSort
  simp [hr, hk, hw]

theorem resolveSort_kind_dt {sorts : Array SortRec} {id : Nat} {r : SortRec}
    (hr : sorts[id]? = some r) (hk : r.kind = .dt) :
    resolveSort sorts id = some (.dt r.a.toNat) := by
  conv => lhs; unfold resolveSort
  simp [hr, hk]

theorem resolveSort_of_dagWf {dag : DagTable} (hwf : DagWf dag) {sid : Nat}
    (hs : sid < dag.sorts.size) : ∃ σ, resolveSort dag.sorts sid = some σ ∧ σ.wf :=
  (hwf.1 sid hs).2

theorem resolveSort_bv_of_dagWf {prob : SundanceProb} (hwf : ProbDagWf prob) {sid : Nat}
    {r : SortRec} (hr : prob.sorts[sid]? = some r) (hk : r.kind = .bv) :
    0 < r.a.toNat ∧ resolveSort prob.sorts sid = some (.bv r.a.toNat) := by
  have hs : sid < prob.sorts.size := by
    cases Nat.lt_or_ge sid prob.sorts.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hr; cases hr
  obtain ⟨σ, hσ, _⟩ := (hwf.1.1 sid hs).2
  dsimp only [probToDag] at hσ
  unfold resolveSort at hσ
  simp only [hr, hk] at hσ
  by_cases hp : 0 < r.a.toNat
  · simp only [hp, ↓reduceIte, Option.some.injEq] at hσ
    exact ⟨hp, resolveSort_kind_bv hr hk hp⟩
  · simp only [hp, ↓reduceIte] at hσ; cases hσ

theorem resolveSort_array_of_dagWf {prob : SundanceProb} (hwf : ProbDagWf prob) {sid : Nat}
    {r : SortRec} (hr : prob.sorts[sid]? = some r) (hk : r.kind = .array) :
    ∃ si se, r.a.toNat < sid ∧ r.b.toNat < sid ∧
      resolveSort prob.sorts r.a.toNat = some si ∧
      resolveSort prob.sorts r.b.toNat = some se ∧
      resolveSort prob.sorts sid = some (.array si se) := by
  have hs : sid < prob.sorts.size := by
    cases Nat.lt_or_ge sid prob.sorts.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hr; cases hr
  obtain ⟨σ, hσ, _⟩ := (hwf.1.1 sid hs).2
  dsimp only [probToDag] at hσ
  have hσ0 := hσ
  unfold resolveSort at hσ
  simp only [hr, hk] at hσ
  split at hσ
  · rename_i ha
    split at hσ
    · rename_i hb
      cases hsi : resolveSort prob.sorts r.a.toNat with
      | none => simp [hsi] at hσ
      | some si =>
        cases hse : resolveSort prob.sorts r.b.toNat with
        | none => simp [hsi, hse] at hσ
        | some se =>
          rw [hsi, hse] at hσ
          simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hσ
          subst hσ
          exact ⟨si, se, ha, hb, rfl, rfl, hσ0⟩
    · cases hσ
  · cases hσ

theorem poolBvWidthSum_append_one (prob : SundanceProb) (off : Nat) :
    ∀ k, poolBvWidthSum prob off (k + 1) =
      poolBvWidthSum prob off k + poolBvWidthSum prob (off + k) 1
  | 0 => by simp [poolBvWidthSum]
  | k + 1 => by
    have ih := poolBvWidthSum_append_one prob (off + 1) k
    rw [show off + (k + 1) = off + 1 + k by omega]
    conv => lhs; unfold poolBvWidthSum
    rw [ih]
    conv => rhs; arg 1; unfold poolBvWidthSum
    exact (Nat.add_assoc _ _ _).symm

theorem evalDagNode_inline2_indexed {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {op : NodeOp} {resSort : SmtSort}
    (hn : dag.nodes[i]? = some n) (hop : NodeOp.ofUInt16? n.op = some op)
    (hs : resolveSort dag.sorts n.sortId.toNat = some resSort) (har : n.ar = .inline2)
    (h0 : n.a0.toNat < i) (h1 : n.a1.toNat < i) (hidx : isIndexedInline2Op op = true) :
    evalDagNode dag M ρ i =
      match evalDagNode dag M ρ n.a1.toNat with
      | some v1 => evalIndexedInline2Op dag M op resSort n.a0.toNat v1
      | none => none := by
  conv => lhs; unfold evalDagNode
  simp only [hn, hop, hs, har, h0, h1, ↓reduceDIte, hidx, ↓reduceIte]; rfl

theorem evalDagNode_pooled_other {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {op : NodeOp} {resSort : SmtSort}
    (hn : dag.nodes[i]? = some n) (hop : NodeOp.ofUInt16? n.op = some op)
    (hs : resolveSort dag.sorts n.sortId.toNat = some resSort) (har : n.ar = .pooled)
    (hpb : n.a0.toNat + n.a1.toNat ≤ dag.pool.size)
    (h1 : op ≠ .forallOp) (h2 : op ≠ .existsOp) :
    evalDagNode dag M ρ i =
      evalPooledOp dag M op resSort
        ((dag.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map UInt32.toNat)
        ((dag.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
          if _ : cid.toNat < i then evalDagNode dag M ρ cid.toNat else none) := by
  conv => lhs; unfold evalDagNode
  simp only [hn, hop, hs, har, hpb, ↓reduceIte]

theorem evalDagNode_forall {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {vs : List (Nat × SmtSort)}
    (hn : dag.nodes[i]? = some n) (hop : NodeOp.ofUInt16? n.op = some .forallOp)
    (hs : resolveSort dag.sorts n.sortId.toNat = some .bool) (har : n.ar = .pooled)
    (hpb : n.a0.toNat + n.a1.toNat ≤ dag.pool.size)
    (hge2 : 2 ≤ n.a1.toNat)
    (hbody : (dag.pool[n.a0.toNat + (n.a1.toNat - 1)]?.getD 0).toNat < i)
    (hvs : decodeBinderVars dag n.a0.toNat (n.a1.toNat - 1) = some vs) :
    evalDagNode dag M ρ i =
      some ⟨.bool, evalForall M vs (fun ρ' =>
        match evalDagNode dag M ρ' (dag.pool[n.a0.toNat + (n.a1.toNat - 1)]?.getD 0).toNat with
        | some ⟨.bool, p⟩ => p
        | _ => False) ρ⟩ := by
  conv => lhs; unfold evalDagNode
  simp only [hn, hop, hs, har, hpb, hge2, ↓reduceIte]
  split
  · simp [hvs]; exact Iff.rfl
  · rename_i hnot; exact (hnot hbody).elim

theorem evalDagNode_exists {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {vs : List (Nat × SmtSort)}
    (hn : dag.nodes[i]? = some n) (hop : NodeOp.ofUInt16? n.op = some .existsOp)
    (hs : resolveSort dag.sorts n.sortId.toNat = some .bool) (har : n.ar = .pooled)
    (hpb : n.a0.toNat + n.a1.toNat ≤ dag.pool.size)
    (hge2 : 2 ≤ n.a1.toNat)
    (hbody : (dag.pool[n.a0.toNat + (n.a1.toNat - 1)]?.getD 0).toNat < i)
    (hvs : decodeBinderVars dag n.a0.toNat (n.a1.toNat - 1) = some vs) :
    evalDagNode dag M ρ i =
      some ⟨.bool, evalExists M vs (fun ρ' =>
        match evalDagNode dag M ρ' (dag.pool[n.a0.toNat + (n.a1.toNat - 1)]?.getD 0).toNat with
        | some ⟨.bool, p⟩ => p
        | _ => False) ρ⟩ := by
  conv => lhs; unfold evalDagNode
  simp only [hn, hop, hs, har, hpb, hge2, ↓reduceIte]
  split
  · simp [hvs]; exact Iff.rfl
  · rename_i hnot; exact (hnot hbody).elim

theorem evalDagNode_symApp {sig : Sig} (dag : DagTable) (M : Model sig) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {op : NodeOp} {resSort : SmtSort}
    (hn : dag.nodes[i]? = some n) (hop : NodeOp.ofUInt16? n.op = some op)
    (hs : resolveSort dag.sorts n.sortId.toNat = some resSort) (har : n.ar = .symApp)
    (hge : 1 ≤ n.a1.toNat) (hpb : n.a0.toNat + n.a1.toNat ≤ dag.pool.size) :
    evalDagNode dag M ρ i =
      evalSymApply M (dag.pool.getD n.a0.toNat 0).toNat
        ((dag.pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
          if _ : cid.toNat < i then evalDagNode dag M ρ cid.toNat else none) := by
  conv => lhs; unfold evalDagNode
  simp only [hn, hop, hs, har, hge, hpb, decide_true, Bool.and_self, ↓reduceIte]

theorem decodeBinderVars_of_valid {dag : DagTable} (hwf : DagWf dag)
    (off : Nat) :
    ∀ k, off + k ≤ dag.pool.size →
      (∀ j < k, ∃ vtid, dag.pool[off + j]? = some vtid ∧
        ∃ vn, dag.nodes[vtid.toNat]? = some vn ∧
          vn.ar = .symRef ∧ vn.op = NodeOp.symRef.toUInt16 ∧ vn.a1 = 0 ∧
          ∃ srec, dag.syms[vn.a0.toNat]? = some srec ∧
            srec.kind = .varSym ∧ srec.arity = 0 ∧ srec.retSort = vn.sortId) →
      ∃ vs : List (Nat × SmtSort), decodeBinderVars dag off k = some vs ∧
        ∃ (_ : vs.length = k),
        ∀ j (hj : j < k),
          ∃ vtid vn srec σ, dag.pool[off + j]? = some vtid ∧
            dag.nodes[vtid.toNat]? = some vn ∧
            dag.syms[vn.a0.toNat]? = some srec ∧
            resolveSort dag.sorts srec.retSort.toNat = some σ ∧
            vs[j]'(by omega) = (vn.a0.toNat, σ)
  | 0, _, _ => ⟨[], rfl, rfl, fun _ hj => by omega⟩
  | k + 1, hle, hall => by
    obtain ⟨v0, hv0, vn0, hvn0, har0, hop0, ha10, sr0, hsr0, hkind0, hsar0, hret0⟩ :=
      hall 0 (by omega)
    simp only [Nat.add_zero] at hv0
    have hvn0Lt : v0.toNat < dag.nodes.size := by
      cases Nat.lt_or_ge v0.toNat dag.nodes.size with
      | inl h => exact h
      | inr h => rw [Array.getElem?_eq_none h] at hvn0; cases hvn0
    have hrt0 : sr0.retSort.toNat < dag.sorts.size := by
      rw [hret0]; exact (hwf.2 v0.toNat hvn0Lt vn0 hvn0).2.1
    obtain ⟨σ0, hσ0, _⟩ := resolveSort_of_dagWf hwf hrt0
    obtain ⟨rest, hrest, hrlen, hrget⟩ := decodeBinderVars_of_valid hwf (off + 1) k (by omega)
      (fun j hj => by
        have := hall (j + 1) (by omega)
        rwa [show off + (j + 1) = off + 1 + j by omega] at this)
    refine ⟨(vn0.a0.toNat, σ0) :: rest, ?_, by simp [hrlen], ?_⟩
    · unfold decodeBinderVars
      rw [hret0] at hσ0
      simp only [Option.bind_eq_bind, hv0, hvn0, har0, hop0, NodeOp.ofUInt16?_toUInt16, ha10,
        hsr0, hkind0, hsar0, hret0, hσ0, hrest, Option.bind_some]
      simp; decide
    · intro j hj
      cases j with
      | zero => exact ⟨v0, vn0, sr0, σ0, by simpa using hv0, hvn0, hsr0, hσ0, rfl⟩
      | succ j' =>
        obtain ⟨vj, vnj, srj, σj, hvj, hvnj, hsrj, hσj, hgetj⟩ := hrget j' (by omega)
        exact ⟨vj, vnj, srj, σj, by rwa [show off + 1 + j' = off + (j' + 1) by omega] at hvj,
          hvnj, hsrj, hσj, hgetj⟩

theorem resolveSortList_of_valid {dag : DagTable} (hwf : DagWf dag)
    (off : Nat) :
    ∀ k, off + k ≤ dag.pool.size →
      (∀ j < k, ∃ sid, dag.pool[off + j]? = some sid ∧ sid.toNat < dag.sorts.size) →
      ∃ ss : List SmtSort, resolveSortList dag.sorts dag.pool off k = some ss ∧
        ∃ (_ : ss.length = k),
        ∀ j (hj : j < k), ∃ sid, dag.pool[off + j]? = some sid ∧
          resolveSort dag.sorts sid.toNat = some (ss[j]'(by omega))
  | 0, _, _ => ⟨[], rfl, rfl, fun _ hj => by omega⟩
  | k + 1, hle, hall => by
    obtain ⟨s0, hs0, hlt0⟩ := hall 0 (by omega)
    simp only [Nat.add_zero] at hs0
    obtain ⟨σ0, hσ0, _⟩ := resolveSort_of_dagWf hwf hlt0
    obtain ⟨rest, hrest, hrlen, hrget⟩ := resolveSortList_of_valid hwf (off + 1) k (by omega)
      (fun j hj => by
        have := hall (j + 1) (by omega)
        rwa [show off + (j + 1) = off + 1 + j by omega] at this)
    refine ⟨σ0 :: rest, ?_, by simp [hrlen], ?_⟩
    · unfold resolveSortList
      simp only [Option.bind_eq_bind, hs0, hσ0, hrest, Option.bind_some]
    · intro j hj
      cases j with
      | zero => exact ⟨s0, by simpa using hs0, hσ0⟩
      | succ j' =>
        obtain ⟨sj, hsj, hσj⟩ := hrget j' (by omega)
        exact ⟨sj, by rwa [show off + 1 + j' = off + (j' + 1) by omega] at hsj, hσj⟩

theorem mapM_castVal?_of_all {sig : Sig} {M : Model sig} (τ : SmtSort)
    (vals : List (Option (Σ σ : SmtSort, M.Val σ)))
    (h : ∀ v ∈ vals, ∃ x : M.Val τ, v = some ⟨τ, x⟩) :
    ∃ xs : List (M.Val τ), vals.mapM (castVal? τ) = some xs ∧
      ∃ (_ : xs.length = vals.length),
      ∀ k (hk : k < vals.length), vals[k] = some ⟨τ, xs[k]'(by omega)⟩ := by
  induction vals with
  | nil => exact ⟨[], rfl, rfl, fun _ hk => by simp at hk⟩
  | cons v vs ih =>
    obtain ⟨x, rfl⟩ := h v List.mem_cons_self
    obtain ⟨xs, hxs, hlen, hget⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    refine ⟨x :: xs, ?_, by simp [hlen], ?_⟩
    · simp only [List.mapM_cons, castVal?, ↓reduceDIte, Option.bind_eq_bind, Option.bind_some, hxs]
      rfl
    · intro k hk
      cases k with
      | zero => rfl
      | succ j =>
        simpa [argsValGet] using hget j (by simpa using hk)

theorem buildArgsVal?_of_all {sig : Sig} {M : Model sig} :
    ∀ (dom : List SmtSort) (vals : List (Option (Σ σ : SmtSort, M.Val σ)))
      (hlen : dom.length = vals.length),
      (∀ k (hk : k < dom.length), ∃ x : M.Val (dom[k]), vals[k]'(by omega) = some ⟨dom[k], x⟩) →
      ∃ args : M.Args dom, buildArgsVal? dom vals = some args ∧
        ∀ k (hk : k < dom.length),
          vals[k]'(by omega) = some ⟨dom[k], argsValGet args ⟨k, hk⟩⟩
  | [], [], _, _ => ⟨.nil, rfl, fun _ hk => by simp at hk⟩
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | σ :: σs, v :: vs, hlen, hall => by
    obtain ⟨x, hx⟩ := hall 0 (by simp)
    simp only [List.getElem_cons_zero] at hx
    subst hx
    obtain ⟨xs, hxs, hget⟩ := buildArgsVal?_of_all σs vs (by simp at hlen; omega)
      (fun j hj => hall (j + 1) (by simpa using hj))
    refine ⟨.cons x xs, ?_, ?_⟩
    · simp only [buildArgsVal?, castVal?, ↓reduceDIte, Option.bind_eq_bind, Option.bind_some, hxs]
    · intro k hk
      cases k with
      | zero => rfl
      | succ j =>
        simpa [argsValGet] using hget j (by simpa using hk)

private theorem evalBvConcatList?_of_all {sig : Sig} {M : Model sig} :
    ∀ (ws : List Nat) (vals : List (Option (Σ σ : SmtSort, M.Val σ)))
      (_hne : 1 ≤ ws.length) (hlen : ws.length = vals.length),
      (∀ k (hk : k < ws.length), ∃ x : BitVec ws[k], vals[k]'(by omega) = some ⟨.bv ws[k], x⟩) →
      ∃ x : BitVec ws.sum, evalBvConcatList? vals = some ⟨ws.sum, x⟩
  | [], _, hne, _, _ => by simp at hne
  | [w], [v], _, _, hall => by
    obtain ⟨x, hx⟩ := hall 0 (by simp)
    simp only [List.getElem_cons_zero] at hx
    subst hx
    exact ⟨by simpa using x, by simp [evalBvConcatList?]⟩
  | [w], [], _, hlen, _ => by simp at hlen
  | [w], _ :: _ :: _, _, hlen, _ => by simp at hlen
  | w :: w' :: ws, v :: v' :: vs, _, hlen, hall => by
    obtain ⟨x, hx⟩ := hall 0 (by simp)
    simp only [List.getElem_cons_zero] at hx
    subst hx
    have hlen' : (w' :: ws).length = (v' :: vs).length := by
      simp only [List.length_cons] at hlen ⊢; omega
    obtain ⟨y, hy⟩ := evalBvConcatList?_of_all (w' :: ws) (v' :: vs) (by simp) hlen'
      (fun j hj => hall (j + 1) (by simpa using hj))
    refine ⟨Bv.bvconcat x y, ?_⟩
    unfold evalBvConcatList?
    simp only [hy, Option.bind_eq_bind, Option.bind_some, List.sum_cons]; rfl
  | _ :: _ :: _, [], _, hlen, _ => by simp at hlen
  | _ :: _ :: _, [_], _, hlen, _ => by simp at hlen

private theorem evalDagNode_of_probTyped_inline1 {prob : SundanceProb} (hwf : ProbDagWf prob)
    {upto : Nat} (M : Model (probToSig prob)) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {sr : SortRec} {σ : SmtSort} {op : NodeOp}
    (hi : i < upto) (hn : prob.nodes[i]? = some n) (hsr : prob.sorts[n.sortId.toNat]? = some sr)
    (hσ : resolveSort prob.sorts n.sortId.toNat = some σ)
    (hop : NodeOp.ofUInt16? n.op = some op) (har : n.ar = .inline1)
    (hchLt : ∀ c ∈ dagNodeChildIds (probToDag prob) n, c < i)
    (ih : ∀ m < i, m < upto → ∃ n' σ' v', prob.nodes[m]? = some n' ∧
      resolveSort prob.sorts n'.sortId.toNat = some σ' ∧
      evalDagNode (probToDag prob) M ρ m = some ⟨σ', v'⟩)
    (hbody : ProbInline1Typed prob n sr) :
    ∃ n' σ' v', prob.nodes[i]? = some n' ∧
      resolveSort prob.sorts n'.sortId.toNat = some σ' ∧
      evalDagNode (probToDag prob) M ρ i = some ⟨σ', v'⟩ := by
  obtain ⟨c0, hc0, sk0, hsk0, hty⟩ := hbody
  rw [hop] at hty
  have ha0Lt : n.a0.toNat < i := hchLt n.a0.toNat (by simp [dagNodeChildIds, har])
  obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ := ih n.a0.toNat ha0Lt (by omega)
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  have hstep : evalDagNode (probToDag prob) M ρ i = evalUnaryOp M op σ n.a1 ⟨σ0, v0⟩ := by
    rw [evalDagNode_inline1 (probToDag prob) M ρ hn hop hσ har ha0Lt, hev0]
  cases op <;> simp only at hty <;> try exact False.elim hty
  · have : σ0 = .bool := by
      have := resolveSort_kind_bool hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .bool, _, hn, hσ, by rw [hstep]; rfl⟩
  · have : σ0 = .int := by
      have := resolveSort_kind_int hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ = .int := by
      have := resolveSort_kind_int hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .int, _, hn, hσ, by rw [hstep]; rfl⟩
  · have : σ0 = .int := by
      have := resolveSort_kind_int hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ = .int := by
      have := resolveSort_kind_int hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .int, _, hn, hσ, by rw [hstep]; rfl⟩
  · have : σ0 = .int := by
      have := resolveSort_kind_int hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ = .int := by
      have := resolveSort_kind_int hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .int, _, hn, hσ, by rw [hstep]; rfl⟩
  · have : σ0 = .int := by
      have := resolveSort_kind_int hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ = .int := by
      have := resolveSort_kind_int hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .int, _, hn, hσ, by rw [hstep]; rfl⟩
  · have : σ0 = .int := by
      have := resolveSort_kind_int hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .bool, _, hn, hσ, by rw [hstep]; rfl⟩
  · have : σ0 = .int := by
      have := resolveSort_kind_int hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ = .real := by
      have := resolveSort_kind_real hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .real, _, hn, hσ, by rw [hstep]; rfl⟩
  · have : σ0 = .real := by
      have := resolveSort_kind_real hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ = .int := by
      have := resolveSort_kind_int hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .int, _, hn, hσ, by rw [hstep]; rfl⟩
  · have : σ0 = .real := by
      have := resolveSort_kind_real hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .bool, _, hn, hσ, by rw [hstep]; rfl⟩
  · have : σ0 = .real := by
      have := resolveSort_kind_real hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ = .real := by
      have := resolveSort_kind_real hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .real, _, hn, hσ, by rw [hstep]; rfl⟩
  · have : σ0 = .real := by
      have := resolveSort_kind_real hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ = .real := by
      have := resolveSort_kind_real hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .real, _, hn, hσ, by rw [hstep]; rfl⟩
  · obtain ⟨_, hσbv⟩ := resolveSort_bv_of_dagWf hwf hsk0 hty.1
    have : σ0 = .bv sk0.a.toNat := by rw [hσ0, Option.some.injEq] at hσbv; exact hσbv
    have : σ = σ0 := by rw [hty.2, hσ, Option.some.injEq] at hσ0; exact hσ0
    subst_vars; exact ⟨n, .bv sk0.a.toNat, _, hn, hσ, by rw [hstep]; rfl⟩
  · obtain ⟨_, hσbv⟩ := resolveSort_bv_of_dagWf hwf hsk0 hty.1
    have : σ0 = .bv sk0.a.toNat := by rw [hσ0, Option.some.injEq] at hσbv; exact hσbv
    have : σ = σ0 := by rw [hty.2, hσ, Option.some.injEq] at hσ0; exact hσ0
    subst_vars; exact ⟨n, .bv sk0.a.toNat, _, hn, hσ, by rw [hstep]; rfl⟩
  · obtain ⟨_, hσbv⟩ := resolveSort_bv_of_dagWf hwf hsk0 hty.1
    have : σ0 = .bv sk0.a.toNat := by rw [hσ0, Option.some.injEq] at hσbv; exact hσbv
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .bool, _, hn, hσ, by rw [hstep]; rfl⟩
  · obtain ⟨_, hσbv⟩ := resolveSort_bv_of_dagWf hwf hsk0 hty.1
    have : σ0 = .bv sk0.a.toNat := by rw [hσ0, Option.some.injEq] at hσbv; exact hσbv
    have : σ = .int := by
      have := resolveSort_kind_int hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .int, _, hn, hσ, by rw [hstep]; rfl⟩
  · obtain ⟨_, hσbv⟩ := resolveSort_bv_of_dagWf hwf hsk0 hty.1
    have : σ0 = .bv sk0.a.toNat := by rw [hσ0, Option.some.injEq] at hσbv; exact hσbv
    have : σ = .int := by
      have := resolveSort_kind_int hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .int, _, hn, hσ, by rw [hstep]; rfl⟩
  · obtain ⟨_, hσbv⟩ := resolveSort_bv_of_dagWf hwf hsk0 hty.1
    have : σ0 = .bv sk0.a.toNat := by rw [hσ0, Option.some.injEq] at hσbv; exact hσbv
    have : σ = .int := by
      have := resolveSort_kind_int hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .int, _, hn, hσ, by rw [hstep]; rfl⟩
  · obtain ⟨si, se, _, _, _, hse, hsar⟩ := resolveSort_array_of_dagWf hwf hsr hty.1
    have hσEq : σ = .array si se := by rw [hσ, Option.some.injEq] at hsar; exact hsar
    have hσ0Eq : σ0 = se := by rw [hty.2, hse, Option.some.injEq] at hσ0; exact hσ0.symm
    subst hσEq; cases hσ0Eq
    exact ⟨n, .array si σ0, Arrays.constArray v0, hn, hσ, by
      rw [hstep]; unfold evalUnaryOp; dsimp only; simp only [↓reduceDIte]⟩
  · have : σ = σ0 := by rw [hty, hσ, Option.some.injEq] at hσ0; exact hσ0
    subst_vars; exact ⟨n, σ0, Core.smtPurify v0, hn, hσ, by rw [hstep]; rfl⟩
  · have : σ0 = .int := by
      have := resolveSort_kind_int hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ = .int := by
      have := resolveSort_kind_int hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .int, _, hn, hσ, by rw [hstep]; rfl⟩
  · have : σ0 = .int := by
      have := resolveSort_kind_int hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ = .int := by
      have := resolveSort_kind_int hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .int, _, hn, hσ, by rw [hstep]; rfl⟩
  · have : σ0 = .real := by
      have := resolveSort_kind_real hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ = .real := by
      have := resolveSort_kind_real hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .real, _, hn, hσ, by rw [hstep]; rfl⟩
  · have : σ0 = .dt sk0.a.toNat := by
      have := resolveSort_kind_dt hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hty.2.1; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .bool, _, hn, hσ, by rw [hstep]; rfl⟩

private theorem evalDagNode_of_probTyped_inline2 {prob : SundanceProb} (hwf : ProbDagWf prob)
    {upto : Nat} (M : Model (probToSig prob)) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {sr : SortRec} {σ : SmtSort} {op : NodeOp}
    (hi : i < upto) (hn : prob.nodes[i]? = some n) (hsr : prob.sorts[n.sortId.toNat]? = some sr)
    (hσ : resolveSort prob.sorts n.sortId.toNat = some σ)
    (hop : NodeOp.ofUInt16? n.op = some op) (har : n.ar = .inline2)
    (hchLt : ∀ c ∈ dagNodeChildIds (probToDag prob) n, c < i)
    (ih : ∀ m < i, m < upto → ∃ n' σ' v', prob.nodes[m]? = some n' ∧
      resolveSort prob.sorts n'.sortId.toNat = some σ' ∧
      evalDagNode (probToDag prob) M ρ m = some ⟨σ', v'⟩)
    (hbody : ProbInline2Typed prob n sr) :
    ∃ n' σ' v', prob.nodes[i]? = some n' ∧
      resolveSort prob.sorts n'.sortId.toNat = some σ' ∧
      evalDagNode (probToDag prob) M ρ i = some ⟨σ', v'⟩ := by
  obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hty⟩ := hbody
  rw [hop] at hty
  have ha0Lt : n.a0.toNat < i := hchLt n.a0.toNat (by simp [dagNodeChildIds, har])
  have ha1Lt : n.a1.toNat < i := hchLt n.a1.toNat (by simp [dagNodeChildIds, har])
  obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ := ih n.a0.toNat ha0Lt (by omega)
  obtain ⟨c1', σ1, v1, hc1', hσ1, hev1⟩ := ih n.a1.toNat ha1Lt (by omega)
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hc1, Option.some.injEq] at hc1'; subst hc1'
  have hstep : isIndexedInline2Op op = false →
      evalDagNode (probToDag prob) M ρ i = evalBinaryOp M op ⟨σ0, v0⟩ ⟨σ1, v1⟩ := fun hnidx => by
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn hop hσ har ha0Lt ha1Lt hnidx, hev0, hev1]
  have hstepIdx : isIndexedInline2Op op = true →
      evalDagNode (probToDag prob) M ρ i =
        evalIndexedInline2Op (probToDag prob) M op σ n.a0.toNat ⟨σ1, v1⟩ := fun hidx => by
    rw [evalDagNode_inline2_indexed (probToDag prob) M ρ hn hop hσ har ha0Lt ha1Lt hidx, hev1]
  cases op <;> simp only at hty <;> try exact False.elim hty
  -- Bool binary (and, or, xor, implies)
  · have : σ0 = .bool := by
      have := resolveSort_kind_bool hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ1 = .bool := by
      have := resolveSort_kind_bool hsk1 hty.2.1; rw [hσ1, Option.some.injEq] at this; exact this
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hty.2.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .bool, _, hn, hσ, by rw [hstep rfl]; rfl⟩
  · have : σ0 = .bool := by
      have := resolveSort_kind_bool hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ1 = .bool := by
      have := resolveSort_kind_bool hsk1 hty.2.1; rw [hσ1, Option.some.injEq] at this; exact this
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hty.2.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .bool, _, hn, hσ, by rw [hstep rfl]; rfl⟩
  · have : σ0 = .bool := by
      have := resolveSort_kind_bool hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ1 = .bool := by
      have := resolveSort_kind_bool hsk1 hty.2.1; rw [hσ1, Option.some.injEq] at this; exact this
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hty.2.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .bool, _, hn, hσ, by rw [hstep rfl]; rfl⟩
  · have : σ0 = .bool := by
      have := resolveSort_kind_bool hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
    have : σ1 = .bool := by
      have := resolveSort_kind_bool hsk1 hty.2.1; rw [hσ1, Option.some.injEq] at this; exact this
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hty.2.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars; exact ⟨n, .bool, _, hn, hσ, by rw [hstep rfl]; rfl⟩
  -- Eq, Distinct
  · have : σ0 = σ1 := by rw [hty.1, hσ1, Option.some.injEq] at hσ0; exact hσ0.symm
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars
    exact ⟨n, .bool, _, hn, hσ, by
      rw [hstep rfl]; unfold evalBinaryOp; dsimp only; simp only [↓reduceDIte]; rfl⟩
  · have : σ0 = σ1 := by rw [hty.1, hσ1, Option.some.injEq] at hσ0; exact hσ0.symm
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hty.2; rw [hσ, Option.some.injEq] at this; exact this
    subst_vars
    exact ⟨n, .bool, _, hn, hσ, by
      rw [hstep rfl]; unfold evalBinaryOp; dsimp only; simp only [↓reduceDIte]; rfl⟩
  -- Int binary (add, sub, mul, div, mod, divTotal, modTotal), Int rel, Real binary, Real rel,
  -- BV same-sort, BV rel/ovf
  all_goals first
    | (have : σ0 = .int := by
          have := resolveSort_kind_int hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
       have : σ1 = .int := by
          have := resolveSort_kind_int hsk1 hty.2.1; rw [hσ1, Option.some.injEq] at this; exact this
       have : σ = .int := by
          have := resolveSort_kind_int hsr hty.2.2; rw [hσ, Option.some.injEq] at this; exact this
       subst_vars; exact ⟨n, .int, _, hn, hσ, by rw [hstep rfl]; rfl⟩)
    | (have : σ0 = .int := by
          have := resolveSort_kind_int hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
       have : σ1 = .int := by
          have := resolveSort_kind_int hsk1 hty.2.1; rw [hσ1, Option.some.injEq] at this; exact this
       have : σ = .bool := by
          have := resolveSort_kind_bool hsr hty.2.2; rw [hσ, Option.some.injEq] at this; exact this
       subst_vars; exact ⟨n, .bool, _, hn, hσ, by rw [hstep rfl]; rfl⟩)
    | (have : σ0 = .real := by
          have := resolveSort_kind_real hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
       have : σ1 = .real := by
          have := resolveSort_kind_real hsk1 hty.2.1
          rw [hσ1, Option.some.injEq] at this; exact this
       have : σ = .real := by
          have := resolveSort_kind_real hsr hty.2.2; rw [hσ, Option.some.injEq] at this; exact this
       subst_vars; exact ⟨n, .real, _, hn, hσ, by rw [hstep rfl]; rfl⟩)
    | (have : σ0 = .real := by
          have := resolveSort_kind_real hsk0 hty.1; rw [hσ0, Option.some.injEq] at this; exact this
       have : σ1 = .real := by
          have := resolveSort_kind_real hsk1 hty.2.1
          rw [hσ1, Option.some.injEq] at this; exact this
       have : σ = .bool := by
          have := resolveSort_kind_bool hsr hty.2.2; rw [hσ, Option.some.injEq] at this; exact this
       subst_vars; exact ⟨n, .bool, _, hn, hσ, by rw [hstep rfl]; rfl⟩)
    | (obtain ⟨_, hσbv⟩ := resolveSort_bv_of_dagWf hwf hsk0 hty.1
       have : σ0 = .bv sk0.a.toNat := by rw [hσ0, Option.some.injEq] at hσbv; exact hσbv
       have : σ1 = σ0 := by rw [hty.2.1, hσ1, Option.some.injEq] at hσ0; exact hσ0
       have : σ = σ0 := by rw [hty.2.2, hσ, Option.some.injEq] at hσ0; exact hσ0
       subst_vars
       exact ⟨n, .bv sk0.a.toNat, _, hn, hσ, by
         rw [hstep rfl]; unfold evalBinaryOp; dsimp only; simp only [↓reduceDIte]; rfl⟩)
    | (obtain ⟨_, hσbv⟩ := resolveSort_bv_of_dagWf hwf hsk0 hty.1
       have : σ0 = .bv sk0.a.toNat := by rw [hσ0, Option.some.injEq] at hσbv; exact hσbv
       have : σ1 = σ0 := by rw [hty.2.1, hσ1, Option.some.injEq] at hσ0; exact hσ0
       have : σ = .bool := by
         have := resolveSort_kind_bool hsr hty.2.2; rw [hσ, Option.some.injEq] at this; exact this
       subst_vars
       exact ⟨n, .bool, _, hn, hσ, by
         rw [hstep rfl]; unfold evalBinaryOp; dsimp only; simp only [↓reduceDIte]; rfl⟩)
    | skip
  -- Remaining specialized ops: bvcomp, bvconcat, zext, sext, repeat, rotl, rotr, intToBv,
  -- arraySelect, arrayDeqDiff
  · -- bvcomp
    obtain ⟨_, hσbv⟩ := resolveSort_bv_of_dagWf hwf hsk0 hty.1
    obtain ⟨_, hσr⟩ := resolveSort_bv_of_dagWf hwf hsr hty.2.2.1
    have : σ0 = .bv sk0.a.toNat := by rw [hσ0, Option.some.injEq] at hσbv; exact hσbv
    have : σ1 = σ0 := by rw [hty.2.1, hσ1, Option.some.injEq] at hσ0; exact hσ0
    have hσ1' : σ = .bv 1 := by rw [hty.2.2.2] at hσr; rw [hσ, Option.some.injEq] at hσr; exact hσr
    subst_vars
    exact ⟨n, .bv 1, _, hn, hσ, by
      rw [hstep rfl]; unfold evalBinaryOp; dsimp only; simp only [↓reduceDIte]; rfl⟩
  · -- bvconcat
    obtain ⟨_, hσ0'⟩ := resolveSort_bv_of_dagWf hwf hsk0 hty.1
    obtain ⟨_, hσ1'⟩ := resolveSort_bv_of_dagWf hwf hsk1 hty.2.1
    obtain ⟨_, hσr⟩ := resolveSort_bv_of_dagWf hwf hsr hty.2.2.1
    have : σ0 = .bv sk0.a.toNat := by rw [hσ0, Option.some.injEq] at hσ0'; exact hσ0'
    have : σ1 = .bv sk1.a.toNat := by rw [hσ1, Option.some.injEq] at hσ1'; exact hσ1'
    have : σ = .bv (sk0.a.toNat + sk1.a.toNat) := by
      rw [hty.2.2.2] at hσr; rw [hσ, Option.some.injEq] at hσr; exact hσr
    subst_vars
    exact ⟨n, .bv (sk0.a.toNat + sk1.a.toNat), _, hn, hσ, by rw [hstep rfl]; rfl⟩
  · -- bvZeroExtend
    obtain ⟨k, hk, hbv1, hbvr, hrw⟩ := hty
    obtain ⟨_, hσ1'⟩ := resolveSort_bv_of_dagWf hwf hsk1 hbv1
    obtain ⟨_, hσr⟩ := resolveSort_bv_of_dagWf hwf hsr hbvr
    have : σ1 = .bv sk1.a.toNat := by rw [hσ1, Option.some.injEq] at hσ1'; exact hσ1'
    have hσEq : σ = .bv (sk1.a.toNat + k) := by
      rw [hrw] at hσr; rw [hσ, Option.some.injEq] at hσr; exact hσr
    subst_vars
    exact ⟨n, .bv (sk1.a.toNat + k), Bv.bvzeroExtend k v1, hn, hσ, by
      rw [hstepIdx rfl]; simp [evalIndexedInline2Op, hk]⟩
  · -- bvSignExtend
    obtain ⟨k, hk, hbv1, hbvr, hrw⟩ := hty
    obtain ⟨_, hσ1'⟩ := resolveSort_bv_of_dagWf hwf hsk1 hbv1
    obtain ⟨_, hσr⟩ := resolveSort_bv_of_dagWf hwf hsr hbvr
    have : σ1 = .bv sk1.a.toNat := by rw [hσ1, Option.some.injEq] at hσ1'; exact hσ1'
    have hσEq : σ = .bv (sk1.a.toNat + k) := by
      rw [hrw] at hσr; rw [hσ, Option.some.injEq] at hσr; exact hσr
    subst_vars
    exact ⟨n, .bv (sk1.a.toNat + k), Bv.bvsignExtend k v1, hn, hσ, by
      rw [hstepIdx rfl]; simp [evalIndexedInline2Op, hk]⟩
  · -- bvRepeat
    obtain ⟨k, hk, hkPos, hbv1, hbvr, hrw⟩ := hty
    obtain ⟨_, hσ1'⟩ := resolveSort_bv_of_dagWf hwf hsk1 hbv1
    obtain ⟨_, hσr⟩ := resolveSort_bv_of_dagWf hwf hsr hbvr
    have : σ1 = .bv sk1.a.toNat := by rw [hσ1, Option.some.injEq] at hσ1'; exact hσ1'
    have hσEq : σ = .bv (sk1.a.toNat * k) := by
      rw [hrw] at hσr; rw [hσ, Option.some.injEq] at hσr; exact hσr
    subst_vars
    exact ⟨n, .bv (sk1.a.toNat * k), Bv.bvrepeat k v1, hn, hσ, by
      rw [hstepIdx rfl]; simp [evalIndexedInline2Op, hk, hkPos]⟩
  · -- bvRotateLeft
    obtain ⟨k, hk, hbv1, hbvr, hrw⟩ := hty
    obtain ⟨_, hσ1'⟩ := resolveSort_bv_of_dagWf hwf hsk1 hbv1
    obtain ⟨_, hσr⟩ := resolveSort_bv_of_dagWf hwf hsr hbvr
    have : σ1 = .bv sk1.a.toNat := by rw [hσ1, Option.some.injEq] at hσ1'; exact hσ1'
    have hσEq : σ = .bv sk1.a.toNat := by
      rw [hrw] at hσr; rw [hσ, Option.some.injEq] at hσr; exact hσr
    subst_vars
    exact ⟨n, .bv sk1.a.toNat, Bv.bvrotateLeft k v1, hn, hσ, by
      rw [hstepIdx rfl]; simp [evalIndexedInline2Op, hk]⟩
  · -- bvRotateRight
    obtain ⟨k, hk, hbv1, hbvr, hrw⟩ := hty
    obtain ⟨_, hσ1'⟩ := resolveSort_bv_of_dagWf hwf hsk1 hbv1
    obtain ⟨_, hσr⟩ := resolveSort_bv_of_dagWf hwf hsr hbvr
    have : σ1 = .bv sk1.a.toNat := by rw [hσ1, Option.some.injEq] at hσ1'; exact hσ1'
    have hσEq : σ = .bv sk1.a.toNat := by
      rw [hrw] at hσr; rw [hσ, Option.some.injEq] at hσr; exact hσr
    subst_vars
    exact ⟨n, .bv sk1.a.toNat, Bv.bvrotateRight k v1, hn, hσ, by
      rw [hstepIdx rfl]; simp [evalIndexedInline2Op, hk]⟩
  · -- intToBv
    obtain ⟨k, hk, hkPos, hint1, hbvr, hrw⟩ := hty
    obtain ⟨_, hσr⟩ := resolveSort_bv_of_dagWf hwf hsr hbvr
    have hσ1Eq : σ1 = .int := by
      have := resolveSort_kind_int hsk1 hint1; rw [hσ1, Option.some.injEq] at this; exact this
    have hσEq : σ = .bv k := by
      rw [hrw] at hσr; rw [hσ, Option.some.injEq] at hσr; exact hσr
    cases hσ1Eq; cases hσEq
    exact ⟨n, .bv k, Bv.intToBv k v1, hn, hσ, by
      rw [hstepIdx rfl]; simp [evalIndexedInline2Op, hk, hkPos]⟩
  · -- arraySelect
    obtain ⟨si, se, _, _, hsi, hse, hsar⟩ := resolveSort_array_of_dagWf hwf hsk0 hty.1
    have hσ0Eq : σ0 = .array si se := by rw [hσ0, Option.some.injEq] at hsar; exact hsar
    have hσ1Eq : σ1 = si := by rw [hty.2.1, hsi, Option.some.injEq] at hσ1; exact hσ1.symm
    have hσEq : σ = se := by rw [hty.2.2, hse, Option.some.injEq] at hσ; exact hσ.symm
    cases hσ0Eq; cases hσ1Eq; cases hσEq
    exact ⟨n, σ, Arrays.select v0 v1, hn, hσ, by
      rw [hstep rfl]; unfold evalBinaryOp; dsimp only; simp only [↓reduceDIte]⟩
  · -- arrayDeqDiff
    obtain ⟨si, se, _, _, hsi, _, hsar⟩ := resolveSort_array_of_dagWf hwf hsk0 hty.1
    have hσ0Eq : σ0 = .array si se := by rw [hσ0, Option.some.injEq] at hsar; exact hsar
    have hσ1Eq : σ1 = .array si se := by
      rw [← hty.2.1, hsar, Option.some.injEq] at hσ1; exact hσ1.symm
    have hσEq : σ = si := by rw [hty.2.2, hsi, Option.some.injEq] at hσ; exact hσ.symm
    cases hσ0Eq; cases hσ1Eq; cases hσEq
    exact ⟨n, σ, Arrays.deqDiff (M.valNonempty σ) v0 v1, hn, hσ, by
      rw [hstep rfl]; unfold evalBinaryOp; dsimp only; simp only [and_self, ↓reduceDIte]⟩

private theorem pooled_extract3_eq {prob : SundanceProb} {n : NodeRec} {p0 p1 p2 : UInt32}
    (ha3 : n.a1.toNat = 3) (hpLe : n.a0.toNat + n.a1.toNat ≤ prob.pool.size)
    (hp0 : prob.pool[n.a0.toNat]? = some p0) (hp1 : prob.pool[n.a0.toNat + 1]? = some p1)
    (hp2 : prob.pool[n.a0.toNat + 2]? = some p2) :
    (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList = [p0, p1, p2] := by
  rw [ha3]
  have h0 : n.a0.toNat < prob.pool.size := by omega
  have h1 : n.a0.toNat + 1 < prob.pool.size := by omega
  have h2 : n.a0.toNat + 2 < prob.pool.size := by omega
  rw [Array.getElem?_eq_getElem h0, Option.some.injEq] at hp0
  rw [Array.getElem?_eq_getElem h1, Option.some.injEq] at hp1
  rw [Array.getElem?_eq_getElem h2, Option.some.injEq] at hp2
  apply List.ext_getElem (by simp; omega)
  intro k hk1 hk2
  have hk3 : k < 3 := by simpa using hk2
  simp only [Array.getElem_toList, Array.getElem_extract]
  match k with
  | 0 => simpa using hp0
  | 1 => simpa using hp1
  | 2 => simpa using hp2

private theorem pooled_vals_all_sort {prob : SundanceProb} {upto : Nat}
    {M : Model (probToSig prob)} {ρ : VarEnv M} {i : Nat} {n : NodeRec} {τ : SmtSort}
    (hi : i < upto) (har : n.ar = .pooled) (hpLe : n.a0.toNat + n.a1.toNat ≤ prob.pool.size)
    (hchLt : ∀ c ∈ dagNodeChildIds (probToDag prob) n, c < i)
    (ih : ∀ m < i, m < upto → ∃ n' σ' v', prob.nodes[m]? = some n' ∧
      resolveSort prob.sorts n'.sortId.toNat = some σ' ∧
      evalDagNode (probToDag prob) M ρ m = some ⟨σ', v'⟩)
    (hall : ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
      ∃ ck, prob.nodes[pk.toNat]? = some ck ∧ resolveSort prob.sorts ck.sortId.toNat = some τ) :
    ∃ xs : List (M.Val τ),
      ((prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
        if _ : cid.toNat < i then evalDagNode (probToDag prob) M ρ cid.toNat else none).mapM
        (castVal? τ) = some xs ∧ xs.length = n.a1.toNat := by
  let vals := (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map fun cid =>
    if _ : cid.toNat < i then evalDagNode (probToDag prob) M ρ cid.toNat else none
  have hids : ∀ v ∈ vals, ∃ x : M.Val τ, v = some ⟨τ, x⟩ := by
    intro v hv
    simp only [vals, List.mem_map] at hv
    obtain ⟨cid, hcid, rfl⟩ := hv
    rw [Array.mem_toList_iff] at hcid
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hcid
    have hkLt : k < n.a1.toNat := by simp only [Array.size_extract] at hk; omega
    obtain ⟨pk, hpk, ck, hck, hτk⟩ := hall k hkLt
    have hpkEq : (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat))[k] = pk := by
      rw [Array.getElem_extract]
      have hltP : n.a0.toNat + k < prob.pool.size := by omega
      rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hpk; exact hpk
    rw [hpkEq]
    have hltI : pk.toNat < i := by
      apply hchLt pk.toNat
      unfold dagNodeChildIds; rw [har]; simp only [probToDag, List.mem_map]
      exact ⟨pk, hpkEq ▸ Array.mem_toList_iff.mpr (Array.getElem_mem hk), rfl⟩
    obtain ⟨ck', σk, vk, hck', hσk, hevk⟩ := ih pk.toNat hltI (by omega)
    rw [hck, Option.some.injEq] at hck'; subst hck'
    have : σk = τ := by rw [hσk, Option.some.injEq] at hτk; exact hτk
    subst this
    exact ⟨vk, by simp [hltI, hevk]⟩
  obtain ⟨xs, hxs, hlen, _⟩ := mapM_castVal?_of_all τ vals hids
  exact ⟨xs, hxs, by simp [vals] at hlen; omega⟩

private theorem evalDagNode_of_probTyped_pooled {prob : SundanceProb} (hwf : ProbDagWf prob)
    {upto : Nat} (M : Model (probToSig prob)) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {sr : SortRec} {σ : SmtSort} {op : NodeOp}
    (hi : i < upto) (hn : prob.nodes[i]? = some n) (hsr : prob.sorts[n.sortId.toNat]? = some sr)
    (hσ : resolveSort prob.sorts n.sortId.toNat = some σ)
    (hop : NodeOp.ofUInt16? n.op = some op) (har : n.ar = .pooled)
    (hchLt : ∀ c ∈ dagNodeChildIds (probToDag prob) n, c < i)
    (ih : ∀ m < i, m < upto → ∃ n' σ' v', prob.nodes[m]? = some n' ∧
      resolveSort prob.sorts n'.sortId.toNat = some σ' ∧
      evalDagNode (probToDag prob) M ρ m = some ⟨σ', v'⟩)
    (hbody : ProbPooledTyped prob n sr) :
    ∃ n' σ' v', prob.nodes[i]? = some n' ∧
      resolveSort prob.sorts n'.sortId.toNat = some σ' ∧
      evalDagNode (probToDag prob) M ρ i = some ⟨σ', v'⟩ := by
  obtain ⟨hpLe, hty⟩ := hbody
  rw [hop] at hty
  let ids := (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList
  let vals := ids.map fun cid =>
    if _ : cid.toNat < i then evalDagNode (probToDag prob) M ρ cid.toNat else none
  have hstepO : op ≠ .forallOp → op ≠ .existsOp →
      evalDagNode (probToDag prob) M ρ i =
        evalPooledOp (probToDag prob) M op σ (ids.map UInt32.toNat) vals := fun h1 h2 =>
    evalDagNode_pooled_other (probToDag prob) M ρ hn hop hσ har hpLe h1 h2
  cases op <;> simp only at hty <;> try exact False.elim hty
  · -- and
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hty.1; rw [hσ, Option.some.injEq] at this; exact this
    subst this
    obtain ⟨xs, hxs, _⟩ := pooled_vals_all_sort hi har hpLe hchLt ih (fun k hk => by
      obtain ⟨pk, hpk, ck, hck, sk, hsk, hkb⟩ := hty.2 k hk
      exact ⟨pk, hpk, ck, hck, resolveSort_kind_bool hsk hkb⟩)
    change vals.mapM (castVal? .bool) = some xs at hxs
    exact ⟨n, .bool, Core.smtAndN xs, hn, hσ, by
      rw [hstepO (by decide) (by decide)]; simp only [evalPooledOp, hxs, Option.map_some]⟩
  · -- or
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hty.1; rw [hσ, Option.some.injEq] at this; exact this
    subst this
    obtain ⟨xs, hxs, _⟩ := pooled_vals_all_sort hi har hpLe hchLt ih (fun k hk => by
      obtain ⟨pk, hpk, ck, hck, sk, hsk, hkb⟩ := hty.2 k hk
      exact ⟨pk, hpk, ck, hck, resolveSort_kind_bool hsk hkb⟩)
    change vals.mapM (castVal? .bool) = some xs at hxs
    exact ⟨n, .bool, Core.smtOrN xs, hn, hσ, by
      rw [hstepO (by decide) (by decide)]; simp only [evalPooledOp, hxs, Option.map_some]⟩
  · -- xor
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hty.1; rw [hσ, Option.some.injEq] at this; exact this
    subst this
    obtain ⟨xs, hxs, _⟩ := pooled_vals_all_sort hi har hpLe hchLt ih (fun k hk => by
      obtain ⟨pk, hpk, ck, hck, sk, hsk, hkb⟩ := hty.2 k hk
      exact ⟨pk, hpk, ck, hck, resolveSort_kind_bool hsk hkb⟩)
    change vals.mapM (castVal? .bool) = some xs at hxs
    exact ⟨n, .bool, Core.smtXorN xs, hn, hσ, by
      rw [hstepO (by decide) (by decide)]; simp only [evalPooledOp, hxs, Option.map_some]⟩
  · -- implies
    obtain ⟨hge2, hbool, hall⟩ := hty
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hbool; rw [hσ, Option.some.injEq] at this; exact this
    subst this
    obtain ⟨xs, hxs, _⟩ := pooled_vals_all_sort hi har hpLe hchLt ih (fun k hk => by
      obtain ⟨pk, hpk, ck, hck, sk, hsk, hkb⟩ := hall k hk
      exact ⟨pk, hpk, ck, hck, resolveSort_kind_bool hsk hkb⟩)
    change vals.mapM (castVal? .bool) = some xs at hxs
    have hlenV : 2 ≤ vals.length := by simp [vals, ids]; omega
    exact ⟨n, .bool, Core.smtImpN xs, hn, hσ, by
      rw [hstepO (by decide) (by decide)]
      simp only [evalPooledOp, hlenV, ↓reduceIte, hxs, Option.map_some]⟩
  · -- eq
    obtain ⟨hge2, hbool, p0, c0, hp0, hc0, hall⟩ := hty
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hbool; rw [hσ, Option.some.injEq] at this; exact this
    subst this
    have hc0Lt : p0.toNat < prob.nodes.size := by
      cases Nat.lt_or_ge p0.toNat prob.nodes.size with
      | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hc0; cases hc0
    obtain ⟨τ, hτ, _⟩ := resolveSort_of_dagWf hwf.1 (hwf.1.2 p0.toNat hc0Lt c0 hc0).2.1
    dsimp only [probToDag] at hτ
    obtain ⟨xs, hxs, hxsLen⟩ := pooled_vals_all_sort hi har hpLe hchLt ih (fun k hk => by
      obtain ⟨pk, hpk, ck, hck, hsEq⟩ := hall k hk
      exact ⟨pk, hpk, ck, hck, hsEq ▸ hτ⟩)
    change vals.mapM (castVal? τ) = some xs at hxs
    cases hv : vals with
    | nil => have : vals.length = n.a1.toNat := by simp [vals, ids]; omega
             rw [hv] at this; simp at this; omega
    | cons v0 vrest =>
      rw [hv] at hxs
      cases hcv0 : castVal? τ v0 with
      | none => simp [List.mapM_cons, hcv0] at hxs
      | some x0 =>
        cases hcvr : vrest.mapM (castVal? τ) with
        | none => simp [List.mapM_cons, hcv0, hcvr] at hxs
        | some xrest =>
          have hv0Eq : v0 = some ⟨τ, x0⟩ := by
            cases v0 with
            | none => cases hcv0
            | some p =>
              rcases p with ⟨σ', val'⟩
              simp only [castVal?] at hcv0
              split at hcv0
              · subst_vars; simp only [Option.some.injEq] at hcv0; subst hcv0; rfl
              · cases hcv0
          have hrGe : 1 ≤ vrest.length := by
            have : vals.length = n.a1.toNat := by simp [vals, ids]; omega
            rw [hv] at this; simp at this; omega
          exact ⟨n, .bool, Core.smtEqChain (x0 :: xrest), hn, hσ, by
            rw [hstepO (by decide) (by decide), hv, hv0Eq]
            simp only [evalPooledOp, hrGe, ↓reduceIte, hcvr, Option.map_some]⟩
  · -- distinct
    obtain ⟨hge2, hbool, p0, c0, hp0, hc0, hall⟩ := hty
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hbool; rw [hσ, Option.some.injEq] at this; exact this
    subst this
    have hc0Lt : p0.toNat < prob.nodes.size := by
      cases Nat.lt_or_ge p0.toNat prob.nodes.size with
      | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hc0; cases hc0
    obtain ⟨τ, hτ, _⟩ := resolveSort_of_dagWf hwf.1 (hwf.1.2 p0.toNat hc0Lt c0 hc0).2.1
    dsimp only [probToDag] at hτ
    obtain ⟨xs, hxs, hxsLen⟩ := pooled_vals_all_sort hi har hpLe hchLt ih (fun k hk => by
      obtain ⟨pk, hpk, ck, hck, hsEq⟩ := hall k hk
      exact ⟨pk, hpk, ck, hck, hsEq ▸ hτ⟩)
    change vals.mapM (castVal? τ) = some xs at hxs
    cases hv : vals with
    | nil => have : vals.length = n.a1.toNat := by simp [vals, ids]; omega
             rw [hv] at this; simp at this; omega
    | cons v0 vrest =>
      rw [hv] at hxs
      cases hcv0 : castVal? τ v0 with
      | none => simp [List.mapM_cons, hcv0] at hxs
      | some x0 =>
        cases hcvr : vrest.mapM (castVal? τ) with
        | none => simp [List.mapM_cons, hcv0, hcvr] at hxs
        | some xrest =>
          have hv0Eq : v0 = some ⟨τ, x0⟩ := by
            cases v0 with
            | none => cases hcv0
            | some p =>
              rcases p with ⟨σ', val'⟩
              simp only [castVal?] at hcv0
              split at hcv0
              · subst_vars; simp only [Option.some.injEq] at hcv0; subst hcv0; rfl
              · cases hcv0
          have hrGe : 1 ≤ vrest.length := by
            have : vals.length = n.a1.toNat := by simp [vals, ids]; omega
            rw [hv] at this; simp at this; omega
          exact ⟨n, .bool, Core.smtDistinct (x0 :: xrest), hn, hσ, by
            rw [hstepO (by decide) (by decide), hv, hv0Eq]
            simp only [evalPooledOp, hrGe, ↓reduceIte, hcvr, Option.map_some]⟩
  · -- ite
    obtain ⟨ha3, p0, p1, p2, hp0, hp1, hp2, c0, c1, c2, hc0, hc1, hc2, sk0, hsk0, hb0, hs1, hs2⟩ :=
      hty
    have hex := pooled_extract3_eq ha3 hpLe hp0 hp1 hp2
    have hlt3 : p0.toNat < i ∧ p1.toNat < i ∧ p2.toNat < i := by
      have hch : ∀ cid ∈ [p0, p1, p2], cid.toNat < i := fun cid hcid =>
        hchLt cid.toNat (by
          unfold dagNodeChildIds; rw [har]; simp only [probToDag, hex, List.mem_map]
          exact ⟨cid, hcid, rfl⟩)
      exact ⟨hch p0 (by simp), hch p1 (by simp), hch p2 (by simp)⟩
    obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ := ih p0.toNat hlt3.1 (by omega)
    obtain ⟨c1', σ1, v1, hc1', hσ1, hev1⟩ := ih p1.toNat hlt3.2.1 (by omega)
    obtain ⟨c2', σ2, v2, hc2', hσ2, hev2⟩ := ih p2.toNat hlt3.2.2 (by omega)
    rw [hc0, Option.some.injEq] at hc0'; subst hc0'
    rw [hc1, Option.some.injEq] at hc1'; subst hc1'
    rw [hc2, Option.some.injEq] at hc2'; subst hc2'
    have hσ0Eq : σ0 = .bool := by
      have := resolveSort_kind_bool hsk0 hb0; rw [hσ0, Option.some.injEq] at this; exact this
    have hσ1Eq : σ1 = σ := by rw [hs1, hσ, Option.some.injEq] at hσ1; exact hσ1.symm
    have hσ2Eq : σ2 = σ := by rw [hs2, hσ, Option.some.injEq] at hσ2; exact hσ2.symm
    cases hσ0Eq; cases hσ1Eq; cases hσ2Eq
    refine ⟨n, σ, Core.smtIte v0 v1 v2, hn, hσ, ?_⟩
    rw [hstepO (by decide) (by decide)]
    simp only [vals, ids, hex, List.map_cons, List.map_nil, hlt3.1, hlt3.2.1, hlt3.2.2,
      ↓reduceDIte, hev0, hev1, hev2, evalPooledOp]
  · -- intAdd
    have : σ = .int := by
      have := resolveSort_kind_int hsr hty.1; rw [hσ, Option.some.injEq] at this; exact this
    subst this
    obtain ⟨xs, hxs, _⟩ := pooled_vals_all_sort hi har hpLe hchLt ih (fun k hk => by
      obtain ⟨pk, hpk, ck, hck, sk, hsk, hki⟩ := hty.2 k hk
      exact ⟨pk, hpk, ck, hck, resolveSort_kind_int hsk hki⟩)
    change vals.mapM (castVal? .int) = some xs at hxs
    exact ⟨n, .int, Ints.intAddN xs, hn, hσ, by
      rw [hstepO (by decide) (by decide)]; simp only [evalPooledOp, hxs, Option.map_some]⟩
  · -- intMul
    have : σ = .int := by
      have := resolveSort_kind_int hsr hty.1; rw [hσ, Option.some.injEq] at this; exact this
    subst this
    obtain ⟨xs, hxs, _⟩ := pooled_vals_all_sort hi har hpLe hchLt ih (fun k hk => by
      obtain ⟨pk, hpk, ck, hck, sk, hsk, hki⟩ := hty.2 k hk
      exact ⟨pk, hpk, ck, hck, resolveSort_kind_int hsk hki⟩)
    change vals.mapM (castVal? .int) = some xs at hxs
    exact ⟨n, .int, Ints.intMulN xs, hn, hσ, by
      rw [hstepO (by decide) (by decide)]; simp only [evalPooledOp, hxs, Option.map_some]⟩
  · -- realAdd
    have : σ = .real := by
      have := resolveSort_kind_real hsr hty.1; rw [hσ, Option.some.injEq] at this; exact this
    subst this
    obtain ⟨xs, hxs, _⟩ := pooled_vals_all_sort hi har hpLe hchLt ih (fun k hk => by
      obtain ⟨pk, hpk, ck, hck, sk, hsk, hkr⟩ := hty.2 k hk
      exact ⟨pk, hpk, ck, hck, resolveSort_kind_real hsk hkr⟩)
    change vals.mapM (castVal? .real) = some xs at hxs
    exact ⟨n, .real, @Reals.realAddN M.R M.realField xs, hn, hσ, by
      rw [hstepO (by decide) (by decide)]; simp only [evalPooledOp, hxs, Option.map_some]⟩
  · -- realMul
    have : σ = .real := by
      have := resolveSort_kind_real hsr hty.1; rw [hσ, Option.some.injEq] at this; exact this
    subst this
    obtain ⟨xs, hxs, _⟩ := pooled_vals_all_sort hi har hpLe hchLt ih (fun k hk => by
      obtain ⟨pk, hpk, ck, hck, sk, hsk, hkr⟩ := hty.2 k hk
      exact ⟨pk, hpk, ck, hck, resolveSort_kind_real hsk hkr⟩)
    change vals.mapM (castVal? .real) = some xs at hxs
    exact ⟨n, .real, @Reals.realMulN M.R M.realField xs, hn, hσ, by
      rw [hstepO (by decide) (by decide)]; simp only [evalPooledOp, hxs, Option.map_some]⟩
  -- bvand, bvor, bvxor, bvadd, bvmul
  all_goals first
    | (obtain ⟨hge1, hbv, hall⟩ := hty
       obtain ⟨_, hσbv⟩ := resolveSort_bv_of_dagWf hwf hsr hbv
       have : σ = .bv sr.a.toNat := by rw [hσ, Option.some.injEq] at hσbv; exact hσbv
       subst this
       obtain ⟨xs, hxs, _⟩ := pooled_vals_all_sort hi har hpLe hchLt ih (fun k hk => by
         obtain ⟨pk, hpk, ck, hck, hsEq⟩ := hall k hk
         exact ⟨pk, hpk, ck, hck, hsEq ▸ hσ⟩)
       change vals.mapM (castVal? (.bv sr.a.toNat)) = some xs at hxs
       cases hv : vals with
       | nil => have : vals.length = n.a1.toNat := by simp [vals, ids]; omega
                rw [hv] at this; simp at this; omega
       | cons v0 vrest =>
         rw [hv] at hxs
         cases hcv0 : castVal? (.bv sr.a.toNat) v0 with
         | none => simp [List.mapM_cons, hcv0] at hxs
         | some x0 =>
           cases hcvr : vrest.mapM (castVal? (.bv sr.a.toNat)) with
           | none => simp [List.mapM_cons, hcv0, hcvr] at hxs
           | some xrest =>
             have hv0Eq : v0 = some ⟨.bv sr.a.toNat, x0⟩ := by
               cases v0 with
               | none => cases hcv0
               | some p =>
                 rcases p with ⟨σ', val'⟩
                 simp only [castVal?] at hcv0
                 split at hcv0
                 · subst_vars; simp only [Option.some.injEq] at hcv0; subst hcv0; rfl
                 · cases hcv0
             exact ⟨n, .bv sr.a.toNat, _, hn, hσ, by
               rw [hstepO (by decide) (by decide), hv, hv0Eq]
               simp only [evalPooledOp, hcvr, Option.map_some]; rfl⟩)
    | skip
  · -- bvconcat
    obtain ⟨hge2, hbv, hall, hsum⟩ := hty
    obtain ⟨_, hσbv⟩ := resolveSort_bv_of_dagWf hwf hsr hbv
    have : σ = .bv sr.a.toNat := by rw [hσ, Option.some.injEq] at hσbv; exact hσbv
    subst this
    let ws : List Nat := (List.range n.a1.toNat).map fun k =>
      match prob.pool[n.a0.toNat + k]? with
      | some cid =>
        match prob.nodes[cid.toNat]? with
        | some cn =>
          match prob.sorts[cn.sortId.toNat]? with
          | some sr' => sr'.a.toNat
          | none => 0
        | none => 0
      | none => 0
    have hwsSum : ∀ (off cnt : Nat),
        ((List.range cnt).map fun k =>
          match prob.pool[off + k]? with
          | some cid =>
            match prob.nodes[cid.toNat]? with
            | some cn =>
              match prob.sorts[cn.sortId.toNat]? with
              | some sr' => sr'.a.toNat
              | none => 0
            | none => 0
          | none => 0).sum = poolBvWidthSum prob off cnt := by
      intro off cnt
      induction cnt generalizing off with
      | zero => rfl
      | succ c ihc =>
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        unfold poolBvWidthSum
        simp only [Nat.add_zero]
        congr 1
        have hmap : ((List.range c).map ((fun k =>
            match prob.pool[off + k]? with
            | some cid =>
              match prob.nodes[cid.toNat]? with
              | some cn =>
                match prob.sorts[cn.sortId.toNat]? with
                | some sr' => sr'.a.toNat
                | none => 0
              | none => 0
            | none => 0) ∘ Nat.succ)) =
            (List.range c).map (fun k =>
              match prob.pool[off + 1 + k]? with
              | some cid =>
                match prob.nodes[cid.toNat]? with
                | some cn =>
                  match prob.sorts[cn.sortId.toNat]? with
                  | some sr' => sr'.a.toNat
                  | none => 0
                | none => 0
              | none => 0) := by
          apply List.map_congr_left; intro k _
          simp only [Function.comp_apply, show off + (k + 1) = off + 1 + k by omega]
        rw [hmap, ihc (off + 1)]
    have hsumW : ws.sum = sr.a.toNat := by rw [hwsSum, hsum]
    have hlenV : ws.length = vals.length := by simp [ws, vals, ids]; omega
    obtain ⟨x, hx⟩ := evalBvConcatList?_of_all ws vals (by simp [ws]; omega) hlenV (fun k hk => by
      have hkLt : k < n.a1.toNat := by simpa [ws] using hk
      obtain ⟨pk, hpk, ck, hck, sk, hsk, hkb⟩ := hall k hkLt
      obtain ⟨_, hσkBv⟩ := resolveSort_bv_of_dagWf hwf hsk hkb
      have hpkEq : (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat))[k]'(by
          simp; omega) = pk := by
        rw [Array.getElem_extract]
        have hltP : n.a0.toNat + k < prob.pool.size := by omega
        rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hpk; exact hpk
      have hltI : pk.toNat < i := by
        apply hchLt pk.toNat
        unfold dagNodeChildIds; rw [har]; simp only [probToDag, List.mem_map]
        exact ⟨pk, hpkEq ▸ Array.mem_toList_iff.mpr (Array.getElem_mem _), rfl⟩
      obtain ⟨ck', σk, vk, hck', hσk, hevk⟩ := ih pk.toNat hltI (by omega)
      rw [hck, Option.some.injEq] at hck'; subst hck'
      have hσkEq : σk = .bv sk.a.toNat := by rw [hσk, Option.some.injEq] at hσkBv; exact hσkBv
      subst hσkEq
      have hwk : ws[k] = sk.a.toNat := by
        simp [ws, hpk, hck, hsk]
      refine ⟨hwk.symm ▸ vk, ?_⟩
      have hgetV : vals[k]'(by omega) =
          if _ : pk.toNat < i then evalDagNode (probToDag prob) M ρ pk.toNat else none := by
        simp only [vals, ids, List.getElem_map, Array.getElem_toList, hpkEq]
      rw [hgetV]
      simp only [hltI, ↓reduceDIte, hevk]
      have hcast : ∀ {w1 w2 : Nat} (he : w1 = w2) (v : BitVec w1),
          (⟨.bv w1, v⟩ : Σ σ, M.Val σ) = ⟨.bv w2, he ▸ v⟩ := by rintro _ _ rfl _; rfl
      exact congrArg some (hcast hwk.symm vk))
    have hlenGe : 2 ≤ vals.length := by simp [vals, ids]; omega
    refine ⟨n, .bv sr.a.toNat, hsumW ▸ x, hn, hσ, ?_⟩
    rw [hstepO (by decide) (by decide)]
    simp only [evalPooledOp, hlenGe, ↓reduceIte, hx, Option.map_some]
    have hcast : ∀ {w1 w2 : Nat} (he : w1 = w2) (v : BitVec w1),
        (⟨.bv w1, v⟩ : Σ σ, M.Val σ) = ⟨.bv w2, he ▸ v⟩ := by rintro _ _ rfl _; rfl
    exact congrArg some (hcast hsumW x)
  · -- bvextract
    obtain ⟨ha3, hbv, p0, p1, p2, hp0, hp1, hp2, hiN, loN, hhi, hlo, c2, hc2, sk2, hsk2, hbv2,
      hleHL, hltHW, hrw⟩ := hty
    have hex := pooled_extract3_eq ha3 hpLe hp0 hp1 hp2
    have hlt3 : p0.toNat < i ∧ p1.toNat < i ∧ p2.toNat < i := by
      have hch : ∀ cid ∈ [p0, p1, p2], cid.toNat < i := fun cid hcid =>
        hchLt cid.toNat (by
          unfold dagNodeChildIds; rw [har]; simp only [probToDag, hex, List.mem_map]
          exact ⟨cid, hcid, rfl⟩)
      exact ⟨hch p0 (by simp), hch p1 (by simp), hch p2 (by simp)⟩
    obtain ⟨_, σ0, v0, _, _, hev0⟩ := ih p0.toNat hlt3.1 (by omega)
    obtain ⟨_, σ1, v1, _, _, hev1⟩ := ih p1.toNat hlt3.2.1 (by omega)
    obtain ⟨c2', σ2, v2, hc2', hσ2, hev2⟩ := ih p2.toNat hlt3.2.2 (by omega)
    rw [hc2, Option.some.injEq] at hc2'; subst hc2'
    obtain ⟨_, hσ2'⟩ := resolveSort_bv_of_dagWf hwf hsk2 hbv2
    obtain ⟨_, hσr⟩ := resolveSort_bv_of_dagWf hwf hsr hbv
    have hσ2Eq : σ2 = .bv sk2.a.toNat := by rw [hσ2, Option.some.injEq] at hσ2'; exact hσ2'
    have hσEq : σ = .bv (hiN - loN + 1) := by
      rw [hrw] at hσr; rw [hσ, Option.some.injEq] at hσr; exact hσr
    cases hσ2Eq; cases hσEq
    refine ⟨n, .bv (hiN - loN + 1), Bv.bvextract hiN loN v2, hn, hσ, ?_⟩
    rw [hstepO (by decide) (by decide)]
    simp only [vals, ids, hex, List.map_cons, List.map_nil, hlt3.1, hlt3.2.1, hlt3.2.2,
      ↓reduceDIte, hev0, hev1, hev2, evalPooledOp, Option.bind_eq_bind, hhi, hlo, Option.bind_some,
      hleHL, hltHW, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  · -- arrayStore
    obtain ⟨ha3, harS, p0, p1, p2, hp0, hp1, hp2, c0, c1, c2, hc0, hc1, hc2, hs0, hs1, hs2⟩ := hty
    obtain ⟨si, se, _, _, hsi, hse, hsar⟩ := resolveSort_array_of_dagWf hwf hsr harS
    have hex := pooled_extract3_eq ha3 hpLe hp0 hp1 hp2
    have hlt3 : p0.toNat < i ∧ p1.toNat < i ∧ p2.toNat < i := by
      have hch : ∀ cid ∈ [p0, p1, p2], cid.toNat < i := fun cid hcid =>
        hchLt cid.toNat (by
          unfold dagNodeChildIds; rw [har]; simp only [probToDag, hex, List.mem_map]
          exact ⟨cid, hcid, rfl⟩)
      exact ⟨hch p0 (by simp), hch p1 (by simp), hch p2 (by simp)⟩
    obtain ⟨c0', σ0, v0, hc0', hσ0, hev0⟩ := ih p0.toNat hlt3.1 (by omega)
    obtain ⟨c1', σ1, v1, hc1', hσ1, hev1⟩ := ih p1.toNat hlt3.2.1 (by omega)
    obtain ⟨c2', σ2, v2, hc2', hσ2, hev2⟩ := ih p2.toNat hlt3.2.2 (by omega)
    rw [hc0, Option.some.injEq] at hc0'; subst hc0'
    rw [hc1, Option.some.injEq] at hc1'; subst hc1'
    rw [hc2, Option.some.injEq] at hc2'; subst hc2'
    have hσEq : σ = .array si se := by rw [hσ, Option.some.injEq] at hsar; exact hsar
    have hσ0Eq : σ0 = .array si se := by rw [hs0, hsar, Option.some.injEq] at hσ0; exact hσ0.symm
    have hσ1Eq : σ1 = si := by rw [hs1, hsi, Option.some.injEq] at hσ1; exact hσ1.symm
    have hσ2Eq : σ2 = se := by rw [hs2, hse, Option.some.injEq] at hσ2; exact hσ2.symm
    cases hσEq; cases hσ0Eq; cases hσ1Eq; cases hσ2Eq
    refine ⟨n, .array si se, Arrays.store v0 v1 v2, hn, hσ, ?_⟩
    rw [hstepO (by decide) (by decide)]
    simp only [vals, ids, hex, List.map_cons, List.map_nil, hlt3.1, hlt3.2.1, hlt3.2.2,
      ↓reduceDIte, hev0, hev1, hev2, evalPooledOp, and_self, ↓reduceDIte]
  · -- forallOp
    obtain ⟨hge2, hbool, hvars⟩ := hty
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hbool; rw [hσ, Option.some.injEq] at this; exact this
    subst this
    obtain ⟨vs, hvs, _, _⟩ := decodeBinderVars_of_valid hwf.1 n.a0.toNat (n.a1.toNat - 1)
      (by dsimp only [probToDag]; omega) hvars
    have hbodyLt : ((probToDag prob).pool[n.a0.toNat + (n.a1.toNat - 1)]?.getD 0).toNat < i := by
      have hidxP : n.a0.toNat + (n.a1.toNat - 1) < prob.pool.size := by omega
      have hmem : (prob.pool[n.a0.toNat + (n.a1.toNat - 1)]).toNat ∈
          dagNodeChildIds (probToDag prob) n := by
        unfold dagNodeChildIds; rw [har]; simp only [probToDag, List.mem_map]
        refine ⟨prob.pool[n.a0.toNat + (n.a1.toNat - 1)], Array.mem_toList_iff.mpr ?_, rfl⟩
        rw [Array.mem_iff_getElem]
        exact ⟨n.a1.toNat - 1, by simp; omega, by simp [Array.getElem_extract]⟩
      simpa [probToDag, hidxP] using hchLt _ hmem
    exact ⟨n, .bool, _, hn, hσ,
      evalDagNode_forall (probToDag prob) M ρ hn hop hσ har hpLe hge2 hbodyLt hvs⟩
  · -- existsOp
    obtain ⟨hge2, hbool, hvars⟩ := hty
    have : σ = .bool := by
      have := resolveSort_kind_bool hsr hbool; rw [hσ, Option.some.injEq] at this; exact this
    subst this
    obtain ⟨vs, hvs, _, _⟩ := decodeBinderVars_of_valid hwf.1 n.a0.toNat (n.a1.toNat - 1)
      (by dsimp only [probToDag]; omega) hvars
    have hbodyLt : ((probToDag prob).pool[n.a0.toNat + (n.a1.toNat - 1)]?.getD 0).toNat < i := by
      have hidxP : n.a0.toNat + (n.a1.toNat - 1) < prob.pool.size := by omega
      have hmem : (prob.pool[n.a0.toNat + (n.a1.toNat - 1)]).toNat ∈
          dagNodeChildIds (probToDag prob) n := by
        unfold dagNodeChildIds; rw [har]; simp only [probToDag, List.mem_map]
        refine ⟨prob.pool[n.a0.toNat + (n.a1.toNat - 1)], Array.mem_toList_iff.mpr ?_, rfl⟩
        rw [Array.mem_iff_getElem]
        exact ⟨n.a1.toNat - 1, by simp; omega, by simp [Array.getElem_extract]⟩
      simpa [probToDag, hidxP] using hchLt _ hmem
    exact ⟨n, .bool, _, hn, hσ,
      evalDagNode_exists (probToDag prob) M ρ hn hop hσ har hpLe hge2 hbodyLt hvs⟩

private theorem evalDagNode_of_probTyped_symApp {prob : SundanceProb} (hwf : ProbDagWf prob)
    {upto : Nat} (M : Model (probToSig prob)) (ρ : VarEnv M)
    {i : Nat} {n : NodeRec} {σ : SmtSort} {op : NodeOp}
    (hi : i < upto) (hn : prob.nodes[i]? = some n)
    (hσ : resolveSort prob.sorts n.sortId.toNat = some σ)
    (hop : NodeOp.ofUInt16? n.op = some op) (har : n.ar = .symApp)
    (hchLt : ∀ c ∈ dagNodeChildIds (probToDag prob) n, c < i)
    (ih : ∀ m < i, m < upto → ∃ n' σ' v', prob.nodes[m]? = some n' ∧
      resolveSort prob.sorts n'.sortId.toNat = some σ' ∧
      evalDagNode (probToDag prob) M ρ m = some ⟨σ', v'⟩)
    (hbody : 1 ≤ n.a1.toNat ∧ n.a0.toNat + n.a1.toNat ≤ prob.pool.size ∧
      ∃ symId, prob.pool[n.a0.toNat]? = some symId ∧
      ∃ sym, prob.syms[symId.toNat]? = some sym ∧
        sym.arity.toNat = n.a1.toNat - 1 ∧ sym.retSort = n.sortId ∧
        sym.argPoolOff.toNat + sym.arity.toNat ≤ prob.pool.size ∧
        ∀ k < sym.arity.toNat,
          ∃ cid, prob.pool[n.a0.toNat + 1 + k]? = some cid ∧
          ∃ cn, prob.nodes[cid.toNat]? = some cn ∧
          prob.pool[sym.argPoolOff.toNat + k]? = some cn.sortId) :
    ∃ n' σ' v', prob.nodes[i]? = some n' ∧
      resolveSort prob.sorts n'.sortId.toNat = some σ' ∧
      evalDagNode (probToDag prob) M ρ i = some ⟨σ', v'⟩ := by
  obtain ⟨hge1, hpLe, symId, hsymIdP, sym, hsym, harEq, hretEq, hoffLe, hargCheck⟩ := hbody
  have hsymLt : symId.toNat < (probToSig prob).funs.length := by
    simp only [probToSig, dagToSig, probToDag, List.length_map, Array.length_toList]
    cases Nat.lt_or_ge symId.toNat prob.syms.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hsym; cases hsym
  have hfs : (probToSig prob).funs.get ⟨symId.toNat, hsymLt⟩ =
      decodeSymFunSig prob.sorts prob.pool sym := by
    simp only [probToSig, dagToSig, probToDag, List.get_eq_getElem, List.getElem_map]
    have hltS : symId.toNat < prob.syms.size := by
      simpa [probToSig, dagToSig, probToDag] using hsymLt
    rw [Array.getElem?_eq_getElem hltS, Option.some.injEq] at hsym
    simp [hsym]
  obtain ⟨ss, hss, hssLen, hssGet⟩ := resolveSortList_of_valid hwf.1 sym.argPoolOff.toNat
    sym.arity.toNat (by dsimp only [probToDag]; exact hoffLe) (fun k hk => by
      obtain ⟨cid, hcid, cn, hcn, hexp⟩ := hargCheck k hk
      have hcidLt : cid.toNat < prob.nodes.size := by
        cases Nat.lt_or_ge cid.toNat prob.nodes.size with
        | inl h => exact h
        | inr h => rw [Array.getElem?_eq_none h] at hcn; cases hcn
      exact ⟨cn.sortId, hexp, (hwf.1.2 cid.toNat hcidLt cn hcn).2.1⟩)
  dsimp only [probToDag] at hss hssGet
  have hfsArgs : ((probToSig prob).funs.get ⟨symId.toNat, hsymLt⟩).args = ss := by
    rw [hfs]; simp [decodeSymFunSig, hss]
  have hfsRet : ((probToSig prob).funs.get ⟨symId.toNat, hsymLt⟩).ret = σ := by
    rw [hfs]; simp [decodeSymFunSig, hretEq, hσ]
  let argIds := (prob.pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat)).toList
  let argVals := argIds.map fun cid =>
    if _ : cid.toNat < i then evalDagNode (probToDag prob) M ρ cid.toNat else none
  have hlenEq : ((probToSig prob).funs.get ⟨symId.toNat, hsymLt⟩).args.length =
      argVals.length := by
    rw [hfsArgs, hssLen]; simp [argVals, argIds]; omega
  obtain ⟨args, hargs, _⟩ := buildArgsVal?_of_all _ argVals hlenEq (fun k hk => by
    have hk' : k < sym.arity.toNat := by rw [hfsArgs, hssLen] at hk; exact hk
    obtain ⟨cid, hcid, cn, hcn, hexp⟩ := hargCheck k hk'
    obtain ⟨esid, hesid, hresE⟩ := hssGet k hk'
    rw [hexp, Option.some.injEq] at hesid; subst hesid
    have hgetId : argIds[k]'(by simp [argIds]; omega) = cid := by
      simp only [argIds, Array.getElem_toList, Array.getElem_extract]
      have hltP : n.a0.toNat + 1 + k < prob.pool.size := by omega
      rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hcid; exact hcid
    have hcidLtI : cid.toNat < i := by
      apply hchLt cid.toNat
      unfold dagNodeChildIds; rw [har]; simp only [hge1, ↓reduceIte, probToDag, List.mem_map]
      exact ⟨cid, hgetId ▸ List.getElem_mem _, rfl⟩
    obtain ⟨cn', σk, vk, hcn', hσk, hevk⟩ := ih cid.toNat hcidLtI (by omega)
    rw [hcn, Option.some.injEq] at hcn'; subst hcn'
    have hσEq : σk = ((probToSig prob).funs.get ⟨symId.toNat, hsymLt⟩).args[k] := by
      have hgetEq : ss[k]'(by omega) =
          ((probToSig prob).funs.get ⟨symId.toNat, hsymLt⟩).args[k] := by
        revert hk; rw [hfsArgs]; intro _; rfl
      rw [← hgetEq]; rw [hσk, Option.some.injEq] at hresE; exact hresE
    subst hσEq
    refine ⟨vk, ?_⟩
    simp only [argVals, List.getElem_map, hgetId, hcidLtI, ↓reduceDIte, hevk])
  have hsymGetD : (prob.pool.getD n.a0.toNat 0).toNat = symId.toNat := by
    simp [Array.getD_eq_getD_getElem?, hsymIdP]
  refine ⟨n, σ, castSortVal hfsRet (M.symApply ⟨symId.toNat, hsymLt⟩ args), hn, hσ, ?_⟩
  rw [evalDagNode_symApp (probToDag prob) M ρ hn hop hσ har hge1 hpLe]
  change evalSymApply M (prob.pool.getD n.a0.toNat 0).toNat argVals = _
  rw [hsymGetD]
  simp only [evalSymApply, hsymLt, ↓reduceDIte, hargs]
  cases hfsRet; rfl

/-- **Fundamental typing theorem:** under `ProbDagWf prob` and `ProbTypedUpTo prob upto`,
every node `i < upto` evaluates in ANY model `M` and environment `ρ` to `some ⟨σ, v⟩` where
`σ` is its exact resolved sort! -/
theorem evalDagNode_of_probTyped {prob : SundanceProb} (hwf : ProbDagWf prob)
    {upto : Nat} (htyp : ProbTypedUpTo prob upto)
    (M : Model (probToSig prob)) (ρ : VarEnv M) :
    ∀ i < upto,
      ∃ n σ v, prob.nodes[i]? = some n ∧
        resolveSort prob.sorts n.sortId.toNat = some σ ∧
        evalDagNode (probToDag prob) M ρ i = some ⟨σ, v⟩ := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hup := htyp.1
    have hiSz : i < prob.nodes.size := by omega
    obtain ⟨n, hn, sr, hsr, hbody⟩ := htyp.2 i hi
    have ⟨hopSome, hsidLt, hchLt⟩ := hwf.1.2 i hiSz n hn
    obtain ⟨σ, hσ, _⟩ := resolveSort_of_dagWf hwf.1 hsidLt
    dsimp only [probToDag] at hσ
    cases hop : NodeOp.ofUInt16? n.op with
    | none => rw [hop] at hopSome; cases hopSome
    | some op =>
      have hsymRefCase : (∃ sym : SymRec, prob.syms[n.a0.toNat]? = some sym ∧
          sym.arity = 0 ∧ sym.retSort = n.sortId) →
          ∃ v : M.Val σ,
            (match prob.syms[n.a0.toNat]? with
             | some sr =>
               if sr.arity != 0 || sr.retSort != n.sortId then none
               else if sr.kind == .varSym then some ⟨σ, ρ n.a0.toNat σ⟩
               else evalSymApply M n.a0.toNat []
             | none => none) = some ⟨σ, v⟩ := by
        rintro ⟨sym, hsym, har0, hret⟩
        simp only [hsym, har0, hret, bne_self_eq_false, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte]
        by_cases hvar : sym.kind = .varSym
        · refine ⟨ρ n.a0.toNat σ, ?_⟩; rw [hvar]; rfl
        · have hsymLt : n.a0.toNat < (probToSig prob).funs.length := by
            simp only [probToSig, dagToSig, probToDag, List.length_map, Array.length_toList]
            cases Nat.lt_or_ge n.a0.toNat prob.syms.size with
            | inl h => exact h
            | inr h => rw [Array.getElem?_eq_none h] at hsym; cases hsym
          have hfs : (probToSig prob).funs.get ⟨n.a0.toNat, hsymLt⟩ =
              decodeSymFunSig prob.sorts prob.pool sym := by
            simp only [probToSig, dagToSig, probToDag, List.get_eq_getElem, List.getElem_map]
            have hltS : n.a0.toNat < prob.syms.size := by
              simpa [probToSig, dagToSig, probToDag] using hsymLt
            rw [Array.getElem?_eq_getElem hltS, Option.some.injEq] at hsym; simp [hsym]
          have hargs : ((probToSig prob).funs.get ⟨n.a0.toNat, hsymLt⟩).args = [] := by
            rw [hfs]; simp [decodeSymFunSig, har0, resolveSortList]
          have hretEq : ((probToSig prob).funs.get ⟨n.a0.toNat, hsymLt⟩).ret = σ := by
            rw [hfs]; simp [decodeSymFunSig, hret, hσ]
          have hbeAux : ∀ (dom : List SmtSort) (hd : dom = []),
              @buildArgsVal? _ M dom [] = some (hd ▸ ArgsVal.nil) := by rintro _ rfl; rfl
          have hbe := hbeAux _ hargs
          have hvarF : (sym.kind == .varSym) = false := by
            cases hsk : sym.kind <;> first | exact (hvar hsk).elim | decide
          refine ⟨castSortVal hretEq (M.symApply ⟨n.a0.toNat, hsymLt⟩ (hargs ▸ ArgsVal.nil)), ?_⟩
          simp only [hvarF, Bool.false_eq_true, ↓reduceIte, evalSymApply, hsymLt, ↓reduceDIte, hbe]
          cases hretEq; rfl
      cases har : n.ar with
      | inline0 =>
        rw [har] at hbody
        rcases hbody with ⟨hbf, hbool, ha0, ha1⟩
        have hσb : σ = .bool := by
          have := resolveSort_kind_bool hsr hbool; rw [hσ, Option.some.injEq] at this; exact this
        subst hσb
        rcases hbf with h1 | h1
        · rw [h1, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          exact ⟨n, .bool, Core.smtTrue, hn, hσ,
            evalDagNode_boolTrue (probToDag prob) M ρ hn
              (by rw [h1]; exact NodeOp.ofUInt16?_toUInt16 _) har hσ ha0 ha1⟩
        · rw [h1, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          exact ⟨n, .bool, Core.smtFalse, hn, hσ,
            evalDagNode_boolFalse (probToDag prob) M ρ hn
              (by rw [h1]; exact NodeOp.ofUInt16?_toUInt16 _) har hσ ha0 ha1⟩
      | symRef =>
        rw [har] at hbody
        obtain ⟨hsrOp, ha1, hsym⟩ := hbody
        rw [hsrOp, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
        obtain ⟨v, hv⟩ := hsymRefCase hsym
        refine ⟨n, σ, v, hn, hσ, ?_⟩
        conv => lhs; unfold evalDagNode
        have hneOp : (NodeOp.symRef != NodeOp.symRef) = false := by decide
        simp only [probToDag, hn, hsrOp, NodeOp.ofUInt16?_toUInt16, hσ, har, ha1,
          hneOp, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact hv
      | literal =>
        rw [har] at hbody
        obtain ⟨hlitLe, hcases⟩ := hbody
        rcases hcases with ⟨h1, hk⟩ | ⟨h1, hk, hpos⟩ | ⟨hbv, hk⟩ | ⟨hre, hk, hrat⟩
        · have hσi : σ = .int := by
            have := resolveSort_kind_int hsr hk; rw [hσ, Option.some.injEq] at this; exact this
          subst hσi
          rw [h1, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          refine ⟨n, .int, (decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat : Int), hn, hσ, ?_⟩
          conv => lhs; unfold evalDagNode
          simp [probToDag, hn, h1, NodeOp.ofUInt16?_toUInt16, hσ, har, hlitLe]
        · have hσi : σ = .int := by
            have := resolveSort_kind_int hsr hk; rw [hσ, Option.some.injEq] at this; exact this
          subst hσi
          rw [h1, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          refine ⟨n, .int, -(decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat : Int), hn, hσ, ?_⟩
          conv => lhs; unfold evalDagNode
          simp [probToDag, hn, h1, NodeOp.ofUInt16?_toUInt16, hσ, har, hlitLe, hpos]
        · rw [hbv, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          obtain ⟨_, hσbv⟩ := resolveSort_bv_of_dagWf hwf hsr hk
          have hσEq : σ = .bv sr.a.toNat := by rw [hσ, Option.some.injEq] at hσbv; exact hσbv
          subst hσEq
          refine ⟨n, .bv sr.a.toNat,
            BitVec.ofNat sr.a.toNat (decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat), hn, hσ, ?_⟩
          conv => lhs; unfold evalDagNode
          simp [probToDag, hn, hbv, NodeOp.ofUInt16?_toUInt16, hσ, har, hlitLe]
        · rw [hre, NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hop; subst hop
          have hσr : σ = .real := by
            have := resolveSort_kind_real hsr hk; rw [hσ, Option.some.injEq] at this; exact this
          subst hσr
          cases hq : limbsToRat?
              (prob.lits.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList with
          | none => rw [hq] at hrat; cases hrat
          | some q =>
            refine ⟨n, .real, @RealField.ofRat M.R M.realField q, hn, hσ, ?_⟩
            conv => lhs; unfold evalDagNode
            simp only [probToDag, hn, hre, NodeOp.ofUInt16?_toUInt16, hσ, har, hlitLe, ↓reduceIte,
              decodeRealLit?, hq, Option.map_some]
      | inline1 =>
        rw [har] at hbody
        exact evalDagNode_of_probTyped_inline1 hwf M ρ hi hn hsr hσ hop har hchLt ih hbody
      | inline2 =>
        rw [har] at hbody
        exact evalDagNode_of_probTyped_inline2 hwf M ρ hi hn hsr hσ hop har hchLt ih hbody
      | pooled =>
        rw [har] at hbody
        exact evalDagNode_of_probTyped_pooled hwf M ρ hi hn hsr hσ hop har hchLt ih hbody
      | symApp =>
        rw [har] at hbody
        exact evalDagNode_of_probTyped_symApp hwf M ρ hi hn hσ hop har hchLt ih hbody

end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
