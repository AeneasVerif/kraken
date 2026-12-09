/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Lib.SubArtBridges
import Init.Omega

/-!
# Sundance `StepOp.subArt` Semantic DAG-to-`BVP1` Evaluation Bridges (`SubArtEval`)

Pure `<= std3` semantic evaluation lemmas connecting `SmtExt.evalDagNode` / `evalBvNode` /
`evalBoolNode` / `evalIntNodeArt` to `BvpEvalBv` / `BvpEvalBool` / `BvpNodeMatches`:
1. `BvpNodeMatches` / `ArtTmapValid` / `ArtVmapValid` extraction & construction,
2. `ArithBvConv` integer-projection and safe-width range/comparison bridges,
3. Backwards continuation invariant `BvpFoldSuffix` for variadic pooled Bool/BV folds
   (`and`, `or`, `xor`, `bvand`, `bvor`, `bvxor`, `bvadd`, `bvmul`, `bvconcat`),
4. `evalBvNode` / `evalBoolNode` unfolding lemmas for all 47 BV ops + Core Bool/ITE/Eq/Distinct,
5. Exact 4-way sign-case characterizations of `BitVec.smtSDiv`, `BitVec.srem`, `BitVec.smod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.Lib

open Std.Sat Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs

public section

/-! ## 1. `BvpNodeMatches`, `ArtTmapValid`, `ArtVmapValid` & `evalDagNode` Accessors -/

theorem evalDagNode_bv_of_typed {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv) :
    evalDagNode (probToDag prob) M ρ tid =
      some ⟨.bv sr.a.toNat, evalBvNode prob M ρ sr.a.toNat tid⟩ := by
  obtain ⟨n', σ, v, hn', hσ, hev⟩ := evalDagNode_of_probTyped hwf htyp M ρ tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  obtain ⟨_, hσbv⟩ := resolveSort_bv_of_dagWf hwf hsr hk
  rw [hσ, Option.some.injEq] at hσbv; subst hσbv
  unfold evalBvNode; simp only [hev, ↓reduceDIte]

theorem evalDagNode_bool_of_typed {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < prob.nodes.size) (hlt32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool) :
    evalDagNode (probToDag prob) M ρ tid =
      some ⟨.bool, evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tid)⟩ := by
  obtain ⟨n', σ, v, hn', hσ, hev⟩ := evalDagNode_of_probTyped hwf htyp M ρ tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  have hσb := resolveSort_kind_bool hsr hk
  rw [hσ, Option.some.injEq] at hσb; subst hσb
  have htid32 : (UInt32.ofNat tid).toNat = tid := by
    simp [Nat.mod_eq_of_lt hlt32]
  unfold evalBoolNode; simp only [htid32, hev]

theorem evalDagNode_int_of_typed {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .int) :
    evalDagNode (probToDag prob) M ρ tid =
      some ⟨.int, evalIntNodeArt prob M ρ tid⟩ := by
  obtain ⟨n', σ, v, hn', hσ, hev⟩ := evalDagNode_of_probTyped hwf htyp M ρ tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  have hσi := resolveSort_kind_int hsr hk
  rw [hσ, Option.some.injEq] at hσi; subst hσi
  unfold evalIntNodeArt; simp only [hev]

theorem bvpNodeMatches_bv {prob : SundanceProb} {M : Model (probToSig prob)} {ρ : VarEnv M}
    {assign : BVExpr.Assignment} {nodes : BinTree ProgNode} {tid nid : Nat}
    {n : NodeRec} {sr : SortRec} (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (hev : BvpEvalBv nodes assign nid sr.a.toNat (evalBvNode prob M ρ sr.a.toNat tid)) :
    BvpNodeMatches prob M ρ assign nodes tid nid :=
  ⟨n, hn, sr, hsr, Or.inl ⟨hk, hev⟩⟩

theorem bvpNodeMatches_bool {prob : SundanceProb} {M : Model (probToSig prob)} {ρ : VarEnv M}
    {assign : BVExpr.Assignment} {nodes : BinTree ProgNode} {tid nid : Nat}
    {n : NodeRec} {sr : SortRec} (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (hev : BvpEvalBool nodes assign nid (evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tid))) :
    BvpNodeMatches prob M ρ assign nodes tid nid :=
  ⟨n, hn, sr, hsr, Or.inr ⟨hk, hev⟩⟩

theorem artTmapValid_bv {prob : SundanceProb} {M : Model (probToSig prob)} {ρ : VarEnv M}
    {assign : BVExpr.Assignment} {nodes : BinTree ProgNode} {tmapBytes : List UInt8}
    {upto k : Nat} {n : NodeRec} {sr : SortRec}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes upto) (hk : k < upto)
    (hne : rd32Bs tmapBytes (4 * k) ≠ 0xFFFFFFFF)
    (hn : prob.nodes[k]? = some n) (hsr : prob.sorts[n.sortId.toNat]? = some sr)
    (hkind : sr.kind = .bv) :
    BvpEvalBv nodes assign (rd32Bs tmapBytes (4 * k)).toNat sr.a.toNat
      (evalBvNode prob M ρ sr.a.toNat k) := by
  obtain ⟨n', hn', sr', hsr', hcases⟩ := ht.2.2 k hk hne
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rcases hcases with ⟨_, hbv⟩ | ⟨hb, _⟩
  · exact hbv
  · rw [hkind] at hb; cases hb

theorem artTmapValid_bool {prob : SundanceProb} {M : Model (probToSig prob)} {ρ : VarEnv M}
    {assign : BVExpr.Assignment} {nodes : BinTree ProgNode} {tmapBytes : List UInt8}
    {upto k : Nat} {n : NodeRec} {sr : SortRec}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes upto) (hk : k < upto)
    (hne : rd32Bs tmapBytes (4 * k) ≠ 0xFFFFFFFF)
    (hn : prob.nodes[k]? = some n) (hsr : prob.sorts[n.sortId.toNat]? = some sr)
    (hkind : sr.kind = .bool) :
    BvpEvalBool nodes assign (rd32Bs tmapBytes (4 * k)).toNat
      (evalBoolNode (probToDag prob) M ρ (UInt32.ofNat k)) := by
  obtain ⟨n', hn', sr', hsr', hcases⟩ := ht.2.2 k hk hne
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rcases hcases with ⟨hbv, _⟩ | ⟨_, hb⟩
  · rw [hkind] at hbv; cases hbv
  · exact hb

theorem bvpNodeMatches_of_vmap_bv {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob)
    {progBytes vmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {nVars tid bvpNid slot : Nat} {n : NodeRec} {sr : SortRec}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hv : ArtVmapValid prob progBytes vmapBytes nVars)
    (hlt : tid < prob.nodes.size)
    (hn : prob.nodes[tid]? = some n) (hsr : prob.sorts[n.sortId.toNat]? = some sr)
    (hk : sr.kind = .bv) (hslot : slot < nVars)
    (hvmap : (rd32Bs vmapBytes (4 * slot)).toNat = tid)
    (hbvpLt : bvpNid < u32At progBytes 3)
    (hop : bvpNodeField progBytes bvpNid 0 = opVar)
    (hw : bvpNodeField progBytes bvpNid 1 = sr.a.toNat)
    (ha : bvpNodeField progBytes bvpNid 2 = slot)
    (M : Model (probToSig prob)) (ρ : VarEnv M) :
    BvpNodeMatches prob M ρ (mkArtAssign prob M ρ vmapBytes nVars) nodes tid bvpNid := by
  obtain ⟨hnvEq, _, hslotOk⟩ := hv
  obtain ⟨hbvIdx, _, vn, hvn, vsr, hvsr, hkw⟩ := hslotOk slot hslot
  rw [hvmap, hn, Option.some.injEq] at hvn; subst hvn
  rw [hsr, Option.some.injEq] at hvsr; subst hvsr
  have hvw : u32At progBytes (8 + 2 * slot + 1) = sr.a.toNat := by
    rcases hkw with ⟨_, h⟩ | ⟨hb, _⟩
    · exact h.symm
    · rw [hk] at hb; cases hb
  have hslot' : slot < u32At progBytes 2 := by omega
  have hbv := bvpEvalBv_var hp hbvpLt hop hw ha hslot' hbvIdx hvw
    (mkArtAssign prob M ρ vmapBytes nVars)
  refine bvpNodeMatches_bv hn hsr hk ?_
  rw [mkArtAssign_get M ρ hslot, hvmap] at hbv
  unfold evalProbPacked at hbv
  have hev := evalDagNode_bv_of_typed hwf htyp M ρ hlt hn hsr hk
  rw [hev] at hbv
  simpa only [BitVec.truncate_eq_setWidth, BitVec.setWidth_eq] using hbv

theorem bvpNodeMatches_of_vmap_bool {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes vmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {nVars tid bvpNid slot varNid : Nat} {n : NodeRec} {sr : SortRec}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hv : ArtVmapValid prob progBytes vmapBytes nVars)
    (hlt : tid < prob.nodes.size) (hlt32 : tid < 2 ^ 32)
    (hn : prob.nodes[tid]? = some n) (hsr : prob.sorts[n.sortId.toNat]? = some sr)
    (hk : sr.kind = .bool) (hslot : slot < nVars)
    (hvmap : (rd32Bs vmapBytes (4 * slot)).toNat = tid)
    (hglsLt : bvpNid < u32At progBytes 3)
    (hglsOp : bvpNodeField progBytes bvpNid 0 = opGetLsbD)
    (hglsW : bvpNodeField progBytes bvpNid 1 = 1)
    (hglsA : bvpNodeField progBytes bvpNid 2 = varNid)
    (hglsB : bvpNodeField progBytes bvpNid 3 = 0)
    (hvarLt : varNid < u32At progBytes 3)
    (hvarOp : bvpNodeField progBytes varNid 0 = opVar)
    (hvarW : bvpNodeField progBytes varNid 1 = 1)
    (hvarA : bvpNodeField progBytes varNid 2 = slot)
    (M : Model (probToSig prob)) (ρ : VarEnv M) :
    BvpNodeMatches prob M ρ (mkArtAssign prob M ρ vmapBytes nVars) nodes tid bvpNid := by
  obtain ⟨hnvEq, _, hslotOk⟩ := hv
  obtain ⟨hbvIdx, _, vn, hvn, vsr, hvsr, hkw⟩ := hslotOk slot hslot
  rw [hvmap, hn, Option.some.injEq] at hvn; subst hvn
  rw [hsr, Option.some.injEq] at hvsr; subst hvsr
  have hvw : u32At progBytes (8 + 2 * slot + 1) = 1 := by
    rcases hkw with ⟨hbv, _⟩ | ⟨_, h⟩
    · rw [hk] at hbv; cases hbv
    · exact h
  have hslot' : slot < u32At progBytes 2 := by omega
  have hbv1 := bvpEvalBv_var hp hvarLt hvarOp hvarW hvarA hslot' hbvIdx hvw
    (mkArtAssign prob M ρ vmapBytes nVars)
  rw [mkArtAssign_get M ρ hslot, hvmap] at hbv1
  unfold evalProbPacked at hbv1
  have hev := evalDagNode_bool_of_typed hwf htyp M ρ hlt hlt32 hn hsr hk
  rw [hev] at hbv1
  have hbv1' : BvpEvalBv nodes (mkArtAssign prob M ρ vmapBytes nVars) varNid 1
      (BitVec.ofBool (Classical.propDecidable
        (evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tid))).decide) := by
    simpa only [BitVec.truncate_eq_setWidth, BitVec.setWidth_eq] using hbv1
  have hbool := bvpEvalBool_getLsbD hp hglsLt hglsOp hglsW hglsA hglsB hbv1'
  refine bvpNodeMatches_bool hn hsr hk (bvpEvalBool_iff_congr hbool ?_)
  rw [BitVec.getLsbD_ofBool]
  simp only [decide_true, Bool.true_and]
  cases Classical.propDecidable (evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tid)) with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

theorem prob_child_lt_inline1 {prob : SundanceProb} (hwf : ProbDagWf prob) {tid : Nat}
    {n : NodeRec} (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (har : n.ar = .inline1) : n.a0.toNat < tid := by
  have hch := (hwf.1.2 tid hlt n hn).2.2 n.a0.toNat
  apply hch; simp [dagNodeChildIds, har]

theorem prob_child_lt_inline2 {prob : SundanceProb} (hwf : ProbDagWf prob) {tid : Nat}
    {n : NodeRec} (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (har : n.ar = .inline2) : n.a0.toNat < tid ∧ n.a1.toNat < tid := by
  have hch := (hwf.1.2 tid hlt n hn).2.2
  exact ⟨hch n.a0.toNat (by simp [dagNodeChildIds, har]),
         hch n.a1.toNat (by simp [dagNodeChildIds, har])⟩

theorem prob_child_lt_pooled {prob : SundanceProb} (hwf : ProbDagWf prob) {tid k : Nat}
    {n : NodeRec} {cid : TermId} (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (har : n.ar = .pooled) (hple : n.a0.toNat + n.a1.toNat ≤ prob.pool.size)
    (hk : k < n.a1.toNat) (hget : prob.pool[n.a0.toNat + k]? = some cid) :
    cid.toNat < tid := by
  have hch := (hwf.1.2 tid hlt n hn).2.2 cid.toNat
  apply hch
  simp only [dagNodeChildIds, har, List.mem_map]
  refine ⟨cid, ?_, rfl⟩
  have hltP : n.a0.toNat + k < prob.pool.size := by omega
  rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hget
  rw [Array.mem_toList_iff]
  have hsz : (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).size = n.a1.toNat := by
    simp [Array.size_extract]; omega
  dsimp only [probToDag]
  rw [Array.mem_iff_getElem]
  refine ⟨k, by rw [hsz]; exact hk, ?_⟩
  rw [Array.getElem_extract]; exact hget

/-! ## 2. `ArithBvConv` Integer Projection & Safe-Width Comparison Bridges -/

theorem decodeLimbsNat_lt_two_pow (lits : Array UInt64) :
    ∀ (off k : Nat), decodeLimbsNat lits off k < 2 ^ (64 * k)
  | _, 0 => by simp [decodeLimbsNat]
  | off, k + 1 => by
    unfold decodeLimbsNat
    have hlo : (lits.getD off 0).toNat < 2 ^ 64 := (lits.getD off 0).toBitVec.isLt
    have ih := decodeLimbsNat_lt_two_pow lits (off + 1) k
    have hpow : 2 ^ (64 * (k + 1)) = 2 ^ 64 * 2 ^ (64 * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    calc (lits.getD off 0).toNat + 2 ^ 64 * decodeLimbsNat lits (off + 1) k
        < 2 ^ 64 + 2 ^ 64 * decodeLimbsNat lits (off + 1) k := Nat.add_lt_add_right hlo _
      _ = 2 ^ 64 * (decodeLimbsNat lits (off + 1) k + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ 2 ^ 64 * 2 ^ (64 * k) := Nat.mul_le_mul_left _ ih

theorem bv_ofInt_neg_nat (w n : Nat) :
    BitVec.ofInt w (-(n : Int)) = -(BitVec.ofNat w n) := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]

theorem bv_ofInt_eq_extract_ubv {w xw : Nat} (_hle : w ≤ xw) (x : BitVec xw) :
    BitVec.ofInt w (x.toNat : Int) = BitVec.extractLsb' 0 w x := by
  rw [bv_ofInt_ubvToInt, BitVec.zeroExtend]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem bv_ofInt_eq_extract_sbv {w xw : Nat} (hle : w ≤ xw) (x : BitVec xw) :
    BitVec.ofInt w x.toInt = BitVec.extractLsb' 0 w x := by
  rw [bv_ofInt_sbvToInt]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hix : i < xw := by omega
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb']
  simp [hi, hix]

theorem bv_toInt_range {w : Nat} (hw : 0 < w) (x : BitVec w) :
    -(2 ^ (w - 1) : Int) ≤ x.toInt ∧ x.toInt < 2 ^ (w - 1) := by
  have hpow : 2 ^ w = 2 ^ (w - 1) * 2 := by
    conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.pow_succ]
  have hc1 : ((2 ^ (w - 1) : Nat) : Int) = (2 ^ (w - 1) : Int) := by simp
  have hc2 : ((2 ^ w : Nat) : Int) = (2 ^ w : Int) := by simp
  have hx := x.isLt
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

theorem bv_int_eq_iff {w : Nat} (hw : 0 < w) {a b : Int}
    (ha0 : -(2 ^ (w - 1) : Int) ≤ a) (ha1 : a < 2 ^ (w - 1))
    (hb0 : -(2 ^ (w - 1) : Int) ≤ b) (hb1 : b < 2 ^ (w - 1)) :
    (BitVec.ofInt w a = BitVec.ofInt w b) ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toInt h
    rwa [bv_ofInt_toInt_eq hw ha0 ha1, bv_ofInt_toInt_eq hw hb0 hb1] at this
  · intro h; subst h; rfl

theorem bv_int_slt_iff {w : Nat} (hw : 0 < w) {a b : Int}
    (ha0 : -(2 ^ (w - 1) : Int) ≤ a) (ha1 : a < 2 ^ (w - 1))
    (hb0 : -(2 ^ (w - 1) : Int) ≤ b) (hb1 : b < 2 ^ (w - 1)) :
    (BitVec.slt (BitVec.ofInt w a) (BitVec.ofInt w b) = true) ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, bv_ofInt_toInt_eq hw ha0 ha1, bv_ofInt_toInt_eq hw hb0 hb1]

theorem evalIntNodeArt_intPos {prob : SundanceProb} (_hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (har : n.ar = .literal) (hop : n.op = NodeOp.intPos.toUInt16) :
    n.a0.toNat + n.a1.toNat ≤ prob.lits.size ∧
    evalIntNodeArt prob M ρ tid = (decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat : Int) := by
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨hlitLe, hcases⟩ := hbody
  have hsrI : sr.kind = .int := by
    rcases hcases with ⟨_, hk⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hk
    · rw [hop] at h1; exact absurd h1 (by decide)
    · rw [hop] at h1; exact absurd h1 (by decide)
    · rw [hop] at h1; exact absurd h1 (by decide)
  refine ⟨hlitLe, ?_⟩
  unfold evalIntNodeArt
  have hσ := resolveSort_kind_int hsr hsrI
  conv => lhs; unfold evalDagNode
  simp [probToDag, hn, hop, NodeOp.ofUInt16?_toUInt16, hσ, har, hlitLe]

theorem evalIntNodeArt_intNeg {prob : SundanceProb} (_hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (har : n.ar = .literal) (hop : n.op = NodeOp.intNeg.toUInt16) :
    n.a0.toNat + n.a1.toNat ≤ prob.lits.size ∧
    evalIntNodeArt prob M ρ tid = -(decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat : Int) := by
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨hlitLe, hcases⟩ := hbody
  have ⟨hsrI, hpos⟩ : sr.kind = .int ∧ 0 < decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat := by
    rcases hcases with ⟨h1, _⟩ | ⟨_, hk, hp⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [hop] at h1; exact absurd h1 (by decide)
    · exact ⟨hk, hp⟩
    · rw [hop] at h1; exact absurd h1 (by decide)
    · rw [hop] at h1; exact absurd h1 (by decide)
  refine ⟨hlitLe, ?_⟩
  unfold evalIntNodeArt
  have hσ := resolveSort_kind_int hsr hsrI
  conv => lhs; unfold evalDagNode
  simp [probToDag, hn, hop, NodeOp.ofUInt16?_toUInt16, hσ, har, hlitLe, hpos]

theorem evalIntNodeArt_bvSize {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (har : n.ar = .inline1) (hop : n.op = NodeOp.bvSize.toUInt16) :
    n.a0.toNat < tid ∧
    ∃ c0 : NodeRec, prob.nodes[n.a0.toNat]? = some c0 ∧
    ∃ sk0 : SortRec, prob.sorts[c0.sortId.toNat]? = some sk0 ∧ sk0.kind = .bv ∧
      evalIntNodeArt prob M ρ tid = (sk0.a.toNat : Int) := by
  have hch := prob_child_lt_inline1 hwf hlt hn har
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0, hc0, sk0, hsk0, hmatch⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hmatch
  obtain ⟨hk0, hsrI⟩ := hmatch
  refine ⟨hch, c0, hc0, sk0, hsk0, hk0, ?_⟩
  have hev0 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc0 hsk0 hk0
  have hev : evalDagNode (probToDag prob) M ρ tid = some ⟨.int, (sk0.a.toNat : Int)⟩ := by
    have hσ := resolveSort_kind_int hsr hsrI
    rw [evalDagNode_inline1 (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
      hσ har hch]
    rw [hev0]; rfl
  unfold evalIntNodeArt; rw [hev]

theorem evalIntNodeArt_bvToInt {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (har : n.ar = .inline1)
    (hop : n.op = NodeOp.ubvToInt.toUInt16 ∨ n.op = NodeOp.sbvToInt.toUInt16) :
    n.a0.toNat < tid ∧
    ∃ c0 : NodeRec, prob.nodes[n.a0.toNat]? = some c0 ∧
    ∃ sk0 : SortRec, prob.sorts[c0.sortId.toNat]? = some sk0 ∧ sk0.kind = .bv ∧
      0 < sk0.a.toNat ∧
      evalIntNodeArt prob M ρ tid =
        if n.op = NodeOp.sbvToInt.toUInt16 then
          (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).toInt
        else
          ((evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).toNat : Int) := by
  have hch := prob_child_lt_inline1 hwf hlt hn har
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0, hc0, sk0, hsk0, hmatch⟩ := hbody
  rcases hop with hop | hop
  · rw [hop, NodeOp.ofUInt16?_toUInt16] at hmatch
    obtain ⟨hk0, hsrI⟩ := hmatch
    obtain ⟨hwPos, _⟩ := resolveSort_bv_of_dagWf hwf hsk0 hk0
    refine ⟨hch, c0, hc0, sk0, hsk0, hk0, hwPos, ?_⟩
    have hev0 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc0 hsk0 hk0
    have hev : evalDagNode (probToDag prob) M ρ tid =
        some ⟨.int, ((evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).toNat : Int)⟩ := by
      have hσ := resolveSort_kind_int hsr hsrI
      rw [evalDagNode_inline1 (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
        hσ har hch]
      rw [hev0]; rfl
    unfold evalIntNodeArt; rw [hev]
    simp [hop, show (NodeOp.ubvToInt.toUInt16 = NodeOp.sbvToInt.toUInt16) = False by decide]
  · rw [hop, NodeOp.ofUInt16?_toUInt16] at hmatch
    obtain ⟨hk0, hsrI⟩ := hmatch
    obtain ⟨hwPos, _⟩ := resolveSort_bv_of_dagWf hwf hsk0 hk0
    refine ⟨hch, c0, hc0, sk0, hsk0, hk0, hwPos, ?_⟩
    have hev0 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc0 hsk0 hk0
    have hev : evalDagNode (probToDag prob) M ρ tid =
        some ⟨.int, (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).toInt⟩ := by
      have hσ := resolveSort_kind_int hsr hsrI
      rw [evalDagNode_inline1 (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
        hσ har hch]
      rw [hev0]; rfl
    unfold evalIntNodeArt; rw [hev]
    simp [hop]

/-! ## 3. Backwards Continuation Bridge for Variadic Pooled Folds (`sc_bvp_check_fold`) -/

private theorem smtAndN_append (ps : List Prop) (q : Prop) :
    Core.smtAndN (ps ++ [q]) ↔ Core.smtAndN ps ∧ q := by
  induction ps with
  | nil => simp [Core.smtAndN]
  | cons p ps ih => simp [Core.smtAndN, ih, and_assoc]

private theorem smtOrN_append (ps : List Prop) (q : Prop) :
    Core.smtOrN (ps ++ [q]) ↔ Core.smtOrN ps ∨ q := by
  induction ps with
  | nil => simp [Core.smtOrN]
  | cons p ps ih => simp [Core.smtOrN, ih, or_assoc]

private theorem smtXor_assoc (a b c : Prop) :
    Core.smtXor (Core.smtXor a b) c ↔ Core.smtXor a (Core.smtXor b c) := by
  unfold Core.smtXor
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

private theorem smtXorN_append_cons (p : Prop) (ps : List Prop) (q : Prop) :
    Core.smtXorN ((p :: ps) ++ [q]) ↔ Core.smtXor (Core.smtXorN (p :: ps)) q := by
  induction ps generalizing p with
  | nil => simp [Core.smtXorN]
  | cons r rs ih =>
    simp only [List.cons_append, Core.smtXorN]
    exact ih (Core.smtXor p r)

private theorem bv_append_assoc {w1 w2 w3 : Nat} (a : BitVec w1) (b : BitVec w2) (c : BitVec w3) :
    (Nat.add_assoc w1 w2 w3) ▸ ((a ++ b) ++ c) = a ++ (b ++ c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hcast : ∀ (m n : Nat) (h : m = n) (v : BitVec m) (j : Nat),
      (h ▸ v).getLsbD j = v.getLsbD j := by rintro m _ rfl _ _; rfl
  rw [hcast _ _ (Nat.add_assoc w1 w2 w3) _ i,
    BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h1 : i < w3
  · simp [h1, show i < w2 + w3 by omega]
  · by_cases h2 : i < w2 + w3
    · simp [h1, h2, show i - w3 < w2 by omega]
    · simp [h1, h2, show ¬ (i - w3 < w2) by omega, show i - w3 - w2 = i - (w2 + w3) by omega]

/-- Left-to-right sum of BitVec widths of `prob.pool[off ..< off + k]`. -/
theorem poolBvWidthSum_succ_right (prob : SundanceProb) (off k : Nat) :
    poolBvWidthSum prob off (k + 1) =
      poolBvWidthSum prob off k +
        match prob.pool[off + k]? with
        | some cid =>
          match prob.nodes[cid.toNat]? with
          | some cn =>
            match prob.sorts[cn.sortId.toNat]? with
            | some sr => sr.a.toNat
            | none => 0
          | none => 0
        | none => 0 := by
  rw [poolBvWidthSum_append_one]
  congr 1

/-- Prefix Bool fold of `prob.pool[po ..< po + k]` for `and`/`or`/`xor`. -/
noncomputable def foldPrefixBool (prob : SundanceProb) (M : Model (probToSig prob)) (ρ : VarEnv M)
    (wantOp po : Nat) : Nat → Prop
  | 0 => wantOp = opGateAnd
  | 1 =>
    match prob.pool[po]? with
    | some cid => evalBoolNode (probToDag prob) M ρ cid
    | none => False
  | k + 2 =>
    let prev := foldPrefixBool prob M ρ wantOp po (k + 1)
    let cur := match prob.pool[po + (k + 1)]? with
      | some cid => evalBoolNode (probToDag prob) M ρ cid
      | none => False
    if wantOp = opGateAnd then prev ∧ cur
    else if wantOp = opGateOr then prev ∨ cur
    else Core.smtXor prev cur

/-- Prefix fixed-width BV fold of `prob.pool[po ..< po + k]`. -/
noncomputable def foldPrefixBv (prob : SundanceProb) (M : Model (probToSig prob)) (ρ : VarEnv M)
    (wantOp po w : Nat) : Nat → BitVec w
  | 0 => 0#w
  | 1 =>
    match prob.pool[po]? with
    | some cid => evalBvNode prob M ρ w cid.toNat
    | none => 0#w
  | k + 2 =>
    let prev := foldPrefixBv prob M ρ wantOp po w (k + 1)
    let cur := match prob.pool[po + (k + 1)]? with
      | some cid => evalBvNode prob M ρ w cid.toNat
      | none => 0#w
    if wantOp = opAnd then prev &&& cur
    else if wantOp = opOr then prev ||| cur
    else if wantOp = opXor then prev ^^^ cur
    else if wantOp = opAdd then prev + cur
    else prev * cur

/-- Prefix left-associated BV concatenation of `prob.pool[po ..< po + k]`. -/
noncomputable def foldPrefixConcat (prob : SundanceProb) (M : Model (probToSig prob)) (ρ : VarEnv M)
    (po : Nat) : (k : Nat) → BitVec (poolBvWidthSum prob po k)
  | 0 => 0#0
  | 1 =>
    match h0 : prob.pool[po]? with
    | some cid =>
      match h1 : prob.nodes[cid.toNat]? with
      | some cn =>
        match h2 : prob.sorts[cn.sortId.toNat]? with
        | some sr =>
          (show sr.a.toNat = poolBvWidthSum prob po 1 by
            simp [poolBvWidthSum, h0, h1, h2]) ▸ evalBvNode prob M ρ sr.a.toNat cid.toNat
        | none => 0#(poolBvWidthSum prob po 1)
      | none => 0#(poolBvWidthSum prob po 1)
    | none => 0#(poolBvWidthSum prob po 1)
  | k + 2 =>
    let prev := foldPrefixConcat prob M ρ po (k + 1)
    match h0 : prob.pool[po + (k + 1)]? with
    | some cid =>
      match h1 : prob.nodes[cid.toNat]? with
      | some cn =>
        match h2 : prob.sorts[cn.sortId.toNat]? with
        | some sr =>
          (show poolBvWidthSum prob po (k + 1) + sr.a.toNat = poolBvWidthSum prob po (k + 2) by
            rw [poolBvWidthSum_succ_right prob po (k + 1)]; simp [h0, h1, h2]) ▸
            (prev ++ evalBvNode prob M ρ sr.a.toNat cid.toNat)
        | none =>
          (show poolBvWidthSum prob po (k + 1) + 0 = poolBvWidthSum prob po (k + 2) by
            rw [poolBvWidthSum_succ_right prob po (k + 1)]; simp [h0, h1, h2]) ▸ (prev ++ 0#0)
      | none =>
        (show poolBvWidthSum prob po (k + 1) + 0 = poolBvWidthSum prob po (k + 2) by
          rw [poolBvWidthSum_succ_right prob po (k + 1)]; simp [h0, h1]) ▸ (prev ++ 0#0)
    | none =>
      (show poolBvWidthSum prob po (k + 1) + 0 = poolBvWidthSum prob po (k + 2) by
        rw [poolBvWidthSum_succ_right prob po (k + 1)]; simp [h0]) ▸ (prev ++ 0#0)

private theorem foldPrefixConcat_one {prob : SundanceProb} {M : Model (probToSig prob)}
    {ρ : VarEnv M} {po : Nat} {cid : TermId} {cn : NodeRec} {sr : SortRec}
    (h0 : prob.pool[po]? = some cid) (h1 : prob.nodes[cid.toNat]? = some cn)
    (h2 : prob.sorts[cn.sortId.toNat]? = some sr) :
    foldPrefixConcat prob M ρ po 1 =
      (show sr.a.toNat = poolBvWidthSum prob po 1 by
        simp [poolBvWidthSum, h0, h1, h2]) ▸ evalBvNode prob M ρ sr.a.toNat cid.toNat := by
  unfold foldPrefixConcat
  split
  · rename_i cid' heq0
    rw [h0, Option.some.injEq] at heq0; subst heq0
    split
    · rename_i cn' heq1
      rw [h1, Option.some.injEq] at heq1; subst heq1
      split
      · rename_i sr' heq2
        rw [h2, Option.some.injEq] at heq2; subst heq2; rfl
      · rename_i heq2; rw [h2] at heq2; cases heq2
    · rename_i heq1; rw [h1] at heq1; cases heq1
  · rename_i heq0; rw [h0] at heq0; cases heq0

private theorem foldPrefixConcat_succ {prob : SundanceProb} {M : Model (probToSig prob)}
    {ρ : VarEnv M} {po k : Nat} {cid : TermId} {cn : NodeRec} {sr : SortRec}
    (h0 : prob.pool[po + (k + 1)]? = some cid) (h1 : prob.nodes[cid.toNat]? = some cn)
    (h2 : prob.sorts[cn.sortId.toNat]? = some sr) :
    foldPrefixConcat prob M ρ po (k + 2) =
      (show poolBvWidthSum prob po (k + 1) + sr.a.toNat = poolBvWidthSum prob po (k + 2) by
        rw [poolBvWidthSum_succ_right prob po (k + 1)]; simp [h0, h1, h2]) ▸
        (foldPrefixConcat prob M ρ po (k + 1) ++ evalBvNode prob M ρ sr.a.toNat cid.toNat) := by
  conv => lhs; unfold foldPrefixConcat
  split
  · rename_i cid' heq0
    rw [h0, Option.some.injEq] at heq0; subst heq0
    split
    · rename_i cn' heq1
      rw [h1, Option.some.injEq] at heq1; subst heq1
      split
      · rename_i sr' heq2
        rw [h2, Option.some.injEq] at heq2; subst heq2; rfl
      · rename_i heq2; rw [h2] at heq2; cases heq2
    · rename_i heq1; rw [h1] at heq1; cases heq1
  · rename_i heq0; rw [h0] at heq0; cases heq0

/-- Backwards suffix invariant for `sc_bvp_check_fold`: knowing `cur` evaluates to the prefix fold
of length `k` (at width `curW`) implies `bvpNid` matches `tid`. -/
def BvpFoldSuffix (prob : SundanceProb) (M : Model (probToSig prob)) (ρ : VarEnv M)
    (assign : BVExpr.Assignment) (nodes : BinTree ProgNode)
    (tid bvpNid wantOp cur curW k : Nat) : Prop :=
  ∃ n : NodeRec, prob.nodes[tid]? = some n ∧
  ∃ sr : SortRec, prob.sorts[n.sortId.toNat]? = some sr ∧
    ((sr.kind = .bool ∧ curW = 1 ∧
      (BvpEvalBool nodes assign cur (foldPrefixBool prob M ρ wantOp n.a0.toNat k) →
        BvpNodeMatches prob M ρ assign nodes tid bvpNid)) ∨
     (sr.kind = .bv ∧ wantOp ≠ opAppend ∧ curW = sr.a.toNat ∧
      (BvpEvalBv nodes assign cur sr.a.toNat
        (foldPrefixBv prob M ρ wantOp n.a0.toNat sr.a.toNat k) →
        BvpNodeMatches prob M ρ assign nodes tid bvpNid)) ∨
     (sr.kind = .bv ∧ wantOp = opAppend ∧ curW = poolBvWidthSum prob n.a0.toNat k ∧
      (BvpEvalBv nodes assign cur (poolBvWidthSum prob n.a0.toNat k)
        (foldPrefixConcat prob M ρ n.a0.toNat k) →
        BvpNodeMatches prob M ρ assign nodes tid bvpNid)))

private theorem extract_toList_succ (a : Array UInt32) (off k : Nat)
    (hle : off + (k + 1) ≤ a.size) :
    (a.extract off (off + (k + 1))).toList =
      (a.extract off (off + k)).toList ++ [a[off + k]] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hsz : (a.extract off (off + k)).toList.length = k := by simp; omega
    by_cases hi : i < k
    · rw [List.getElem_append_left (by omega)]; simp
    · have heq : i = k := by simp at h1; omega
      subst heq
      rw [List.getElem_append_right (by omega)]; simp

private theorem eqRec_symm_eq {α : Nat → Type} {a b : Nat} (h : a = b) (x : α a) :
    (h.symm ▸ x : α b) = (h ▸ x : α b) := by
  subst h; rfl

private theorem bvpEvalBv_cast {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {nid w1 w2 : Nat} {v : BitVec w1} (heq : w1 = w2)
    (h : BvpEvalBv nodes assign nid w1 v) : BvpEvalBv nodes assign nid w2 (heq ▸ v) := by
  subst heq; exact h

private theorem sigma_bv_ext {w1 w2 : Nat} {v1 : BitVec w1} {v2 : BitVec w2}
    (hw : w1 = w2) (hv : hw ▸ v1 = v2) :
    (⟨w1, v1⟩ : Σ w, BitVec w) = ⟨w2, v2⟩ := by
  subst hw; exact congrArg (Sigma.mk _) hv

theorem bvpNodeMatches_pooled_zero {prob : SundanceProb} (_hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid wantOp bVal : Nat} {n : NodeRec}
    (hlt : tid < prob.nodes.size) (hlt32 : tid < 2 ^ 32)
    (hn : prob.nodes[tid]? = some n) (har : n.ar = .pooled) (hlen0 : n.a1.toNat = 0)
    (hopMatch : (wantOp = opGateAnd ∧ n.op = NodeOp.and.toUInt16 ∧ bVal = 1) ∨
      (wantOp = opGateOr ∧ n.op = NodeOp.or.toUInt16 ∧ bVal = 0) ∨
      (wantOp = opGateXor ∧ n.op = NodeOp.xor.toUInt16 ∧ bVal = 0))
    (hbvpLt : bvpNid < u32At progBytes 3)
    (hbvpOp : bvpNodeField progBytes bvpNid 0 = opBConst)
    (hbvpW : bvpNodeField progBytes bvpNid 1 = 1)
    (hbvpA : bvpNodeField progBytes bvpNid 2 = bVal)
    (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨hpLe, hpm⟩ := hbody
  have htid32 : (UInt32.ofNat tid).toNat = tid := by simp [Nat.mod_eq_of_lt hlt32]
  have hbc := bvpEvalBool_bconst hp hbvpLt hbvpOp hbvpW hbvpA assign
  have hex0 : (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList = [] := by
    rw [hlen0, Nat.add_zero]; simp
  rcases hopMatch with ⟨_, hop, rfl⟩ | ⟨_, hop, rfl⟩ | ⟨_, hop, rfl⟩
  · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
    have hσ := resolveSort_kind_bool hsr hpm.1
    have hev : evalDagNode (probToDag prob) M ρ tid = some ⟨.bool, Core.smtAndN []⟩ := by
      rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
        hσ har hpLe (by decide) (by decide)]
      have hpool : (probToDag prob).pool = prob.pool := rfl
      rw [hpool, hex0]; rfl
    refine bvpNodeMatches_bool hn hsr hpm.1 (bvpEvalBool_iff_congr (hbc.1 rfl) ?_)
    unfold evalBoolNode; rw [htid32, hev]; rfl
  · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
    have hσ := resolveSort_kind_bool hsr hpm.1
    have hev : evalDagNode (probToDag prob) M ρ tid = some ⟨.bool, Core.smtOrN []⟩ := by
      rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
        hσ har hpLe (by decide) (by decide)]
      have hpool : (probToDag prob).pool = prob.pool := rfl
      rw [hpool, hex0]; rfl
    refine bvpNodeMatches_bool hn hsr hpm.1 (bvpEvalBool_iff_congr (hbc.2 rfl) ?_)
    unfold evalBoolNode; rw [htid32, hev]; dsimp only; unfold Core.smtOrN; exact Iff.rfl
  · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
    have hσ := resolveSort_kind_bool hsr hpm.1
    have hev : evalDagNode (probToDag prob) M ρ tid = some ⟨.bool, Core.smtXorN []⟩ := by
      rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
        hσ har hpLe (by decide) (by decide)]
      have hpool : (probToDag prob).pool = prob.pool := rfl
      rw [hpool, hex0]; rfl
    refine bvpNodeMatches_bool hn hsr hpm.1 (bvpEvalBool_iff_congr (hbc.2 rfl) ?_)
    unfold evalBoolNode; rw [htid32, hev]; dsimp only; unfold Core.smtXorN; exact Iff.rfl

private theorem evalBvConcatList_append_single {sig : Sig} {M : Model sig}
    (xs : List (Option (Σ σ : SmtSort, M.Val σ))) {w1 w2 : Nat}
    {v1 : BitVec w1} {v2 : BitVec w2}
    (hx : evalBvConcatList? xs = some ⟨w1, v1⟩) :
    evalBvConcatList? (xs ++ [some ⟨.bv w2, v2⟩]) = some ⟨w1 + w2, v1 ++ v2⟩ := by
  induction xs generalizing w1 with
  | nil => simp [evalBvConcatList?] at hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases a with
      | none => simp [evalBvConcatList?] at hx
      | some p =>
        rcases p with ⟨σ, val⟩
        cases σ <;> simp [evalBvConcatList?] at hx
        rcases hx with ⟨rfl, hveq⟩
        have hv : val = v1 := eq_of_heq hveq
        subst hv
        simp [evalBvConcatList?, Bv.bvconcat]
    | cons b bs =>
      cases a with
      | none => simp [evalBvConcatList?] at hx
      | some p =>
        rcases p with ⟨σ, val⟩
        cases σ <;> simp [evalBvConcatList?] at hx
        rename_i wa
        cases hrec : evalBvConcatList? (b :: bs) with
        | none => rw [hrec] at hx; simp at hx
        | some pr =>
          rcases pr with ⟨wr, vr⟩
          rw [hrec] at hx; simp only [Option.bind_some, Option.some.injEq] at hx
          injection hx with hwEq hvHeq
          have ih' := ih hrec
          simp only [List.cons_append, evalBvConcatList?]
          rw [← List.cons_append, ih']
          subst hwEq
          have hv1 : v1 = val ++ vr := (eq_of_heq hvHeq).symm
          subst hv1
          exact congrArg some
            (sigma_bv_ext (Nat.add_assoc wa wr w2) (bv_append_assoc val vr v2)).symm

theorem bvpFoldSuffix_init {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    {tid bvpNid wantOp curW : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < prob.nodes.size) (hlt32 : tid < 2 ^ 32)
    (hn : prob.nodes[tid]? = some n) (har : n.ar = .pooled)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hlenPos : 0 < n.a1.toNat)
    (hcurW : curW = if sr.kind = .bv then sr.a.toNat else 1)
    (hopMatch :
      (wantOp = opGateAnd ∧ n.op = NodeOp.and.toUInt16) ∨
      (wantOp = opGateOr  ∧ n.op = NodeOp.or.toUInt16) ∨
      (wantOp = opGateXor ∧ n.op = NodeOp.xor.toUInt16) ∨
      (wantOp = opAnd     ∧ n.op = NodeOp.bvand.toUInt16) ∨
      (wantOp = opOr      ∧ n.op = NodeOp.bvor.toUInt16) ∨
      (wantOp = opXor     ∧ n.op = NodeOp.bvxor.toUInt16) ∨
      (wantOp = opAdd     ∧ n.op = NodeOp.bvadd.toUInt16) ∨
      (wantOp = opMul     ∧ n.op = NodeOp.bvmul.toUInt16) ∨
      (wantOp = opAppend  ∧ n.op = NodeOp.bvconcat.toUInt16))
    (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment)
    (nodes : BinTree ProgNode) :
    BvpFoldSuffix prob M ρ assign nodes tid bvpNid wantOp bvpNid curW n.a1.toNat := by
  obtain ⟨n', hn', sr', hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨hpLe, hpm⟩ := hbody
  have htid32 : (UInt32.ofNat tid).toNat = tid := by simp [Nat.mod_eq_of_lt hlt32]
  -- Helper: evaluate extracted pool prefix `0 ..< k` as Bool list
  have hbool_list : ∀ (hkind : sr.kind = .bool)
      (hall : ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
        ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .bool)
      (k : Nat) (hk : k ≤ n.a1.toNat),
      let ids := (prob.pool.extract n.a0.toNat (n.a0.toNat + k)).toList
      let vals := ids.map fun cid =>
        if _ : cid.toNat < tid then evalDagNode (probToDag prob) M ρ cid.toNat else none
      ∃ ps : List Prop, vals.mapM (castVal? .bool) = some ps ∧
        ps.length = k ∧
        (0 < k →
          (wantOp = opGateAnd → (Core.smtAndN ps ↔ foldPrefixBool prob M ρ wantOp n.a0.toNat k)) ∧
          (wantOp = opGateOr  → (Core.smtOrN ps  ↔ foldPrefixBool prob M ρ wantOp n.a0.toNat k)) ∧
          (wantOp = opGateXor →
            (Core.smtXorN ps ↔ foldPrefixBool prob M ρ wantOp n.a0.toNat k))) := by
    intro _ hall k
    induction k with
    | zero =>
      intro _
      refine ⟨[], by simp, rfl, fun h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨ps, hmap, hlen, hiff⟩ := ih (by omega)
      obtain ⟨pk, hpk, ck, hck, sk, hsk, hskB⟩ := hall m (by omega)
      have hpkLt : pk.toNat < tid := prob_child_lt_pooled hwf hlt hn har hpLe (by omega) hpk
      have hpkSz : pk.toNat < prob.nodes.size := by omega
      have hpk32 : pk.toNat < 2 ^ 32 := pk.toBitVec.isLt
      have hev := evalDagNode_bool_of_typed hwf htyp M ρ hpkSz hpk32 hck hsk hskB
      have hpkId : UInt32.ofNat pk.toNat = pk := UInt32.ofNat_toNat
      rw [hpkId] at hev
      have hidxP : n.a0.toNat + m < prob.pool.size := by omega
      have hex := extract_toList_succ prob.pool n.a0.toNat m (by omega)
      have hgetE : prob.pool[n.a0.toNat + m] = pk := by
        rw [Array.getElem?_eq_getElem hidxP, Option.some.injEq] at hpk; exact hpk
      rw [hgetE] at hex
      refine ⟨ps ++ [evalBoolNode (probToDag prob) M ρ pk], ?_, by simp [hlen], fun _ => ?_⟩
      · rw [hex, List.map_append, List.map_singleton, List.mapM_append, hmap]
        simp [hpkLt, hev, castVal?]
      · cases m with
        | zero =>
          have hps0 : ps = [] := List.eq_nil_of_length_eq_zero hlen
          subst hps0
          rw [Nat.add_zero] at hpk
          refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
          · simp [Core.smtAndN, foldPrefixBool, hpk]
          · simp [Core.smtOrN, foldPrefixBool, hpk]
          · simp [Core.smtXorN, foldPrefixBool, hpk]
        | succ m' =>
          obtain ⟨hA, hO, hX⟩ := hiff (Nat.succ_pos _)
          cases hps : ps with
          | nil => rw [hps] at hlen; cases hlen
          | cons p0 pr =>
            rw [← hps]
            refine ⟨fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
            · rw [smtAndN_append, hA hw]; simp [foldPrefixBool, hw, hpk]
            · rw [smtOrN_append, hO hw]
              simp [foldPrefixBool, hw, hpk, show (opGateOr = opGateAnd) = False by decide]
            · rw [hps, smtXorN_append_cons, ← hps, hX hw]
              simp [foldPrefixBool, hw, hpk, show (opGateXor = opGateAnd) = False by decide,
                show (opGateXor = opGateOr) = False by decide]
  -- Helper: evaluate extracted pool prefix `0 ..< k` as fixed-width BV list
  have hbv_list : ∀ (hkind : sr.kind = .bv)
      (hall : ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧ ck.sortId = n.sortId)
      (k : Nat) (hkPos : 0 < k) (hk : k ≤ n.a1.toNat),
      let ids := (prob.pool.extract n.a0.toNat (n.a0.toNat + k)).toList
      let vals := ids.map fun cid =>
        if _ : cid.toNat < tid then evalDagNode (probToDag prob) M ρ cid.toNat else none
      ∃ (x0 : BitVec sr.a.toNat) (xs : List (BitVec sr.a.toNat)),
        vals = some ⟨.bv sr.a.toNat, x0⟩ :: xs.map (fun v => some ⟨.bv sr.a.toNat, v⟩) ∧
        (wantOp = opAnd →
          xs.foldl Bv.bvand x0 = foldPrefixBv prob M ρ wantOp n.a0.toNat sr.a.toNat k) ∧
        (wantOp = opOr  →
          xs.foldl Bv.bvor  x0 = foldPrefixBv prob M ρ wantOp n.a0.toNat sr.a.toNat k) ∧
        (wantOp = opXor →
          xs.foldl Bv.bvxor x0 = foldPrefixBv prob M ρ wantOp n.a0.toNat sr.a.toNat k) ∧
        (wantOp = opAdd →
          xs.foldl Bv.bvadd x0 = foldPrefixBv prob M ρ wantOp n.a0.toNat sr.a.toNat k) ∧
        (wantOp = opMul →
          xs.foldl Bv.bvmul x0 = foldPrefixBv prob M ρ wantOp n.a0.toNat sr.a.toNat k) := by
    intro hkind hall k
    induction k with
    | zero => intro h; exact absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro _ hm
      cases m with
      | zero =>
        obtain ⟨p0, hp0, c0, hc0, hcs0⟩ := hall 0 (by omega)
        have hp0Lt : p0.toNat < tid := prob_child_lt_pooled hwf hlt hn har hpLe (by omega) hp0
        have hev0 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc0
          (by rw [hcs0]; exact hsr) hkind
        have hp0' : prob.pool[n.a0.toNat]? = some p0 := by simpa using hp0
        have hex : (prob.pool.extract n.a0.toNat (n.a0.toNat + 1)).toList = [p0] := by
          have h1 := extract_toList_succ prob.pool n.a0.toNat 0 (by omega)
          have hget0 : prob.pool[n.a0.toNat + 0] = p0 := by
            have hlt0 : n.a0.toNat + 0 < prob.pool.size := by omega
            rw [Array.getElem?_eq_getElem hlt0, Option.some.injEq] at hp0; exact hp0
          rw [hget0] at h1
          have hex0 : (prob.pool.extract n.a0.toNat (n.a0.toNat + 0)).toList = [] := by simp
          rw [hex0, List.nil_append] at h1; exact h1
        refine ⟨evalBvNode prob M ρ sr.a.toNat p0.toNat, [], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hex]; simp [hp0Lt, hev0]
        · intro _; simp [foldPrefixBv, hp0']
        · intro _; simp [foldPrefixBv, hp0']
        · intro _; simp [foldPrefixBv, hp0']
        · intro _; simp [foldPrefixBv, hp0']
        · intro _; simp [foldPrefixBv, hp0']
      | succ m' =>
        obtain ⟨x0, xs, hvals, hA, hO, hX, hAd, hMu⟩ := ih (Nat.succ_pos _) (by omega)
        obtain ⟨pk, hpk, ck, hck, hcsk⟩ := hall (m' + 1) (by omega)
        have hpkLt : pk.toNat < tid := prob_child_lt_pooled hwf hlt hn har hpLe (by omega) hpk
        have hev := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hck
          (by rw [hcsk]; exact hsr) hkind
        have hidxP : n.a0.toNat + (m' + 1) < prob.pool.size := by omega
        have hex := extract_toList_succ prob.pool n.a0.toNat (m' + 1) (by omega)
        have hgetE : prob.pool[n.a0.toNat + (m' + 1)] = pk := by
          rw [Array.getElem?_eq_getElem hidxP, Option.some.injEq] at hpk; exact hpk
        rw [hgetE] at hex
        refine ⟨x0, xs ++ [evalBvNode prob M ρ sr.a.toNat pk.toNat], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hex, List.map_append, List.map_singleton, hvals]
          simp [hpkLt, hev]
        · intro hw; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hA hw]
          simp [foldPrefixBv, hw, hpk, Bv.bvand]
        · intro hw; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hO hw]
          simp [foldPrefixBv, hw, hpk, Bv.bvor, show (opOr = opAnd) = False by decide]
        · intro hw; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hX hw]
          simp [foldPrefixBv, hw, hpk, Bv.bvxor, show (opXor = opAnd) = False by decide,
            show (opXor = opOr) = False by decide]
        · intro hw; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hAd hw]
          simp [foldPrefixBv, hw, hpk, Bv.bvadd, show (opAdd = opAnd) = False by decide,
            show (opAdd = opOr) = False by decide, show (opAdd = opXor) = False by decide]
        · intro hw; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hMu hw]
          simp [foldPrefixBv, hw, hpk, Bv.bvmul, show (opMul = opAnd) = False by decide,
            show (opMul = opOr) = False by decide, show (opMul = opXor) = False by decide,
            show (opMul = opAdd) = False by decide]
  have hcast_mapM : ∀ (w : Nat) (xs : List (BitVec w)),
      (xs.map (fun v => some (⟨.bv w, v⟩ : Σ σ, M.Val σ))).mapM (castVal? (.bv w)) = some xs := by
    intro w xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [castVal?, ih]
  refine ⟨n, hn, sr, hsr, ?_⟩
  rcases hopMatch with ⟨rfl, hop⟩ | ⟨rfl, hop⟩ | ⟨rfl, hop⟩ | ⟨rfl, hop⟩ | ⟨rfl, hop⟩ |
      ⟨rfl, hop⟩ | ⟨rfl, hop⟩ | ⟨rfl, hop⟩ | ⟨rfl, hop⟩
  · -- GATE_AND
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
    obtain ⟨hsrB, hall⟩ := hpm
    have hcw1 : curW = 1 := by rw [hcurW, hsrB]; rfl
    left; refine ⟨hsrB, hcw1, fun hfb => bvpNodeMatches_bool hn hsr hsrB ?_⟩
    obtain ⟨ps, hmap, _, hiff⟩ := hbool_list hsrB hall n.a1.toNat (Nat.le_refl _)
    have hσ := resolveSort_kind_bool hsr hsrB
    have hev : evalDagNode (probToDag prob) M ρ tid = some ⟨.bool, Core.smtAndN ps⟩ := by
      rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
        hσ har hpLe (by decide) (by decide)]
      have hpool : (probToDag prob).pool = prob.pool := rfl
      rw [hpool]; dsimp only [evalPooledOp]; rw [hmap]; rfl
    refine bvpEvalBool_iff_congr hfb ?_
    unfold evalBoolNode; rw [htid32, hev]
    exact (hiff hlenPos).1 rfl |>.symm
  · -- GATE_OR
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
    obtain ⟨hsrB, hall⟩ := hpm
    have hcw1 : curW = 1 := by rw [hcurW, hsrB]; rfl
    left; refine ⟨hsrB, hcw1, fun hfb => bvpNodeMatches_bool hn hsr hsrB ?_⟩
    obtain ⟨ps, hmap, _, hiff⟩ := hbool_list hsrB hall n.a1.toNat (Nat.le_refl _)
    have hσ := resolveSort_kind_bool hsr hsrB
    have hev : evalDagNode (probToDag prob) M ρ tid = some ⟨.bool, Core.smtOrN ps⟩ := by
      rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
        hσ har hpLe (by decide) (by decide)]
      have hpool : (probToDag prob).pool = prob.pool := rfl
      rw [hpool]; dsimp only [evalPooledOp]; rw [hmap]; rfl
    refine bvpEvalBool_iff_congr hfb ?_
    unfold evalBoolNode; rw [htid32, hev]
    exact (hiff hlenPos).2.1 rfl |>.symm
  · -- GATE_XOR
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
    obtain ⟨hsrB, hall⟩ := hpm
    have hcw1 : curW = 1 := by rw [hcurW, hsrB]; rfl
    left; refine ⟨hsrB, hcw1, fun hfb => bvpNodeMatches_bool hn hsr hsrB ?_⟩
    obtain ⟨ps, hmap, _, hiff⟩ := hbool_list hsrB hall n.a1.toNat (Nat.le_refl _)
    have hσ := resolveSort_kind_bool hsr hsrB
    have hev : evalDagNode (probToDag prob) M ρ tid = some ⟨.bool, Core.smtXorN ps⟩ := by
      rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
        hσ har hpLe (by decide) (by decide)]
      have hpool : (probToDag prob).pool = prob.pool := rfl
      rw [hpool]; dsimp only [evalPooledOp]; rw [hmap]; rfl
    refine bvpEvalBool_iff_congr hfb ?_
    unfold evalBoolNode; rw [htid32, hev]
    exact (hiff hlenPos).2.2 rfl |>.symm
  · -- BV_AND
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
    obtain ⟨_, hsrBv, hall⟩ := hpm
    have hcw : curW = sr.a.toNat := by rw [hcurW, hsrBv]; rfl
    right; left; refine ⟨hsrBv, by decide, hcw, fun hfb => bvpNodeMatches_bv hn hsr hsrBv ?_⟩
    obtain ⟨x0, xs, hvals, hfold, _⟩ := hbv_list hsrBv hall n.a1.toNat hlenPos (Nat.le_refl _)
    obtain ⟨_, hσ⟩ := resolveSort_bv_of_dagWf hwf hsr hsrBv
    have hev : evalDagNode (probToDag prob) M ρ tid =
        some ⟨.bv sr.a.toNat, xs.foldl Bv.bvand x0⟩ := by
      rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
        hσ har hpLe (by decide) (by decide)]
      have hpool : (probToDag prob).pool = prob.pool := rfl
      rw [hpool, hvals]; simp [evalPooledOp, hcast_mapM]
    have heq : evalBvNode prob M ρ sr.a.toNat tid = xs.foldl Bv.bvand x0 := by
      unfold evalBvNode; rw [hev]; simp
    rw [heq, hfold rfl]; exact hfb
  · -- BV_OR
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
    obtain ⟨_, hsrBv, hall⟩ := hpm
    have hcw : curW = sr.a.toNat := by rw [hcurW, hsrBv]; rfl
    right; left; refine ⟨hsrBv, by decide, hcw, fun hfb => bvpNodeMatches_bv hn hsr hsrBv ?_⟩
    obtain ⟨x0, xs, hvals, _, hfold, _⟩ := hbv_list hsrBv hall n.a1.toNat hlenPos (Nat.le_refl _)
    obtain ⟨_, hσ⟩ := resolveSort_bv_of_dagWf hwf hsr hsrBv
    have hev : evalDagNode (probToDag prob) M ρ tid =
        some ⟨.bv sr.a.toNat, xs.foldl Bv.bvor x0⟩ := by
      rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
        hσ har hpLe (by decide) (by decide)]
      have hpool : (probToDag prob).pool = prob.pool := rfl
      rw [hpool, hvals]; simp [evalPooledOp, hcast_mapM]
    have heq : evalBvNode prob M ρ sr.a.toNat tid = xs.foldl Bv.bvor x0 := by
      unfold evalBvNode; rw [hev]; simp
    rw [heq, hfold rfl]; exact hfb
  · -- BV_XOR
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
    obtain ⟨_, hsrBv, hall⟩ := hpm
    have hcw : curW = sr.a.toNat := by rw [hcurW, hsrBv]; rfl
    right; left; refine ⟨hsrBv, by decide, hcw, fun hfb => bvpNodeMatches_bv hn hsr hsrBv ?_⟩
    obtain ⟨x0, xs, hvals, _, _, hfold, _⟩ := hbv_list hsrBv hall n.a1.toNat hlenPos (Nat.le_refl _)
    obtain ⟨_, hσ⟩ := resolveSort_bv_of_dagWf hwf hsr hsrBv
    have hev : evalDagNode (probToDag prob) M ρ tid =
        some ⟨.bv sr.a.toNat, xs.foldl Bv.bvxor x0⟩ := by
      rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
        hσ har hpLe (by decide) (by decide)]
      have hpool : (probToDag prob).pool = prob.pool := rfl
      rw [hpool, hvals]; simp [evalPooledOp, hcast_mapM]
    have heq : evalBvNode prob M ρ sr.a.toNat tid = xs.foldl Bv.bvxor x0 := by
      unfold evalBvNode; rw [hev]; simp
    rw [heq, hfold rfl]; exact hfb
  · -- BV_ADD
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
    obtain ⟨_, hsrBv, hall⟩ := hpm
    have hcw : curW = sr.a.toNat := by rw [hcurW, hsrBv]; rfl
    right; left; refine ⟨hsrBv, by decide, hcw, fun hfb => bvpNodeMatches_bv hn hsr hsrBv ?_⟩
    obtain ⟨x0, xs, hvals, _, _, _, hfold, _⟩ :=
      hbv_list hsrBv hall n.a1.toNat hlenPos (Nat.le_refl _)
    obtain ⟨_, hσ⟩ := resolveSort_bv_of_dagWf hwf hsr hsrBv
    have hev : evalDagNode (probToDag prob) M ρ tid =
        some ⟨.bv sr.a.toNat, xs.foldl Bv.bvadd x0⟩ := by
      rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
        hσ har hpLe (by decide) (by decide)]
      have hpool : (probToDag prob).pool = prob.pool := rfl
      rw [hpool, hvals]; simp [evalPooledOp, hcast_mapM]
    have heq : evalBvNode prob M ρ sr.a.toNat tid = xs.foldl Bv.bvadd x0 := by
      unfold evalBvNode; rw [hev]; simp
    rw [heq, hfold rfl]; exact hfb
  · -- BV_MUL
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
    obtain ⟨_, hsrBv, hall⟩ := hpm
    have hcw : curW = sr.a.toNat := by rw [hcurW, hsrBv]; rfl
    right; left; refine ⟨hsrBv, by decide, hcw, fun hfb => bvpNodeMatches_bv hn hsr hsrBv ?_⟩
    obtain ⟨x0, xs, hvals, _, _, _, _, hfold⟩ :=
      hbv_list hsrBv hall n.a1.toNat hlenPos (Nat.le_refl _)
    obtain ⟨_, hσ⟩ := resolveSort_bv_of_dagWf hwf hsr hsrBv
    have hev : evalDagNode (probToDag prob) M ρ tid =
        some ⟨.bv sr.a.toNat, xs.foldl Bv.bvmul x0⟩ := by
      rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
        hσ har hpLe (by decide) (by decide)]
      have hpool : (probToDag prob).pool = prob.pool := rfl
      rw [hpool, hvals]; simp [evalPooledOp, hcast_mapM]
    have heq : evalBvNode prob M ρ sr.a.toNat tid = xs.foldl Bv.bvmul x0 := by
      unfold evalBvNode; rw [hev]; simp
    rw [heq, hfold rfl]; exact hfb
  · -- BV_CONCAT (`opAppend`)
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
    obtain ⟨hge2, hsrBv, hall, hsumEq⟩ := hpm
    have hcw : curW = poolBvWidthSum prob n.a0.toNat n.a1.toNat := by
      rw [hcurW, hsrBv, hsumEq]; rfl
    right; right; refine ⟨hsrBv, rfl, hcw, fun hfb => bvpNodeMatches_bv hn hsr hsrBv ?_⟩
    have hconcat : ∀ (k : Nat) (hkPos : 0 < k) (hk : k ≤ n.a1.toNat),
        let ids := (prob.pool.extract n.a0.toNat (n.a0.toNat + k)).toList
        let vals := ids.map fun cid =>
          if _ : cid.toNat < tid then evalDagNode (probToDag prob) M ρ cid.toNat else none
        evalBvConcatList? vals =
          some ⟨poolBvWidthSum prob n.a0.toNat k, foldPrefixConcat prob M ρ n.a0.toNat k⟩ := by
      intro k
      induction k with
      | zero => intro h; exact absurd h (Nat.not_lt_zero _)
      | succ m ih =>
        intro _ hm
        cases m with
        | zero =>
          obtain ⟨p0, hp0, c0, hc0, sk0, hsk0, hsk0Bv⟩ := hall 0 (by omega)
          have hp0Lt : p0.toNat < tid := prob_child_lt_pooled hwf hlt hn har hpLe (by omega) hp0
          have hev0 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc0 hsk0 hsk0Bv
          have hp0' : prob.pool[n.a0.toNat]? = some p0 := by simpa using hp0
          have hex : (prob.pool.extract n.a0.toNat (n.a0.toNat + 1)).toList = [p0] := by
            have h1 := extract_toList_succ prob.pool n.a0.toNat 0 (by omega)
            have hget0 : prob.pool[n.a0.toNat + 0] = p0 := by
              have hlt0 : n.a0.toNat + 0 < prob.pool.size := by omega
              rw [Array.getElem?_eq_getElem hlt0, Option.some.injEq] at hp0; exact hp0
            rw [hget0] at h1
            have hex0 : (prob.pool.extract n.a0.toNat (n.a0.toNat + 0)).toList = [] := by simp
            rw [hex0, List.nil_append] at h1; exact h1
          dsimp only; rw [hex]
          simp only [List.map_cons, List.map_nil, hp0Lt, ↓reduceDIte, hev0, evalBvConcatList?,
            Option.some.injEq]
          have hw1 : sk0.a.toNat = poolBvWidthSum prob n.a0.toNat 1 := by
            simp [poolBvWidthSum, hp0', hc0, hsk0]
          refine sigma_bv_ext hw1 ?_
          exact (foldPrefixConcat_one hp0' hc0 hsk0).symm
        | succ m' =>
          have ih' := ih (Nat.succ_pos _) (by omega)
          obtain ⟨pk, hpk, ck, hck, sk, hsk, hskBv⟩ := hall (m' + 1) (by omega)
          have hpkLt : pk.toNat < tid := prob_child_lt_pooled hwf hlt hn har hpLe (by omega) hpk
          have hev := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hck hsk hskBv
          have hidxP : n.a0.toNat + (m' + 1) < prob.pool.size := by omega
          have hex := extract_toList_succ prob.pool n.a0.toNat (m' + 1) (by omega)
          have hgetE : prob.pool[n.a0.toNat + (m' + 1)] = pk := by
            rw [Array.getElem?_eq_getElem hidxP, Option.some.injEq] at hpk; exact hpk
          rw [hgetE] at hex
          dsimp only; rw [hex, List.map_append, List.map_singleton]
          have hlast : (if _ : pk.toNat < tid then evalDagNode (probToDag prob) M ρ pk.toNat
              else none) = some ⟨.bv sk.a.toNat, evalBvNode prob M ρ sk.a.toNat pk.toNat⟩ := by
            simp only [hpkLt, ↓reduceDIte, hev]
          rw [hlast, evalBvConcatList_append_single _ ih']
          simp only [Option.some.injEq]
          have hws : poolBvWidthSum prob n.a0.toNat (m' + 1) + sk.a.toNat =
              poolBvWidthSum prob n.a0.toNat (m' + 2) := by
            rw [poolBvWidthSum_succ_right prob n.a0.toNat (m' + 1)]; simp [hpk, hck, hsk]
          refine sigma_bv_ext hws ?_
          exact (foldPrefixConcat_succ hpk hck hsk).symm
    have hcFull := hconcat n.a1.toNat hlenPos (Nat.le_refl _)
    obtain ⟨_, hσ⟩ := resolveSort_bv_of_dagWf hwf hsr hsrBv
    have hlenVals : ((prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map
        fun cid => if _ : cid.toNat < tid then evalDagNode (probToDag prob) M ρ cid.toNat
          else none).length =
        n.a1.toNat := by simp; omega
    have hev : evalDagNode (probToDag prob) M ρ tid =
        some ⟨.bv (poolBvWidthSum prob n.a0.toNat n.a1.toNat),
              foldPrefixConcat prob M ρ n.a0.toNat n.a1.toNat⟩ := by
      rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
        hσ har hpLe (by decide) (by decide)]
      have hpool : (probToDag prob).pool = prob.pool := rfl
      rw [hpool]; dsimp only [evalPooledOp]
      rw [hlenVals]; simp only [hge2, ↓reduceIte]; rw [hcFull]; rfl
    have heq : evalBvNode prob M ρ sr.a.toNat tid =
        hsumEq ▸ foldPrefixConcat prob M ρ n.a0.toNat n.a1.toNat := by
      unfold evalBvNode; rw [hev]; simp [hsumEq]
    rw [heq]
    exact bvpEvalBv_cast hsumEq hfb

theorem bvpFoldSuffix_step {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    {progBytes tmapBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid wantOp cur nextCur curW nextCurW k : Nat} {n : NodeRec} {ck : TermId}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n) (har : n.ar = .pooled)
    (hkPos : 0 < k) (hkLt : k < n.a1.toNat)
    (hck : prob.pool[n.a0.toNat + k]? = some ck)
    (hbkNe : rd32Bs tmapBytes (4 * ck.toNat) ≠ 0xFFFFFFFF)
    (hcurLt : cur < u32At progBytes 3)
    (hcurOp : bvpNodeField progBytes cur 0 = wantOp)
    (hcurW : bvpNodeField progBytes cur 1 = curW)
    (hcurA : bvpNodeField progBytes cur 2 = nextCur)
    (hcurB : bvpNodeField progBytes cur 3 = (rd32Bs tmapBytes (4 * ck.toNat)).toNat)
    (hnextW : wantOp = opAppend →
      ∃ cn : NodeRec, prob.nodes[ck.toNat]? = some cn ∧
      ∃ csk : SortRec, prob.sorts[cn.sortId.toNat]? = some csk ∧
        csk.a.toNat < curW ∧ nextCurW = curW - csk.a.toNat)
    (hnextWOther : wantOp ≠ opAppend → nextCurW = curW)
    (hopMatch :
      (wantOp = opGateAnd ∧ n.op = NodeOp.and.toUInt16) ∨
      (wantOp = opGateOr  ∧ n.op = NodeOp.or.toUInt16) ∨
      (wantOp = opGateXor ∧ n.op = NodeOp.xor.toUInt16) ∨
      (wantOp = opAnd     ∧ n.op = NodeOp.bvand.toUInt16) ∨
      (wantOp = opOr      ∧ n.op = NodeOp.bvor.toUInt16) ∨
      (wantOp = opXor     ∧ n.op = NodeOp.bvxor.toUInt16) ∨
      (wantOp = opAdd     ∧ n.op = NodeOp.bvadd.toUInt16) ∨
      (wantOp = opMul     ∧ n.op = NodeOp.bvmul.toUInt16) ∨
      (wantOp = opAppend  ∧ n.op = NodeOp.bvconcat.toUInt16))
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid)
    (hsuf : BvpFoldSuffix prob M ρ assign nodes tid bvpNid wantOp cur curW (k + 1)) :
    BvpFoldSuffix prob M ρ assign nodes tid bvpNid wantOp nextCur nextCurW k := by
  obtain ⟨n1, hn1, sr, hsr, hsufCases⟩ := hsuf
  rw [hn, Option.some.injEq] at hn1; subst hn1
  obtain ⟨n2, hn2, sr2, hsr2, hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn2; subst hn2
  rw [hsr, Option.some.injEq] at hsr2; subst hsr2
  rw [har] at hbody
  obtain ⟨hpLe, hpm⟩ := hbody
  have hckLt : ck.toNat < tid := prob_child_lt_pooled hwf hlt hn har hpLe hkLt hck
  have hkPred : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ := hkPred
  refine ⟨n, hn, sr, hsr, ?_⟩
  rcases hsufCases with ⟨hsrB, hcw1, hcont⟩ | ⟨hsrBv, hneApp, hcwEq, hcont⟩ |
      ⟨hsrBv, rfl, hcwEq, hcont⟩
  · -- Bool case
    have hneApp : wantOp ≠ opAppend := by
      rcases hopMatch with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ |
        ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩
      · decide
      · decide
      · decide
      all_goals
        rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
        rw [hsrB] at hpm; simp at hpm
    left; refine ⟨hsrB, by rw [hnextWOther hneApp, hcw1], fun hnext => hcont ?_⟩
    have hckBool : BvpEvalBool nodes assign (rd32Bs tmapBytes (4 * ck.toNat)).toNat
        (evalBoolNode (probToDag prob) M ρ ck) := by
      rcases hopMatch with ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ |
        ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩
      · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
        obtain ⟨_, hall⟩ := hpm
        obtain ⟨pk, hpk, cn, hcn, sk, hsk, hskB⟩ := hall (m + 1) hkLt
        rw [hck, Option.some.injEq] at hpk; subst hpk
        have := artTmapValid_bool ht hckLt hbkNe hcn hsk hskB
        rwa [UInt32.ofNat_toNat] at this
      · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
        obtain ⟨_, hall⟩ := hpm
        obtain ⟨pk, hpk, cn, hcn, sk, hsk, hskB⟩ := hall (m + 1) hkLt
        rw [hck, Option.some.injEq] at hpk; subst hpk
        have := artTmapValid_bool ht hckLt hbkNe hcn hsk hskB
        rwa [UInt32.ofNat_toNat] at this
      · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
        obtain ⟨_, hall⟩ := hpm
        obtain ⟨pk, hpk, cn, hcn, sk, hsk, hskB⟩ := hall (m + 1) hkLt
        rw [hck, Option.some.injEq] at hpk; subst hpk
        have := artTmapValid_bool ht hckLt hbkNe hcn hsk hskB
        rwa [UInt32.ofNat_toNat] at this
      all_goals
        rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
        rw [hsrB] at hpm; simp at hpm
    have hgate := bvpEvalBool_gate hp hcurLt hcurOp (by omega) hcurA hcurB hnext hckBool
    rcases hopMatch with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ |
      ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩
    · simpa [foldPrefixBool, hck] using hgate.1 rfl
    · simpa [foldPrefixBool, hck, show (opGateOr = opGateAnd) = False by decide] using hgate.2.1 rfl
    · simpa [foldPrefixBool, hck, show (opGateXor = opGateAnd) = False by decide,
        show (opGateXor = opGateOr) = False by decide] using hgate.2.2.1 rfl
    all_goals
      rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
      rw [hsrB] at hpm; simp at hpm
  · -- Fixed-width BV case
    right; left; refine ⟨hsrBv, hneApp, by rw [hnextWOther hneApp, hcwEq], fun hnext => hcont ?_⟩
    have hckBv : BvpEvalBv nodes assign (rd32Bs tmapBytes (4 * ck.toNat)).toNat sr.a.toNat
        (evalBvNode prob M ρ sr.a.toNat ck.toNat) := by
      rcases hopMatch with ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ |
        ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨rfl, _⟩
      · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm; rw [hsrBv] at hpm; simp at hpm
      · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm; rw [hsrBv] at hpm; simp at hpm
      · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm; rw [hsrBv] at hpm; simp at hpm
      · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
        obtain ⟨_, _, hall⟩ := hpm
        obtain ⟨pk, hpk, cn, hcn, hcs⟩ := hall (m + 1) hkLt
        rw [hck, Option.some.injEq] at hpk; subst hpk
        exact artTmapValid_bv ht hckLt hbkNe hcn (by rw [hcs]; exact hsr) hsrBv
      · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
        obtain ⟨_, _, hall⟩ := hpm
        obtain ⟨pk, hpk, cn, hcn, hcs⟩ := hall (m + 1) hkLt
        rw [hck, Option.some.injEq] at hpk; subst hpk
        exact artTmapValid_bv ht hckLt hbkNe hcn (by rw [hcs]; exact hsr) hsrBv
      · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
        obtain ⟨_, _, hall⟩ := hpm
        obtain ⟨pk, hpk, cn, hcn, hcs⟩ := hall (m + 1) hkLt
        rw [hck, Option.some.injEq] at hpk; subst hpk
        exact artTmapValid_bv ht hckLt hbkNe hcn (by rw [hcs]; exact hsr) hsrBv
      · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
        obtain ⟨_, _, hall⟩ := hpm
        obtain ⟨pk, hpk, cn, hcn, hcs⟩ := hall (m + 1) hkLt
        rw [hck, Option.some.injEq] at hpk; subst hpk
        exact artTmapValid_bv ht hckLt hbkNe hcn (by rw [hcs]; exact hsr) hsrBv
      · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
        obtain ⟨_, _, hall⟩ := hpm
        obtain ⟨pk, hpk, cn, hcn, hcs⟩ := hall (m + 1) hkLt
        rw [hck, Option.some.injEq] at hpk; subst hpk
        exact artTmapValid_bv ht hckLt hbkNe hcn (by rw [hcs]; exact hsr) hsrBv
      · exact absurd rfl hneApp
    have hbin := bvpEvalBv_bin hp hcurLt hcurOp (by rw [hcurW, hcwEq]) hcurA hcurB hnext hckBv
    rcases hopMatch with ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm; rw [hsrBv] at hpm; simp at hpm
    · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm; rw [hsrBv] at hpm; simp at hpm
    · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm; rw [hsrBv] at hpm; simp at hpm
    · simpa [foldPrefixBv, hck] using hbin.1 rfl
    · simpa [foldPrefixBv, hck, show (opOr = opAnd) = False by decide] using hbin.2.1 rfl
    · simpa [foldPrefixBv, hck, show (opXor = opAnd) = False by decide,
        show (opXor = opOr) = False by decide] using hbin.2.2.1 rfl
    · simpa [foldPrefixBv, hck, show (opAdd = opAnd) = False by decide,
        show (opAdd = opOr) = False by decide, show (opAdd = opXor) = False by decide] using
        hbin.2.2.2.1 rfl
    · simpa [foldPrefixBv, hck, show (opMul = opAnd) = False by decide,
        show (opMul = opOr) = False by decide, show (opMul = opXor) = False by decide,
        show (opMul = opAdd) = False by decide] using hbin.2.2.2.2.1 rfl
    · exact absurd rfl hneApp
  · -- BV_CONCAT (`opAppend`)
    obtain ⟨cn, hcn, csk, hcsk, hcskLt, hnwEq⟩ := hnextW rfl
    have hsumStep : poolBvWidthSum prob n.a0.toNat (m + 2) =
        poolBvWidthSum prob n.a0.toNat (m + 1) + csk.a.toNat := by
      rw [poolBvWidthSum_succ_right prob n.a0.toNat (m + 1)]; simp only [hck, hcn, hcsk]
    have hcwEq' : curW = poolBvWidthSum prob n.a0.toNat (m + 2) := hcwEq
    have hnwPool : nextCurW = poolBvWidthSum prob n.a0.toNat (m + 1) := by omega
    right; right; refine ⟨hsrBv, rfl, hnwPool, fun hnext => hcont ?_⟩
    have hcskBv : csk.kind = .bv := by
      rcases hopMatch with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hop⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
        obtain ⟨_, _, hall, _⟩ := hpm
        obtain ⟨pk, hpk, cn', hcn', sk', hsk', hskBv⟩ := hall (m + 1) hkLt
        rw [hck, Option.some.injEq] at hpk; subst hpk
        rw [hcn, Option.some.injEq] at hcn'; subst hcn'
        rw [hcsk, Option.some.injEq] at hsk'; subst hsk'
        exact hskBv
    have hckBv := artTmapValid_bv ht hckLt hbkNe hcn hcsk hcskBv
    have happ := bvpEvalBv_append hp hcurLt hcurOp (by rw [hcurW, hcwEq]) hcurA hcurB
      hsumStep hnext hckBv
    rw [foldPrefixConcat_succ hck hcn hcsk]
    rwa [eqRec_symm_eq (α := BitVec) hsumStep.symm] at happ

theorem bvpFoldSuffix_finish {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    {tmapBytes : List UInt8} {nodes : BinTree ProgNode}
    {tid bvpNid wantOp curW : Nat} {n : NodeRec} {c0 : TermId}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n) (har : n.ar = .pooled)
    (hlenPos : 0 < n.a1.toNat) (hc0 : prob.pool[n.a0.toNat]? = some c0)
    (hb0Ne : rd32Bs tmapBytes (4 * c0.toNat) ≠ 0xFFFFFFFF)
    (hopMatch :
      (wantOp = opGateAnd ∧ n.op = NodeOp.and.toUInt16) ∨
      (wantOp = opGateOr  ∧ n.op = NodeOp.or.toUInt16) ∨
      (wantOp = opGateXor ∧ n.op = NodeOp.xor.toUInt16) ∨
      (wantOp = opAnd     ∧ n.op = NodeOp.bvand.toUInt16) ∨
      (wantOp = opOr      ∧ n.op = NodeOp.bvor.toUInt16) ∨
      (wantOp = opXor     ∧ n.op = NodeOp.bvxor.toUInt16) ∨
      (wantOp = opAdd     ∧ n.op = NodeOp.bvadd.toUInt16) ∨
      (wantOp = opMul     ∧ n.op = NodeOp.bvmul.toUInt16) ∨
      (wantOp = opAppend  ∧ n.op = NodeOp.bvconcat.toUInt16))
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid)
    (hsuf : BvpFoldSuffix prob M ρ assign nodes tid bvpNid wantOp
      (rd32Bs tmapBytes (4 * c0.toNat)).toNat curW 1) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨n1, hn1, sr, hsr, hsufCases⟩ := hsuf
  rw [hn, Option.some.injEq] at hn1; subst hn1
  obtain ⟨n2, hn2, sr2, hsr2, hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn2; subst hn2
  rw [hsr, Option.some.injEq] at hsr2; subst hsr2
  rw [har] at hbody
  obtain ⟨hpLe, hpm⟩ := hbody
  have hc0Lt : c0.toNat < tid :=
    prob_child_lt_pooled hwf hlt hn har hpLe hlenPos (by simpa using hc0)
  rcases hsufCases with ⟨hsrB, _, hcont⟩ | ⟨hsrBv, hneApp, _, hcont⟩ | ⟨hsrBv, rfl, _, hcont⟩
  · refine hcont ?_
    simp only [foldPrefixBool, hc0]
    rcases hopMatch with ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ |
      ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩
    · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
      obtain ⟨_, hall⟩ := hpm
      obtain ⟨pk, hpk, cn, hcn, sk, hsk, hskB⟩ := hall 0 hlenPos
      simp only [Nat.add_zero, hc0, Option.some.injEq] at hpk; subst hpk
      have := artTmapValid_bool ht hc0Lt hb0Ne hcn hsk hskB
      rwa [UInt32.ofNat_toNat] at this
    · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
      obtain ⟨_, hall⟩ := hpm
      obtain ⟨pk, hpk, cn, hcn, sk, hsk, hskB⟩ := hall 0 hlenPos
      simp only [Nat.add_zero, hc0, Option.some.injEq] at hpk; subst hpk
      have := artTmapValid_bool ht hc0Lt hb0Ne hcn hsk hskB
      rwa [UInt32.ofNat_toNat] at this
    · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
      obtain ⟨_, hall⟩ := hpm
      obtain ⟨pk, hpk, cn, hcn, sk, hsk, hskB⟩ := hall 0 hlenPos
      simp only [Nat.add_zero, hc0, Option.some.injEq] at hpk; subst hpk
      have := artTmapValid_bool ht hc0Lt hb0Ne hcn hsk hskB
      rwa [UInt32.ofNat_toNat] at this
    all_goals
      rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
      rw [hsrB] at hpm; simp at hpm
  · refine hcont ?_
    simp only [foldPrefixBv, hc0]
    rcases hopMatch with ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ |
      ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ | ⟨rfl, _⟩
    · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm; rw [hsrBv] at hpm; simp at hpm
    · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm; rw [hsrBv] at hpm; simp at hpm
    · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm; rw [hsrBv] at hpm; simp at hpm
    · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
      obtain ⟨_, _, hall⟩ := hpm
      obtain ⟨pk, hpk, cn, hcn, hcs⟩ := hall 0 hlenPos
      simp only [Nat.add_zero, hc0, Option.some.injEq] at hpk; subst hpk
      exact artTmapValid_bv ht hc0Lt hb0Ne hcn (by rw [hcs]; exact hsr) hsrBv
    · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
      obtain ⟨_, _, hall⟩ := hpm
      obtain ⟨pk, hpk, cn, hcn, hcs⟩ := hall 0 hlenPos
      simp only [Nat.add_zero, hc0, Option.some.injEq] at hpk; subst hpk
      exact artTmapValid_bv ht hc0Lt hb0Ne hcn (by rw [hcs]; exact hsr) hsrBv
    · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
      obtain ⟨_, _, hall⟩ := hpm
      obtain ⟨pk, hpk, cn, hcn, hcs⟩ := hall 0 hlenPos
      simp only [Nat.add_zero, hc0, Option.some.injEq] at hpk; subst hpk
      exact artTmapValid_bv ht hc0Lt hb0Ne hcn (by rw [hcs]; exact hsr) hsrBv
    · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
      obtain ⟨_, _, hall⟩ := hpm
      obtain ⟨pk, hpk, cn, hcn, hcs⟩ := hall 0 hlenPos
      simp only [Nat.add_zero, hc0, Option.some.injEq] at hpk; subst hpk
      exact artTmapValid_bv ht hc0Lt hb0Ne hcn (by rw [hcs]; exact hsr) hsrBv
    · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
      obtain ⟨_, _, hall⟩ := hpm
      obtain ⟨pk, hpk, cn, hcn, hcs⟩ := hall 0 hlenPos
      simp only [Nat.add_zero, hc0, Option.some.injEq] at hpk; subst hpk
      exact artTmapValid_bv ht hc0Lt hb0Ne hcn (by rw [hcs]; exact hsr) hsrBv
    · exact absurd rfl hneApp
  · refine hcont ?_
    rcases hopMatch with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hop⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
      obtain ⟨_, _, hall, _⟩ := hpm
      obtain ⟨pk, hpk, cn, hcn, sk, hsk, hskBv⟩ := hall 0 hlenPos
      simp only [Nat.add_zero, hc0, Option.some.injEq] at hpk; subst hpk
      have hbv0 := artTmapValid_bv ht hc0Lt hb0Ne hcn hsk hskBv
      rw [foldPrefixConcat_one hc0 hcn hsk]
      exact bvpEvalBv_cast (by simp [poolBvWidthSum, hc0, hcn, hsk]) hbv0

/-! ## 4. Signed Division/Remainder/Modulo 4-Way Sign-Case Bridges -/

theorem bv_smtSDiv_eq_4way {w : Nat} (x y : BitVec w) :
    BitVec.smtSDiv x y =
      if !x.msb && !y.msb then BitVec.smtUDiv x y
      else if x.msb && !y.msb then -(BitVec.smtUDiv (-x) y)
      else if !x.msb && y.msb then -(BitVec.smtUDiv x (-y))
      else BitVec.smtUDiv (-x) (-y) := by
  unfold BitVec.smtSDiv
  cases hx : x.msb <;> cases hy : y.msb <;> simp

theorem bv_srem_eq_4way {w : Nat} (x y : BitVec w) :
    BitVec.srem x y =
      if !x.msb && !y.msb then x % y
      else if x.msb && !y.msb then -((-x) % y)
      else if !x.msb && y.msb then x % (-y)
      else -((-x) % (-y)) := by
  unfold BitVec.srem
  cases hx : x.msb <;> cases hy : y.msb <;> simp

theorem bv_smod_eq_4way {w : Nat} (x y : BitVec w) :
    BitVec.smod x y =
      if !x.msb && !y.msb then x % y
      else if x.msb && !y.msb then
        let u := (-x) % y
        if u = 0#w then u else y - u
      else if !x.msb && y.msb then
        let u := x % (-y)
        if u = 0#w then u else u + y
      else -((-x) % (-y)) := by
  unfold BitVec.smod
  cases hx : x.msb <;> cases hy : y.msb <;> simp [BitVec.sub_eq_add_neg]

/-! ## 5. Operator Unfolding Bridges (`evalBvNode` / `evalBoolNode`) -/

theorem evalBvNode_bvLit {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (har : n.ar = .literal) (hop : n.op = NodeOp.bvLit.toUInt16) :
    n.a0.toNat + n.a1.toNat ≤ prob.lits.size ∧
    evalBvNode prob M ρ sr.a.toNat tid =
      BitVec.ofNat sr.a.toNat (decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat) := by
  obtain ⟨n', hn', sr', hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨hlitLe, _⟩ := hbody
  obtain ⟨_, hσ⟩ := resolveSort_bv_of_dagWf hwf hsr hk
  refine ⟨hlitLe, ?_⟩
  have hev : evalDagNode (probToDag prob) M ρ tid =
      some ⟨.bv sr.a.toNat,
            BitVec.ofNat sr.a.toNat (decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat)⟩ := by
    conv => lhs; unfold evalDagNode
    simp [probToDag, hn, hop, NodeOp.ofUInt16?_toUInt16, hσ, har, hlitLe]
  unfold evalBvNode; rw [hev]; simp

theorem evalBvNode_inline1 {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (har : n.ar = .inline1) :
    n.a0.toNat < tid ∧
    ∃ c0 : NodeRec, prob.nodes[n.a0.toNat]? = some c0 ∧
      ((n.op = NodeOp.purify.toUInt16 →
          c0.sortId = n.sortId ∧
          evalBvNode prob M ρ sr.a.toNat tid = evalBvNode prob M ρ sr.a.toNat n.a0.toNat) ∧
       (n.op = NodeOp.bvnot.toUInt16 →
          c0.sortId = n.sortId ∧
          evalBvNode prob M ρ sr.a.toNat tid = ~~~(evalBvNode prob M ρ sr.a.toNat n.a0.toNat)) ∧
       (n.op = NodeOp.bvneg.toUInt16 →
          c0.sortId = n.sortId ∧
          evalBvNode prob M ρ sr.a.toNat tid = -(evalBvNode prob M ρ sr.a.toNat n.a0.toNat))) := by
  have hch := prob_child_lt_inline1 hwf hlt hn har
  obtain ⟨n', hn', sr', hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨c0, hc0, sk0, hsk0, hmatch⟩ := hbody
  obtain ⟨_, hσ⟩ := resolveSort_bv_of_dagWf hwf hsr hk
  refine ⟨hch, c0, hc0, ?_, ?_, ?_⟩
  · intro hop; rw [hop, NodeOp.ofUInt16?_toUInt16] at hmatch
    have hev0 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc0 (by rw [hmatch]; exact hsr) hk
    have hev : evalDagNode (probToDag prob) M ρ tid =
        some ⟨.bv sr.a.toNat, evalBvNode prob M ρ sr.a.toNat n.a0.toNat⟩ := by
      rw [evalDagNode_inline1 (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
        hσ har hch, hev0]; rfl
    exact ⟨hmatch, by conv => lhs; unfold evalBvNode; rw [hev]; simp only [↓reduceDIte]⟩
  · intro hop; rw [hop, NodeOp.ofUInt16?_toUInt16] at hmatch
    have hev0 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc0
      (by rw [hmatch.2]; exact hsr) hk
    have hev : evalDagNode (probToDag prob) M ρ tid =
        some ⟨.bv sr.a.toNat, ~~~(evalBvNode prob M ρ sr.a.toNat n.a0.toNat)⟩ := by
      rw [evalDagNode_inline1 (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
        hσ har hch, hev0]; rfl
    exact ⟨hmatch.2, by conv => lhs; unfold evalBvNode; rw [hev]; simp only [↓reduceDIte]⟩
  · intro hop; rw [hop, NodeOp.ofUInt16?_toUInt16] at hmatch
    have hev0 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc0
      (by rw [hmatch.2]; exact hsr) hk
    have hev : evalDagNode (probToDag prob) M ρ tid =
        some ⟨.bv sr.a.toNat, -(evalBvNode prob M ρ sr.a.toNat n.a0.toNat)⟩ := by
      rw [evalDagNode_inline1 (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
        hσ har hch, hev0]; rfl
    exact ⟨hmatch.2, by conv => lhs; unfold evalBvNode; rw [hev]; simp only [↓reduceDIte]⟩

theorem evalBvNode_bin_same {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec} {sr : SortRec}
    {op : NodeOp}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (har : n.ar = .inline2) (hop : n.op = op.toUInt16)
    (hnotIdx : isIndexedInline2Op op = false)
    (hbin : ∃ c0 c1 : NodeRec,
      prob.nodes[n.a0.toNat]? = some c0 ∧ prob.nodes[n.a1.toNat]? = some c1 ∧
      c0.sortId = n.sortId ∧ c1.sortId = n.sortId) :
    n.a0.toNat < tid ∧ n.a1.toNat < tid ∧
    evalDagNode (probToDag prob) M ρ tid =
      evalBinaryOp M op
        ⟨.bv sr.a.toNat, evalBvNode prob M ρ sr.a.toNat n.a0.toNat⟩
        ⟨.bv sr.a.toNat, evalBvNode prob M ρ sr.a.toNat n.a1.toNat⟩ := by
  obtain ⟨h0, h1⟩ := prob_child_lt_inline2 hwf hlt hn har
  obtain ⟨c0, c1, hc0, hc1, hs0, hs1⟩ := hbin
  obtain ⟨_, hσ⟩ := resolveSort_bv_of_dagWf hwf hsr hk
  have hev0 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc0 (by rw [hs0]; exact hsr) hk
  have hev1 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc1 (by rw [hs1]; exact hsr) hk
  refine ⟨h0, h1, ?_⟩
  rw [evalDagNode_inline2 (probToDag prob) M ρ hn (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
    hσ har h0 h1 hnotIdx, hev0, hev1]

theorem evalBvNode_bvconcat2 {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (har : n.ar = .inline2) (hop : n.op = NodeOp.bvconcat.toUInt16) :
    n.a0.toNat < tid ∧ n.a1.toNat < tid ∧
    ∃ c0 c1 : NodeRec, prob.nodes[n.a0.toNat]? = some c0 ∧ prob.nodes[n.a1.toNat]? = some c1 ∧
    ∃ sk0 sk1 : SortRec, prob.sorts[c0.sortId.toNat]? = some sk0 ∧
      prob.sorts[c1.sortId.toNat]? = some sk1 ∧ sk0.kind = .bv ∧ sk1.kind = .bv ∧
      ∃ hsum : sr.a.toNat = sk0.a.toNat + sk1.a.toNat,
        evalBvNode prob M ρ sr.a.toNat tid =
          hsum ▸ (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat ++
                  evalBvNode prob M ρ sk1.a.toNat n.a1.toNat) := by
  obtain ⟨h0, h1⟩ := prob_child_lt_inline2 hwf hlt hn har
  obtain ⟨n', hn', sr', hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hmatch⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hmatch
  obtain ⟨hk0, hk1, _, hsum⟩ := hmatch
  obtain ⟨_, hσ⟩ := resolveSort_bv_of_dagWf hwf hsr hk
  have hev0 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc0 hsk0 hk0
  have hev1 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc1 hsk1 hk1
  refine ⟨h0, h1, c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hk0, hk1, hsum, ?_⟩
  have hev : evalDagNode (probToDag prob) M ρ tid =
      some ⟨.bv (sk0.a.toNat + sk1.a.toNat),
            evalBvNode prob M ρ sk0.a.toNat n.a0.toNat ++
            evalBvNode prob M ρ sk1.a.toNat n.a1.toNat⟩ := by
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
      hσ har h0 h1 (by decide), hev0, hev1]; rfl
  unfold evalBvNode; rw [hev]; simp [hsum]
  exact eqRec_symm_eq (α := BitVec) hsum.symm _

theorem evalBvNode_bvcomp {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (har : n.ar = .inline2) (hop : n.op = NodeOp.bvcomp.toUInt16) :
    n.a0.toNat < tid ∧ n.a1.toNat < tid ∧ sr.a.toNat = 1 ∧
    ∃ c0 c1 : NodeRec, prob.nodes[n.a0.toNat]? = some c0 ∧ prob.nodes[n.a1.toNat]? = some c1 ∧
    ∃ sk0 : SortRec, prob.sorts[c0.sortId.toNat]? = some sk0 ∧ sk0.kind = .bv ∧
      c0.sortId = c1.sortId ∧
      evalBvNode prob M ρ 1 tid =
        BitVec.ofBool (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat ==
                       evalBvNode prob M ρ sk0.a.toNat n.a1.toNat) := by
  obtain ⟨h0, h1⟩ := prob_child_lt_inline2 hwf hlt hn har
  obtain ⟨n', hn', sr', hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hmatch⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hmatch
  obtain ⟨hk0, hcs, _, hw1⟩ := hmatch
  obtain ⟨_, hσ⟩ := resolveSort_bv_of_dagWf hwf hsr hk
  have hev0 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc0 hsk0 hk0
  have hev1 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc1 (by rw [← hcs]; exact hsk0) hk0
  refine ⟨h0, h1, hw1, c0, c1, hc0, hc1, sk0, hsk0, hk0, hcs, ?_⟩
  have hev : evalDagNode (probToDag prob) M ρ tid =
      some ⟨.bv 1, BitVec.ofBool (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat ==
                                   evalBvNode prob M ρ sk0.a.toNat n.a1.toNat)⟩ := by
    have h1' := evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 .bvcomp) hσ har h0 h1 rfl
    rw [h1', hev0, hev1]
    dsimp only [evalBinaryOp]
    simp only [↓reduceDIte]; rfl
  conv => lhs; unfold evalBvNode; rw [hev]; simp only [↓reduceDIte]

theorem evalBvNode_bvextract {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (har : n.ar = .pooled) (hop : n.op = NodeOp.bvextract.toUInt16) :
    n.a1.toNat = 3 ∧ n.a0.toNat + 3 ≤ prob.pool.size ∧
    ∃ p0 p1 p2 : TermId,
      prob.pool[n.a0.toNat]? = some p0 ∧
      prob.pool[n.a0.toNat + 1]? = some p1 ∧
      prob.pool[n.a0.toNat + 2]? = some p2 ∧
    ∃ hi lo : Nat, dagNatLitAt? (probToDag prob) p0.toNat = some hi ∧
      dagNatLitAt? (probToDag prob) p1.toNat = some lo ∧
    ∃ c2 : NodeRec, prob.nodes[p2.toNat]? = some c2 ∧ p2.toNat < tid ∧
    ∃ sk2 : SortRec, prob.sorts[c2.sortId.toNat]? = some sk2 ∧ sk2.kind = .bv ∧
      lo ≤ hi ∧ hi < sk2.a.toNat ∧ sr.a.toNat = hi - lo + 1 ∧
      evalBvNode prob M ρ sr.a.toNat tid =
        BitVec.extractLsb' lo sr.a.toNat (evalBvNode prob M ρ sk2.a.toNat p2.toNat) := by
  obtain ⟨n', hn', sr', hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨hpLe, hpm⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
  obtain ⟨ha3, _, p0, p1, p2, hp0, hp1, hp2, hi, lo, hhi, hlo, c2, hc2, sk2, hsk2, hk2,
    hle, hhiLt, hwEq⟩ := hpm
  have hp0Lt := prob_child_lt_pooled (k := 0) hwf hlt hn har hpLe (by omega) (by simpa using hp0)
  have hp1Lt := prob_child_lt_pooled (k := 1) hwf hlt hn har hpLe (by omega) hp1
  have hp2Lt := prob_child_lt_pooled (k := 2) hwf hlt hn har hpLe (by omega) hp2
  obtain ⟨_, hσ⟩ := resolveSort_bv_of_dagWf hwf hsr hk
  obtain ⟨_, σ0, v0, _, _, hev0⟩ := evalDagNode_of_probTyped hwf htyp M ρ p0.toNat (by omega)
  obtain ⟨_, σ1, v1, _, _, hev1⟩ := evalDagNode_of_probTyped hwf htyp M ρ p1.toNat (by omega)
  have hev2 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc2 hsk2 hk2
  have hex3 : (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList = [p0, p1, p2] := by
    rw [ha3]
    have h0' : prob.pool[n.a0.toNat + 0] = p0 := by
      rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hp0; exact hp0
    have h1' : prob.pool[n.a0.toNat + 1] = p1 := by
      rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hp1; exact hp1
    have h2' : prob.pool[n.a0.toNat + 2] = p2 := by
      rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hp2; exact hp2
    have e3 := extract_toList_succ prob.pool n.a0.toNat 2 (by omega)
    have e2 := extract_toList_succ prob.pool n.a0.toNat 1 (by omega)
    have e1 := extract_toList_succ prob.pool n.a0.toNat 0 (by omega)
    have e0 : (prob.pool.extract n.a0.toNat (n.a0.toNat + 0)).toList = [] := by simp
    rw [e3, e2, e1, e0, h0', h1', h2']; rfl
  refine ⟨ha3, by omega, p0, p1, p2, hp0, hp1, hp2, hi, lo, hhi, hlo, c2, hc2, hp2Lt,
    sk2, hsk2, hk2, hle, hhiLt, hwEq, ?_⟩
  have hev : evalDagNode (probToDag prob) M ρ tid =
      some ⟨.bv (hi - lo + 1),
            BitVec.extractLsb hi lo (evalBvNode prob M ρ sk2.a.toNat p2.toNat)⟩ := by
    rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
      hσ har hpLe (by decide) (by decide)]
    have hpool : (probToDag prob).pool = prob.pool := rfl
    rw [hpool, hex3]
    simp only [List.map_cons, List.map_nil, hp0Lt, hp1Lt, hp2Lt, ↓reduceDIte, hev0, hev1, hev2]
    dsimp only [evalPooledOp]
    rw [hhi, hlo]
    simp only [Option.bind_eq_bind, Option.bind_some, hle, hhiLt, hwEq, decide_true,
      beq_self_eq_true, Bool.and_self, ↓reduceIte, Bv.bvextract]
  conv => lhs; unfold evalBvNode; rw [hev]; simp only [hwEq, ↓reduceDIte]
  rw [BitVec.extractLsb]
  generalize sr.a.toNat = w at hwEq ⊢; subst hwEq; rfl

theorem evalBvNode_indexed {prob : SundanceProb} (hwf : ProbDagWf prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec} {sr : SortRec}
    {op : NodeOp}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (har : n.ar = .inline2) (hop : n.op = op.toUInt16)
    (hidx : isIndexedInline2Op op = true) :
    n.a0.toNat < tid ∧ n.a1.toNat < tid ∧
    evalDagNode (probToDag prob) M ρ tid =
      match evalDagNode (probToDag prob) M ρ n.a1.toNat with
      | some v1 => evalIndexedInline2Op (probToDag prob) M op (.bv sr.a.toNat) n.a0.toNat v1
      | none => none := by
  obtain ⟨h0, h1⟩ := prob_child_lt_inline2 hwf hlt hn har
  obtain ⟨_, hσ⟩ := resolveSort_bv_of_dagWf hwf hsr hk
  refine ⟨h0, h1, ?_⟩
  have h := evalDagNode_inline2_indexed (probToDag prob) M ρ hn
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 op) hσ har h0 h1 hidx
  rw [h]; cases evalDagNode (probToDag prob) M ρ n.a1.toNat <;> rfl

theorem evalBvNode_ite {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (har : n.ar = .pooled) (hop : n.op = NodeOp.ite.toUInt16) :
    n.a1.toNat = 3 ∧ n.a0.toNat + 3 ≤ prob.pool.size ∧
    ∃ p0 p1 p2 : TermId,
      prob.pool[n.a0.toNat]? = some p0 ∧
      prob.pool[n.a0.toNat + 1]? = some p1 ∧
      prob.pool[n.a0.toNat + 2]? = some p2 ∧
      p0.toNat < tid ∧ p1.toNat < tid ∧ p2.toNat < tid ∧
    ∃ c0 c1 c2 : NodeRec, prob.nodes[p0.toNat]? = some c0 ∧
      prob.nodes[p1.toNat]? = some c1 ∧ prob.nodes[p2.toNat]? = some c2 ∧
    ∃ sk0 : SortRec, prob.sorts[c0.sortId.toNat]? = some sk0 ∧ sk0.kind = .bool ∧
      c1.sortId = n.sortId ∧ c2.sortId = n.sortId ∧
      evalBvNode prob M ρ sr.a.toNat tid =
        Core.smtIte (evalBoolNode (probToDag prob) M ρ p0)
          (evalBvNode prob M ρ sr.a.toNat p1.toNat)
          (evalBvNode prob M ρ sr.a.toNat p2.toNat) := by
  obtain ⟨n', hn', sr', hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨hpLe, hpm⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
  obtain ⟨ha3, p0, p1, p2, hp0, hp1, hp2, c0, c1, c2, hc0, hc1, hc2,
    sk0, hsk0, hk0, hs1, hs2⟩ := hpm
  have hp0Lt := prob_child_lt_pooled (k := 0) hwf hlt hn har hpLe (by omega) (by simpa using hp0)
  have hp1Lt := prob_child_lt_pooled (k := 1) hwf hlt hn har hpLe (by omega) hp1
  have hp2Lt := prob_child_lt_pooled (k := 2) hwf hlt hn har hpLe (by omega) hp2
  obtain ⟨_, hσ⟩ := resolveSort_bv_of_dagWf hwf hsr hk
  have hev0 := evalDagNode_bool_of_typed hwf htyp M ρ (by omega) (UInt32.toNat_lt p0) hc0 hsk0 hk0
  rw [UInt32.ofNat_toNat] at hev0
  have hev1 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc1 (by rw [hs1]; exact hsr) hk
  have hev2 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc2 (by rw [hs2]; exact hsr) hk
  have hex3 : (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList = [p0, p1, p2] := by
    rw [ha3]
    have h0' : prob.pool[n.a0.toNat + 0] = p0 := by
      rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hp0; exact hp0
    have h1' : prob.pool[n.a0.toNat + 1] = p1 := by
      rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hp1; exact hp1
    have h2' : prob.pool[n.a0.toNat + 2] = p2 := by
      rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hp2; exact hp2
    have e3 := extract_toList_succ prob.pool n.a0.toNat 2 (by omega)
    have e2 := extract_toList_succ prob.pool n.a0.toNat 1 (by omega)
    have e1 := extract_toList_succ prob.pool n.a0.toNat 0 (by omega)
    have e0 : (prob.pool.extract n.a0.toNat (n.a0.toNat + 0)).toList = [] := by simp
    rw [e3, e2, e1, e0, h0', h1', h2']; rfl
  refine ⟨ha3, by omega, p0, p1, p2, hp0, hp1, hp2, hp0Lt, hp1Lt, hp2Lt,
    c0, c1, c2, hc0, hc1, hc2, sk0, hsk0, hk0, hs1, hs2, ?_⟩
  have hev : evalDagNode (probToDag prob) M ρ tid =
      some ⟨.bv sr.a.toNat,
            Core.smtIte (evalBoolNode (probToDag prob) M ρ p0)
              (evalBvNode prob M ρ sr.a.toNat p1.toNat)
              (evalBvNode prob M ρ sr.a.toNat p2.toNat)⟩ := by
    rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
      hσ har hpLe (by decide) (by decide)]
    have hpool : (probToDag prob).pool = prob.pool := rfl
    rw [hpool, hex3]
    simp only [List.map_cons, List.map_nil, hp0Lt, hp1Lt, hp2Lt, ↓reduceDIte, hev0, hev1, hev2,
      evalPooledOp]
  conv => lhs; unfold evalBvNode; rw [hev]; simp only [↓reduceDIte]

theorem evalBoolNode_boolTrue_iff {prob : SundanceProb}
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : TermId} {n : NodeRec} {sr : SortRec}
    (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.boolTrue.toUInt16) (har : n.ar = .inline0)
    (ha0 : n.a0 = 0) (ha1 : n.a1 = 0)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hbool : sr.kind = .bool) :
    evalBoolNode (probToDag prob) M ρ tid ↔ True := by
  have hσ := resolveSort_kind_bool hsr hbool
  have hev : evalDagNode (probToDag prob) M ρ tid.toNat = some ⟨.bool, Core.smtTrue⟩ := by
    conv => lhs; unfold evalDagNode
    simp [probToDag, hn, hop, NodeOp.ofUInt16?_toUInt16, hσ, har, ha0, ha1]
  unfold evalBoolNode; rw [hev]; rfl

theorem evalBoolNode_purify_iff {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : TermId} {n : NodeRec} {sr : SortRec}
    (hlt : tid.toNat < prob.nodes.size) (hn : prob.nodes[tid.toNat]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline1) (hop : n.op = NodeOp.purify.toUInt16) :
    n.a0.toNat < tid.toNat ∧
    ∃ c0 : NodeRec, prob.nodes[n.a0.toNat]? = some c0 ∧ c0.sortId = n.sortId ∧
      (evalBoolNode (probToDag prob) M ρ tid ↔ evalBoolNode (probToDag prob) M ρ n.a0) := by
  have hch := prob_child_lt_inline1 hwf hlt hn har
  obtain ⟨n', hn', sr', hsr', hbody⟩ := htyp.2 tid.toNat hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨c0, hc0, _, _, hmatch⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hmatch
  have hσ := resolveSort_kind_bool hsr hk
  have hev0 := evalDagNode_bool_of_typed hwf htyp M ρ (by omega) (UInt32.toNat_lt n.a0) hc0
    (by rw [hmatch]; exact hsr) hk
  rw [UInt32.ofNat_toNat] at hev0
  have hev : evalDagNode (probToDag prob) M ρ tid.toNat =
      some ⟨.bool, evalBoolNode (probToDag prob) M ρ n.a0⟩ := by
    rw [evalDagNode_inline1 (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
      hσ har hch, hev0]; rfl
  refine ⟨hch, c0, hc0, hmatch, ?_⟩
  unfold evalBoolNode; rw [hev]; rfl

theorem evalBoolNode_bvnego_iff {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : TermId} {n : NodeRec} {sr : SortRec}
    (hlt : tid.toNat < prob.nodes.size) (hn : prob.nodes[tid.toNat]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline1) (hop : n.op = NodeOp.bvnego.toUInt16) :
    n.a0.toNat < tid.toNat ∧
    ∃ c0 : NodeRec, prob.nodes[n.a0.toNat]? = some c0 ∧
    ∃ sk0 : SortRec, prob.sorts[c0.sortId.toNat]? = some sk0 ∧ sk0.kind = .bv ∧
      0 < sk0.a.toNat ∧
      (evalBoolNode (probToDag prob) M ρ tid ↔
        (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).negOverflow = true) := by
  have hch := prob_child_lt_inline1 hwf hlt hn har
  obtain ⟨n', hn', sr', hsr', hbody⟩ := htyp.2 tid.toNat hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨c0, hc0, sk0, hsk0, hmatch⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hmatch
  obtain ⟨hk0, _⟩ := hmatch
  obtain ⟨hwPos, _⟩ := resolveSort_bv_of_dagWf hwf hsk0 hk0
  have hσ := resolveSort_kind_bool hsr hk
  have hev0 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc0 hsk0 hk0
  have hev : evalDagNode (probToDag prob) M ρ tid.toNat =
      some ⟨.bool, Bv.bvnego (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat)⟩ := by
    rw [evalDagNode_inline1 (probToDag prob) M ρ hn
        (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
      hσ har hch, hev0]; rfl
  refine ⟨hch, c0, hc0, sk0, hsk0, hk0, hwPos, ?_⟩
  unfold evalBoolNode; rw [hev]; rfl

theorem evalBoolNode_bin_bv {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : TermId} {n : NodeRec} {sr : SortRec}
    {op : NodeOp}
    (hlt : tid.toNat < prob.nodes.size) (hn : prob.nodes[tid.toNat]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline2) (hop : n.op = op.toUInt16)
    (hnotIdx : isIndexedInline2Op op = false)
    {c0 c1 : NodeRec} {sk0 : SortRec}
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hc1 : prob.nodes[n.a1.toNat]? = some c1)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0) (hk0 : sk0.kind = .bv)
    (hcs : c0.sortId = c1.sortId) :
    n.a0.toNat < tid.toNat ∧ n.a1.toNat < tid.toNat ∧
    evalDagNode (probToDag prob) M ρ tid.toNat =
      evalBinaryOp M op
        ⟨.bv sk0.a.toNat, evalBvNode prob M ρ sk0.a.toNat n.a0.toNat⟩
        ⟨.bv sk0.a.toNat, evalBvNode prob M ρ sk0.a.toNat n.a1.toNat⟩ := by
  obtain ⟨h0, h1⟩ := prob_child_lt_inline2 hwf hlt hn har
  have hσ := resolveSort_kind_bool hsr hk
  have hev0 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc0 hsk0 hk0
  have hev1 := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc1 (by rw [← hcs]; exact hsk0) hk0
  refine ⟨h0, h1, ?_⟩
  rw [evalDagNode_inline2 (probToDag prob) M ρ hn (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
    hσ har h0 h1 hnotIdx, hev0, hev1]

theorem evalBoolNode_intCmp_bin {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : TermId} {n : NodeRec} {sr : SortRec}
    {op : NodeOp}
    (hlt : tid.toNat < prob.nodes.size) (hn : prob.nodes[tid.toNat]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline2) (hop : n.op = op.toUInt16)
    (hnotIdx : isIndexedInline2Op op = false)
    {c0 c1 : NodeRec} {sk0 sk1 : SortRec}
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hc1 : prob.nodes[n.a1.toNat]? = some c1)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hsk1 : prob.sorts[c1.sortId.toNat]? = some sk1)
    (hk0 : sk0.kind = .int) (hk1 : sk1.kind = .int) :
    n.a0.toNat < tid.toNat ∧ n.a1.toNat < tid.toNat ∧
    evalDagNode (probToDag prob) M ρ tid.toNat =
      evalBinaryOp M op
        ⟨.int, evalIntNodeArt prob M ρ n.a0.toNat⟩
        ⟨.int, evalIntNodeArt prob M ρ n.a1.toNat⟩ := by
  obtain ⟨h0, h1⟩ := prob_child_lt_inline2 hwf hlt hn har
  have hσ := resolveSort_kind_bool hsr hk
  have hev0 := evalDagNode_int_of_typed hwf htyp M ρ (by omega) hc0 hsk0 hk0
  have hev1 := evalDagNode_int_of_typed hwf htyp M ρ (by omega) hc1 hsk1 hk1
  refine ⟨h0, h1, ?_⟩
  rw [evalDagNode_inline2 (probToDag prob) M ρ hn (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _)
    hσ har h0 h1 hnotIdx, hev0, hev1]

end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
