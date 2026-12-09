/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubArt1c
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import Init.Omega

/-!
# Sundance Standalone `StepOp.subArt` — FrameCalc WP Proofs Part 1d (`18..19`)

Closed `<= std3` FrameCalc WP proofs for `sc_bvp_check_bool_core` (`18`) and
`sc_bvp_check_bv_pred` (`19`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check.SubArt
open LeanQbe.T.Examples.Sundance.Proofs.Lib

public section

private structure HideQ1d (P : Prop) : Prop where
  val : P

private theorem op_int_ord_cases {op : UInt16}
    (hlo : NodeOp.intLe.toUInt16.toNat ≤ op.toNat)
    (hhi : op.toNat ≤ NodeOp.intGt.toUInt16.toNat) :
    op = NodeOp.intLe.toUInt16 ∨ op = NodeOp.intLt.toUInt16 ∨
    op = NodeOp.intGe.toUInt16 ∨ op = NodeOp.intGt.toUInt16 := by
  have hlo' : 0x0029 ≤ op.toNat := hlo
  have hhi' : op.toNat ≤ 0x002C := hhi
  have hc : op.toNat = 0x0029 ∨ op.toNat = 0x002A ∨ op.toNat = 0x002B ∨ op.toNat = 0x002C := by
    omega
  rcases hc with h | h | h | h
  · exact Or.inl (u16_eq_of_toNat h)
  · exact Or.inr (Or.inl (u16_eq_of_toNat h))
  · exact Or.inr (Or.inr (Or.inl (u16_eq_of_toNat h)))
  · exact Or.inr (Or.inr (Or.inr (u16_eq_of_toNat h)))

private theorem op_bv_cmp_cases {op : UInt16}
    (hlo : NodeOp.bvult.toUInt16.toNat ≤ op.toNat)
    (hhi : op.toNat ≤ NodeOp.bvsge.toUInt16.toNat) :
    op = NodeOp.bvult.toUInt16 ∨ op = NodeOp.bvule.toUInt16 ∨
    op = NodeOp.bvugt.toUInt16 ∨ op = NodeOp.bvuge.toUInt16 ∨
    op = NodeOp.bvslt.toUInt16 ∨ op = NodeOp.bvsle.toUInt16 ∨
    op = NodeOp.bvsgt.toUInt16 ∨ op = NodeOp.bvsge.toUInt16 := by
  have hlo' : 0x005C ≤ op.toNat := hlo
  have hhi' : op.toNat ≤ 0x0063 := hhi
  have hc : op.toNat = 0x005C ∨ op.toNat = 0x005D ∨ op.toNat = 0x005E ∨ op.toNat = 0x005F ∨
      op.toNat = 0x0060 ∨ op.toNat = 0x0061 ∨ op.toNat = 0x0062 ∨ op.toNat = 0x0063 := by omega
  rcases hc with h | h | h | h | h | h | h | h
  · exact Or.inl (u16_eq_of_toNat h)
  · exact Or.inr (Or.inl (u16_eq_of_toNat h))
  · exact Or.inr (Or.inr (Or.inl (u16_eq_of_toNat h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (u16_eq_of_toNat h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (u16_eq_of_toNat h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (u16_eq_of_toNat h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (u16_eq_of_toNat h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (u16_eq_of_toNat h)))))))

private theorem sortKind_of_u32 {sk : SortKind} {v : BitVec 64}
    (hv : v.toNat = sk.toUInt32.toNat) :
    (v = 0#64 → sk = .bool) ∧ (v = 1#64 → sk = .int) ∧ (v = 3#64 → sk = .bv) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (have h1 := congrArg BitVec.toNat h; rw [hv] at h1;
     cases sk <;> simp [SortKind.toUInt32] at h1 <;> rfl)

/-! ## 1. `sc_bvp_check_bool_core_wp` (`18`) -/

private theorem bool_core_const_match {prob : SundanceProb} (htyp : ProbTyped prob)
    {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid bit : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline0)
    (hop : n.op = NodeOp.boolTrue.toUInt16 ∨ n.op = NodeOp.boolFalse.toUInt16)
    (hbit : bit = if n.op = NodeOp.boolTrue.toUInt16 then 1 else 0)
    (hL : bvpNid < u32At progBytes 3)
    (hO : bvpNodeField progBytes bvpNid 0 = opBConst)
    (hW : bvpNodeField progBytes bvpNid 1 = 1)
    (hA : bvpNodeField progBytes bvpNid 2 = bit)
    (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨_, hn', _, _, hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'; rw [har] at hbody; dsimp only at hbody
  have ha01 : n.a0 = 0 ∧ n.a1 = 0 := ⟨hbody.2.2.1, hbody.2.2.2⟩
  have hu : (UInt32.ofNat tid).toNat = tid := UInt32.toNat_ofNat_of_lt htid32
  have hbc := bvpEvalBool_bconst hp hL hO hW hA assign
  refine bvpNodeMatches_bool hn hsr hk ?_
  rcases hop with h | h
  · have hb1 : bit = 1 := by rw [hbit, ite_eq_left_iff.mpr (fun hh => absurd h hh)]
    have hev := evalBoolNode_boolTrue_iff M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hn) h har ha01.1 ha01.2 hsr hk
    exact bvpEvalBool_iff_congr (hbc.1 hb1) hev.symm
  · have hne : n.op ≠ NodeOp.boolTrue.toUInt16 := by rw [h]; decide
    have hb0 : bit = 0 := by rw [hbit, ite_eq_right_iff.mpr (fun hh => absurd hh hne)]
    have hev := evalBoolNode_boolFalse_iff M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hn) h har ha01.1 ha01.2 hsr hk
    exact bvpEvalBool_iff_congr (hbc.2 hb0) hev.symm

private theorem bool_core_ite_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid b0 b1 b2 : Nat} {n : NodeRec} {sr : SortRec} {p0 p1 p2 : TermId}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .pooled) (hop : n.op = NodeOp.ite.toUInt16) (ha3 : n.a1.toNat = 3)
    (hp0 : prob.pool[n.a0.toNat]? = some p0)
    (hp1 : prob.pool[n.a0.toNat + 1]? = some p1)
    (hp2 : prob.pool[n.a0.toNat + 2]? = some p2)
    (hb0E : b0 = (rd32Bs tmapBytes (4 * p0.toNat)).toNat)
    (hb1E : b1 = (rd32Bs tmapBytes (4 * p1.toNat)).toNat)
    (hb2E : b2 = (rd32Bs tmapBytes (4 * p2.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * p0.toNat) ≠ 0xFFFFFFFF)
    (hb1Ne : rd32Bs tmapBytes (4 * p1.toNat) ≠ 0xFFFFFFFF)
    (hb2Ne : rd32Bs tmapBytes (4 * p2.toNat) ≠ 0xFFFFFFFF)
    (hL : bvpNid < u32At progBytes 3)
    (hO : bvpNodeField progBytes bvpNid 0 = opIte)
    (hW : bvpNodeField progBytes bvpNid 1 = 1)
    (hA : bvpNodeField progBytes bvpNid 2 = b0)
    (hB : bvpNodeField progBytes bvpNid 3 = b1)
    (hC : bvpNodeField progBytes bvpNid 4 = b2)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨hpLe, hpm⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hpm
  obtain ⟨_, p0', p1', p2', hp0', hp1', hp2', c0, c1, c2, hc0, hc1, hc2, sk0, hsk0, hk0,
    hs1, hs2⟩ := hpm
  rw [hp0, Option.some.injEq] at hp0'; subst hp0'
  rw [hp1, Option.some.injEq] at hp1'; subst hp1'
  rw [hp2, Option.some.injEq] at hp2'; subst hp2'
  have hp0Lt := prob_child_lt_pooled (k := 0) hwf hlt hn har hpLe (by omega) (by simpa using hp0)
  have hp1Lt := prob_child_lt_pooled (k := 1) hwf hlt hn har hpLe (by omega) hp1
  have hp2Lt := prob_child_lt_pooled (k := 2) hwf hlt hn har hpLe (by omega) hp2
  have hv0 := artTmapValid_bool ht hp0Lt hb0Ne hc0 hsk0 hk0
  have hv1 := artTmapValid_bool ht hp1Lt hb1Ne hc1 (by rw [hs1]; exact hsr) hk
  have hv2 := artTmapValid_bool ht hp2Lt hb2Ne hc2 (by rw [hs2]; exact hsr) hk
  rw [← hb0E, UInt32.ofNat_toNat] at hv0
  rw [← hb1E, UInt32.ofNat_toNat] at hv1
  rw [← hb2E, UInt32.ofNat_toNat] at hv2
  have hite := bvpEvalBool_ite hp hL hO hW hA hB hC hv0 hv1 hv2
  have hu : (UInt32.ofNat tid).toNat = tid := UInt32.toNat_ofNat_of_lt htid32
  have hev := evalBoolNode_ite_bool_iff hwf htyp M ρ (tid := UInt32.ofNat tid)
    (by rw [hu]; exact hn) hop har ha3 hsr hk hp0 hp1 hp2
  exact bvpNodeMatches_bool hn hsr hk (bvpEvalBool_iff_congr hite hev.symm)

private theorem bool_core_gate_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid b0 b1 gop : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline2)
    (hPair : (n.op = NodeOp.and.toUInt16 ∧ gop = opGateAnd) ∨
      (n.op = NodeOp.or.toUInt16 ∧ gop = opGateOr) ∨
      (n.op = NodeOp.xor.toUInt16 ∧ gop = opGateXor))
    (hb0E : b0 = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hb1E : b1 = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hb1Ne : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hL : bvpNid < u32At progBytes 3)
    (hO : bvpNodeField progBytes bvpNid 0 = gop)
    (hW : bvpNodeField progBytes bvpNid 1 = 1)
    (hA : bvpNodeField progBytes bvpNid 2 = b0)
    (hB : bvpNodeField progBytes bvpNid 3 = b1)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨h0Lt, h1Lt⟩ := prob_child_lt_inline2 hwf hlt hn har
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hmatch⟩ := hbody
  have hk01 : sk0.kind = .bool ∧ sk1.kind = .bool := by
    rcases hPair with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h, NodeOp.ofUInt16?_toUInt16] at hmatch <;>
      exact ⟨hmatch.1, hmatch.2.1⟩
  have hv0 := artTmapValid_bool ht h0Lt hb0Ne hc0 hsk0 hk01.1
  have hv1 := artTmapValid_bool ht h1Lt hb1Ne hc1 hsk1 hk01.2
  rw [← hb0E, UInt32.ofNat_toNat] at hv0; rw [← hb1E, UInt32.ofNat_toNat] at hv1
  have hg := bvpEvalBool_gate hp hL hO hW hA hB hv0 hv1
  have hu : (UInt32.ofNat tid).toNat = tid := UInt32.toNat_ofNat_of_lt htid32
  refine bvpNodeMatches_bool hn hsr hk ?_
  rcases hPair with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · have hev := evalBoolNode_and_inline2_iff hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hn) h har
    exact bvpEvalBool_iff_congr (hg.1 rfl) hev.symm
  · have hev := evalBoolNode_or_inline2_iff hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hn) h har
    exact bvpEvalBool_iff_congr (hg.2.1 rfl) hev.symm
  · have hev := evalBoolNode_xor_inline2_iff hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hn) h har
    exact bvpEvalBool_iff_congr (hg.2.2.1 rfl) hev.symm

private theorem bool_core_eq_bool_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid b0 b1 gop : Nat} {n c0 : NodeRec} {sr sk0 : SortRec}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline2)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hk0 : sk0.kind = .bool)
    (hPair : (n.op = NodeOp.eq.toUInt16 ∧ gop = opGateBeq) ∨
      (n.op = NodeOp.distinct.toUInt16 ∧ gop = opGateXor))
    (hb0E : b0 = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hb1E : b1 = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hb1Ne : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hL : bvpNid < u32At progBytes 3)
    (hO : bvpNodeField progBytes bvpNid 0 = gop)
    (hW : bvpNodeField progBytes bvpNid 1 = 1)
    (hA : bvpNodeField progBytes bvpNid 2 = b0)
    (hB : bvpNodeField progBytes bvpNid 3 = b1)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨h0Lt, h1Lt⟩ := prob_child_lt_inline2 hwf hlt hn har
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨c0', c1, hc0', hc1, sk0', _, hsk0', _, hmatch⟩ := hbody
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hsk0, Option.some.injEq] at hsk0'; subst hsk0'
  have hcs : c0.sortId = c1.sortId := by
    rcases hPair with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h, NodeOp.ofUInt16?_toUInt16] at hmatch <;>
      exact hmatch.1
  have hv0 := artTmapValid_bool ht h0Lt hb0Ne hc0 hsk0 hk0
  have hv1 := artTmapValid_bool ht h1Lt hb1Ne hc1 (by rw [← hcs]; exact hsk0) hk0
  rw [← hb0E, UInt32.ofNat_toNat] at hv0; rw [← hb1E, UInt32.ofNat_toNat] at hv1
  have hg := bvpEvalBool_gate hp hL hO hW hA hB hv0 hv1
  have hu : (UInt32.ofNat tid).toNat = tid := UInt32.toNat_ofNat_of_lt htid32
  refine bvpNodeMatches_bool hn hsr hk ?_
  rcases hPair with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · have hev := evalBoolNode_eq_bool_iff hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hn) h har hc0 hsk0 hk0
    exact bvpEvalBool_iff_congr (hg.2.2.2 rfl)
      ((propext_iff.symm).trans hev.symm)
  · have hev := evalBoolNode_distinct_iff hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hn) h har
    have hd0 := evalDagNode_bool_of_typed hwf htyp M ρ (by omega) (UInt32.toNat_lt n.a0) hc0 hsk0
      hk0
    have hd1 := evalDagNode_bool_of_typed hwf htyp M ρ (by omega) (UInt32.toNat_lt n.a1) hc1
      (by rw [← hcs]; exact hsk0) hk0
    rw [UInt32.ofNat_toNat] at hd0 hd1
    refine bvpEvalBool_iff_congr (hg.2.2.1 rfl) (Iff.trans ?_ hev.symm)
    rw [hd0, hd1]
    constructor
    · intro hx heq
      have h1 := Option.some.inj heq
      have hpe : evalBoolNode (probToDag prob) M ρ n.a0 =
          evalBoolNode (probToDag prob) M ρ n.a1 := by injection h1 with _ h2
      rcases hx with ⟨ha, hnb⟩ | ⟨hna, hb⟩
      · exact hnb (hpe ▸ ha)
      · exact hna (hpe.symm ▸ hb)
    · intro hne
      by_cases ha : evalBoolNode (probToDag prob) M ρ n.a0
      · by_cases hb : evalBoolNode (probToDag prob) M ρ n.a1
        · exact absurd (by congr 2; exact propext ⟨fun _ => hb, fun _ => ha⟩) hne
        · exact Or.inl ⟨ha, hb⟩
      · by_cases hb : evalBoolNode (probToDag prob) M ρ n.a1
        · exact Or.inr ⟨ha, hb⟩
        · exact absurd (by congr 2; exact propext ⟨fun h => absurd h ha,
            fun h => absurd h hb⟩) hne

private theorem bool_core_implies_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid nb0 b0 b1 : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline2) (hop : n.op = NodeOp.implies.toUInt16)
    (hb0E : b0 = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hb1E : b1 = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hb1Ne : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hOL : bvpNid < u32At progBytes 3) (hOO : bvpNodeField progBytes bvpNid 0 = opGateOr)
    (hOW : bvpNodeField progBytes bvpNid 1 = 1) (hOA : bvpNodeField progBytes bvpNid 2 = nb0)
    (hOB : bvpNodeField progBytes bvpNid 3 = b1)
    (hNL : nb0 < u32At progBytes 3) (hNO : bvpNodeField progBytes nb0 0 = opBNot)
    (hNW : bvpNodeField progBytes nb0 1 = 1) (hNA : bvpNodeField progBytes nb0 2 = b0)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨h0Lt, h1Lt⟩ := prob_child_lt_inline2 hwf hlt hn har
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'; rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hm⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hm
  have hv0 := artTmapValid_bool ht h0Lt hb0Ne hc0 hsk0 hm.1
  have hv1 := artTmapValid_bool ht h1Lt hb1Ne hc1 hsk1 hm.2.1
  rw [← hb0E, UInt32.ofNat_toNat] at hv0; rw [← hb1E, UInt32.ofNat_toNat] at hv1
  have hnb := bvpEvalBool_bnot hp hNL hNO hNW hNA hv0
  have hor := (bvpEvalBool_gate hp hOL hOO hOW hOA hOB hnb hv1).2.1 rfl
  have hu : (UInt32.ofNat tid).toNat = tid := UInt32.toNat_ofNat_of_lt htid32
  have hev := evalBoolNode_implies_iff hwf htyp M ρ (tid := UInt32.ofNat tid)
    (by rw [hu]; exact hn) hop har
  refine bvpNodeMatches_bool hn hsr hk (bvpEvalBool_iff_congr hor (Iff.trans ?_ hev.symm))
  exact ⟨fun h ha => h.elim (fun hna => absurd ha hna) id,
    fun h => (Classical.em _).elim (fun ha => Or.inr (h ha)) Or.inl⟩

private theorem bool_core_eq_bv_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid eqNid b0 b1 : Nat} {n c0 : NodeRec} {sr sk0 : SortRec}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline2)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hk0 : sk0.kind = .bv)
    (hPair : (n.op = NodeOp.eq.toUInt16 ∧ eqNid = bvpNid) ∨
      (n.op = NodeOp.distinct.toUInt16 ∧ bvpNid < u32At progBytes 3 ∧
       bvpNodeField progBytes bvpNid 0 = opBNot ∧
       bvpNodeField progBytes bvpNid 1 = 1 ∧
       bvpNodeField progBytes bvpNid 2 = eqNid))
    (hb0E : b0 = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hb1E : b1 = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hb1Ne : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hL : eqNid < u32At progBytes 3)
    (hO : bvpNodeField progBytes eqNid 0 = opEq)
    (hW : bvpNodeField progBytes eqNid 1 = 1)
    (hA : bvpNodeField progBytes eqNid 2 = b0)
    (hB : bvpNodeField progBytes eqNid 3 = b1)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨h0Lt, h1Lt⟩ := prob_child_lt_inline2 hwf hlt hn har
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨c0', c1, hc0', hc1, sk0', _, hsk0', _, hmatch⟩ := hbody
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hsk0, Option.some.injEq] at hsk0'; subst hsk0'
  have hcs : c0.sortId = c1.sortId := by
    rcases hPair with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h, NodeOp.ofUInt16?_toUInt16] at hmatch <;>
      exact hmatch.1
  have hbv0 := artTmapValid_bv ht h0Lt hb0Ne hc0 hsk0 hk0
  have hbv1 := artTmapValid_bv ht h1Lt hb1Ne hc1 (by rw [← hcs]; exact hsk0) hk0
  rw [← hb0E] at hbv0; rw [← hb1E] at hbv1
  have heq := (bvpEvalBool_pred hp hL hO hW hA hB hbv0 hbv1).1 rfl
  have hu : (UInt32.ofNat tid).toNat = tid := UInt32.toNat_ofNat_of_lt htid32
  refine bvpNodeMatches_bool hn hsr hk ?_
  rcases hPair with ⟨h, rfl⟩ | ⟨h, hNL, hNO, hNW, hNA⟩
  · have hev := (evalBoolNode_bin_bv hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hk0 hcs).2.2
    refine bvpEvalBool_iff_congr heq ?_
    unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]; rfl
  · have hnot := bvpEvalBool_bnot hp hNL hNO hNW hNA heq
    have hev := (evalBoolNode_bin_bv hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hk0 hcs).2.2
    refine bvpEvalBool_iff_congr hnot ?_
    unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]

theorem sc_bvp_check_bool_core_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec)
    (hMR : Γ.Has "sc_bvp_match_r" scBvpMatchRSpec)
    (hUn : Γ.Has "sc_bvp_match_un" scBvpMatchUnSpec)
    (hBin : Γ.Has "sc_bvp_match_bin" scBvpMatchBinSpec)
    (hFold : Γ.Has "sc_bvp_check_fold" scBvpCheckFoldSpec)
    (hIntCmp : Γ.Has "sc_bvp_check_int_cmp" scBvpCheckIntCmpSpec) :
    ∀ xs m Q X, scBvpCheckBoolCoreSpec xs m Q X →
      Func.wp Γ sc_bvp_check_bool_core_body xs m Q X := by
  rintro ⟨probPtr, progPtr, tmapPtr, vmapPtr, tid, bvpNid, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, progBytes, tmapBytes, vmapBytes, vars, cwords, nodes, prog, nVars, n, sr, R,
     hprob, hwf, htyp, hp, h60, hv, htid, hn, hsr, hkind, htmap, htmap60, hvmap60, hm, hQ_raw⟩
  have hQ := HideQ1d.mk hQ_raw; clear hQ_raw
  unfold Func.wp sc_bvp_check_bool_core_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have pv := ProbWireView.of_decode hprob
  have hmProb : (bytes probPtr probBytes ⋆ (bytes progPtr progBytes ⋆
      bytes tmapPtr tmapBytes ⋆ bytes vmapPtr vmapBytes ⋆ R)) mem := by framecalc using hm
  have hmProg : (bytes progPtr progBytes ⋆ (bytes probPtr probBytes ⋆
      bytes tmapPtr tmapBytes ⋆ bytes vmapPtr vmapBytes ⋆ R)) mem := by framecalc using hm
  have hmTmap : (bytes tmapPtr tmapBytes ⋆ (bytes probPtr probBytes ⋆
      bytes progPtr progBytes ⋆ bytes vmapPtr vmapBytes ⋆ R)) mem := by framecalc using hm
  have hmVmap : (bytes vmapPtr vmapBytes ⋆ (bytes probPtr probBytes ⋆
      bytes progPtr progBytes ⋆ bytes tmapPtr tmapBytes ⋆ R)) mem := by framecalc using hm
  have hmPPT : (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆ bytes tmapPtr tmapBytes ⋆
      (bytes vmapPtr vmapBytes ⋆ R)) mem := by framecalc using hm
  have htid32 : tid.toNat < 2 ^ 32 := Nat.lt_trans htid pv.nNodes_lt
  obtain ⟨n', hn', ha0E, ha1E, hopE, harE, _⟩ := pv.node_get tid.toNat htid
  rw [hn, Option.some.injEq] at hn'; subst hn'
  obtain ⟨h32, htot, _, _, _⟩ := bvp_valid_bounds hp.valid
  refine wp_probSec_var hProbSec pv hmProb (v := prob.hdr.layout.sortOff) rfl
    (by have := pv.sort_bound; omega) fun sortOff hSortOff => wp_probSec_var hProbSec pv hmProb
    (v := prob.hdr.layout.nodeOff) rfl (by have := pv.node_bound; omega) fun nodeOff hNodeOff =>
    wp_probSec_var hProbSec pv hmProb (v := prob.hdr.layout.poolOff) rfl
    (by have := pv.pool_bound; omega) fun poolOff hPoolOff => ?_
  have hrec0 : (nodeOff + tid * (16 : BitVec 64)).toNat =
      prob.hdr.layout.nodeOff + 16 * tid.toNat :=
    bv64_add_mul_lt (by have := pv.len_lt; have := pv.node_bound; omega) htid32 (by omega)
      (by have := pv.node_bound; omega) pv.len_lt _ _ _ hNodeOff rfl rfl
  refine wp_let_mul_vi (wp_let_add_vv (wp_rd32_var hRd32 rfl hmProb pv.len_lt hrec0
    (by have := pv.node_bound; omega) fun a0 ha0Eq => wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb
    pv.len_lt (bv64_nodeField_off (id := tid.toNat) (off := 4) pv hNodeOff rfl rfl htid (by decide))
    (by have := pv.node_bound; omega) fun a1 ha1Eq => wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb
    pv.len_lt (bv64_nodeField_off (id := tid.toNat) (off := 8) pv hNodeOff rfl rfl htid (by decide))
    (by have := pv.node_bound; omega) fun w2 hw2Eq => wp_let_and_vi (wp_let_shr_vi
    (wp_let_zext32_imm (wp_bvp_match_r hMR rfl rfl rfl rfl hp.valid h60 hmProg fun vn hvn =>
    wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg
      fun slot hslot => ?_))))))))
  rw [← ha0E] at ha0Eq; rw [← ha1E] at ha1Eq; dsimp only
  have hopEq := bvp_w2_op_eq hw2Eq hopE; have harEq := bvp_w2_ar_eq hw2Eq harE
  have hArIn0 := bvp_ar_eq (want := .inline0) harEq
  have hArIn1 := bvp_ar_eq (want := .inline1) harEq
  have hArIn2 := bvp_ar_eq (want := .inline2) harEq
  have hArPool := bvp_ar_eq (want := .pooled) harEq
  -- Group 1: fall-through after `GETLSBD(VAR(slot))`
  refine wp_join_grp_mem (ts := []) (fun () => True)
    (fun ⟨⟩ _ => ?_) (fun JafterVar hJafterVar => ?_)
  · -- Group 2: fall-through after `BOOL_TRUE`/`BOOL_FALSE`
    refine wp_join_grp_mem (ts := []) (fun () => True)
      (fun ⟨⟩ _ => ?_) (fun JafterConst hJafterConst => ?_)
    · -- `if (ar == SC_AR_INLINE1)`
      refine wp_let_cmp_eq_imm_split (fun har1C => ?_) (fun _ => ?_)
      · have har1 := hArIn1 har1C
        have hch := prob_child_lt_inline1 hwf htid hn har1
        refine wp_let_mul_vi ?_; dsimp only
        refine wp_rd32_var hRd32 rfl hmTmap htmap60
          (bv64_tmap_off4 ha0Eq hch htmap htmap60) (by omega) fun b0 hb0Eq => ?_
        dsimp only
        refine wp_let_cmp_eq_imm_ret0 hret0 fun hb0NeBv => ?_
        have hb0Ne := bvp_tmap_ne_none hb0Eq hb0NeBv
        refine wp_let_cmp_eq_imm_split (fun hPur => ?_) (fun _ => ?_)
        · have hopPur := int_proj_u16_eq (want := .purify) hopEq hPur
          refine wp_let_ret_bool_eq (fun hnidB0 => ?_) (fun _ => hret0)
          refine hQ.val 1#64 (Or.inr rfl) fun _ M ρ ht => ?_
          have hu : (UInt32.ofNat tid.toNat).toNat = tid.toNat := UInt32.toNat_ofNat_of_lt htid32
          obtain ⟨_, c0, hc0, hcs, hev⟩ := evalBoolNode_purify_iff hwf htyp M ρ
            (tid := UInt32.ofNat tid.toNat) (by rw [hu]; exact htid) (by rw [hu]; exact hn)
            hsr hkind har1 hopPur
          have hv0 := artTmapValid_bool ht hch hb0Ne hc0 (by rw [hcs]; exact hsr) hkind
          rw [← hb0Eq, ← hnidB0, UInt32.ofNat_toNat] at hv0
          exact bvpNodeMatches_bool hn hsr hkind (bvpEvalBool_iff_congr hv0 hev.symm)
        · refine wp_let_cmp_eq_imm_split (fun hNot => ?_)
            (fun _ => by simp only [wp]; exact hret0)
          have hopNot := int_proj_u16_eq (want := .not) hopEq hNot
          refine wp_let_zext32_imm ?_; dsimp only
          refine wp_bvp_match_un hUn rfl rfl rfl rfl hp.valid h60 hmProg fun rc hrc hok => ?_
          simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht => ?_
          obtain ⟨hL, hO, hW, hA⟩ := hok h1; dsimp only [Arg.val] at hL hO hW hA
          obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid.toNat htid
          rw [hn, Option.some.injEq] at hn'; subst hn'
          rw [hsr, Option.some.injEq] at hsr'; subst hsr'
          rw [har1] at hbody; obtain ⟨c0, hc0, sk0, hsk0, hm⟩ := hbody
          rw [hopNot, NodeOp.ofUInt16?_toUInt16] at hm
          have hv0 := artTmapValid_bool ht hch hb0Ne hc0 hsk0 hm.1
          rw [← hb0Eq, UInt32.ofNat_toNat] at hv0
          have hnb := bvpEvalBool_bnot hp hL hO hW hA hv0
          have hu : (UInt32.ofNat tid.toNat).toNat = tid.toNat := UInt32.toNat_ofNat_of_lt htid32
          have hev := evalBoolNode_not_iff hwf htyp M ρ (tid := UInt32.ofNat tid.toNat)
            (by rw [hu]; exact hn) hopNot har1
          exact bvpNodeMatches_bool hn hsr hkind (bvpEvalBool_iff_congr hnb hev.symm)
      · -- `if (ar == SC_AR_POOLED)`
        refine wp_let_cmp_eq_imm_split (fun harPC => ?_) (fun _ => ?_)
        · have harP := hArPool harPC
          refine wp_join_grp_mem (ts := []) (fun () => True)
            (fun ⟨⟩ _ => ?_) (fun JafterIte hJafterIte => ?_)
          · -- Fold `AND`/`OR`/`XOR`
            refine wp_join_grp_mem (ts := [i64])
              (fun (want, ()) => want = 0xFFFFFFFF#64 ∨
                (want.toNat = opGateAnd ∧ n.op = NodeOp.and.toUInt16) ∨
                (want.toNat = opGateOr ∧ n.op = NodeOp.or.toUInt16) ∨
                (want.toNat = opGateXor ∧ n.op = NodeOp.xor.toUInt16))
              (fun ⟨want, ⟨⟩⟩ hwant => ?_) (fun Jw hJw => ?_)
            · refine wp_let_cmp_ne_imm_split (fun hne => ?_)
                (fun _ => by simp only [wp]; exact hret0)
              refine wp_bvp_check_fold hFold rfl rfl rfl hprob hwf htyp hp h60 htid hn harP
                htmap htmap60 (hwant.elim (fun h => absurd h hne) (fun h => by
                  rcases h with h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h)))) hmPPT fun rc hrc hok => ?_
              simp only [wp]; exact hQ.val rc hrc (fun h1 M ρ ht => hok h1 M ρ _ ht)
            · refine wp_let_cmp_eq_imm_split (fun h => wp_let_zext32_imm (by
                simp only [wp]; exact hJw _ (Or.inr (Or.inl ⟨rfl, int_proj_u16_eq hopEq h⟩))))
                (fun _ => wp_fwd_i64 hJw fun Jw hJw => wp_let_cmp_eq_imm_split (fun h =>
                  wp_let_zext32_imm (by simp only [wp]; exact hJw _ (Or.inr (Or.inr (Or.inl
                    ⟨rfl, int_proj_u16_eq hopEq h⟩)))))
                  (fun _ => wp_fwd_i64 hJw fun Jw hJw => wp_let_cmp_eq_imm_split (fun h =>
                    wp_let_zext32_imm (by simp only [wp]; exact hJw _ (Or.inr (Or.inr (Or.inr
                      ⟨rfl, int_proj_u16_eq hopEq h⟩)))))
                    (fun _ => by simp only [wp]; exact hJw (0xFFFFFFFF#64, ()) (Or.inl rfl))))
          · -- `if (op == SC_OP_ITE && a1 == 3)`
            refine wp_let_cmp_eq_imm_split (fun hopIC => ?_)
              (fun _ => by simp only [wp]; exact hJafterIte () trivial)
            refine wp_let_cmp_eq_imm_split (fun ha13C => ?_)
              (fun _ => by simp only [wp]; exact hJafterIte () trivial)
            have hopIte := int_proj_u16_eq (want := .ite) hopEq hopIC
            have ha13N : n.a1.toNat = 3 := by
              have := congrArg BitVec.toNat ha13C; rw [ha1Eq] at this; exact this
            have hpoolLe : n.a0.toNat + 3 ≤ prob.pool.size := by
              obtain ⟨_, hn', _, _, hbody⟩ := htyp.2 tid.toNat htid
              rw [hn, Option.some.injEq] at hn'; subst hn'; rw [harP] at hbody
              have := hbody.1; omega
            have hp0 := pv.pool_get n.a0.toNat (by omega)
            have hp1 := pv.pool_get (n.a0.toNat + 1) (by omega)
            have hp2 := pv.pool_get (n.a0.toNat + 2) (by omega)
            have hp0Lt := prob_child_lt_pooled (k := 0) hwf htid hn harP (by omega) (by omega)
              (by simpa using hp0)
            have hp1Lt := prob_child_lt_pooled (k := 1) hwf htid hn harP (by omega) (by omega) hp1
            have hp2Lt := prob_child_lt_pooled (k := 2) hwf htid hn harP (by omega) (by omega) hp2
            have ha01 : (a0 + (1 : BitVec 64)).toNat = n.a0.toNat + 1 := by
              rw [BitVec.toNat_add, ha0Eq, show (1 : BitVec 64).toNat = 1 from rfl]
              exact Nat.mod_eq_of_lt (by have := UInt32.toNat_lt n.a0; omega)
            have ha02 : (a0 + (2 : BitVec 64)).toNat = n.a0.toNat + 2 := by
              rw [BitVec.toNat_add, ha0Eq, show (2 : BitVec 64).toNat = 2 from rfl]
              exact Nat.mod_eq_of_lt (by have := UInt32.toNat_lt n.a0; omega)
            refine wp_let_mul_vi (wp_let_add_vv (wp_rd32_var hRd32 rfl hmProb pv.len_lt
              (bv64_pool_off pv hPoolOff ha0Eq (by omega)) (by have := pv.pool_bound; omega)
              fun p0Bv hp0Eq => wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
              (bv64_tmap_off4 hp0Eq hp0Lt htmap htmap60) (by omega) fun b0 hb0Eq =>
              wp_let_add_vi (wp_let_mul_vi (wp_let_add_vv (wp_rd32_var hRd32 rfl hmProb pv.len_lt
              (bv64_pool_off pv hPoolOff ha01 (by omega)) (by have := pv.pool_bound; omega)
              fun p1Bv hp1Eq => wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
              (bv64_tmap_off4 hp1Eq hp1Lt htmap htmap60) (by omega) fun b1 hb1Eq =>
              wp_let_add_vi (wp_let_mul_vi (wp_let_add_vv (wp_rd32_var hRd32 rfl hmProb pv.len_lt
              (bv64_pool_off pv hPoolOff ha02 (by omega)) (by have := pv.pool_bound; omega)
              fun p2Bv hp2Eq => wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
              (bv64_tmap_off4 hp2Eq hp2Lt htmap htmap60) (by omega) fun b2 hb2Eq =>
              wp_let_cmp_eq_imm_ret0 hret0 fun hb0NeBv => wp_let_cmp_eq_imm_ret0 hret0
              fun hb1NeBv => wp_let_cmp_eq_imm_ret0 hret0 fun hb2NeBv => wp_let_zext32_imm
              (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
              fun rc1 hrc1 hok1 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc1Ne => ?_))))))))))))
            have hb0Ne := bvp_tmap_ne_none hb0Eq hb0NeBv
            have hb1Ne := bvp_tmap_ne_none hb1Eq hb1NeBv
            have hb2Ne := bvp_tmap_ne_none hb2Eq hb2NeBv
            have hrc1_1 : rc1 = 1#64 := hrc1.resolve_left hrc1Ne
            refine wp_join_grp_mem (ts := [i64])
              (fun (rc, ()) => (rc = 0#64 ∨ rc = 1#64) ∧
                (rc = 1#64 → ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
                  let assign := mkArtAssign prob M ρ vmapBytes nVars
                  ArtTmapValid prob M ρ assign nodes tmapBytes tid.toNat →
                  BvpNodeMatches prob M ρ assign nodes tid.toNat bvpNid.toNat))
              (fun ⟨rc, ⟨⟩⟩ h => by simp only [wp]; exact hQ.val rc h.1 h.2)
              (fun Jret hJret => wp_let_zext32_imm (wp_bvp_get_arg_exact hGet rfl rfl rfl
                hp.valid h60 hmProg fun r2 hr2 => wp_let_cmp_eq_split (fun hr2Eq => by
                  simp only [wp]; refine hJret (1#64, ()) ⟨Or.inr rfl, fun _ M ρ ht => ?_⟩
                  obtain ⟨hL, hO, hW, hA, hB⟩ := hok1 hrc1_1
                  dsimp only [Arg.val] at hL hO hW hA hB
                  rcases hr2 with ⟨_, hNot⟩ | ⟨_, _, _, hC⟩
                  · exact absurd ⟨hL, hO, hW⟩ hNot
                  · dsimp only [Arg.val] at hC hr2Eq; rw [hr2Eq] at hC
                    exact bool_core_ite_match hwf htyp hp htid htid32 hn hsr hkind harP hopIte
                      ha13N hp0 hp1 hp2 hb0Eq hb1Eq hb2Eq hb0Ne hb1Ne hb2Ne hL hO hW hA hB
                      hC.symm ht)
                (fun _ => by
                  simp only [wp]; exact hJret (0#64, ())
                    ⟨Or.inl rfl, fun h => absurd h (by decide)⟩)))
        · -- `if (ar != SC_AR_INLINE2) return 0;`
          refine wp_let_cmp_ne_imm_ret0 hret0 fun har2C => ?_
          have har2 := hArIn2 har2C
          obtain ⟨h0Lt, h1Lt⟩ := prob_child_lt_inline2 hwf htid hn har2
          -- `if (op == AND || op == OR || op == XOR || op == IMPLIES) { return ...; }`
          refine wp_join_grp_mem (ts := [])
            (fun () => n.op = NodeOp.and.toUInt16 ∨ n.op = NodeOp.or.toUInt16 ∨
              n.op = NodeOp.xor.toUInt16 ∨ n.op = NodeOp.implies.toUInt16)
            (fun ⟨⟩ hopG => ?_) (fun Jg hJg => ?_)
          · refine wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
              (bv64_tmap_off4 ha0Eq h0Lt htmap htmap60) (by omega) fun b0 hb0Eq =>
              wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
              (bv64_tmap_off4 ha1Eq h1Lt htmap htmap60) (by omega) fun b1 hb1Eq =>
              wp_let_cmp_eq_imm_ret0 hret0 fun hb0NeBv =>
              wp_let_cmp_eq_imm_ret0 hret0 fun hb1NeBv => ?_))
            have hb0Ne := bvp_tmap_ne_none hb0Eq hb0NeBv
            have hb1Ne := bvp_tmap_ne_none hb1Eq hb1NeBv
            refine wp_let_cmp_eq_imm_split (fun hImp => ?_) (fun hNotImp => ?_)
            · have hopImp := int_proj_u16_eq (want := .implies) hopEq hImp
              refine wp_let_zext32_imm (wp_bvp_match_r hMR rfl rfl rfl rfl hp.valid h60 hmProg
                fun nb0 hnb0 => wp_let_zext32_imm (wp_bvp_match_un hUn rfl rfl rfl rfl
                hp.valid h60 hmProg fun rc hrc hok => ?_))
              simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht => ?_
              obtain ⟨hNL, hNO, hNW, hNA⟩ := hok h1; dsimp only [Arg.val] at hNL hNO hNW hNA
              rcases hnb0 with rfl | ⟨hOL, hOO, hOW, hOB, hOA⟩
              · exact absurd hNL bvp_none_lt_absurd
              · dsimp only [Arg.val] at hOL hOO hOW hOB hOA
                exact bool_core_implies_match hwf htyp hp htid htid32 hn hsr hkind har2 hopImp
                  hb0Eq hb1Eq hb0Ne hb1Ne hOL hOO hOW hOA.symm hOB hNL hNO hNW hNA ht
            · have hop3 : n.op = NodeOp.and.toUInt16 ∨ n.op = NodeOp.or.toUInt16 ∨
                  n.op = NodeOp.xor.toUInt16 := by
                rcases hopG with h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
                · exact absurd (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl)) hNotImp
              refine wp_join_grp_mem (ts := [i64])
                (fun (gop, ()) => (n.op = NodeOp.and.toUInt16 ∧ gop.toNat = opGateAnd) ∨
                  (n.op = NodeOp.or.toUInt16 ∧ gop.toNat = opGateOr) ∨
                  (n.op = NodeOp.xor.toUInt16 ∧ gop.toNat = opGateXor))
                (fun ⟨gop, ⟨⟩⟩ hgop => ?_) (fun Jgo hJgo => ?_)
              · refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
                  fun rc hrc hok => ?_
                simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht => ?_
                obtain ⟨hL, hO, hW, hA, hB⟩ := hok h1; dsimp only [Arg.val] at hL hO hW hA hB
                exact bool_core_gate_match hwf htyp hp htid htid32 hn hsr hkind har2 hgop
                  hb0Eq hb1Eq hb0Ne hb1Ne hL hO hW hA hB ht
              · refine wp_let_cmp_eq_imm_split (fun hA => wp_let_zext32_imm (by
                  simp only [wp]; exact hJgo _ (Or.inl ⟨int_proj_u16_eq hopEq hA, rfl⟩)))
                  (fun hNA => wp_fwd_i64 hJgo fun Jgo hJgo =>
                    wp_let_cmp_eq_imm_split (fun hO => wp_let_zext32_imm (by
                      simp only [wp]
                      exact hJgo _ (Or.inr (Or.inl ⟨int_proj_u16_eq hopEq hO, rfl⟩))))
                      (fun hNO => wp_let_zext32_imm (by
                        simp only [wp]
                        have hX : n.op = NodeOp.xor.toUInt16 := by
                          rcases hop3 with h | h | h
                          · exact absurd (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl)) hNA
                          · exact absurd (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl)) hNO
                          · exact h
                        exact hJgo _ (Or.inr (Or.inr ⟨hX, rfl⟩)))))
          · refine wp_let_cmp_eq_imm_split (fun h => by
              simp only [wp]; exact hJg () (Or.inl (int_proj_u16_eq hopEq h)))
              (fun _ => wp_let_cmp_eq_imm_split (fun h => by
                simp only [wp]; exact hJg () (Or.inr (Or.inl (int_proj_u16_eq hopEq h))))
                (fun _ => wp_let_cmp_eq_imm_split (fun h => by
                  simp only [wp]
                  exact hJg () (Or.inr (Or.inr (Or.inl (int_proj_u16_eq hopEq h)))))
                  (fun _ => wp_let_cmp_eq_imm_split (fun h => by
                    simp only [wp]
                    exact hJg () (Or.inr (Or.inr (Or.inr (int_proj_u16_eq hopEq h)))))
                    (fun _ => ?_))))
            -- Group 4: after `EQ | DISTINCT`
            refine wp_join_grp_mem (ts := []) (fun () => True)
              (fun ⟨⟩ _ => ?_) (fun JafterEq hJafterEq => ?_)
            · -- `if (op >= INT_LE && op <= INT_GT)`
              refine wp_let_cmp_uge_imm_split (fun _ => wp_let_cmp_ule_imm_split (fun _ =>
                wp_bvp_check_int_cmp hIntCmp rfl rfl hprob hwf htyp hp h60 htid hn hsr hkind
                  htmap htmap60 hmPPT fun rc hrc hok => by
                    simp only [wp]; exact hQ.val rc hrc (fun h1 M ρ ht => hok h1 M ρ _ ht))
                (fun _ => by simp only [wp]; exact hret0))
                (fun _ => by simp only [wp]; exact hret0)
            · -- `if (op == EQ || op == DISTINCT)`
              refine wp_join_grp_mem (ts := [])
                (fun () => n.op = NodeOp.eq.toUInt16 ∨ n.op = NodeOp.distinct.toUInt16)
                (fun ⟨⟩ hopED => ?_) (fun Jed hJed => ?_)
              · have ha0Sz : n.a0.toNat < prob.nodes.size := by omega
                obtain ⟨c0, hc0, _, _, _, _, hcsidE⟩ := pv.node_get n.a0.toNat ha0Sz
                have hcsidLt : c0.sortId.toNat < prob.sorts.size := (hwf.1.2 _ ha0Sz c0 hc0).2.1
                obtain ⟨sk0, hsk0, hckE, _⟩ := pv.sort_get c0.sortId.toNat hcsidLt
                refine wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb
                  pv.len_lt (bv64_nodeField_off (off := 12) pv hNodeOff ha0Eq rfl ha0Sz (by decide))
                  (by have := pv.node_bound; omega) fun csid hcsidEq => wp_let_mul_vi
                  (wp_let_add_vv (wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb pv.len_lt
                  (bv64_sortField_off (off := 4) pv hSortOff
                    (by rw [← hcsidE] at hcsidEq; exact hcsidEq) rfl hcsidLt (by decide))
                  (by have := pv.sort_bound; omega) fun ckind hckEq => ?_))))))
                rw [← hckE] at hckEq; dsimp only
                refine wp_join_grp_mem (ts := []) (fun () => True)
                  (fun ⟨⟩ _ => ?_) (fun JafterIntEq hJafterIntEq => ?_)
                · refine wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
                    (bv64_tmap_off4 ha0Eq h0Lt htmap htmap60) (by omega) fun b0 hb0Eq =>
                    wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
                    (bv64_tmap_off4 ha1Eq h1Lt htmap htmap60) (by omega) fun b1 hb1Eq =>
                    wp_let_cmp_eq_imm_ret0 hret0 fun hb0NeBv =>
                    wp_let_cmp_eq_imm_ret0 hret0 fun hb1NeBv => ?_))
                  have hb0Ne := bvp_tmap_ne_none hb0Eq hb0NeBv
                  have hb1Ne := bvp_tmap_ne_none hb1Eq hb1NeBv
                  refine wp_let_cmp_eq_imm_split (fun hCkB => ?_) (fun _ => ?_)
                  · have hk0 := (sortKind_of_u32 hckEq).1 hCkB
                    refine wp_join_grp_mem (ts := [i64])
                      (fun (gop, ()) => (n.op = NodeOp.eq.toUInt16 ∧ gop.toNat = opGateBeq) ∨
                        (n.op = NodeOp.distinct.toUInt16 ∧ gop.toNat = opGateXor))
                      (fun ⟨gop, ⟨⟩⟩ hgop => ?_) (fun Jg hJg => ?_)
                    · refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
                        fun rc hrc hok => ?_
                      simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht => ?_
                      obtain ⟨hL, hO, hW, hA, hB⟩ := hok h1; dsimp only [Arg.val] at hL hO hW hA hB
                      exact bool_core_eq_bool_match hwf htyp hp htid htid32 hn hsr hkind har2
                        hc0 hsk0 hk0 hgop hb0Eq hb1Eq hb0Ne hb1Ne hL hO hW hA hB ht
                    · refine wp_let_cmp_eq_imm_split (fun hE => wp_let_zext32_imm (by
                        simp only [wp]; exact hJg _ (Or.inl ⟨int_proj_u16_eq hopEq hE, rfl⟩)))
                        (fun hNE => wp_let_zext32_imm (by
                          simp only [wp]
                          have hD : n.op = NodeOp.distinct.toUInt16 := hopED.resolve_left fun h =>
                            hNE (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl))
                          exact hJg _ (Or.inr ⟨hD, rfl⟩)))
                  · refine wp_let_cmp_eq_imm_split (fun hCkBv => ?_)
                      (fun _ => by simp only [wp]; exact hJafterEq () trivial)
                    have hk0 := (sortKind_of_u32 hckEq).2.2 hCkBv
                    refine wp_join_grp_mem (ts := [i64])
                      (fun (eqN, ()) => eqN = 0xFFFFFFFF#64 ∨
                        (n.op = NodeOp.eq.toUInt16 ∧ eqN.toNat = bvpNid.toNat) ∨
                        (n.op = NodeOp.distinct.toUInt16 ∧ bvpNid.toNat < u32At progBytes 3 ∧
                         bvpNodeField progBytes bvpNid.toNat 0 = opBNot ∧
                         bvpNodeField progBytes bvpNid.toNat 1 = 1 ∧
                         bvpNodeField progBytes bvpNid.toNat 2 = eqN.toNat))
                      (fun ⟨eqN, ⟨⟩⟩ heqN => ?_) (fun Jeq hJeq => ?_)
                    · refine wp_let_zext32_imm ?_; dsimp only
                      refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
                        fun rc hrc hok => ?_
                      simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht => ?_
                      obtain ⟨hL, hO, hW, hA, hB⟩ := hok h1; dsimp only [Arg.val] at hL hO hW hA hB
                      rcases heqN with rfl | hPair
                      · exact absurd hL bvp_none_lt_absurd
                      · exact bool_core_eq_bv_match hwf htyp hp htid htid32 hn hsr hkind har2
                          hc0 hsk0 hk0 hPair hb0Eq hb1Eq hb0Ne hb1Ne hL hO hW hA hB ht
                    · refine wp_let_cmp_eq_imm_split (fun hE => by
                        simp only [wp]
                        exact hJeq (bvpNid, ()) (Or.inr (Or.inl ⟨int_proj_u16_eq hopEq hE, rfl⟩)))
                        (fun hNE => ?_)
                      have hD : n.op = NodeOp.distinct.toUInt16 := hopED.resolve_left fun h =>
                        hNE (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl))
                      refine wp_let_zext32_imm ?_; dsimp only
                      refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun eqN heqN => ?_
                      simp only [wp]
                      rcases heqN with rfl | ⟨hNL, hNO, hNW, hNA⟩
                      · exact hJeq (0xFFFFFFFF#64, ()) (Or.inl rfl)
                      · dsimp only [Arg.val] at hNL hNO hNW hNA
                        exact hJeq (eqN, ()) (Or.inr (Or.inr ⟨hD, hNL, hNO, hNW, hNA.symm⟩))
                · refine wp_let_cmp_eq_imm_split (fun _ => wp_let_cmp_eq_imm_split (fun _ =>
                    wp_bvp_check_int_cmp hIntCmp rfl rfl hprob hwf htyp hp h60 htid hn hsr hkind
                      htmap htmap60 hmPPT fun rc hrc hok => by
                        simp only [wp]; exact hQ.val rc hrc (fun h1 M ρ ht => hok h1 M ρ _ ht))
                    (fun _ => by simp only [wp]; exact hJafterIntEq () trivial))
                    (fun _ => by simp only [wp]; exact hJafterIntEq () trivial)
              · refine wp_let_cmp_eq_imm_split (fun hE => by
                  simp only [wp]; exact hJed () (Or.inl (int_proj_u16_eq hopEq hE)))
                  (fun _ => wp_let_cmp_eq_imm_split (fun hD => by
                    simp only [wp]; exact hJed () (Or.inr (int_proj_u16_eq hopEq hD)))
                    (fun _ => by simp only [wp]; exact hJafterEq () trivial))
    · -- `if (ar == SC_AR_INLINE0 && (op == BOOL_TRUE || op == BOOL_FALSE))`
      refine wp_let_cmp_eq_imm_split (fun har0C => ?_)
        (fun _ => by simp only [wp]; exact hJafterConst () trivial)
      have har0 := hArIn0 har0C
      refine wp_join_grp_mem (ts := [])
        (fun () => n.op = NodeOp.boolTrue.toUInt16 ∨ n.op = NodeOp.boolFalse.toUInt16)
        (fun ⟨⟩ hopTF => ?_) (fun Jc hJc => ?_)
      · refine wp_join_grp_mem (ts := [i64])
          (fun (bit, ()) => bit.toNat = if n.op = NodeOp.boolTrue.toUInt16 then 1 else 0)
          (fun ⟨bit, ⟨⟩⟩ hbit => ?_) (fun Jb hJb => ?_)
        · refine wp_let_zext32_imm ?_; dsimp only
          refine wp_bvp_match_un hUn rfl rfl rfl rfl hp.valid h60 hmProg fun rc hrc hok => ?_
          simp only [wp]; refine hQ.val rc hrc fun h1 M ρ _ => ?_
          obtain ⟨hL, hO, hW, hA⟩ := hok h1; dsimp only [Arg.val] at hL hO hW hA
          exact bool_core_const_match htyp hp htid htid32 hn hsr hkind har0 hopTF hbit hL hO hW
            hA M ρ _
        · refine wp_let_cmp_eq_imm_split (fun hT => by
            simp only [wp]; have h := int_proj_u16_eq (want := .boolTrue) hopEq hT
            exact hJb (1#64, ()) (by rw [ite_eq_left_iff.mpr (fun hh => absurd h hh)]; rfl))
            (fun hNT => by
              simp only [wp]
              have hne : n.op ≠ NodeOp.boolTrue.toUInt16 := fun h =>
                hNT (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl))
              exact hJb (0#64, ()) (by rw [ite_eq_right_iff.mpr (fun hh => absurd hh hne)]; rfl))
      · refine wp_let_cmp_eq_imm_split (fun hT => by
          simp only [wp]; exact hJc () (Or.inl (int_proj_u16_eq hopEq hT)))
          (fun _ => wp_let_cmp_eq_imm_split (fun hF => by
            simp only [wp]; exact hJc () (Or.inr (int_proj_u16_eq hopEq hF)))
            (fun _ => by simp only [wp]; exact hJafterConst () trivial))
  · -- `if (slot < sc_rd32(prog_ptr, 8ULL) && sc_rd32(vmap_ptr, slot * 4ULL) == tid)`
    refine wp_rd32_var hRd32 rfl hmProg h60 (show (8 : BitVec 64).toNat = 8 from rfl)
      (by omega) fun nvBv hnvBv => ?_
    have hnvEq : nvBv.toNat = u32At progBytes 2 := by rw [hnvBv, ← u32At_eq_rd32Bs progBytes 2]
    dsimp only
    refine wp_let_cmp_ult_split (fun hslotLt => ?_)
      (fun _ => by simp only [wp]; exact hJafterVar () trivial)
    rw [hnvEq] at hslotLt
    have hslotN : slot.toNat < nVars := by rw [hv.1]; exact hslotLt
    have hslotOff4 : (slot * (4 : BitVec 64)).toNat = 4 * slot.toNat := by
      have hlen := hv.2.1; rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    refine wp_let_mul_vi ?_; dsimp only
    refine wp_rd32_var hRd32 rfl hmVmap hvmap60 hslotOff4 (by have := hv.2.1; omega)
      fun vtid hvtidEq => ?_
    dsimp only
    refine wp_let_cmp_eq_split (fun hvEqTid => ?_)
      (fun _ => by simp only [wp]; exact hJafterVar () trivial)
    simp only [wp]; refine hQ.val 1#64 (Or.inr rfl) fun _ M ρ _ => ?_
    rcases hslot with rfl | ⟨hVL, hVO, hVW, hVA⟩
    · have hu : u32At progBytes 2 < 2 ^ 32 := by rw [u32At_eq_rd32Bs]; exact UInt32.toNat_lt _
      rw [show (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 from rfl] at hslotLt; omega
    · rcases hvn with rfl | ⟨hGL, hGO, hGW, hGB, hGA⟩
      · exact absurd hVL bvp_none_lt_absurd
      · dsimp only [Arg.val] at hVL hVO hVW hVA hGL hGO hGW hGB hGA
        have hvm : (rd32Bs vmapBytes (4 * slot.toNat)).toNat = tid.toNat := by
          rw [← hvtidEq, hvEqTid]
        exact bvpNodeMatches_of_vmap_bool hwf htyp hp hv htid htid32 hn hsr hkind hslotN hvm
          hGL hGO hGW hGA.symm hGB hVL hVO hVW hVA.symm M ρ

/-! ## 2. `sc_bvp_check_bv_pred_wp` (`19`) -/

private theorem bv_pred_cmp_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid cmp : Nat} {n c0 : NodeRec} {sr sk0 : SortRec}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline2)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hop : n.op = NodeOp.bvult.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
      n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvuge.toUInt16 ∨
      n.op = NodeOp.bvslt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16 ∨
      n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsge.toUInt16)
    (hInv : (n.op = NodeOp.bvule.toUInt16 ∨ n.op = NodeOp.bvuge.toUInt16 ∨
             n.op = NodeOp.bvsle.toUInt16 ∨ n.op = NodeOp.bvsge.toUInt16) →
      bvpNid < u32At progBytes 3 ∧ bvpNodeField progBytes bvpNid 0 = opBNot ∧
      bvpNodeField progBytes bvpNid 1 = 1 ∧ bvpNodeField progBytes bvpNid 2 = cmp)
    (hNoInv : ¬ (n.op = NodeOp.bvule.toUInt16 ∨ n.op = NodeOp.bvuge.toUInt16 ∨
                 n.op = NodeOp.bvsle.toUInt16 ∨ n.op = NodeOp.bvsge.toUInt16) → cmp = bvpNid)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (hCmp : let swp := n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
                       n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16
            let x := evalBvNode prob M ρ sk0.a.toNat n.a0.toNat
            let y := evalBvNode prob M ρ sk0.a.toNat n.a1.toNat
            let lx := if swp then y else x
            let ry := if swp then x else y
            (NodeOp.bvslt.toUInt16.toNat ≤ n.op.toNat →
              BvpEvalBool nodes assign cmp (lx.slt ry = true)) ∧
            (¬ (NodeOp.bvslt.toUInt16.toNat ≤ n.op.toNat) →
              BvpEvalBool nodes assign cmp (lx.ult ry = true))) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨c0', c1, hc0', hc1, sk0', _, hsk0', _, hmatch⟩ := hbody
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hsk0, Option.some.injEq] at hsk0'; subst hsk0'
  have hty : sk0.kind = .bv ∧ c0.sortId = c1.sortId := by
    rcases hop with h | h | h | h | h | h | h | h <;>
      rw [h, NodeOp.ofUInt16?_toUInt16] at hmatch <;> exact ⟨hmatch.1, hmatch.2.1⟩
  have hu : (UInt32.ofNat tid).toNat = tid := UInt32.toNat_ofNat_of_lt htid32
  refine bvpNodeMatches_bool hn hsr hk ?_
  rcases hop with h | h | h | h | h | h | h | h
  · -- bvult
    have heq := hNoInv (by rw [h]; decide); subst heq
    have hcm := hCmp.2 (by rw [h]; decide)
    have hns : ¬ (n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
        n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16) := by rw [h]; decide
    simp only [hns, ↓reduceIte] at hcm
    have hev := (evalBoolNode_bin_bv hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hty.1 hty.2).2.2
    refine bvpEvalBool_iff_congr hcm ?_
    unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]; rfl
  · -- bvule = ! (y ult x)
    obtain ⟨hL, hO, hW, hA⟩ := hInv (Or.inl h)
    have hcm := hCmp.2 (by rw [h]; decide)
    have hsw : n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
        n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16 := Or.inr (Or.inl h)
    simp only [hsw, ↓reduceIte] at hcm
    have hnot := bvpEvalBool_bnot hp hL hO hW hA hcm
    have hev := (evalBoolNode_bin_bv hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hty.1 hty.2).2.2
    refine bvpEvalBool_iff_congr hnot ?_
    unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
    change ¬ (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat).ult
        (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat) = true ↔
      (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).ule
        (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat) = true
    rw [BitVec.ult_iff_toNat_lt, BitVec.ule_iff_toNat_le]; omega
  · -- bvugt = y ult x
    have heq := hNoInv (by rw [h]; decide); subst heq
    have hcm := hCmp.2 (by rw [h]; decide)
    have hsw : n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
        n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16 := Or.inl h
    simp only [hsw, ↓reduceIte] at hcm
    have hev := (evalBoolNode_bin_bv hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hty.1 hty.2).2.2
    refine bvpEvalBool_iff_congr hcm ?_
    unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]; rfl
  · -- bvuge = ! (x ult y)
    obtain ⟨hL, hO, hW, hA⟩ := hInv (Or.inr (Or.inl h))
    have hcm := hCmp.2 (by rw [h]; decide)
    have hns : ¬ (n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
        n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16) := by rw [h]; decide
    simp only [hns, ↓reduceIte] at hcm
    have hnot := bvpEvalBool_bnot hp hL hO hW hA hcm
    have hev := (evalBoolNode_bin_bv hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hty.1 hty.2).2.2
    refine bvpEvalBool_iff_congr hnot ?_
    unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
    change ¬ (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).ult
        (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat) = true ↔
      (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat).ule
        (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat) = true
    rw [BitVec.ult_iff_toNat_lt, BitVec.ule_iff_toNat_le]; omega
  · -- bvslt
    have heq := hNoInv (by rw [h]; decide); subst heq
    have hcm := hCmp.1 (by rw [h]; decide)
    have hns : ¬ (n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
        n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16) := by rw [h]; decide
    simp only [hns, ↓reduceIte] at hcm
    have hev := (evalBoolNode_bin_bv hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hty.1 hty.2).2.2
    refine bvpEvalBool_iff_congr hcm ?_
    unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]; rfl
  · -- bvsle = ! (y slt x)
    obtain ⟨hL, hO, hW, hA⟩ := hInv (Or.inr (Or.inr (Or.inl h)))
    have hcm := hCmp.1 (by rw [h]; decide)
    have hsw : n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
        n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16 := Or.inr (Or.inr (Or.inr h))
    simp only [hsw, ↓reduceIte] at hcm
    have hnot := bvpEvalBool_bnot hp hL hO hW hA hcm
    have hev := (evalBoolNode_bin_bv hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hty.1 hty.2).2.2
    refine bvpEvalBool_iff_congr hnot ?_
    unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
    change ¬ (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat).slt
        (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat) = true ↔
      (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).sle
        (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat) = true
    rw [BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le]; omega
  · -- bvsgt = y slt x
    have heq := hNoInv (by rw [h]; decide); subst heq
    have hcm := hCmp.1 (by rw [h]; decide)
    have hsw : n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
        n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16 := Or.inr (Or.inr (Or.inl h))
    simp only [hsw, ↓reduceIte] at hcm
    have hev := (evalBoolNode_bin_bv hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hty.1 hty.2).2.2
    refine bvpEvalBool_iff_congr hcm ?_
    unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]; rfl
  · -- bvsge = ! (x slt y)
    obtain ⟨hL, hO, hW, hA⟩ := hInv (Or.inr (Or.inr (Or.inr h)))
    have hcm := hCmp.1 (by rw [h]; decide)
    have hns : ¬ (n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
        n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16) := by rw [h]; decide
    simp only [hns, ↓reduceIte] at hcm
    have hnot := bvpEvalBool_bnot hp hL hO hW hA hcm
    have hev := (evalBoolNode_bin_bv hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hty.1 hty.2).2.2
    refine bvpEvalBool_iff_congr hnot ?_
    unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
    change ¬ (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).slt
        (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat) = true ↔
      (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat).sle
        (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat) = true
    rw [BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le]; omega

private theorem bv_pred_sadd_ssub_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid g0 g1 w0 sx sy sx2 srN res b0 b1 : Nat} {n c0 : NodeRec} {sr sk0 : SortRec}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline2)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hPair : (n.op = NodeOp.bvsaddo.toUInt16 ∧ w0 = opGateBeq) ∨
      (n.op = NodeOp.bvssubo.toUInt16 ∧ w0 = opGateXor))
    (hb0E : b0 = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hb1E : b1 = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hb1Ne : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hNL : bvpNid < u32At progBytes 3) (hNO : bvpNodeField progBytes bvpNid 0 = opGateAnd)
    (hNW : bvpNodeField progBytes bvpNid 1 = 1) (hNA : bvpNodeField progBytes bvpNid 2 = g0)
    (hNB : bvpNodeField progBytes bvpNid 3 = g1)
    (h0L : g0 < u32At progBytes 3) (h0O : bvpNodeField progBytes g0 0 = w0)
    (h0W : bvpNodeField progBytes g0 1 = 1) (h0A : bvpNodeField progBytes g0 2 = sx)
    (h0B : bvpNodeField progBytes g0 3 = sy)
    (h1L : g1 < u32At progBytes 3) (h1O : bvpNodeField progBytes g1 0 = opGateXor)
    (h1W : bvpNodeField progBytes g1 1 = 1) (h1A : bvpNodeField progBytes g1 2 = sx2)
    (h1B : bvpNodeField progBytes g1 3 = srN)
    (hsxL : sx < u32At progBytes 3) (hsxO : bvpNodeField progBytes sx 0 = opGetLsbD)
    (hsxW : bvpNodeField progBytes sx 1 = 1) (hsxA : bvpNodeField progBytes sx 2 = b0)
    (hsxB : bvpNodeField progBytes sx 3 = sk0.a.toNat - 1)
    (hsyL : sy < u32At progBytes 3) (hsyO : bvpNodeField progBytes sy 0 = opGetLsbD)
    (hsyW : bvpNodeField progBytes sy 1 = 1) (hsyA : bvpNodeField progBytes sy 2 = b1)
    (hsyB : bvpNodeField progBytes sy 3 = sk0.a.toNat - 1)
    (hsx2L : sx2 < u32At progBytes 3) (hsx2O : bvpNodeField progBytes sx2 0 = opGetLsbD)
    (hsx2W : bvpNodeField progBytes sx2 1 = 1) (hsx2A : bvpNodeField progBytes sx2 2 = b0)
    (hsx2B : bvpNodeField progBytes sx2 3 = sk0.a.toNat - 1)
    (hsrL : srN < u32At progBytes 3) (hsrO : bvpNodeField progBytes srN 0 = opGetLsbD)
    (hsrW : bvpNodeField progBytes srN 1 = 1) (hsrA : bvpNodeField progBytes srN 2 = res)
    (hsrB : bvpNodeField progBytes srN 3 = sk0.a.toNat - 1)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid)
    (hRes : BvpEvalBv nodes assign res sk0.a.toNat
      (if n.op = NodeOp.bvsaddo.toUInt16 then
        evalBvNode prob M ρ sk0.a.toNat n.a0.toNat + evalBvNode prob M ρ sk0.a.toNat n.a1.toNat
       else
        evalBvNode prob M ρ sk0.a.toNat n.a0.toNat - evalBvNode prob M ρ sk0.a.toNat n.a1.toNat)) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨h0Lt, h1Lt⟩ := prob_child_lt_inline2 hwf hlt hn har
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨c0', c1, hc0', hc1, sk0', _, hsk0', _, hmatch⟩ := hbody
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hsk0, Option.some.injEq] at hsk0'; subst hsk0'
  have hty : sk0.kind = .bv ∧ c0.sortId = c1.sortId := by
    rcases hPair with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h, NodeOp.ofUInt16?_toUInt16] at hmatch <;>
      exact ⟨hmatch.1, hmatch.2.1⟩
  obtain ⟨hwPos, _⟩ := resolveSort_bv_of_dagWf hwf hsk0 hty.1
  have hbv0 := artTmapValid_bv ht h0Lt hb0Ne hc0 hsk0 hty.1
  have hbv1 := artTmapValid_bv ht h1Lt hb1Ne hc1 (by rw [← hty.2]; exact hsk0) hty.1
  rw [← hb0E] at hbv0; rw [← hb1E] at hbv1
  have hesx := bvpEvalBool_getLsbD hp hsxL hsxO hsxW hsxA hsxB hbv0
  have hesy := bvpEvalBool_getLsbD hp hsyL hsyO hsyW hsyA hsyB hbv1
  have hesx2 := bvpEvalBool_getLsbD hp hsx2L hsx2O hsx2W hsx2A hsx2B hbv0
  have hesr := bvpEvalBool_getLsbD hp hsrL hsrO hsrW hsrA hsrB hRes
  have hg1 := (bvpEvalBool_gate hp h1L h1O h1W h1A h1B hesx2 hesr).2.2.1 rfl
  have hu : (UInt32.ofNat tid).toNat = tid := UInt32.toNat_ofNat_of_lt htid32
  refine bvpNodeMatches_bool hn hsr hk ?_
  rcases hPair with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · have hg0 := (bvpEvalBool_gate hp h0L h0O h0W h0A h0B hesx hesy).2.2.2 rfl
    have hand := (bvpEvalBool_gate hp hNL hNO hNW hNA hNB hg0 hg1).1 rfl
    have hev := (evalBoolNode_bin_bv hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hty.1 hty.2).2.2
    refine bvpEvalBool_iff_congr hand ?_
    unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte, h, ↓reduceIte]
    change (((evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).getLsbD (sk0.a.toNat - 1) = true ↔
             (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat).getLsbD (sk0.a.toNat - 1) = true) ∧
            Core.smtXor
              ((evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).getLsbD (sk0.a.toNat - 1) = true)
              ((evalBvNode prob M ρ sk0.a.toNat n.a0.toNat +
                evalBvNode prob M ρ sk0.a.toNat n.a1.toNat).getLsbD (sk0.a.toNat - 1) = true)) ↔
      (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).saddOverflow
        (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat) = true
    rw [bv_saddOverflow_eq_msb hwPos]; unfold Core.smtXor
    cases (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).getLsbD (sk0.a.toNat - 1) <;>
    cases (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat).getLsbD (sk0.a.toNat - 1) <;>
    cases (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat +
      evalBvNode prob M ρ sk0.a.toNat n.a1.toNat).getLsbD (sk0.a.toNat - 1) <;> simp
  · have hg0 := (bvpEvalBool_gate hp h0L h0O h0W h0A h0B hesx hesy).2.2.1 rfl
    have hand := (bvpEvalBool_gate hp hNL hNO hNW hNA hNB hg0 hg1).1 rfl
    have hev := (evalBoolNode_bin_bv hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hty.1 hty.2).2.2
    refine bvpEvalBool_iff_congr hand ?_
    have hne : n.op ≠ NodeOp.bvsaddo.toUInt16 := by rw [h]; decide
    unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]
    simp only [↓reduceDIte, ite_eq_right_iff.mpr (fun hh => absurd hh hne)]
    change (Core.smtXor
              ((evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).getLsbD (sk0.a.toNat - 1) = true)
              ((evalBvNode prob M ρ sk0.a.toNat n.a1.toNat).getLsbD (sk0.a.toNat - 1) = true) ∧
            Core.smtXor
              ((evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).getLsbD (sk0.a.toNat - 1) = true)
              ((evalBvNode prob M ρ sk0.a.toNat n.a0.toNat -
                evalBvNode prob M ρ sk0.a.toNat n.a1.toNat).getLsbD (sk0.a.toNat - 1) = true)) ↔
      (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).ssubOverflow
        (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat) = true
    rw [bv_ssubOverflow_eq_msb hwPos]; unfold Core.smtXor
    cases (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).getLsbD (sk0.a.toNat - 1) <;>
    cases (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat).getLsbD (sk0.a.toNat - 1) <;>
    cases (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat -
      evalBvNode prob M ρ sk0.a.toNat n.a1.toNat).getLsbD (sk0.a.toNat - 1) <;> simp

private theorem bv_pred_mulo_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid eq hi rhs prod ex ey : Nat} {n c0 : NodeRec} {sr sk0 : SortRec}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline2)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hop : n.op = NodeOp.bvumulo.toUInt16 ∨ n.op = NodeOp.bvsmulo.toUInt16)
    (hNL : bvpNid < u32At progBytes 3) (hNO : bvpNodeField progBytes bvpNid 0 = opBNot)
    (hNW : bvpNodeField progBytes bvpNid 1 = 1) (hNA : bvpNodeField progBytes bvpNid 2 = eq)
    (hEL : eq < u32At progBytes 3) (hEO : bvpNodeField progBytes eq 0 = opEq)
    (hEW : bvpNodeField progBytes eq 1 = 1) (hEA : bvpNodeField progBytes eq 2 = hi)
    (hEB : bvpNodeField progBytes eq 3 = rhs)
    (hHL : hi < u32At progBytes 3) (hHO : bvpNodeField progBytes hi 0 = opExtract)
    (hHW : bvpNodeField progBytes hi 1 = sk0.a.toNat)
    (hHA : bvpNodeField progBytes hi 2 = sk0.a.toNat)
    (hHB : bvpNodeField progBytes hi 3 = prod)
    (hPL : prod < u32At progBytes 3) (hPO : bvpNodeField progBytes prod 0 = opMul)
    (hPW : bvpNodeField progBytes prod 1 = sk0.a.toNat + sk0.a.toNat)
    (hPA : bvpNodeField progBytes prod 2 = ex) (hPB : bvpNodeField progBytes prod 3 = ey)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (hex : BvpEvalBv nodes assign ex (sk0.a.toNat + sk0.a.toNat)
      (if n.op = NodeOp.bvsmulo.toUInt16 then
        BitVec.signExtend (sk0.a.toNat + sk0.a.toNat) (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat)
       else
        BitVec.zeroExtend (sk0.a.toNat + sk0.a.toNat) (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat)))
    (hey : BvpEvalBv nodes assign ey (sk0.a.toNat + sk0.a.toNat)
      (if n.op = NodeOp.bvsmulo.toUInt16 then
        BitVec.signExtend (sk0.a.toNat + sk0.a.toNat) (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat)
       else
        BitVec.zeroExtend (sk0.a.toNat + sk0.a.toNat) (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat)))
    (hrhs : (n.op = NodeOp.bvumulo.toUInt16 →
        BvpEvalBv nodes assign rhs sk0.a.toNat (0#(sk0.a.toNat))) ∧
      (n.op = NodeOp.bvsmulo.toUInt16 →
        have hrep : sk0.a.toNat = 1 * sk0.a.toNat := (Nat.one_mul _).symm
        BvpEvalBv nodes assign rhs sk0.a.toNat
          (hrep ▸ BitVec.replicate sk0.a.toNat
            (BitVec.extractLsb' (sk0.a.toNat - 1) 1
              (BitVec.signExtend (sk0.a.toNat + sk0.a.toNat)
                  (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat) *
               BitVec.signExtend (sk0.a.toNat + sk0.a.toNat)
                  (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat)))))) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨c0', c1, hc0', hc1, sk0', _, hsk0', _, hmatch⟩ := hbody
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hsk0, Option.some.injEq] at hsk0'; subst hsk0'
  have hty : sk0.kind = .bv ∧ c0.sortId = c1.sortId := by
    rcases hop with h | h <;> rw [h, NodeOp.ofUInt16?_toUInt16] at hmatch <;>
      exact ⟨hmatch.1, hmatch.2.1⟩
  obtain ⟨hwPos, _⟩ := resolveSort_bv_of_dagWf hwf hsk0 hty.1
  have hprod := (bvpEvalBv_bin hp hPL hPO hPW hPA hPB hex hey).2.2.2.2.1 rfl
  have hhi := bvpEvalBv_extract hp hHL hHO hHW hHA hHB hprod
  have hu : (UInt32.ofNat tid).toNat = tid := UInt32.toNat_ofNat_of_lt htid32
  refine bvpNodeMatches_bool hn hsr hk ?_
  rcases hop with h | h
  · have hne : n.op ≠ NodeOp.bvsmulo.toUInt16 := by rw [h]; decide
    simp only [ite_eq_right_iff.mpr (fun hh => absurd hh hne)] at hhi
    have heq := (bvpEvalBool_pred hp hEL hEO hEW hEA hEB hhi (hrhs.1 h)).1 rfl
    have hnot := bvpEvalBool_bnot hp hNL hNO hNW hNA heq
    have hev := (evalBoolNode_bin_bv hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hty.1 hty.2).2.2
    refine bvpEvalBool_iff_congr hnot ?_
    unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
    change _ ↔ (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).umulOverflow
        (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat) = true
    rw [bv_umulOverflow_eq_hi]; simp
  · simp only [h, ↓reduceIte] at hhi
    have heq := (bvpEvalBool_pred hp hEL hEO hEW hEA hEB hhi (hrhs.2 h)).1 rfl
    have hnot := bvpEvalBool_bnot hp hNL hNO hNW hNA heq
    have hev := (evalBoolNode_bin_bv hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hty.1 hty.2).2.2
    refine bvpEvalBool_iff_congr hnot ?_
    unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
    change _ ↔ (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).smulOverflow
        (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat) = true
    rw [bv_smulOverflow_eq_hi hwPos]; simp

private theorem bv_pred_ext_eval_cast {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {nid b w1 w2 ks : Nat} {sgn : Prop} [Decidable sgn] {v : BitVec w2}
    (hw : w1 = w2) (hks : ks = 2 * w2 + if sgn then 1 else 0)
    (hb : BvpEvalBv nodes assign b w2 v)
    (hext : ∀ u : BitVec w1, BvpEvalBv nodes assign b w1 u →
      BvpEvalBv nodes assign nid (w1 + ks / 2)
        (if ks % 2 = 1 then BitVec.signExtend (w1 + ks / 2) u
         else BitVec.zeroExtend (w1 + ks / 2) u)) :
    BvpEvalBv nodes assign nid (w2 + w2)
      (if sgn then BitVec.signExtend (w2 + w2) v else BitVec.zeroExtend (w2 + w2) v) := by
  subst hw
  have h1 := hext v hb
  have hd : ks / 2 = w1 := by rw [hks]; split <;> omega
  have hm : ks % 2 = if sgn then 1 else 0 := by rw [hks]; split <;> omega
  have hfn : ∀ d m : Nat, d = w1 → m = (if sgn then 1 else 0) →
      BvpEvalBv nodes assign nid (w1 + d)
        (if m = 1 then BitVec.signExtend (w1 + d) v else BitVec.zeroExtend (w1 + d) v) →
      BvpEvalBv nodes assign nid (w1 + w1)
        (if sgn then BitVec.signExtend (w1 + w1) v else BitVec.zeroExtend (w1 + w1) v) := by
    rintro _ _ rfl rfl h; by_cases hs : sgn <;> simp [hs] at h ⊢ <;> exact h
  exact hfn _ _ hd hm h1

private theorem bv_pred_usubo_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid b0 b1 : Nat} {n c0 : NodeRec} {sr sk0 : SortRec}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline2) (hop : n.op = NodeOp.bvusubo.toUInt16)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hb0E : b0 = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hb1E : b1 = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hb1Ne : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hL : bvpNid < u32At progBytes 3) (hO : bvpNodeField progBytes bvpNid 0 = opUlt)
    (hW : bvpNodeField progBytes bvpNid 1 = 1) (hA : bvpNodeField progBytes bvpNid 2 = b0)
    (hB : bvpNodeField progBytes bvpNid 3 = b1)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨h0Lt, h1Lt⟩ := prob_child_lt_inline2 hwf hlt hn har
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'; rw [har] at hbody
  obtain ⟨c0', c1, hc0', hc1, sk0', _, hsk0', _, hm⟩ := hbody
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hsk0, Option.some.injEq] at hsk0'; subst hsk0'
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hm
  have hbv0 := artTmapValid_bv ht h0Lt hb0Ne hc0 hsk0 hm.1
  have hbv1 := artTmapValid_bv ht h1Lt hb1Ne hc1 (by rw [← hm.2.1]; exact hsk0) hm.1
  rw [← hb0E] at hbv0; rw [← hb1E] at hbv1
  have hult := (bvpEvalBool_pred hp hL hO hW hA hB hbv0 hbv1).2 rfl
  have hu : (UInt32.ofNat tid).toNat = tid := UInt32.toNat_ofNat_of_lt htid32
  have hev := (evalBoolNode_bin_bv hwf htyp M ρ (tid := UInt32.ofNat tid)
    (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har hop rfl
    hc0 hc1 hsk0 hm.1 hm.2.1).2.2
  refine bvpNodeMatches_bool hn hsr hk (bvpEvalBool_iff_congr hult ?_)
  unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
  change _ ↔ (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).usubOverflow
      (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat) = true
  rw [bv_usubOverflow_eq_ult]

private theorem bv_pred_uaddo_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid s b0 b1 : Nat} {n c0 : NodeRec} {sr sk0 : SortRec}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline2) (hop : n.op = NodeOp.bvuaddo.toUInt16)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hb0E : b0 = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hb1E : b1 = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hb1Ne : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hUL : bvpNid < u32At progBytes 3) (hUO : bvpNodeField progBytes bvpNid 0 = opUlt)
    (hUW : bvpNodeField progBytes bvpNid 1 = 1) (hUA : bvpNodeField progBytes bvpNid 2 = s)
    (hUB : bvpNodeField progBytes bvpNid 3 = b0)
    (hSL : s < u32At progBytes 3) (hSO : bvpNodeField progBytes s 0 = opAdd)
    (hSW : bvpNodeField progBytes s 1 = sk0.a.toNat)
    (hSA : bvpNodeField progBytes s 2 = b0) (hSB : bvpNodeField progBytes s 3 = b1)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨h0Lt, h1Lt⟩ := prob_child_lt_inline2 hwf hlt hn har
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'; rw [har] at hbody
  obtain ⟨c0', c1, hc0', hc1, sk0', _, hsk0', _, hm⟩ := hbody
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hsk0, Option.some.injEq] at hsk0'; subst hsk0'
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hm
  have hbv0 := artTmapValid_bv ht h0Lt hb0Ne hc0 hsk0 hm.1
  have hbv1 := artTmapValid_bv ht h1Lt hb1Ne hc1 (by rw [← hm.2.1]; exact hsk0) hm.1
  rw [← hb0E] at hbv0; rw [← hb1E] at hbv1
  have hadd := (bvpEvalBv_bin hp hSL hSO hSW hSA hSB hbv0 hbv1).2.2.2.1 rfl
  have hult := (bvpEvalBool_pred hp hUL hUO hUW hUA hUB hadd hbv0).2 rfl
  have hu : (UInt32.ofNat tid).toNat = tid := UInt32.toNat_ofNat_of_lt htid32
  have hev := (evalBoolNode_bin_bv hwf htyp M ρ (tid := UInt32.ofNat tid)
    (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har hop rfl
    hc0 hc1 hsk0 hm.1 hm.2.1).2.2
  refine bvpNodeMatches_bool hn hsr hk (bvpEvalBool_iff_congr hult ?_)
  unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
  change _ ↔ (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).uaddOverflow
      (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat) = true
  rw [bv_uaddOverflow_eq_ult]

private theorem bv_pred_sdivo_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid e1 e2 im ao b0 b1 w : Nat} {n c0 : NodeRec} {sr sk0 : SortRec}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline2) (hop : n.op = NodeOp.bvsdivo.toUInt16)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hwEq : w = sk0.a.toNat)
    (hb0E : b0 = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hb1E : b1 = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hb1Ne : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hAL : bvpNid < u32At progBytes 3) (hAO : bvpNodeField progBytes bvpNid 0 = opGateAnd)
    (hAW : bvpNodeField progBytes bvpNid 1 = 1) (hAA : bvpNodeField progBytes bvpNid 2 = e1)
    (hAB : bvpNodeField progBytes bvpNid 3 = e2)
    (h1L : e1 < u32At progBytes 3) (h1O : bvpNodeField progBytes e1 0 = opEq)
    (h1W : bvpNodeField progBytes e1 1 = 1) (h1A : bvpNodeField progBytes e1 2 = b0)
    (h1B : bvpNodeField progBytes e1 3 = im)
    (h2L : e2 < u32At progBytes 3) (h2O : bvpNodeField progBytes e2 0 = opEq)
    (h2W : bvpNodeField progBytes e2 1 = 1) (h2A : bvpNodeField progBytes e2 2 = b1)
    (h2B : bvpNodeField progBytes e2 3 = ao)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid)
    (himV : BvpEvalBv nodes assign im w (BitVec.intMin w))
    (haoV : BvpEvalBv nodes assign ao w (BitVec.allOnes w)) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨h0Lt, h1Lt⟩ := prob_child_lt_inline2 hwf hlt hn har
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'; rw [har] at hbody
  obtain ⟨c0', c1, hc0', hc1, sk0', _, hsk0', _, hm⟩ := hbody
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hsk0, Option.some.injEq] at hsk0'; subst hsk0'
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hm
  obtain ⟨hwPos, _⟩ := resolveSort_bv_of_dagWf hwf hsk0 hm.1
  have hbv0 := artTmapValid_bv ht h0Lt hb0Ne hc0 hsk0 hm.1
  have hbv1 := artTmapValid_bv ht h1Lt hb1Ne hc1 (by rw [← hm.2.1]; exact hsk0) hm.1
  rw [← hb0E] at hbv0; rw [← hb1E] at hbv1
  subst hwEq
  have heq1 := (bvpEvalBool_pred hp h1L h1O h1W h1A h1B hbv0 himV).1 rfl
  have heq2 := (bvpEvalBool_pred hp h2L h2O h2W h2A h2B hbv1 haoV).1 rfl
  have hand := (bvpEvalBool_gate hp hAL hAO hAW hAA hAB heq1 heq2).1 rfl
  have hu : (UInt32.ofNat tid).toNat = tid := UInt32.toNat_ofNat_of_lt htid32
  have hev := (evalBoolNode_bin_bv hwf htyp M ρ (tid := UInt32.ofNat tid)
    (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har hop rfl
    hc0 hc1 hsk0 hm.1 hm.2.1).2.2
  refine bvpNodeMatches_bool hn hsr hk (bvpEvalBool_iff_congr hand ?_)
  unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
  change _ ↔ (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat).sdivOverflow
      (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat) = true
  rw [bv_sdivOverflow_eq hwPos]; simp

private theorem bv_pred_nego_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid im b0 w : Nat} {n c0 : NodeRec} {sr sk0 : SortRec}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline1) (hop : n.op = NodeOp.bvnego.toUInt16)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hwEq : w = sk0.a.toNat)
    (hb0E : b0 = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hEL : bvpNid < u32At progBytes 3) (hEO : bvpNodeField progBytes bvpNid 0 = opEq)
    (hEW : bvpNodeField progBytes bvpNid 1 = 1) (hEA : bvpNodeField progBytes bvpNid 2 = b0)
    (hEB : bvpNodeField progBytes bvpNid 3 = im)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid)
    (himV : BvpEvalBv nodes assign im w (BitVec.intMin w)) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  have hu : (UInt32.ofNat tid).toNat = tid := UInt32.toNat_ofNat_of_lt htid32
  obtain ⟨h0Lt, c0', hc0', sk0', hsk0', hk0, hwPos, hev⟩ := evalBoolNode_bvnego_iff hwf htyp M ρ
    (tid := UInt32.ofNat tid) (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har hop
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hsk0, Option.some.injEq] at hsk0'; subst hsk0'
  rw [hu] at h0Lt
  have hbv0 := artTmapValid_bv ht h0Lt hb0Ne hc0 hsk0 hk0
  rw [← hb0E] at hbv0; subst hwEq
  have heq := (bvpEvalBool_pred hp hEL hEO hEW hEA hEB hbv0 himV).1 rfl
  refine bvpNodeMatches_bool hn hsr hk (bvpEvalBool_iff_congr heq (Iff.trans ?_ hev.symm))
  rw [bv_negOverflow_eq_intMin hwPos]; simp

private def IsBvPredPairOp (op : UInt16) : Prop :=
  op = NodeOp.bvult.toUInt16 ∨ op = NodeOp.bvule.toUInt16 ∨
  op = NodeOp.bvugt.toUInt16 ∨ op = NodeOp.bvuge.toUInt16 ∨
  op = NodeOp.bvslt.toUInt16 ∨ op = NodeOp.bvsle.toUInt16 ∨
  op = NodeOp.bvsgt.toUInt16 ∨ op = NodeOp.bvsge.toUInt16 ∨
  op = NodeOp.bvsaddo.toUInt16 ∨ op = NodeOp.bvssubo.toUInt16 ∨
  op = NodeOp.bvumulo.toUInt16 ∨ op = NodeOp.bvsmulo.toUInt16

private theorem bv_pred_c0_bv_pair {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {tmapBytes : List UInt8} {nodes : BinTree ProgNode}
    {tid b0 b1 : Nat} {n c0 : NodeRec} {sr sk0 : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (har : n.ar = .inline2)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hb0E : b0 = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hb1E : b1 = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hb1Ne : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hop : IsBvPredPairOp n.op)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid) :
    0 < sk0.a.toNat ∧
    BvpEvalBv nodes assign b0 sk0.a.toNat (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat) ∧
    BvpEvalBv nodes assign b1 sk0.a.toNat (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat) := by
  obtain ⟨h0Lt, h1Lt⟩ := prob_child_lt_inline2 hwf hlt hn har
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'; rw [har] at hbody
  obtain ⟨c0', c1, hc0', hc1, sk0', _, hsk0', _, hm⟩ := hbody
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hsk0, Option.some.injEq] at hsk0'; subst hsk0'
  have hty : sk0.kind = .bv ∧ c0.sortId = c1.sortId := by
    rcases hop with h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h, NodeOp.ofUInt16?_toUInt16] at hm <;> exact ⟨hm.1, hm.2.1⟩
  have h0 := artTmapValid_bv ht h0Lt hb0Ne hc0 hsk0 hty.1
  have h1 := artTmapValid_bv ht h1Lt hb1Ne hc1 (by rw [← hty.2]; exact hsk0) hty.1
  rw [← hb0E] at h0; rw [← hb1E] at h1
  exact ⟨(resolveSort_bv_of_dagWf hwf hsk0 hty.1).1, h0, h1⟩

private theorem bv_pred_const_cast {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {nid w1 w2 : Nat} {f : (w : Nat) → BitVec w} (hw : w1 = w2)
    (h : BvpEvalBv nodes assign nid w1 (f w1)) : BvpEvalBv nodes assign nid w2 (f w2) := by
  subst hw; exact h

private theorem bv_pred_smulo_rhs_ok {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {rhs lmsb prod w : Nat} {vp : BitVec (w + w)} {assign : BVExpr.Assignment}
    (hpV : BvpEvalBv nodes assign prod (w + w) vp)
    (hLL : lmsb < u32At progBytes 3) (hLO : bvpNodeField progBytes lmsb 0 = opExtract)
    (hLW : bvpNodeField progBytes lmsb 1 = 1) (hLA : bvpNodeField progBytes lmsb 2 = w - 1)
    (hLB : bvpNodeField progBytes lmsb 3 = prod)
    (hlOk : (w = 1 ∧ lmsb = rhs) ∨
      (rhs < u32At progBytes 3 ∧ bvpNodeField progBytes rhs 0 = opReplicate ∧
       bvpNodeField progBytes rhs 1 = w ∧ bvpNodeField progBytes rhs 2 = lmsb ∧
       bvpNodeField progBytes rhs 3 = w)) :
    have hrep : w = 1 * w := (Nat.one_mul _).symm
    BvpEvalBv nodes assign rhs w (hrep ▸ BitVec.replicate w (BitVec.extractLsb' (w - 1) 1 vp)) := by
  intro hrep
  have hlV := bvpEvalBv_extract hp hLL hLO hLW hLA hLB hpV
  rcases hlOk with ⟨hw1, hEq⟩ | ⟨hRL, hRO, hRW, hRA, hRB⟩
  · rw [hEq] at hlV; subst hw1; simpa [BitVec.replicate] using hlV
  · exact bvpEvalBv_replicate hp hRL hRO hRW hRA hRB hrep hlV

private theorem bv_pred_ssubo_sub_eval {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {res ny b0 b1 w w' : Nat} {v0 v1 : BitVec w} {assign : BVExpr.Assignment}
    (hw : w' = w) (hRL : res < u32At progBytes 3) (hRO : bvpNodeField progBytes res 0 = opAdd)
    (hRW : bvpNodeField progBytes res 1 = w) (hRA : bvpNodeField progBytes res 2 = b0)
    (hRB : bvpNodeField progBytes res 3 = ny)
    (hb0 : BvpEvalBv nodes assign b0 w v0) (hb1 : BvpEvalBv nodes assign b1 w v1)
    (hneg : ∀ u : BitVec w', BvpEvalBv nodes assign b1 w' u →
      BvpEvalBv nodes assign ny w' (-u)) :
    BvpEvalBv nodes assign res w (v0 - v1) := by
  subst hw
  have hadd := (bvpEvalBv_bin hp hRL hRO hRW hRA hRB hb0 (hneg v1 hb1)).2.2.2.1 rfl
  rwa [← BitVec.sub_eq_add_neg] at hadd

private theorem bv_pred_w_sub1 {w : BitVec 64} {wn : Nat} (hw : w.toNat = wn) (hpos : 0 < wn) :
    (w - (1 : BitVec 64)).toNat = wn - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
    rw [hw, show (1 : BitVec 64).toNat = 1 from rfl]; omega)),
    hw, show (1 : BitVec 64).toNat = 1 from rfl]

private theorem wp_or4_flag {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {J : Cont [i64]} {opBv : BitVec 64} {op : UInt16} {o1 o2 o3 o4 : NodeOp}
    (hopEq : opBv.toNat = op.toNat)
    (hJ : ∀ xs, (match xs with
      | (f, ()) =>
        (f = 1#64 ∧ (op = o1.toUInt16 ∨ op = o2.toUInt16 ∨ op = o3.toUInt16 ∨ op = o4.toUInt16)) ∨
        (f = 0#64 ∧ ¬ (op = o1.toUInt16 ∨ op = o2.toUInt16 ∨ op = o3.toUInt16 ∨
          op = o4.toUInt16))) → J xs m) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
               args := (Arg.var opBv, Arg.imm (BitVec.ofNat 64 o1.toUInt16.toNat), ()) } fun p =>
        .jnz (Arg.var p.fst) (.jump (J, ()).fst (Arg.imm 1#64, ()))
          (.let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
                   args := (Arg.var opBv, Arg.imm (BitVec.ofNat 64 o2.toUInt16.toNat), ()) }
            fun p =>
            .jnz (Arg.var p.fst) (.jump (J, ()).fst (Arg.imm 1#64, ()))
              (.let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
                       args := (Arg.var opBv, Arg.imm (BitVec.ofNat 64 o3.toUInt16.toNat), ()) }
                fun p =>
                .jnz (Arg.var p.fst) (.jump (J, ()).fst (Arg.imm 1#64, ()))
                  (.let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
                           args := (Arg.var opBv, Arg.imm (BitVec.ofNat 64 o4.toUInt16.toNat), ()) }
                    fun p =>
                    .jnz (Arg.var p.fst) (.jump (J, ()).fst (Arg.imm 1#64, ()))
                      (.jump (J, ()).fst (Arg.imm 0#64, ())))))) m :=
  wp_let_cmp_eq_imm_split (fun h => by
    simp only [wp]; exact hJ (1#64, ()) (Or.inl ⟨rfl, Or.inl (int_proj_u16_eq hopEq h)⟩))
    (fun hN1 => wp_let_cmp_eq_imm_split (fun h => by
      simp only [wp]
      exact hJ (1#64, ()) (Or.inl ⟨rfl, Or.inr (Or.inl (int_proj_u16_eq hopEq h))⟩))
      (fun hN2 => wp_let_cmp_eq_imm_split (fun h => by
        simp only [wp]
        exact hJ (1#64, ()) (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl (int_proj_u16_eq hopEq h)))⟩))
        (fun hN3 => wp_let_cmp_eq_imm_split (fun h => by
          simp only [wp]
          exact hJ (1#64, ()) (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (int_proj_u16_eq hopEq h)))⟩))
          (fun hN4 => by
            simp only [wp]; exact hJ (0#64, ()) (Or.inr ⟨rfl, fun h => by
              rcases h with h | h | h | h
              · exact hN1 (BitVec.eq_of_toNat_eq (by
                  rw [hopEq, h, BitVec.toNat_ofNat]
                  exact (Nat.mod_eq_of_lt (by have := UInt16.toNat_lt o1.toUInt16; omega)).symm))
              · exact hN2 (BitVec.eq_of_toNat_eq (by
                  rw [hopEq, h, BitVec.toNat_ofNat]
                  exact (Nat.mod_eq_of_lt (by have := UInt16.toNat_lt o2.toUInt16; omega)).symm))
              · exact hN3 (BitVec.eq_of_toNat_eq (by
                  rw [hopEq, h, BitVec.toNat_ofNat]
                  exact (Nat.mod_eq_of_lt (by have := UInt16.toNat_lt o3.toUInt16; omega)).symm))
              · exact hN4 (BitVec.eq_of_toNat_eq (by
                  rw [hopEq, h, BitVec.toNat_ofNat]
                  exact (Nat.mod_eq_of_lt
                    (by have := UInt16.toNat_lt o4.toUInt16; omega)).symm))⟩)))))

private theorem bv_pred_sadd_ssub_wp_finish {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid b0 b1 : Nat} {w g0 g1 w0 sx sy sx2 srN res : BitVec 64}
    {n c0 : NodeRec} {sr sk0 : SortRec}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline2) (hc0 : prob.nodes[n.a0.toNat]? = some c0)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0) (hwEq : w.toNat = sk0.a.toNat)
    (hop12 : IsBvPredPairOp n.op)
    (hw0 : (n.op = NodeOp.bvsaddo.toUInt16 ∧ w0.toNat = opGateBeq) ∨
      (n.op = NodeOp.bvssubo.toUInt16 ∧ w0.toNat = opGateXor))
    (hb0E : b0 = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hb1E : b1 = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hb1Ne : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hg0 : g0 = 0xFFFFFFFF#64 ∨ (bvpNid < u32At progBytes 3 ∧
      bvpNodeField progBytes bvpNid 0 = opGateAnd ∧ bvpNodeField progBytes bvpNid 1 = 1 ∧
      g0.toNat = bvpNodeField progBytes bvpNid 2))
    (hg1 : g1 = 0xFFFFFFFF#64 ∨ (bvpNid < u32At progBytes 3 ∧
      bvpNodeField progBytes bvpNid 0 = opGateAnd ∧ bvpNodeField progBytes bvpNid 1 = 1 ∧
      g1.toNat = bvpNodeField progBytes bvpNid 3))
    (hsx : sx = 0xFFFFFFFF#64 ∨ (g0.toNat < u32At progBytes 3 ∧
      bvpNodeField progBytes g0.toNat 0 = w0.toNat ∧ bvpNodeField progBytes g0.toNat 1 = 1 ∧
      sx.toNat = bvpNodeField progBytes g0.toNat 2))
    (hsy : sy = 0xFFFFFFFF#64 ∨ (g0.toNat < u32At progBytes 3 ∧
      bvpNodeField progBytes g0.toNat 0 = w0.toNat ∧ bvpNodeField progBytes g0.toNat 1 = 1 ∧
      sy.toNat = bvpNodeField progBytes g0.toNat 3))
    (hsx2 : sx2 = 0xFFFFFFFF#64 ∨ (g1.toNat < u32At progBytes 3 ∧
      bvpNodeField progBytes g1.toNat 0 = opGateXor ∧ bvpNodeField progBytes g1.toNat 1 = 1 ∧
      sx2.toNat = bvpNodeField progBytes g1.toNat 2))
    (hsrN : srN = 0xFFFFFFFF#64 ∨ (g1.toNat < u32At progBytes 3 ∧
      bvpNodeField progBytes g1.toNat 0 = opGateXor ∧ bvpNodeField progBytes g1.toNat 1 = 1 ∧
      srN.toNat = bvpNodeField progBytes g1.toNat 3))
    (hres : res = 0xFFFFFFFF#64 ∨ (srN.toNat < u32At progBytes 3 ∧
      bvpNodeField progBytes srN.toNat 0 = opGetLsbD ∧ bvpNodeField progBytes srN.toNat 1 = 1 ∧
      bvpNodeField progBytes srN.toNat 3 = (w - (1 : BitVec 64)).toNat ∧
      res.toNat = bvpNodeField progBytes srN.toNat 2))
    (hok1 : sx.toNat < u32At progBytes 3 ∧ bvpNodeField progBytes sx.toNat 0 = opGetLsbD ∧
      bvpNodeField progBytes sx.toNat 1 = 1 ∧ bvpNodeField progBytes sx.toNat 2 = b0 ∧
      bvpNodeField progBytes sx.toNat 3 = (w - (1 : BitVec 64)).toNat)
    (hok2 : sy.toNat < u32At progBytes 3 ∧ bvpNodeField progBytes sy.toNat 0 = opGetLsbD ∧
      bvpNodeField progBytes sy.toNat 1 = 1 ∧ bvpNodeField progBytes sy.toNat 2 = b1 ∧
      bvpNodeField progBytes sy.toNat 3 = (w - (1 : BitVec 64)).toNat)
    (hok3 : sx2.toNat < u32At progBytes 3 ∧ bvpNodeField progBytes sx2.toNat 0 = opGetLsbD ∧
      bvpNodeField progBytes sx2.toNat 1 = 1 ∧ bvpNodeField progBytes sx2.toNat 2 = b0 ∧
      bvpNodeField progBytes sx2.toNat 3 = (w - (1 : BitVec 64)).toNat)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid)
    (hresLt : res.toNat < u32At progBytes 3)
    (hresV : BvpEvalBv nodes assign res.toNat sk0.a.toNat
      (if n.op = NodeOp.bvsaddo.toUInt16 then
        evalBvNode prob M ρ sk0.a.toNat n.a0.toNat + evalBvNode prob M ρ sk0.a.toNat n.a1.toNat
       else
        evalBvNode prob M ρ sk0.a.toNat n.a0.toNat - evalBvNode prob M ρ sk0.a.toNat n.a1.toNat)) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨hwPos, _, _⟩ := bv_pred_c0_bv_pair hwf htyp hlt hn hsr har hc0 hsk0
    hb0E hb1E hb0Ne hb1Ne hop12 ht
  have hwM1 := bv_pred_w_sub1 hwEq hwPos
  obtain ⟨hsxL, hsxO, hsxW, hsxA, hsxB⟩ := hok1
  obtain ⟨hsyL, hsyO, hsyW, hsyA, hsyB⟩ := hok2
  obtain ⟨hsx2L, hsx2O, hsx2W, hsx2A, hsx2B⟩ := hok3
  rw [hwM1] at hsxB hsyB hsx2B
  rcases hres with rfl | ⟨hsrL, hsrO, hsrW, hsrB, hsrA⟩
  · exact absurd hresLt bvp_none_lt_absurd
  · rcases hsx with rfl | ⟨h0L, h0O, h0W, h0A⟩
    · exact absurd hsxL bvp_none_lt_absurd
    · rcases hsy with rfl | ⟨_, _, _, h0B⟩
      · exact absurd hsyL bvp_none_lt_absurd
      · rcases hsx2 with rfl | ⟨h1L, h1O, h1W, h1A⟩
        · exact absurd hsx2L bvp_none_lt_absurd
        · rcases hsrN with rfl | ⟨_, _, _, h1B⟩
          · exact absurd hsrL bvp_none_lt_absurd
          · rcases hg0 with rfl | ⟨hNL, hNO, hNW, hNA⟩
            · exact absurd h0L bvp_none_lt_absurd
            · rcases hg1 with rfl | ⟨_, _, _, hNB⟩
              · exact absurd h1L bvp_none_lt_absurd
              · rw [hwM1] at hsrB
                exact bv_pred_sadd_ssub_match hwf htyp hp hlt htid32 hn hsr hk har hc0 hsk0 hw0
                  hb0E hb1E hb0Ne hb1Ne hNL hNO hNW hNA.symm hNB.symm h0L h0O h0W h0A.symm h0B.symm
                  h1L h1O h1W h1A.symm h1B.symm hsxL hsxO hsxW hsxA hsxB hsyL hsyO hsyW hsyA hsyB
                  hsx2L hsx2O hsx2W hsx2A hsx2B hsrL hsrO hsrW hsrA.symm hsrB ht hresV

private theorem bv_pred_mulo_wp_finish {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid b0 b1 ks : Nat} {w eq hi rhs prod ex ey : BitVec 64}
    {n c0 : NodeRec} {sr sk0 : SortRec}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline2) (hc0 : prob.nodes[n.a0.toNat]? = some c0)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0) (hwEq : w.toNat = sk0.a.toNat)
    (hop : n.op = NodeOp.bvumulo.toUInt16 ∨ n.op = NodeOp.bvsmulo.toUInt16)
    (hks : ks = 2 * sk0.a.toNat + if n.op = NodeOp.bvsmulo.toUInt16 then 1 else 0)
    (hb0E : b0 = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hb1E : b1 = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hb1Ne : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (heq : eq = 0xFFFFFFFF#64 ∨ (bvpNid < u32At progBytes 3 ∧
      bvpNodeField progBytes bvpNid 0 = opBNot ∧ bvpNodeField progBytes bvpNid 1 = 1 ∧
      eq.toNat = bvpNodeField progBytes bvpNid 2))
    (hhi : hi = 0xFFFFFFFF#64 ∨ (eq.toNat < u32At progBytes 3 ∧
      bvpNodeField progBytes eq.toNat 0 = opEq ∧ bvpNodeField progBytes eq.toNat 1 = 1 ∧
      hi.toNat = bvpNodeField progBytes eq.toNat 2))
    (hrhs : rhs = 0xFFFFFFFF#64 ∨ (eq.toNat < u32At progBytes 3 ∧
      bvpNodeField progBytes eq.toNat 0 = opEq ∧ bvpNodeField progBytes eq.toNat 1 = 1 ∧
      rhs.toNat = bvpNodeField progBytes eq.toNat 3))
    (hprod : prod = 0xFFFFFFFF#64 ∨ (hi.toNat < u32At progBytes 3 ∧
      bvpNodeField progBytes hi.toNat 0 = opExtract ∧
      bvpNodeField progBytes hi.toNat 1 = sk0.a.toNat ∧
      bvpNodeField progBytes hi.toNat 2 = sk0.a.toNat ∧
      prod.toNat = bvpNodeField progBytes hi.toNat 3))
    (hPL : prod.toNat < u32At progBytes 3) (hPO : bvpNodeField progBytes prod.toNat 0 = opMul)
    (hPW : bvpNodeField progBytes prod.toNat 1 = sk0.a.toNat + sk0.a.toNat)
    (hPA : bvpNodeField progBytes prod.toNat 2 = ex.toNat)
    (hPB : bvpNodeField progBytes prod.toNat 3 = ey.toNat)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid)
    (h1' : ∀ u : BitVec w.toNat, BvpEvalBv nodes assign b0 w.toNat u →
      BvpEvalBv nodes assign ex.toNat (w.toNat + ks / 2)
        (if ks % 2 = 1 then BitVec.signExtend (w.toNat + ks / 2) u
         else BitVec.zeroExtend (w.toNat + ks / 2) u))
    (h2' : ∀ u : BitVec w.toNat, BvpEvalBv nodes assign b1 w.toNat u →
      BvpEvalBv nodes assign ey.toNat (w.toNat + ks / 2)
        (if ks % 2 = 1 then BitVec.signExtend (w.toNat + ks / 2) u
         else BitVec.zeroExtend (w.toNat + ks / 2) u))
    (hrhsLt : rhs.toNat < u32At progBytes 3)
    (hRhsOk : (n.op = NodeOp.bvumulo.toUInt16 →
        BvpEvalBv nodes assign rhs.toNat sk0.a.toNat (0#(sk0.a.toNat))) ∧
      (n.op = NodeOp.bvsmulo.toUInt16 →
        have hrep : sk0.a.toNat = 1 * sk0.a.toNat := (Nat.one_mul _).symm
        BvpEvalBv nodes assign prod.toNat (sk0.a.toNat + sk0.a.toNat)
          (BitVec.signExtend (sk0.a.toNat + sk0.a.toNat)
              (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat) *
           BitVec.signExtend (sk0.a.toNat + sk0.a.toNat)
              (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat)) →
        BvpEvalBv nodes assign rhs.toNat sk0.a.toNat
          (hrep ▸ BitVec.replicate sk0.a.toNat
            (BitVec.extractLsb' (sk0.a.toNat - 1) 1
              (BitVec.signExtend (sk0.a.toNat + sk0.a.toNat)
                  (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat) *
               BitVec.signExtend (sk0.a.toNat + sk0.a.toNat)
                  (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat)))))) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  have hop12 : IsBvPredPairOp n.op := hop.elim
    (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl h)))))))))))
    (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr h)))))))))))
  rcases hprod with rfl | ⟨hHL, hHO, hHW, hHA, hHB⟩
  · exact absurd hPL bvp_none_lt_absurd
  · rcases hhi with rfl | ⟨hEL, hEO, hEW, hEA⟩
    · exact absurd hHL bvp_none_lt_absurd
    · rcases hrhs with rfl | ⟨_, _, _, hEB⟩
      · exact absurd hrhsLt bvp_none_lt_absurd
      · rcases heq with rfl | ⟨hNL, hNO, hNW, hNA⟩
        · exact absurd hEL bvp_none_lt_absurd
        · obtain ⟨_, hbv0, hbv1⟩ := bv_pred_c0_bv_pair hwf htyp hlt hn hsr har hc0 hsk0
            hb0E hb1E hb0Ne hb1Ne hop12 ht
          have hexV := bv_pred_ext_eval_cast hwEq hks hbv0 h1'
          have heyV := bv_pred_ext_eval_cast hwEq hks hbv1 h2'
          exact bv_pred_mulo_match hwf htyp hp hlt htid32 hn hsr hk har hc0 hsk0 hop
            hNL hNO hNW hNA.symm hEL hEO hEW hEA.symm hEB.symm hHL hHO hHW hHA hHB.symm
            hPL hPO hPW hPA hPB hexV heyV ⟨hRhsOk.1, fun hS => by
              have hexS : BvpEvalBv nodes assign ex.toNat (sk0.a.toNat + sk0.a.toNat)
                  (BitVec.signExtend (sk0.a.toNat + sk0.a.toNat)
                    (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat)) := by simpa [hS] using hexV
              have heyS : BvpEvalBv nodes assign ey.toNat (sk0.a.toNat + sk0.a.toNat)
                  (BitVec.signExtend (sk0.a.toNat + sk0.a.toNat)
                    (evalBvNode prob M ρ sk0.a.toNat n.a1.toNat)) := by simpa [hS] using heyV
              exact hRhsOk.2 hS ((bvpEvalBv_bin hp hPL hPO hPW hPA hPB hexS heyS).2.2.2.2.1 rfl)⟩

private theorem bv_pred_slt_wp_finish {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid : Nat} {w cmp lhs rhs fx fy im0 im1 : BitVec 64}
    {n c0 : NodeRec} {sr sk0 : SortRec}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline2) (hc0 : prob.nodes[n.a0.toNat]? = some c0)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0) (hwEq : w.toNat = sk0.a.toNat)
    (hopC : n.op = NodeOp.bvult.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
      n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvuge.toUInt16 ∨
      n.op = NodeOp.bvslt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16 ∨
      n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsge.toUInt16)
    (hIsS : NodeOp.bvslt.toUInt16.toNat ≤ n.op.toNat)
    (hcmp : cmp = 0xFFFFFFFF#64 ∨
      (((n.op = NodeOp.bvule.toUInt16 ∨ n.op = NodeOp.bvuge.toUInt16 ∨
         n.op = NodeOp.bvsle.toUInt16 ∨ n.op = NodeOp.bvsge.toUInt16) →
          bvpNid < u32At progBytes 3 ∧ bvpNodeField progBytes bvpNid 0 = opBNot ∧
          bvpNodeField progBytes bvpNid 1 = 1 ∧ bvpNodeField progBytes bvpNid 2 = cmp.toNat) ∧
       (¬ (n.op = NodeOp.bvule.toUInt16 ∨ n.op = NodeOp.bvuge.toUInt16 ∨
           n.op = NodeOp.bvsle.toUInt16 ∨ n.op = NodeOp.bvsge.toUInt16) →
          cmp.toNat = bvpNid)))
    (hfx : fx = 0xFFFFFFFF#64 ∨ (cmp.toNat < u32At progBytes 3 ∧
      bvpNodeField progBytes cmp.toNat 0 = opUlt ∧ bvpNodeField progBytes cmp.toNat 1 = 1 ∧
      fx.toNat = bvpNodeField progBytes cmp.toNat 2))
    (hfy : fy = 0xFFFFFFFF#64 ∨ (cmp.toNat < u32At progBytes 3 ∧
      bvpNodeField progBytes cmp.toNat 0 = opUlt ∧ bvpNodeField progBytes cmp.toNat 1 = 1 ∧
      fy.toNat = bvpNodeField progBytes cmp.toNat 3))
    (him0 : im0 = 0xFFFFFFFF#64 ∨ (fx.toNat < u32At progBytes 3 ∧
      bvpNodeField progBytes fx.toNat 0 = opXor ∧ bvpNodeField progBytes fx.toNat 1 = w.toNat ∧
      bvpNodeField progBytes fx.toNat 2 = lhs.toNat ∧
      im0.toNat = bvpNodeField progBytes fx.toNat 3))
    (him1 : im1 = 0xFFFFFFFF#64 ∨ (fy.toNat < u32At progBytes 3 ∧
      bvpNodeField progBytes fy.toNat 0 = opXor ∧ bvpNodeField progBytes fy.toNat 1 = w.toNat ∧
      bvpNodeField progBytes fy.toNat 2 = rhs.toNat ∧
      im1.toNat = bvpNodeField progBytes fy.toNat 3))
    (hi0Lt : im0.toNat < u32At progBytes 3) (hi1Lt : im1.toNat < u32At progBytes 3)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (hwPos : 0 < sk0.a.toNat)
    (hlV : BvpEvalBv nodes assign lhs.toNat sk0.a.toNat
      (if n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
          n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16
       then evalBvNode prob M ρ sk0.a.toNat n.a1.toNat
       else evalBvNode prob M ρ sk0.a.toNat n.a0.toNat))
    (hrV : BvpEvalBv nodes assign rhs.toNat sk0.a.toNat
      (if n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
          n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16
       then evalBvNode prob M ρ sk0.a.toNat n.a0.toNat
       else evalBvNode prob M ρ sk0.a.toNat n.a1.toNat))
    (hi0 : BvpEvalBv nodes assign im0.toNat w.toNat (BitVec.intMin w.toNat))
    (hi1 : BvpEvalBv nodes assign im1.toNat w.toNat (BitVec.intMin w.toNat)) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  rcases him0 with rfl | ⟨hXL, hXO, hXW, hXA, hXB⟩
  · exact absurd hi0Lt bvp_none_lt_absurd
  · rcases him1 with rfl | ⟨hYL, hYO, hYW, hYA, hYB⟩
    · exact absurd hi1Lt bvp_none_lt_absurd
    · rcases hfx with rfl | ⟨hCL, hCO, hCW, hCA⟩
      · exact absurd hXL bvp_none_lt_absurd
      · rcases hfy with rfl | ⟨_, _, _, hCB⟩
        · exact absurd hYL bvp_none_lt_absurd
        · rcases hcmp with rfl | ⟨hInvOk, hNoInvOk⟩
          · exact absurd hCL bvp_none_lt_absurd
          · rw [hwEq] at hXW hYW
            have hfxV := (bvpEvalBv_bin hp hXL hXO hXW hXA hXB.symm hlV
              (bv_pred_const_cast hwEq hi0)).2.2.1 rfl
            have hfyV := (bvpEvalBv_bin hp hYL hYO hYW hYA hYB.symm hrV
              (bv_pred_const_cast hwEq hi1)).2.2.1 rfl
            have hult := (bvpEvalBool_pred hp hCL hCO hCW hCA.symm hCB.symm hfxV hfyV).2 rfl
            rw [← bv_slt_eq_ult_xor_intMin hwPos] at hult
            exact bv_pred_cmp_match hwf htyp hp hlt htid32 hn hsr hk har hc0 hsk0
              hopC hInvOk hNoInvOk ⟨fun _ => hult, fun hns => absurd hIsS hns⟩

private theorem isBvPredPairOp_of_cmp {op : UInt16}
    (h : op = NodeOp.bvult.toUInt16 ∨ op = NodeOp.bvule.toUInt16 ∨
      op = NodeOp.bvugt.toUInt16 ∨ op = NodeOp.bvuge.toUInt16 ∨
      op = NodeOp.bvslt.toUInt16 ∨ op = NodeOp.bvsle.toUInt16 ∨
      op = NodeOp.bvsgt.toUInt16 ∨ op = NodeOp.bvsge.toUInt16) : IsBvPredPairOp op := by
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

theorem sc_bvp_check_bv_pred_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec)
    (hML : Γ.Has "sc_bvp_match_l" scBvpMatchLSpec)
    (hMR : Γ.Has "sc_bvp_match_r" scBvpMatchRSpec)
    (hBin : Γ.Has "sc_bvp_match_bin" scBvpMatchBinSpec)
    (hC01 : Γ.Has "sc_bvp_check_const01" scBvpCheckConst01Spec)
    (hCSpec : Γ.Has "sc_bvp_check_const_special" scBvpCheckConstSpecialSpec)
    (hNeg : Γ.Has "sc_bvp_check_neg" scBvpCheckNegSpec)
    (hExt : Γ.Has "sc_bvp_check_ext" scBvpCheckExtSpec) :
    ∀ xs m Q X, scBvpCheckBvPredSpec xs m Q X → Func.wp Γ sc_bvp_check_bv_pred_body xs m Q X := by
  rintro ⟨probPtr, progPtr, tmapPtr, tid, bvpNid, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, progBytes, tmapBytes, vars, cwords, nodes, prog, n, sr, R,
     hprob, hwf, htyp, hp, h60, htid, hn, hsr, hkind, htmap, htmap60, hm, hQ_raw⟩
  have hQ := HideQ1d.mk hQ_raw; clear hQ_raw; unfold Func.wp sc_bvp_check_bv_pred_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have pv := ProbWireView.of_decode hprob
  have hmProb : (bytes probPtr probBytes ⋆ (bytes progPtr progBytes ⋆ bytes tmapPtr tmapBytes ⋆
      R)) mem := by framecalc using hm
  have hmProg : (bytes progPtr progBytes ⋆ (bytes probPtr probBytes ⋆ bytes tmapPtr tmapBytes ⋆
      R)) mem := by framecalc using hm
  have hmTmap : (bytes tmapPtr tmapBytes ⋆ (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆
      R)) mem := by framecalc using hm
  have htid32 : tid.toNat < 2 ^ 32 := Nat.lt_trans htid pv.nNodes_lt
  obtain ⟨n', hn', ha0E, ha1E, hopE, harE, _⟩ := pv.node_get tid.toNat htid
  rw [hn, Option.some.injEq] at hn'; subst hn'
  refine wp_probSec_var hProbSec pv hmProb (v := prob.hdr.layout.sortOff) rfl
    (by have := pv.sort_bound; omega) fun sortOff hSortOff => wp_probSec_var hProbSec pv hmProb
    (v := prob.hdr.layout.nodeOff) rfl (by have := pv.node_bound; omega) fun nodeOff hNodeOff => ?_
  have hrec0 : (nodeOff + tid * (16 : BitVec 64)).toNat =
      prob.hdr.layout.nodeOff + 16 * tid.toNat :=
    bv64_add_mul_lt (by have := pv.len_lt; have := pv.node_bound; omega) htid32 (by omega)
      (by have := pv.node_bound; omega) pv.len_lt _ _ _ hNodeOff rfl rfl
  refine wp_let_mul_vi (wp_let_add_vv (wp_rd32_var hRd32 rfl hmProb pv.len_lt hrec0
    (by have := pv.node_bound; omega) fun a0 ha0Eq => wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb
    pv.len_lt (bv64_nodeField_off (id := tid.toNat) (off := 4) pv hNodeOff rfl rfl htid (by decide))
    (by have := pv.node_bound; omega) fun a1 ha1Eq => wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb
    pv.len_lt (bv64_nodeField_off (id := tid.toNat) (off := 8) pv hNodeOff rfl rfl htid (by decide))
    (by have := pv.node_bound; omega) fun w2 hw2Eq => wp_let_and_vi (wp_let_shr_vi ?_)))))
  rw [← ha0E] at ha0Eq; rw [← ha1E] at ha1Eq; dsimp only
  have hopEq := bvp_w2_op_eq hw2Eq hopE; have harEq := bvp_w2_ar_eq hw2Eq harE
  have hArIn1 := bvp_ar_eq (want := .inline1) harEq
  have hArIn2 := bvp_ar_eq (want := .inline2) harEq
  refine wp_join_grp_mem (ts := []) (fun () => n.ar = .inline1 ∨ n.ar = .inline2)
    (fun ⟨⟩ har12 => ?_) (fun Jar hJar => wp_let_cmp_ne_imm_split (fun _ =>
      wp_let_cmp_ne_imm_split (fun _ => by simp only [wp]; exact hret0)
        (fun h2 => by simp only [wp]; exact hJar () (Or.inr (hArIn2 h2))))
      (fun h1 => by simp only [wp]; exact hJar () (Or.inl (hArIn1 h1))))
  have h0Lt : n.a0.toNat < tid.toNat := har12.elim
    (prob_child_lt_inline1 hwf htid hn) (fun h => (prob_child_lt_inline2 hwf htid hn h).1)
  have ha0Sz : n.a0.toNat < prob.nodes.size := by omega
  obtain ⟨c0, hc0, _, _, _, _, hcsidE⟩ := pv.node_get n.a0.toNat ha0Sz
  have hcsidLt : c0.sortId.toNat < prob.sorts.size := (hwf.1.2 _ ha0Sz c0 hc0).2.1
  obtain ⟨sk0, hsk0, _, hwE⟩ := pv.sort_get c0.sortId.toNat hcsidLt
  refine wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb pv.len_lt
    (bv64_nodeField_off (off := 12) pv hNodeOff ha0Eq rfl ha0Sz (by decide))
    (by have := pv.node_bound; omega) fun csid hcsidEq => wp_let_mul_vi (wp_let_add_vv
    (wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb pv.len_lt
    (bv64_sortField_off (off := 8) pv hSortOff (by rw [← hcsidE] at hcsidEq; exact hcsidEq) rfl
      hcsidLt (by decide)) (by have := pv.sort_bound; omega) fun w hwEq =>
    wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60 (bv64_tmap_off4 ha0Eq h0Lt htmap htmap60)
    (by omega) fun b0 hb0Eq => wp_let_cmp_eq_imm_ret0 hret0 fun hb0NeBv => ?_)))))))
  rw [← hwE] at hwEq; have hb0Ne := bvp_tmap_ne_none hb0Eq hb0NeBv
  refine wp_join_grp_mem (ts := []) (fun () => True)
    (fun ⟨⟩ _ => ?_) (fun JafterNego hJafterNego => ?_)
  · refine wp_let_cmp_ne_imm_ret0 hret0 fun har2C => ?_
    have har2 := hArIn2 har2C; have h1Lt := (prob_child_lt_inline2 hwf htid hn har2).2
    refine wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
      (bv64_tmap_off4 ha1Eq h1Lt htmap htmap60) (by omega) fun b1 hb1Eq =>
      wp_let_cmp_eq_imm_ret0 hret0 fun hb1NeBv => ?_)
    have hb1Ne := bvp_tmap_ne_none hb1Eq hb1NeBv
    refine wp_join_grp_mem (ts := []) (fun () => True)
      (fun ⟨⟩ _ => ?_) (fun JafterCmp hJafterCmp => ?_)
    · -- `BV_USUBO`
      refine wp_let_cmp_eq_imm_split (fun hUsC => wp_let_zext32_imm (wp_bvp_match_bin hBin rfl rfl
        rfl rfl rfl hp.valid h60 hmProg fun rc hrc hok => by
          simp only [wp]; refine hQ.val rc hrc fun h1 M ρ assign ht => ?_
          obtain ⟨hL, hO, hW, hA, hB⟩ := hok h1; dsimp only [Arg.val] at hL hO hW hA hB
          exact bv_pred_usubo_match hwf htyp hp htid htid32 hn hsr hkind har2
            (int_proj_u16_eq hopEq hUsC) hc0 hsk0 hb0Eq hb1Eq hb0Ne hb1Ne hL hO hW hA hB ht))
        (fun _ => ?_)
      -- `BV_UADDO`
      refine wp_let_cmp_eq_imm_split (fun hUaC => wp_let_zext32_imm (wp_bvp_match_r hMR rfl rfl rfl
        rfl hp.valid h60 hmProg fun s hs => wp_let_zext32_imm (wp_bvp_match_bin hBin rfl rfl rfl rfl
        rfl hp.valid h60 hmProg fun rc hrc hok => by
          simp only [wp]; refine hQ.val rc hrc fun h1 M ρ assign ht => ?_
          obtain ⟨hSL, hSO, hSW, hSA, hSB⟩ := hok h1
          dsimp only [Arg.val] at hSL hSO hSW hSA hSB; rw [hwEq] at hSW
          rcases hs with rfl | ⟨hUL, hUO, hUW, hUB, hUA⟩
          · exact absurd hSL bvp_none_lt_absurd
          · dsimp only [Arg.val] at hUL hUO hUW hUB hUA
            exact bv_pred_uaddo_match hwf htyp hp htid htid32 hn hsr hkind har2
              (int_proj_u16_eq hopEq hUaC) hc0 hsk0 hb0Eq hb1Eq hb0Ne hb1Ne hUL hUO hUW hUA.symm
              hUB hSL hSO hSW hSA hSB ht))) (fun _ => ?_)
      -- `BV_SADDO || BV_SSUBO`, else `BV_UMULO || BV_SMULO`, else `BV_SDIVO`
      refine wp_join_grp_mem (ts := [])
        (fun () => n.op = NodeOp.bvsaddo.toUInt16 ∨ n.op = NodeOp.bvssubo.toUInt16)
        (fun ⟨⟩ hopS => ?_) (fun Js hJs => wp_let_cmp_eq_imm_split (fun hSa => by
          simp only [wp]; exact hJs () (Or.inl (int_proj_u16_eq hopEq hSa)))
          (fun _ => wp_let_cmp_eq_imm_split (fun hSs => by
            simp only [wp]; exact hJs () (Or.inr (int_proj_u16_eq hopEq hSs)))
            (fun _ => ?_)))
      · -- `BV_SADDO || BV_SSUBO` body
        have hop12 : IsBvPredPairOp n.op := hopS.elim
          (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl h)))))))))
          (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl h))))))))))
        refine wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg
          fun g0 hg0 => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg
          fun g1 hg1 => ?_))
        refine wp_join_grp_mem (ts := [i64])
          (fun (w0, ()) => (n.op = NodeOp.bvsaddo.toUInt16 ∧ w0.toNat = opGateBeq) ∨
            (n.op = NodeOp.bvssubo.toUInt16 ∧ w0.toNat = opGateXor))
          (fun ⟨w0, ⟨⟩⟩ hw0 => ?_) (fun Jw0 hJw0 => wp_let_cmp_eq_imm_split (fun hSa =>
            wp_let_zext32_imm (by
              simp only [wp]; exact hJw0 _ (Or.inl ⟨int_proj_u16_eq hopEq hSa, rfl⟩)))
            (fun hNSa => wp_let_zext32_imm (by
              simp only [wp]
              have hSs : n.op = NodeOp.bvssubo.toUInt16 := hopS.resolve_left fun h =>
                hNSa (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl))
              exact hJw0 _ (Or.inr ⟨hSs, rfl⟩))))
        refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun sx hsx =>
          wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun sy hsy => wp_let_zext32_imm
          (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun sx2 hsx2 => wp_let_zext32_imm
          (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun srN hsrN => wp_let_zext32_imm
          (wp_let_sub_vi (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
          fun rc1 hrc1 hok1 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc1Ne => wp_let_zext32_imm
          (wp_let_sub_vi (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
          fun rc2 hrc2 hok2 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc2Ne => wp_let_zext32_imm
          (wp_let_sub_vi (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
          fun rc3 hrc3 hok3 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc3Ne => wp_let_zext32_imm
          (wp_let_sub_vi (wp_bvp_match_r hMR rfl rfl rfl rfl hp.valid h60 hmProg
            fun res hres => ?_))))))))))
        have hFinish : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment),
            ArtTmapValid prob M ρ assign nodes tmapBytes tid.toNat →
            res.toNat < u32At progBytes 3 →
            BvpEvalBv nodes assign res.toNat sk0.a.toNat
              (if n.op = NodeOp.bvsaddo.toUInt16 then
                evalBvNode prob M ρ sk0.a.toNat n.a0.toNat +
                  evalBvNode prob M ρ sk0.a.toNat n.a1.toNat
               else
                evalBvNode prob M ρ sk0.a.toNat n.a0.toNat -
                  evalBvNode prob M ρ sk0.a.toNat n.a1.toNat) →
            BvpNodeMatches prob M ρ assign nodes tid.toNat bvpNid.toNat :=
          fun M ρ assign ht hL hV => bv_pred_sadd_ssub_wp_finish hwf htyp hp htid htid32 hn hsr
            hkind har2 hc0 hsk0 hwEq hop12 hw0 hb0Eq hb1Eq hb0Ne hb1Ne hg0 hg1 hsx hsy hsx2 hsrN
            hres (hok1 (hrc1.resolve_left hrc1Ne)) (hok2 (hrc2.resolve_left hrc2Ne))
            (hok3 (hrc3.resolve_left hrc3Ne)) ht hL hV
        refine wp_let_cmp_eq_imm_split (fun hSa => wp_let_zext32_imm (wp_bvp_match_bin hBin rfl rfl
          rfl rfl rfl hp.valid h60 hmProg fun rc hrc hok => by
            have hopSa := int_proj_u16_eq (want := .bvsaddo) hopEq hSa
            simp only [wp]; refine hQ.val rc hrc fun h1 M ρ assign ht => ?_
            obtain ⟨hRL, hRO, hRW, hRA, hRB⟩ := hok h1
            dsimp only [Arg.val] at hRL hRO hRW hRA hRB; rw [hwEq] at hRW
            obtain ⟨_, hbv0, hbv1⟩ := bv_pred_c0_bv_pair hwf htyp htid hn hsr har2 hc0 hsk0
              hb0Eq hb1Eq hb0Ne hb1Ne hop12 ht
            have hadd := (bvpEvalBv_bin hp hRL hRO hRW hRA hRB hbv0 hbv1).2.2.2.1 rfl
            exact hFinish M ρ assign ht hRL (by simp only [hopSa, ↓reduceIte]; exact hadd)))
          (fun hNSa => wp_let_zext32_imm (wp_bvp_match_l hML rfl rfl rfl rfl hp.valid h60 hmProg
            fun ny hny => wp_bvp_check_neg hNeg rfl rfl rfl hp h60 hmProg fun rc hrc hok => by
              have hopSs : n.op = NodeOp.bvssubo.toUInt16 := hopS.resolve_left fun h =>
                hNSa (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl))
              simp only [wp]; refine hQ.val rc hrc fun h1 M ρ assign ht => ?_
              rcases hny with rfl | ⟨hRL, hRO, hRW, hRA, hRB⟩
              · exact absurd (hok h1).1 bvp_none_lt_absurd
              · dsimp only [Arg.val] at hRL hRO hRW hRA hRB; rw [hwEq] at hRW
                obtain ⟨_, hbv0, hbv1⟩ := bv_pred_c0_bv_pair hwf htyp htid hn hsr har2 hc0 hsk0
                  hb0Eq hb1Eq hb0Ne hb1Ne hop12 ht
                have hsub := bv_pred_ssubo_sub_eval hp hwEq hRL hRO hRW hRA hRB.symm hbv0 hbv1
                  (fun u hu => by have h := (hok h1).2 assign u hu; dsimp only [Arg.val] at h
                                  exact h)
                have hne : n.op ≠ NodeOp.bvsaddo.toUInt16 := by rw [hopSs]; decide
                exact hFinish M ρ assign ht hRL
                  (by rw [ite_eq_right_iff.mpr (fun hh => absurd hh hne)]; exact hsub)))
      · -- `BV_UMULO || BV_SMULO`, else `BV_SDIVO`
        refine wp_join_grp_mem (ts := [])
          (fun () => n.op = NodeOp.bvumulo.toUInt16 ∨ n.op = NodeOp.bvsmulo.toUInt16)
          (fun ⟨⟩ hopM => ?_) (fun Jm hJm => wp_let_cmp_eq_imm_split (fun hU => by
            simp only [wp]; exact hJm () (Or.inl (int_proj_u16_eq hopEq hU)))
            (fun _ => wp_let_cmp_eq_imm_split (fun hS => by
              simp only [wp]; exact hJm () (Or.inr (int_proj_u16_eq hopEq hS)))
              (fun _ => ?_)))
        · refine wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg
            fun eq heq => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg
            fun hi hhi => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg
            fun rhs hrhs => wp_let_zext32_imm (wp_bvp_match_l hML rfl rfl rfl rfl hp.valid h60
            hmProg fun prod hprod => wp_let_zext32_imm (wp_let_add_vv (wp_bvp_get_arg hGet rfl rfl
            rfl hp.valid h60 hmProg fun ex hex => wp_let_zext32_imm (wp_let_add_vv
            (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun ey hey =>
            wp_let_cmp_eq_imm_ret0 hret0 fun hexNe =>
            wp_let_cmp_eq_imm_ret0 hret0 fun heyNe => ?_))))))))
          rcases hex with rfl | ⟨hPL, hPO, hPW, hPA⟩
          · exact absurd rfl hexNe
          · rcases hey with rfl | ⟨_, _, _, hPB⟩
            · exact absurd rfl heyNe
            · dsimp only [Arg.val] at hPL hPO hPW hPA hPB
              have hww : (w + w).toNat = sk0.a.toNat + sk0.a.toNat := by
                rw [BitVec.toNat_add, hwEq]
                exact Nat.mod_eq_of_lt (by have := UInt32.toNat_lt sk0.a; omega)
              have hww32 : sk0.a.toNat + sk0.a.toNat < 2 ^ 32 := by
                rw [← hww, ← hPW, bvpNodeField, u32At_eq_rd32Bs]; exact UInt32.toNat_lt _
              refine wp_join_grp_mem (ts := [i64])
                (fun (sgn, ()) => sgn.toNat = if n.op = NodeOp.bvsmulo.toUInt16 then 1 else 0)
                (fun ⟨sgn, ⟨⟩⟩ hsgn => ?_) (fun Js hJs => wp_let_cmp_eq_imm_split (fun hS => by
                  simp only [wp]; have h := int_proj_u16_eq (want := .bvsmulo) hopEq hS
                  exact hJs (1#64, ()) (by rw [ite_eq_left_iff.mpr (fun hh => absurd h hh)]; rfl))
                  (fun hNS => by
                    simp only [wp]
                    have hne : n.op ≠ NodeOp.bvsmulo.toUInt16 := fun h =>
                      hNS (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl))
                    exact hJs (0#64, ()) (by
                      rw [ite_eq_right_iff.mpr (fun hh => absurd hh hne)]; rfl)))
              have hks := bv64_shl1_or_bit (d := w) (isSgn := sgn) hwEq hsgn
                (by split <;> omega) (by have := UInt32.toNat_lt sk0.a; omega)
              refine wp_let_shl_vi (wp_let_or_vv (wp_bvp_check_ext hExt rfl rfl rfl rfl hp h60
                (by dsimp only [Arg.val]; rw [hwEq, hks]; split <;> omega) hmProg
                fun rc1 hrc1 hok1 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc1Ne => wp_let_shl_vi
                (wp_let_or_vv (wp_bvp_check_ext hExt rfl rfl rfl rfl hp h60
                (by dsimp only [Arg.val]; rw [hwEq, hks]; split <;> omega) hmProg
                fun rc2 hrc2 hok2 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc2Ne => ?_))))
              have hrc1_1 := hrc1.resolve_left hrc1Ne; have hrc2_1 := hrc2.resolve_left hrc2Ne
              have hop12 : IsBvPredPairOp n.op := hopM.elim
                (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inl h)))))))))))
                (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr h)))))))))))
              have hprod' : prod = 0xFFFFFFFF#64 ∨ (hi.toNat < u32At progBytes 3 ∧
                  bvpNodeField progBytes hi.toNat 0 = opExtract ∧
                  bvpNodeField progBytes hi.toNat 1 = sk0.a.toNat ∧
                  bvpNodeField progBytes hi.toNat 2 = sk0.a.toNat ∧
                  prod.toNat = bvpNodeField progBytes hi.toNat 3) := by
                simpa [Arg.val, hwEq, opExtract] using hprod
              rw [hww] at hPW
              refine wp_let_cmp_eq_imm_split (fun hsgn0 => wp_bvp_check_const01 hC01 rfl rfl rfl hp
                h60 (Or.inl rfl) hmProg fun rc3 hrc3 hok3 => by
                have hopU : n.op = NodeOp.bvumulo.toUInt16 := hopM.resolve_right fun h => by
                  have h1 := congrArg BitVec.toNat hsgn0
                  rw [hsgn, ite_eq_left_iff.mpr (fun hh => absurd h hh)] at h1; cases h1
                simp only [wp]; refine hQ.val rc3 hrc3 fun h3 M ρ assign ht => ?_
                have hzV : BvpEvalBv nodes assign rhs.toNat w.toNat (0#(w.toNat)) := by
                  have h := (hok3 h3).2.2 assign; dsimp only [Arg.val] at h; simpa using h
                exact bv_pred_mulo_wp_finish hwf htyp hp htid htid32 hn hsr hkind har2 hc0 hsk0
                  hwEq (Or.inl hopU) hks hb0Eq hb1Eq hb0Ne hb1Ne heq hhi hrhs hprod' hPL hPO hPW
                  hPA.symm hPB.symm ht (hok1 hrc1_1 assign) (hok2 hrc2_1 assign) (hok3 h3).1
                  ⟨fun _ => bv_pred_const_cast (f := fun n => 0#n) hwEq hzV,
                   fun h => absurd (hopU.symm.trans h) (by decide)⟩) (fun hsgnNe0 => ?_)
              have hopS : n.op = NodeOp.bvsmulo.toUInt16 := hopM.resolve_left fun h => by
                apply hsgnNe0; apply BitVec.eq_of_toNat_eq
                rw [hsgn, ite_eq_right_iff.mpr (by rw [h]; decide)]; rfl
              refine wp_join_grp_mem (ts := [i64])
                (fun (lmsb, ()) => lmsb = 0xFFFFFFFF#64 ∨ (sk0.a.toNat = 1 ∧ lmsb.toNat = rhs.toNat)
                  ∨ (rhs.toNat < u32At progBytes 3 ∧
                     bvpNodeField progBytes rhs.toNat 0 = opReplicate ∧
                     bvpNodeField progBytes rhs.toNat 1 = sk0.a.toNat ∧
                     bvpNodeField progBytes rhs.toNat 2 = lmsb.toNat ∧
                     bvpNodeField progBytes rhs.toNat 3 = sk0.a.toNat))
                (fun ⟨lmsb, ⟨⟩⟩ hlmsb => wp_let_zext32_imm (wp_let_sub_vi (wp_bvp_match_bin hBin rfl
                  rfl rfl rfl rfl hp.valid h60 hmProg fun rc3 hrc3 hok3 => by
                  simp only [wp]; refine hQ.val rc3 hrc3 fun h3 M ρ assign ht => ?_
                  obtain ⟨hLL, hLO, hLW, hLA, hLB⟩ := hok3 h3
                  dsimp only [Arg.val] at hLL hLO hLW hLA hLB
                  rcases hlmsb with rfl | hlOk
                  · exact absurd hLL bvp_none_lt_absurd
                  · have hrhsLt : rhs.toNat < u32At progBytes 3 :=
                      hlOk.elim (fun h => h.2 ▸ hLL) (fun h => h.1)
                    obtain ⟨hwPos, _, _⟩ := bv_pred_c0_bv_pair hwf htyp htid hn hsr har2 hc0 hsk0
                      hb0Eq hb1Eq hb0Ne hb1Ne hop12 ht
                    rw [bv_pred_w_sub1 hwEq hwPos] at hLA
                    exact bv_pred_mulo_wp_finish hwf htyp hp htid htid32 hn hsr hkind har2 hc0 hsk0
                      hwEq (Or.inr hopS) hks hb0Eq hb1Eq hb0Ne hb1Ne heq hhi hrhs hprod' hPL hPO
                      hPW hPA.symm hPB.symm ht (hok1 hrc1_1 assign) (hok2 hrc2_1 assign) hrhsLt
                      ⟨fun h => absurd (hopS.symm.trans h) (by decide),
                       fun _ hpV => bv_pred_smulo_rhs_ok hp hpV hLL hLO hLW hLA hLB hlOk⟩)))
                (fun Jl hJl => wp_let_cmp_eq_imm_split (fun hw1 => by
                  simp only [wp]; dsimp only [Arg.val] at hw1
                  exact hJl (rhs, ()) (Or.inr (Or.inl ⟨by rw [← hwEq, hw1]; rfl, rfl⟩)))
                  (fun _ => wp_let_zext32_imm (wp_bvp_match_r hMR rfl rfl rfl rfl hp.valid h60
                    hmProg fun lmsb hlmsb => by
                      simp only [wp]
                      rcases hlmsb with rfl | ⟨hRL, hRO, hRW, hRB, hRA⟩
                      · exact hJl (0xFFFFFFFF#64, ()) (Or.inl rfl)
                      · dsimp only [Arg.val] at hRL hRO hRW hRB hRA; rw [hwEq] at hRW hRB
                        exact hJl (lmsb, ()) (Or.inr (Or.inr ⟨hRL, hRO, hRW, hRA.symm, hRB⟩)))))
        · -- `BV_SDIVO`
          refine wp_let_cmp_eq_imm_split (fun hSdC => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl
            rfl hp.valid h60 hmProg fun e1 he1 => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl
            hp.valid h60 hmProg fun e2 he2 => wp_let_zext32_imm (wp_bvp_match_l hML rfl rfl rfl rfl
            hp.valid h60 hmProg fun im him => wp_let_zext32_imm (wp_bvp_match_l hML rfl rfl rfl rfl
            hp.valid h60 hmProg fun ao hao => wp_bvp_check_const_special hCSpec rfl rfl rfl hp h60
            (Or.inr rfl) hmProg fun rc1 hrc1 hok1 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc1Ne =>
            wp_bvp_check_const_special hCSpec rfl rfl rfl hp h60 (Or.inl rfl) hmProg
              fun rc2 hrc2 hok2 => ?_)))))
            (fun _ => by simp only [wp]; exact hret0)
          have hrc1_1 := hrc1.resolve_left hrc1Ne; simp only [wp]
          refine hQ.val rc2 hrc2 fun h2 M ρ assign ht => ?_
          rcases him with rfl | ⟨h1L, h1O, h1W, h1A, h1B⟩
          · exact absurd (hok1 hrc1_1).1 bvp_none_lt_absurd
          rcases hao with rfl | ⟨h2L, h2O, h2W, h2A, h2B⟩
          · exact absurd (hok2 h2).1 bvp_none_lt_absurd
          rcases he1 with rfl | ⟨hAL, hAO, hAW, hAA⟩; · exact absurd h1L bvp_none_lt_absurd
          rcases he2 with rfl | ⟨_, _, _, hAB⟩; · exact absurd h2L bvp_none_lt_absurd
          dsimp only [Arg.val] at h1L h1O h1W h1A h1B h2L h2O h2W h2A h2B
          dsimp only [Arg.val] at hAL hAO hAW hAA hAB
          have himV : BvpEvalBv nodes assign im.toNat w.toNat (BitVec.intMin w.toNat) := by
            have h := (hok1 hrc1_1).2.2 assign; dsimp only [Arg.val] at h; simpa using h
          have haoV : BvpEvalBv nodes assign ao.toNat w.toNat (BitVec.allOnes w.toNat) := by
            have h := (hok2 h2).2.2 assign; dsimp only [Arg.val] at h; simpa using h
          exact bv_pred_sdivo_match hwf htyp hp htid htid32 hn hsr hkind har2
            (int_proj_u16_eq hopEq hSdC) hc0 hsk0 hwEq hb0Eq hb1Eq hb0Ne hb1Ne hAL hAO hAW
            hAA.symm hAB.symm h1L h1O h1W h1A h1B.symm h2L h2O h2W h2A h2B.symm ht himV haoV
    · -- `if (op >= BV_ULT && op <= BV_SGE)`
      refine wp_let_cmp_uge_imm_split (fun hGe => wp_let_cmp_ule_imm_split (fun hLe => ?_)
        (fun _ => by simp only [wp]; exact hJafterCmp () trivial))
        (fun _ => by simp only [wp]; exact hJafterCmp () trivial)
      rw [hopEq] at hGe hLe; have hopC := op_bv_cmp_cases hGe hLe
      have hop12 := isBvPredPairOp_of_cmp hopC
      refine wp_join_grp_mem (ts := [i64])
        (fun (isS, ()) => (isS = 1#64 ∧ NodeOp.bvslt.toUInt16.toNat ≤ n.op.toNat) ∨
          (isS = 0#64 ∧ ¬ (NodeOp.bvslt.toUInt16.toNat ≤ n.op.toNat)))
        (fun ⟨isS, ⟨⟩⟩ hisS => ?_) (fun Jis hJis => wp_let_cmp_uge_imm_split (fun hGeS => by
          rw [hopEq] at hGeS; simp only [wp]; exact hJis (1#64, ()) (Or.inl ⟨rfl, hGeS⟩))
          (fun hLtS => by
            rw [hopEq, show (96 : BitVec 64).toNat = NodeOp.bvslt.toUInt16.toNat from rfl] at hLtS
            simp only [wp]; exact hJis (0#64, ()) (Or.inr ⟨rfl, by omega⟩)))
      refine wp_join_grp_mem (ts := [i64])
        (fun (swp, ()) =>
          (swp = 1#64 ∧ (n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
            n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16)) ∨
          (swp = 0#64 ∧ ¬ (n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
            n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16)))
        (fun ⟨swp, ⟨⟩⟩ hswp => ?_) (fun Jsw hJsw => wp_or4_flag hopEq hJsw)
      refine wp_join_grp_mem (ts := [i64])
        (fun (inv, ()) =>
          (inv = 1#64 ∧ (n.op = NodeOp.bvule.toUInt16 ∨ n.op = NodeOp.bvuge.toUInt16 ∨
            n.op = NodeOp.bvsle.toUInt16 ∨ n.op = NodeOp.bvsge.toUInt16)) ∨
          (inv = 0#64 ∧ ¬ (n.op = NodeOp.bvule.toUInt16 ∨ n.op = NodeOp.bvuge.toUInt16 ∨
            n.op = NodeOp.bvsle.toUInt16 ∨ n.op = NodeOp.bvsge.toUInt16)))
        (fun ⟨inv, ⟨⟩⟩ hinv => ?_) (fun Jiv hJiv => wp_or4_flag hopEq hJiv)
      refine wp_join_grp_mem (ts := [i64])
        (fun (cmp, ()) => cmp = 0xFFFFFFFF#64 ∨
          (((n.op = NodeOp.bvule.toUInt16 ∨ n.op = NodeOp.bvuge.toUInt16 ∨
             n.op = NodeOp.bvsle.toUInt16 ∨ n.op = NodeOp.bvsge.toUInt16) →
              bvpNid.toNat < u32At progBytes 3 ∧ bvpNodeField progBytes bvpNid.toNat 0 = opBNot ∧
              bvpNodeField progBytes bvpNid.toNat 1 = 1 ∧
              bvpNodeField progBytes bvpNid.toNat 2 = cmp.toNat) ∧
           (¬ (n.op = NodeOp.bvule.toUInt16 ∨ n.op = NodeOp.bvuge.toUInt16 ∨
               n.op = NodeOp.bvsle.toUInt16 ∨ n.op = NodeOp.bvsge.toUInt16) →
              cmp.toNat = bvpNid.toNat)))
        (fun ⟨cmp, ⟨⟩⟩ hcmp => ?_) (fun Jcm hJcm => wp_let_cmp_eq_imm_split (fun hi1 =>
          wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun cmp hcmp => by
            have hi := (hinv.resolve_right (fun h => absurd hi1 (by rw [h.1]; decide))).2
            simp only [wp]
            rcases hcmp with rfl | ⟨hL, hO, hW, hA⟩
            · exact hJcm (0xFFFFFFFF#64, ()) (Or.inl rfl)
            · dsimp only [Arg.val] at hL hO hW hA
              exact hJcm (cmp, ()) (Or.inr ⟨fun _ => ⟨hL, hO, hW, hA.symm⟩, fun h => absurd hi h⟩)))
          (fun hi0 => by
            have hni := (hinv.resolve_left (fun h => absurd h.1 hi0)).2
            simp only [wp]; exact hJcm (bvpNid, ()) (Or.inr ⟨fun h => absurd h hni, fun _ => rfl⟩)))
      refine wp_join_grp_mem (ts := [i64])
        (fun (lhs, ()) => lhs.toNat =
          if n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
             n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16
          then b1.toNat else b0.toNat)
        (fun ⟨lhs, ⟨⟩⟩ hlhs => wp_join_grp_mem (ts := [i64])
          (fun (rhs, ()) => rhs.toNat =
            if n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
               n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16
            then b0.toNat else b1.toNat)
          (fun ⟨rhs, ⟨⟩⟩ hrhs => ?_) (fun Jrh hJrh => wp_let_cmp_eq_imm_split (fun hs1 => by
            have hs := (hswp.resolve_right (fun h => absurd hs1 (by rw [h.1]; decide))).2
            simp only [wp]; exact hJrh (b0, ()) (by simp [hs])) (fun hs0 => by
            have hns := (hswp.resolve_left (fun h => absurd h.1 hs0)).2
            simp only [wp]; exact hJrh (b1, ()) (by simp [hns]))))
        (fun Jlh hJlh => wp_let_cmp_eq_imm_split (fun hs1 => by
          have hs := (hswp.resolve_right (fun h => absurd hs1 (by rw [h.1]; decide))).2
          simp only [wp]; exact hJlh (b1, ()) (by simp [hs])) (fun hs0 => by
          have hns := (hswp.resolve_left (fun h => absurd h.1 hs0)).2
          simp only [wp]; exact hJlh (b0, ()) (by simp [hns])))
      have hLR : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment),
          ArtTmapValid prob M ρ assign nodes tmapBytes tid.toNat → 0 < sk0.a.toNat ∧
          BvpEvalBv nodes assign lhs.toNat sk0.a.toNat
            (if n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
                n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16
             then evalBvNode prob M ρ sk0.a.toNat n.a1.toNat
             else evalBvNode prob M ρ sk0.a.toNat n.a0.toNat) ∧
          BvpEvalBv nodes assign rhs.toNat sk0.a.toNat
            (if n.op = NodeOp.bvugt.toUInt16 ∨ n.op = NodeOp.bvule.toUInt16 ∨
                n.op = NodeOp.bvsgt.toUInt16 ∨ n.op = NodeOp.bvsle.toUInt16
             then evalBvNode prob M ρ sk0.a.toNat n.a0.toNat
             else evalBvNode prob M ρ sk0.a.toNat n.a1.toNat) := fun M ρ assign ht => by
        obtain ⟨hwPos, hbv0, hbv1⟩ := bv_pred_c0_bv_pair hwf htyp htid hn hsr har2 hc0 hsk0
          hb0Eq hb1Eq hb0Ne hb1Ne hop12 ht
        rw [hlhs, hrhs]; split; · exact ⟨hwPos, hbv1, hbv0⟩
        · exact ⟨hwPos, hbv0, hbv1⟩
      refine wp_let_cmp_eq_imm_split (fun his0 => wp_let_zext32_imm (wp_bvp_match_bin hBin rfl rfl
        rfl rfl rfl hp.valid h60 hmProg fun rc hrc hok => by
          have hNotS := (hisS.resolve_left (fun h => absurd (h.1.symm.trans his0) (by decide))).2
          simp only [wp]; refine hQ.val rc hrc fun h1 M ρ assign ht => ?_
          obtain ⟨hCL, hCO, hCW, hCA, hCB⟩ := hok h1; dsimp only [Arg.val] at hCL hCO hCW hCA hCB
          rcases hcmp with rfl | ⟨hInvOk, hNoInvOk⟩
          · exact absurd hCL bvp_none_lt_absurd
          · obtain ⟨_, hlV, hrV⟩ := hLR M ρ assign ht
            exact bv_pred_cmp_match hwf htyp hp htid htid32 hn hsr hkind har2 hc0 hsk0 hopC
              hInvOk hNoInvOk
              ⟨fun hs => absurd hs hNotS,
               fun _ => (bvpEvalBool_pred hp hCL hCO hCW hCA hCB hlV hrV).2 rfl⟩))
        (fun hisNe0 => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg
          fun fx hfx => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg
          fun fy hfy => wp_let_zext32_imm (wp_bvp_match_l hML rfl rfl rfl rfl hp.valid h60 hmProg
          fun im0 him0 => wp_let_zext32_imm (wp_bvp_match_l hML rfl rfl rfl rfl hp.valid h60 hmProg
          fun im1 him1 => wp_bvp_check_const_special hCSpec rfl rfl rfl hp h60 (Or.inr rfl) hmProg
          fun rc1 hrc1 hok1 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc1Ne =>
          wp_bvp_check_const_special hCSpec rfl rfl rfl hp h60 (Or.inr rfl) hmProg
            fun rc2 hrc2 hok2 => by
            have hIsS := (hisS.resolve_right (fun h => absurd h.1 hisNe0)).2
            have hrc1_1 : rc1 = 1#64 := hrc1.resolve_left hrc1Ne
            simp only [wp]; refine hQ.val rc2 hrc2 fun h2 M ρ assign ht => ?_
            obtain ⟨hwPos, hlV, hrV⟩ := hLR M ρ assign ht
            have hi0 : BvpEvalBv nodes assign im0.toNat w.toNat (BitVec.intMin w.toNat) := by
              have h := (hok1 hrc1_1).2.2 assign; dsimp only [Arg.val] at h; simpa using h
            have hi1 : BvpEvalBv nodes assign im1.toNat w.toNat (BitVec.intMin w.toNat) := by
              have h := (hok2 h2).2.2 assign; dsimp only [Arg.val] at h; simpa using h
            dsimp only [Arg.val] at hfx hfy him0 him1
            exact bv_pred_slt_wp_finish hwf htyp hp htid htid32 hn hsr hkind har2 hc0 hsk0 hwEq
              hopC hIsS hcmp hfx hfy him0 him1 (hok1 hrc1_1).1 (hok2 h2).1 hwPos hlV hrV
              hi0 hi1)))))
  · -- `if (ar == SC_AR_INLINE1 && op == SC_OP_BV_NEGO)`
    refine wp_let_cmp_eq_imm_split (fun har1C => wp_let_cmp_eq_imm_split (fun hopNC =>
      wp_let_zext32_imm (wp_bvp_match_l hML rfl rfl rfl rfl hp.valid h60 hmProg fun im him =>
      wp_bvp_check_const_special hCSpec rfl rfl rfl hp h60 (Or.inr rfl) hmProg
        fun rc hrc hok => by
        simp only [wp]; refine hQ.val rc hrc fun h1 M ρ assign ht => ?_
        rcases him with rfl | ⟨hEL, hEO, hEW, hEA, hEB⟩
        · exact absurd (hok h1).1 bvp_none_lt_absurd
        · dsimp only [Arg.val] at hEL hEO hEW hEA hEB
          have himV : BvpEvalBv nodes assign im.toNat w.toNat (BitVec.intMin w.toNat) := by
            have h := (hok h1).2.2 assign; dsimp only [Arg.val] at h; simpa using h
          exact bv_pred_nego_match hwf htyp hp htid htid32 hn hsr hkind (hArIn1 har1C)
            (int_proj_u16_eq hopEq hopNC) hc0 hsk0 hwEq hb0Eq hb0Ne hEL hEO hEW hEA hEB.symm
            ht himV))
      (fun _ => by simp only [wp]; exact hJafterNego () trivial))
      (fun _ => by simp only [wp]; exact hJafterNego () trivial)

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
