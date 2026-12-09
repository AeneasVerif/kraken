/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubArt1b
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import Init.Omega

/-!
# Sundance Standalone `StepOp.subArt` — FrameCalc WP Proofs Part 1c (`16..17`)

Closed `<= std3` FrameCalc WP proofs for `sc_bvp_check_bv_ext` (`16`) and
`sc_bvp_check_int_cmp` (`17`).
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

private structure HideQ1c (P : Prop) : Prop where
  val : P

private theorem op_zext_range_cases {op : UInt16}
    (hlo : NodeOp.bvZeroExtend.toUInt16.toNat ≤ op.toNat)
    (hhi : op.toNat ≤ NodeOp.bvRotateRight.toUInt16.toNat) :
    op = NodeOp.bvZeroExtend.toUInt16 ∨ op = NodeOp.bvSignExtend.toUInt16 ∨
    op = NodeOp.bvRepeat.toUInt16 ∨ op = NodeOp.bvRotateLeft.toUInt16 ∨
    op = NodeOp.bvRotateRight.toUInt16 := by
  have hlo' : 0x0057 ≤ op.toNat := hlo
  have hhi' : op.toNat ≤ 0x005B := hhi
  have hc : op.toNat = 0x0057 ∨ op.toNat = 0x0058 ∨ op.toNat = 0x0059 ∨
      op.toNat = 0x005A ∨ op.toNat = 0x005B := by omega
  rcases hc with h | h | h | h | h
  · exact Or.inl (u16_eq_of_toNat h)
  · exact Or.inr (Or.inl (u16_eq_of_toNat h))
  · exact Or.inr (Or.inr (Or.inl (u16_eq_of_toNat h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (u16_eq_of_toNat h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (u16_eq_of_toNat h))))

/-! ## 1. `sc_bvp_check_bv_ext_wp` (`16`) -/

private theorem bv_ext_udiv_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid b0 b1 q msk yz : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (har : n.ar = .inline2) (hop : n.op = NodeOp.bvudiv.toUInt16)
    (h0Lt : n.a0.toNat < tid) (h1Lt : n.a1.toNat < tid)
    (hb0E : b0 = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hb1E : b1 = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hb1Ne : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hOLt : bvpNid < u32At progBytes 3)
    (hOOp : bvpNodeField progBytes bvpNid 0 = opOr)
    (hOW : bvpNodeField progBytes bvpNid 1 = sr.a.toNat)
    (hOA : bvpNodeField progBytes bvpNid 2 = q)
    (hOB : bvpNodeField progBytes bvpNid 3 = msk)
    (hQLt : q < u32At progBytes 3)
    (hQOp : bvpNodeField progBytes q 0 = opUdiv)
    (hQW : bvpNodeField progBytes q 1 = sr.a.toNat)
    (hQA : bvpNodeField progBytes q 2 = b0)
    (hQB : bvpNodeField progBytes q 3 = b1)
    (hMsk : (sr.a.toNat = 1 ∧ yz = msk) ∨
      (msk < u32At progBytes 3 ∧ bvpNodeField progBytes msk 0 = opReplicate ∧
       bvpNodeField progBytes msk 1 = sr.a.toNat ∧
       bvpNodeField progBytes msk 2 = yz ∧ bvpNodeField progBytes msk 3 = sr.a.toNat))
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid)
    (hiz : ∀ v : BitVec sr.a.toNat, BvpEvalBv nodes assign b1 sr.a.toNat v →
      BvpEvalBv nodes assign yz 1 (BitVec.ofBool (v == 0#(sr.a.toNat)))) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨hwPos, _⟩ := resolveSort_bv_of_dagWf hwf hsr hk
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, _, _, _, _, hmatch⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hmatch
  obtain ⟨_, _, hev⟩ := evalBvNode_bin_same hwf htyp M ρ hlt hn hsr hk har hop rfl
    ⟨c0, c1, hc0, hc1, hmatch.2.2, hmatch.2.1.symm.trans hmatch.2.2⟩
  have hbv0 := artTmapValid_bv ht h0Lt hb0Ne hc0 (by rw [hmatch.2.2]; exact hsr) hk
  have hbv1 := artTmapValid_bv ht h1Lt hb1Ne hc1
    (by rw [← hmatch.2.1, hmatch.2.2]; exact hsr) hk
  rw [← hb0E] at hbv0; rw [← hb1E] at hbv1
  have hq := (bvpEvalBv_bin hp hQLt hQOp hQW hQA hQB hbv0 hbv1).2.2.2.2.2.1 rfl
  have hyz := hiz _ hbv1
  have hrep : sr.a.toNat = 1 * sr.a.toNat := (Nat.one_mul _).symm
  have hmskEv : BvpEvalBv nodes assign msk sr.a.toNat
      (hrep ▸ BitVec.replicate sr.a.toNat
        (BitVec.ofBool (evalBvNode prob M ρ sr.a.toNat n.a1.toNat == 0#(sr.a.toNat)))) := by
    rcases hMsk with ⟨hw1, rfl⟩ | ⟨hML, hMO, hMW, hMA, hMB⟩
    · generalize sr.a.toNat = ww at hw1 hrep hyz ⊢; subst hw1
      simpa [BitVec.replicate] using hyz
    · exact bvpEvalBv_replicate hp hML hMO hMW hMA hMB hrep hyz
  have hor := (bvpEvalBv_bin hp hOLt hOOp hOW hOA hOB hq hmskEv).2.1 rfl
  refine bvpNodeMatches_bv hn hsr hk ?_
  have h1 : evalBvNode prob M ρ sr.a.toNat tid =
      BitVec.smtUDiv (evalBvNode prob M ρ sr.a.toNat n.a0.toNat)
        (evalBvNode prob M ρ sr.a.toNat n.a1.toNat) := by
    conv => lhs; unfold evalBvNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
    rfl
  rw [h1, ← bv_smtUDiv_eq_or_mask hwPos]; exact hor

private theorem bv_ext_comp_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid b0 b1 d cw : Nat} {n c0 : NodeRec} {sr sk0 : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (har : n.ar = .inline2) (hop : n.op = NodeOp.bvcomp.toUInt16)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hcw : cw = sk0.a.toNat)
    (hb0E : b0 = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hb1E : b1 = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hb0Ne : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hb1Ne : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hDLt : d < u32At progBytes 3)
    (hDOp : bvpNodeField progBytes d 0 = opXor)
    (hDW : bvpNodeField progBytes d 1 = cw)
    (hDA : bvpNodeField progBytes d 2 = b0)
    (hDB : bvpNodeField progBytes d 3 = b1)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid)
    (hiz : ∀ v : BitVec cw, BvpEvalBv nodes assign d cw v →
      BvpEvalBv nodes assign bvpNid 1 (BitVec.ofBool (v == 0#cw))) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨h0Lt, h1Lt, hw1, c0', c1, hc0', hc1, sk0', hsk0', hk0, hcs, hev⟩ :=
    evalBvNode_bvcomp hwf htyp M ρ hlt hn hsr hk har hop
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hsk0, Option.some.injEq] at hsk0'; subst hsk0'
  have hbv0 := artTmapValid_bv ht h0Lt hb0Ne hc0 hsk0 hk0
  have hbv1 := artTmapValid_bv ht h1Lt hb1Ne hc1 (by rw [← hcs]; exact hsk0) hk0
  rw [← hb0E] at hbv0; rw [← hb1E] at hbv1
  subst hcw
  have hxor := (bvpEvalBv_bin hp hDLt hDOp hDW hDA hDB hbv0 hbv1).2.2.1 rfl
  have hcmp := hiz _ hxor
  rw [bv_comp_eq_is_zero_xor] at hcmp
  refine bvpNodeMatches_bv hn hsr hk ?_
  generalize sr.a.toNat = ww at hw1 ⊢; subst hw1
  rw [hev]; exact hcmp

private theorem eqRec_bv_symm {a b : Nat} (h : a = b) (v : BitVec b) :
    h.symm ▸ (h ▸ v) = v := by cases h; rfl

private theorem bv_rotl_zero {w : Nat} (x : BitVec w) : x.rotateLeft 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv_rotr_zero {w : Nat} (x : BitVec w) : x.rotateRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv_ext_intToBv_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {nodes : BinTree ProgNode}
    {tid bvpNid k : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (har : n.ar = .inline2) (hop : n.op = NodeOp.intToBv.toUInt16)
    (hnat : dagNatLitAt? (probToDag prob) n.a0.toNat = some k)
    (hkw : k = sr.a.toNat) (hwPos : 0 < sr.a.toNat)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (hc1 : ∃ c1 : NodeRec, prob.nodes[n.a1.toNat]? = some c1 ∧
      ∃ sk1 : SortRec, prob.sorts[c1.sortId.toNat]? = some sk1 ∧ sk1.kind = .int)
    (hproj : BvpEvalBv nodes assign bvpNid sr.a.toNat
      (BitVec.ofInt sr.a.toNat (evalIntNodeArt prob M ρ n.a1.toNat))) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨_, h1Lt, hev⟩ := evalBvNode_indexed hwf M ρ hlt hn hsr hk har hop rfl
  obtain ⟨c1, hc1', sk1, hsk1, hk1⟩ := hc1
  have hev1 := evalDagNode_int_of_typed hwf htyp M ρ (by omega) hc1' hsk1 hk1
  rw [hev1] at hev
  dsimp only [evalIndexedInline2Op] at hev
  rw [hnat, hkw] at hev
  simp only [Option.bind_eq_bind, Option.bind_some, hwPos, decide_true, beq_self_eq_true,
    Bool.and_self, ↓reduceIte] at hev
  refine bvpNodeMatches_bv hn hsr hk ?_
  have h1 : evalBvNode prob M ρ sr.a.toNat tid =
      BitVec.ofInt sr.a.toNat (evalIntNodeArt prob M ρ n.a1.toNat) := by
    conv => lhs; unfold evalBvNode; rw [hev]; simp only [↓reduceDIte]
    rfl
  rw [h1]; exact hproj

private theorem bv_ext_zext_sext_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {tmapBytes : List UInt8} {nodes : BinTree ProgNode}
    {tid bvpNid bx xw k ks : Nat} {n c1 : NodeRec} {sr sk1 : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (har : n.ar = .inline2)
    (hop : n.op = NodeOp.bvZeroExtend.toUInt16 ∨ n.op = NodeOp.bvSignExtend.toUInt16)
    (hnat : dagNatLitAt? (probToDag prob) n.a0.toNat = some k)
    (hc1 : prob.nodes[n.a1.toNat]? = some c1) (hsk1 : prob.sorts[c1.sortId.toNat]? = some sk1)
    (hxw : xw = sk1.a.toNat)
    (hbx : bx = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hbxNe : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hks : ks = 2 * k + if n.op = NodeOp.bvSignExtend.toUInt16 then 1 else 0)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid)
    (hext : ∀ v : BitVec xw, BvpEvalBv nodes assign bx xw v →
      BvpEvalBv nodes assign bvpNid (xw + ks / 2)
        (if ks % 2 = 1 then BitVec.signExtend (xw + ks / 2) v
         else BitVec.zeroExtend (xw + ks / 2) v)) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨_, c1', _, hc1', _, sk1', _, hsk1', hmatch⟩ := hbody
  rw [hc1, Option.some.injEq] at hc1'; subst hc1'
  rw [hsk1, Option.some.injEq] at hsk1'; subst hsk1'
  have hsum : sk1.a.toNat + k = sr.a.toNat ∧ sk1.kind = .bv := by
    rcases hop with h | h <;> rw [h, NodeOp.ofUInt16?_toUInt16] at hmatch <;>
      · obtain ⟨k', hk', hk1, _, hsrEq⟩ := hmatch
        rw [hnat, Option.some.injEq] at hk'; subst hk'; exact ⟨hsrEq.symm, hk1⟩
  have h1Lt : n.a1.toNat < tid := (prob_child_lt_inline2 hwf hlt hn har).2
  have hbv1 := artTmapValid_bv ht h1Lt hbxNe hc1 hsk1 hsum.2
  rw [← hbx] at hbv1
  subst hxw
  have hres := hext _ hbv1
  have hdiv : ks / 2 = k := by rw [hks]; split <;> omega
  have hmod : ks % 2 = if n.op = NodeOp.bvSignExtend.toUInt16 then 1 else 0 := by
    rw [hks]; split <;> omega
  have hhev := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc1 hsk1 hsum.2
  refine bvpNodeMatches_bv hn hsr hk ?_
  rcases hop with h | h
  · obtain ⟨_, _, hev⟩ := evalBvNode_indexed hwf M ρ hlt hn hsr hk har h rfl
    rw [hhev] at hev; dsimp only [evalIndexedInline2Op] at hev; rw [hnat] at hev
    simp only [Option.bind_eq_bind, Option.bind_some, hsum.1, beq_self_eq_true, ↓reduceIte] at hev
    have h1 : evalBvNode prob M ρ sr.a.toNat tid =
        hsum.1 ▸ BitVec.zeroExtend (sk1.a.toNat + k)
          (evalBvNode prob M ρ sk1.a.toNat n.a1.toNat) := by
      conv => lhs; unfold evalBvNode; rw [hev]; simp only [hsum.1, ↓reduceDIte]
      dsimp only [Bv.bvzeroExtend]
    have hne : n.op ≠ NodeOp.bvSignExtend.toUInt16 := by rw [h]; decide
    have hm0 : ks % 2 = 0 := by rw [hmod, ite_eq_right_iff.mpr (fun hh => absurd hh hne)]
    have hres' : BvpEvalBv nodes assign bvpNid (sk1.a.toNat + k)
        (BitVec.zeroExtend (sk1.a.toNat + k) (evalBvNode prob M ρ sk1.a.toNat n.a1.toNat)) := by
      have hfn : ∀ d m : Nat, d = k → m = 0 →
          BvpEvalBv nodes assign bvpNid (sk1.a.toNat + d)
            (if m = 1 then BitVec.signExtend (sk1.a.toNat + d)
                (evalBvNode prob M ρ sk1.a.toNat n.a1.toNat)
             else BitVec.zeroExtend (sk1.a.toNat + d)
                (evalBvNode prob M ρ sk1.a.toNat n.a1.toNat)) →
          BvpEvalBv nodes assign bvpNid (sk1.a.toNat + k)
            (BitVec.zeroExtend (sk1.a.toNat + k) (evalBvNode prob M ρ sk1.a.toNat n.a1.toNat)) := by
        rintro _ _ rfl rfl hv; exact hv
      exact hfn _ _ hdiv hm0 hres
    rw [h1]; generalize sr.a.toNat = ww at hsum ⊢; rcases hsum with ⟨rfl, _⟩; exact hres'
  · obtain ⟨_, _, hev⟩ := evalBvNode_indexed hwf M ρ hlt hn hsr hk har h rfl
    rw [hhev] at hev; dsimp only [evalIndexedInline2Op] at hev; rw [hnat] at hev
    simp only [Option.bind_eq_bind, Option.bind_some, hsum.1, beq_self_eq_true, ↓reduceIte] at hev
    have h1 : evalBvNode prob M ρ sr.a.toNat tid =
        hsum.1 ▸ BitVec.signExtend (sk1.a.toNat + k)
          (evalBvNode prob M ρ sk1.a.toNat n.a1.toNat) := by
      conv => lhs; unfold evalBvNode; rw [hev]; simp only [hsum.1, ↓reduceDIte]
      dsimp only [Bv.bvsignExtend]
    have hm1 : ks % 2 = 1 := by rw [hmod, ite_eq_left_iff.mpr (fun hh => absurd h hh)]
    have hres' : BvpEvalBv nodes assign bvpNid (sk1.a.toNat + k)
        (BitVec.signExtend (sk1.a.toNat + k) (evalBvNode prob M ρ sk1.a.toNat n.a1.toNat)) := by
      have hfn : ∀ d m : Nat, d = k → m = 1 →
          BvpEvalBv nodes assign bvpNid (sk1.a.toNat + d)
            (if m = 1 then BitVec.signExtend (sk1.a.toNat + d)
                (evalBvNode prob M ρ sk1.a.toNat n.a1.toNat)
             else BitVec.zeroExtend (sk1.a.toNat + d)
                (evalBvNode prob M ρ sk1.a.toNat n.a1.toNat)) →
          BvpEvalBv nodes assign bvpNid (sk1.a.toNat + k)
            (BitVec.signExtend (sk1.a.toNat + k) (evalBvNode prob M ρ sk1.a.toNat n.a1.toNat)) := by
        rintro _ _ rfl rfl hv; exact hv
      exact hfn _ _ hdiv hm1 hres
    rw [h1]; generalize sr.a.toNat = ww at hsum ⊢; rcases hsum with ⟨rfl, _⟩; exact hres'

private theorem bv_ext_repeat_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid bx k : Nat} {n c1 : NodeRec} {sr sk1 : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (har : n.ar = .inline2) (hop : n.op = NodeOp.bvRepeat.toUInt16)
    (hnat : dagNatLitAt? (probToDag prob) n.a0.toNat = some k)
    (hc1 : prob.nodes[n.a1.toNat]? = some c1) (hsk1 : prob.sorts[c1.sortId.toNat]? = some sk1)
    (hbx : bx = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hbxNe : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hcase : (k = 1 ∧ bvpNid = bx) ∨
      (bvpNid < u32At progBytes 3 ∧ bvpNodeField progBytes bvpNid 0 = opReplicate ∧
       bvpNodeField progBytes bvpNid 1 = sr.a.toNat ∧
       bvpNodeField progBytes bvpNid 2 = bx ∧ bvpNodeField progBytes bvpNid 3 = k))
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨_, c1', _, hc1', _, sk1', _, hsk1', hmatch⟩ := hbody
  rw [hc1, Option.some.injEq] at hc1'; subst hc1'
  rw [hsk1, Option.some.injEq] at hsk1'; subst hsk1'
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hmatch
  obtain ⟨k', hk', hkPos, hk1, _, hprod⟩ := hmatch
  rw [hnat, Option.some.injEq] at hk'; subst hk'
  have h1Lt : n.a1.toNat < tid := (prob_child_lt_inline2 hwf hlt hn har).2
  have hbv1 := artTmapValid_bv ht h1Lt hbxNe hc1 hsk1 hk1
  rw [← hbx] at hbv1
  obtain ⟨_, _, hev⟩ := evalBvNode_indexed hwf M ρ hlt hn hsr hk har hop rfl
  have hhev := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc1 hsk1 hk1
  rw [hhev] at hev; dsimp only [evalIndexedInline2Op] at hev; rw [hnat] at hev
  simp only [Option.bind_eq_bind, Option.bind_some, hkPos, decide_true, hprod, beq_self_eq_true,
    Bool.and_self, ↓reduceIte] at hev
  have h1 : evalBvNode prob M ρ sr.a.toNat tid =
      hprod ▸ BitVec.replicate k (evalBvNode prob M ρ sk1.a.toNat n.a1.toNat) := by
    conv => lhs; unfold evalBvNode; rw [hev]; simp only [hprod, ↓reduceDIte]
    dsimp only [Bv.bvrepeat]
  refine bvpNodeMatches_bv hn hsr hk ?_
  rw [h1]
  rcases hcase with ⟨rfl, rfl⟩ | ⟨hL, hO, hW, hA, hB⟩
  · generalize sr.a.toNat = ww at hprod ⊢; subst hprod
    have hrep1 : ∀ v : BitVec sk1.a.toNat,
        BitVec.replicate 1 v = (Nat.mul_one sk1.a.toNat).symm ▸ v := by
      intro v; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hcast : ∀ (m n : Nat) (h : m = n) (u : BitVec m) (j : Nat),
          (h ▸ u).getLsbD j = u.getLsbD j := by rintro _ _ rfl _ _; rfl
      rw [BitVec.getLsbD_replicate, hcast _ _ (Nat.mul_one sk1.a.toNat).symm v i]
      have hi1 : i < sk1.a.toNat := by omega
      simp [hi1, Nat.mod_eq_of_lt hi1]
    rw [hrep1]
    have hcast2 : ∀ (m n : Nat) (h : m = n) (v : BitVec m),
        BvpEvalBv nodes assign bvpNid m v → BvpEvalBv nodes assign bvpNid n (h ▸ v) := by
      rintro _ _ rfl _ hv; exact hv
    exact hcast2 _ _ (Nat.mul_one sk1.a.toNat).symm _ hbv1
  · exact bvpEvalBv_replicate hp hL hO hW hA hB hprod hbv1

private theorem bv_ext_rot_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid bx k : Nat} {n c1 : NodeRec} {sr sk1 : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (har : n.ar = .inline2)
    (hop : n.op = NodeOp.bvRotateLeft.toUInt16 ∨ n.op = NodeOp.bvRotateRight.toUInt16)
    (hnat : dagNatLitAt? (probToDag prob) n.a0.toNat = some k)
    (hc1 : prob.nodes[n.a1.toNat]? = some c1) (hsk1 : prob.sorts[c1.sortId.toNat]? = some sk1)
    (hbx : bx = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hbxNe : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hcase : (k % sr.a.toNat = 0 ∧ bvpNid = bx) ∨
      ∃ d : Nat, (d = k % sr.a.toNat ∨ d = k) ∧
        bvpNid < u32At progBytes 3 ∧
        bvpNodeField progBytes bvpNid 0 =
          (if n.op = NodeOp.bvRotateLeft.toUInt16 then opRotL else opRotR) ∧
        bvpNodeField progBytes bvpNid 1 = sr.a.toNat ∧
        bvpNodeField progBytes bvpNid 2 = bx ∧
        bvpNodeField progBytes bvpNid 3 = d)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨_, c1', _, hc1', _, sk1', _, hsk1', hmatch⟩ := hbody
  rw [hc1, Option.some.injEq] at hc1'; subst hc1'
  rw [hsk1, Option.some.injEq] at hsk1'; subst hsk1'
  have hsame : sk1.kind = .bv ∧ sr.a.toNat = sk1.a.toNat := by
    rcases hop with h | h <;> rw [h, NodeOp.ofUInt16?_toUInt16] at hmatch <;>
      · obtain ⟨k', hk', hk1, _, hwEq⟩ := hmatch; exact ⟨hk1, hwEq⟩
  have h1Lt : n.a1.toNat < tid := (prob_child_lt_inline2 hwf hlt hn har).2
  have hbv1 := artTmapValid_bv ht h1Lt hbxNe hc1 hsk1 hsame.1
  rw [← hbx] at hbv1
  have hhev := evalDagNode_bv_of_typed hwf htyp M ρ (by omega) hc1 hsk1 hsame.1
  refine bvpNodeMatches_bv hn hsr hk ?_
  have hwEq := hsame.2
  rcases hop with h | h
  · obtain ⟨_, _, hev⟩ := evalBvNode_indexed hwf M ρ hlt hn hsr hk har h rfl
    rw [hhev] at hev; dsimp only [evalIndexedInline2Op] at hev; rw [hnat, hwEq] at hev
    simp only [Option.bind_eq_bind, Option.bind_some, beq_self_eq_true, ↓reduceIte] at hev
    have h1 : evalBvNode prob M ρ sk1.a.toNat tid =
        (evalBvNode prob M ρ sk1.a.toNat n.a1.toNat).rotateLeft k := by
      conv => lhs; unfold evalBvNode; rw [hev]; simp only [↓reduceDIte]
      rfl
    generalize sr.a.toNat = ww at hwEq hcase ⊢; subst hwEq
    rw [h1]
    rcases hcase with ⟨hmod0, rfl⟩ | ⟨d, hd, hL, hO, hW, hA, hB⟩
    · rw [← bv_rotateLeft_mod, hmod0, bv_rotl_zero]; exact hbv1
    · rw [ite_eq_left_iff.mpr (fun hh => absurd h hh)] at hO
      have hr := (bvpEvalBv_un hp hL hO hW hA hB hbv1).2.1 rfl
      rcases hd with rfl | rfl
      · rw [bv_rotateLeft_mod] at hr; exact hr
      · exact hr
  · obtain ⟨_, _, hev⟩ := evalBvNode_indexed hwf M ρ hlt hn hsr hk har h rfl
    rw [hhev] at hev; dsimp only [evalIndexedInline2Op] at hev; rw [hnat, hwEq] at hev
    simp only [Option.bind_eq_bind, Option.bind_some, beq_self_eq_true, ↓reduceIte] at hev
    have h1 : evalBvNode prob M ρ sk1.a.toNat tid =
        (evalBvNode prob M ρ sk1.a.toNat n.a1.toNat).rotateRight k := by
      conv => lhs; unfold evalBvNode; rw [hev]; simp only [↓reduceDIte]
      rfl
    generalize sr.a.toNat = ww at hwEq hcase ⊢; subst hwEq
    rw [h1]
    rcases hcase with ⟨hmod0, rfl⟩ | ⟨d, hd, hL, hO, hW, hA, hB⟩
    · rw [← bv_rotateRight_mod, hmod0, bv_rotr_zero]; exact hbv1
    · have hne : n.op ≠ NodeOp.bvRotateLeft.toUInt16 := by rw [h]; decide
      rw [ite_eq_right_iff.mpr (fun hh => absurd hh hne)] at hO
      have hr := (bvpEvalBv_un hp hL hO hW hA hB hbv1).2.2 rfl
      rcases hd with rfl | rfl
      · rw [bv_rotateRight_mod] at hr; exact hr
      · exact hr

private theorem bv_ext_extract_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes tmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid lo bx : Nat} {n : NodeRec} {sr : SortRec} {p1 p2 : TermId}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bv)
    (har : n.ar = .pooled) (hop : n.op = NodeOp.bvextract.toUInt16)
    (hp1 : prob.pool[n.a0.toNat + 1]? = some p1)
    (hp2 : prob.pool[n.a0.toNat + 2]? = some p2)
    (hlo : dagNatLitAt? (probToDag prob) p1.toNat = some lo)
    (hbx : bx = (rd32Bs tmapBytes (4 * p2.toNat)).toNat)
    (hbxNe : rd32Bs tmapBytes (4 * p2.toNat) ≠ 0xFFFFFFFF)
    (hL : bvpNid < u32At progBytes 3)
    (hO : bvpNodeField progBytes bvpNid 0 = opExtract)
    (hW : bvpNodeField progBytes bvpNid 1 = sr.a.toNat)
    (hA : bvpNodeField progBytes bvpNid 2 = lo)
    (hB : bvpNodeField progBytes bvpNid 3 = bx)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes tid) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  obtain ⟨_, _, _, p1', p2', _, hp1', hp2', _, lo', _, hlo', c2, hc2, hp2Lt, sk2, hsk2, hk2,
    _, _, _, hev⟩ := evalBvNode_bvextract hwf htyp M ρ hlt hn hsr hk har hop
  rw [hp1, Option.some.injEq] at hp1'; subst hp1'
  rw [hp2, Option.some.injEq] at hp2'; subst hp2'
  rw [hlo, Option.some.injEq] at hlo'; subst hlo'
  have hbv2 := artTmapValid_bv ht hp2Lt hbxNe hc2 hsk2 hk2
  rw [← hbx] at hbv2
  have hex := bvpEvalBv_extract hp hL hO hW hA hB hbv2
  exact bvpNodeMatches_bv hn hsr hk (by rw [hev]; exact hex)

private theorem bv64_lowbit_one_of_ne_zero {x : BitVec 64} (hne : (x &&& (1 : BitVec 64)) ≠ 0#64) :
    (x &&& 1#64) = 1#64 := by
  have hlt2 : (x &&& 1#64).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 1]; omega
  have hne0 : (x &&& 1#64).toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  exact BitVec.eq_of_toNat_eq (by rw [show (1#64).toNat = 1 from rfl]; omega)

private theorem bv_ext_zext_width_lt {prob : SundanceProb} (htyp : ProbTyped prob)
    {tid k : Nat} {n c1 : NodeRec} {sr sk1 : SortRec}
    (hlt : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (har : n.ar = .inline2)
    (hop : n.op = NodeOp.bvZeroExtend.toUInt16 ∨ n.op = NodeOp.bvSignExtend.toUInt16)
    (hnat : dagNatLitAt? (probToDag prob) n.a0.toNat = some k)
    (hc1 : prob.nodes[n.a1.toNat]? = some c1) (hsk1 : prob.sorts[c1.sortId.toNat]? = some sk1) :
    sk1.a.toNat + k < 2 ^ 32 := by
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid hlt
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [har] at hbody
  obtain ⟨_, c1', _, hc1', _, sk1', _, hsk1', hmatch⟩ := hbody
  rw [hc1, Option.some.injEq] at hc1'; subst hc1'
  rw [hsk1, Option.some.injEq] at hsk1'; subst hsk1'
  rcases hop with h | h <;> rw [h, NodeOp.ofUInt16?_toUInt16] at hmatch <;>
    · obtain ⟨k', hk', _, _, hsrEq⟩ := hmatch
      rw [hnat, Option.some.injEq] at hk'; subst hk'
      rw [← hsrEq]; exact UInt32.toNat_lt sr.a

private theorem bvp_is_zero_width_cast {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {b1 yz w1 w2 : Nat} (hw : w1 = w2)
    (h : ∀ vx : BitVec w1, BvpEvalBv nodes assign b1 w1 vx →
      BvpEvalBv nodes assign yz 1 (BitVec.ofBool (vx == 0#w1))) :
    ∀ vx : BitVec w2, BvpEvalBv nodes assign b1 w2 vx →
      BvpEvalBv nodes assign yz 1 (BitVec.ofBool (vx == 0#w2)) := by
  subst hw; exact h

theorem sc_bvp_check_bv_ext_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hNat : Γ.Has "sc_read_nat_lit" scReadNatLitSpec)
    (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec)
    (hML : Γ.Has "sc_bvp_match_l" scBvpMatchLSpec)
    (hMR : Γ.Has "sc_bvp_match_r" scBvpMatchRSpec)
    (hBin : Γ.Has "sc_bvp_match_bin" scBvpMatchBinSpec)
    (hExt : Γ.Has "sc_bvp_check_ext" scBvpCheckExtSpec)
    (hIsZero : Γ.Has "sc_bvp_check_is_zero" scBvpCheckIsZeroSpec)
    (hFold : Γ.Has "sc_bvp_check_fold" scBvpCheckFoldSpec)
    (hIntProj : Γ.Has "sc_bvp_check_int_proj" scBvpCheckIntProjSpec) :
    ∀ xs m Q X, scBvpCheckBvExtSpec xs m Q X → Func.wp Γ sc_bvp_check_bv_ext_body xs m Q X := by
  rintro ⟨probPtr, progPtr, tmapPtr, tid, bvpNid, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, progBytes, tmapBytes, vars, cwords, nodes, prog, n, sr, R,
     hprob, hwf, htyp, hp, h60, htid, hn, hsr, hkind, htmap, htmap60, hm, hQ_raw⟩
  have hQ := HideQ1c.mk hQ_raw; clear hQ_raw; unfold Func.wp sc_bvp_check_bv_ext_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have pv := ProbWireView.of_decode hprob
  have hmProb : (bytes probPtr probBytes ⋆ (bytes progPtr progBytes ⋆
      bytes tmapPtr tmapBytes ⋆ R)) mem := by framecalc using hm
  have hmProg : (bytes progPtr progBytes ⋆ (bytes probPtr probBytes ⋆
      bytes tmapPtr tmapBytes ⋆ R)) mem := by framecalc using hm
  have hmTmap : (bytes tmapPtr tmapBytes ⋆ (bytes probPtr probBytes ⋆
      bytes progPtr progBytes ⋆ R)) mem := by framecalc using hm
  have hsidLt : n.sortId.toNat < prob.sorts.size := (hwf.1.2 _ htid n hn).2.1
  have htid32 : tid.toNat < 2 ^ 32 := Nat.lt_trans htid pv.nNodes_lt
  obtain ⟨hwPos, _⟩ := resolveSort_bv_of_dagWf hwf hsr hkind
  obtain ⟨n', hn', ha0E, ha1E, hopE, harE, hsidE⟩ := pv.node_get tid.toNat htid
  obtain ⟨sr', hsr', _, hraE⟩ := pv.sort_get n.sortId.toNat hsidLt
  rw [hn, Option.some.injEq] at hn'; subst hn'; rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  refine wp_probSec_var hProbSec pv hmProb (v := prob.hdr.layout.sortOff) rfl
    (by have := pv.sort_bound; omega) fun sortOff hSortOff => wp_probSec_var hProbSec pv hmProb
    (v := prob.hdr.layout.nodeOff) rfl (by have := pv.node_bound; omega) fun nodeOff hNodeOff =>
    wp_probSec_var hProbSec pv hmProb (v := prob.hdr.layout.poolOff) rfl
    (by have := pv.pool_bound; omega) fun poolOff hPoolOff => wp_probSec_var hProbSec pv hmProb
    (v := prob.hdr.layout.litOff) rfl (by have := pv.lit_bound; omega) fun litOff hLitOff =>
    wp_rd32_var hRd32 rfl hmProb pv.len_lt (show (24 : BitVec 64).toNat = 24 from rfl)
    (by have := pv.len_64; omega) fun nLit hnLitEq => ?_
  have hnLitSz : nLit.toNat = prob.lits.size := by rw [hnLitEq, pv.nLit_eq]
  have hrec0 : (nodeOff + tid * (16 : BitVec 64)).toNat =
      prob.hdr.layout.nodeOff + 16 * tid.toNat :=
    bv64_add_mul_lt (by have := pv.len_lt; have := pv.node_bound; omega) htid32 (by omega)
      (by have := pv.node_bound; omega) pv.len_lt _ _ _ hNodeOff rfl rfl
  refine wp_let_mul_vi (wp_let_add_vv (wp_rd32_var hRd32 rfl hmProb pv.len_lt hrec0
    (by have := pv.node_bound; omega) fun a0 ha0Eq => wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb
    pv.len_lt (bv64_nodeField_off (id := tid.toNat) (off := 4) pv hNodeOff rfl rfl htid (by decide))
    (by have := pv.node_bound; omega) fun a1 ha1Eq => wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb
    pv.len_lt (bv64_nodeField_off (id := tid.toNat) (off := 8) pv hNodeOff rfl rfl htid (by decide))
    (by have := pv.node_bound; omega) fun w2 hw2Eq => wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb
    pv.len_lt (bv64_nodeField_off (id := tid.toNat) (off := 12) pv hNodeOff rfl rfl htid
      (by decide)) (by have := pv.node_bound; omega) fun sid hsidEq => ?_)))))
  rw [← ha0E] at ha0Eq; rw [← ha1E] at ha1Eq; rw [← hsidE] at hsidEq; dsimp only
  refine wp_let_and_vi (wp_let_shr_vi (wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi
    (wp_rd32_var hRd32 rfl hmProb pv.len_lt (bv64_sortField_off pv hSortOff hsidEq
      (show (8 : BitVec 64).toNat = 8 from rfl) hsidLt (by omega))
      (by have := pv.sort_bound; omega) fun w hwEq => ?_)))))
  rw [← hraE] at hwEq; dsimp only
  have hopEq := bvp_w2_op_eq hw2Eq hopE; have harEq := bvp_w2_ar_eq hw2Eq harE
  have hArIn2 := bvp_ar_eq (want := .inline2) harEq
  have hArPool := bvp_ar_eq (want := .pooled) harEq
  -- Group 1: fall-through after `BV_UDIV`
  refine wp_join_grp_mem (ts := []) (fun () => True)
    (fun ⟨⟩ _ => ?_) (fun JafterUdiv hJafterUdiv => ?_)
  · -- Group 2: fall-through after `BV_COMP`
    refine wp_join_grp_mem (ts := []) (fun () => True)
      (fun ⟨⟩ _ => ?_) (fun JafterComp hJafterComp => ?_)
    · -- Group 3: fall-through after indexed ops (`BV_ZEXT..BV_ROTR | INT_TO_BV`)
      refine wp_join_grp_mem (ts := []) (fun () => True)
        (fun ⟨⟩ _ => ?_) (fun JafterIdx hJafterIdx => ?_)
      · -- Group 4: fall-through after `BV_EXTRACT`
        refine wp_join_grp_mem (ts := []) (fun () => True)
          (fun ⟨⟩ _ => ?_) (fun JafterExt hJafterExt => ?_)
        · -- Branch 5: `if (ar == SC_AR_POOLED)` fold
          refine wp_join_grp_mem (ts := []) (fun () => True)
            (fun ⟨⟩ _ => by simp only [wp]; exact hret0) (fun Jret0 hJret0 => ?_)
          refine wp_let_cmp_eq_imm_split (fun harPC => ?_)
            (fun _ => by simp only [wp]; exact hJret0 () trivial)
          have harP := hArPool harPC
          refine wp_join_grp_mem (ts := [i64])
            (fun (want, ()) =>
              want = 0xFFFFFFFF#64 ∨
              (want.toNat = opAnd ∧ n.op = NodeOp.bvand.toUInt16) ∨
              (want.toNat = opOr ∧ n.op = NodeOp.bvor.toUInt16) ∨
              (want.toNat = opXor ∧ n.op = NodeOp.bvxor.toUInt16) ∨
              (want.toNat = opAdd ∧ n.op = NodeOp.bvadd.toUInt16) ∨
              (want.toNat = opMul ∧ n.op = NodeOp.bvmul.toUInt16) ∨
              (want.toNat = opAppend ∧ n.op = NodeOp.bvconcat.toUInt16))
            (fun ⟨want, ⟨⟩⟩ hwant => ?_) (fun Jw hJw => ?_)
          · refine wp_let_cmp_ne_imm_split (fun hne => ?_)
              (fun _ => by simp only [wp]; exact hJret0 () trivial)
            refine wp_bvp_check_fold hFold rfl rfl rfl hprob hwf htyp hp h60 htid hn harP
              htmap htmap60 (hwant.elim (fun h => absurd h hne)
                (fun h => Or.inr (Or.inr (Or.inr h)))) hm fun rc hrc hok => ?_
            simp only [wp]; exact hQ.val rc hrc hok
          · refine wp_let_cmp_eq_imm_split (fun h => wp_let_zext32_imm (by
              simp only [wp]; exact hJw _ (Or.inr (Or.inl ⟨rfl, int_proj_u16_eq hopEq h⟩))))
              (fun _ => wp_fwd_i64 hJw fun Jw hJw => wp_let_cmp_eq_imm_split (fun h =>
                wp_let_zext32_imm (by simp only [wp]; exact hJw _ (Or.inr (Or.inr (Or.inl
                  ⟨rfl, int_proj_u16_eq hopEq h⟩)))))
                (fun _ => wp_fwd_i64 hJw fun Jw hJw => wp_let_cmp_eq_imm_split (fun h =>
                  wp_let_zext32_imm (by simp only [wp]; exact hJw _ (Or.inr (Or.inr (Or.inr
                    (Or.inl ⟨rfl, int_proj_u16_eq hopEq h⟩))))))
                  (fun _ => wp_fwd_i64 hJw fun Jw hJw => wp_let_cmp_eq_imm_split (fun h =>
                    wp_let_zext32_imm (by simp only [wp]; exact hJw _ (Or.inr (Or.inr (Or.inr
                      (Or.inr (Or.inl ⟨rfl, int_proj_u16_eq hopEq h⟩)))))))
                    (fun _ => wp_fwd_i64 hJw fun Jw hJw => wp_let_cmp_eq_imm_split (fun h =>
                      wp_let_zext32_imm (by simp only [wp]; exact hJw _ (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr (Or.inl ⟨rfl, int_proj_u16_eq hopEq h⟩))))))))
                      (fun _ => wp_fwd_i64 hJw fun Jw hJw => wp_let_cmp_eq_imm_split (fun h =>
                        wp_let_zext32_imm (by simp only [wp]; exact hJw _ (Or.inr (Or.inr (Or.inr
                          (Or.inr (Or.inr (Or.inr ⟨rfl, int_proj_u16_eq hopEq h⟩))))))))
                        (fun _ => by
                          simp only [wp]; exact hJw (0xFFFFFFFF#64, ()) (Or.inl rfl)))))))
        · -- Branch 4 check: `if (ar == SC_AR_POOLED && op == SC_OP_BV_EXTRACT && a1 == 3)`
          refine wp_let_cmp_eq_imm_split (fun harPC => wp_let_cmp_eq_imm_split (fun hopEC =>
            wp_let_cmp_eq_imm_split (fun ha13C => ?_)
            (fun _ => by simp only [wp]; exact hJafterExt () trivial))
            (fun _ => by simp only [wp]; exact hJafterExt () trivial))
            (fun _ => by simp only [wp]; exact hJafterExt () trivial)
          have harP := hArPool harPC
          have hopEx := int_proj_u16_eq (want := .bvextract) hopEq hopEC
          have ha13N : n.a1.toNat = 3 := by
            have := congrArg BitVec.toNat ha13C; rw [ha1Eq] at this; exact this
          have hpoolLe : n.a0.toNat + 3 ≤ prob.pool.size := by
            obtain ⟨_, hn', _, _, hbody⟩ := htyp.2 tid.toNat htid
            rw [hn, Option.some.injEq] at hn'; subst hn'; rw [harP] at hbody; have := hbody.1; omega
          have hp1 := pv.pool_get (n.a0.toNat + 1) (by omega)
          have hp2 := pv.pool_get (n.a0.toNat + 2) (by omega)
          have hp1Lt := prob_child_lt_pooled (k := 1) hwf htid hn harP (by omega) (by omega) hp1
          have hp2Lt := prob_child_lt_pooled (k := 2) hwf htid hn harP (by omega) (by omega) hp2
          have ha01 : (a0 + (1 : BitVec 64)).toNat = n.a0.toNat + 1 := by
            rw [BitVec.toNat_add, ha0Eq, show (1 : BitVec 64).toNat = 1 from rfl]
            exact Nat.mod_eq_of_lt (by have := UInt32.toNat_lt n.a0; omega)
          have ha02 : (a0 + (2 : BitVec 64)).toNat = n.a0.toNat + 2 := by
            rw [BitVec.toNat_add, ha0Eq, show (2 : BitVec 64).toNat = 2 from rfl]
            exact Nat.mod_eq_of_lt (by have := UInt32.toNat_lt n.a0; omega)
          refine wp_let_add_vi (wp_let_mul_vi (wp_let_add_vv (wp_rd32_var hRd32 rfl hmProb pv.len_lt
            (bv64_pool_off pv hPoolOff ha01 (by omega)) (by have := pv.pool_bound; omega)
            fun p1Bv hp1Eq => wp_read_nat_lit hNat rfl hmProb hprob hwf hSortOff hNodeOff hLitOff
            hnLitSz (by dsimp only [Arg.val]; rw [hp1Eq]; omega) fun loEnc hloEnc =>
            wp_let_add_vi (wp_let_mul_vi (wp_let_add_vv (wp_rd32_var hRd32 rfl hmProb pv.len_lt
            (bv64_pool_off pv hPoolOff ha02 (by omega)) (by have := pv.pool_bound; omega)
            fun p2Bv hp2Eq => wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
            (bv64_tmap_off4 hp2Eq hp2Lt htmap htmap60) (by omega) fun bx hbxEq =>
            wp_let_and_vi (wp_let_cmp_eq_imm_ret0 hret0 fun hloNe0 =>
            wp_let_cmp_eq_imm_ret0 hret0 fun hbxNeBv => wp_let_zext32_imm (wp_let_shr_vi
            (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
              fun rc hrc hok => ?_))))))))))
          have hloNat := (hloEnc (bv64_lowbit_one_of_ne_zero hloNe0)).2
          dsimp only [Arg.val] at hloNat; rw [hp1Eq] at hloNat
          have hbxNe := bvp_tmap_ne_none hbxEq hbxNeBv
          simp only [wp]; refine hQ.val rc hrc fun h1 M ρ assign ht => ?_
          obtain ⟨hL, hO, hW, hA, hB⟩ := hok h1
          dsimp only [Arg.val] at hL hO hW hA hB; rw [hwEq] at hW
          rw [show (1 : BitVec 64).toNat % 64 = 1 from rfl] at hA
          exact bv_ext_extract_match hwf htyp hp htid hn hsr hkind harP hopEx hp1 hp2 hloNat hbxEq
            hbxNe hL hO hW hA hB ht
      · -- Branch 3 check: `ar == INLINE2 && ((op >= ZEXT && op <= ROTR) || op == INT_TO_BV)`
        refine wp_let_cmp_eq_imm_split (fun har2C => ?_)
          (fun _ => by simp only [wp]; exact hJafterIdx () trivial)
        have har2 := hArIn2 har2C
        refine wp_join_grp_mem (ts := [])
          (fun () => n.op = NodeOp.intToBv.toUInt16 ∨
            n.op = NodeOp.bvZeroExtend.toUInt16 ∨ n.op = NodeOp.bvSignExtend.toUInt16 ∨
            n.op = NodeOp.bvRepeat.toUInt16 ∨ n.op = NodeOp.bvRotateLeft.toUInt16 ∨
            n.op = NodeOp.bvRotateRight.toUInt16)
          (fun ⟨⟩ hopIdx => ?_) (fun Jidx hJidx => ?_)
        · obtain ⟨h0Lt, h1Lt⟩ := prob_child_lt_inline2 hwf htid hn har2
          refine wp_read_nat_lit hNat rfl hmProb hprob hwf hSortOff hNodeOff hLitOff hnLitSz
            (by dsimp only [Arg.val]; rw [ha0Eq]; omega) fun kenc hkenc => ?_
          dsimp only
          refine wp_let_and_vi (wp_let_cmp_eq_imm_ret0 hret0 fun hkNe0 => ?_)
          obtain ⟨hk32, hkNat⟩ := hkenc (bv64_lowbit_one_of_ne_zero hkNe0)
          dsimp only [Arg.val] at hkNat; rw [ha0Eq] at hkNat
          refine wp_let_shr_vi ?_; dsimp only
          have hkBvEq : (kenc >>> ((1 : BitVec 64).toNat % 64)).toNat =
              (kenc >>> (1 : Nat)).toNat := rfl
          refine wp_let_cmp_eq_imm_split (fun hI2B => ?_) (fun hNotI2B => ?_)
          · -- `INT_TO_BV`
            have hopI := int_proj_u16_eq (want := .intToBv) hopEq hI2B
            refine wp_join_grp_mem (ts := [i64])
              (fun (rc, ()) => (rc = 0#64 ∨ rc = 1#64) ∧
                (rc = 1#64 → ∀ (M : Model (probToSig prob)) (ρ : VarEnv M)
                  (assign : BVExpr.Assignment),
                  ArtTmapValid prob M ρ assign nodes tmapBytes tid.toNat →
                  BvpNodeMatches prob M ρ assign nodes tid.toNat bvpNid.toNat))
              (fun ⟨rc, ⟨⟩⟩ h => by simp only [wp]; exact hQ.val rc h.1 h.2)
              (fun Jret hJret => ?_)
            refine wp_let_cmp_eq_split (fun hkwC => ?_)
              (fun _ => by simp only [wp]; exact hJret (0#64, ()) ⟨Or.inl rfl,
                fun h => absurd h (by decide)⟩)
            have hkw : (kenc >>> (1 : Nat)).toNat = sr.a.toNat := by
              have := congrArg BitVec.toNat hkwC; rw [hwEq] at this; exact this
            have hwSh : (w <<< ((1 : BitVec 64).toNat % 64)).toNat = 2 * sr.a.toNat := by
              rw [BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat % 64 = 1 from rfl,
                hwEq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by have := UInt32.toNat_lt sr.a; omega)]
              omega
            refine wp_let_shl_vi ?_; dsimp only
            refine wp_bvp_check_int_proj hIntProj rfl rfl rfl hprob hwf htyp hp h60
              (by dsimp only [Arg.val]; rw [hwSh]; have := UInt32.toNat_lt sr.a; omega)
              (by dsimp only [Arg.val]; rw [ha1Eq]; exact h1Lt) (Nat.le_of_lt htid) htmap htmap60
              hm fun rc hrc hok => ?_
            simp only [wp]; refine hJret (rc, ()) ⟨hrc, fun h1 M ρ assign ht => ?_⟩
            obtain ⟨_, hc1, hproj⟩ := hok h1
            have hpr := (hproj M ρ assign ht).1
            dsimp only [Arg.val] at hpr hc1; rw [ha1Eq] at hc1; rw [ha1Eq, hwSh] at hpr
            rw [show 2 * sr.a.toNat / 2 = sr.a.toNat by omega] at hpr
            exact bv_ext_intToBv_match hwf htyp htid hn hsr hkind har2 hopI hkNat hkw hwPos hc1 hpr
          · -- `BV_ZEXT` / `SEXT` / `REPEAT` / `ROTL` / `ROTR`
            have hopBvIdx : n.op = NodeOp.bvZeroExtend.toUInt16 ∨
                n.op = NodeOp.bvSignExtend.toUInt16 ∨ n.op = NodeOp.bvRepeat.toUInt16 ∨
                n.op = NodeOp.bvRotateLeft.toUInt16 ∨ n.op = NodeOp.bvRotateRight.toUInt16 :=
              hopIdx.resolve_left fun h => hNotI2B (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl))
            have ha1Sz : n.a1.toNat < prob.nodes.size := by omega
            obtain ⟨c1, hc1, _, _, _, _, hxsidE⟩ := pv.node_get n.a1.toNat ha1Sz
            have hxsidLt : c1.sortId.toNat < prob.sorts.size := (hwf.1.2 _ ha1Sz c1 hc1).2.1
            obtain ⟨sk1, hsk1, _, hxwE⟩ := pv.sort_get c1.sortId.toNat hxsidLt
            refine wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
              (bv64_tmap_off4 ha1Eq h1Lt htmap htmap60) (by omega) fun bx hbxEq =>
              wp_let_cmp_eq_imm_ret0 hret0 fun hbxNeBv => wp_let_mul_vi (wp_let_add_vv
              (wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb pv.len_lt
              (bv64_nodeField_off pv hNodeOff ha1Eq (show (12 : BitVec 64).toNat = 12 from rfl)
                ha1Sz (by decide)) (by have := pv.node_bound; omega) fun xsid hxsidEq =>
              wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb pv.len_lt
              (bv64_sortField_off pv hSortOff (by rw [← hxsidE] at hxsidEq; exact hxsidEq)
                (show (8 : BitVec 64).toNat = 8 from rfl) hxsidLt (by decide))
              (by have := pv.sort_bound; omega) fun xw hxwEq => ?_)))))))
            have hbxNe := bvp_tmap_ne_none hbxEq hbxNeBv
            rw [← hxwE] at hxwEq; dsimp only
            refine wp_let_cmp_eq_imm_split (fun hZe => ?_) (fun hNotZe => ?_)
            · -- `BV_ZEXT`
              have hopZe := int_proj_u16_eq (want := .bvZeroExtend) hopEq hZe
              have hkSh : ((kenc >>> ((1 : BitVec 64).toNat % 64)) <<<
                  ((1 : BitVec 64).toNat % 64)).toNat = 2 * (kenc >>> (1 : Nat)).toNat := by
                rw [BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat % 64 = 1 from rfl,
                  Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
              have hsumLt := bv_ext_zext_width_lt htyp htid hn hsr har2 (Or.inl hopZe) hkNat
                hc1 hsk1
              refine wp_let_shl_vi ?_; dsimp only
              refine wp_bvp_check_ext hExt rfl rfl rfl rfl hp h60
                (by dsimp only [Arg.val]; rw [hxwEq, hkSh]; omega)
                hmProg fun rc hrc hok => ?_
              simp only [wp]; refine hQ.val rc hrc fun h1 M ρ assign ht => ?_
              have hok' := hok h1 assign; dsimp only [Arg.val] at hok'
              exact bv_ext_zext_sext_match hwf htyp htid hn hsr hkind har2 (Or.inl hopZe) hkNat
                hc1 hsk1 hxwEq hbxEq hbxNe
                (by rw [hkSh, ite_eq_right_iff.mpr (by rw [hopZe]; decide)]; omega) ht hok'
            · refine wp_let_cmp_eq_imm_split (fun hSe => ?_) (fun hNotSe => ?_)
              · -- `BV_SEXT`
                have hopSe := int_proj_u16_eq (want := .bvSignExtend) hopEq hSe
                have hkSh := bv64_shl1_or_bit (d := kenc >>> ((1 : BitVec 64).toNat % 64))
                  (isSgn := (1 : BitVec 64)) (bit := 1) hkBvEq
                  (show (1 : BitVec 64).toNat = 1 from rfl) (by omega) (by omega)
                have hsumLt := bv_ext_zext_width_lt htyp htid hn hsr har2 (Or.inr hopSe) hkNat
                  hc1 hsk1
                refine wp_let_shl_vi (wp_let_or_vi ?_); dsimp only
                refine wp_bvp_check_ext hExt rfl rfl rfl rfl hp h60
                  (by dsimp only [Arg.val]; rw [hxwEq, hkSh]; omega)
                  hmProg fun rc hrc hok => ?_
                simp only [wp]; refine hQ.val rc hrc fun h1 M ρ assign ht => ?_
                have hok' := hok h1 assign; dsimp only [Arg.val] at hok'
                exact bv_ext_zext_sext_match hwf htyp htid hn hsr hkind har2 (Or.inr hopSe) hkNat
                  hc1 hsk1 hxwEq hbxEq hbxNe
                  (by rw [hkSh, ite_eq_left_iff.mpr (fun hh => absurd hopSe hh)]) ht hok'
              · refine wp_let_cmp_eq_imm_split (fun hRep => ?_) (fun hNotRep => ?_)
                · -- `BV_REPEAT`
                  have hopRep := int_proj_u16_eq (want := .bvRepeat) hopEq hRep
                  refine wp_let_cmp_eq_imm_split (fun hkEq1 => ?_) (fun _ => ?_)
                  · refine wp_let_ret_bool_eq (fun hnidBx => ?_) (fun _ => hret0)
                    refine hQ.val 1#64 (Or.inr rfl) fun _ M ρ assign ht =>
                      bv_ext_repeat_match hwf htyp hp htid hn hsr hkind har2 hopRep hkNat hc1 hsk1
                        hbxEq hbxNe (Or.inl ⟨congrArg BitVec.toNat hkEq1,
                          congrArg BitVec.toNat hnidBx⟩) ht
                  · refine wp_let_zext32_imm ?_; dsimp only
                    refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
                      fun rc hrc hok => ?_
                    simp only [wp]; refine hQ.val rc hrc fun h1 M ρ assign ht => ?_
                    obtain ⟨hL, hO, hW, hA, hB⟩ := hok h1
                    dsimp only [Arg.val] at hL hO hW hA hB; rw [hwEq] at hW
                    exact bv_ext_repeat_match hwf htyp hp htid hn hsr hkind har2 hopRep hkNat hc1
                      hsk1 hbxEq hbxNe (Or.inr ⟨hL, hO, hW, hA, hB⟩) ht
                · -- `BV_ROTL` / `BV_ROTR`
                  have hopRot : n.op = NodeOp.bvRotateLeft.toUInt16 ∨
                      n.op = NodeOp.bvRotateRight.toUInt16 := by
                    rcases hopBvIdx with h | h | h | h | h
                    · exact absurd (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl)) hNotZe
                    · exact absurd (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl)) hNotSe
                    · exact absurd (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl)) hNotRep
                    · exact Or.inl h
                    · exact Or.inr h
                  have hwNe0 : w ≠ 0#64 := fun h => by
                    have := congrArg BitVec.toNat h; rw [hwEq] at this
                    rw [show (0#64).toNat = 0 from rfl] at this; omega
                  refine wp_let_urem_vv hwNe0 ?_; dsimp only
                  have hremEq : ((kenc >>> ((1 : BitVec 64).toNat % 64)) % w).toNat =
                      (kenc >>> (1 : Nat)).toNat % sr.a.toNat := by
                    rw [BitVec.toNat_umod, hkBvEq, hwEq]
                  refine wp_join_grp_mem (ts := []) (fun () => True)
                    (fun ⟨⟩ _ => ?_) (fun Jrot hJrot => ?_)
                  · refine wp_join_grp_mem (ts := [i64])
                      (fun (rop, ()) => rop.toNat =
                        if n.op = NodeOp.bvRotateLeft.toUInt16 then opRotL else opRotR)
                      (fun ⟨rop, ⟨⟩⟩ hrop => ?_) (fun Jrop hJrop => ?_)
                    · refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
                        fun rc1 hrc1 hok1 => ?_
                      dsimp only
                      refine wp_let_cmp_eq_imm_split (fun hrc1_1 => ?_) (fun _ => ?_)
                      · simp only [wp]; refine hQ.val 1#64 (Or.inr rfl) fun _ M ρ assign ht => ?_
                        obtain ⟨hL, hO, hW, hA, hB⟩ := hok1 hrc1_1
                        dsimp only [Arg.val] at hL hO hW hA hB
                        rw [hwEq] at hW; rw [hrop] at hO; rw [hremEq] at hB
                        exact bv_ext_rot_match hwf htyp hp htid hn hsr hkind har2 hopRot hkNat hc1
                          hsk1 hbxEq hbxNe (Or.inr ⟨_, Or.inl rfl, hL, hO, hW, hA, hB⟩) ht
                      · refine wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
                          fun rc2 hrc2 hok2 => ?_
                        simp only [wp]; refine hQ.val rc2 hrc2 fun h2 M ρ assign ht => ?_
                        obtain ⟨hL, hO, hW, hA, hB⟩ := hok2 h2
                        dsimp only [Arg.val] at hL hO hW hA hB
                        rw [hwEq] at hW; rw [hrop] at hO
                        exact bv_ext_rot_match hwf htyp hp htid hn hsr hkind har2 hopRot hkNat hc1
                          hsk1 hbxEq hbxNe (Or.inr ⟨_, Or.inr rfl, hL, hO, hW, hA, hB⟩) ht
                    · refine wp_let_cmp_eq_imm_split (fun hL => wp_let_zext32_imm (by
                        simp only [wp]; have h := int_proj_u16_eq (want := .bvRotateLeft) hopEq hL
                        exact hJrop _ (by rw [ite_eq_left_iff.mpr (fun hh => absurd h hh)]; rfl)))
                        (fun hNL => wp_let_zext32_imm (by
                          simp only [wp]
                          have hne : n.op ≠ NodeOp.bvRotateLeft.toUInt16 := fun h =>
                            hNL (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl))
                          exact hJrop _ (by
                            rw [ite_eq_right_iff.mpr (fun hh => absurd hh hne)]; rfl)))
                  · refine wp_let_cmp_eq_imm_split (fun hrem0 => wp_let_cmp_eq_split
                      (fun hnidBx => by
                        simp only [wp]; exact hQ.val 1#64 (Or.inr rfl) fun _ M ρ assign ht =>
                          bv_ext_rot_match hwf htyp hp htid hn hsr hkind har2 hopRot hkNat hc1 hsk1
                            hbxEq hbxNe (Or.inl ⟨by rw [← hremEq, hrem0]; rfl,
                              congrArg BitVec.toNat hnidBx⟩) ht)
                      (fun _ => by simp only [wp]; exact hJrot () trivial))
                      (fun _ => by simp only [wp]; exact hJrot () trivial)
        · -- Condition for Branch 3: `(op >= BV_ZEXT && op <= BV_ROTR) || op == INT_TO_BV`
          refine wp_join_grp_mem (ts := []) (fun () => True) (fun ⟨⟩ _ =>
            wp_let_cmp_eq_imm_split (fun hI2B => by
              simp only [wp]; exact hJidx () (Or.inl (int_proj_u16_eq hopEq hI2B)))
              (fun _ => by simp only [wp]; exact hJafterIdx () trivial))
            (fun Jor hJor => wp_let_cmp_uge_imm_split (fun hGe => wp_let_cmp_ule_imm_split
              (fun hLe => by rw [hopEq] at hGe hLe; simp only [wp]
                             exact hJidx () (Or.inr (op_zext_range_cases hGe hLe)))
              (fun _ => by simp only [wp]; exact hJor () trivial))
              (fun _ => by simp only [wp]; exact hJor () trivial))
    · -- Branch 2 check: `ar == SC_AR_INLINE2 && op == SC_OP_BV_COMP`
      refine wp_let_cmp_eq_imm_split (fun har2C => wp_let_cmp_eq_imm_split (fun hopCC => ?_)
        (fun _ => by simp only [wp]; exact hJafterComp () trivial))
        (fun _ => by simp only [wp]; exact hJafterComp () trivial)
      have har2 := hArIn2 har2C
      have hopComp := int_proj_u16_eq (want := .bvcomp) hopEq hopCC
      obtain ⟨h0Lt, h1Lt⟩ := prob_child_lt_inline2 hwf htid hn har2
      have ha0Sz : n.a0.toNat < prob.nodes.size := by omega
      obtain ⟨c0, hc0, _, _, _, _, hcsidE⟩ := pv.node_get n.a0.toNat ha0Sz
      have hcsidLt : c0.sortId.toNat < prob.sorts.size := (hwf.1.2 _ ha0Sz c0 hc0).2.1
      obtain ⟨sk0, hsk0, _, hcwE⟩ := pv.sort_get c0.sortId.toNat hcsidLt
      refine wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
        (bv64_tmap_off4 ha0Eq h0Lt htmap htmap60) (by omega) fun b0 hb0Eq =>
        wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
        (bv64_tmap_off4 ha1Eq h1Lt htmap htmap60) (by omega) fun b1 hb1Eq =>
        wp_let_cmp_eq_imm_ret0 hret0 fun hb0NeBv =>
        wp_let_cmp_eq_imm_ret0 hret0 fun hb1NeBv => wp_let_cmp_ne_imm_ret0 hret0 fun _ => ?_))
      have hb0Ne := bvp_tmap_ne_none hb0Eq hb0NeBv
      have hb1Ne := bvp_tmap_ne_none hb1Eq hb1NeBv
      refine wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb pv.len_lt
        (bv64_nodeField_off pv hNodeOff ha0Eq (show (12 : BitVec 64).toNat = 12 from rfl)
          ha0Sz (by omega)) (by have := pv.node_bound; omega) fun csid hcsidEq =>
        wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb pv.len_lt
        (bv64_sortField_off pv hSortOff (by rw [← hcsidE] at hcsidEq; exact hcsidEq)
          (show (8 : BitVec 64).toNat = 8 from rfl) hcsidLt (by omega))
        (by have := pv.sort_bound; omega) fun cw hcwEq =>
        wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun nz _ => ?_)))))))
      rw [← hcwE] at hcwEq; dsimp only
      refine wp_join_grp_mem (ts := [i64]) (fun _ => True)
        (fun ⟨od, ⟨⟩⟩ _ => ?_) (fun Jod hJod => ?_)
      · refine wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun d _ =>
          wp_let_zext32_imm (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
          fun rc1 hrc1 hok1 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc1Ne =>
          wp_bvp_check_is_zero hIsZero rfl rfl rfl hp h60 hmProg fun rc2 hrc2 hok2 => ?_))
        have hrc1_1 : rc1 = 1#64 := hrc1.resolve_left hrc1Ne
        simp only [wp]; refine hQ.val rc2 hrc2 fun h2 M ρ assign ht => ?_
        obtain ⟨hDL, hDO, hDW, hDA, hDB⟩ := hok1 hrc1_1
        dsimp only [Arg.val] at hDL hDO hDW hDA hDB
        exact bv_ext_comp_match hwf htyp hp htid hn hsr hkind har2 hopComp hc0 hsk0 hcwEq hb0Eq
          hb1Eq hb0Ne hb1Ne hDL hDO hDW hDA hDB ht
          (fun v hv => by have h := (hok2 h2).2.2 assign v hv; dsimp only [Arg.val] at h; exact h)
      · refine wp_let_cmp_eq_imm_split (fun _ => by simp only [wp]; exact hJod (nz, ()) trivial)
          (fun _ => wp_let_zext32_imm (wp_let_sub_vi (wp_bvp_match_l hML rfl rfl rfl rfl
            hp.valid h60 hmProg fun od _ => by simp only [wp]; exact hJod (od, ()) trivial)))
  · -- Branch 1 check: `ar == SC_AR_INLINE2 && op == SC_OP_BV_UDIV`
    refine wp_let_cmp_eq_imm_split (fun har2C => wp_let_cmp_eq_imm_split (fun hopUC => ?_)
      (fun _ => by simp only [wp]; exact hJafterUdiv () trivial))
      (fun _ => by simp only [wp]; exact hJafterUdiv () trivial)
    have har2 := hArIn2 har2C; have hopUdiv := int_proj_u16_eq (want := .bvudiv) hopEq hopUC
    obtain ⟨h0Lt, h1Lt⟩ := prob_child_lt_inline2 hwf htid hn har2
    refine wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
      (bv64_tmap_off4 ha0Eq h0Lt htmap htmap60) (by omega) fun b0 hb0Eq =>
      wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60 (bv64_tmap_off4 ha1Eq h1Lt htmap htmap60)
      (by omega) fun b1 hb1Eq => wp_let_cmp_eq_imm_ret0 hret0 fun hb0NeBv =>
      wp_let_cmp_eq_imm_ret0 hret0 fun hb1NeBv =>
      wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun q hq =>
      wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun msk hmsk =>
      wp_let_zext32_imm (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
        fun rc1 hrc1 hok1 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc1Ne => ?_)))))
    have hb0Ne := bvp_tmap_ne_none hb0Eq hb0NeBv
    have hb1Ne := bvp_tmap_ne_none hb1Eq hb1NeBv
    have hrc1_1 : rc1 = 1#64 := hrc1.resolve_left hrc1Ne
    refine wp_join_grp_mem (ts := [i64])
      (fun (yz, ()) => yz = 0xFFFFFFFF#64 ∨ (sr.a.toNat = 1 ∧ yz.toNat = msk.toNat) ∨
        (msk.toNat < u32At progBytes 3 ∧ bvpNodeField progBytes msk.toNat 0 = opReplicate ∧
         bvpNodeField progBytes msk.toNat 1 = sr.a.toNat ∧
         bvpNodeField progBytes msk.toNat 2 = yz.toNat ∧
         bvpNodeField progBytes msk.toNat 3 = sr.a.toNat))
      (fun ⟨yz, ⟨⟩⟩ hyz => ?_) (fun Jyz hJyz => ?_)
    · refine wp_bvp_check_is_zero hIsZero rfl rfl rfl hp h60 hmProg fun rc2 hrc2 hok2 => ?_
      simp only [wp]; refine hQ.val rc2 hrc2 fun h2 M ρ assign ht => ?_
      obtain ⟨hQL, hQO, hQW, hQA, hQB⟩ := hok1 hrc1_1
      dsimp only [Arg.val] at hQL hQO hQW hQA hQB; rw [hwEq] at hQW
      rcases hq with rfl | ⟨hOL, hOO, hOW, hOA⟩
      · exact absurd hQL bvp_none_lt_absurd
      · rcases hyz with rfl | hyzOk
        · exact absurd (hok2 h2).1 bvp_none_lt_absurd
        · rcases hmsk with rfl | ⟨_, _, _, hOB⟩
          · rcases hyzOk with ⟨_, hEq⟩ | ⟨hML, _⟩
            · have hyzLt := (hok2 h2).1; dsimp only [Arg.val] at hyzLt
              rw [hEq] at hyzLt; exact absurd hyzLt bvp_none_lt_absurd
            · exact absurd hML bvp_none_lt_absurd
          · dsimp only [Arg.val] at hOL hOO hOW hOA hOB; rw [hwEq] at hOW
            exact bv_ext_udiv_match hwf htyp hp htid hn hsr hkind har2 hopUdiv h0Lt h1Lt hb0Eq
              hb1Eq hb0Ne hb1Ne hOL hOO hOW hOA.symm hOB.symm hQL hQO hQW hQA hQB hyzOk ht
              (bvp_is_zero_width_cast hwEq (fun v hv => by
                have h := (hok2 h2).2.2 assign v hv; dsimp only [Arg.val] at h; exact h))
    · refine wp_let_cmp_eq_imm_split (fun hw1 => ?_) (fun _ => ?_)
      · simp only [wp]
        exact hJyz (msk, ()) (Or.inr (Or.inl ⟨by rw [← hwEq, hw1]; rfl, rfl⟩))
      · refine wp_let_zext32_imm ?_; dsimp only
        refine wp_bvp_match_r hMR rfl rfl rfl rfl hp.valid h60 hmProg fun yz hyz => ?_
        simp only [wp]
        rcases hyz with rfl | ⟨hML, hMO, hMW, hMB, hMA⟩
        · exact hJyz (0xFFFFFFFF#64, ()) (Or.inl rfl)
        · dsimp only [Arg.val] at hML hMO hMW hMB hMA; rw [hwEq] at hMW hMB
          exact hJyz (yz, ()) (Or.inr (Or.inr ⟨hML, hMO, hMW, hMA.symm, hMB⟩))

/-! ## 2. `sc_bvp_check_int_cmp_wp` (`17`) -/

private theorem int_cmp_eq_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid lhs rhs w : Nat} {n c0 c1 : NodeRec} {sr sk0 sk1 : SortRec}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline2) (hop : n.op = NodeOp.eq.toUInt16)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hk0 : sk0.kind = .int)
    (hc1 : prob.nodes[n.a1.toNat]? = some c1) (hsk1 : prob.sorts[c1.sortId.toNat]? = some sk1)
    (hk1 : sk1.kind = .int)
    (hwPos : 0 < w)
    (hL : bvpNid < u32At progBytes 3)
    (hO : bvpNodeField progBytes bvpNid 0 = opEq)
    (hW : bvpNodeField progBytes bvpNid 1 = 1)
    (hA : bvpNodeField progBytes bvpNid 2 = lhs)
    (hB : bvpNodeField progBytes bvpNid 3 = rhs)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (h0 : BvpEvalBv nodes assign lhs w (BitVec.ofInt w (evalIntNodeArt prob M ρ n.a0.toNat)))
    (hr0 : -(2 ^ (w - 1) : Int) ≤ evalIntNodeArt prob M ρ n.a0.toNat ∧
      evalIntNodeArt prob M ρ n.a0.toNat < 2 ^ (w - 1))
    (h1 : BvpEvalBv nodes assign rhs w (BitVec.ofInt w (evalIntNodeArt prob M ρ n.a1.toNat)))
    (hr1 : -(2 ^ (w - 1) : Int) ≤ evalIntNodeArt prob M ρ n.a1.toNat ∧
      evalIntNodeArt prob M ρ n.a1.toNat < 2 ^ (w - 1)) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  have heq := (bvpEvalBool_pred hp hL hO hW hA hB h0 h1).1 rfl
  have hiff := bv_int_eq_iff hwPos hr0.1 hr0.2 hr1.1 hr1.2
  have hu : (UInt32.ofNat tid).toNat = tid := UInt32.toNat_ofNat_of_lt htid32
  have hev := (evalBoolNode_intCmp_bin hwf htyp M ρ (tid := UInt32.ofNat tid)
    (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har hop rfl hc0 hc1 hsk0 hsk1
    hk0 hk1).2.2
  refine bvpNodeMatches_bool hn hsr hk ?_
  refine bvpEvalBool_iff_congr heq (hiff.trans ?_)
  unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]; rfl

private theorem int_cmp_ord_match {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bvpNid cmp fx fy b0 im0 b1 im1 w : Nat} {n c0 c1 : NodeRec} {sr sk0 sk1 : SortRec}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32) (hn : prob.nodes[tid]? = some n)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hk : sr.kind = .bool)
    (har : n.ar = .inline2)
    (hop : n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intLt.toUInt16 ∨
      n.op = NodeOp.intGe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hk0 : sk0.kind = .int)
    (hc1 : prob.nodes[n.a1.toNat]? = some c1) (hsk1 : prob.sorts[c1.sortId.toNat]? = some sk1)
    (hk1 : sk1.kind = .int) (hwPos : 0 < w)
    (hInv : (n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGe.toUInt16) →
      bvpNid < u32At progBytes 3 ∧ bvpNodeField progBytes bvpNid 0 = opBNot ∧
      bvpNodeField progBytes bvpNid 1 = 1 ∧ bvpNodeField progBytes bvpNid 2 = cmp)
    (hNoInv : ¬ (n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGe.toUInt16) → cmp = bvpNid)
    (hCL : cmp < u32At progBytes 3) (hCO : bvpNodeField progBytes cmp 0 = opUlt)
    (hCW : bvpNodeField progBytes cmp 1 = 1) (hCA : bvpNodeField progBytes cmp 2 = fx)
    (hCB : bvpNodeField progBytes cmp 3 = fy)
    (hXL : fx < u32At progBytes 3) (hXO : bvpNodeField progBytes fx 0 = opXor)
    (hXW : bvpNodeField progBytes fx 1 = w) (hXA : bvpNodeField progBytes fx 2 = b0)
    (hXB : bvpNodeField progBytes fx 3 = im0)
    (hYL : fy < u32At progBytes 3) (hYO : bvpNodeField progBytes fy 0 = opXor)
    (hYW : bvpNodeField progBytes fy 1 = w) (hYA : bvpNodeField progBytes fy 2 = b1)
    (hYB : bvpNodeField progBytes fy 3 = im1)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (him0 : BvpEvalBv nodes assign im0 w (BitVec.intMin w))
    (him1 : BvpEvalBv nodes assign im1 w (BitVec.intMin w))
    (ht0 : let t0 := if n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16
                     then n.a1.toNat else n.a0.toNat
           BvpEvalBv nodes assign b0 w (BitVec.ofInt w (evalIntNodeArt prob M ρ t0)) ∧
           (-(2 ^ (w - 1) : Int) ≤ evalIntNodeArt prob M ρ t0 ∧
            evalIntNodeArt prob M ρ t0 < 2 ^ (w - 1)))
    (ht1 : let t1 := if n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16
                     then n.a0.toNat else n.a1.toNat
           BvpEvalBv nodes assign b1 w (BitVec.ofInt w (evalIntNodeArt prob M ρ t1)) ∧
           (-(2 ^ (w - 1) : Int) ≤ evalIntNodeArt prob M ρ t1 ∧
            evalIntNodeArt prob M ρ t1 < 2 ^ (w - 1))) :
    BvpNodeMatches prob M ρ assign nodes tid bvpNid := by
  have hfx := (bvpEvalBv_bin hp hXL hXO hXW hXA hXB ht0.1 him0).2.2.1 rfl
  have hfy := (bvpEvalBv_bin hp hYL hYO hYW hYA hYB ht1.1 him1).2.2.1 rfl
  have hult := (bvpEvalBool_pred hp hCL hCO hCW hCA hCB hfx hfy).2 rfl
  have hslt : BvpEvalBool nodes assign cmp
      (evalIntNodeArt prob M ρ
          (if n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16
           then n.a1.toNat else n.a0.toNat) <
       evalIntNodeArt prob M ρ
          (if n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16
           then n.a0.toNat else n.a1.toNat)) := by
    refine bvpEvalBool_iff_congr hult ?_
    rw [← bv_slt_eq_ult_xor_intMin hwPos]
    exact bv_int_slt_iff hwPos ht0.2.1 ht0.2.2 ht1.2.1 ht1.2.2
  have hu : (UInt32.ofNat tid).toNat = tid := UInt32.toNat_ofNat_of_lt htid32
  refine bvpNodeMatches_bool hn hsr hk ?_
  rcases hop with h | h | h | h
  · obtain ⟨hBL, hBO, hBW, hBA⟩ := hInv (Or.inl h)
    have hnot := bvpEvalBool_bnot hp hBL hBO hBW hBA hslt
    have hev := (evalBoolNode_intCmp_bin hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hsk1
      hk0 hk1).2.2
    refine bvpEvalBool_iff_congr hnot ?_
    simp only [h, true_or, ↓reduceIte]; unfold evalBoolNode; rw [hev]
    dsimp only [evalBinaryOp, Ints.intLe]; omega
  · have heq := hNoInv (by rw [h]; decide); subst heq
    have hev := (evalBoolNode_intCmp_bin hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hsk1
      hk0 hk1).2.2
    refine bvpEvalBool_iff_congr hslt ?_
    have hns : ¬ (n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16) := by
      rw [h]; decide
    rw [ite_eq_right_iff.mpr (fun hh => absurd hh hns),
        ite_eq_right_iff.mpr (fun hh => absurd hh hns)]
    unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp, Ints.intLt]; rfl
  · obtain ⟨hBL, hBO, hBW, hBA⟩ := hInv (Or.inr h)
    have hnot := bvpEvalBool_bnot hp hBL hBO hBW hBA hslt
    have hev := (evalBoolNode_intCmp_bin hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hsk1
      hk0 hk1).2.2
    refine bvpEvalBool_iff_congr hnot ?_
    have hns : ¬ (n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16) := by
      rw [h]; decide
    rw [ite_eq_right_iff.mpr (fun hh => absurd hh hns),
        ite_eq_right_iff.mpr (fun hh => absurd hh hns)]
    unfold evalBoolNode; rw [hev]; dsimp only [evalBinaryOp, Ints.intGe]; omega
  · have heq := hNoInv (by rw [h]; decide); subst heq
    have hev := (evalBoolNode_intCmp_bin hwf htyp M ρ (tid := UInt32.ofNat tid)
      (by rw [hu]; exact hlt) (by rw [hu]; exact hn) hsr hk har h rfl hc0 hc1 hsk0 hsk1
      hk0 hk1).2.2
    refine bvpEvalBool_iff_congr hslt ?_
    simp only [h, or_true, ↓reduceIte]; unfold evalBoolNode; rw [hev]
    dsimp only [evalBinaryOp, Ints.intGt]; omega

private theorem int_cmp_op_cases {op : UInt16}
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

theorem sc_bvp_check_int_cmp_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hNodeOff : Γ.Has "sc_bvp_node_off" scBvpNodeOffSpec)
    (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec)
    (hCSpec : Γ.Has "sc_bvp_check_const_special" scBvpCheckConstSpecialSpec)
    (hIntProj : Γ.Has "sc_bvp_check_int_proj" scBvpCheckIntProjSpec) :
    ∀ xs m Q X, scBvpCheckIntCmpSpec xs m Q X → Func.wp Γ sc_bvp_check_int_cmp_body xs m Q X := by
  rintro ⟨probPtr, progPtr, tmapPtr, tid, bvpNid, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, progBytes, tmapBytes, vars, cwords, nodes, prog, n, sr, R,
     hprob, hwf, htyp, hp, h60, htid, hn, hsr, hkind, htmap, htmap60, hm, hQ_raw⟩
  have hQ := HideQ1c.mk hQ_raw; clear hQ_raw
  unfold Func.wp sc_bvp_check_int_cmp_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have pv := ProbWireView.of_decode hprob
  have hmProb : (bytes probPtr probBytes ⋆ (bytes progPtr progBytes ⋆
      bytes tmapPtr tmapBytes ⋆ R)) mem := by framecalc using hm
  have hmProg : (bytes progPtr progBytes ⋆ (bytes probPtr probBytes ⋆
      bytes tmapPtr tmapBytes ⋆ R)) mem := by framecalc using hm
  have htid32 : tid.toNat < 2 ^ 32 := Nat.lt_trans htid pv.nNodes_lt
  obtain ⟨n', hn', ha0E, ha1E, hopE, harE, _⟩ := pv.node_get tid.toNat htid
  rw [hn, Option.some.injEq] at hn'; subst hn'
  obtain ⟨h32, htot, hnv, hnn, _⟩ := bvp_valid_bounds hp.valid
  refine wp_probSec_var hProbSec pv hmProb (v := prob.hdr.layout.nodeOff) rfl
    (by have := pv.node_bound; omega) fun nodeOff hNodeOffEq => ?_
  dsimp only
  have hrec0 : (nodeOff + tid * (16 : BitVec 64)).toNat =
      prob.hdr.layout.nodeOff + 16 * tid.toNat :=
    bv64_add_mul_lt (by have := pv.len_lt; have := pv.node_bound; omega) htid32 (by omega)
      (by have := pv.node_bound; omega) pv.len_lt _ _ _ hNodeOffEq rfl rfl
  refine wp_let_mul_vi (wp_let_add_vv ?_); dsimp only
  refine wp_rd32_var hRd32 rfl hmProb pv.len_lt hrec0 (by have := pv.node_bound; omega)
    fun a0 ha0Eq => ?_
  rw [← ha0E] at ha0Eq; dsimp only
  refine wp_let_add_vi ?_; dsimp only
  refine wp_rd32_var hRd32 rfl hmProb pv.len_lt
    (bv64_nodeField_off pv hNodeOffEq rfl (show (4 : BitVec 64).toNat = 4 from rfl) htid (by omega))
    (by have := pv.node_bound; omega) fun a1 ha1Eq => ?_
  rw [← ha1E] at ha1Eq; dsimp only
  refine wp_let_add_vi ?_; dsimp only
  refine wp_rd32_var hRd32 rfl hmProb pv.len_lt
    (bv64_nodeField_off pv hNodeOffEq rfl (show (8 : BitVec 64).toNat = 8 from rfl) htid (by omega))
    (by have := pv.node_bound; omega) fun w2 hw2Eq => ?_
  dsimp only
  refine wp_let_and_vi (wp_let_shr_vi ?_); dsimp only
  refine wp_let_cmp_ne_imm_ret0 hret0 fun har2C => ?_
  have hopEq := bvp_w2_op_eq hw2Eq hopE
  have harEq := bvp_w2_ar_eq hw2Eq harE
  have har2 := bvp_ar_eq (want := .inline2) harEq har2C
  obtain ⟨h0Lt, h1Lt⟩ := prob_child_lt_inline2 hwf htid hn har2
  refine wp_let_cmp_eq_imm_split (fun hEqC => ?_) (fun _ => ?_)
  · -- `SC_OP_EQ`
    have hopEqOp := int_proj_u16_eq (want := .eq) hopEq hEqC
    refine wp_let_zext32_imm ?_; dsimp only
    refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun lhs hlhs => ?_
    dsimp only
    refine wp_let_zext32_imm ?_; dsimp only
    refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun rhs hrhs => ?_
    dsimp only
    refine wp_rd32_var hRd32 rfl hmProg h60 (show (12 : BitVec 64).toNat = 12 from rfl)
      (by omega) fun nnBv hnnBv => ?_
    have hnnEq : nnBv.toNat = u32At progBytes 3 := by
      rw [hnnBv, ← u32At_eq_rd32Bs progBytes 3]
    dsimp only
    refine wp_let_cmp_uge_ret0 hret0 fun hlhsLt => ?_
    refine wp_let_cmp_eq_imm_ret0 hret0 fun hrhsNe => ?_
    rw [hnnEq] at hlhsLt
    refine wp_bvp_node_off hNodeOff hp.valid h60 hlhsLt hmProg fun noff hnoff => ?_
    dsimp only
    have hnoff4 : (noff + (4 : BitVec 64)).toNat =
        4 * (nodesOff (u32At progBytes 2) (u32At progBytes 4) + 5 * lhs.toNat) + 4 := by
      rw [BitVec.toNat_add, hnoff, show (4 : BitVec 64).toNat = 4 from rfl]
      unfold bvpNodeByteOff nodesOff at *; exact Nat.mod_eq_of_lt (by omega)
    refine wp_let_add_vi ?_; dsimp only
    refine wp_rd32_var hRd32 rfl hmProg h60 hnoff4
      (by unfold nodesOff; omega) fun w hwEq => ?_
    have hw32 : w.toNat < 2 ^ 32 := by rw [hwEq]; exact UInt32.toNat_lt _
    have hws := bv64_shl1_or_bit (d := w) (isSgn := (1 : BitVec 64)) (bit := 1) rfl
      (show (1 : BitVec 64).toNat = 1 from rfl) (by omega) (by omega)
    dsimp only
    refine wp_let_shl_vi (wp_let_or_vi ?_); dsimp only
    refine wp_bvp_check_int_proj hIntProj rfl rfl rfl hprob hwf htyp hp h60
      (by dsimp only [Arg.val]; rw [hws]; omega)
      (by dsimp only [Arg.val]; rw [ha0Eq]; exact h0Lt) (Nat.le_of_lt htid) htmap htmap60
      hm fun rc1 hrc1 hok1 => ?_
    dsimp only
    refine wp_let_cmp_eq_imm_ret0 hret0 fun hrc1Ne => ?_
    have hrc1_1 : rc1 = 1#64 := hrc1.resolve_left hrc1Ne
    refine wp_let_shl_vi (wp_let_or_vi ?_); dsimp only
    refine wp_bvp_check_int_proj hIntProj rfl rfl rfl hprob hwf htyp hp h60
      (by dsimp only [Arg.val]; rw [hws]; omega)
      (by dsimp only [Arg.val]; rw [ha1Eq]; exact h1Lt) (Nat.le_of_lt htid) htmap htmap60
      hm fun rc2 hrc2 hok2 => ?_
    simp only [wp]; refine hQ.val rc2 hrc2 fun h2 M ρ assign ht => ?_
    rcases hlhs with rfl | ⟨hL, hO, hW, hA⟩
    · exact absurd hlhsLt bvp_none_lt_absurd
    · rcases hrhs with rfl | ⟨_, _, _, hB⟩
      · exact absurd rfl hrhsNe
      · obtain ⟨hwPos, ⟨c0, hc0, sk0, hsk0, hk0⟩, hp0⟩ := hok1 hrc1_1
        obtain ⟨_, ⟨c1, hc1, sk1, hsk1, hk1⟩, hp1⟩ := hok2 h2
        dsimp only [Arg.val] at hL hO hW hA hB hwPos hc0 hc1 hp0 hp1
        rw [ha0Eq] at hc0 hp0; rw [ha1Eq] at hc1 hp1
        rw [hws, show (2 * w.toNat + 1) / 2 = w.toNat by omega] at hwPos hp0 hp1
        have h0 := hp0 M ρ assign ht
        have h1 := hp1 M ρ assign ht
        exact int_cmp_eq_match hwf htyp hp htid htid32 hn hsr hkind har2 hopEqOp hc0 hsk0 hk0 hc1
          hsk1 hk1 hwPos hL hO hW hA.symm hB.symm h0.1 (h0.2 (by omega))
          h1.1 (h1.2 (by omega))
  · -- `SC_OP_INT_LE .. SC_OP_INT_GT`
    refine wp_let_cmp_ult_imm_ret0 hret0 fun hGeLo => ?_
    refine wp_let_cmp_ugt_imm_ret0 hret0 fun hLeHi => ?_
    rw [hopEq] at hGeLo hLeHi
    have hopOrd := int_cmp_op_cases hGeLo hLeHi
    -- `inv = (op == INT_LE || op == INT_GE) ? 1 : 0`
    refine wp_join_grp_mem (ts := [i64])
      (fun (inv, ()) =>
        (inv = 1#64 ∧ (n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGe.toUInt16)) ∨
        (inv = 0#64 ∧ ¬ (n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGe.toUInt16)))
      (fun ⟨inv, ⟨⟩⟩ hinv => ?_) (fun Jinv hJinv => ?_)
    · -- `swp = (op == INT_LE || op == INT_GT) ? 1 : 0`
      refine wp_join_grp_mem (ts := [i64])
        (fun (swp, ()) =>
          (swp = 1#64 ∧ (n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16)) ∨
          (swp = 0#64 ∧ ¬ (n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16)))
        (fun ⟨swp, ⟨⟩⟩ hswp => ?_) (fun Jswp hJswp => ?_)
      · -- `cmp = (inv == 1) ? get_arg(bvp_nid, BNOT, 1, 0) : bvp_nid`
        refine wp_join_grp_mem (ts := [i64])
          (fun (cmp, ()) => cmp = 0xFFFFFFFF#64 ∨
            (((n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGe.toUInt16) →
                bvpNid.toNat < u32At progBytes 3 ∧
                bvpNodeField progBytes bvpNid.toNat 0 = opBNot ∧
                bvpNodeField progBytes bvpNid.toNat 1 = 1 ∧
                bvpNodeField progBytes bvpNid.toNat 2 = cmp.toNat) ∧
             (¬ (n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGe.toUInt16) →
                cmp.toNat = bvpNid.toNat)))
          (fun ⟨cmp, ⟨⟩⟩ hcmp => ?_) (fun Jcmp hJcmp => ?_)
        · refine wp_let_zext32_imm ?_; dsimp only
          refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun fx hfx => ?_
          dsimp only
          refine wp_let_zext32_imm ?_; dsimp only
          refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun fy hfy => ?_
          dsimp only
          refine wp_rd32_var hRd32 rfl hmProg h60 (show (12 : BitVec 64).toNat = 12 from rfl)
            (by omega) fun nn1 hnn1 => ?_
          have hnn1Eq : nn1.toNat = u32At progBytes 3 := by
            rw [hnn1, ← u32At_eq_rd32Bs progBytes 3]
          dsimp only
          refine wp_let_cmp_uge_ret0 hret0 fun hfxLt => ?_
          rw [hnn1Eq] at hfxLt
          refine wp_rd32_var hRd32 rfl hmProg h60 (show (12 : BitVec 64).toNat = 12 from rfl)
            (by omega) fun nn2 hnn2 => ?_
          have hnn2Eq : nn2.toNat = u32At progBytes 3 := by
            rw [hnn2, ← u32At_eq_rd32Bs progBytes 3]
          dsimp only
          refine wp_let_cmp_uge_ret0 hret0 fun hfyLt => ?_
          rw [hnn2Eq] at hfyLt
          refine wp_bvp_node_off hNodeOff hp.valid h60 hfxLt hmProg fun noff hnoff => ?_
          dsimp only
          have hnoff4 : (noff + (4 : BitVec 64)).toNat =
              4 * (nodesOff (u32At progBytes 2) (u32At progBytes 4) + 5 * fx.toNat) + 4 := by
            rw [BitVec.toNat_add, hnoff, show (4 : BitVec 64).toNat = 4 from rfl]
            unfold bvpNodeByteOff nodesOff at *; exact Nat.mod_eq_of_lt (by omega)
          refine wp_let_add_vi ?_; dsimp only
          refine wp_rd32_var hRd32 rfl hmProg h60 hnoff4
            (by unfold nodesOff; omega) fun w hwEq => ?_
          have hw32 : w.toNat < 2 ^ 32 := by rw [hwEq]; exact UInt32.toNat_lt _
          have hws := bv64_shl1_or_bit (d := w) (isSgn := (1 : BitVec 64)) (bit := 1) rfl
            (show (1 : BitVec 64).toNat = 1 from rfl) (by omega) (by omega)
          dsimp only
          refine wp_let_zext32_imm ?_; dsimp only
          refine wp_bvp_get_arg_exact hGet rfl rfl rfl hp.valid h60 hmProg fun b0 hb0 => ?_
          dsimp only
          refine wp_let_zext32_imm ?_; dsimp only
          refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun im0 him0 => ?_
          dsimp only
          refine wp_let_zext32_imm ?_; dsimp only
          refine wp_bvp_get_arg_exact hGet rfl rfl rfl hp.valid h60 hmProg fun b1 hb1 => ?_
          dsimp only
          refine wp_let_zext32_imm ?_; dsimp only
          refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun im1 him1 => ?_
          dsimp only
          refine wp_bvp_check_const_special hCSpec rfl rfl rfl hp h60 (Or.inr rfl) hmProg
            fun rc0 hrc0 hok0 => ?_
          dsimp only
          refine wp_let_cmp_eq_imm_ret0 hret0 fun hrc0Ne => ?_
          have hrc0_1 : rc0 = 1#64 := hrc0.resolve_left hrc0Ne
          refine wp_bvp_check_const_special hCSpec rfl rfl rfl hp h60 (Or.inr rfl) hmProg
            fun rc1 hrc1 hok1 => ?_
          dsimp only
          refine wp_let_cmp_eq_imm_ret0 hret0 fun hrc1Ne => ?_
          have hrc1_1 : rc1 = 1#64 := hrc1.resolve_left hrc1Ne
          refine wp_join_grp_mem (ts := [i64])
            (fun (t0, ()) => t0.toNat =
              if n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16
              then n.a1.toNat else n.a0.toNat)
            (fun ⟨t0, ⟨⟩⟩ ht0Eq => ?_) (fun Jt0 hJt0 => ?_)
          · refine wp_join_grp_mem (ts := [i64])
              (fun (t1, ()) => t1.toNat =
                if n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16
                then n.a0.toNat else n.a1.toNat)
              (fun ⟨t1, ⟨⟩⟩ ht1Eq => ?_) (fun Jt1 hJt1 => ?_)
            · refine wp_let_shl_vi (wp_let_or_vi ?_); dsimp only
              refine wp_bvp_check_int_proj hIntProj rfl rfl rfl hprob hwf htyp hp h60
                (by dsimp only [Arg.val]; rw [hws]; omega)
                (by dsimp only [Arg.val]; rw [ht0Eq]; split <;> omega)
                (Nat.le_of_lt htid) htmap htmap60 hm fun rc2 hrc2 hok2 => ?_
              dsimp only
              refine wp_let_cmp_eq_imm_ret0 hret0 fun hrc2Ne => ?_
              have hrc2_1 : rc2 = 1#64 := hrc2.resolve_left hrc2Ne
              refine wp_let_shl_vi (wp_let_or_vi ?_); dsimp only
              refine wp_bvp_check_int_proj hIntProj rfl rfl rfl hprob hwf htyp hp h60
                (by dsimp only [Arg.val]; rw [hws]; omega)
                (by dsimp only [Arg.val]; rw [ht1Eq]; split <;> omega)
                (Nat.le_of_lt htid) htmap htmap60 hm fun rc3 hrc3 hok3 => ?_
              simp only [wp]; refine hQ.val rc3 hrc3 fun h3 M ρ assign ht => ?_
              rcases hfx with rfl | ⟨hCL, hCO, hCW, hCA⟩
              · exact absurd hfxLt bvp_none_lt_absurd
              · rcases hfy with rfl | ⟨_, _, _, hCB⟩
                · exact absurd hfyLt bvp_none_lt_absurd
                · rcases hcmp with rfl | ⟨hInvOk, hNoInvOk⟩
                  · exact absurd hCL bvp_none_lt_absurd
                  · rcases him0 with rfl | ⟨hXL, hXO, hXW, hXB⟩
                    · exact absurd (hok0 hrc0_1).1 bvp_none_lt_absurd
                    · rcases hb0 with ⟨_, hNot0⟩ | ⟨_, _, _, hXA⟩
                      · exact absurd ⟨hXL, hXO, hXW⟩ hNot0
                      · rcases him1 with rfl | ⟨hYL, hYO, hYW, hYB⟩
                        · exact absurd (hok1 hrc1_1).1 bvp_none_lt_absurd
                        · rcases hb1 with ⟨_, hNot1⟩ | ⟨_, _, _, hYA⟩
                          · exact absurd ⟨hYL, hYO, hYW⟩ hNot1
                          · obtain ⟨hwPos, ⟨ct0, hct0, st0, hst0, hkt0⟩, hp0⟩ := hok2 hrc2_1
                            obtain ⟨_, ⟨ct1, hct1, st1, hst1, hkt1⟩, hp1⟩ := hok3 h3
                            dsimp only [Arg.val] at hCL hCO hCW hCA hCB hXL hXO hXW hXA hXB
                            dsimp only [Arg.val] at hYL hYO hYW hYA hYB hwPos hct0 hct1 hp0 hp1
                            rw [ht0Eq] at hct0 hp0; rw [ht1Eq] at hct1 hp1
                            have hwDiv : (2 * w.toNat + 1) / 2 = w.toNat := by omega
                            rw [hws, hwDiv] at hwPos hp0 hp1
                            have hc01 : (∃ c0, prob.nodes[n.a0.toNat]? = some c0 ∧
                                  ∃ sk0, prob.sorts[c0.sortId.toNat]? = some sk0 ∧
                                    sk0.kind = .int) ∧
                                (∃ c1, prob.nodes[n.a1.toNat]? = some c1 ∧
                                  ∃ sk1, prob.sorts[c1.sortId.toNat]? = some sk1 ∧
                                    sk1.kind = .int) := by
                              by_cases hs : n.op = NodeOp.intLe.toUInt16 ∨
                                  n.op = NodeOp.intGt.toUInt16
                              · simp only [hs, ↓reduceIte] at hct0 hct1
                                exact ⟨⟨ct1, hct1, st1, hst1, hkt1⟩, ⟨ct0, hct0, st0, hst0, hkt0⟩⟩
                              · simp only [hs, ↓reduceIte] at hct0 hct1
                                exact ⟨⟨ct0, hct0, st0, hst0, hkt0⟩, ⟨ct1, hct1, st1, hst1, hkt1⟩⟩
                            obtain ⟨⟨c0, hc0, sk0, hsk0, hk0⟩, ⟨c1, hc1, sk1, hsk1, hk1⟩⟩ := hc01
                            have h0 := hp0 M ρ assign ht
                            have h1 := hp1 M ρ assign ht
                            have hi0 : BvpEvalBv nodes assign im0.toNat w.toNat
                                (BitVec.intMin w.toNat) := by
                              have h := (hok0 hrc0_1).2.2 assign; dsimp only [Arg.val] at h
                              simpa using h
                            have hi1 : BvpEvalBv nodes assign im1.toNat w.toNat
                                (BitVec.intMin w.toNat) := by
                              have h := (hok1 hrc1_1).2.2 assign; dsimp only [Arg.val] at h
                              simpa using h
                            exact int_cmp_ord_match hwf htyp hp htid htid32 hn hsr hkind har2 hopOrd
                              hc0 hsk0 hk0 hc1 hsk1 hk1 hwPos hInvOk hNoInvOk hCL hCO hCW hCA.symm
                              hCB.symm hXL hXO hXW hXA.symm hXB.symm hYL hYO hYW hYA.symm hYB.symm
                              hi0 hi1 ⟨h0.1, h0.2 (by omega)⟩
                              ⟨h1.1, h1.2 (by omega)⟩
            · refine wp_let_cmp_eq_imm_split (fun hs1 => ?_) (fun hs0 => ?_)
              · have hs : n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16 :=
                  (hswp.resolve_right (fun h => absurd hs1 (by rw [h.1]; decide))).2
                simp only [wp]; exact hJt1 (a0, ()) (by simp [hs, ha0Eq])
              · have hns : ¬ (n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16) :=
                  (hswp.resolve_left (fun h => absurd h.1 hs0)).2
                simp only [wp]; exact hJt1 (a1, ()) (by simp [hns, ha1Eq])
          · refine wp_let_cmp_eq_imm_split (fun hs1 => ?_) (fun hs0 => ?_)
            · have hs : n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16 :=
                (hswp.resolve_right (fun h => absurd hs1 (by rw [h.1]; decide))).2
              simp only [wp]; exact hJt0 (a1, ()) (by simp [hs, ha1Eq])
            · have hns : ¬ (n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16) :=
                (hswp.resolve_left (fun h => absurd h.1 hs0)).2
              simp only [wp]; exact hJt0 (a0, ()) (by simp [hns, ha0Eq])
        · refine wp_let_cmp_eq_imm_split (fun hi1 => ?_) (fun hi0 => ?_)
          · have hi : n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGe.toUInt16 :=
              (hinv.resolve_right (fun h => absurd hi1 (by rw [h.1]; decide))).2
            refine wp_let_zext32_imm ?_; dsimp only
            refine wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg fun cmp hcmp => ?_
            simp only [wp]
            rcases hcmp with rfl | ⟨hL, hO, hW, hA⟩
            · exact hJcmp (0xFFFFFFFF#64, ()) (Or.inl rfl)
            · dsimp only [Arg.val] at hL hO hW hA
              exact hJcmp (cmp, ()) (Or.inr ⟨fun _ => ⟨hL, hO, hW, hA.symm⟩,
                fun h => absurd hi h⟩)
          · have hni : ¬ (n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intGe.toUInt16) :=
              (hinv.resolve_left (fun h => absurd h.1 hi0)).2
            simp only [wp]
            exact hJcmp (bvpNid, ()) (Or.inr ⟨fun h => absurd h hni, fun _ => rfl⟩)
      · -- Compute `swp`
        refine wp_let_cmp_eq_imm_split (fun hLe => by
          simp only [wp]; exact hJswp (1#64, ()) (Or.inl ⟨rfl, Or.inl (int_proj_u16_eq hopEq hLe)⟩))
          (fun hNLe => wp_let_cmp_eq_imm_split (fun hGt => by
            simp only [wp]
            exact hJswp (1#64, ()) (Or.inl ⟨rfl, Or.inr (int_proj_u16_eq hopEq hGt)⟩))
            (fun hNGt => by
              simp only [wp]
              exact hJswp (0#64, ()) (Or.inr ⟨rfl, fun h => by
                rcases h with h | h
                · exact hNLe (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl))
                · exact hNGt (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl))⟩)))
    · -- Compute `inv`
      refine wp_let_cmp_eq_imm_split (fun hLe => by
        simp only [wp]; exact hJinv (1#64, ()) (Or.inl ⟨rfl, Or.inl (int_proj_u16_eq hopEq hLe)⟩))
        (fun hNLe => wp_let_cmp_eq_imm_split (fun hGe => by
          simp only [wp]
          exact hJinv (1#64, ()) (Or.inl ⟨rfl, Or.inr (int_proj_u16_eq hopEq hGe)⟩))
          (fun hNGe => by
            simp only [wp]
            exact hJinv (0#64, ()) (Or.inr ⟨rfl, fun h => by
              rcases h with h | h
              · exact hNLe (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl))
              · exact hNGe (BitVec.eq_of_toNat_eq (by rw [hopEq, h]; rfl))⟩)))

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
