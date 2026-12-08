/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubBvp1
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes

/-!
# FrameCalc WP Proofs: `BVP1` Expression Accumulator (`HelpersSubBvp1b`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings):
- `sc_bv_accum_expr` (iterative additive/subtractive/negation worklist accumulating scaled
  monomial terms into the SoA buffer via verified `sc_bv_read_monom`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check.SubBvpLrat
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.BvPoly
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Sum-Stack Invariant & Scratch Carving Helpers -/

private def bvSumPairs (stkWs : List (BitVec 64)) (sp : Nat) : List (Nat × BitVec 64) :=
  (List.range sp).map fun i =>
    ((stkWs.getD (2 * i) 0#64).toNat, stkWs.getD (2 * i + 1) 0#64)

private theorem bvSumPairs_zero (stkWs : List (BitVec 64)) : bvSumPairs stkWs 0 = [] := rfl

private theorem bvSumPairs_succ (stkWs : List (BitVec 64)) (n : Nat) :
    bvSumPairs stkWs (n + 1) =
      bvSumPairs stkWs n ++ [((stkWs.getD (2 * n) 0#64).toNat, stkWs.getD (2 * n + 1) 0#64)] := by
  simp [bvSumPairs, List.range_succ]

private theorem bvSumPairs_set_congr (stkWs : List (BitVec 64)) (n k : Nat) (v : BitVec 64)
    (hk : 2 * n ≤ k) :
    bvSumPairs (stkWs.set k v) n = bvSumPairs stkWs n := by
  unfold bvSumPairs; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
  rw [list_getD_set_ne (by omega), list_getD_set_ne (by omega)]

private theorem bv_accum_uncarve {scratchPtr : BitVec 64} {stkWs' : List (BitVec 64)}
    {R : Mem 64 → Prop} {m' : Mem 64} (hlen' : stkWs'.length = 64)
    (hm' : (array (t := i64) scratchPtr stkWs' ⋆ region (scratchPtr + 512#64) 256 ⋆ R) m') :
    (region scratchPtr 768 ⋆ R) m' := by
  have ha : (array64 scratchPtr stkWs' ⋆ (region (scratchPtr + 512#64) 256 ⋆ R)) m' := by
    rw [array64_eq_array]; framecalc using hm'
  have hb := sep_mono (fun _ h => array64_to_region_len hlen' (by decide) h) ha
  change (region scratchPtr 512 ⋆ _) m' at hb
  have hc : ((region scratchPtr 512 ⋆ region (scratchPtr + 512#64) 256) ⋆ R) m' := by
    framecalc using hb
  rwa [region_merge_of_sum rfl (by decide : 512 + 256 = 768) (by decide)] at hc

private theorem bv_accum_carve_scratch {scratchPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region scratchPtr 768 ⋆ R) m) :
    ∃ stkWs : List (BitVec 64), stkWs.length = 64 ∧
      (array (t := i64) scratchPtr stkWs ⋆ region (scratchPtr + 512#64) 256 ⋆ R) m := by
  obtain ⟨stkWs, hlen, hm1⟩ := region_carve_array64_frame (cnt := 64) (by decide) (by decide) hm
  rw [array64_eq_array, show BitVec.ofNat 64 (8 * 64) = 512#64 from rfl,
    show 768 - 8 * 64 = 256 from rfl] at hm1
  exact ⟨stkWs, hlen, by framecalc using hm1⟩

private theorem bv_tmp4_split {p t0 t1 t2 t3 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} :
    (array (t := i64) p [t0, t1, t2, t3] ⋆ R) m ↔
      (array (t := i64) p [t0, t1, t2] ⋆ array (t := i64) (p + 24#64) [t3] ⋆ R) m := by
  have h : array (t := i64) p [t0, t1, t2, t3] =
      array (t := i64) p [t0, t1, t2] ⋆ array (t := i64) (p + 24#64) [t3] := by
    have hsp := array_append (t := i64) p [t0, t1, t2] [t3]
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hsp
    have h24 : BitVec.ofNat 64 (i64.bytes * (0 + 1 + 1 + 1)) = 24#64 := by decide
    rwa [h24] at hsp
  constructor <;> intro hm
  · rw [h] at hm; framecalc using hm
  · rw [h]; framecalc using hm

private theorem bv_accum_step_add {prob : SundanceProb} {vmapBytes : List UInt8}
    {nVars w cap acc0 acc sp : Nat} {rootTid sign tid sc a0Bv a1Bv : BitVec 64}
    {stkWs soaWs0 soaWs : List (BitVec 64)} {nd : NodeRec} {sr : SortRec}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob) (hw : ValidWidth w)
    (hnd : prob.nodes[tid.toNat]? = some nd)
    (hop : nd.op = NodeOp.bvadd.toUInt16) (har : nd.ar = .inline2)
    (hsr : prob.sorts[nd.sortId.toNat]? = some sr) (hbv : sr.kind = .bv) (hsw : sr.a.toNat = w)
    (ha0 : a0Bv.toNat = nd.a0.toNat) (ha1 : a1Bv.toNat = nd.a1.toNat)
    (hsp2 : sp + 2 ≤ 32) (hstkL : stkWs.length = 64)
    (hstkOk : ∀ i < sp, NodeHasBvWidth prob (stkWs.getD (2 * i) 0#64).toNat w)
    (hinv : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalPoly env (termsSlice soaWs cap 0 acc) +
        (evalBvSumStack (evalBvNode prob M ρ w) (bvSumPairs stkWs sp) +
          sc.truncate w * evalBvNode prob M ρ w tid.toNat) =
        evalPoly env (termsSlice soaWs0 cap 0 acc0) +
          sign.truncate w * evalBvNode prob M ρ w rootTid.toNat) :
    let stk' := (((stkWs.set (2 * sp) a0Bv).set (2 * sp + 1) sc).set
      (2 * sp + 2) a1Bv).set (2 * sp + 3) sc
    (∀ i < sp + 2, NodeHasBvWidth prob (stk'.getD (2 * i) 0#64).toNat w) ∧
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalPoly env (termsSlice soaWs cap 0 acc) +
        evalBvSumStack (evalBvNode prob M ρ w) (bvSumPairs stk' (sp + 2)) =
        evalPoly env (termsSlice soaWs0 cap 0 acc0) +
          sign.truncate w * evalBvNode prob M ρ w rootTid.toNat := by
  intro stk'
  obtain ⟨c0, c1, hc0, hc1, hs0, hs1⟩ := probTyped_bv2_children htyp hnd har (Or.inl hop)
  have ha0Lt : nd.a0.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge nd.a0.toNat prob.nodes.size with
    | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hc0; cases hc0
  have ha1Lt : nd.a1.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge nd.a1.toNat prob.nodes.size with
    | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hc1; cases hc1
  refine ⟨fun i hi => ?_, fun M ρ => ?_⟩
  · dsimp only [stk']
    by_cases hi1 : i = sp + 1
    · subst hi1; rw [show 2 * (sp + 1) = 2 * sp + 2 by omega,
        list_getD_set_ne (by omega), list_getD_set_eq (by simp [hstkL]; omega), ha1]
      exact ⟨ha1Lt, c1, hc1, sr, hs1 ▸ hsr, hbv, hsw⟩
    · rw [list_getD_set_ne (by omega), list_getD_set_ne (by omega)]
      by_cases hi0 : i = sp
      · subst hi0; rw [list_getD_set_ne (by omega), list_getD_set_eq (by omega), ha0]
        exact ⟨ha0Lt, c0, hc0, sr, hs0 ▸ hsr, hbv, hsw⟩
      · rw [list_getD_set_ne (by omega), list_getD_set_ne (by omega)]; exact hstkOk i (by omega)
  · dsimp only
    have heq := hinv M ρ
    have hev := ((evalBvNode_ops hwf htyp M ρ (validWidth_pos hw) hnd hsr hbv hsw).2.1 ⟨har, hop⟩).2
    rw [hev, BitVec.mul_add] at heq
    have hg0 : stk'.getD (2 * sp) 0#64 = a0Bv := by
      dsimp only [stk']; rw [list_getD_set_ne (by omega), list_getD_set_ne (by omega),
        list_getD_set_ne (by omega), list_getD_set_eq (by omega)]
    have hg1 : stk'.getD (2 * sp + 1) 0#64 = sc := by
      dsimp only [stk']; rw [list_getD_set_ne (by omega), list_getD_set_ne (by omega),
        list_getD_set_eq (by simp [hstkL]; omega)]
    have hg2 : stk'.getD (2 * (sp + 1)) 0#64 = a1Bv := by
      dsimp only [stk']; rw [show 2 * (sp + 1) = 2 * sp + 2 by omega,
        list_getD_set_ne (by omega), list_getD_set_eq (by simp [hstkL]; omega)]
    have hg3 : stk'.getD (2 * (sp + 1) + 1) 0#64 = sc := by
      dsimp only [stk']; rw [show 2 * (sp + 1) + 1 = 2 * sp + 3 by omega,
        list_getD_set_eq (by simp [hstkL]; omega)]
    have hpre : bvSumPairs stk' sp = bvSumPairs stkWs sp := by
      dsimp only [stk']; rw [bvSumPairs_set_congr _ _ _ _ (by omega),
        bvSumPairs_set_congr _ _ _ _ (by omega), bvSumPairs_set_congr _ _ _ _ (by omega),
        bvSumPairs_set_congr _ _ _ _ (by omega)]
    rw [bvSumPairs_succ, bvSumPairs_succ, evalBvSumStack_snoc, evalBvSumStack_snoc,
      hpre, hg0, hg1, hg2, hg3, ha0, ha1, ← heq]; ac_rfl

private theorem bv_accum_step_sub {prob : SundanceProb} {vmapBytes : List UInt8}
    {nVars w cap acc0 acc sp : Nat} {rootTid sign tid sc a0Bv a1Bv : BitVec 64}
    {stkWs soaWs0 soaWs : List (BitVec 64)} {nd : NodeRec} {sr : SortRec}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob) (hw : ValidWidth w)
    (hnd : prob.nodes[tid.toNat]? = some nd)
    (hop : nd.op = NodeOp.bvsub.toUInt16) (har : nd.ar = .inline2)
    (hsr : prob.sorts[nd.sortId.toNat]? = some sr) (hbv : sr.kind = .bv) (hsw : sr.a.toNat = w)
    (ha0 : a0Bv.toNat = nd.a0.toNat) (ha1 : a1Bv.toNat = nd.a1.toNat)
    (hsp2 : sp + 2 ≤ 32) (hstkL : stkWs.length = 64)
    (hstkOk : ∀ i < sp, NodeHasBvWidth prob (stkWs.getD (2 * i) 0#64).toNat w)
    (hinv : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalPoly env (termsSlice soaWs cap 0 acc) +
        (evalBvSumStack (evalBvNode prob M ρ w) (bvSumPairs stkWs sp) +
          sc.truncate w * evalBvNode prob M ρ w tid.toNat) =
        evalPoly env (termsSlice soaWs0 cap 0 acc0) +
          sign.truncate w * evalBvNode prob M ρ w rootTid.toNat) :
    let scNeg := sc * 0xFFFFFFFFFFFFFFFF#64
    let stk' := (((stkWs.set (2 * sp) a0Bv).set (2 * sp + 1) sc).set
      (2 * sp + 2) a1Bv).set (2 * sp + 3) scNeg
    (∀ i < sp + 2, NodeHasBvWidth prob (stk'.getD (2 * i) 0#64).toNat w) ∧
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalPoly env (termsSlice soaWs cap 0 acc) +
        evalBvSumStack (evalBvNode prob M ρ w) (bvSumPairs stk' (sp + 2)) =
        evalPoly env (termsSlice soaWs0 cap 0 acc0) +
          sign.truncate w * evalBvNode prob M ρ w rootTid.toNat := by
  intro scNeg stk'
  obtain ⟨c0, c1, hc0, hc1, hs0, hs1⟩ := probTyped_bv2_children htyp hnd har (Or.inr (Or.inl hop))
  have ha0Lt : nd.a0.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge nd.a0.toNat prob.nodes.size with
    | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hc0; cases hc0
  have ha1Lt : nd.a1.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge nd.a1.toNat prob.nodes.size with
    | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hc1; cases hc1
  refine ⟨fun i hi => ?_, fun M ρ => ?_⟩
  · dsimp only [stk']
    by_cases hi1 : i = sp + 1
    · subst hi1; rw [show 2 * (sp + 1) = 2 * sp + 2 by omega,
        list_getD_set_ne (by omega), list_getD_set_eq (by simp [hstkL]; omega), ha1]
      exact ⟨ha1Lt, c1, hc1, sr, hs1 ▸ hsr, hbv, hsw⟩
    · rw [list_getD_set_ne (by omega), list_getD_set_ne (by omega)]
      by_cases hi0 : i = sp
      · subst hi0; rw [list_getD_set_ne (by omega), list_getD_set_eq (by omega), ha0]
        exact ⟨ha0Lt, c0, hc0, sr, hs0 ▸ hsr, hbv, hsw⟩
      · rw [list_getD_set_ne (by omega), list_getD_set_ne (by omega)]; exact hstkOk i (by omega)
  · dsimp only
    have heq := hinv M ρ
    have hev :=
      ((evalBvNode_ops hwf htyp M ρ (validWidth_pos hw) hnd hsr hbv hsw).2.2.1 ⟨har, hop⟩).2
    rw [hev, BitVec.sub_eq_add_neg, BitVec.mul_add] at heq
    have hg0 : stk'.getD (2 * sp) 0#64 = a0Bv := by
      dsimp only [stk']; rw [list_getD_set_ne (by omega), list_getD_set_ne (by omega),
        list_getD_set_ne (by omega), list_getD_set_eq (by omega)]
    have hg1 : stk'.getD (2 * sp + 1) 0#64 = sc := by
      dsimp only [stk']; rw [list_getD_set_ne (by omega), list_getD_set_ne (by omega),
        list_getD_set_eq (by simp [hstkL]; omega)]
    have hg2 : stk'.getD (2 * (sp + 1)) 0#64 = a1Bv := by
      dsimp only [stk']; rw [show 2 * (sp + 1) = 2 * sp + 2 by omega,
        list_getD_set_ne (by omega), list_getD_set_eq (by simp [hstkL]; omega)]
    have hg3 : stk'.getD (2 * (sp + 1) + 1) 0#64 = scNeg := by
      dsimp only [stk']; rw [show 2 * (sp + 1) + 1 = 2 * sp + 3 by omega,
        list_getD_set_eq (by simp [hstkL]; omega)]
    have hpre : bvSumPairs stk' sp = bvSumPairs stkWs sp := by
      dsimp only [stk']; rw [bvSumPairs_set_congr _ _ _ _ (by omega),
        bvSumPairs_set_congr _ _ _ _ (by omega), bvSumPairs_set_congr _ _ _ _ (by omega),
        bvSumPairs_set_congr _ _ _ _ (by omega)]
    rw [bvSumPairs_succ, bvSumPairs_succ, evalBvSumStack_snoc, evalBvSumStack_snoc,
      hpre, hg0, hg1, hg2, hg3, ha0, ha1]
    have hsn : scNeg.truncate w * evalBvNode prob M ρ w nd.a1.toNat =
        sc.truncate w * -evalBvNode prob M ρ w nd.a1.toNat := by
      dsimp only [scNeg]
      rw [truncate_mul (validWidth_le64 hw), truncate_neg_one (validWidth_le64 hw)]
      simp only [BitVec.mul_neg, BitVec.neg_mul, BitVec.mul_one]
    rw [hsn, ← heq]; ac_rfl

private theorem bv_accum_step_neg {prob : SundanceProb} {vmapBytes : List UInt8}
    {nVars w cap acc0 acc sp : Nat} {rootTid sign tid sc a0Bv : BitVec 64}
    {stkWs soaWs0 soaWs : List (BitVec 64)} {nd : NodeRec} {sr : SortRec}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob) (hw : ValidWidth w)
    (hnd : prob.nodes[tid.toNat]? = some nd)
    (hop : nd.op = NodeOp.bvneg.toUInt16) (har : nd.ar = .inline1)
    (hsr : prob.sorts[nd.sortId.toNat]? = some sr) (hbv : sr.kind = .bv) (hsw : sr.a.toNat = w)
    (ha0 : a0Bv.toNat = nd.a0.toNat) (hsp1 : sp < 32) (hstkL : stkWs.length = 64)
    (hstkOk : ∀ i < sp, NodeHasBvWidth prob (stkWs.getD (2 * i) 0#64).toNat w)
    (hinv : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalPoly env (termsSlice soaWs cap 0 acc) +
        (evalBvSumStack (evalBvNode prob M ρ w) (bvSumPairs stkWs sp) +
          sc.truncate w * evalBvNode prob M ρ w tid.toNat) =
        evalPoly env (termsSlice soaWs0 cap 0 acc0) +
          sign.truncate w * evalBvNode prob M ρ w rootTid.toNat) :
    let scNeg := sc * 0xFFFFFFFFFFFFFFFF#64
    let stk' := (stkWs.set (2 * sp) a0Bv).set (2 * sp + 1) scNeg
    (∀ i < sp + 1, NodeHasBvWidth prob (stk'.getD (2 * i) 0#64).toNat w) ∧
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalPoly env (termsSlice soaWs cap 0 acc) +
        evalBvSumStack (evalBvNode prob M ρ w) (bvSumPairs stk' (sp + 1)) =
        evalPoly env (termsSlice soaWs0 cap 0 acc0) +
          sign.truncate w * evalBvNode prob M ρ w rootTid.toNat := by
  intro scNeg stk'
  obtain ⟨c0, hc0, hs0⟩ := probTyped_bv1_child htyp hnd har hop
  have ha0Lt : nd.a0.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge nd.a0.toNat prob.nodes.size with
    | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hc0; cases hc0
  refine ⟨fun i hi => ?_, fun M ρ => ?_⟩
  · dsimp only [stk']
    by_cases hi0 : i = sp
    · subst hi0; rw [list_getD_set_ne (by omega), list_getD_set_eq (by omega), ha0]
      exact ⟨ha0Lt, c0, hc0, sr, hs0 ▸ hsr, hbv, hsw⟩
    · rw [list_getD_set_ne (by omega), list_getD_set_ne (by omega)]; exact hstkOk i (by omega)
  · dsimp only
    have heq := hinv M ρ
    have hev := ((evalBvNode_ops hwf htyp M ρ (validWidth_pos hw) hnd hsr hbv hsw).1 ⟨har, hop⟩).2
    rw [hev] at heq
    have hg0 : stk'.getD (2 * sp) 0#64 = a0Bv := by
      dsimp only [stk']; rw [list_getD_set_ne (by omega), list_getD_set_eq (by omega)]
    have hg1 : stk'.getD (2 * sp + 1) 0#64 = scNeg := by
      dsimp only [stk']; rw [list_getD_set_eq (by simp [hstkL]; omega)]
    have hpre : bvSumPairs stk' sp = bvSumPairs stkWs sp := by
      dsimp only [stk']; rw [bvSumPairs_set_congr _ _ _ _ (by omega),
        bvSumPairs_set_congr _ _ _ _ (by omega)]
    rw [bvSumPairs_succ, evalBvSumStack_snoc, hpre, hg0, hg1, ha0]
    have hsn : scNeg.truncate w * evalBvNode prob M ρ w nd.a0.toNat =
        sc.truncate w * -evalBvNode prob M ρ w nd.a0.toNat := by
      dsimp only [scNeg]
      rw [truncate_mul (validWidth_le64 hw), truncate_neg_one (validWidth_le64 hw)]
      simp only [BitVec.mul_neg, BitVec.neg_mul, BitVec.mul_one]
    rw [hsn, ← heq]

private theorem bv_accum_step_leaf {prob : SundanceProb} {vmapBytes : List UInt8}
    {nVars w cap acc0 acc sp : Nat} {rootTid sign tid sc c m0 m1 : BitVec 64}
    {stkWs soaWs0 soaWs : List (BitVec 64)}
    (hw : ValidWidth w) (haccLt : acc < cap) (hsoaL : soaWs.length = 3 * cap)
    (hmonom : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      evalTerm (mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)) ⟨c, m0, m1⟩ =
        evalBvNode prob M ρ w tid.toNat)
    (hinv : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalPoly env (termsSlice soaWs cap 0 acc) +
        (evalBvSumStack (evalBvNode prob M ρ w) (bvSumPairs stkWs sp) +
          sc.truncate w * evalBvNode prob M ρ w tid.toNat) =
        evalPoly env (termsSlice soaWs0 cap 0 acc0) +
          sign.truncate w * evalBvNode prob M ρ w rootTid.toNat) :
    let soaWs' := ((soaWs.set acc (sc * c)).set (cap + acc) m0).set (2 * cap + acc) m1
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalPoly env (termsSlice soaWs' cap 0 (acc + 1)) +
        evalBvSumStack (evalBvNode prob M ρ w) (bvSumPairs stkWs sp) =
        evalPoly env (termsSlice soaWs0 cap 0 acc0) +
          sign.truncate w * evalBvNode prob M ρ w rootTid.toNat := by
  intro soaWs' M ρ env
  have heq := hinv M ρ
  have hm := hmonom M ρ
  rw [bv_termsSlice_write_snoc soaWs cap acc (sc * c) m0 m1 haccLt (by omega), evalPoly_snoc]
  have ht : evalTerm env ⟨sc * c, m0, m1⟩ = sc.truncate w * evalBvNode prob M ρ w tid.toNat := by
    rw [← hm]; unfold evalTerm; dsimp only
    rw [truncate_mul (validWidth_le64 hw), BitVec.mul_assoc]
  rw [ht, ← heq]; ac_rfl

/-! ## 2. Small Zero-`framecalc` Combinators for `sc_bv_accum_expr` -/

private theorem wp_bv_accum_load_tmp3 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {tmpPtr t0 t1 t2 t3 : BitVec 64} {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont [i64]}
    (hm : (array (t := i64) tmpPtr [t0, t1, t2, t3] ⋆ R) m)
    (hk : wp Γ Q X (k t3) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (Arg.imm 3, ())) fun i3 =>
      .let_ (Op.mk (.mul i64) (Arg.var i3.fst, Arg.imm 8, ())) fun o3 =>
      .let_ (Op.mk (.add i64) (Arg.var tmpPtr, Arg.var o3.fst, ())) fun p3 =>
      .load i64 (Arg.var p3.fst) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_bv_accum_store_stk01 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {scratchPtr rootTid sign : BitVec 64} {stkWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hstkL : stkWs.length = 64)
    (hm : (array (t := i64) scratchPtr stkWs ⋆ R) m)
    (hk : ∀ m', (array (t := i64) scratchPtr ((stkWs.set 0 rootTid).set 1 sign) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun i0 =>
      .let_ (Op.mk (.mul i64) (Arg.var i0.fst, Arg.imm 8, ())) fun o0 =>
      .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o0.fst, ())) fun p0 =>
      .store (t := i64) (Arg.var rootTid) (Arg.var p0.fst)
      (.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun i1 =>
      .let_ (Op.mk (.mul i64) (Arg.var i1.fst, Arg.imm 8, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o1.fst, ())) fun p1 =>
      .store (t := i64) (Arg.var sign) (Arg.var p1.fst) k)) m := by
  sym => fsteps_nogrp; tactic => apply hk; framecalc

private theorem wp_bv_accum_load_pair {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {scratchPtr spBv : BitVec 64} {stkWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hspLt : spBv.toNat < 32) (hstkL : stkWs.length = 64)
    (hm : (array (t := i64) scratchPtr stkWs ⋆ R) m)
    (hk : wp Γ Q X (k (stkWs.getD (2 * spBv.toNat) 0#64)
      (stkWs.getD (2 * spBv.toNat + 1) 0#64)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var spBv, Arg.imm 2, ())) fun a0 =>
      .let_ (Op.mk (.mul i64) (Arg.var a0.fst, Arg.imm 8, ())) fun o0 =>
      .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o0.fst, ())) fun p0 =>
      .load i64 (Arg.var p0.fst) fun tid =>
      .let_ (Op.mk (.mul i64) (Arg.var spBv, Arg.imm 2, ())) fun a1 =>
      .let_ (Op.mk (.add i64) (Arg.var a1.fst, Arg.imm 1, ())) fun a1' =>
      .let_ (Op.mk (.mul i64) (Arg.var a1'.fst, Arg.imm 8, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o1.fst, ())) fun p1 =>
      .load i64 (Arg.var p1.fst) fun sc => k tid sc) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      have he0 : (spBv * 2#64 * 8#64).toNat / 8 = 2 * spBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      have he1 : ((spBv * 2#64 + 1#64) * 8#64).toNat / 8 = 2 * spBv.toNat + 1 := by
        simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hcongr : ∀ a b (ha : a < stkWs.length) (hb : b < stkWs.length),
          a = b → stkWs[a]'ha = stkWs[b]'hb := by rintro a _ _ _ rfl; rfl
      have h0 : stkWs[(spBv * 2#64 * 8#64).toNat / 8]'(by omega) =
          stkWs.getD (2 * spBv.toNat) 0#64 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hcongr _ _ _ _ he0
      have h1 : stkWs[((spBv * 2#64 + 1#64) * 8#64).toNat / 8]'(by omega) =
          stkWs.getD (2 * spBv.toNat + 1) 0#64 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hcongr _ _ _ _ he1
      simpa only [h0, h1] using hk

private theorem wp_bv_accum_store_pair2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {scratchPtr spBv a0 a1 sc0 sc1 : BitVec 64} {stkWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hsp2 : spBv.toNat + 2 ≤ 32) (hstkL : stkWs.length = 64)
    (hm : (array (t := i64) scratchPtr stkWs ⋆ R) m)
    (hk : ∀ m', (array (t := i64) scratchPtr
      ((((stkWs.set (2 * spBv.toNat) a0).set (2 * spBv.toNat + 1) sc0).set
        (2 * spBv.toNat + 2) a1).set (2 * spBv.toNat + 3) sc1) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var spBv, Arg.imm 2, ())) fun i0 =>
      .let_ (Op.mk (.mul i64) (Arg.var i0.fst, Arg.imm 8, ())) fun o0 =>
      .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o0.fst, ())) fun p0 =>
      .store (t := i64) (Arg.var a0) (Arg.var p0.fst)
      (.let_ (Op.mk (.mul i64) (Arg.var spBv, Arg.imm 2, ())) fun i1 =>
      .let_ (Op.mk (.add i64) (Arg.var i1.fst, Arg.imm 1, ())) fun i1' =>
      .let_ (Op.mk (.mul i64) (Arg.var i1'.fst, Arg.imm 8, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o1.fst, ())) fun p1 =>
      .store (t := i64) (Arg.var sc0) (Arg.var p1.fst)
      (.let_ (Op.mk (.add i64) (Arg.var spBv, Arg.imm 1, ())) fun s2 =>
      .let_ (Op.mk (.mul i64) (Arg.var s2.fst, Arg.imm 2, ())) fun i2 =>
      .let_ (Op.mk (.mul i64) (Arg.var i2.fst, Arg.imm 8, ())) fun o2 =>
      .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o2.fst, ())) fun p2 =>
      .store (t := i64) (Arg.var a1) (Arg.var p2.fst)
      (.let_ (Op.mk (.add i64) (Arg.var spBv, Arg.imm 1, ())) fun s3 =>
      .let_ (Op.mk (.mul i64) (Arg.var s3.fst, Arg.imm 2, ())) fun i3 =>
      .let_ (Op.mk (.add i64) (Arg.var i3.fst, Arg.imm 1, ())) fun i3' =>
      .let_ (Op.mk (.mul i64) (Arg.var i3'.fst, Arg.imm 8, ())) fun o3 =>
      .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o3.fst, ())) fun p3 =>
      .store (t := i64) (Arg.var sc1) (Arg.var p3.fst) k)))) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      apply hk
      have he0 : (spBv * 2#64 * 8#64).toNat / 8 = 2 * spBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      have he1 : ((spBv * 2#64 + 1#64) * 8#64).toNat / 8 = 2 * spBv.toNat + 1 := by
        simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have he2 : ((spBv + 1#64) * 2#64 * 8#64).toNat / 8 = 2 * spBv.toNat + 2 := by
        simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have he3 : (((spBv + 1#64) * 2#64 + 1#64) * 8#64).toNat / 8 = 2 * spBv.toNat + 3 := by
        simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [he0, he1, he2, he3] at *; framecalc

private theorem wp_bv_accum_store_pair2_sub {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {scratchPtr spBv a0 a1 sc neg1 : BitVec 64} {stkWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hsp2 : spBv.toNat + 2 ≤ 32) (hstkL : stkWs.length = 64)
    (hm : (array (t := i64) scratchPtr stkWs ⋆ R) m)
    (hk : ∀ m', (array (t := i64) scratchPtr
      ((((stkWs.set (2 * spBv.toNat) a0).set (2 * spBv.toNat + 1) sc).set
        (2 * spBv.toNat + 2) a1).set (2 * spBv.toNat + 3) (sc * neg1)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var spBv, Arg.imm 2, ())) fun i0 =>
      .let_ (Op.mk (.mul i64) (Arg.var i0.fst, Arg.imm 8, ())) fun o0 =>
      .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o0.fst, ())) fun p0 =>
      .store (t := i64) (Arg.var a0) (Arg.var p0.fst)
      (.let_ (Op.mk (.mul i64) (Arg.var spBv, Arg.imm 2, ())) fun i1 =>
      .let_ (Op.mk (.add i64) (Arg.var i1.fst, Arg.imm 1, ())) fun i1' =>
      .let_ (Op.mk (.mul i64) (Arg.var i1'.fst, Arg.imm 8, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o1.fst, ())) fun p1 =>
      .store (t := i64) (Arg.var sc) (Arg.var p1.fst)
      (.let_ (Op.mk (.add i64) (Arg.var spBv, Arg.imm 1, ())) fun s2 =>
      .let_ (Op.mk (.mul i64) (Arg.var s2.fst, Arg.imm 2, ())) fun i2 =>
      .let_ (Op.mk (.mul i64) (Arg.var i2.fst, Arg.imm 8, ())) fun o2 =>
      .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o2.fst, ())) fun p2 =>
      .store (t := i64) (Arg.var a1) (Arg.var p2.fst)
      (.let_ (Op.mk (.add i64) (Arg.var spBv, Arg.imm 1, ())) fun s3 =>
      .let_ (Op.mk (.mul i64) (Arg.var s3.fst, Arg.imm 2, ())) fun i3 =>
      .let_ (Op.mk (.add i64) (Arg.var i3.fst, Arg.imm 1, ())) fun i3' =>
      .let_ (Op.mk (.mul i64) (Arg.var i3'.fst, Arg.imm 8, ())) fun o3 =>
      .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o3.fst, ())) fun p3 =>
      .let_ (Op.mk (.mul i64) (Arg.var sc, Arg.imm neg1, ())) fun nsc =>
      .store (t := i64) (Arg.var nsc.fst) (Arg.var p3.fst) k)))) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      apply hk
      have he0 : (spBv * 2#64 * 8#64).toNat / 8 = 2 * spBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      have he1 : ((spBv * 2#64 + 1#64) * 8#64).toNat / 8 = 2 * spBv.toNat + 1 := by
        simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have he2 : ((spBv + 1#64) * 2#64 * 8#64).toNat / 8 = 2 * spBv.toNat + 2 := by
        simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have he3 : (((spBv + 1#64) * 2#64 + 1#64) * 8#64).toNat / 8 = 2 * spBv.toNat + 3 := by
        simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [he0, he1, he2, he3] at *; framecalc

private theorem wp_bv_accum_store_pair1_neg {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {scratchPtr spBv a0 sc neg1 : BitVec 64} {stkWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hsp1 : spBv.toNat < 32) (hstkL : stkWs.length = 64)
    (hm : (array (t := i64) scratchPtr stkWs ⋆ R) m)
    (hk : ∀ m', (array (t := i64) scratchPtr
      ((stkWs.set (2 * spBv.toNat) a0).set (2 * spBv.toNat + 1) (sc * neg1)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var spBv, Arg.imm 2, ())) fun i0 =>
      .let_ (Op.mk (.mul i64) (Arg.var i0.fst, Arg.imm 8, ())) fun o0 =>
      .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o0.fst, ())) fun p0 =>
      .store (t := i64) (Arg.var a0) (Arg.var p0.fst)
      (.let_ (Op.mk (.mul i64) (Arg.var spBv, Arg.imm 2, ())) fun i1 =>
      .let_ (Op.mk (.add i64) (Arg.var i1.fst, Arg.imm 1, ())) fun i1' =>
      .let_ (Op.mk (.mul i64) (Arg.var i1'.fst, Arg.imm 8, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o1.fst, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (Arg.var sc, Arg.imm neg1, ())) fun nsc =>
      .store (t := i64) (Arg.var nsc.fst) (Arg.var p1.fst) k)) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      apply hk
      have he0 : (spBv * 2#64 * 8#64).toNat / 8 = 2 * spBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      have he1 : ((spBv * 2#64 + 1#64) * 8#64).toNat / 8 = 2 * spBv.toNat + 1 := by
        simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [he0, he1] at *; framecalc

private theorem wp_bv_accum_soa0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {tmpPtr soaPtr accBv sc c m0 m1 t3 : BitVec 64} {soaWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hacc : accBv.toNat < soaWs.length) (hlen : soaWs.length < 2 ^ 32)
    (hm : (array (t := i64) tmpPtr [c, m0, m1, t3] ⋆ array (t := i64) soaPtr soaWs ⋆ R) m)
    (hk : ∀ m', (array (t := i64) tmpPtr [c, m0, m1, t3] ⋆
      array (t := i64) soaPtr (soaWs.set accBv.toNat (sc * c)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var accBv, Arg.imm 8, ())) fun o0 =>
      .let_ (Op.mk (.add i64) (Arg.var soaPtr, Arg.var o0.fst, ())) fun p0 =>
      .let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun t0i =>
      .let_ (Op.mk (.mul i64) (Arg.var t0i.fst, Arg.imm 8, ())) fun t0o =>
      .let_ (Op.mk (.add i64) (Arg.var tmpPtr, Arg.var t0o.fst, ())) fun t0p =>
      .load i64 (Arg.var t0p.fst) fun v0 =>
      .let_ (Op.mk (.mul i64) (Arg.var sc, Arg.var v0, ())) fun sc0 =>
      .store (t := i64) (Arg.var sc0.fst) (Arg.var p0.fst) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      apply hk
      have he0 : (accBv * 8#64).toNat / 8 = accBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      simp only [he0] at *; framecalc

private theorem wp_bv_accum_soa1 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {tmpPtr soaPtr capBv accBv c m0 m1 t3 : BitVec 64} {soaWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hcap : capBv.toNat < 2 ^ 30) (hacc : accBv.toNat < capBv.toNat)
    (hlen : soaWs.length = 3 * capBv.toNat)
    (hm : (array (t := i64) tmpPtr [c, m0, m1, t3] ⋆ array (t := i64) soaPtr soaWs ⋆ R) m)
    (hk : ∀ m', (array (t := i64) tmpPtr [c, m0, m1, t3] ⋆
      array (t := i64) soaPtr (soaWs.set (capBv.toNat + accBv.toNat) m0) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var capBv, Arg.var accBv, ())) fun i1 =>
      .let_ (Op.mk (.mul i64) (Arg.var i1.fst, Arg.imm 8, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (Arg.var soaPtr, Arg.var o1.fst, ())) fun p1 =>
      .let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun t1i =>
      .let_ (Op.mk (.mul i64) (Arg.var t1i.fst, Arg.imm 8, ())) fun t1o =>
      .let_ (Op.mk (.add i64) (Arg.var tmpPtr, Arg.var t1o.fst, ())) fun t1p =>
      .load i64 (Arg.var t1p.fst) fun v1 =>
      .store (t := i64) (Arg.var v1) (Arg.var p1.fst) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      apply hk
      have he1 : ((capBv + accBv) * 8#64).toNat / 8 = capBv.toNat + accBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [he1] at *; framecalc

private theorem wp_bv_accum_soa2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {tmpPtr soaPtr capBv accBv c m0 m1 t3 : BitVec 64} {soaWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hcap : capBv.toNat < 2 ^ 30) (hacc : accBv.toNat < capBv.toNat)
    (hlen : soaWs.length = 3 * capBv.toNat)
    (hm : (array (t := i64) tmpPtr [c, m0, m1, t3] ⋆ array (t := i64) soaPtr soaWs ⋆ R) m)
    (hk : ∀ m', (array (t := i64) tmpPtr [c, m0, m1, t3] ⋆
      array (t := i64) soaPtr (soaWs.set (2 * capBv.toNat + accBv.toNat) m1) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.var capBv, ())) fun i2a =>
      .let_ (Op.mk (.add i64) (Arg.var i2a.fst, Arg.var accBv, ())) fun i2 =>
      .let_ (Op.mk (.mul i64) (Arg.var i2.fst, Arg.imm 8, ())) fun o2 =>
      .let_ (Op.mk (.add i64) (Arg.var soaPtr, Arg.var o2.fst, ())) fun p2 =>
      .let_ (Op.mk (.sext 32 64) (Arg.imm 2, ())) fun t2i =>
      .let_ (Op.mk (.mul i64) (Arg.var t2i.fst, Arg.imm 8, ())) fun t2o =>
      .let_ (Op.mk (.add i64) (Arg.var tmpPtr, Arg.var t2o.fst, ())) fun t2p =>
      .load i64 (Arg.var t2p.fst) fun v2 =>
      .store (t := i64) (Arg.var v2) (Arg.var p2.fst) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      apply hk
      have he2 : ((2#64 * capBv + accBv) * 8#64).toNat / 8 = 2 * capBv.toNat + accBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [he2] at *; framecalc

private theorem wp_bv_accum_exit_ret {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {scratchPtr spBv accBv retVal t0 t1 t2 t3 : BitVec 64} {R : Mem 64 → Prop}
    (hfail : Q (retVal, ()) m)
    (hm : (array (t := i64) (scratchPtr + 768#64) [t0, t1, t2, t3] ⋆ R) m)
    (hok : spBv = 0#64 → ∀ m',
      (array (t := i64) (scratchPtr + 768#64) [t0, t1, t2, accBv] ⋆ R) m' →
      Q (accBv, ()) m') :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var spBv, Arg.imm 0, ())) fun c =>
      .jnz (Arg.var c.fst) (.ret (Arg.imm retVal, ()))
      (.let_ (Op.mk (.sext 32 64) (Arg.imm 3, ())) fun i3 =>
      .let_ (Op.mk (.mul i64) (Arg.var i3.fst, Arg.imm 8, ())) fun o3 =>
      .let_ (Op.mk (.add i64) (Arg.var (scratchPtr + 768#64), Arg.var o3.fst, ())) fun p3 =>
      .store (t := i64) (Arg.var accBv) (Arg.var p3.fst) (.ret (Arg.var accBv, ())))) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hfail
    · tactic => apply hok (by assumption); framecalc

private theorem wp_let_eq3_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a1 b1 a2 b2 a3 b3 : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a1 = b1 → a2 = b2 → a3 = b3 → wp Γ Q X eT m)
    (hF : (a1 ≠ b1 ∨ a2 ≠ b2 ∨ a3 ≠ b3) → wp Γ Q X eF m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => eF) .nil) fun Jf =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a1, Arg.imm b1, ())) fun r1 =>
      .jnz (Arg.var r1.fst)
        (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a2, Arg.imm b2, ())) fun r2 =>
         .jnz (Arg.var r2.fst)
           (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a3, Arg.imm b3, ())) fun r3 =>
            .jnz (Arg.var r3.fst) eT (.jump Jf.fst ()))
           (.jump Jf.fst ()))
        (.jump Jf.fst ())) m := by
  refine wp_join_grp_mem (fun () => a1 ≠ b1 ∨ a2 ≠ b2 ∨ a3 ≠ b3) (fun _ h => hF h) ?_
  rintro Jf hJf
  refine wp_let_cmp_eq_imm_split (fun h1 => ?_) (fun hne => by
    simp only [wp]; exact hJf () (Or.inl hne))
  refine wp_let_cmp_eq_imm_split (fun h2 => ?_) (fun hne => by
    simp only [wp]; exact hJf () (Or.inr (Or.inl hne)))
  exact wp_let_cmp_eq_imm_split (fun h3 => hT h1 h2 h3) (fun hne => by
    simp only [wp]; exact hJf () (Or.inr (Or.inr hne)))

private theorem wp_let_add2_ugt_ret_val {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b c retVal : BitVec 64} {e : Expr Val Cont [i64]}
    (hfail : Q (retVal, ()) m)
    (hle : (a + b).toNat ≤ c.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.imm b, ())) fun s =>
      .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var s.fst, Arg.imm c, ())) fun r =>
      .jnz (Arg.var r.fst) (.ret (Arg.imm retVal, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hle (by bv_omega)

private theorem wp_let_cmp_uge_imm_ret_val {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b retVal : BitVec 64} {e : Expr Val Cont [i64]}
    (hfail : Q (retVal, ()) m) (hlt : a.toNat < b.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm retVal, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hlt (by bv_omega)

private theorem wp_let_cmp_uge_ret_val {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b retVal : BitVec 64} {e : Expr Val Cont [i64]}
    (hfail : Q (retVal, ()) m) (hlt : a.toNat < b.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm retVal, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hlt (by bv_omega)

private theorem wp_let_cmp_eq_imm_ret_val {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b retVal : BitVec 64} {e : Expr Val Cont [i64]}
    (hfail : Q (retVal, ()) m) (hne : a ≠ b → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm retVal, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hne (by assumption)

private theorem wp_bv_read_monom_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hMonom : Γ.Has "sc_bv_read_monom" scBvReadMonomSpec)
    {prob : SundanceProb} {probBytes vmapBytes : List UInt8}
    {probPtr tid vmapPtr nVars stkPtr outPtr o0 o1 o2 : BitVec 64} {w : Nat}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      region stkPtr 256 ⋆ array (t := i64) outPtr [o0, o1, o2] ⋆ R) m)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hw : ValidWidth w) (hvmap : BvVmapValid prob vmapBytes nVars.toNat w)
    (htid : NodeHasBvWidth prob tid.toNat w)
    (hk : ∀ rc c m0 m1 m', (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
        region stkPtr 256 ⋆ array (t := i64) outPtr [c, m0, m1] ⋆ R) m' →
      (rc = 1#64 → monomValid m0 m1 ∧
        let vmap := bvVmapFromBytes vmapBytes nVars.toNat
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          evalTerm (mkBvPolyEnv prob M ρ w vmap) ⟨c, m0, m1⟩ =
            evalBvNode prob M ρ w tid.toNat) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bv_read_monom"
      (Arg.var probPtr, Arg.var tid, Arg.var vmapPtr, Arg.var nVars, Arg.var stkPtr,
       Arg.var outPtr, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hMonom (probPtr, tid, vmapPtr, nVars, stkPtr, outPtr, ()) m _ X
      ⟨prob, probBytes, vmapBytes, w, o0, o1, o2, R, hm, hprob, hwf, htyp, hw, hvmap, htid, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

/-! ## 3. `sc_bv_accum_expr_wp` -/

theorem sc_bv_accum_expr_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hMonom : Γ.Has "sc_bv_read_monom" scBvReadMonomSpec) :
    ∀ xs m Q X, scBvAccumExprSpec xs m Q X → Func.wp Γ sc_bv_accum_expr_body xs m Q X := by
  rintro ⟨probPtr, rootTid, sign, vmapPtr, nvAndCap, scratchPtr, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, vmapBytes, w, t0, t1, t2, accLen0, soaWs0, R,
     hm, hprob, hwf, htyp, hw, hvmap, hroot, hcapPos, hcap30, hsoa0L, hacc0Le, hQ⟩
  unfold Func.wp sc_bv_accum_expr_body
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hnoB := hpv.node_bound
  have hnv16 : nvAndCap.toNat % 2 ^ 32 ≤ 16 := hvmap.1
  have hvmLen : vmapBytes.length = 4 * (1 + nvAndCap.toNat % 2 ^ 32) := hvmap.2.1
  have hvm60 : vmapBytes.length < 2 ^ 60 := by omega
  have hnvToNat : (nvAndCap &&& 0xFFFFFFFF#64).toNat = nvAndCap.toNat % 2 ^ 32 := by
    have hmask : (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 := by decide
    rw [BitVec.toNat_and, hmask]
    exact Nat.and_two_pow_sub_one_eq_mod nvAndCap.toNat 32
  have hcapToNat : (nvAndCap >>> (32 : Nat)).toNat = nvAndCap.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  obtain ⟨stk0, hstk0L, hmCarv⟩ := bv_accum_carve_scratch (m := mem)
    (R := bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i64) (scratchPtr + 768#64) [t0, t1, t2, accLen0] ⋆
      region (scratchPtr + 800#64) 224 ⋆ array (t := i64) (scratchPtr + 1024#64) soaWs0 ⋆ R)
    (by framecalc using hm)
  have hpbMem : (bytes probPtr probBytes ⋆ (bytes vmapPtr vmapBytes ⋆
      array (t := i64) scratchPtr stk0 ⋆ region (scratchPtr + 512#64) 256 ⋆
      array (t := i64) (scratchPtr + 768#64) [t0, t1, t2, accLen0] ⋆
      region (scratchPtr + 800#64) 224 ⋆ array (t := i64) (scratchPtr + 1024#64) soaWs0 ⋆ R)) mem :=
    by framecalc using hmCarv
  dsimp only
  refine wp_let_and_imm ?_; refine wp_let_lshr_imm (n := 32) rfl (by decide) ?_
  refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_; dsimp only
  let nVarsBv := nvAndCap &&& 0xFFFFFFFF#64
  let capBv := nvAndCap >>> (32 : Nat)
  have hnvLt16 : nVarsBv.toNat ≤ 16 := by dsimp only [nVarsBv]; rw [hnvToNat]; exact hnv16
  have hvmLen' : vmapBytes.length = 4 * (1 + nVarsBv.toNat) := by
    dsimp only [nVarsBv]; rw [hnvToNat]; exact hvmLen
  let nodeOff := BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (2#64).toNat)
  have hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff :=
    probSecOff_bv64_toNat hph 2#64 (by change prob.hdr.layout.nodeOff < _; omega)
  refine wp_let_add_imm_bv ?_; dsimp only
  refine wp_let_add_imm_bv ?_; dsimp only
  refine wp_let_add_imm_bv ?_; dsimp only
  have htmInit : (array (t := i64) (scratchPtr + 768#64) [t0, t1, t2, accLen0] ⋆
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ array (t := i64) scratchPtr stk0 ⋆
        region (scratchPtr + 512#64) 256 ⋆ region (scratchPtr + 800#64) 224 ⋆
        array (t := i64) (scratchPtr + 1024#64) soaWs0 ⋆ R)) mem := by framecalc using hmCarv
  refine wp_bv_accum_load_tmp3 htmInit ?_
  have hstkInit : (array (t := i64) scratchPtr stk0 ⋆
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ region (scratchPtr + 512#64) 256 ⋆
        array (t := i64) (scratchPtr + 768#64) [t0, t1, t2, accLen0] ⋆
        region (scratchPtr + 800#64) 224 ⋆
        array (t := i64) (scratchPtr + 1024#64) soaWs0 ⋆ R)) mem :=
    by framecalc using hmCarv
  refine wp_bv_accum_store_stk01 hstk0L hstkInit fun m0 hm0 => ?_
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (accBv, spBv, budBv, ()) ml =>
      spBv.toNat ≤ 32 ∧ accLen0.toNat ≤ accBv.toNat ∧ accBv.toNat ≤ capBv.toNat ∧
      ∃ (stkWs soaWs : List (BitVec 64)) (tm0 tm1 tm2 tm3 : BitVec 64),
        stkWs.length = 64 ∧ soaWs.length = 3 * capBv.toNat ∧
        (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
          array (t := i64) scratchPtr stkWs ⋆ region (scratchPtr + 512#64) 256 ⋆
          array (t := i64) (scratchPtr + 768#64) [tm0, tm1, tm2, tm3] ⋆
          region (scratchPtr + 800#64) 224 ⋆ array (t := i64) (scratchPtr + 1024#64) soaWs ⋆ R) ml ∧
        (∀ i < spBv.toNat, NodeHasBvWidth prob (stkWs.getD (2 * i) 0#64).toNat w) ∧
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVarsBv.toNat)
          evalPoly env (termsSlice soaWs capBv.toNat 0 accBv.toNat) +
            evalBvSumStack (evalBvNode prob M ρ w) (bvSumPairs stkWs spBv.toNat) =
            evalPoly env (termsSlice soaWs0 capBv.toNat 0 accLen0.toNat) +
              sign.truncate w * evalBvNode prob M ρ w rootTid.toNat)
    (fun (_, _, budBv, ()) _ => budBv.toNat)
    (by rintro J hJ; simp only [wp]
        refine hJ (accLen0, 1#64, 256#64, ()) m0
          ⟨by decide, Nat.le_refl _, by rw [hcapToNat]; exact hacc0Le,
          (stk0.set 0 rootTid).set 1 sign, soaWs0, t0, t1, t2, accLen0,
          by simp [hstk0L], by rw [hcapToNat]; exact hsoa0L, by framecalc using hm0,
          fun i hi => by
            change i < 1 at hi
            have hi0 : i = 0 := by omega
            subst hi0
            rw [list_getD_set_ne (by decide), list_getD_set_eq (by omega)]; exact hroot,
          fun M ρ => by
            dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl, bvSumPairs_succ,
              bvSumPairs_zero, List.nil_append, evalBvSumStack, List.foldl_cons, List.foldl_nil,
              BitVec.zero_add, list_getD_set_ne (by decide), list_getD_set_eq (by omega),
              list_getD_set_eq (by simp [hstk0L])]⟩) ?_
  rintro J ⟨accBv, spBv, budBv, ⟨⟩⟩ ml
    ⟨hspLe, haccGe0, haccLeCap, stkWs, soaWs, tm0, tm1, tm2, tm3, hstkL, hsoaL, hmL,
     hstkOk, hinv⟩ ih
  try dsimp only [Blocks.get]
  have hretFail : ∀ tm0' tm1' tm2' tm3' soa' m', soa'.length = 3 * capBv.toNat →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
        array (t := i64) scratchPtr stkWs ⋆ region (scratchPtr + 512#64) 256 ⋆
        array (t := i64) (scratchPtr + 768#64) [tm0', tm1', tm2', tm3'] ⋆
        region (scratchPtr + 800#64) 224 ⋆ array (t := i64) (scratchPtr + 1024#64) soa' ⋆ R) m' →
      Q (0xFFFFFFFFFFFFFFFF, ()) m' := by
    intro tm0' tm1' tm2' tm3' soa' m' hlen' hm'
    have hreg := bv_accum_uncarve hstkL (m' := m') (by framecalc using hm')
    exact hQ 0xFFFFFFFFFFFFFFFF tm0' tm1' tm2' tm3' soa' m' (by rw [← hcapToNat]; exact hlen')
      (by framecalc using hreg) (fun h => absurd BitVec.ofNat_eq_ofNat.symm h)
  have hretFailL : Q (0xFFFFFFFFFFFFFFFF, ()) ml := hretFail tm0 tm1 tm2 tm3 soaWs ml hsoaL hmL
  refine wp_join_grp_mem (fun () => spBv = 0#64 ∨ budBv = 0#64) (fun _ _ => by
    have htmM : (array (t := i64) (scratchPtr + 768#64) [tm0, tm1, tm2, tm3] ⋆
        (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ array (t := i64) scratchPtr stkWs ⋆
          region (scratchPtr + 512#64) 256 ⋆ region (scratchPtr + 800#64) 224 ⋆
          array (t := i64) (scratchPtr + 1024#64) soaWs ⋆ R)) ml := by framecalc using hmL
    refine wp_bv_accum_exit_ret hretFailL htmM fun hsp0 m1 hm1 => ?_
    have hreg := bv_accum_uncarve hstkL (m' := m1) (by framecalc using hm1)
    refine hQ accBv tm0 tm1 tm2 accBv soaWs m1 (by rw [← hcapToNat]; exact hsoaL)
      (by framecalc using hreg) fun _ => ⟨rfl, haccGe0, by rw [← hcapToNat]; exact haccLeCap,
        fun M ρ => ?_⟩
    have h1 := hinv M ρ; dsimp only at hsp0; rw [hsp0] at h1
    change evalPoly _ (termsSlice soaWs capBv.toNat 0 accBv.toNat) + 0#w = _ at h1
    rw [BitVec.add_zero] at h1
    dsimp only [nVarsBv, capBv] at h1
    simpa only [hnvToNat, hcapToNat] using h1) ?_
  rintro Jexit hJexit
  refine wp_let_cmp_ugt_imm_split_bv (fun hspPos => ?_) (fun hsp0 => by
    dsimp only at hsp0; change spBv.toNat ≤ 0 at hsp0
    simp only [wp]; exact hJexit () (Or.inl (BitVec.eq_of_toNat_eq (by change _ = 0; omega))))
  refine wp_let_cmp_ugt_imm_split_bv (fun hbudPos => ?_) (fun hbud0 => by
    dsimp only at hbud0; change budBv.toNat ≤ 0 at hbud0
    simp only [wp]; exact hJexit () (Or.inr (BitVec.eq_of_toNat_eq (by change _ = 0; omega))))
  dsimp only at hspPos hbudPos; change 0 < spBv.toNat at hspPos; change 0 < budBv.toNat at hbudPos
  have hbud1 : (budBv - 1#64).toNat < budBv.toNat := by
    rw [bv64_sub_toNat_eq (by change 1 ≤ budBv.toNat; omega)]
    change budBv.toNat - 1 < budBv.toNat; omega
  have hsp1 : (spBv - 1#64).toNat = spBv.toNat - 1 := by
    rw [bv64_sub_toNat_eq (by change 1 ≤ spBv.toNat; omega)]; rfl
  refine wp_let_sub_imm_bv ?_; dsimp only; refine wp_let_sub_imm_bv ?_; dsimp only
  have hstkM : (array (t := i64) scratchPtr stkWs ⋆ (bytes probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ region (scratchPtr + 512#64) 256 ⋆
      array (t := i64) (scratchPtr + 768#64) [tm0, tm1, tm2, tm3] ⋆
      region (scratchPtr + 800#64) 224 ⋆
      array (t := i64) (scratchPtr + 1024#64) soaWs ⋆ R)) ml := by
    framecalc using hmL
  refine wp_bv_accum_load_pair (by change (spBv - 1#64).toNat < 32; rw [hsp1]; omega)
    hstkL hstkM ?_
  let tidBv := stkWs.getD (2 * (spBv - 1#64).toNat) 0#64
  let scBv := stkWs.getD (2 * (spBv - 1#64).toNat + 1) 0#64
  have htidOk : NodeHasBvWidth prob tidBv.toNat w := hstkOk (spBv - 1#64).toNat (by omega)
  have hinvSplit : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVarsBv.toNat)
      evalPoly env (termsSlice soaWs capBv.toNat 0 accBv.toNat) +
        (evalBvSumStack (evalBvNode prob M ρ w) (bvSumPairs stkWs (spBv - 1#64).toNat) +
          scBv.truncate w * evalBvNode prob M ρ w tidBv.toNat) =
        evalPoly env (termsSlice soaWs0 capBv.toNat 0 accLen0.toNat) +
          sign.truncate w * evalBvNode prob M ρ w rootTid.toNat := by
    intro M ρ; have h := hinv M ρ
    rw [show spBv.toNat = (spBv - 1#64).toNat + 1 by omega, bvSumPairs_succ,
      evalBvSumStack_snoc] at h
    exact h
  have hvmM : (bytes vmapPtr vmapBytes ⋆ (bytes probPtr probBytes ⋆
      array (t := i64) scratchPtr stkWs ⋆ region (scratchPtr + 512#64) 256 ⋆
      array (t := i64) (scratchPtr + 768#64) [tm0, tm1, tm2, tm3] ⋆
      region (scratchPtr + 800#64) 224 ⋆
      array (t := i64) (scratchPtr + 1024#64) soaWs ⋆ R)) ml := by
    framecalc using hmL
  -- Inner `is_var` scan `while (v < n_vars)` (pure, preserves heap & invariant)
  refine wp_loop_inv (ts := [i64, i64])
    (fun (_, vC, ()) mlV => mlV = ml ∧ vC.toNat ≤ nVarsBv.toNat)
    (fun (_, vC, ()) _ => nVarsBv.toNat - vC.toNat)
    (by rintro Jv hJv; simp only [wp]; exact hJv (0#64, 0#64, ()) ml ⟨rfl, Nat.zero_le _⟩) ?_
  rintro Jv ⟨isVarC, vC, ⟨⟩⟩ mlV ⟨hmlEq, hvLe⟩ ihV
  subst mlV; try dsimp only [Blocks.get]
  refine wp_let_cmp_ult_split (fun hvLt => ?_) (fun hvGe => ?_)
  · dsimp only at hvLt; change vC.toNat < nVarsBv.toNat at hvLt
    have hvo : ((1#64 + vC) * 4#64).toNat = 4 * (1 + vC.toNat) := by
      simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine wp_join_grp2_bv
      (P := fun _ vN mN => mN = ml ∧ vN.toNat ≤ nVarsBv.toNat ∧
        nVarsBv.toNat - vN.toNat < nVarsBv.toNat - vC.toNat)
      (fun ivN vN mN ⟨h1, h2, hdec⟩ => ihV (ivN, vN, ()) mN hdec ⟨h1, h2⟩) ?_
    rintro Jvi hJvi
    refine wp_bv_add1_mul4 ?_; dsimp only
    refine wp_rd32_at hRd32 hvmM hvm60
      (by change ((1#64 + vC) * 4#64).toNat + 4 ≤ _; rw [hvo, hvmLen']; omega) ?_
    dsimp only
    refine wp_let_cmp_eq_split (fun _ => by
      simp only [wp]; exact hJvi 1#64 nVarsBv ml ⟨rfl, Nat.le_refl _, by omega⟩) (fun _ => ?_)
    refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
    have hv1 : (vC + 1#64).toNat = vC.toNat + 1 := bv64_toNat_add_one (by omega)
    exact hJvi isVarC (vC + 1#64) ml ⟨rfl, by omega, by omega⟩
  · dsimp only at hvGe
    obtain ⟨htidLt, nd, hndAt, sr, hsrAt, hsrBv, hsrW⟩ := htidOk
    obtain ⟨nd', hnd', ha0W, ha1W, hopW, harW, _⟩ := hpv.node_get tidBv.toNat htidLt
    rw [hndAt, Option.some.injEq] at hnd'; subst hnd'
    have hrec : (nodeOff + tidBv * 16#64).toNat = prob.hdr.layout.nodeOff + 16 * tidBv.toNat := by
      rw [bv64_add_mul16_toNat_fast (by rw [hnoEq]; omega), hnoEq]
    have hr4 : (nodeOff + tidBv * 16#64 + 4#64).toNat =
        prob.hdr.layout.nodeOff + 16 * tidBv.toNat + 4 := by
      rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 4 < _; omega), hrec]; rfl
    have hr8 : (nodeOff + tidBv * 16#64 + 8#64).toNat =
        prob.hdr.layout.nodeOff + 16 * tidBv.toNat + 8 := by
      rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 8 < _; omega), hrec]; rfl
    have hpbL : (bytes probPtr probBytes ⋆ (bytes vmapPtr vmapBytes ⋆
        array (t := i64) scratchPtr stkWs ⋆ region (scratchPtr + 512#64) 256 ⋆
        array (t := i64) (scratchPtr + 768#64) [tm0, tm1, tm2, tm3] ⋆
        region (scratchPtr + 800#64) 224 ⋆ array (t := i64) (scratchPtr + 1024#64) soaWs ⋆ R)) ml :=
      by framecalc using hmL
    refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
    refine wp_rd32_at hRd32 hpbL hplen60
      (by change (nodeOff + tidBv * 16#64).toNat + 4 ≤ _; rw [hrec]; omega) ?_; dsimp only
    refine wp_let_add_imm_rd32 hRd32 hpbL hplen60
      (by change (nodeOff + tidBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hr4]; omega) ?_
    refine wp_let_add_imm_rd32 hRd32 hpbL hplen60
      (by change (nodeOff + tidBv * 16#64 + 8#64).toNat + 4 ≤ _; rw [hr8]; omega) ?_; dsimp only
    refine wp_let_and_imm ?_; refine wp_let_lshr_imm (n := 16) rfl (by decide) ?_; dsimp only
    let a0Bv := rd32Bv64 probBytes (nodeOff + tidBv * 16#64).toNat
    let a1Bv := rd32Bv64 probBytes (nodeOff + tidBv * 16#64 + 4#64).toNat
    let w2Bv := rd32Bv64 probBytes (nodeOff + tidBv * 16#64 + 8#64).toNat
    have ha0E : a0Bv.toNat = nd.a0.toNat := rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64) hrec ha0W
    have ha1E : a1Bv.toNat = nd.a1.toNat :=
      rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64 + 4#64) hr4 ha1W
    have hopE : (w2Bv &&& 65535#64).toNat = nd.op.toNat :=
      rd32Bv64_u16_of_off (nodeOff + tidBv * 16#64 + 8#64) hr8 hopW
    have harE : (w2Bv >>> (16 : Nat)).toNat = nd.ar.toUInt16.toNat :=
      rd32Bv64_hi16_u16_of_off (nodeOff + tidBv * 16#64 + 8#64) hr8 harW
    refine wp_join_grp2_bv
      (P := fun accN spN mN =>
        spN.toNat ≤ 32 ∧ accLen0.toNat ≤ accN.toNat ∧ accN.toNat ≤ capBv.toNat ∧
        ∃ (stkN soaN : List (BitVec 64)) (t0N t1N t2N t3N : BitVec 64),
          stkN.length = 64 ∧ soaN.length = 3 * capBv.toNat ∧
          (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
            array (t := i64) scratchPtr stkN ⋆ region (scratchPtr + 512#64) 256 ⋆
            array (t := i64) (scratchPtr + 768#64) [t0N, t1N, t2N, t3N] ⋆
            region (scratchPtr + 800#64) 224 ⋆
            array (t := i64) (scratchPtr + 1024#64) soaN ⋆ R) mN ∧
          (∀ i < spN.toNat, NodeHasBvWidth prob (stkN.getD (2 * i) 0#64).toNat w) ∧
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVarsBv.toNat)
            evalPoly env (termsSlice soaN capBv.toNat 0 accN.toNat) +
              evalBvSumStack (evalBvNode prob M ρ w) (bvSumPairs stkN spN.toNat) =
              evalPoly env (termsSlice soaWs0 capBv.toNat 0 accLen0.toNat) +
                sign.truncate w * evalBvNode prob M ρ w rootTid.toNat)
      (fun accN spN mN hP => ih (accN, spN, budBv - 1#64, ()) mN hbud1 hP) ?_
    rintro Jb1 hJb1
    refine wp_let_eq3_split (fun _ har2 hopAdd => ?_) (fun _ => ?_)
    · -- `bvadd`
      have harEq : nd.ar = .inline2 := bv_ar_from_u16.2.1 (by
        have h := congrArg BitVec.toNat har2; change (w2Bv >>> (16 : Nat)).toNat = 2 at h; omega)
      have hopEq : nd.op = NodeOp.bvadd.toUInt16 := u16_eq_of_toNat (by
        have h := congrArg BitVec.toNat hopAdd
        change (w2Bv &&& 65535#64).toNat = 73 at h; show nd.op.toNat = 73; omega)
      refine wp_let_add2_ugt_ret_val hretFailL fun hsp2Le => ?_
      have hsp2Nat : (spBv - 1#64).toNat + 2 ≤ 32 := by
        rw [bv64_add_toNat_eq (by change (spBv - 1#64).toNat + 2 < 2 ^ 64; rw [hsp1]; omega)]
          at hsp2Le
        change _ + 2 ≤ 32 at hsp2Le; omega
      refine wp_bv_accum_store_pair2 hsp2Nat hstkL hstkM fun m1 hm1 => ?_
      refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
      have hspN : (spBv - 1#64 + 2#64).toNat = (spBv - 1#64).toNat + 2 := by
        rw [bv64_add_toNat_eq (by change (spBv - 1#64).toNat + 2 < 2 ^ 64; rw [hsp1]; omega)]; rfl
      obtain ⟨hokN, hinvN⟩ := bv_accum_step_add hwf htyp hw hndAt hopEq harEq hsrAt hsrBv hsrW
        ha0E ha1E hsp2Nat hstkL (fun i hi => hstkOk i (by omega)) hinvSplit
      exact hJb1 accBv (spBv - 1#64 + 2#64) m1 ⟨by rw [hspN]; omega, haccGe0, haccLeCap,
        (((stkWs.set (2 * (spBv - 1#64).toNat) a0Bv).set (2 * (spBv - 1#64).toNat + 1) scBv).set
          (2 * (spBv - 1#64).toNat + 2) a1Bv).set (2 * (spBv - 1#64).toNat + 3) scBv,
        soaWs, tm0, tm1, tm2, tm3,
        by rw [List.length_set, List.length_set, List.length_set, List.length_set]; exact hstkL,
        hsoaL, by framecalc using hm1, by rw [hspN]; exact hokN, by rw [hspN]; exact hinvN⟩
    · refine wp_join_grp2_fwd_bv fun Jb2 hJb2 => ?_
      refine wp_let_eq3_split (fun _ har2 hopSub => ?_) (fun _ => ?_)
      · -- `bvsub`
        have harEq : nd.ar = .inline2 := bv_ar_from_u16.2.1 (by
          have h := congrArg BitVec.toNat har2; change (w2Bv >>> (16 : Nat)).toNat = 2 at h; omega)
        have hopEq : nd.op = NodeOp.bvsub.toUInt16 := u16_eq_of_toNat (by
          have h := congrArg BitVec.toNat hopSub
          change (w2Bv &&& 65535#64).toNat = 74 at h; show nd.op.toNat = 74; omega)
        refine wp_let_add2_ugt_ret_val hretFailL fun hsp2Le => ?_
        have hsp2Nat : (spBv - 1#64).toNat + 2 ≤ 32 := by
          rw [bv64_add_toNat_eq (by change (spBv - 1#64).toNat + 2 < 2 ^ 64; rw [hsp1]; omega)]
            at hsp2Le
          change _ + 2 ≤ 32 at hsp2Le; omega
        refine wp_bv_accum_store_pair2_sub hsp2Nat hstkL hstkM fun m1 hm1 => ?_
        refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
        have hspN : (spBv - 1#64 + 2#64).toNat = (spBv - 1#64).toNat + 2 := by
          rw [bv64_add_toNat_eq (by change (spBv - 1#64).toNat + 2 < 2 ^ 64; rw [hsp1]; omega)]; rfl
        obtain ⟨hokN, hinvN⟩ := bv_accum_step_sub hwf htyp hw hndAt hopEq harEq hsrAt hsrBv hsrW
          ha0E ha1E hsp2Nat hstkL (fun i hi => hstkOk i (by omega)) hinvSplit
        have hneg1 : (0xFFFFFFFFFFFFFFFF : BitVec 64) = 0xFFFFFFFFFFFFFFFF#64 :=
          BitVec.ofNat_eq_ofNat.symm
        exact hJb2 _ _ _ (hJb1 accBv (spBv - 1#64 + 2#64) m1 ⟨by rw [hspN]; omega, haccGe0,
          haccLeCap,
          (((stkWs.set (2 * (spBv - 1#64).toNat) a0Bv).set (2 * (spBv - 1#64).toNat + 1) scBv).set
            (2 * (spBv - 1#64).toNat + 2) a1Bv).set
              (2 * (spBv - 1#64).toNat + 3) (scBv * 0xFFFFFFFFFFFFFFFF#64),
          soaWs, tm0, tm1, tm2, tm3,
          by rw [List.length_set, List.length_set, List.length_set, List.length_set]; exact hstkL,
          hsoaL, by rw [← hneg1]; framecalc using hm1, by rw [hspN]; exact hokN,
          by rw [hspN]; exact hinvN⟩)
      · refine wp_join_grp2_fwd_bv fun Jb3 hJb3 => ?_
        refine wp_let_eq3_split (fun _ har1 hopNeg => ?_) (fun _ => ?_)
        · -- `bvneg`
          have harEq : nd.ar = .inline1 := bv_ar_from_u16.1 (by
            have h := congrArg BitVec.toNat har1
            change (w2Bv >>> (16 : Nat)).toNat = 1 at h; omega)
          have hopEq : nd.op = NodeOp.bvneg.toUInt16 := u16_eq_of_toNat (by
            have h := congrArg BitVec.toNat hopNeg
            change (w2Bv &&& 65535#64).toNat = 65 at h; show nd.op.toNat = 65; omega)
          refine wp_let_cmp_uge_imm_ret_val hretFailL fun hspLt32 => ?_
          have hsp1Lt : (spBv - 1#64).toNat < 32 := by
            change (spBv - 1#64).toNat < 32 at hspLt32; exact hspLt32
          refine wp_bv_accum_store_pair1_neg hsp1Lt hstkL hstkM fun m1 hm1 => ?_
          refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
          have hspN : (spBv - 1#64 + 1#64).toNat = (spBv - 1#64).toNat + 1 :=
            bv64_toNat_add_one (by omega)
          obtain ⟨hokN, hinvN⟩ := bv_accum_step_neg hwf htyp hw hndAt hopEq harEq hsrAt hsrBv hsrW
            ha0E hsp1Lt hstkL (fun i hi => hstkOk i (by omega)) hinvSplit
          have hneg1 : (0xFFFFFFFFFFFFFFFF : BitVec 64) = 0xFFFFFFFFFFFFFFFF#64 :=
            BitVec.ofNat_eq_ofNat.symm
          exact hJb3 _ _ _ (hJb2 _ _ _ (hJb1 accBv (spBv - 1#64 + 1#64) m1 ⟨by rw [hspN]; omega,
            haccGe0, haccLeCap,
            (stkWs.set (2 * (spBv - 1#64).toNat) a0Bv).set
              (2 * (spBv - 1#64).toNat + 1) (scBv * 0xFFFFFFFFFFFFFFFF#64),
            soaWs, tm0, tm1, tm2, tm3,
            by rw [List.length_set, List.length_set]; exact hstkL,
            hsoaL, by rw [← hneg1]; framecalc using hm1, by rw [hspN]; exact hokN,
            by rw [hspN]; exact hinvN⟩))
        · -- Monomial leaf: call `sc_bv_read_monom` and append to SoA
          refine wp_let_cmp_uge_ret_val hretFailL fun haccLtCap => ?_
          change accBv.toNat < capBv.toNat at haccLtCap
          refine wp_let_add_imm_bv ?_; dsimp only
          have hmMon : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
              region (scratchPtr + 512#64) 256 ⋆
              array (t := i64) (scratchPtr + 768#64) [tm0, tm1, tm2] ⋆
              (array (t := i64) (scratchPtr + 768#64 + 24#64) [tm3] ⋆
                array (t := i64) scratchPtr stkWs ⋆ region (scratchPtr + 800#64) 224 ⋆
                array (t := i64) (scratchPtr + 1024#64) soaWs ⋆ R)) ml := by
            have h1 := (bv_tmp4_split (m := ml)
              (R := bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
                array (t := i64) scratchPtr stkWs ⋆ region (scratchPtr + 512#64) 256 ⋆
                region (scratchPtr + 800#64) 224 ⋆
                array (t := i64) (scratchPtr + 1024#64) soaWs ⋆ R)).mp
              (by framecalc using hmL)
            framecalc using h1
          refine wp_bv_read_monom_at hMonom hmMon hprob hwf htyp hw
            (by change BvVmapValid prob vmapBytes (nvAndCap &&& 0xFFFFFFFF#64).toNat w
                rw [hnvToNat]; exact hvmap)
            ⟨htidLt, nd, hndAt, sr, hsrAt, hsrBv, hsrW⟩ fun rcM cM m0M m1M m1 hrc01 hm1 hmonOk => ?_
          have hm1' : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
              array (t := i64) scratchPtr stkWs ⋆ region (scratchPtr + 512#64) 256 ⋆
              array (t := i64) (scratchPtr + 768#64) [cM, m0M, m1M, tm3] ⋆
              region (scratchPtr + 800#64) 224 ⋆
              array (t := i64) (scratchPtr + 1024#64) soaWs ⋆ R) m1 := by
            have h1 := (bv_tmp4_split (m := m1)
              (R := bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
                array (t := i64) scratchPtr stkWs ⋆ region (scratchPtr + 512#64) 256 ⋆
                region (scratchPtr + 800#64) 224 ⋆
                array (t := i64) (scratchPtr + 1024#64) soaWs ⋆ R)).mpr
              (by framecalc using hm1)
            framecalc using h1
          refine wp_let_cmp_eq_imm_ret_val (hretFail cM m0M m1M tm3 soaWs m1 hsoaL hm1')
            fun hrcNe0 => ?_
          have hrc1 : rcM = 1#64 := hrc01.resolve_left hrcNe0
          have hmSoa : (array (t := i64) (scratchPtr + 768#64) [cM, m0M, m1M, tm3] ⋆
              array (t := i64) (scratchPtr + 1024#64) soaWs ⋆
              (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
                array (t := i64) scratchPtr stkWs ⋆ region (scratchPtr + 512#64) 256 ⋆
                region (scratchPtr + 800#64) 224 ⋆ R)) m1 := by framecalc using hm1'
          have hcap30' : capBv.toNat < 2 ^ 30 := by dsimp only [capBv]; rw [hcapToNat]; exact hcap30
          refine wp_bv_accum_soa0 (by omega) (by omega) hmSoa fun m1a hm1a => ?_
          refine wp_bv_accum_soa1 hcap30' haccLtCap (by rw [List.length_set]; exact hsoaL) hm1a
            fun m1b hm1b => ?_
          refine wp_bv_accum_soa2 hcap30' haccLtCap
            (by rw [List.length_set, List.length_set]; exact hsoaL) hm1b fun m2 hm2 => ?_
          refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
          have hacc1 : (accBv + 1#64).toNat = accBv.toNat + 1 :=
            bv64_toNat_add_one (by rw [hcapToNat] at haccLeCap; omega)
          have hinvN := bv_accum_step_leaf hw haccLtCap hsoaL (hmonOk hrc1).2 hinvSplit
          exact hJb3 _ _ _ (hJb2 _ _ _ (hJb1 (accBv + 1#64) (spBv - 1#64) m2
            ⟨by omega, by omega, by omega, stkWs,
             ((soaWs.set accBv.toNat (scBv * cM)).set (capBv.toNat + accBv.toNat) m0M).set
               (2 * capBv.toNat + accBv.toNat) m1M,
             cM, m0M, m1M, tm3, hstkL,
             by rw [List.length_set, List.length_set, List.length_set]; exact hsoaL,
             by framecalc using hm2, fun i hi => hstkOk i (by omega),
             by rw [hacc1]; exact hinvN⟩))

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
