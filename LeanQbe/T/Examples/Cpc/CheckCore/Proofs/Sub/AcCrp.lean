/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.CrpMatch
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Shared `AC01` & `CRP1` Sub-Checker WP Proofs (`Cpc.CheckCore.Proofs.Sub.AcCrp`)

FrameCalc WP soundness proofs (`<= std3`, `set_option framecalc.check true`, `0` `maxHeartbeats`
overrides) for the `AC01` and `CRP1` (`Bv64` + `Int`/`Real`) sub-checker functions in
`Cpc.CheckCore.Src.SubAcCrpLia`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std.ExtHashMap Lean.Grind LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.GrindCheckers.AC LeanQbe.T.Examples.GrindCheckers.CommRing
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open CrpMatch
open scoped LeanQbe.T.FC

/-! ## 1. `cpc_ac_op_sort_ok` WP Soundness -/

private theorem acFlags_lt_four {f : BitVec 64}
    (h : (f &&& ~~~(3#64 : BitVec 64)) = 0#64) : f.toNat < 4 := by
  have heq : f = f &&& 3#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and]; by_cases h2 : i < 2
    · have ht : (3#64 : BitVec 64).getLsbD i = true := by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide
      rw [ht, Bool.and_true]
    · have hf : (3#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (show (3#64 : BitVec 64).toNat < 2 ^ 2 by decide)
            (Nat.pow_le_pow_right (by decide) (by omega)))
      have hc : (~~~(3#64 : BitVec 64)).getLsbD i = true := by
        rw [BitVec.getLsbD_not, hf]; simp [hi]
      have hz := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_and, hc, Bool.and_true, BitVec.getLsbD_zero] at hz
      rw [hz, Bool.false_and]
  rw [heq, BitVec.toNat_and]; change f.toNat &&& (2 ^ 2 - 1) < 4
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)

private theorem acFlags_and2_zero {f : BitVec 64}
    (h : (f &&& 2#64) = 0#64) : (f.toNat &&& 2) = 0 := by
  have h1 := congrArg BitVec.toNat h
  simpa [BitVec.toNat_and] using h1
private theorem bv3_pack_bits (w : Nat) :
    (((3#64 <<< 32) ||| BitVec.ofNat 64 w).getLsbD 32) = true ∧
    (((3#64 <<< 32) ||| BitVec.ofNat 64 w).getLsbD 33) = true := by
  simp only [BitVec.getLsbD_or]
  have h32 : ((3#64 : BitVec 64) <<< 32).getLsbD 32 = true := by decide
  have h33 : ((3#64 : BitVec 64) <<< 32).getLsbD 33 = true := by decide
  rw [h32, h33]; exact ⟨Bool.true_or _, Bool.true_or _⟩
private abbrev AcSortSpDisj (σ : SmtSort) (sp : BitVec 64) : Prop :=
  (σ = .bool ∧ sp = 0#64) ∨ (σ = .int ∧ sp = 0x0000000100000000#64) ∨
  (σ = .real ∧ sp = 0x0000000200000000#64) ∨
  (∃ w, σ = .bv w ∧ sp = ((3#64 <<< 32) ||| BitVec.ofNat 64 w)) ∨
  (∃ u, σ = .usort u ∧ (sp >>> 32) = 5#64) ∨ (∃ dt, σ = .dt dt ∧ (sp >>> 32) = 9#64)
private theorem sort_eq_bool_of_sp0 {σ : SmtSort} {sp : BitVec 64} (hsp : sp = 0#64)
    (hσ : AcSortSpDisj σ sp) : σ = .bool := by
  subst hsp; rcases hσ with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨w, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
    first | rfl | cases h | (have hb := (bv3_pack_bits w).1; rw [← h] at hb; cases hb)

private theorem sort_eq_int_of_sp1 {σ : SmtSort} {sp : BitVec 64}
    (hsp : sp = 0x0000000100000000#64) (hσ : AcSortSpDisj σ sp) : σ = .int := by
  subst hsp; rcases hσ with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨w, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
    first | rfl | cases h | (have hb := (bv3_pack_bits w).2; rw [← h] at hb; cases hb)

private theorem sort_eq_real_of_sp2 {σ : SmtSort} {sp : BitVec 64}
    (hsp : sp = 0x0000000200000000#64) (hσ : AcSortSpDisj σ sp) : σ = .real := by
  subst hsp; rcases hσ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨w, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
    first | rfl | cases h | (have hb := (bv3_pack_bits w).1; rw [← h] at hb; cases hb)

private theorem sort_eq_bv_of_tag3 {σ : SmtSort} {sp : BitVec 64}
    (hsp : (sp >>> 32) = 3#64) (hσ : AcSortSpDisj σ sp) : ∃ w, σ = .bv w := by
  rcases hσ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨w, rfl, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
    first | exact ⟨w, rfl⟩ | (subst h; cases hsp) | (rw [hsp] at h; cases h)

private theorem wp_ac_or2 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x : Val i32} (k0 k1 : Val i32) {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {eElse : Expr Val Cont rs}
    (hbody : ∀ (J : Cont []), x = k0 ∨ x = k1 → wp Γ Q X ((bodies (J, ())).get Member.here ()) m)
    (helse : wp Γ Q X eElse m) : wp Γ Q X (.group bodies fun Js =>
      .let_ ⟨OpCode.cmp .eq i32 .bool (by decide), (Arg.var x, Arg.imm k0, ())⟩ fun p =>
      .jnz (Arg.var p.fst) (.jump Js.fst ())
        (.let_ ⟨OpCode.cmp .eq i32 .bool (by decide), (Arg.var x, Arg.imm k1, ())⟩ fun p =>
         .jnz (Arg.var p.fst) (.jump Js.fst ()) eElse)) m := by
  refine wp_join0_same (x = k0 ∨ x = k1) (fun J h => hbody J h) fun _ hJ => ?_
  c0_hstraight; refine wp_jnz_split'
    (fun h0 => by c0_hfast_nogrp_nobound
                  exact hJ (Or.inl (of_decide_eq_true (by dsimp [Arg.val] at h0; exact h0))))
    fun _ => ?_
  c0_hstraight; refine wp_jnz_split'
    (fun h1 => by c0_hfast_nogrp_nobound
                  exact hJ (Or.inr (of_decide_eq_true (by dsimp [Arg.val] at h1; exact h1))))
    fun _ => helse
public theorem cpc_ac_op_sort_ok_wp (Γ : Env) : ∀ xs m Q X, cpcAcOpSortOkSpec xs m Q X →
      Func.wp Γ cpc_ac_op_sort_ok_body xs m Q X := by
  rintro ⟨acOp, acFlags, sortSp, modeFlags, ⟨⟩⟩ m Q X hQ
  have herr : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_ac_op_sort_ok_body; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr) (fun hfl4B => ?_)
  have hflLt4 : acFlags.toNat < 4 :=
    acFlags_lt_four (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hfl4B; exact hfl4B))
  have hflGeF : ¬ (acFlags.toNat ≥ 4) := by omega
  clear hfl4B; try c0_hstraight; refine wp_ac_or2 9 10 (fun _ hop => ?_) ?_
  · dsimp only [Blocks.get_here]; c0_hfast_nobound
    · refine hQ 1#64 (Or.inr rfl) fun _ => ⟨Or.inl (by bv_omega), fun σ hσ => ?_⟩
      rw [sort_eq_bool_of_sp0 (by bv_omega) hσ]
      rcases hop with rfl | rfl <;>
        (dsimp only [acOpSortOkB, NodeOp.toUInt16]; simp [UInt32.toNat, hflGeF])
    · exact herr
  c0_hstraight; refine wp_jnz_split' (fun h11 => ?_) (fun _ => ?_)
  · have hop11 : acOp = 11#32 := of_decide_eq_true (by dsimp [Arg.val] at h11; exact h11)
    c0_hstraight; refine wp_jnz_split'
      (fun _ => by c0_hfast_nogrp_nobound; exact herr) (fun hfl2B => ?_)
    have hfl2 := acFlags_and2_zero
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hfl2B; exact hfl2B))
    c0_hfast_nobound
    · refine hQ 1#64 (Or.inr rfl) fun _ => ⟨Or.inl (by bv_omega), fun σ hσ => ?_⟩
      rw [sort_eq_bool_of_sp0 (by bv_omega) hσ]; subst hop11
      dsimp only [acOpSortOkB, NodeOp.toUInt16]; simp [UInt32.toNat, hflGeF, hfl2]
    · exact herr
  · refine wp_ac_or2 0x22 0x24 (fun _ hop => ?_) ?_
    · dsimp only [Blocks.get_here]; c0_hstraight; refine wp_jnz_split'
        (fun _ => by c0_hfast_nogrp_nobound; exact herr) (fun hfl2B => ?_)
      have hfl2 := acFlags_and2_zero
        (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hfl2B; exact hfl2B))
      c0_hfast_nobound
      · refine hQ 1#64 (Or.inr rfl) fun _ => ⟨Or.inr (Or.inl (by bv_omega)), fun σ hσ => ?_⟩
        rw [sort_eq_int_of_sp1 (by bv_omega) hσ]
        rcases hop with rfl | rfl <;>
          (dsimp only [acOpSortOkB, NodeOp.toUInt16]; simp [UInt32.toNat, hflGeF, hfl2])
      · exact herr
    refine wp_ac_or2 0x35 0x37 (fun _ hop => ?_) ?_
    · dsimp only [Blocks.get_here]; c0_hstraight; refine wp_jnz_split'
        (fun _ => by c0_hfast_nogrp_nobound; exact herr) (fun hmrB => ?_)
      have hmr : modeAllowReal modeFlags = true :=
        bne_iff_ne.mpr (of_decide_eq_false (by dsimp [Arg.val] at hmrB; exact hmrB))
      c0_hstraight; refine wp_jnz_split'
        (fun _ => by c0_hfast_nogrp_nobound; exact herr) (fun hfl2B => ?_)
      have hfl2 := acFlags_and2_zero
        (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hfl2B; exact hfl2B))
      c0_hfast_nobound
      · refine hQ 1#64 (Or.inr rfl) fun _ =>
          ⟨Or.inr (Or.inr (Or.inl (by bv_omega))), fun σ hσ => ?_⟩
        rw [sort_eq_real_of_sp2 (by bv_omega) hσ]
        rcases hop with rfl | rfl <;>
          (dsimp only [acOpSortOkB, NodeOp.toUInt16]; simp [UInt32.toNat, hflGeF, hfl2, hmr])
      · exact herr
    refine wp_ac_or2 0x43 0x44 (fun _ hop => ?_) ?_
    · dsimp only [Blocks.get_here]; c0_hfast_nobound
      · refine hQ 1#64 (Or.inr rfl) fun _ =>
          ⟨Or.inr (Or.inr (Or.inr (by bv_omega))), fun σ hσ => ?_⟩
        rcases sort_eq_bv_of_tag3 (by bv_omega) hσ with ⟨w, rfl⟩
        rcases hop with rfl | rfl <;>
          (dsimp only [acOpSortOkB, NodeOp.toUInt16]; simp [UInt32.toNat, hflGeF])
      · exact herr
    refine wp_join0_same (acOp = 0x45#32 ∨ acOp = 0x49#32 ∨ acOp = 0x4B#32)
      (fun _ hop => ?_) (fun _ hJ5 => ?_)
    · dsimp only [Blocks.get_here]; c0_hstraight; refine wp_jnz_split'
        (fun _ => by c0_hfast_nogrp_nobound; exact herr) fun hfl2B => ?_
      have hfl2 := acFlags_and2_zero
        (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hfl2B; exact hfl2B))
      c0_hfast_nobound
      · refine hQ 1#64 (Or.inr rfl) fun _ =>
          ⟨Or.inr (Or.inr (Or.inr (by bv_omega))), fun σ hσ => ?_⟩
        rcases sort_eq_bv_of_tag3 (by bv_omega) hσ with ⟨w, rfl⟩
        rcases hop with rfl | rfl | rfl <;>
          (dsimp only [acOpSortOkB, NodeOp.toUInt16]; simp [UInt32.toNat, hflGeF, hfl2])
      · exact herr
    · c0_hstraight; refine wp_jnz_split'
        (fun h69 => by c0_hfast_nogrp_nobound; exact hJ5 (Or.inl
          (of_decide_eq_true (by dsimp [Arg.val] at h69; exact h69)))) fun _ => ?_
      c0_hstraight; refine wp_jnz_split'
        (fun h73 => by c0_hfast_nogrp_nobound; exact hJ5 (Or.inr (Or.inl
          (of_decide_eq_true (by dsimp [Arg.val] at h73; exact h73))))) fun _ => ?_
      c0_hstraight; refine wp_jnz_split'
        (fun h75 => by c0_hfast_nogrp_nobound; exact hJ5 (Or.inr (Or.inr
          (of_decide_eq_true (by dsimp [Arg.val] at h75; exact h75)))))
        (fun _ => by c0_hfast_nogrp_nobound; exact herr)

#assert_std3 cpc_ac_op_sort_ok_wp

/-! ## 2. `cpc_crp_const_matches` WP Soundness -/

private theorem sval_bv_eq_coef56K {arg : BitVec 64} (harg : arg.toNat < 2 ^ 56) :
    let sval : BitVec 64 :=
      if arg.toNat < 36028797018963968 then arg else -(72057594037927936#64 - arg)
    sval.toInt = CommRing.coef56K arg.toNat ∧
    @IntCast.intCast (BitVec 64) Ring.intCast (CommRing.coef56K arg.toNat) = sval := by
  intro sval
  have his : sval.toInt = CommRing.coef56K arg.toNat := by
    unfold CommRing.coef56K; dsimp only [sval]; by_cases hlt : arg.toNat < 36028797018963968
    · rw [ite_eq_left hlt, Nat.blt_eq.mpr hlt]; dsimp only
      rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * arg.toNat < 2 ^ 64 by omega]
    · rw [ite_eq_right hlt, Bool.eq_false_iff.mpr fun h => hlt (Nat.blt_eq.mp h)]; dsimp only
      let d := 72057594037927936 - arg.toNat
      have h72 : (72057594037927936#64 : BitVec 64).toNat = 72057594037927936 := rfl
      have hsubNat : (72057594037927936#64 - arg).toNat = d := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h72]; omega)), h72]
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg, hsubNat,
        Nat.mod_eq_of_lt (by dsimp [d]; omega)]
      simp only [show ¬ 2 * (2 ^ 64 - d) < 2 ^ 64 by dsimp [d]; omega, ↓reduceIte, Int.negSucc_eq]
      dsimp [d]; omega
  exact ⟨his, by rw [← his]; exact BitVec.ofInt_toInt⟩

private theorem crp_bv64_lit_matches {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {tid : BitVec 32} {arg sval limb : BitVec 64}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (htid : tid.toNat < (⟨p, c⟩ : DagView).nNodes) (harg : arg.toNat < 2 ^ 56)
    (hsort : (⟨p, c⟩ : DagView).nodeSortExt tid.toNat = .bv 64)
    (hsval : sval = if arg.toNat < 36028797018963968 then arg else -(72057594037927936#64 - arg))
    (hopAr : (rawNodeRec in0 cert tid.toNat).op_ar = 0x00040006#32)
    (ha1 : (rawNodeRec in0 cert tid.toNat).a1 = 1#32)
    (ha0Lt : (rawNodeRec in0 cert tid.toNat).a0.toNat <
      (if tid.toNat < (probHdrAt in0).toWire.nNodes.toNat then
        (probHdrAt in0).toWire.nLit.toNat else (certHdrAt cert).toWire.nLitX.toNat))
    (hlimb : limb = if tid.toNat < (probHdrAt in0).toWire.nNodes.toNat then
        u64AtByteOff in0 (probHdrAt in0).toWire.layout.litOff
          (rawNodeRec in0 cert tid.toNat).a0.toNat
      else u64AtByteOff cert (certHdrAt cert).toWire.layout.litXOff
          (rawNodeRec in0 cert tid.toNat).a0.toNat) (heq : limb = sval) :
    CrpRpnMatchesDag ⟨p, c⟩ 0 [] [(arg <<< 8) ||| 1#64] tid.toNat none := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, hliP, _, _, _, hnC, _, hliC, _⟩
  rcases nodeRec?_some_of_lt hnP hnC htid with ⟨wnr, hwnr⟩
  rcases nodeRec_bounds_of_rawDagCtx hctx htid hwnr with
    ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _⟩
  have hwnrOp : wnr.op = NodeOp.bvLit.toUInt16 := u16_eq_of_bv32 (by rw [← hopEq, hopAr]; rfl)
  have hwnrAr : wnr.ar = .literal := ar_eq_of_bv32 (by rw [← harEq, hopAr]; rfl)
  have hwnrA1 : wnr.a1.toNat = 1 := by
    have h1 := congrArg BitVec.toNat ha1Eq; rw [ha1, UInt32.toNat_toBitVec] at h1; exact h1.symm
  rw [show (rawNodeRec in0 cert tid.toNat).a0.toNat = wnr.a0.toNat by
        rw [ha0Eq, UInt32.toNat_toBitVec], ← hpHdr, ← hcHdr] at ha0Lt hlimb
  have hex : extractLitLimbs? ((⟨p, c⟩ : DagView).litsForNode tid.toNat)
      wnr.a0.toNat wnr.a1.toNat = some [UInt64.ofBitVec limb] := by
    rw [hwnrA1]; unfold DagView.litsForNode extractLitLimbs?; dsimp only
    by_cases hltN : tid.toNat < p.nodes.size
    · have hltH : tid.toNat < p.header.nNodes.toNat := by omega
      simp only [hltN, hltH, ↓reduceIte] at ha0Lt hlimb ⊢
      have ha0Sz : wnr.a0.toNat < p.lits.size := by omega
      simp only [ha0Sz, ↓reduceDIte, extractLitLimbs?, Option.some.injEq, List.cons.injEq, and_true]
      rw [hlimb]; exact (prob_lit_eq_u64AtByteOff hctx.2.1 ha0Sz).2
    · have hltH : ¬ tid.toNat < p.header.nNodes.toNat := by omega
      simp only [hltN, hltH, ↓reduceIte] at ha0Lt hlimb ⊢
      have ha0Sz : wnr.a0.toNat < c.litsX.size := by omega
      simp only [ha0Sz, ↓reduceDIte, extractLitLimbs?, Option.some.injEq, List.cons.injEq, and_true]
      rw [hlimb]; exact (cert_litX_eq_u64AtByteOff hctx.2.2.1 ha0Sz).2
  refine ⟨by simp, ?_⟩; simp only [↓reduceIte]; intro val ctx hhom _ extra
  have hv := hhom.1 tid.toNat htid wnr [UInt64.ofBitVec limb] hwnr hsort hwnrAr hwnrOp hex
  rw [limbsToNat, limbsToNat, Nat.zero_mul, Nat.add_zero, UInt64.toNat_ofBitVec,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, heq] at hv
  rcases sval_bv_eq_coef56K harg with ⟨_, hcast⟩; rw [← hsval] at hcast
  simpa only [List.length_singleton, Nat.mul_one, hcast, hv] using
    denoteExprK_pushInt_single ctx harg extra

private theorem cenc_sub_toInt {cenc : BitVec 64} (hbnd : (cenc >>> 1).toNat < 0x20000000000000) :
    ((cenc >>> 1) - 0x10000000000000#64).toInt =
      ((cenc >>> 1).toNat : Int) - 0x10000000000000 := by
  let u := (cenc >>> 1).toNat
  by_cases hge : 0x10000000000000 ≤ u
  · have h10 : (0x10000000000000#64 : BitVec 64).toNat = 0x10000000000000 := rfl
    have hsub : ((cenc >>> 1) - 0x10000000000000#64).toNat = u - 0x10000000000000 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h10]; exact hge)), h10]
    rw [BitVec.toInt_eq_toNat_cond, hsub]
    simp only [show 2 * (u - 0x10000000000000) < 2 ^ 64 by dsimp [u] at *; omega, ↓reduceIte]
    dsimp [u] at *; omega
  · have hsub : ((cenc >>> 1) - 0x10000000000000#64).toNat = 2 ^ 64 - (0x10000000000000 - u) := by
      rw [BitVec.toNat_sub]; change (2 ^ 64 - 0x10000000000000 + u) % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (by dsimp [u] at *; omega)]; dsimp [u] at *; omega
    rw [BitVec.toInt_eq_toNat_cond, hsub]
    simp only [show ¬ 2 * (2 ^ 64 - (0x10000000000000 - u)) < 2 ^ 64 by dsimp [u] at *; omega,
      ↓reduceIte]; dsimp [u] at *; omega

private theorem crp_arith_lit_matches {p : Prob} {c : Cert}
    {tid : BitVec 32} {arg prof sval cenc : BitVec 64}
    (harg : arg.toNat < 2 ^ 56) (hprof : prof.toNat = 1 ∨ prof.toNat = 2)
    (hsort : (⟨p, c⟩ : DagView).nodeSortExt tid.toNat =
      if prof.toNat = 0 then .bv 64 else if prof.toNat = 1 then .int else .real)
    (hsval : sval = if arg.toNat < 36028797018963968 then arg else -(72057594037927936#64 - arg))
    (hbnd : (cenc >>> 1).toNat < 0x20000000000000)
    (hlin : let cv : Int := ((cenc >>> 1).toNat : Int) - 0x10000000000000
      if (if prof = 2#64 then 1#64 else 0#64) = 0#64 then
        (⟨p, c⟩ : DagView).nodeSortExt tid.toNat = .int ∧
          ∀ ival, IsIntHom ⟨p, c⟩ ival → ival tid.toNat = cv
      else ((⟨p, c⟩ : DagView).nodeSortExt tid.toNat = .int ∧
          ∀ ival, IsIntHom ⟨p, c⟩ ival → ival tid.toNat = cv) ∨
        ((⟨p, c⟩ : DagView).nodeSortExt tid.toNat = .real ∧
          ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
            IsRealHom ⟨p, c⟩ ival rval → rval tid.toNat = RealField.ofInt cv))
    (heq : (cenc >>> 1) - 0x10000000000000#64 = sval) :
    CrpRpnMatchesDag ⟨p, c⟩ prof.toNat [] [(arg <<< 8) ||| 1#64] tid.toNat none := by
  have hcvEq : ((cenc >>> 1).toNat : Int) - 0x10000000000000 = CommRing.coef56K arg.toNat := by
    rw [← cenc_sub_toInt hbnd, heq, hsval]; exact (sval_bv_eq_coef56K harg).1
  refine ⟨by simp, ?_⟩; rcases hprof with hp1 | hp2
  · have hpNe2 : prof ≠ 2#64 := fun h => by subst h; cases hp1
    simp only [hp1, Nat.one_ne_zero, ↓reduceIte]; simp only [hpNe2, ↓reduceIte] at hlin
    intro val ctx hhom _ extra
    simpa only [List.length_singleton, Nat.mul_one, (hlin.2 val hhom).trans hcvEq,
      show @IntCast.intCast Int Ring.intCast (CommRing.coef56K arg.toNat) =
        CommRing.coef56K arg.toNat from rfl] using denoteExprK_pushInt_single ctx harg extra
  · have hpEq2 : prof = 2#64 := BitVec.eq_of_toNat_eq hp2
    simp only [hp2, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ↓reduceIte] at hsort ⊢
    simp only [hpEq2, ↓reduceIte, show ¬ (1#64 = 0#64) by decide] at hlin
    rcases hlin with ⟨hbad, _⟩ | ⟨_, hreal⟩
    · rw [hsort] at hbad; cases hbad
    · intro R _ ival rval ctx hhom _ extra
      simpa only [List.length_singleton, Nat.mul_one, hreal R ival rval hhom, hcvEq,
        RealField.ofInt] using denoteExprK_pushInt_single (α := R) ctx harg extra

public theorem cpc_crp_const_matches_wp (Γ : Env) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hLitBnd : Γ.Has "cpc_node_lit_bound" cpcNodeLitBoundSpec)
    (hLitBase : Γ.Has "cpc_node_lit_base" cpcNodeLitBaseSpec)
    (hRd64 : Γ.Has "cpc_rd_u64" cpcRdU64Spec)
    (hLinConst : Γ.Has "cpc_lin_read_const" cpcLinReadConstSpec) :
    ∀ xs m Q X, cpcCrpConstMatchesSpec xs m Q X →
      Func.wp Γ cpc_crp_const_matches_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, tid, arg, prof, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, htid, harg, hprof, hsort, hm, hQ⟩
  have herr : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, hliP, _, _, _, hnC, _, hliC, _⟩
  have hdag := hctx.1
  have htidSz : tid.toNat < p.nodes.size + c.nodesX.size := by
    dsimp only [DagView.nNodes] at htid; exact htid
  have htidRaw : tid.toNat < rawNodeBound true in0 cert := by
    unfold rawNodeBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr]; omega
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simp only [↓reduceIte]; exact sep_cast hm (by ac_rfl)
  let svalExp : BitVec 64 :=
    if arg.toNat < 36028797018963968 then arg else -(72057594037927936#64 - arg)
  unfold Func.wp cpc_crp_const_matches_body
  refine wp_join_same (fun (sv, ()) => sv = svalExp)
    (fun _ ⟨sval, ⟨⟩⟩ hsval => ?_) (fun _ hJsval => ?_)
  · dsimp only [Blocks.get_here]; c0_hstraight
    refine wp_jnz_split' (fun hp0B => ?_) (fun hpNzB => ?_)
    · have hp0 : prof = 0#64 := of_decide_eq_true (by dsimp [Arg.val] at hp0B; exact hp0B)
      subst hp0; simp only [BitVec.toNat_ofNat, Nat.zero_mod, ↓reduceIte] at hsort
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
      refine ⟨true, in0, cert, R, hdag, htidRaw, hmBufs, ?_⟩
      obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag htidRaw hmBufs
      let nr := rawNodeRec in0 cert tid.toNat
      change (bytes (rawNodeAddr in0Ptr certPtr in0 cert tid.toNat) nr.toBytes ⋆ Rnode) m at hmNode
      c0_hstraight; refine wp_load_bytes_off 8 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_op_ar ?_
      c0_hstraight; refine wp_jnz_split'
        (fun _ => by c0_hfast_nogrp_nobound; exact herr) fun hopArB => ?_
      have hopAr : nr.op_ar = 0x00040006#32 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hopArB; exact hopArB)
      c0_hstraight; refine wp_load_bytes_off 4 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a1 ?_
      c0_hstraight; refine wp_jnz_split'
        (fun _ => by c0_hfast_nogrp_nobound; exact herr) fun ha1B => ?_
      have ha1 : nr.a1 = 1#32 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at ha1B; exact ha1B)
      refine wp_load_bytes_zero rfl (by decide) hmNode rfl
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLitBnd
      refine ⟨in0, cert, R, hdag, hm, ?_⟩; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr) fun ha0LtB => ?_
      have ha0Lt : nr.a0.toNat <
          (if tid.toNat < (probHdrAt in0).toWire.nNodes.toNat then
            (probHdrAt in0).toWire.nLit.toNat else (certHdrAt cert).toWire.nLitX.toNat) := by
        dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at ha0LtB
        have hltBv : nr.a0.toNat < (if tid.toNat < (probHdrAt in0).toWire.nNodes.toNat then
            (probHdrAt in0).toWire.nLit.toBitVec else (certHdrAt cert).toWire.nLitX.toBitVec).toNat
          := by simpa [BitVec.ule] using ha0LtB
        by_cases hltN : tid.toNat < (probHdrAt in0).toWire.nNodes.toNat <;>
          (simp only [hltN, ↓reduceIte, UInt32.toNat_toBitVec] at hltBv ⊢; exact hltBv)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLitBase
      refine ⟨in0, cert, R, hdag, hm, ?_⟩
      refine wp_load_bytes_zero rfl (by decide) hmNode rfl
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
      c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd64
      by_cases hltN : tid.toNat < (probHdrAt in0).toWire.nNodes.toNat
      · simp only [hltN, ↓reduceIte] at ha0Lt ⊢
        have hbndP := (prob_lit_eq_u64AtByteOff hctx.2.1 (by rw [hliP, hpHdr]; exact ha0Lt)).1
        rw [hpHdr] at hbndP
        refine ⟨in0Ptr, in0, (probHdrAt in0).toWire.layout.litOff, bytes certPtr cert ⋆ R,
          rfl, hdag.2.1, by rw [bv32_setWidth64_toNat]; omega, sep_cast hm (by ac_rfl), ?_⟩
        rw [bv32_setWidth64_toNat]; c0_hfast_nobound
        · exact hQ 1#64 (Or.inr rfl) fun _ => crp_bv64_lit_matches hctx htid harg hsort hsval
            hopAr ha1 (by rw [ite_eq_left hltN]; exact ha0Lt) (by rw [ite_eq_left hltN])
            (by bv_omega)
        · exact herr
      · simp only [hltN, ↓reduceIte] at ha0Lt ⊢
        have hbndC := (cert_litX_eq_u64AtByteOff hctx.2.2.1 (by rw [hliC, hcHdr]; exact ha0Lt)).1
        rw [hcHdr] at hbndC; have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
        refine ⟨certPtr, cert, (certHdrAt cert).toWire.layout.litXOff, bytes in0Ptr in0 ⋆ R,
          rfl, hdagC.2.1, by rw [bv32_setWidth64_toNat]; omega, sep_cast hm (by ac_rfl), ?_⟩
        rw [bv32_setWidth64_toNat]; c0_hfast_nobound
        · exact hQ 1#64 (Or.inr rfl) fun _ => crp_bv64_lit_matches hctx htid harg hsort hsval
            hopAr ha1 (by rw [ite_eq_right hltN]; exact ha0Lt) (by rw [ite_eq_right hltN])
            (by bv_omega)
        · exact herr
    · have hp12 : prof.toNat = 1 ∨ prof.toNat = 2 := by
        have hne0 : prof ≠ 0#64 := of_decide_eq_false (by dsimp [Arg.val] at hpNzB; exact hpNzB)
        have : prof.toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq h)
        omega
      refine wp_join_same (fun (asort, ()) => asort = if prof = 2#64 then 1#64 else 0#64)
        (fun _ ⟨arithSort, ⟨⟩⟩ hasort => ?_) (fun _ hJa => ?_)
      · dsimp only [Blocks.get_here]; try c0_hstraight
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLinConst
        refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
          hctx, htidSz, by subst hasort; split <;> decide, hm, fun cenc hcenc => ?_⟩
        c0_hstraight; refine wp_jnz_split'
          (fun _ => by c0_hfast_nogrp_nobound; exact herr) fun hoddB => ?_
        have hodd : (cenc &&& 1#64) = 1#64 := by
          have hne0 : (cenc &&& 1#64) ≠ 0#64 :=
            of_decide_eq_false (by dsimp [Arg.val] at hoddB; exact hoddB)
          have hlt2 : (cenc &&& 1#64).toNat < 2 := by
            rw [BitVec.toNat_and]; change cenc.toNat &&& (2 ^ 1 - 1) < 2
            rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
          have : (cenc &&& 1#64).toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq h)
          exact BitVec.eq_of_toNat_eq (by change (cenc &&& 1#64).toNat = 1; omega)
        rcases hcenc hodd with ⟨_, _, hbnd, hlin⟩; subst hasort; c0_hfast_nobound
        · exact hQ 1#64 (Or.inr rfl) fun _ =>
            crp_arith_lit_matches harg hp12 hsort hsval hbnd hlin (by bv_omega)
        · exact herr
      · c0_hstraight; refine wp_jnz_split' (fun hp2B => ?_) (fun hpNot2B => ?_)
        · c0_hfast_nogrp_nobound
          have hp2 : prof = 2#64 := of_decide_eq_true (by dsimp [Arg.val] at hp2B; exact hp2B)
          exact hJa (1#64, ()) (by simp [hp2])
        · c0_hfast_nogrp_nobound
          have hpNot2 : prof ≠ 2#64 :=
            of_decide_eq_false (by dsimp [Arg.val] at hpNot2B; exact hpNot2B)
          exact hJa (0#64, ()) (by simp [hpNot2])
  · c0_hstraight; refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
    · c0_hfast_nogrp_nobound
      have hlt : arg.toNat < 36028797018963968 := by
        dsimp [Arg.val] at hltB; simpa [BitVec.ult] using hltB
      exact hJsval (arg, ()) (by dsimp [svalExp]; rw [ite_eq_left hlt])
    · c0_hfast_nogrp_nobound
      have hge : ¬ arg.toNat < 36028797018963968 := by
        dsimp [Arg.val] at hgeB; simpa [BitVec.ult] using hgeB
      exact hJsval (-(72057594037927936#64 - arg), ()) (by dsimp [svalExp]; rw [ite_eq_right hge])

#assert_std3 cpc_crp_const_matches_wp

/-! ## 3. `cpc_crp_justify_item` WP Soundness -/

private theorem rawResolvePrems?_mem_of_mem {stepIdx : Nat} {fw : List (BitVec 32)}
    (hstepLe : stepIdx ≤ fw.length) :
    ∀ {prems : List FactId} {premTerms : List TermId} {pf : FactId},
      rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) prems = some premTerms → pf ∈ prems →
      ∃ (hpfLt : pf.toNat < fw.length),
        pf.toNat < stepIdx ∧ UInt32.ofBitVec (fw[pf.toNat]'hpfLt) ∈ premTerms
  | [], _, _, _, hmem => nomatch hmem
  | q :: rest, premTerms, pf, hres, hmem => by
    unfold rawResolvePrems? at hres; by_cases hqLt : q.toNat < stepIdx
    · simp only [hqLt, ↓reduceIte] at hres
      have hqF : q.toNat < fw.length := Nat.lt_of_lt_of_le hqLt hstepLe
      rw [decodeRawFacts_getElem? fw stepIdx q.toNat hqLt] at hres
      have hgd : fw.getD q.toNat 0xFFFFFFFF#32 = fw[q.toNat]'hqF := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqF, Option.getD_some]
      rw [hgd] at hres; by_cases hnone : fw[q.toNat]'hqF = 0xFFFFFFFF#32
      · simp [hnone] at hres
      · simp only [hnone, ↓reduceIte] at hres
        cases htail : rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) rest with
        | none => simp [htail] at hres
        | some tids =>
          simp only [htail, Option.some.injEq] at hres; subst hres
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact ⟨hqF, hqLt, List.mem_cons_self ..⟩
          · rcases rawResolvePrems?_mem_of_mem hstepLe htail hrest with ⟨h1, h2, h3⟩
            exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
    · simp [hqLt] at hres

private theorem or_node_inline2_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {cur : BitVec 32} {P : Nat → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hcur : cur.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hop : ((rawNodeRec in0 cert cur.toNat).op_ar &&& 0xFFFF#32) = 10#32)
    (har : ((rawNodeRec in0 cert cur.toNat).op_ar >>> 16) = 2#32) :
    let d : DagView := ⟨p, c⟩; let nr := rawNodeRec in0 cert cur.toNat
    nr.a0.toNat < d.nNodes ∧ nr.a1.toNat < d.nNodes ∧
    (P nr.a0.toNat → DagOrHasDisjunct d P cur.toNat) ∧
    (DagOrHasDisjunct d P nr.a1.toNat → DagOrHasDisjunct d P cur.toNat) := by
  dsimp only; have hinv := rawDagCtx_inv hctx
  rcases nodeRec?_some_of_lt hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 hcur with
    ⟨wnr, hwnr⟩
  rcases nodeRec_bounds_of_rawDagCtx hctx hcur hwnr with
    ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, hIn2, _⟩
  have hwnrOp : wnr.op = NodeOp.or.toUInt16 := u16_eq_of_bv32 (by rw [← hopEq, hop]; rfl)
  have hwnrAr : wnr.ar = .inline2 := ar_eq_of_bv32 (by rw [← harEq, har]; rfl)
  rcases hIn2 hwnrAr with ⟨hbad, _⟩ | ⟨_, ha0Lt, ha1Lt⟩
  · rw [hwnrOp] at hbad; cases hbad
  rw [show (rawNodeRec in0 cert cur.toNat).a0.toNat = wnr.a0.toNat by
        rw [ha0Eq, UInt32.toNat_toBitVec],
      show (rawNodeRec in0 cert cur.toNat).a1.toNat = wnr.a1.toNat by
        rw [ha1Eq, UInt32.toNat_toBitVec]]
  exact ⟨Nat.lt_trans ha0Lt hcur, Nat.lt_trans ha1Lt hcur,
    fun hP => .inline2Left hcur hwnr hwnrOp hwnrAr (Nat.lt_trans ha0Lt hcur) hP,
    fun hT => .inline2Right hcur hwnr hwnrOp hwnrAr hT⟩

private theorem wp_pool_or_rd_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {cur k : BitVec 32} {P : Nat → Prop}
    {aPbase aIdx : Arg Val i64} {cont : Tup Val [i32] → Expr Val Cont rs} {R : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hcur : cur.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hop : ((rawNodeRec in0 cert cur.toNat).op_ar &&& 0xFFFF#32) = 10#32)
    (har : ((rawNodeRec in0 cert cur.toNat).op_ar >>> 16) = 3#32)
    (hk : k.toNat < (rawNodeRec in0 cert cur.toNat).a1.toNat)
    (hpbase : aPbase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤
      cur.toNat)) in0Ptr certPtr in0 cert)
    (haIdx : aIdx.val.toNat = (rawNodeRec in0 cert cur.toNat).a0.toNat + k.toNat)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hcont : ∀ lk : BitVec 32, lk.toNat < (⟨p, c⟩ : DagView).nNodes →
      (P lk.toNat → DagOrHasDisjunct ⟨p, c⟩ P cur.toNat) → wp Γ Q X (cont (lk, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_rd_u32" (aPbase, aIdx, ()) cont) m := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _⟩
  rcases nodeRec?_some_of_lt hnP hnC hcur with ⟨wnr, hwnr⟩
  rcases nodeRec_bounds_of_rawDagCtx hctx hcur hwnr with
    ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, hPool, _⟩
  have hwnrOp : wnr.op = NodeOp.or.toUInt16 := u16_eq_of_bv32 (by rw [← hopEq, hop]; rfl)
  have hwnrAr : wnr.ar = .pooled := ar_eq_of_bv32 (by rw [← harEq, har]; rfl)
  rcases hPool hwnrAr with ⟨_, ⟨hbad, _⟩ | ⟨_, _, hchildLt⟩⟩
  · rw [hwnrOp] at hbad; cases hbad
  rw [show (rawNodeRec in0 cert cur.toNat).a1.toNat = wnr.a1.toNat by
        rw [ha1Eq, UInt32.toNat_toBitVec]] at hk
  rw [show (rawNodeRec in0 cert cur.toNat).a0.toNat = wnr.a0.toNat by
        rw [ha0Eq, UInt32.toNat_toBitVec]] at haIdx
  have hidxLt : wnr.a0.toNat + k.toNat < ((⟨p, c⟩ : DagView).poolForNode cur.toNat).size := by omega
  have hchildCur : (((⟨p, c⟩ : DagView).poolForNode cur.toNat)[wnr.a0.toNat + k.toNat]'hidxLt).toNat
      < (⟨p, c⟩ : DagView).nNodes := Nat.lt_trans (hchildLt k.toNat hk hidxLt) hcur
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  by_cases hge : (probHdrAt in0).toWire.nNodes.toNat ≤ cur.toNat
  · have hnotLt : ¬ cur.toNat < p.nodes.size := by rw [hnP, hpHdr]; omega
    simp only [DagView.poolForNode, hnotLt, ↓reduceIte] at hidxLt hchildCur
    rcases cert_poolX_eq_u32AtBytes hctx.2.2.1 hidxLt with ⟨hmod4, hbnd, hword⟩
    have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
    refine ⟨certPtr, cert, c.header.layout.poolXOff / 4, bytes in0Ptr in0 ⋆ R,
      by simp only [hpbase, decide_eq_true hge, rawLocalPoolBase, ↓reduceIte, ← hcHdr]
         congr 2; omega,
      hdagC.2.1, by rw [haIdx]; omega, sep_cast hm (by ac_rfl), ?_⟩
    have hlkNat : (BitVec.ofNat 32
        (u32AtBytes cert (c.header.layout.poolXOff / 4 + aIdx.val.toNat))).toNat =
        (c.poolX[wnr.a0.toNat + k.toNat]'hidxLt).toNat := by
      rw [hword, ← haIdx, UInt32.toNat_ofNat', BitVec.toNat_ofNat]
    exact hcont _ (hlkNat ▸ hchildCur) fun hP =>
      .pooled (lk := c.poolX[wnr.a0.toNat + k.toNat]'hidxLt) hcur hwnr hwnrOp hwnrAr hk
        (by simp only [DagView.poolForNode, hnotLt, ↓reduceIte, Array.getElem?_eq_getElem hidxLt])
        hchildCur (hlkNat ▸ hP)
  · have hltP : cur.toNat < p.nodes.size := by rw [hnP, hpHdr]; omega
    simp only [DagView.poolForNode, hltP, ↓reduceIte] at hidxLt hchildCur
    rcases prob_pool_eq_u32AtBytes hctx.2.1 hidxLt with ⟨hmod4, hbnd, hword⟩
    refine ⟨in0Ptr, in0, p.header.layout.poolOff / 4, bytes certPtr cert ⋆ R,
      by rw [hpbase, decide_eq_false hge, rawLocalPoolBase, ite_eq_right Bool.false_ne_true,
           ← hpHdr]; congr 2; omega,
      hctx.1.2.1, by rw [haIdx]; omega, sep_cast hm (by ac_rfl), ?_⟩
    have hlkNat : (BitVec.ofNat 32
        (u32AtBytes in0 (p.header.layout.poolOff / 4 + aIdx.val.toNat))).toNat =
        (p.pool[wnr.a0.toNat + k.toNat]'hidxLt).toNat := by
      rw [hword, ← haIdx, UInt32.toNat_ofNat', BitVec.toNat_ofNat]
    exact hcont _ (hlkNat ▸ hchildCur) fun hP =>
      .pooled (lk := p.pool[wnr.a0.toNat + k.toNat]'hidxLt) hcur hwnr hwnrOp hwnrAr hk
        (by simp only [DagView.poolForNode, hltP, ↓reduceIte, Array.getElem?_eq_getElem hidxLt])
        hchildCur (hlkNat ▸ hP)

private theorem wp_ternary2_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x : Val i32} (k cT cF : BitVec 32) {bodies : Tup Cont [[i32]] → Blocks Val Cont rs [[i32]]}
    (hbody : ∀ (J : Cont [i32]) (v : BitVec 32), v = (if x = k then cT else cF) →
      wp Γ Q X ((bodies (J, ())).get Member.here (v, ())) m) : wp Γ Q X (.group bodies fun Js =>
      .let_ ⟨OpCode.cmp .eq i32 .bool (by decide), (Arg.var x, Arg.imm k, ())⟩ fun p =>
      .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm cT, ())) (.jump Js.fst (Arg.imm cF, ()))) m := by
  refine wp_join_same (ts := [i32]) (fun (v, ()) => v = if x = k then cT else cF)
    (fun J ⟨v, ⟨⟩⟩ hv => hbody J v hv) fun _ hJ => ?_
  c0_hstraight; refine wp_jnz_split'
    (fun hT => by c0_hfast_nogrp_nobound
                  exact hJ (cT, ()) (by simp [show x = k from
                    of_decide_eq_true (by dsimp only [Arg.val] at hT; exact hT)]))
    (fun hF => by c0_hfast_nogrp_nobound
                  exact hJ (cF, ()) (by simp [show x ≠ k from
                    of_decide_eq_false (by dsimp only [Arg.val] at hF; exact hF)]))

public theorem cpc_crp_justify_item_wp (Γ : Env) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hLit : Γ.Has "cpc_crp_lit_matches" cpcCrpLitMatchesSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) :
    ∀ xs m Q X, cpcCrpJustifyItemSpec xs m Q X → Func.wp Γ cpc_crp_justify_item_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, isGoal, itemPtr, vmapPtr, nvAndProf, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
     itemOff, vmapOff, insts0, insts1, F,
     hstepPtr, hact, hisGoal, hnVarsLe, hprofLe, hinsts0Pos, hinsts1Pos,
     hitemPtr, hitemBnd, hitemBytes, hvmapPtr, hvmapBnd, hvmapOk, hm, hQ⟩
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, hfactLen, _, _, _, hstepLt, hsAt,
    hposEnc, _, hconclLt, hresPrems⟩
  have hinv := rawDagCtx_inv hctx
  have hdag := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    have ht := hdagC.2.2.2.2; rw [← hinv.2.2.1, ← hinv.2.2.2.1] at ht
    exact Nat.lt_trans ht (by decide)
  have htotEq : p.header.nNodes.toNat + c.header.nNodesX.toNat = (⟨p, c⟩ : DagView).nNodes := by
    dsimp [DagView.nNodes]; rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hstepLeFact : stepIdx ≤ ws.fact.length := by
    rw [hfactLen]; exact Nat.le_trans (Nat.le_of_lt hstepLt) hwp.2.2.2.2.1
  have hstepLtA : stepIdx < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLt
  have hsEq : c.steps[stepIdx]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
    ⟨_, _, hsPremSz, _, hstep4, hstepBnd, hnextLe, hhdrMatch, hpremAt, _, _⟩
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with ⟨_, _, _, hconclW, hnPremW, _⟩
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by rw [hnPremW]; rfl
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let MemInv : Mem 64 → Prop := bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
    CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F
  have hret0 : ∀ m', MemInv m' → Q (0#64, ()) m' := fun m' hm' =>
    hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstFact : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by rw [hstEq]; rfl
  have hstTotN : ws.state.total_nodes.toNat = (⟨p, c⟩ : DagView).nNodes := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32, htotEq]
  have hCallLit : ∀ {tid flags : BitVec 32} {ml : Mem 64} {aTid aFlags : Arg Val i32}
      {k : Tup Val [i64] → Expr Val Cont [i64]}, aTid.val = tid → aFlags.val = flags →
      tid.toNat < (⟨p, c⟩ : DagView).nNodes →
      (((flags >>> 1) &&& 1#32) != 0#32) = (isGoal == 1#32) → MemInv ml →
      (∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → MemInv m' →
        (rc = 1#64 → DagAtomMatchesCrpItem ⟨p, c⟩ (nvAndProf >>> 32).toNat
          (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
          ((flags &&& 1#32) != 0#32) (isGoal == 1#32) tid.toNat insts0 insts1) →
        wp Γ Q X (k (rc, ())) m') →
      wp Γ Q X (.call (as := [i64, i32, i32, i64, i64, i64]) "cpc_crp_lit_matches"
        (Arg.var workPtr, aTid, aFlags, Arg.var itemPtr, Arg.var vmapPtr,
         Arg.var nvAndProf, ()) k) ml := fun haT haF htidLt hpairEq hml hk => by
    apply wp_call_of_spec; dsimp only [vals]; rw [haT, haF]; apply hLit
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, ws, itemOff, vmapOff, insts0, insts1, F,
      hctx, hworkFit, hwlLe, hstEq, hnVarsLe, hprofLe, htidLt, hinsts0Pos,
      fun hp => hinsts1Pos (hpairEq ▸ hp), hitemPtr, by simpa only [hpairEq] using hitemBnd,
      by simpa only [hpairEq] using hitemBytes, hvmapPtr, hvmapBnd, hvmapOk,
      hml, fun rc m' hrc01 hm' hrcOk => hk rc m' hrc01 hm' fun h1 => hpairEq ▸ hrcOk h1⟩
  obtain ⟨Rst0, hmSt0⟩ := cpcWork_state_sep hm
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmSh0 := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by omega) (by omega) hmCert0
  unfold Func.wp cpc_crp_justify_item_body; refine wp_load_state_0 hmSt0 rfl ?_; c0_hstraight
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  c0_hstraight; refine wp_load_bytes_off 4 rfl (by decide) hmSh0 (congrArg (· + 4#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  c0_hstraight; refine wp_load_bytes_off 8 rfl (by decide) hmSh0 (congrArg (· + 8#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  c0_hstraight
  refine wp_load_state_u64 48 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_fact_off ?_
  c0_hstraight; rw [hstIn0, hstCert, hstFact]
  refine wp_ternary2_u32 (x := isGoal) 1#32 2#32 0#32 fun _ pairBit hpb => ?_
  dsimp only [Blocks.get_here]; c0_hstraight
  refine wp_ternary2_u32 (x := isGoal) 0#32 1#32 0#32 fun _ conclBit hcb => ?_
  dsimp only [Blocks.get_here]; c0_hstraight
  have hpremFlags :
      (((pairBit ||| isGoal) >>> 1) &&& 1#32 != 0#32) = (isGoal == 1#32) ∧
      (((pairBit ||| isGoal) &&& 1#32) != 0#32) = (isGoal == 1#32) := by
    subst hpb; rcases hisGoal with rfl | rfl <;> decide
  have hconclFlags :
      (((pairBit ||| conclBit) >>> 1) &&& 1#32 != 0#32) = (isGoal == 1#32) ∧
      (((pairBit ||| conclBit) &&& 1#32) != 0#32) = !(isGoal == 1#32) := by
    subst hpb hcb; rcases hisGoal with rfl | rfl <;> decide
  refine wp_loop_inv (ts := [i32])
    (fun (pIdx, ()) ml => pIdx.toNat ≤ sh.n_prem.toNat ∧ MemInv ml)
    (fun (pIdx, ()) _ => sh.n_prem.toNat - pIdx.toNat)
    (fun _ hJloop => by c0_hfast_nogrp_nobound; exact hJloop (0#32, ()) m ⟨Nat.zero_le _, hm⟩)
    (fun _ ⟨pIdx, ⟨⟩⟩ mAfterP ⟨hpLe, hmAfterP⟩ ihP => ?_)
  dsimp only [Blocks.get_here]; c0_hstraight; refine wp_jnz_split' (fun hpLtB => ?_) (fun _ => ?_)
  · have hpLt : pIdx.toNat < sh.n_prem.toNat := by
      dsimp only [Arg.val] at hpLtB; simpa [BitVec.ult] using hpLtB
    have hpLtSz : pIdx.toNat < s.prems.size := by omega
    c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    have h4pNat : ((4 : Val i64) + BitVec.setWidth 64 pIdx).toNat = 4 + pIdx.toNat := by
      change (4#64 + BitVec.setWidth 64 pIdx).toNat = _; have := pIdx.isLt
      rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
        bv32_setWidth64_toNat, Nat.mod_eq_of_lt (by omega)]
    have hmCertL : (bytes certPtr cert ⋆
        (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F))
        mAfterP := sep_cast hmAfterP (by dsimp only [MemInv, wl]; ac_rfl)
    refine ⟨certPtr, cert, stepOff / 4 + pos, _,
      by rw [hstepPtr]; congr 1; congr 1; omega, hcertFit,
      by rw [h4pNat]; omega, hmCertL, ?_⟩
    rw [h4pNat]
    let pid := BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + (4 + pIdx.toNat)))
    have hpidEq : UInt32.ofBitVec pid = s.prems[pIdx.toNat]'hpLtSz := by
      rw [hpremAt pIdx.toNat hpLtSz, show stepOff / 4 + pos + 4 + pIdx.toNat =
        stepOff / 4 + pos + (4 + pIdx.toNat) by omega]
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_ofBitVec, UInt32.toNat_ofNat', BitVec.toNat_ofNat]
    have hpidMem : UInt32.ofBitVec pid ∈ s.prems.toList := by
      rw [hpidEq]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hpLtSz)
    rcases rawResolvePrems?_mem_of_mem hstepLeFact hresPrems hpidMem with
      ⟨hpidLtF, _, hftidMem⟩
    obtain ⟨RfactL, hmFactL⟩ := cpcWork_fact_sep hmAfterP
    obtain ⟨RstL, hmStL⟩ := cpcWork_state_sep hmAfterP; c0_hstraight
    refine wp_load_u32_arr _ pid.toNat hpidLtF hmFactL
      (by dsimp only [Arg.val]; exact u32_idx_addr _ pid) ?_
    have hp1Nat : (pIdx + (1 : Val i32)).toNat = pIdx.toNat + 1 := by
      change (pIdx + 1#32).toNat = _; have := sh.n_prem.isLt
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    refine wp_join_group (fun _ mNext => MemInv mNext)
      (fun _ ⟨⟩ mNext hmNext => by
        dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
        exact ihP (pIdx + (1 : Val i32), ()) mNext (by dsimp only; omega) ⟨by omega, hmNext⟩)
      (fun _ hJcontP => ?_)
    c0_hstraight; refine wp_load_state_u32 108 hmStL (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_total_nodes ?_
    c0_hstraight; refine wp_jnz_split' (fun hftLtB => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJcontP () mAfterP hmAfterP)
    have hftLt : (ws.fact[pid.toNat]'hpidLtF).toNat < (⟨p, c⟩ : DagView).nNodes := by
      rw [← hstTotN]; dsimp only [Arg.val] at hftLtB; simpa [BitVec.ult] using hftLtB
    refine hCallLit rfl rfl hftLt hpremFlags.1 hmAfterP fun rc m1 _ hm1 hrcOk => ?_
    c0_hstraight; refine wp_jnz_split'
      (fun hrc1B => by
        c0_hfast_nogrp_nobound
        have hrc1 : rc = 1#64 := of_decide_eq_true (by dsimp only [Arg.val] at hrc1B; exact hrc1B)
        refine hQ 1#64 m1 (Or.inr rfl) hm1 fun _ => Or.inl ⟨_, hftidMem, hftLt, ?_⟩
        simpa only [Arg.val, UInt32.toNat_ofBitVec, ← hpremFlags.2] using hrcOk hrc1)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJcontP () m1 hm1)
  · obtain ⟨RstA, hmStA⟩ := cpcWork_state_sep hmAfterP
    refine wp_load_state_u32 108 hmStA (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_total_nodes ?_
    c0_hstraight
    let Pconcl : Nat → Prop := fun ct =>
      DagAtomMatchesCrpItem ⟨p, c⟩ (nvAndProf >>> 32).toNat
        (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
        (!(isGoal == 1#32)) (isGoal == 1#32) ct insts0 insts1
    have hconclNat : sh.concl.toNat = s.header.concl.toNat := by rw [hconclW]; rfl
    refine wp_loop_inv (ts := [i32, i64])
      (fun (cur, _, ()) ml => cur.toNat < (⟨p, c⟩ : DagView).nNodes ∧
        (DagOrHasDisjunct ⟨p, c⟩ Pconcl cur.toNat →
          DagOrHasDisjunct ⟨p, c⟩ Pconcl s.header.concl.toNat) ∧ MemInv ml)
      (fun (_, budget, ()) _ => budget.toNat)
      (fun _ hJloop => by
        c0_hfast_nogrp_nobound
        refine hJloop (sh.concl, _, ()) mAfterP
          ⟨by rw [hconclNat, ← htotEq]; exact hconclLt, fun h => by rwa [← hconclNat], hmAfterP⟩)
      (fun _ ⟨cur, budget, ⟨⟩⟩ ml ⟨hcurLt, hK, hml⟩ ihOr => ?_)
    dsimp only [Blocks.get_here]; c0_hstraight; refine wp_jnz_split' (fun hbudPosB => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hret0 ml hml)
    have hbudPos : 0 < budget.toNat := by
      dsimp only [Arg.val] at hbudPosB; simpa [BitVec.ult] using hbudPosB
    have hbud'Nat := CrpMatch.bv64_sub1_toNat hbudPos
    c0_hstraight; refine hCallLit rfl rfl hcurLt hconclFlags.1 hml fun rc m1 hrc01 hm1 hrcOk => ?_
    c0_hstraight; refine wp_jnz_split'
      (fun hrc1B => by
        c0_hfast_nogrp_nobound
        have hrc1 : rc = 1#64 := of_decide_eq_true (by dsimp only [Arg.val] at hrc1B; exact hrc1B)
        refine hQ 1#64 m1 (Or.inr rfl) hm1 fun _ => Or.inr (hK (.here hcurLt ?_))
        dsimp only [Pconcl]; rw [← hconclFlags.2]; exact hrcOk hrc1)
      (fun _ => ?_)
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
    have hcurRaw : cur.toNat < rawNodeBound true in0 cert := by
      unfold rawNodeBound; simp only [↓reduceIte, ← hinv.2.2.1, ← hinv.2.2.2.1]
      rw [← hinv.2.2.2.2.2.2.1, ← hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hcurLt
    let nr := rawNodeRec in0 cert cur.toNat
    have hFocusCur : ∀ {mx : Mem 64}, MemInv mx →
        ∃ Rx, (bytes (rawNodeAddr in0Ptr certPtr in0 cert cur.toNat) nr.toBytes ⋆ Rx) mx := by
      intro mx hmx
      have hmB : (cpcBufs true in0Ptr in0 certPtr cert ⋆
          (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) mx := by
        unfold cpcBufs; simp only [↓reduceIte]
        exact sep_cast hmx (by dsimp only [MemInv, wl]; ac_rfl)
      exact focus_rawNodeRec hdag hcurRaw hmB
    have hmBufs1 : (cpcBufs true in0Ptr in0 certPtr cert ⋆
        (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m1 := by
      unfold cpcBufs; simp only [↓reduceIte]
      exact sep_cast hm1 (by dsimp only [MemInv, wl]; ac_rfl)
    refine ⟨true, in0, cert, _, hdag, hcurRaw, hmBufs1, ?_⟩
    obtain ⟨Rnode1, hmNode1⟩ := hFocusCur hm1
    refine wp_load_bytes_off 8 rfl (by decide) hmNode1 (congrArg (_ + ·) rfl)
      (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_op_ar ?_
    c0_hstraight
    refine wp_load_bytes_off 8 rfl (by decide) hmNode1 (congrArg (_ + ·) rfl)
      (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_op_ar ?_
    c0_hstraight; refine wp_jnz_err (hret0 m1 hm1) fun hopOrB => ?_
    have hopOr : (nr.op_ar &&& 0xFFFF#32) = 10#32 :=
      bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hopOrB; exact hopOrB)
    c0_hstraight; refine wp_jnz_split' (fun har2B => ?_) (fun _ => ?_)
    · have har2 : (nr.op_ar >>> 16) = 2#32 :=
        of_decide_eq_true (by dsimp only [Arg.val] at har2B; exact har2B)
      rcases or_node_inline2_props (P := Pconcl) hctx hcurLt hopOr har2 with
        ⟨ha0Lt, ha1Lt, hLeft, hRight⟩
      refine wp_load_bytes_zero rfl (by decide) hmNode1 rfl
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
      refine hCallLit rfl rfl ha0Lt hconclFlags.1 hm1 fun rc2 m2 _ hm2 hrc2Ok => ?_
      c0_hstraight; refine wp_jnz_split'
        (fun hrc2B => by
          c0_hfast_nogrp_nobound
          have hrc2 : rc2 = 1#64 :=
            of_decide_eq_true (by dsimp only [Arg.val] at hrc2B; exact hrc2B)
          refine hQ 1#64 m2 (Or.inr rfl) hm2 fun _ => Or.inr (hK (hLeft ?_))
          dsimp only [Pconcl]; rw [← hconclFlags.2]; exact hrc2Ok hrc2) (fun _ => ?_)
      obtain ⟨Rnode2, hmNode2⟩ := hFocusCur hm2
      refine wp_load_bytes_off 4 rfl (by decide) hmNode2 (congrArg (_ + ·) rfl)
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a1 ?_
      c0_hfast_nogrp_nobound
      exact ihOr (nr.a1, budget - (1 : Val i64), ()) m2 (by dsimp only; omega)
        ⟨ha1Lt, fun h => hK (hRight h), hm2⟩
    · c0_hstraight; refine wp_jnz_split' (fun har3B => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hret0 m1 hm1)
      have har3 : (nr.op_ar >>> 16) = 3#32 :=
        of_decide_eq_true (by dsimp only [Arg.val] at har3B; exact har3B)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
      refine ⟨in0, cert, CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F,
        hdag, sep_cast hm1 (by dsimp only [MemInv]; ac_rfl), ?_⟩
      refine wp_loop_inv (ts := [i32]) (fun (k, ()) mk => k.toNat ≤ nr.a1.toNat ∧ MemInv mk)
        (fun (k, ()) _ => nr.a1.toNat - k.toNat)
        (fun _ hJpool => by c0_hfast_nogrp_nobound; exact hJpool (0#32, ()) m1 ⟨Nat.zero_le _, hm1⟩)
        (fun _ ⟨k, ⟨⟩⟩ mk ⟨hkLe, hmk⟩ ihK => ?_)
      dsimp only [Blocks.get_here]; obtain ⟨RnodeK, hmNodeK⟩ := hFocusCur hmk
      refine wp_load_bytes_off 4 rfl (by decide) hmNodeK (congrArg (_ + ·) rfl)
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a1 ?_
      c0_hstraight; refine wp_jnz_split' (fun hkLtB => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hret0 mk hmk)
      have hkLt : k.toNat < nr.a1.toNat := by
        dsimp only [Arg.val] at hkLtB; simpa [BitVec.ult] using hkLtB
      refine wp_load_bytes_zero rfl (by decide) hmNodeK rfl
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
      c0_hstraight
      have ha0kNat : (BitVec.setWidth 64 nr.a0 + BitVec.setWidth 64 k).toNat =
          nr.a0.toNat + k.toNat := by
        have := nr.a0.isLt; have := k.isLt
        rw [BitVec.toNat_add, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
          Nat.mod_eq_of_lt (by omega)]
      refine wp_pool_or_rd_u32 (P := Pconcl)
        (R := CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)
        hRd32 hctx hcurLt hopOr har3 hkLt rfl ha0kNat
        (sep_cast hmk (by dsimp only [MemInv]; ac_rfl)) fun lk hlkLt hPoolDisj => ?_
      refine hCallLit rfl rfl hlkLt hconclFlags.1 hmk fun rc3 m3 _ hm3 hrc3Ok => ?_
      c0_hstraight; refine wp_jnz_split'
        (fun hrc3B => by
          c0_hfast_nogrp_nobound
          have hrc3 : rc3 = 1#64 :=
            of_decide_eq_true (by dsimp only [Arg.val] at hrc3B; exact hrc3B)
          refine hQ 1#64 m3 (Or.inr rfl) hm3 fun _ => Or.inr (hK (hPoolDisj ?_))
          dsimp only [Pconcl]; rw [← hconclFlags.2]; exact hrc3Ok hrc3) (fun _ => ?_)
      c0_hfast_nogrp_nobound
      have hk1Nat : (k + (1 : Val i32)).toNat = k.toNat + 1 := by
        change (k + 1#32).toNat = _; have := nr.a1.isLt
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact ihK (k + (1 : Val i32), ()) m3 (by dsimp only; omega) ⟨by omega, hm3⟩

#assert_std3 cpc_crp_justify_item_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
