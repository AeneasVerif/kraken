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
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Native.Std3Guard

/-!
# Shared `AC01` & `CRP1` Sub-Checker WP Proofs (`Cpc.CheckCore.Proofs.Sub.AcCrp`)

FrameCalc WP soundness proofs (`<= std3`, `set_option framecalc.check true`) for the `AC01` and
`CRP1` (`Bv64` + `Int`/`Real`) sub-checker functions in `Cpc.CheckCore.Src.SubAcCrpLia`.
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
open scoped LeanQbe.T.FC CpcWpKit

/-! ## 1. `cpc_ac_op_sort_ok` WP Soundness -/

private theorem acFlags_lt_four {f : BitVec 64}
    (h : (f &&& ~~~(3#64 : BitVec 64)) = 0#64) : f.toNat < 4 := by
  have heq : f = f &&& 3#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and]; by_cases h2 : i < 2
    · have ht : (3#64 : BitVec 64).getLsbD i = true := by
        cases i with | zero => decide | succ j => cases j with
          | zero => decide | succ _ => exact absurd h2 (Nat.not_lt.mpr (Nat.le_add_left 2 _))
      rw [ht, Bool.and_true]
    · have hf : (3#64 : BitVec 64).getLsbD i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (by decide : (3#64 : BitVec 64).toNat < 2 ^ 2)
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h2)))
      have hc : (~~~(3#64 : BitVec 64)).getLsbD i = true := by
        rw [BitVec.getLsbD_not, hf, decide_eq_true hi]; rfl
      have hz := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_and, hc, Bool.and_true, BitVec.getLsbD_zero] at hz
      rw [hz, Bool.false_and]
  rw [heq, BitVec.toNat_and]; change f.toNat &&& (2 ^ 2 - 1) < 4
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)

private theorem acFlags_and2_zero {f : BitVec 64} (h : (f &&& 2#64) = 0#64) :
    (f.toNat &&& 2) = 0 := by simpa [BitVec.toNat_and] using congrArg BitVec.toNat h
private theorem bv3_pack_bits (w : Nat) :
    (((3#64 <<< 32) ||| BitVec.ofNat 64 w).getLsbD 32) = true ∧
    (((3#64 <<< 32) ||| BitVec.ofNat 64 w).getLsbD 33) = true := by
  simp only [BitVec.getLsbD_or, show ((3#64 : BitVec 64) <<< 32).getLsbD 32 = true by decide,
    show ((3#64 : BitVec 64) <<< 32).getLsbD 33 = true by decide, Bool.true_or, and_self]
private def AcSortSpDisj (σ : SmtSort) (sp : BitVec 64) : Prop :=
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
  fguard_split h0 => exact hJ (Or.inl h0)
  fguard_split h1 => exact hJ (Or.inr h1)
  exact helse
public theorem cpc_ac_op_sort_ok_wp (Γ : Env) : ∀ xs m Q X, cpcAcOpSortOkSpec xs m Q X →
      Func.wp Γ cpc_ac_op_sort_ok_body xs m Q X := by
  rintro ⟨acOp, acFlags, sortSp, modeFlags, ⟨⟩⟩ m Q X hQ
  have herr : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, cpc_ac_op_sort_ok_body]; fguard_ok herr => hfl4B
  have hflGeF : ¬ (acFlags.toNat ≥ 4) := Nat.not_le.mpr (acFlags_lt_four hfl4B)
  clear hfl4B; fsteps_straight; refine wp_ac_or2 9 10 (fun _ hop => ?_) ?_
  · dsimp only [Blocks.get_here]; fguard_split hsp0 =>
      refine hQ 1#64 (Or.inr rfl) fun _ => ⟨Or.inl hsp0, fun σ hσ => ?_⟩
      rw [sort_eq_bool_of_sp0 hsp0 hσ]
      rcases hop with rfl | rfl <;>
        (dsimp only [acOpSortOkB, NodeOp.toUInt16]; simp [UInt32.toNat, hflGeF])
    fsteps_straight; exact herr
  fguard_split hop11 =>
    fguard_ok herr => hfl2B; have hfl2 := acFlags_and2_zero hfl2B
    fguard_split hsp0 =>
      refine hQ 1#64 (Or.inr rfl) fun _ => ⟨Or.inl hsp0, fun σ hσ => ?_⟩
      rw [sort_eq_bool_of_sp0 hsp0 hσ]; subst hop11
      dsimp only [acOpSortOkB, NodeOp.toUInt16]; simp [UInt32.toNat, hflGeF, hfl2]
    fsteps_straight; exact herr
  refine wp_ac_or2 0x22 0x24 (fun _ hop => ?_) ?_
  · dsimp only [Blocks.get_here]; fguard_ok herr => hfl2B; have hfl2 := acFlags_and2_zero hfl2B
    fguard_split hsp1 =>
      refine hQ 1#64 (Or.inr rfl) fun _ => ⟨Or.inr (Or.inl hsp1), fun σ hσ => ?_⟩
      rw [sort_eq_int_of_sp1 hsp1 hσ]
      rcases hop with rfl | rfl <;>
        (dsimp only [acOpSortOkB, NodeOp.toUInt16]; simp [UInt32.toNat, hflGeF, hfl2])
    fsteps_straight; exact herr
  refine wp_ac_or2 0x35 0x37 (fun _ hop => ?_) ?_
  · dsimp only [Blocks.get_here]; fguard_ok herr => hmrB
    have hmr : modeAllowReal modeFlags = true := bne_iff_ne.mpr hmrB
    fguard_ok herr => hfl2B; have hfl2 := acFlags_and2_zero hfl2B
    fguard_split hsp2 =>
      refine hQ 1#64 (Or.inr rfl) fun _ => ⟨Or.inr (Or.inr (Or.inl hsp2)), fun σ hσ => ?_⟩
      rw [sort_eq_real_of_sp2 hsp2 hσ]
      rcases hop with rfl | rfl <;>
        (dsimp only [acOpSortOkB, NodeOp.toUInt16]; simp [UInt32.toNat, hflGeF, hfl2, hmr])
    fsteps_straight; exact herr
  refine wp_ac_or2 0x43 0x44 (fun _ hop => ?_) ?_
  · dsimp only [Blocks.get_here]; fguard_split hsp3 =>
      refine hQ 1#64 (Or.inr rfl) fun _ => ⟨Or.inr (Or.inr (Or.inr hsp3)), fun σ hσ => ?_⟩
      rcases sort_eq_bv_of_tag3 hsp3 hσ with ⟨w, rfl⟩
      rcases hop with rfl | rfl <;>
        (dsimp only [acOpSortOkB, NodeOp.toUInt16]; simp [UInt32.toNat, hflGeF])
    fsteps_straight; exact herr
  refine wp_join0_same (acOp = 0x45#32 ∨ acOp = 0x49#32 ∨ acOp = 0x4B#32)
    (fun _ hop => ?_) (fun _ hJ5 => ?_)
  · dsimp only [Blocks.get_here]; fguard_ok herr => hfl2B; have hfl2 := acFlags_and2_zero hfl2B
    fguard_split hsp3 =>
      refine hQ 1#64 (Or.inr rfl) fun _ => ⟨Or.inr (Or.inr (Or.inr hsp3)), fun σ hσ => ?_⟩
      rcases sort_eq_bv_of_tag3 hsp3 hσ with ⟨w, rfl⟩
      rcases hop with rfl | rfl | rfl <;>
        (dsimp only [acOpSortOkB, NodeOp.toUInt16]; simp [UInt32.toNat, hflGeF, hfl2])
    fsteps_straight; exact herr
  · fguard_split h69 => exact hJ5 (Or.inl h69)
    fguard_split h73 => exact hJ5 (Or.inr (Or.inl h73))
    fguard_split h75 => exact hJ5 (Or.inr (Or.inr h75))
    fsteps_straight; exact herr

#assert_std3 cpc_ac_op_sort_ok_wp

/-! ## 2. `cpc_crp_const_matches` WP Soundness -/

private theorem bv64_neg_sub_toInt {x : BitVec 64} {d : Nat} (hx : x.toNat = 2 ^ 64 - d)
    (hle : d ≤ 2 ^ 63) : x.toInt = -(d : Int) := by
  have h2 : ¬ 2 * (2 ^ 64 - d) < 2 ^ 64 := Nat.not_lt.mpr (Nat.le_trans (by decide)
    (Nat.mul_le_mul_left 2 (Nat.le_sub_of_add_le
      (Nat.le_trans (Nat.add_le_add_left hle (2 ^ 63)) (by decide)))))
  rw [BitVec.toInt_eq_toNat_cond, hx, ite_eq_right h2,
    Int.ofNat_sub (Nat.le_trans hle (by decide)), Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.add_right_comm, Int.add_right_neg, Int.zero_add]

private theorem sval_bv_eq_coef56K {arg : BitVec 64} (harg : arg.toNat < 2 ^ 56) :
    let sval : BitVec 64 :=
      if arg.toNat < 36028797018963968 then arg else -(72057594037927936#64 - arg)
    sval.toInt = CommRing.coef56K arg.toNat ∧
    @IntCast.intCast (BitVec 64) Ring.intCast (CommRing.coef56K arg.toNat) = sval := by
  intro sval
  have his : sval.toInt = CommRing.coef56K arg.toNat := by
    unfold CommRing.coef56K; dsimp only [sval]; by_cases hlt : arg.toNat < 36028797018963968
    · rw [ite_eq_left hlt, Nat.blt_eq.mpr hlt]; dsimp only
      rw [BitVec.toInt_eq_toNat_cond,
        ite_eq_left (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left harg (by decide)) (by decide))]; rfl
    · rw [ite_eq_right hlt, Bool.eq_false_iff.mpr fun h => hlt (Nat.blt_eq.mp h)]; dsimp only
      have h72 : (72057594037927936#64 : BitVec 64).toNat = 72057594037927936 := rfl
      have hnegNat : (-(72057594037927936#64 - arg)).toNat =
          2 ^ 64 - (72057594037927936 - arg.toNat) := by
        rw [BitVec.toNat_neg, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (h72 ▸ Nat.le_of_lt harg)),
          h72, Nat.mod_eq_of_lt (Nat.sub_lt (by decide) (Nat.sub_pos_of_lt harg))]
      rw [bv64_neg_sub_toInt hnegNat (Nat.le_trans (Nat.sub_le _ _) (by decide)), Int.negSucc_eq]
      exact congrArg (fun n : Nat => -(n : Int))
        (Nat.sub_add_comm (m := 1) (Nat.le_of_lt_succ harg))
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
  have hwnrOp : wnr.op = NodeOp.bvLit.toUInt16 := cpc_u16_eq_of_bv32 (by rw [← hopEq, hopAr]; rfl)
  have hwnrAr : wnr.ar = .literal := cpc_arity_eq_of_bv32 (by rw [← harEq, hopAr]; rfl)
  have hwnrA1 : wnr.a1.toNat = 1 := by
    have h1 := congrArg BitVec.toNat ha1Eq; rw [ha1, UInt32.toNat_toBitVec] at h1; exact h1.symm
  rw [show (rawNodeRec in0 cert tid.toNat).a0.toNat = wnr.a0.toNat by
        rw [ha0Eq, UInt32.toNat_toBitVec], ← hpHdr, ← hcHdr] at ha0Lt hlimb
  have hex : extractLitLimbs? ((⟨p, c⟩ : DagView).litsForNode tid.toNat)
      wnr.a0.toNat wnr.a1.toNat = some [UInt64.ofBitVec limb] := by
    rw [hwnrA1]; unfold DagView.litsForNode extractLitLimbs?; dsimp only
    by_cases hltN : tid.toNat < p.nodes.size
    · have hltH : tid.toNat < p.header.nNodes.toNat := hnP ▸ hltN
      simp only [hltN, hltH, ↓reduceIte] at ha0Lt hlimb ⊢
      have ha0Sz : wnr.a0.toNat < p.lits.size := hliP.symm ▸ ha0Lt
      simp only [ha0Sz, ↓reduceDIte, extractLitLimbs?, Option.some.injEq, List.cons.injEq, and_true]
      rw [hlimb]; exact (prob_lit_eq_u64AtByteOff hctx.2.1 ha0Sz).2
    · have hltH : ¬ tid.toNat < p.header.nNodes.toNat := hnP ▸ hltN
      simp only [hltN, hltH, ↓reduceIte] at ha0Lt hlimb ⊢
      have ha0Sz : wnr.a0.toNat < c.litsX.size := hliC.symm ▸ ha0Lt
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
    have hlt2 : 2 * (u - 0x10000000000000) < 2 ^ 64 := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hbnd) (by decide)) (by decide)
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (h10 ▸ hge)), h10,
      ite_eq_left hlt2, Int.ofNat_sub hge]; rfl
  · have hlt : u < 0x10000000000000 := Nat.lt_of_not_ge hge
    have heq : 2 ^ 64 - 0x10000000000000 + u = 2 ^ 64 - (0x10000000000000 - u) :=
      Nat.eq_sub_of_add_eq (by
        rw [Nat.add_assoc, Nat.add_comm u, Nat.sub_add_cancel (Nat.le_of_lt hlt),
          Nat.sub_add_cancel (by decide)])
    have hsub : ((cenc >>> 1) - 0x10000000000000#64).toNat = 2 ^ 64 - (0x10000000000000 - u) := by
      rw [BitVec.toNat_sub]; change (2 ^ 64 - 0x10000000000000 + u) % 2 ^ 64 = _
      rw [heq, Nat.mod_eq_of_lt (Nat.sub_lt (by decide) (Nat.sub_pos_of_lt hlt))]
    rw [bv64_neg_sub_toInt hsub (Nat.le_trans (Nat.sub_le _ _) (by decide)),
      Int.ofNat_sub (Nat.le_of_lt hlt), Int.neg_sub]; rfl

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
    unfold rawNodeBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr, ← hnP, ← hnC]; exact htidSz
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simp only [↓reduceIte]; fperm hm
  let svalExp : BitVec 64 :=
    if arg.toNat < 36028797018963968 then arg else -(72057594037927936#64 - arg)
  dsimp only [Func.wp, cpc_crp_const_matches_body]
  refine wp_join_same (fun (sv, ()) => sv = svalExp)
    (fun _ ⟨sval, ⟨⟩⟩ hsval => ?_) (fun _ hJsval => ?_)
  · dsimp only [Blocks.get_here]
    fguard_split hp0 hpNz
    · subst hp0; simp only [BitVec.toNat_ofNat, Nat.zero_mod, ↓reduceIte] at hsort
      fcall! hAddr using hmBufs
      obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag htidRaw hmBufs
      let nr := rawNodeRec in0 cert tid.toNat
      change (bytes (rawNodeAddr in0Ptr certPtr in0 cert tid.toNat) nr.toBytes ⋆ Rnode) m at hmNode
      fsteps_straight; refine wp_ld_nr_opar hmNode (congrArg (_ + ·) rfl) ?_
      fguard_ok herr => hopAr
      fsteps_straight; refine wp_ld_nr_a1 hmNode (congrArg (_ + ·) rfl) ?_
      fguard_ok herr => ha1
      refine wp_ld_nr_a0 hmNode rfl ?_
      c0_hcall hLitBnd
      refine ⟨in0, cert, R, hdag, hm, ?_⟩; dsimp only
      fguard_ok herr => ha0LtB
      have ha0Lt : nr.a0.toNat <
          (if tid.toNat < (probHdrAt in0).toWire.nNodes.toNat then
            (probHdrAt in0).toWire.nLit.toNat else (certHdrAt cert).toWire.nLitX.toNat) := by
        by_cases hltN : tid.toNat < (probHdrAt in0).toWire.nNodes.toNat <;>
          (simp only [hltN, ↓reduceIte, UInt32.toNat_toBitVec] at ha0LtB ⊢; exact ha0LtB)
      c0_hcall hLitBase
      refine ⟨in0, cert, R, hdag, hm, ?_⟩; dsimp only
      refine wp_ld_nr_a0 hmNode rfl ?_
      fsteps_straight; c0_hcall hRd64
      by_cases hltN : tid.toNat < (probHdrAt in0).toWire.nNodes.toNat
      · simp only [hltN, ↓reduceIte] at ha0Lt ⊢
        have hbndP := (prob_lit_eq_u64AtByteOff hctx.2.1 (by rw [hliP, hpHdr]; exact ha0Lt)).1
        rw [hpHdr] at hbndP
        refine ⟨in0Ptr, in0, (probHdrAt in0).toWire.layout.litOff, bytes certPtr cert ⋆ R,
          rfl, hdag.2.1, by rw [bv32_setWidth64_toNat, Nat.add_assoc, ← Nat.mul_succ]; exact hbndP,
          (by fperm hm), ?_⟩
        rw [bv32_setWidth64_toNat]
        fguard_split hEq =>
          exact hQ 1#64 (Or.inr rfl) fun _ => crp_bv64_lit_matches hctx htid harg hsort hsval
            hopAr ha1 (by rw [ite_eq_left hltN]; exact ha0Lt) (by rw [ite_eq_left hltN]) hEq
        fsteps_straight; exact herr
      · simp only [hltN, ↓reduceIte] at ha0Lt ⊢
        have hbndC := (cert_litX_eq_u64AtByteOff hctx.2.2.1 (by rw [hliC, hcHdr]; exact ha0Lt)).1
        rw [hcHdr] at hbndC; have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
        refine ⟨certPtr, cert, (certHdrAt cert).toWire.layout.litXOff, bytes in0Ptr in0 ⋆ R,
          rfl, hdagC.2.1, by rw [bv32_setWidth64_toNat, Nat.add_assoc, ← Nat.mul_succ]; exact hbndC,
          (by fperm hm), ?_⟩
        rw [bv32_setWidth64_toNat]
        fguard_split hEq =>
          exact hQ 1#64 (Or.inr rfl) fun _ => crp_bv64_lit_matches hctx htid harg hsort hsval
            hopAr ha1 (by rw [ite_eq_right hltN]; exact ha0Lt) (by rw [ite_eq_right hltN]) hEq
        fsteps_straight; exact herr
    · have hp12 : prof.toNat = 1 ∨ prof.toNat = 2 := by
        have hne : prof.toNat ≠ 0 := fun h => hpNz (BitVec.eq_of_toNat_eq h)
        cases hp : prof.toNat with
        | zero => exact absurd hp hne
        | succ k => cases k with
          | zero => exact Or.inl rfl
          | succ m => cases m with
            | zero => exact Or.inr rfl
            | succ _ => exact absurd (Nat.le_trans (Nat.le_add_left 3 _) (hp ▸ hprof)) (by decide)
      refine wp_join_same (fun (asort, ()) => asort = if prof = 2#64 then 1#64 else 0#64)
        (fun _ ⟨arithSort, ⟨⟩⟩ hasort => ?_) (fun _ hJa => ?_)
      · dsimp only [Blocks.get_here]; fsteps_straight
        c0_hcall hLinConst
        refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
          hctx, htidSz, by
            subst hasort; by_cases hp2 : prof = 2#64 <;> simp only [hp2, ↓reduceIte] <;> decide,
          hm, fun cenc hcenc => ?_⟩
        fguard_ok herr => hoddNe
        have hodd : (cenc &&& 1#64) = 1#64 := by
          have hlt2 : (cenc &&& 1#64).toNat < 2 := by
            rw [BitVec.toNat_and]; change cenc.toNat &&& (2 ^ 1 - 1) < 2
            rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
          have hne : (cenc &&& 1#64).toNat ≠ 0 := fun h => hoddNe (BitVec.eq_of_toNat_eq h)
          exact BitVec.eq_of_toNat_eq
            (Nat.le_antisymm (Nat.le_of_lt_succ hlt2) (Nat.pos_of_ne_zero hne))
        rcases hcenc hodd with ⟨_, _, hbnd, hlin⟩; subst hasort
        fguard_split hEq =>
          exact hQ 1#64 (Or.inr rfl) fun _ =>
            crp_arith_lit_matches harg hp12 hsort hsval hbnd hlin hEq
        fsteps_straight; exact herr
      · fguard_split hp2, hpNot2 => exact hJa (1#64, ()) (by simp [hp2])
        fsteps_straight; exact hJa (0#64, ()) (by simp [hpNot2])
  · fguard_split hlt, hge => exact hJsval (arg, ()) (by dsimp [svalExp]; rw [ite_eq_left hlt])
    fsteps_straight
    exact hJsval (-(72057594037927936#64 - arg), ())
      (by dsimp [svalExp]; rw [ite_eq_right (Nat.not_lt.mpr hge)])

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
      rw [decodeRawFacts_getElem? fw stepIdx q.toNat hqLt,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqF, Option.getD_some] at hres
      by_cases hnone : fw[q.toNat]'hqF = 0xFFFFFFFF#32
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
  have hwnrOp : wnr.op = NodeOp.or.toUInt16 := cpc_u16_eq_of_bv32 (by rw [← hopEq, hop]; rfl)
  have hwnrAr : wnr.ar = .inline2 := cpc_arity_eq_of_bv32 (by rw [← harEq, har]; rfl)
  rcases hIn2 hwnrAr with ⟨hbad, _⟩ | ⟨_, ha0Lt, ha1Lt⟩
  · rw [hwnrOp] at hbad; cases hbad
  rw [show (rawNodeRec in0 cert cur.toNat).a0.toNat = wnr.a0.toNat by
        rw [ha0Eq, UInt32.toNat_toBitVec],
      show (rawNodeRec in0 cert cur.toNat).a1.toNat = wnr.a1.toNat by
        rw [ha1Eq, UInt32.toNat_toBitVec]]
  exact ⟨Nat.lt_trans ha0Lt hcur, Nat.lt_trans ha1Lt hcur,
    fun hP => .inline2Left hcur hwnr hwnrOp hwnrAr (Nat.lt_trans ha0Lt hcur) hP,
    fun hT => .inline2Right hcur hwnr hwnrOp hwnrAr hT⟩

private theorem wp_ternary2_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x : Val i32} (k cT cF : BitVec 32) {bodies : Tup Cont [[i32]] → Blocks Val Cont rs [[i32]]}
    (hbody : ∀ (J : Cont [i32]) (v : BitVec 32), v = (if x = k then cT else cF) →
      wp Γ Q X ((bodies (J, ())).get Member.here (v, ())) m) : wp Γ Q X (.group bodies fun Js =>
      .let_ ⟨OpCode.cmp .eq i32 .bool (by decide), (Arg.var x, Arg.imm k, ())⟩ fun p =>
      .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm cT, ())) (.jump Js.fst (Arg.imm cF, ()))) m := by
  refine wp_join_same (ts := [i32]) (fun (v, ()) => v = if x = k then cT else cF)
    (fun J ⟨v, ⟨⟩⟩ hv => hbody J v hv) fun _ hJ => ?_
  fguard_split hT, hF => exact hJ (cT, ()) (by simp [hT])
  fsteps_straight; exact hJ (cF, ()) (by simp [hF])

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
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    have ht := hdagC.2.2.2.2; rw [← hinv.2.2.1, ← hinv.2.2.2.1] at ht
    exact Nat.lt_trans ht (by decide)
  have htotEq : p.header.nNodes.toNat + c.header.nNodesX.toNat = (⟨p, c⟩ : DagView).nNodes := by
    dsimp [DagView.nNodes]; rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hstepLeFact : stepIdx ≤ ws.fact.length :=
    hfactLen.symm ▸ Nat.le_trans (Nat.le_of_lt hstepLt) hwp.2.2.2.2.1
  have hstepLtA : stepIdx < c.steps.size := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hstepLt
  have hsEq : c.steps[stepIdx]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := Array.length_toList.symm ▸ hstepLtA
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
  have hws := cpc_workScratch_setup hctx hwlLe hstEq; dsimp only at hws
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
  obtain ⟨Rst0, hmSt0⟩ := cpcWork_focus_state hm
  have hshEnd : stepOff + 4 * pos + 16 ≤ cert.length := by
    rw [Nat.add_assoc, show 4 * pos + 16 = 4 * (pos + 4) by rw [Nat.mul_add]]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hnextLe)) _)
      hstepBnd
  have hmSh0 := bytes_focus_stepHdr (off := stepOff + 4 * pos) hshEnd
    (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit))
    (by fperm hm : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m)
  dsimp only [Func.wp, cpc_crp_justify_item_body]; refine wp_load_state_0 hmSt0 rfl ?_
  fsteps_straight
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  fsteps_straight; refine wp_load_bytes_off 4 rfl (by decide) hmSh0 (congrArg (· + 4#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  fsteps_straight; refine wp_load_bytes_off 8 rfl (by decide) hmSh0 (congrArg (· + 8#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  fsteps_straight
  refine wp_load_state_u64 48 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_fact_off ?_
  fsteps_straight; rw [hws.2.1, hws.2.2.1, hws.2.2.2.2.1]
  refine wp_ternary2_u32 (x := isGoal) 1#32 2#32 0#32 fun _ pairBit hpb => ?_
  dsimp only [Blocks.get_here]; fsteps_straight
  refine wp_ternary2_u32 (x := isGoal) 0#32 1#32 0#32 fun _ conclBit hcb => ?_
  dsimp only [Blocks.get_here]; fsteps_straight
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
    (fun _ hJloop => by fsteps_straight; exact hJloop (0#32, ()) m ⟨Nat.zero_le _, hm⟩)
    (fun _ ⟨pIdx, ⟨⟩⟩ mAfterP ⟨hpLe, hmAfterP⟩ ihP => ?_)
  dsimp only [Blocks.get_here]; fguard => hpLt _
  · have hpLtSz : pIdx.toNat < s.prems.size := by rwa [hsPremSz, ← hnPremEq]
    fsteps_straight; c0_hcall hRd32
    have h4pNat : ((4 : Val i64) + BitVec.setWidth 64 pIdx).toNat = 4 + pIdx.toNat := by
      change (4#64 + BitVec.setWidth 64 pIdx).toNat = _
      rw [BitVec.add_comm, cpc_bv64_sw_add_c_toNat pIdx (c := 4) (by decide), Nat.add_comm]
    have h4d : 4 * (stepOff / 4) = stepOff := by
      have := Nat.div_add_mod stepOff 4; rwa [hstep4, Nat.add_zero] at this
    refine ⟨certPtr, cert, stepOff / 4 + pos, _, by rw [hstepPtr, Nat.mul_add, h4d], hcertFit, ?_,
      by fperm hmAfterP, ?_⟩
    · rw [h4pNat]; change 4 * (stepOff / 4 + pos + (4 + pIdx.toNat) + 1) ≤ cert.length
      rw [Nat.add_assoc (stepOff / 4), Nat.add_assoc (stepOff / 4), Nat.mul_add, h4d]
      refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 ?_) _) hstepBnd
      rw [← Nat.add_assoc pos, Nat.add_assoc (pos + 4)]
      exact Nat.le_trans (Nat.add_le_add_left (hsPremSz ▸ hpLtSz) _)
        (Nat.le_trans (Nat.le_add_right _ _) hnextLe)
    rw [h4pNat]
    let pid := BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + (4 + pIdx.toNat)))
    have hpidEq : UInt32.ofBitVec pid = s.prems[pIdx.toNat]'hpLtSz := by
      rw [hpremAt pIdx.toNat hpLtSz, Nat.add_assoc (stepOff / 4 + pos) 4 pIdx.toNat]
      apply UInt32.toNat_inj.mp; rw [UInt32.toNat_ofBitVec, UInt32.toNat_ofNat', BitVec.toNat_ofNat]
    rcases rawResolvePrems?_mem_of_mem hstepLeFact hresPrems
        (hpidEq ▸ Array.mem_toList_iff.mpr (Array.getElem_mem hpLtSz)) with ⟨hpidLtF, _, hftidMem⟩
    obtain ⟨RfactL, hmFactL⟩ := cpcWork_focus_fact hmAfterP
    obtain ⟨RstL, hmStL⟩ := cpcWork_focus_state hmAfterP; fsteps_straight
    refine wp_load_u32_arr _ pid.toNat hpidLtF hmFactL
      (by dsimp only [Arg.val]; exact u32_idx_addr _ pid) ?_
    have hp1Nat : (pIdx + (1 : Val i32)).toNat = pIdx.toNat + 1 :=
      cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt hpLt sh.n_prem.isLt)
    refine wp_join_group (fun _ mNext => MemInv mNext)
      (fun _ ⟨⟩ mNext hmNext => by
        dsimp only [Blocks.get_here]; fsteps_straight
        exact ihP (pIdx + (1 : Val i32), ()) mNext
          (by dsimp only; rw [hp1Nat]; exact Nat.sub_lt_sub_left hpLt (Nat.lt_succ_self _))
          ⟨hp1Nat ▸ hpLt, hmNext⟩) (fun _ hJcontP => ?_)
    fsteps_straight; refine wp_load_state_u32 108 hmStL (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_total_nodes ?_
    fguard => hftLtB _; rotate_left; · fsteps_straight; exact hJcontP () mAfterP hmAfterP
    have hftLt : (ws.fact[pid.toNat]'hpidLtF).toNat < (⟨p, c⟩ : DagView).nNodes := hstTotN ▸ hftLtB
    refine hCallLit rfl rfl hftLt hpremFlags.1 hmAfterP fun rc m1 _ hm1 hrcOk => ?_
    fguard_split hrc1 =>
      refine hQ 1#64 m1 (Or.inr rfl) hm1 fun _ => Or.inl ⟨_, hftidMem, hftLt, ?_⟩
      simpa only [Arg.val, UInt32.toNat_ofBitVec, ← hpremFlags.2] using hrcOk hrc1
    fsteps_straight; exact hJcontP () m1 hm1
  · obtain ⟨RstA, hmStA⟩ := cpcWork_focus_state hmAfterP
    refine wp_load_state_u32 108 hmStA (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_total_nodes ?_; fsteps_straight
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
        fsteps_straight; refine hJloop (sh.concl, _, ()) mAfterP
          ⟨by rw [hconclNat, ← htotEq]; exact hconclLt, fun h => by rwa [← hconclNat], hmAfterP⟩)
      (fun _ ⟨cur, budget, ⟨⟩⟩ ml ⟨hcurLt, hK, hml⟩ ihOr => ?_)
    dsimp only [Blocks.get_here]; fguard => hbudPos _; rotate_left
    · fsteps_straight; exact hret0 ml hml
    have hbud'Nat := cpc_bv64_sub1_toNat hbudPos; fsteps_straight
    refine hCallLit rfl rfl hcurLt hconclFlags.1 hml fun rc m1 hrc01 hm1 hrcOk => ?_
    fguard_split hrc1 =>
      refine hQ 1#64 m1 (Or.inr rfl) hm1 fun _ => Or.inr (hK (.here hcurLt ?_))
      dsimp only [Pconcl]; rw [← hconclFlags.2]; exact hrcOk hrc1
    c0_hcall hAddr
    have hcurRaw : cur.toNat < rawNodeBound true in0 cert := by
      unfold rawNodeBound; simp only [↓reduceIte, ← hinv.2.2.1, ← hinv.2.2.2.1]
      rw [← hinv.2.2.2.2.2.2.1, ← hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hcurLt
    let nr := rawNodeRec in0 cert cur.toNat
    have hCertOf : ∀ {mz}, MemInv mz → (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) mz :=
      fun hmz => by fperm hmz
    have hBufsOf : ∀ {mz}, MemInv mz → (cpcBufs true in0Ptr in0 certPtr cert ⋆
        (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) mz := fun hmz => by
      unfold cpcBufs; simp only [↓reduceIte]; exact hCertOf hmz
    have hFocusCur : ∀ {mx : Mem 64}, MemInv mx →
        ∃ Rx, (bytes (rawNodeAddr in0Ptr certPtr in0 cert cur.toNat) nr.toBytes ⋆ Rx) mx :=
      fun hmx => focus_rawNodeRec hdag hcurRaw (hBufsOf hmx)
    refine ⟨true, in0, cert, _, hdag, hcurRaw, hBufsOf hm1, ?_⟩
    obtain ⟨Rnode1, hmNode1⟩ := hFocusCur hm1
    refine wp_ld_nr_opar hmNode1 (congrArg (_ + ·) rfl) ?_; fsteps_straight
    refine wp_ld_nr_opar hmNode1 (congrArg (_ + ·) rfl) ?_
    fguard_ok (hret0 m1 hm1) => hopOr
    fguard_split har2 _
    · rcases or_node_inline2_props (P := Pconcl) hctx hcurLt hopOr har2 with
        ⟨ha0Lt, ha1Lt, hLeft, hRight⟩
      refine wp_ld_nr_a0 hmNode1 rfl ?_
      refine hCallLit rfl rfl ha0Lt hconclFlags.1 hm1 fun rc2 m2 _ hm2 hrc2Ok => ?_
      fguard_split hrc2 =>
        refine hQ 1#64 m2 (Or.inr rfl) hm2 fun _ => Or.inr (hK (hLeft ?_))
        dsimp only [Pconcl]; rw [← hconclFlags.2]; exact hrc2Ok hrc2
      obtain ⟨Rnode2, hmNode2⟩ := hFocusCur hm2
      refine wp_ld_nr_a1 hmNode2 (congrArg (_ + ·) rfl) ?_; fsteps_straight
      exact ihOr (nr.a1, budget - (1 : Val i64), ()) m2
        (by dsimp only; rw [hbud'Nat]; exact Nat.sub_lt hbudPos (by decide))
        ⟨ha1Lt, fun h => hK (hRight h), hm2⟩
    · fguard => har3 _; rotate_left; · fsteps_straight; exact hret0 m1 hm1
      c0_hcall hPoolBase
      refine ⟨in0, cert, CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F,
        hdag, hCertOf hm1, ?_⟩
      refine wp_loop_inv (ts := [i32]) (fun (k, ()) mk => k.toNat ≤ nr.a1.toNat ∧ MemInv mk)
        (fun (k, ()) _ => nr.a1.toNat - k.toNat)
        (fun _ hJpool => by fsteps_straight; exact hJpool (0#32, ()) m1 ⟨Nat.zero_le _, hm1⟩)
        (fun _ ⟨k, ⟨⟩⟩ mk ⟨hkLe, hmk⟩ ihK => ?_)
      dsimp only [Blocks.get_here]; obtain ⟨RnodeK, hmNodeK⟩ := hFocusCur hmk
      refine wp_ld_nr_a1 hmNodeK (congrArg (_ + ·) rfl) ?_
      fguard => hkLt _; rotate_left; · fsteps_straight; exact hret0 mk hmk
      refine wp_ld_nr_a0 hmNodeK rfl ?_; fsteps_straight
      refine wp_pool_or_rd_u32 (P := Pconcl)
        (R := CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)
        hRd32 hctx hcurLt hopOr har3 hkLt rfl (cpc_bv64_sw_add_toNat nr.a0 k)
        (hCertOf hmk) fun lk hlkLt hPoolDisj => ?_
      refine hCallLit rfl rfl hlkLt hconclFlags.1 hmk fun rc3 m3 _ hm3 hrc3Ok => ?_
      fguard_split hrc3 =>
        refine hQ 1#64 m3 (Or.inr rfl) hm3 fun _ => Or.inr (hK (hPoolDisj ?_))
        dsimp only [Pconcl]; rw [← hconclFlags.2]; exact hrc3Ok hrc3
      fsteps_straight
      have hk1Nat : (k + (1 : Val i32)).toNat = k.toNat + 1 :=
        cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt hkLt nr.a1.isLt)
      exact ihK (k + (1 : Val i32), ()) m3
        (by dsimp only; rw [hk1Nat]; exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _))
        ⟨hk1Nat ▸ hkLt, hm3⟩

#assert_std3 cpc_crp_justify_item_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
