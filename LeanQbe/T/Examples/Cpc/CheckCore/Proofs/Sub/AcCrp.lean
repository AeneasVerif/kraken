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
      rcases hop with rfl | rfl <;> simp [acOpSortOkB, UInt32.toNat, hflGeF, NodeOp.toUInt16]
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
      simp [acOpSortOkB, UInt32.toNat, hflGeF, hfl2, NodeOp.toUInt16]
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
          simp [acOpSortOkB, UInt32.toNat, hflGeF, hfl2, NodeOp.toUInt16]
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
          simp [acOpSortOkB, UInt32.toNat, hflGeF, hfl2, hmr, NodeOp.toUInt16]
      · exact herr
    refine wp_ac_or2 0x43 0x44 (fun _ hop => ?_) ?_
    · dsimp only [Blocks.get_here]; c0_hfast_nobound
      · refine hQ 1#64 (Or.inr rfl) fun _ =>
          ⟨Or.inr (Or.inr (Or.inr (by bv_omega))), fun σ hσ => ?_⟩
        rcases sort_eq_bv_of_tag3 (by bv_omega) hσ with ⟨w, rfl⟩
        rcases hop with rfl | rfl <;> simp [acOpSortOkB, UInt32.toNat, hflGeF, NodeOp.toUInt16]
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
          simp [acOpSortOkB, UInt32.toNat, hflGeF, hfl2, NodeOp.toUInt16]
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

private theorem crp_pushInt_word_props {arg : BitVec 64} (harg : arg.toNat < 2 ^ 56) :
    ((arg <<< 8) ||| 1#64).toNat = arg.toNat * 256 + 1 ∧
    Nat.land ((arg <<< 8) ||| 1#64).toNat 255 = 1 ∧
    Nat.shiftRight ((arg <<< 8) ||| 1#64).toNat 8 = arg.toNat := by
  have hsh : (arg <<< 8).toNat = arg.toNat * 256 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hand : ((arg <<< 8) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j _; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hj : j = 0
    · subst hj; rw [BitVec.getLsbD_shiftLeft]; simp
    · have hf : (1#64 : BitVec 64).getLsbD j = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (show (1 : Nat) < 2 ^ 1 by decide)
            (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hf, Bool.and_false]
  have hor : (arg <<< 8) ||| 1#64 = (arg <<< 8) + 1#64 :=
    (BitVec.add_eq_or_of_and_eq_zero _ _ hand).symm
  have htot : ((arg <<< 8) ||| 1#64).toNat = arg.toNat * 256 + 1 := by
    rw [hor, BitVec.toNat_add, hsh, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨htot, ?_, ?_⟩
  · rw [htot]; change (arg.toNat * 256 + 1) &&& (2 ^ 8 - 1) = 1
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [htot]; change (arg.toNat * 256 + 1) >>> 8 = arg.toNat
    rw [Nat.shiftRight_eq_div_pow]; omega

private theorem denoteExprK_pushInt_single {α : Type} [Ring α]
    (ctx : CommRing.Context α) {arg : BitVec 64} (harg : arg.toNat < 2 ^ 56) (extra : Nat) :
    let w := (arg <<< 8) ||| 1#64
    CommRing.denoteExprK ctx 1 (CommRing.wordStream [w] + 2 ^ 64 * extra) =
      @IntCast.intCast α Ring.intCast (CommRing.coef56K arg.toNat) := by
  intro w
  rcases crp_pushInt_word_props harg with ⟨htot, hland, hshr⟩
  have hwLt : w.toNat < 2 ^ 64 := w.isLt
  have hstream : CommRing.wordStream [w] = w.toNat := by
    simp [CommRing.wordStream, streamOf]
  have hlow : low64 (CommRing.wordStream [w] + 2 ^ 64 * extra) = w.toNat := by
    rw [hstream, low64_eq_mod, Nat.mul_comm (2 ^ 64), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hwLt]
  unfold CommRing.denoteExprK CommRing.rpnLoopK
  change List.rec (motive := fun _ => α) (OfNat.ofNat 0) (fun x _ _ => x)
    (CommRing.rpnStepK ctx (low64 (CommRing.wordStream [w] + 2 ^ 64 * extra)) []) = _
  rw [hlow]; unfold CommRing.rpnStepK; dsimp only; rw [hland, hshr]
  change CommRing.denoteInt56K (α := α) arg.toNat = _
  exact CommRing.denoteInt56K_eq_intCast arg.toNat (by omega)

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

private theorem nodeRec?_some_of_lt {p : Prob} {c : Cert} {nid : Nat}
    (_hp : p.nodes.size = p.header.nNodes.toNat) (_hc : c.nodesX.size = c.header.nNodesX.toNat)
    (h : nid < (⟨p, c⟩ : DagView).nNodes) :
    ∃ nr : NodeRec, (⟨p, c⟩ : DagView).nodeRec? nid = some nr := by
  dsimp only [DagView.nNodes] at h; unfold DagView.nodeRec?
  dsimp only; by_cases hlt : nid < p.nodes.size
  · exact ⟨p.nodes[nid], by simp [hlt]⟩
  · have hltX : nid - p.nodes.size < c.nodesX.size := by omega
    exact ⟨c.nodesX[nid - p.nodes.size], by simp [hlt, hltX]⟩

private theorem u16_eq_of_bv32 {u v : UInt16}
    (h : BitVec.ofNat 32 u.toNat = BitVec.ofNat 32 v.toNat) : u = v := by
  have hu : u.toNat < 2 ^ 16 := u.toBitVec.isLt; have hv : v.toNat < 2 ^ 16 := v.toBitVec.isLt
  apply UInt16.toNat_inj.mp; have h2 := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hu (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide))] at h2
private theorem ar_eq_of_bv32 {ar want : ArityCode}
    (h : BitVec.ofNat 32 ar.toUInt16.toNat = BitVec.ofNat 32 want.toUInt16.toNat) : ar = want := by
  have h2 := congrArg BitVec.toNat h
  cases hca : ar <;> cases hcw : want <;> simp [hca, hcw, ArityCode.toUInt16] at h2 ⊢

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

/-! ## 3. Shared `auxRd32`/`auxRd64` Word-Slice, Scratch-Stack, & DAG Operator Typing Helpers -/

private theorem auxRd32_toBytes4 (w : BitVec 32) :
    auxRd32 (Int.toBytes 4 w.toInt) 0 = BitVec.setWidth 64 w := by
  apply BitVec.eq_of_toNat_eq
  rw [show (0 : Nat) = 4 * 0 from rfl, auxRd32_eq_u32AtBytes, BitVec.toNat_setWidth,
    ← toNat_ofInt32_ofBytes_take4_zero_eq, List.take_of_length_le (by simp [Int.toBytes_length]),
    ofBytes_toBytes, show 8 * 4 = 32 from rfl]
  have hw := w.isLt
  have htake : w.toInt.take 32 = (w.toNat : Int) := by
    simp only [Int.take, BitVec.toInt_eq_msb_cond]; cases w.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Int.emod_eq_of_lt (by omega) (by omega)
    · simp only [↓reduceIte]
      change ((w.toNat : Int) - 4294967296) % 4294967296 = _
      rw [Int.sub_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [htake, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    Nat.mod_eq_of_lt (Nat.lt_trans hw (by decide))]

private theorem auxRd64_toBytes8 (w : BitVec 64) : auxRd64 (Int.toBytes 8 w.toInt) 0 = w := by
  have h8 : Int.toBytes 8 w.toInt =
      Int.toBytes 4 w.toInt ++ Int.toBytes 4 (w.toInt / 4294967296) := by
    dsimp only [Int.toBytes, List.cons_append, List.nil_append]
    rw [show w.toInt / 256 / 256 / 256 / 256 = w.toInt / 4294967296 by omega]
  have hw := w.isLt
  have hlo : (Int.toBytes 8 w.toInt).take 4 = Int.toBytes 4 (BitVec.setWidth 32 w).toInt := by
    rw [h8, List.take_left' (Int.toBytes_length 4 w.toInt), ← Int.toBytes_emod 4,
      ← Int.toBytes_emod 4 ((BitVec.setWidth 32 w).toInt)]; congr 1
    simp only [Int.take, BitVec.toInt_eq_msb_cond, BitVec.toNat_setWidth]
    cases (BitVec.setWidth 32 w).msb <;> cases w.msb <;>
      (simp only [Bool.false_eq_true, ↓reduceIte];
       rw [show (2 : Int) ^ (8 * 4) = 4294967296 from rfl];
       (try rw [show (↑(2 ^ 64 : Nat) : Int) = 18446744073709551616 from rfl]);
       (try rw [show (↑(2 ^ 32 : Nat) : Int) = 4294967296 from rfl]); omega)
  have hhi : ((Int.toBytes 8 w.toInt).drop 4).take 4 =
      Int.toBytes 4 (BitVec.setWidth 32 (w >>> 32)).toInt := by
    rw [show (Int.toBytes 8 w.toInt).drop 4 = Int.toBytes 4 (w.toInt / 4294967296) by
          rw [h8, List.drop_left' (Int.toBytes_length 4 w.toInt)],
      List.take_of_length_le (by simp [Int.toBytes_length]), ← Int.toBytes_emod 4,
      ← Int.toBytes_emod 4 ((BitVec.setWidth 32 (w >>> 32)).toInt)]; congr 1
    have hsw : (BitVec.setWidth 32 (w >>> 32)).toNat = w.toNat / 4294967296 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega)]
    simp only [Int.take, BitVec.toInt_eq_msb_cond, hsw]
    cases (BitVec.setWidth 32 (w >>> 32)).msb <;> cases w.msb <;>
      (simp only [Bool.false_eq_true, ↓reduceIte];
       rw [show (2 : Int) ^ (8 * 4) = 4294967296 from rfl];
       (try rw [show (↑(2 ^ 64 : Nat) : Int) = 18446744073709551616 from rfl]);
       (try rw [show (↑(2 ^ 32 : Nat) : Int) = 4294967296 from rfl]); omega)
  unfold auxRd64
  rw [← auxRd32_take (bs := Int.toBytes 8 w.toInt) (off := 0) (n := 4) (by decide), hlo,
    auxRd32_toBytes4, show 0 + 4 = 4 + 0 from rfl, ← auxRd32_drop,
    ← auxRd32_take (bs := (Int.toBytes 8 w.toInt).drop 4) (off := 0) (n := 4) (by decide),
    hhi, auxRd32_toBytes4]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
      show 32 + (i - 32) = i by omega]
private theorem auxRd64_bytesOf_i64_at : ∀ (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length),
      auxRd64 (bytesOf (t := i64) ws) (8 * i) = ws[i]'hi
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | w :: rest, 0, _ => by
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest) 0 = w
    have htk : ((Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest).take 8) =
        Int.toBytes 8 w.toInt := List.take_left' (Int.toBytes_length 8 w.toInt)
    rw [← auxRd64_take (n := 8) (by omega), htk]; exact auxRd64_toBytes8 w
  | w :: rest, i + 1, hi => by
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest) (8 * (i + 1)) = _
    rw [show 8 * (i + 1) = 8 + 8 * i by omega, ← auxRd64_drop,
      List.drop_left' (Int.toBytes_length 8 w.toInt)]
    exact auxRd64_bytesOf_i64_at rest i (Nat.lt_of_succ_lt_succ hi)

private theorem auxRd64_slice_i64 {cert : List UInt8} {off : Nat} {ws : List (BitVec 64)}
    (_hbnd : off + 8 * ws.length ≤ cert.length)
    (hbs : bytesOf (t := i64) ws = (cert.drop off).take (8 * ws.length))
    {i : Nat} (hi : i < ws.length) : auxRd64 cert (off + 8 * i) = ws[i]'hi := by
  rw [← auxRd64_drop, ← auxRd64_take (n := 8 * ws.length) (by omega), ← hbs]
  exact auxRd64_bytesOf_i64_at ws i hi

private theorem validateNodeTableMode?_item_loc (mode : WfMode)
    (pool : Array UInt32) (lits : Array UInt64)
    (sorts : Array SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec) :
    ∀ (rs : List NodeRec) (acc out : Array ValidNodeInfo),
      validateNodeTableMode? mode pool lits sorts syms symRecs rs acc = some out →
      ArrayPrefix acc out ∧ out.size = acc.size + rs.length ∧ ∀ k (hk : k < rs.length),
        ∃ pref info, pref.size = acc.size + k ∧ ArrayPrefix pref out ∧
          out[acc.size + k]? = some info ∧
          validateNodeRecMode? mode pool lits sorts syms symRecs pref (rs[k]'hk) = some info
  | [], acc, out, h => by
    cases mode <;> simp only [validateNodeTableMode?, validateNodeTable?, Option.some.injEq] at h
    all_goals
      subst h
      exact ⟨⟨Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩, by simp,
        fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | r :: rs, acc, out, h => by
    have hstep :
        (match validateNodeRecMode? mode pool lits sorts syms symRecs acc r with
         | none => none
         | some info =>
           validateNodeTableMode? mode pool lits sorts syms symRecs rs (acc.push info)) =
        some out := by
      cases mode
      · simp only [validateNodeTableMode?, validateNodeTable?, validateNodeRecMode?] at h ⊢
        exact h
      · exact h
    cases hr : validateNodeRecMode? mode pool lits sorts syms symRecs acc r with
    | none => simp [hr] at hstep
    | some info =>
      simp only [hr] at hstep
      rcases validateNodeTableMode?_item_loc mode pool lits sorts syms symRecs rs
        (acc.push info) out hstep with ⟨hp1, hsz1, hitems⟩
      have hp0 : ArrayPrefix acc (acc.push info) :=
        ⟨by rw [Array.size_push]; omega, fun i hi => by
          have hi' : i < (acc.push info).size := by rw [Array.size_push]; omega
          rw [Array.getElem?_eq_getElem hi', Array.getElem_push_lt hi]⟩
      have hpfx := arrayPrefix_trans hp0 hp1
      refine ⟨hpfx, by rw [hsz1, Array.size_push, List.length_cons]; omega, fun k hk => ?_⟩
      cases k with
      | zero =>
        have hget : out[acc.size]? = some info := by
          have h1 := hp1.2 acc.size (by rw [Array.size_push]; omega)
          rwa [Array.getElem_push_eq] at h1
        exact ⟨acc, info, by omega, hpfx, by simpa using hget, hr⟩
      | succ k' =>
        rcases hitems k' (Nat.lt_of_succ_lt_succ hk) with ⟨pref, info', hpsz, hppfx, hget', hres'⟩
        rw [Array.size_push] at hpsz hget'
        exact ⟨pref, info', by omega, hppfx,
          by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hget', hres'⟩

private abbrev NodeOpTypingProps (d : DagView) (nid : Nat) (nr : NodeRec) (guardT : Bool) : Prop :=
  (nr.ar = .inline1 → ∃ op, NodeOp.ofUInt16? nr.op = some op ∧
    ∃ pref, pref.size = nid ∧ (∀ j (hj : j < pref.size), (pref[j]'hj).sort = d.nodeSortExt j) ∧
      checkOpTypingB pref op [nr.a0.toNat] (d.nodeSortExt nid) = true) ∧
  (nr.ar = .inline2 → (guardT = false ∨ nr.op ≠ NodeOp.dtTester.toUInt16) →
    ∃ op, NodeOp.ofUInt16? nr.op = some op ∧
      ∃ pref, pref.size = nid ∧ (∀ j (hj : j < pref.size), (pref[j]'hj).sort = d.nodeSortExt j) ∧
        checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (d.nodeSortExt nid) = true) ∧
  (nr.ar = .pooled → nr.op ≠ NodeOp.forallOp.toUInt16 → nr.op ≠ NodeOp.existsOp.toUInt16 →
    nr.op ≠ NodeOp.lambdaOp.toUInt16 → 3 ≤ nr.a1.toNat)

private theorem node_opTyping_of_rawDagCtx {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) : NodeOpTypingProps ⟨p, c⟩ nid nr true := by
  have hinv := rawDagCtx_inv hctx
  have hallSz := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnodeSort : ∀ j (hj : j < allNodes.size),
      allNodes[j].sort = (⟨p, c⟩ : DagView).nodeSortExt j := fun j hj =>
    (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj).2.1
  have hvt := hctx.2.2.2.1
  have htables : ∃ pSorts pSyms pNodes,
      validateNodeTableMode? wfMode p.pool p.lits pSorts pSyms p.syms p.nodes.toList #[] =
        some pNodes ∧
      validateNodeTableMode? wfMode c.poolX c.litsX allSorts allSyms (p.syms ++ c.symsX)
        c.nodesX.toList pNodes = some allNodes := by
    cases wfMode with
    | qfBasic =>
      rcases (⟨p, c⟩ : DagView).validateTables?_inv hvt with
        ⟨_, pSorts, pSyms, pNodes, hvp, _, _, hnC', _⟩
      rcases validateProbTables?_inv hvp with ⟨_, _, _, _, _, _, _, _, hnP', _⟩
      exact ⟨pSorts, pSyms, pNodes, by simpa [validateNodeTableMode?] using hnP',
        by simpa [validateNodeTableMode?] using hnC'⟩
    | fullDtQuant =>
      unfold validateDagTablesMode? at hvt; by_cases hcWfB : c.wellFramedB = true
      · simp only [hcWfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind]
          at hvt
        rcases Option.bind_eq_some_iff.mp hvt with ⟨⟨pSorts, pSyms, pNodes⟩, hvp, h1⟩
        rcases Option.bind_eq_some_iff.mp h1 with ⟨_, _, h2⟩
        rcases Option.bind_eq_some_iff.mp h2 with ⟨_, _, h3⟩
        rcases Option.bind_eq_some_iff.mp h3 with ⟨_, hnC', h4⟩
        rcases (Option.some.injEq _ _ ▸ h4 : (_, _, _) = (_, _, _)) with ⟨rfl, rfl, rfl⟩
        unfold validateProbTablesMode? at hvp; by_cases hpWfB : p.wellFramedB = true
        · simp only [hpWfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind]
            at hvp
          rcases Option.bind_eq_some_iff.mp hvp with ⟨pS, _, hp1⟩
          rcases Option.bind_eq_some_iff.mp hp1 with ⟨pSy, _, hp2⟩
          by_cases hdtB : dtDeclsWfWithTablesB pS pSy p.dt = true
          · simp only [hdtB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp2
            rcases Option.bind_eq_some_iff.mp hp2 with ⟨pN, hnP', hp3⟩
            by_cases hab : (allBoolNodeIdsB pN p.asserts.toList &&
                allBoolNodeIdsB pN p.lemmas.toList) = true
            · simp only [hab, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp3
              rcases hp3 with ⟨rfl, rfl, rfl⟩; exact ⟨pS, pSy, pN, hnP', hnC'⟩
            · simp [hab] at hp3
          · simp [hdtB] at hp2
        · simp [hpWfB] at hvp
      · simp [hcWfB] at hvt
  rcases htables with ⟨pSorts, pSyms, pNodes, hnP', hnC'⟩
  rcases validateNodeTableMode?_item_loc wfMode p.pool p.lits pSorts pSyms p.syms
    p.nodes.toList #[] pNodes hnP' with ⟨_, hpSz, hpItems⟩
  rcases validateNodeTableMode?_item_loc wfMode c.poolX c.litsX allSorts allSyms
    (p.syms ++ c.symsX) c.nodesX.toList pNodes allNodes hnC' with ⟨hpfxPN, _, hcItems⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList] at hpSz
  have hexRec : ∃ pool lits sorts syms symRecs pref info,
      pref.size = nid ∧ ArrayPrefix pref allNodes ∧ allNodes[nid]? = some info ∧
      validateNodeRecMode? wfMode pool lits sorts syms symRecs pref nr = some info := by
    by_cases hlt : nid < p.nodes.size
    · rcases hpItems nid (by simpa using hlt) with ⟨pref, info, hpsz, hppfx, hgetP, hvn⟩
      simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hpsz hgetP hvn
      simp only [DagView.nodeRec?, hlt, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
      have h2 : pNodes[nid]'(by omega) = info :=
        Option.some.inj ((Array.getElem?_eq_getElem (by omega)).symm.trans hgetP)
      exact ⟨p.pool, p.lits, pSorts, pSyms, p.syms, pref, info, hpsz,
        arrayPrefix_trans hppfx hpfxPN, (hpfxPN.2 nid (by omega)).trans (congrArg some h2), hvn⟩
    · have hltX : nid - p.nodes.size < c.nodesX.size := by
        dsimp only [DagView.nNodes] at hnid; omega
      rcases hcItems (nid - p.nodes.size) (by simpa using hltX) with
        ⟨pref, info, hpsz, hppfx, hgetAll, hvn⟩
      rw [hpSz, show p.nodes.size + (nid - p.nodes.size) = nid by omega] at hpsz hgetAll
      rw [Array.getElem_toList] at hvn
      simp only [DagView.nodeRec?, hlt, hltX, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
      exact ⟨c.poolX, c.litsX, allSorts, allSyms, p.syms ++ c.symsX, pref, info,
        hpsz, hppfx, hgetAll, hvn⟩
  rcases hexRec with ⟨pool, lits, sorts, syms, symRecs, pref, info, hpsz, hppfx, hgetAll, hvn⟩
  have hnidAll : nid < allNodes.size := by omega
  have hinfoSort : info.sort = (⟨p, c⟩ : DagView).nodeSortExt nid := by
    rw [← Option.some.inj ((Array.getElem?_eq_getElem hnidAll).symm.trans hgetAll),
      hnodeSort nid hnidAll]
  have hprefSort : ∀ j (hj : j < pref.size), (pref[j]'hj).sort = (⟨p, c⟩ : DagView).nodeSortExt j :=
    fun j hj => by
      have hjAll := Nat.lt_of_lt_of_le hj hppfx.1
      have h1 := hppfx.2 j hj; rw [Array.getElem?_eq_getElem hjAll] at h1
      rw [← Option.some.inj h1, hnodeSort j hjAll]
  have hfromBase : validateNodeRec? pool lits sorts syms pref nr = some info →
      NodeOpTypingProps ⟨p, c⟩ nid nr false := by
    intro hv0; unfold validateNodeRec? at hv0
    by_cases hs : nr.sortId.toNat < sorts.size
    · simp only [hs, ↓reduceDIte, Bind.bind, Option.bind] at hv0
      cases hop : NodeOp.ofUInt16? nr.op with
      | none => simp [hop] at hv0
      | some op =>
        have hopCode : op.toUInt16 = nr.op := by
          unfold NodeOp.ofUInt16? at hop
          split at hop <;> first | contradiction |
            (rename_i heq; cases Option.some.inj hop; rw [heq]; rfl)
        simp only [hop] at hv0; refine ⟨fun har => ?_, fun har _ => ?_, fun har hnf hne hnl => ?_⟩
        · simp only [har] at hv0; split at hv0 <;> first | contradiction |
            (split at hv0 <;> first | contradiction |
              (rename_i hchk; cases Option.some.inj hv0; rw [← hinfoSort]
               exact ⟨op, hop, pref, hpsz, hprefSort, hchk⟩))
        · simp only [har] at hv0; split at hv0 <;> first | contradiction |
            (split at hv0 <;> first | contradiction |
              (rename_i hchk; cases Option.some.inj hv0; rw [← hinfoSort]
               exact ⟨op, hop, pref, hpsz, hprefSort, hchk⟩))
        · simp only [har] at hv0
          have hnb : isBinderNodeOp op = false := by
            cases hopC : op <;> simp only [isBinderNodeOp] <;>
              (try (exfalso; apply hnf; rw [← hopCode, hopC])) <;>
              (try (exfalso; apply hne; rw [← hopCode, hopC])) <;>
              (try (exfalso; apply hnl; rw [← hopCode, hopC]))
          let cntOk := if isBinderNodeOp op = true then nr.a1.toNat ≥ 2 else nr.a1.toNat ≥ 3
          change (if (isNonOpNodeTag op || !decide cntOk ||
              decide (nr.a0.toNat + nr.a1.toNat > pool.size)) = true then none else _) =
            some info at hv0
          cases hbad : (isNonOpNodeTag op || !decide cntOk ||
              decide (nr.a0.toNat + nr.a1.toNat > pool.size))
          · have hbad' : ¬ (isNonOpNodeTag op || !decide cntOk ||
                decide (nr.a0.toNat + nr.a1.toNat > pool.size)) = true := by simp [hbad]
            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, _root_.not_or]
              at hbad'
            have hcnt : cntOk := by
              cases hd : decide cntOk
              · exfalso; exact hbad'.1.2 hd
              · exact of_decide_eq_true hd
            dsimp only [cntOk] at hcnt; simpa [hnb] using hcnt
          · simp [hbad] at hv0
    · simp [hs] at hv0
  cases wfMode with
  | qfBasic =>
    have hb := hfromBase hvn
    exact ⟨hb.1, fun har _ => hb.2.1 har (Or.inl rfl), hb.2.2⟩
  | fullDtQuant =>
    unfold validateNodeRecMode? at hvn; by_cases hs : nr.sortId.toNat < sorts.size
    · simp only [hs, ↓reduceDIte, Bind.bind, Option.bind] at hvn
      cases hop : NodeOp.ofUInt16? nr.op with
      | none => simp [hop] at hvn
      | some op =>
        have hopCode : op.toUInt16 = nr.op := by
          unfold NodeOp.ofUInt16? at hop
          split at hop <;> first | contradiction |
            (rename_i heq; cases Option.some.inj hop; rw [heq]; rfl)
        refine ⟨fun har => (hfromBase (by simpa only [hop, har] using hvn)).1 har,
          fun har hnotT => ?_, fun har hnf hne hnl => ?_⟩
        · have hnotT' := hnotT.resolve_left Bool.noConfusion
          have hdtF : (op == .dtTester) = false := by
            cases hopC : op <;> first | rfl | (exfalso; exact hnotT' (by rw [← hopCode, hopC]))
          exact (hfromBase (by simpa only [hop, har, hdtF, Bool.false_eq_true, ↓reduceIte]
            using hvn)).2.1 har (Or.inl rfl)
        · by_cases hdtU : (op == .dtUpdater) = true
          · simp only [hop, har, hdtU, ↓reduceIte] at hvn
            cases hbad : (nr.a1.toNat != 3 || decide (nr.a0.toNat + 3 > pool.size))
            · have hbad' : ¬ (nr.a1.toNat != 3 || decide (nr.a0.toNat + 3 > pool.size)) = true :=
                by simp [hbad]
              simp only [Bool.or_eq_true, bne_iff_ne, _root_.not_or, Classical.not_not] at hbad'
              omega
            · simp [hbad] at hvn
          · have hdtUF := Bool.eq_false_iff.mpr hdtU
            exact (hfromBase (by simpa only [hop, har, hdtUF, Bool.false_eq_true, ↓reduceIte]
              using hvn)).2.2 har hnf hne hnl
    · simp [hs] at hvn

private theorem cpcWork_state_sep {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {rem : Nat}
    {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl rem ws ⋆ F) m) :
    ∃ R : Mem 64 → Prop, (bytes workPtr ws.state.toBytes ⋆ R) m := by
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema at hm
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL] at hm
  rw [sep_emp] at hm; exact ⟨_, by framecalc using hm⟩

private theorem cpcWork_fact_sep {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {rem : Nat}
    {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl rem ws ⋆ F) m) :
    ∃ R : Mem 64 → Prop,
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ R) m := by
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema at hm
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL] at hm
  rw [sep_emp] at hm; exact ⟨_, by framecalc using hm⟩

private theorem cpcWork_carve_scratch_u32 {workPtr : BitVec 64} {workLen nProbNodes : Nat}
    {ch : CertHeader} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hn : nProbNodes + ch.nNodesX.toNat < 2 ^ 32) (hfit : workPtr.toNat + workLen < 2 ^ 64)
    (hlen : (computeWorkLayout nProbNodes ch).totalBytes ≤ workLen)
    (hm : (CpcWork.At workPtr (computeWorkLayout nProbNodes ch)
      (workLen - (computeWorkLayout nProbNodes ch).scratchOff) ws ⋆ F) m) :
    let wl := computeWorkLayout nProbNodes ch; let rem := workLen - wl.scratchOff
    let cap := rem / 4; let stkBase := workPtr + BitVec.ofNat 64 wl.scratchOff
    ∃ (stkWs : List (BitVec 32)) (Rrest : Mem 64 → Prop), stkWs.length = cap ∧
      (array (t := i32) stkBase stkWs ⋆ bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ F) m ∧
      ∀ (stkWs' : List (BitVec 32)) (m' : Mem 64), stkWs'.length = cap →
        (array (t := i32) stkBase stkWs' ⋆ bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ F) m' →
        (CpcWork.At workPtr wl rem ws ⋆ F) m' := by
  have hwp := workLayout_props nProbNodes ch hn; dsimp only at hwp ⊢
  generalize hwl : computeWorkLayout nProbNodes ch = wl at hlen hm hwp
  have hscrLeTot := hwp.2.2.2.2.2.2.2.2.2.2.2.1
  let rem := workLen - wl.scratchOff; let cap := rem / 4
  let stkBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  have hstkFit : stkBase.toNat + rem < 2 ^ 64 := by
    change (workPtr.toNat + (BitVec.ofNat 64 wl.scratchOff).toNat) % 2 ^ 64 + rem < 2 ^ 64
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema at hm
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL] at hm
  rw [sep_emp] at hm
  let Rmid := array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark
  have hmScr : (region stkBase rem ⋆ (bytes workPtr ws.state.toBytes ⋆ Rmid ⋆ F)) m := by
    dsimp only [stkBase, rem, Rmid]; framecalc using hm
  obtain ⟨stkWs, hstkLen, hmCarved⟩ :=
    region_carve_array32_frame (cnt := cap) (by dsimp [cap]; omega) (by omega) hmScr
  let Rtail := region (stkBase + BitVec.ofNat 64 (4 * cap)) (rem - 4 * cap)
  refine ⟨stkWs, Rtail ⋆ Rmid, hstkLen, by dsimp only [Rtail]; framecalc using hmCarved,
    fun stkWs' m' hlen' hm' => ?_⟩
  have hmA : (array (t := i32) stkBase stkWs' ⋆
      (Rtail ⋆ bytes workPtr ws.state.toBytes ⋆ Rmid ⋆ F)) m' := by framecalc using hm'
  have hmR1 : (region stkBase (4 * cap) ⋆
      (Rtail ⋆ bytes workPtr ws.state.toBytes ⋆ Rmid ⋆ F)) m' := sep_mono
    (fun _ h => array_i32_to_region_len hlen' (by dsimp [cap] at *; omega) h) hmA
  have hmR2 : ((region stkBase (4 * cap) ⋆ Rtail) ⋆
      (bytes workPtr ws.state.toBytes ⋆ Rmid ⋆ F)) m' := by framecalc using hmR1
  dsimp only [Rtail] at hmR2
  rw [region_merge_of_sum rfl (by dsimp [cap]; omega : 4 * cap + (rem - 4 * cap) = rem)
    (by omega)] at hmR2
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL]
  rw [sep_emp]; dsimp only [stkBase, rem, Rmid] at hmR2; framecalc using hmR2
private theorem unpack_packed_pair64 (c0 c1 : UInt32) :
    let ab : BitVec 64 := BitVec.setWidth 64 c0.toBitVec ||| (BitVec.setWidth 64 c1.toBitVec <<< 32)
    BitVec.setWidth 32 ab = c0.toBitVec ∧ BitVec.setWidth 32 (ab >>> 32) = c1.toBitVec ∧
    (c0.toNat < noneId.toNat → ab ≠ 0xFFFFFFFFFFFFFFFF#64) := by
  intro ab
  have hlo : BitVec.setWidth 32 ab = c0.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp [ab]
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show i < 64 by omega]; simp [hi]
  have hhi : BitVec.setWidth 32 (ab >>> 32) = c1.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp [ab]
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    simp [show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega, hi, show i < 64 by omega,
      show 32 + i - 32 = i by omega]
  refine ⟨hlo, hhi, fun hlt hbad => ?_⟩
  have h2 := congrArg BitVec.toNat (hlo ▸ congrArg (BitVec.setWidth 32) hbad)
  rw [UInt32.toNat_toBitVec] at h2; change c0.toNat = 4294967295 at h2
  dsimp [noneId] at hlt; omega

/-! ## 4. `cpc_crp_match_rpn` Pure Algebra & WP Soundness -/

private noncomputable def crpEvalList {α : Type} [Ring α]
    (ctx : CommRing.Context α) : List (BitVec 64) → List α → List α
  | [], stk => stk
  | w :: rest, stk => crpEvalList ctx rest (CommRing.rpnStepK ctx w.toNat stk)

private theorem rpnLoopK_eq_crpEvalList {α : Type} [Ring α] (ctx : CommRing.Context α) :
    ∀ (ws : List (BitVec 64)) (extra : Nat) (stk : List α), CommRing.rpnLoopK ctx ws.length
        (CommRing.wordStream ws + 2 ^ (64 * ws.length) * extra) stk = crpEvalList ctx ws stk
  | [], _, stk => rfl
  | w :: rest, extra, stk => by
    have hhead : CommRing.wordStream (w :: rest) + 2 ^ (64 * (w :: rest).length) * extra =
        w.toNat + 2 ^ 64 * (CommRing.wordStream rest + 2 ^ (64 * rest.length) * extra) := by
      simp only [CommRing.wordStream, streamOf, List.length_cons]
      rw [show 64 * (rest.length + 1) = 64 + 64 * rest.length by omega, Nat.pow_add,
        Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    have hwLt := w.isLt
    have hlow : low64 (w.toNat + 2 ^ 64 *
        (CommRing.wordStream rest + 2 ^ (64 * rest.length) * extra)) = w.toNat := by
      rw [low64_eq_mod, Nat.mul_comm (2 ^ 64), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwLt]
    have hnext : next64 (w.toNat + 2 ^ 64 *
        (CommRing.wordStream rest + 2 ^ (64 * rest.length) * extra)) =
        CommRing.wordStream rest + 2 ^ (64 * rest.length) * extra := by
      rw [next64_eq_div, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hwLt, Nat.zero_add]
    change CommRing.rpnLoopK ctx rest.length (next64 _) (CommRing.rpnStepK ctx (low64 _) stk) = _
    rw [hhead, hlow, hnext]
    exact rpnLoopK_eq_crpEvalList ctx rest extra (CommRing.rpnStepK ctx w.toNat stk)

private theorem denoteExprK_of_crpEvalList {α : Type} [Ring α]
    (ctx : CommRing.Context α) (ws : List (BitVec 64)) (extra : Nat) (goalVal : α)
    (heval : crpEvalList ctx ws [] = [goalVal]) : CommRing.denoteExprK ctx ws.length
      (CommRing.wordStream ws + 2 ^ (64 * ws.length) * extra) = goalVal := by
  unfold CommRing.denoteExprK; rw [rpnLoopK_eq_crpEvalList ctx ws extra [], heval]

private def crpOpAdd (prof : Nat) : BitVec 32 :=
  if prof = 0 then 0x49#32 else if prof = 1 then 0x22#32 else 0x35#32
private def crpOpSub (prof : Nat) : BitVec 32 :=
  if prof = 0 then 0x4A#32 else if prof = 1 then 0x23#32 else 0x36#32
private def crpOpNeg (prof : Nat) : BitVec 32 :=
  if prof = 0 then 0x41#32 else if prof = 1 then 0x20#32 else 0x33#32
private def crpOpMul (prof : Nat) : BitVec 32 :=
  if prof = 0 then 0x4B#32 else if prof = 1 then 0x24#32 else 0x37#32

private theorem stackVals_pop {α : Type} (f : BitVec 32 → α) (stk : List (BitVec 32))
    {sp : Nat} (hsp : sp < stk.length) :
    ((stk.take (sp + 1)).map f).reverse = f (stk[sp]'hsp) :: ((stk.take sp).map f).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hsp, Option.toList_some,
    List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
    List.singleton_append]

private theorem take_set_self_loc {α : Type} (stk : List α) {sp : Nat} (a : α)
    (hsp : sp < stk.length) : (stk.set sp a).take (sp + 1) = stk.take sp ++ [a] := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_set]; omega
  · intro i hi1 hi2
    simp only [List.length_take, List.length_set] at hi1; rw [List.getElem_take]
    by_cases hlt : i < sp
    · rw [List.getElem_set_ne (by omega),
        List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
    · have heq : i = sp := by omega
      subst heq
      rw [List.getElem_set_self, List.getElem_append_right (by simp [List.length_take]; omega)]
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hsp)]

private theorem take_set_pair_loc {α : Type} (stk : List α) {sp : Nat} (a b : α)
    (hsp : sp + 1 < stk.length) :
    ((stk.set sp a).set (sp + 1) b).take (sp + 2) = stk.take sp ++ [a, b] := by
  have h1 := take_set_self_loc (stk.set sp a) (sp := sp + 1) b (by rw [List.length_set]; exact hsp)
  have h2 := take_set_self_loc stk (sp := sp) a (by omega)
  rw [h1, h2, List.append_assoc]; rfl

private noncomputable def CrpEvalEq {α : Type} [Ring α] (val : Nat → α)
    (ctx : CommRing.Context α) (insts : List (BitVec 64)) (t1 : Nat) (t2? : Option Nat)
    (sp rpos : Nat) (stkWs : List (BitVec 32)) : Prop :=
  crpEvalList ctx (insts.drop rpos) (((stkWs.take sp).map fun w => val w.toNat).reverse) =
    [match t2? with | none => val t1 | some t2 => val t1 - val t2]

private noncomputable def CrpStackSem (d : DagView) (prof : Nat) (vmapTids : List UInt32)
    (insts : List (BitVec 64)) (t1 : Nat) (t2? : Option Nat)
    (sp rpos : Nat) (stkWs : List (BitVec 32)) : Prop :=
  if prof = 0 then
    ∀ val ctx, IsBvHom d 64 val →
      (∀ v < vmapTids.length, ctx.get v = val (vmapTids.getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? sp rpos stkWs
  else if prof = 1 then
    ∀ val ctx, IsIntHom d val →
      (∀ v < vmapTids.length, ctx.get v = val (vmapTids.getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? sp rpos stkWs
  else
    ∀ (R : Type) [RealField R] ival (rval : Nat → R) ctx, IsRealHom d ival rval →
      (∀ v < vmapTids.length, ctx.get v = rval (vmapTids.getD v 0).toNat) →
      CrpEvalEq rval ctx insts t1 t2? sp rpos stkWs

private theorem crp_neg_node_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {prof : Nat} {tid : BitVec 32}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hprof : prof ≤ 2) (htid : tid.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hsort : (⟨p, c⟩ : DagView).nodeSortExt tid.toNat =
      if prof = 0 then .bv 64 else if prof = 1 then .int else .real)
    (hopAr : (rawNodeRec in0 cert tid.toNat).op_ar = (crpOpNeg prof ||| (1#32 <<< 16))) :
    let d : DagView := ⟨p, c⟩; let c0 := (rawNodeRec in0 cert tid.toNat).a0
    c0.toNat < d.nNodes ∧
    d.nodeSortExt c0.toNat = (if prof = 0 then .bv 64 else if prof = 1 then .int else .real) ∧
    (prof = 0 → ∀ val, IsBvHom d 64 val → val tid.toNat = - val c0.toNat) ∧
    (prof = 1 → ∀ val, IsIntHom d val → val tid.toNat = - val c0.toNat) ∧
    (prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R),
      IsRealHom d ival rval → rval tid.toNat = - rval c0.toNat) := by
  dsimp only; have hinv := rawDagCtx_inv hctx
  rcases nodeRec?_some_of_lt hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 htid with
    ⟨wnr, hwnr⟩
  rcases nodeRec_bounds_of_rawDagCtx hctx htid hwnr with
    ⟨_, _, _, _, ha0Eq, _, _, hopEq, harEq, _, _, hIn1, _⟩
  have hwnrAr : wnr.ar = .inline1 := ar_eq_of_bv32 (by
    rw [← harEq, hopAr]
    rcases (by omega : prof = 0 ∨ prof = 1 ∨ prof = 2) with rfl | rfl | rfl <;> rfl)
  have hc0Lt : wnr.a0.toNat < (⟨p, c⟩ : DagView).nNodes := Nat.lt_trans (hIn1 hwnrAr).1 htid
  rw [show (rawNodeRec in0 cert tid.toNat).a0.toNat = wnr.a0.toNat by
        rw [ha0Eq, UInt32.toNat_toBitVec]]
  rcases (node_opTyping_of_rawDagCtx hctx htid hwnr).1 hwnrAr with
    ⟨opW, hopW, pref, hpsz, hprefS, hchk⟩
  have ha0Pref : wnr.a0.toNat < pref.size := by rw [hpsz]; exact (hIn1 hwnrAr).1
  rcases (by omega : prof = 0 ∨ prof = 1 ∨ prof = 2) with rfl | rfl | rfl
  · have hwnrOp : wnr.op = NodeOp.bvneg.toUInt16 := u16_eq_of_bv32 (by rw [← hopEq, hopAr]; rfl)
    rw [hwnrOp] at hopW; have hopWEq : opW = .bvneg := Option.some.inj hopW.symm; subst hopWEq
    simp only [↓reduceIte] at hsort ⊢; unfold checkOpTypingB at hchk
    simp only [List.map_cons, List.map_nil, ha0Pref, ↓reduceDIte, hprefS _ ha0Pref, hsort] at hchk
    have hc0Sort : (⟨p, c⟩ : DagView).nodeSortExt wnr.a0.toNat = .bv 64 := by
      cases hs0 : (⟨p, c⟩ : DagView).nodeSortExt wnr.a0.toNat <;> simp [hs0] at hchk
      exact congrArg SmtSort.bv hchk.symm
    exact ⟨hc0Lt, hc0Sort, fun _ val hhom => (hhom.2 _ htid wnr hwnr hsort).1 hwnrAr hwnrOp,
      (fun h => nomatch h), (fun h => nomatch h)⟩
  · have hwnrOp : wnr.op = NodeOp.intNegOp.toUInt16 := u16_eq_of_bv32 (by rw [← hopEq, hopAr]; rfl)
    rw [hwnrOp] at hopW; have hopWEq : opW = .intNegOp := Option.some.inj hopW.symm; subst hopWEq
    simp only [Nat.one_ne_zero, ↓reduceIte] at hsort ⊢; unfold checkOpTypingB at hchk
    simp only [List.map_cons, List.map_nil, ha0Pref, ↓reduceDIte, hprefS _ ha0Pref, hsort,
      Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hchk
    exact ⟨hc0Lt, hchk, (fun h => nomatch h),
      fun _ val hhom => (hhom.2 _ htid wnr hwnr).1 hwnrAr hwnrOp, (fun h => nomatch h)⟩
  · have hwnrOp : wnr.op = NodeOp.realNegOp.toUInt16 := u16_eq_of_bv32 (by rw [← hopEq, hopAr]; rfl)
    rw [hwnrOp] at hopW; have hopWEq : opW = .realNegOp := Option.some.inj hopW.symm; subst hopWEq
    simp only [show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ↓reduceIte] at hsort ⊢
    unfold checkOpTypingB at hchk
    simp only [List.map_cons, List.map_nil, ha0Pref, ↓reduceDIte, hprefS _ ha0Pref, hsort,
      Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hchk
    exact ⟨hc0Lt, hchk, (fun h => nomatch h), (fun h => nomatch h),
      fun _ R _ ival rval hhom => (hhom.2.2 _ htid wnr hwnr).2.1 hwnrAr hwnrOp⟩

private theorem crp_bin_node_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {prof opCode : Nat} {tid : BitVec 32} {c0 c1 : UInt32}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hprof : prof ≤ 2) (hopC : opCode = 2 ∨ opCode = 3 ∨ opCode = 5)
    (htid : tid.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hsort : (⟨p, c⟩ : DagView).nodeSortExt tid.toNat =
      if prof = 0 then .bv 64 else if prof = 1 then .int else .real)
    (hbin : dagBinChildren? ⟨p, c⟩ tid.toNat (UInt16.ofNat (if opCode = 2 then crpOpAdd prof
        else if opCode = 3 then crpOpSub prof else crpOpMul prof).toNat) = some (c0, c1)) :
    let d : DagView := ⟨p, c⟩
    let wantSort := if prof = 0 then .bv 64 else if prof = 1 then .int else .real
    c0.toNat < d.nNodes ∧ c1.toNat < d.nNodes ∧
    d.nodeSortExt c0.toNat = wantSort ∧ d.nodeSortExt c1.toNat = wantSort ∧
    (prof = 0 → ∀ val, IsBvHom d 64 val → val tid.toNat =
      if opCode = 2 then val c0.toNat + val c1.toNat
      else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat) ∧
    (prof = 1 → ∀ val, IsIntHom d val → val tid.toNat =
      if opCode = 2 then val c0.toNat + val c1.toNat
      else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat) ∧
    (prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R), IsRealHom d ival rval →
      rval tid.toNat = if opCode = 2 then rval c0.toNat + rval c1.toNat
        else if opCode = 3 then rval c0.toNat - rval c1.toNat else rval c0.toNat * rval c1.toNat) :=
by
  dsimp only
  let wantU : UInt16 := UInt16.ofNat (if opCode = 2 then crpOpAdd prof
    else if opCode = 3 then crpOpSub prof else crpOpMul prof).toNat
  change dagBinChildren? ⟨p, c⟩ tid.toNat wantU = some (c0, c1) at hbin
  have hnotBnd : wantU ≠ NodeOp.forallOp.toUInt16 ∧ wantU ≠ NodeOp.existsOp.toUInt16 ∧
      wantU ≠ NodeOp.lambdaOp.toUInt16 ∧ wantU ≠ NodeOp.dtTester.toUInt16 := by
    dsimp [wantU]; rcases (by omega : prof = 0 ∨ prof = 1 ∨ prof = 2) with rfl | rfl | rfl <;>
      rcases hopC with rfl | rfl | rfl <;> decide
  unfold dagBinChildren? at hbin; cases hwnr : (⟨p, c⟩ : DagView).nodeRec? tid.toNat with
  | none => simp [hwnr] at hbin
  | some wnr =>
    simp only [hwnr] at hbin; cases hopNe : (wnr.op != wantU)
    · simp only [hopNe, Bool.false_eq_true, ↓reduceIte] at hbin
      have hwnrOp : wnr.op = wantU :=
        Classical.byContradiction fun hne => by rw [bne_iff_ne.mpr hne] at hopNe; cases hopNe
      have hopt := node_opTyping_of_rawDagCtx hctx htid hwnr
      have hwnrAr : wnr.ar = .inline2 ∧ wnr.a0 = c0 ∧ wnr.a1 = c1 := by
        by_cases har2 : (wnr.ar == .inline2) = true
        · simp only [har2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbin
          exact ⟨by cases h : wnr.ar <;> first | rfl | (rw [h] at har2; cases har2), hbin.1, hbin.2⟩
        · simp only [har2, Bool.false_eq_true, ↓reduceIte] at hbin
          by_cases hp2 : (wnr.ar == .pooled && wnr.a1 == 2) = true
          · exfalso; simp only [Bool.and_eq_true] at hp2
            have harP : wnr.ar = .pooled := by
              cases h : wnr.ar <;> first | rfl | (rw [h] at hp2; cases hp2.1)
            have hge3 := hopt.2.2 harP (hwnrOp ▸ hnotBnd.1) (hwnrOp ▸ hnotBnd.2.1)
              (hwnrOp ▸ hnotBnd.2.2.1)
            rw [beq_iff_eq.mp hp2.2] at hge3; exact absurd hge3 (by decide)
          · simp [hp2] at hbin
      rcases hwnrAr with ⟨hAr, rfl, rfl⟩
      rcases (nodeRec_bounds_of_rawDagCtx hctx htid hwnr).2.2.2.2.2.2.2.2.2.2.2.2.1 hAr with
        ⟨hbad, _⟩ | ⟨_, ha0Lt, ha1Lt⟩
      · exact False.elim (hnotBnd.2.2.2 (hwnrOp.symm.trans hbad))
      rcases hopt.2.1 hAr (Or.inr (hwnrOp ▸ hnotBnd.2.2.2)) with
        ⟨opW, hopW, pref, hpsz, hprefS, hchk⟩
      have ha0P : wnr.a0.toNat < pref.size := hpsz ▸ ha0Lt
      have ha1P : wnr.a1.toNat < pref.size := hpsz ▸ ha1Lt
      rw [hwnrOp] at hopW; refine ⟨Nat.lt_trans ha0Lt htid, Nat.lt_trans ha1Lt htid, ?_⟩
      rcases (by omega : prof = 0 ∨ prof = 1 ∨ prof = 2) with rfl | rfl | rfl <;>
        rcases hopC with rfl | rfl | rfl
      all_goals
        have hopWEq : opW = _ := Option.some.inj hopW.symm; subst hopWEq
        simp only [↓reduceIte, Nat.one_ne_zero, show ¬ (2 = 0) by decide,
          show ¬ (2 = 1) by decide, show ¬ (3 = 2) by decide, show ¬ (5 = 2) by decide,
          show ¬ (5 = 3) by decide] at hsort hwnrOp ⊢
        unfold checkOpTypingB at hchk
        simp only [List.map_cons, List.map_nil, ha0P, ha1P, ↓reduceDIte,
          hprefS _ ha0P, hprefS _ ha1P, hsort] at hchk
      · cases hs0 : (⟨p, c⟩ : DagView).nodeSortExt wnr.a0.toNat <;> simp [hs0] at hchk
        simp only [allEqSort, Bool.and_true, beq_iff_eq] at hchk; rcases hchk with ⟨hs1, rfl⟩
        exact ⟨rfl, hs1, fun _ v h => (h.2 _ htid wnr hwnr hsort).2.1 hAr hwnrOp,
          (fun h => nomatch h), (fun h => nomatch h)⟩
      · cases hs0 : (⟨p, c⟩ : DagView).nodeSortExt wnr.a0.toNat <;> simp [hs0] at hchk
        cases hs1 : (⟨p, c⟩ : DagView).nodeSortExt wnr.a1.toNat <;> simp [hs1] at hchk
        rcases hchk with ⟨rfl, ⟨⟩⟩
        exact ⟨rfl, rfl, fun _ v h => (h.2 _ htid wnr hwnr hsort).2.2.1 hAr hwnrOp,
          (fun h => nomatch h), (fun h => nomatch h)⟩
      · cases hs0 : (⟨p, c⟩ : DagView).nodeSortExt wnr.a0.toNat <;> simp [hs0] at hchk
        simp only [allEqSort, Bool.and_true, beq_iff_eq] at hchk; rcases hchk with ⟨hs1, rfl⟩
        exact ⟨rfl, hs1, fun _ v h => (h.2 _ htid wnr hwnr hsort).2.2.2.1 hAr hwnrOp,
          (fun h => nomatch h), (fun h => nomatch h)⟩
      · simp only [List.length_cons, List.length_nil, allEqSort, Bool.and_true,
          Bool.and_eq_true, beq_iff_eq] at hchk
        exact ⟨hchk.1.2.1, hchk.1.2.2, (fun h => nomatch h),
          fun _ v h => (h.2 _ htid wnr hwnr).2.1 hAr hwnrOp, (fun h => nomatch h)⟩
      · simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hchk
        exact ⟨hchk.1, hchk.2, (fun h => nomatch h),
          fun _ v h => (h.2 _ htid wnr hwnr).2.2.1 hAr hwnrOp, (fun h => nomatch h)⟩
      · simp only [List.length_cons, List.length_nil, allEqSort, Bool.and_true,
          Bool.and_eq_true, beq_iff_eq] at hchk
        exact ⟨hchk.1.2.1, hchk.1.2.2, (fun h => nomatch h),
          fun _ v h => (h.2 _ htid wnr hwnr).2.2.2.1 hAr hwnrOp, (fun h => nomatch h)⟩
      · simp only [List.length_cons, List.length_nil, allEqSort, Bool.and_true,
          Bool.and_eq_true, beq_iff_eq] at hchk
        exact ⟨hchk.1.2.1, hchk.1.2.2, (fun h => nomatch h), (fun h => nomatch h),
          fun _ _ _ _ rv h => (h.2.2 _ htid wnr hwnr).2.2.1 hAr hwnrOp⟩
      · simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hchk
        exact ⟨hchk.1, hchk.2, (fun h => nomatch h), (fun h => nomatch h),
          fun _ _ _ _ rv h => (h.2.2 _ htid wnr hwnr).2.2.2.1 hAr hwnrOp⟩
      · simp only [List.length_cons, List.length_nil, allEqSort, Bool.and_true,
          Bool.and_eq_true, beq_iff_eq] at hchk
        exact ⟨hchk.1.2.1, hchk.1.2.2, (fun h => nomatch h), (fun h => nomatch h),
          fun _ _ _ _ rv h => (h.2.2 _ htid wnr hwnr).2.2.2.2.1 hAr hwnrOp⟩
    · simp [hopNe] at hbin

private theorem crpStackSem_of_ring {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp rpos : Nat} {stkWs : List (BitVec 32)}
    (h : ∀ {α : Type} [Ring α] (val : Nat → α) (ctx : CommRing.Context α),
      (∀ v < vmapTids.length, ctx.get v = val (vmapTids.getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? sp rpos stkWs) :
    CrpStackSem d prof vmapTids insts t1 t2? sp rpos stkWs := by
  unfold CrpStackSem; split
  · intro val ctx _ hv; exact h val ctx hv
  · split
    · intro val ctx _ hv; exact h val ctx hv
    · intro R _ _ rval ctx _ hv; exact h rval ctx hv

private theorem crpStackSem_map {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp1 rpos1 sp2 rpos2 : Nat} {stk1 stk2 : List (BitVec 32)} (hprof : prof ≤ 2)
    (h0 : prof = 0 → ∀ val ctx, IsBvHom d 64 val →
      (∀ v < vmapTids.length, ctx.get v = val (vmapTids.getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? sp1 rpos1 stk1 →
      CrpEvalEq val ctx insts t1 t2? sp2 rpos2 stk2) (h1 : prof = 1 → ∀ val ctx, IsIntHom d val →
      (∀ v < vmapTids.length, ctx.get v = val (vmapTids.getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? sp1 rpos1 stk1 →
      CrpEvalEq val ctx insts t1 t2? sp2 rpos2 stk2)
    (h2 : prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R) ctx, IsRealHom d ival rval →
      (∀ v < vmapTids.length, ctx.get v = rval (vmapTids.getD v 0).toNat) →
      CrpEvalEq rval ctx insts t1 t2? sp1 rpos1 stk1 →
      CrpEvalEq rval ctx insts t1 t2? sp2 rpos2 stk2)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? sp1 rpos1 stk1) :
    CrpStackSem d prof vmapTids insts t1 t2? sp2 rpos2 stk2 := by
  unfold CrpStackSem at hsem ⊢; split at hsem
  · next hp0 => rw [ite_eq_left hp0]; intro v c hh hv; exact h0 hp0 v c hh hv (hsem v c hh hv)
  · next hpNe0 =>
    rw [ite_eq_right hpNe0]; split at hsem
    · next hp1 => rw [ite_eq_left hp1]; intro v c hh hv; exact h1 hp1 v c hh hv (hsem v c hh hv)
    · next hpNe1 =>
      rw [ite_eq_right hpNe1]; intro R _ iv rv c hh hv
      exact h2 (by omega) R iv rv c hh hv (hsem R iv rv c hh hv)

private theorem crpStackSem_init_single (d : DagView) (prof : Nat) (vmapTids : List UInt32)
    (insts : List (BitVec 64)) (t1 : BitVec 32) (stkWs : List (BitVec 32))
    (hcap : 1 ≤ stkWs.length) :
    CrpStackSem d prof vmapTids insts t1.toNat none 1 insts.length (stkWs.set 0 t1) :=
  crpStackSem_of_ring fun _ _ _ => by
    unfold CrpEvalEq
    rw [show (stkWs.set 0 t1).take 1 = [t1] by
          simpa using take_set_self_loc stkWs (sp := 0) t1 (by omega),
      List.drop_length]; rfl

private theorem crpStackSem_init_sub (d : DagView) (prof : Nat) (vmapTids : List UInt32)
    (insts : List (BitVec 64)) (t1 t2 : BitVec 32) (stkWs : List (BitVec 32))
    (hcap : 2 ≤ stkWs.length) (hlen : 1 ≤ insts.length)
    (hlast : insts[insts.length - 1]'(by omega) = 3#64) :
    CrpStackSem d prof vmapTids insts t1.toNat (some t2.toNat)
      2 (insts.length - 1) ((stkWs.set 0 t1).set 1 t2) :=
  crpStackSem_of_ring fun _ _ _ => by
    unfold CrpEvalEq
    rw [show ((stkWs.set 0 t1).set 1 t2).take 2 = [t1, t2] by
          simpa using take_set_pair_loc stkWs (sp := 0) t1 t2 (by omega),
      List.drop_eq_getElem_cons (by omega), hlast,
      show insts.length - 1 + 1 = insts.length by omega, List.drop_length]; rfl

private theorem crpStackSem_step_var {d : DagView} {prof : Nat} {cert : List UInt8}
    {vmapOff nVars : Nat} {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp rpos : Nat} {stkWs : List (BitVec 32)}
    (hprof : prof ≤ 2) (hsp : sp < stkWs.length) (hrpos : rpos < insts.length)
    (hop0 : (insts[rpos] &&& 0xFF#64) = 0#64) (hargLt : (insts[rpos] >>> 8).toNat < nVars)
    (hvmapEq : auxRd32 cert (vmapOff + 4 * (1 + (insts[rpos] >>> 8).toNat)) =
      BitVec.setWidth 64 (stkWs[sp]))
    (hsem : CrpStackSem d prof (auxVmapTids (cert.drop vmapOff) 0 nVars)
      insts t1 t2? (sp + 1) (rpos + 1) stkWs) :
    CrpStackSem d prof (auxVmapTids (cert.drop vmapOff) 0 nVars) insts t1 t2? sp rpos stkWs := by
  have hland : Nat.land (insts[rpos]).toNat 255 = 0 := by
    simpa [BitVec.toNat_and] using congrArg BitVec.toNat hop0
  have hshr : Nat.shiftRight (insts[rpos]).toNat 8 = (insts[rpos] >>> 8).toNat := by
    rw [BitVec.toNat_ushiftRight]; rfl
  have hvmapAt : ((auxVmapTids (cert.drop vmapOff) 0 nVars).getD (insts[rpos] >>> 8).toNat 0).toNat
      = (stkWs[sp]).toNat := by
    unfold auxVmapTids
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hargLt,
      Option.map_some, Option.getD_some, Nat.add_zero, auxRd32_drop, hvmapEq,
      BitVec.toNat_setWidth, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_trans (stkWs[sp]).isLt (by decide)),
      Nat.mod_eq_of_lt (stkWs[sp]).isLt]
  have hgen : ∀ {α : Type} [Ring α] (val : Nat → α) (ctx : CommRing.Context α),
      (∀ v < (auxVmapTids (cert.drop vmapOff) 0 nVars).length,
        ctx.get v = val ((auxVmapTids (cert.drop vmapOff) 0 nVars).getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? (sp + 1) (rpos + 1) stkWs →
      CrpEvalEq val ctx insts t1 t2? sp rpos stkWs := by
    intro α _ val ctx hctxV hE; unfold CrpEvalEq at hE ⊢
    rw [List.drop_eq_getElem_cons hrpos, crpEvalList]
    have hstep : CommRing.rpnStepK ctx (insts[rpos]).toNat
        (((stkWs.take sp).map fun w => val w.toNat).reverse) =
        ctx.get (insts[rpos] >>> 8).toNat ::
          (((stkWs.take sp).map fun w => val w.toNat).reverse) := by
      unfold CommRing.rpnStepK; dsimp only; rw [hland, hshr]; rfl
    rw [hstep, hctxV _ (by simpa [auxVmapTids] using hargLt), hvmapAt,
      ← stackVals_pop (fun u => val u.toNat) stkWs hsp]; exact hE
  exact crpStackSem_map hprof (fun _ v c _ => hgen v c) (fun _ v c _ => hgen v c)
    (fun _ _ _ _ rv c _ => hgen rv c) hsem

private theorem crpStackSem_step_const {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp rpos : Nat} {stkWs : List (BitVec 32)}
    (hprof : prof ≤ 2) (hsp : sp < stkWs.length) (hrpos : rpos < insts.length)
    (hop1 : (insts[rpos] &&& 0xFF#64) = 1#64)
    (hcMatch : CrpRpnMatchesDag d prof [] [((insts[rpos] >>> 8) <<< 8) ||| 1#64]
      (stkWs[sp]).toNat none)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? (sp + 1) (rpos + 1) stkWs) :
    CrpStackSem d prof vmapTids insts t1 t2? sp rpos stkWs := by
  let w := insts[rpos]; let arg := w >>> 8
  have hland : Nat.land w.toNat 255 = 1 := by
    simpa [BitVec.toNat_and] using congrArg BitVec.toNat hop1
  have hshr : Nat.shiftRight w.toNat 8 = arg.toNat := by
    dsimp [arg]; rw [BitVec.toNat_ushiftRight]
  have harg56 : arg.toNat < 2 ^ 56 := by
    dsimp [arg]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := w.isLt; omega
  have hwEq : (arg <<< 8) ||| 1#64 = w := BitVec.eq_of_toNat_eq (by
    rw [(crp_pushInt_word_props harg56).1]
    have hlo : w.toNat % 256 = 1 := by
      have h1 := hland; change w.toNat &&& (2 ^ 8 - 1) = 1 at h1
      rwa [Nat.and_two_pow_sub_one_eq_mod] at h1
    have hhi : w.toNat / 256 = arg.toNat := by
      dsimp [arg]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega)
  rw [hwEq] at hcMatch; rcases hcMatch with ⟨_, hcBody⟩
  have hfin : ∀ {α : Type} [Ring α] (val : Nat → α) (ctx : CommRing.Context α),
      CommRing.denoteExprK ctx [w].length (CommRing.wordStream [w] + 2 ^ (64 * [w].length) * 0) =
        val (stkWs[sp]).toNat →
      CrpEvalEq val ctx insts t1 t2? (sp + 1) (rpos + 1) stkWs →
      CrpEvalEq val ctx insts t1 t2? sp rpos stkWs := fun val ctx hv hE => by
    unfold CrpEvalEq at hE ⊢
    have hd := denoteExprK_pushInt_single (α := _) ctx harg56 0; rw [hwEq] at hd
    dsimp only [List.length_singleton] at hv
    have hst : ∀ rest : List _,
        CommRing.rpnStepK ctx w.toNat rest = val (stkWs[sp]).toNat :: rest := fun rest => by
      rw [← hv, Nat.mul_one, hd]; unfold CommRing.rpnStepK; dsimp only; rw [hland, hshr]
      exact congrArg (· :: rest) (CommRing.denoteInt56K_eq_intCast arg.toNat harg56)
    rw [List.drop_eq_getElem_cons hrpos, crpEvalList, hst,
      ← stackVals_pop (fun u => val u.toNat) stkWs hsp]; exact hE
  refine crpStackSem_map hprof (fun hp0 val ctx hhom _ => ?_) (fun hp1 val ctx hhom _ => ?_)
    (fun _ R _ iv rv ctx hhom _ => ?_) hsem
  · rw [ite_eq_left hp0] at hcBody
    exact hfin val ctx (hcBody val ctx hhom (fun _ h => nomatch h) 0)
  · rw [ite_eq_right (by omega), ite_eq_left hp1] at hcBody
    exact hfin val ctx (hcBody val ctx hhom (fun _ h => nomatch h) 0)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hcBody
    exact hfin rv ctx (hcBody R iv rv ctx hhom (fun _ h => nomatch h) 0)

private theorem word_eq_of_op_arg0 {w : BitVec 64} {k : Nat} (hk : k < 256)
    (hop : (w &&& 0xFF#64) = BitVec.ofNat 64 k) (harg : (w >>> 8) = 0#64) : w.toNat = k := by
  have hlo : w.toNat % 256 = k := by
    have h1 := congrArg BitVec.toNat hop
    rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))] at h1; exact h1
  have hhi : w.toNat / 256 = 0 := by
    simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using congrArg BitVec.toNat harg
  omega

private theorem crpStackSem_step_neg {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp rpos : Nat} {stkWs : List (BitVec 32)} {c0 : BitVec 32}
    (hprof : prof ≤ 2) (hsp : sp < stkWs.length) (hrpos : rpos < insts.length)
    (hw4 : (insts[rpos]).toNat = 4)
    (hneg0 : prof = 0 → ∀ val, IsBvHom d 64 val → val (stkWs[sp]).toNat = - val c0.toNat)
    (hneg1 : prof = 1 → ∀ val, IsIntHom d val → val (stkWs[sp]).toNat = - val c0.toNat)
    (hneg2 : prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R),
      IsRealHom d ival rval → rval (stkWs[sp]).toNat = - rval c0.toNat)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? (sp + 1) (rpos + 1) stkWs) :
    CrpStackSem d prof vmapTids insts t1 t2? (sp + 1) rpos (stkWs.set sp c0) := by
  have hgen : ∀ {α : Type} [Ring α] (val : Nat → α) (ctx : CommRing.Context α),
      val (stkWs[sp]).toNat = - val c0.toNat →
      CrpEvalEq val ctx insts t1 t2? (sp + 1) (rpos + 1) stkWs →
      CrpEvalEq val ctx insts t1 t2? (sp + 1) rpos (stkWs.set sp c0) := by
    intro α _ val ctx hneg hE; unfold CrpEvalEq at hE ⊢
    rw [List.drop_eq_getElem_cons hrpos, crpEvalList, hw4, take_set_self_loc stkWs c0 hsp,
      List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, show CommRing.rpnStepK ctx 4 (val c0.toNat :: _) =
        (- val c0.toNat) :: _ from rfl, ← hneg,
      ← stackVals_pop (fun u => val u.toNat) stkWs hsp]; exact hE
  exact crpStackSem_map hprof (fun hp0 v c hh _ => hgen v c (hneg0 hp0 v hh))
    (fun hp1 v c hh _ => hgen v c (hneg1 hp1 v hh))
    (fun hp2 R _ iv rv c hh _ => hgen rv c (hneg2 hp2 R iv rv hh)) hsem

private theorem crpStackSem_step_bin {d : DagView} {prof opCode : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp rpos : Nat} {stkWs : List (BitVec 32)} {c0 c1 : UInt32}
    (hprof : prof ≤ 2) (hopC : opCode = 2 ∨ opCode = 3 ∨ opCode = 5)
    (hsp2 : sp + 1 < stkWs.length) (hrpos : rpos < insts.length)
    (hwOp : (insts[rpos]).toNat = opCode) (hbin0 : prof = 0 → ∀ val, IsBvHom d 64 val →
      val (stkWs[sp]'(by omega)).toNat = if opCode = 2 then val c0.toNat + val c1.toNat
        else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat)
    (hbin1 : prof = 1 → ∀ val, IsIntHom d val → val (stkWs[sp]'(by omega)).toNat =
        if opCode = 2 then val c0.toNat + val c1.toNat
        else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat)
    (hbin2 : prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R), IsRealHom d ival rval →
      rval (stkWs[sp]'(by omega)).toNat = if opCode = 2 then rval c0.toNat + rval c1.toNat
        else if opCode = 3 then rval c0.toNat - rval c1.toNat else rval c0.toNat * rval c1.toNat)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? (sp + 1) (rpos + 1) stkWs) :
    CrpStackSem d prof vmapTids insts t1 t2? (sp + 2) rpos
      ((stkWs.set sp c0.toBitVec).set (sp + 1) c1.toBitVec) := by
  have hgen : ∀ {α : Type} [Ring α] (val : Nat → α) (ctx : CommRing.Context α),
      val (stkWs[sp]'(by omega)).toNat =
        (if opCode = 2 then val c0.toNat + val c1.toNat
         else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat) →
      CrpEvalEq val ctx insts t1 t2? (sp + 1) (rpos + 1) stkWs →
      CrpEvalEq val ctx insts t1 t2? (sp + 2) rpos
        ((stkWs.set sp c0.toBitVec).set (sp + 1) c1.toBitVec) := by
    intro α _ val ctx hbin hE; unfold CrpEvalEq at hE ⊢
    have hstep : ∀ (a b : α) (rest : List α), CommRing.rpnStepK ctx opCode (b :: a :: rest) =
        (if opCode = 2 then a + b else if opCode = 3 then a - b else a * b) :: rest := by
      intro a b rest; rcases hopC with rfl | rfl | rfl <;> rfl
    rw [List.drop_eq_getElem_cons hrpos, crpEvalList, hwOp,
      take_set_pair_loc stkWs c0.toBitVec c1.toBitVec hsp2, List.map_append]
    simp only [List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, UInt32.toNat_toBitVec]
    rw [hstep, ← hbin, ← stackVals_pop (fun u => val u.toNat) stkWs (by omega)]; exact hE
  exact crpStackSem_map hprof (fun hp0 v c hh _ => hgen v c (hbin0 hp0 v hh))
    (fun hp1 v c hh _ => hgen v c (hbin1 hp1 v hh))
    (fun hp2 R _ iv rv c hh _ => hgen rv c (hbin2 hp2 R iv rv hh)) hsem

private theorem crpRpnMatchesDag_of_sem_zero {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat} {stkWs : List (BitVec 32)}
    (hlen : 1 ≤ insts.length) (hsem : CrpStackSem d prof vmapTids insts t1 t2? 0 0 stkWs) :
    CrpRpnMatchesDag d prof vmapTids insts t1 t2? := by
  refine ⟨hlen, ?_⟩; unfold CrpStackSem CrpEvalEq at hsem
  simp only [List.drop_zero, List.take_zero, List.map_nil, List.reverse_nil] at hsem; split at hsem
  · next hp0 => rw [ite_eq_left hp0]; intro v c hh hv e
                exact denoteExprK_of_crpEvalList c insts e _ (hsem v c hh hv)
  · next hpNe0 =>
    rw [ite_eq_right hpNe0]; split at hsem
    · next hp1 => rw [ite_eq_left hp1]; intro v c hh hv e
                  exact denoteExprK_of_crpEvalList c insts e _ (hsem v c hh hv)
    · next hp2 => rw [ite_eq_right hp2]; intro R _ iv rv c hh hv e
                  exact denoteExprK_of_crpEvalList c insts e _ (hsem R iv rv c hh hv)

private theorem wp_store_u32_arr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {v : Arg Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (i32.bytes * i))
    (hcont : ∀ m', (array (t := i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := by
  rw [wp_store]; exact store_array_step base i v.val (by decide) hi hm ha hcont

private theorem wp_load_u32_arr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (i32.bytes * i)) (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.load i32 a k) m :=
  FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi)
    (ha ▸ loadVal_array (t := i32) (by decide) hi hm) hk

private theorem u32_stk_addr (base : BitVec 64) (idx : Val i64) (h : idx.toNat < 2 ^ 62) :
    base + idx * (4 : Val i64) = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  change base + idx * 4#64 = base + BitVec.ofNat 64 (4 * idx.toNat)
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
    bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

private theorem bv64_sub1_toNat {x : Val i64} (hx : 0 < x.toNat) :
    (x - (1 : Val i64)).toNat = x.toNat - 1 := by
  change (x - 1#64).toNat = x.toNat - 1
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
    (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; exact hx))]; rfl

private theorem bv64_sub1_add_toNat {x : Val i64} (k : Nat)
    (hx : 0 < x.toNat) (hk : x.toNat - 1 + k < 2 ^ 64) :
    ((x - (1 : Val i64)) + BitVec.ofNat 64 k).toNat = x.toNat - 1 + k := by
  change ((x - 1#64) + BitVec.ofNat 64 k).toNat = x.toNat - 1 + k
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
      (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; exact hx)),
    show (1#64 : BitVec 64).toNat = 1 from rfl, bv64_ofNat_toNat_of_lt (by omega),
    Nat.mod_eq_of_lt hk]

private theorem wp_ternary3_select {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {xBv : Val i64} (k0 k1 : Val i64) (c0 c1 c2 : BitVec 32)
    {bodies : Tup Cont [[i32]] → Blocks Val Cont rs [[i32]]}
    (hbody : ∀ (J : Cont [i32]) (v : BitVec 32),
      v = (if xBv.toNat = k0.toNat then c0 else if xBv.toNat = k1.toNat then c1 else c2) →
      wp Γ Q X ((bodies (J, ())).get Member.here (v, ())) m) : wp Γ Q X (.group bodies fun Js =>
        .let_ ⟨OpCode.cmp .eq i64 .bool (by decide), (Arg.var xBv, Arg.imm k0, ())⟩ fun p =>
        .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm c0, ())) (.group (sig := [[i32]])
            (fun _ => Blocks.cons (fun (p : Tup Val [i32]) => .jump Js.fst (Arg.var p.fst, ()))
              Blocks.nil) fun (Js1 : Tup Cont [[i32]]) =>
            .let_ ⟨OpCode.cmp .eq i64 .bool (by decide), (Arg.var xBv, Arg.imm k1, ())⟩ fun p =>
            .jnz (Arg.var p.fst) (.jump Js1.fst (Arg.imm c1, ()))
              (.jump Js1.fst (Arg.imm c2, ())))) m := by
  refine wp_join_same (ts := [i32])
    (fun (v, ()) =>
      v = if xBv.toNat = k0.toNat then c0 else if xBv.toNat = k1.toNat then c1 else c2)
    (fun J ⟨v, ⟨⟩⟩ hv => hbody J v hv) (fun _ hJ => ?_)
  c0_hstraight; refine wp_jnz_split' (fun h0B => ?_) (fun hn0B => ?_)
  · c0_hfast_nogrp_nobound
    have h0 : xBv = k0 := of_decide_eq_true (by dsimp only [Arg.val] at h0B; exact h0B)
    subst h0; exact hJ (c0, ()) (by simp)
  · have hn0 : xBv.toNat ≠ k0.toNat := fun h =>
      of_decide_eq_false (by dsimp only [Arg.val] at hn0B; exact hn0B) (BitVec.eq_of_toNat_eq h)
    refine wp_join_same (ts := [i32]) (fun (v, ()) => v = if xBv.toNat = k1.toNat then c1 else c2)
      (fun _ ⟨v, ⟨⟩⟩ hv => by
        dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
        exact hJ (v, ()) (by rw [ite_eq_right hn0, hv])) (fun _ hJ1 => ?_)
    c0_hstraight; refine wp_jnz_split' (fun h1B => ?_) (fun hn1B => ?_)
    · c0_hfast_nogrp_nobound
      have h1 : xBv = k1 := of_decide_eq_true (by dsimp only [Arg.val] at h1B; exact h1B)
      subst h1; exact hJ1 (c1, ()) (by simp)
    · c0_hfast_nogrp_nobound
      have hn1 : xBv.toNat ≠ k1.toNat := fun h =>
        of_decide_eq_false (by dsimp only [Arg.val] at hn1B; exact hn1B) (BitVec.eq_of_toNat_eq h)
      exact hJ1 (c2, ()) (by rw [ite_eq_right hn1])

private noncomputable def CrpLoopInv (d : DagView) (prof : Nat) (vmapTids : List UInt32)
    (insts : List (BitVec 64)) (t1 : Nat) (t2? : Option Nat) (cap : Nat)
    (stkBase : BitVec 64) (Rframe : Mem 64 → Prop) : Tup Val [i64, i64] → Mem 64 → Prop :=
  fun (sp, rpos, ()) ml =>
    ∃ stkWs : List (BitVec 32),
      stkWs.length = cap ∧
      sp.toNat ≤ cap ∧
      rpos.toNat ≤ insts.length ∧
      (∀ k (hk : k < stkWs.length), k < sp.toNat →
        (stkWs[k]'hk).toNat < d.nNodes ∧
        d.nodeSortExt (stkWs[k]'hk).toNat =
          (if prof = 0 then .bv 64 else if prof = 1 then .int else .real)) ∧
      CrpStackSem d prof vmapTids insts t1 t2? sp.toNat rpos.toNat stkWs ∧
      (array (t := i32) stkBase stkWs ⋆ Rframe) ml

private theorem wp_jnz_err {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {cond : Arg Val .bool} {rv : Arg Val i64} {eF : Expr Val Cont [i64]} (herr : Q (rv.val, ()) m)
    (hf : cond.val = false → wp Γ Q X eF m) : wp Γ Q X (.jnz cond (.ret (rv, ())) eF) m :=
  wp_jnz_split' (fun _ => by rw [wp_ret]; exact herr) hf

private theorem crpLoopInv_step_neg {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat} {cap : Nat}
    {stkBase : BitVec 64} {Rframe : Mem 64 → Prop} {sp rpos : Val i64}
    {stkWs : List (BitVec 32)} {c0 : BitVec 32} {m1 : Mem 64}
    (hprof : prof ≤ 2) (hstkLen : stkWs.length = cap) (_hspLe : sp.toNat ≤ cap)
    (_hrposLe : rpos.toNat ≤ insts.length) (hspPos : 0 < sp.toNat) (hrposPos : 0 < rpos.toNat)
    (hstkOk : ∀ k (hk : k < stkWs.length), k < sp.toNat → (stkWs[k]'hk).toNat < d.nNodes ∧
      d.nodeSortExt (stkWs[k]'hk).toNat =
        (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hsp'Lt : (sp - (1 : Val i64)).toNat < stkWs.length)
    (hrpos'Lt : (rpos - (1 : Val i64)).toNat < insts.length)
    (hw4 : (insts[(rpos - (1 : Val i64)).toNat]).toNat = 4) (hc0Lt : c0.toNat < d.nNodes)
    (hc0Sort : d.nodeSortExt c0.toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hneg0 : prof = 0 → ∀ val, IsBvHom d 64 val →
      val (stkWs[(sp - (1 : Val i64)).toNat]).toNat = - val c0.toNat)
    (hneg1 : prof = 1 → ∀ val, IsIntHom d val →
      val (stkWs[(sp - (1 : Val i64)).toNat]).toNat = - val c0.toNat)
    (hneg2 : prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R),
      IsRealHom d ival rval → rval (stkWs[(sp - (1 : Val i64)).toNat]).toNat = - rval c0.toNat)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? sp.toNat rpos.toNat stkWs)
    (hm1 : (array (t := i32) stkBase (stkWs.set (sp - (1 : Val i64)).toNat c0) ⋆ Rframe) m1) :
    CrpLoopInv d prof vmapTids insts t1 t2? cap stkBase Rframe
      ((sp - (1 : Val i64)) + 1#64, rpos - (1 : Val i64), ()) m1 := by
  have hsp'Nat := bv64_sub1_toNat hspPos
  have hrpos'Nat := bv64_sub1_toNat hrposPos
  have hsp'1 := bv64_sub1_add_toNat 1 hspPos (by have := sp.isLt; omega)
  refine ⟨stkWs.set (sp - (1 : Val i64)).toNat c0, by simp [hstkLen],
    by rw [hsp'1]; omega, by omega, fun k hk hlt => ?_, ?_, hm1⟩
  · rw [hsp'1] at hlt
    by_cases hkeq : k = (sp - (1 : Val i64)).toNat
    · subst hkeq; simp only [List.getElem_set_self]; exact ⟨hc0Lt, hc0Sort⟩
    · rw [List.getElem_set_ne (by omega)]; exact hstkOk k (by simpa using hk) (by omega)
  · rw [hsp'1, show sp.toNat - 1 + 1 = (sp - (1 : Val i64)).toNat + 1 by omega]
    rw [show sp.toNat = (sp - (1 : Val i64)).toNat + 1 by omega,
        show rpos.toNat = (rpos - (1 : Val i64)).toNat + 1 by omega] at hsem
    exact crpStackSem_step_neg hprof hsp'Lt hrpos'Lt hw4 hneg0 hneg1 hneg2 hsem

private theorem crpLoopInv_step_bin {d : DagView} {prof opCode : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat} {cap : Nat}
    {stkBase : BitVec 64} {Rframe : Mem 64 → Prop} {sp rpos : Val i64}
    {stkWs : List (BitVec 32)} {c0 c1 : UInt32} {m2 : Mem 64}
    (hprof : prof ≤ 2) (hopC : opCode = 2 ∨ opCode = 3 ∨ opCode = 5)
    (hstkLen : stkWs.length = cap) (_hrposLe : rpos.toNat ≤ insts.length)
    (hspPos : 0 < sp.toNat) (hrposPos : 0 < rpos.toNat)
    (hsp2Cap : (sp - (1 : Val i64)).toNat + 2 ≤ cap) (hcap64 : cap < 2 ^ 64)
    (hstkOk : ∀ k (hk : k < stkWs.length), k < sp.toNat → (stkWs[k]'hk).toNat < d.nNodes ∧
      d.nodeSortExt (stkWs[k]'hk).toNat =
        (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hsp'Lt : (sp - (1 : Val i64)).toNat < stkWs.length)
    (hrpos'Lt : (rpos - (1 : Val i64)).toNat < insts.length)
    (hwOp : (insts[(rpos - (1 : Val i64)).toNat]).toNat = opCode)
    (hc0Lt : c0.toNat < d.nNodes) (hc1Lt : c1.toNat < d.nNodes) (hc0Sort : d.nodeSortExt c0.toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hc1Sort : d.nodeSortExt c1.toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hbin0 : prof = 0 → ∀ val, IsBvHom d 64 val →
      val (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat =
        if opCode = 2 then val c0.toNat + val c1.toNat
        else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat)
    (hbin1 : prof = 1 → ∀ val, IsIntHom d val →
      val (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat =
        if opCode = 2 then val c0.toNat + val c1.toNat
        else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat)
    (hbin2 : prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R), IsRealHom d ival rval →
      rval (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat =
        if opCode = 2 then rval c0.toNat + rval c1.toNat
        else if opCode = 3 then rval c0.toNat - rval c1.toNat else rval c0.toNat * rval c1.toNat)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? sp.toNat rpos.toNat stkWs)
    (hm2 : (array (t := i32) stkBase ((stkWs.set (sp - (1 : Val i64)).toNat c0.toBitVec).set
        ((sp - (1 : Val i64)).toNat + 1) c1.toBitVec) ⋆ Rframe) m2) :
    CrpLoopInv d prof vmapTids insts t1 t2? cap stkBase Rframe
      ((sp - (1 : Val i64)) + 2#64, rpos - (1 : Val i64), ()) m2 := by
  have hsp'Nat := bv64_sub1_toNat hspPos
  have hrpos'Nat := bv64_sub1_toNat hrposPos
  have hsp'2 := bv64_sub1_add_toNat 2 hspPos (by omega)
  refine ⟨(stkWs.set (sp - (1 : Val i64)).toNat c0.toBitVec).set
      ((sp - (1 : Val i64)).toNat + 1) c1.toBitVec,
    by simp [hstkLen], by rw [hsp'2]; omega, by omega, fun k hk hlt => ?_, ?_, hm2⟩
  · rw [hsp'2] at hlt
    by_cases hk1 : k = (sp - (1 : Val i64)).toNat + 1
    · subst hk1; simp only [List.getElem_set_self, UInt32.toNat_toBitVec]; exact ⟨hc1Lt, hc1Sort⟩
    · rw [List.getElem_set_ne (by omega)]
      by_cases hk0 : k = (sp - (1 : Val i64)).toNat
      · subst hk0; simp only [List.getElem_set_self, UInt32.toNat_toBitVec]; exact ⟨hc0Lt, hc0Sort⟩
      · rw [List.getElem_set_ne (by omega)]; exact hstkOk k (by simpa using hk) (by omega)
  · rw [hsp'2, show sp.toNat - 1 + 2 = (sp - (1 : Val i64)).toNat + 2 by omega]
    rw [show sp.toNat = (sp - (1 : Val i64)).toNat + 1 by omega,
        show rpos.toNat = (rpos - (1 : Val i64)).toNat + 1 by omega] at hsem
    exact crpStackSem_step_bin hprof hopC (by rw [hstkLen]; omega) hrpos'Lt hwOp
      hbin0 hbin1 hbin2 hsem

private theorem crpLoopInv_init_single {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {targetPair nInsts : BitVec 64} {stkWs0 : List (BitVec 32)}
    {stkBase : BitVec 64} {Rframe : Mem 64 → Prop} {m1 : Mem 64}
    (hcap : 1 ≤ stkWs0.length) (hinstsLen : insts.length = nInsts.toNat)
    (ht2None : (BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32) = true)
    (ht1 : (BitVec.setWidth 32 targetPair).toNat < d.nNodes)
    (ht1Sort : d.nodeSortExt (BitVec.setWidth 32 targetPair).toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hm1 : (array (t := i32) stkBase (stkWs0.set 0 (BitVec.setWidth 32 targetPair)) ⋆ Rframe) m1) :
    CrpLoopInv d prof vmapTids insts (BitVec.setWidth 32 targetPair).toNat
      (if BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32 then none
       else some (BitVec.setWidth 32 (targetPair >>> 32)).toNat)
      stkWs0.length stkBase Rframe (1#64, nInsts, ()) m1 := by
  refine ⟨stkWs0.set 0 (BitVec.setWidth 32 targetPair), by simp,
    by show 1 ≤ stkWs0.length; omega, by show nInsts.toNat ≤ insts.length; omega,
    fun k _ hlt => ?_, ?_, hm1⟩
  · have hk0 : k = 0 := by change k < 1 at hlt; omega
    subst hk0; simp only [List.getElem_set_self]; exact ⟨ht1, ht1Sort⟩
  · simp only [ht2None, ↓reduceIte]
    rw [show (1#64 : BitVec 64).toNat = 1 from rfl, ← hinstsLen]
    exact crpStackSem_init_single _ _ _ insts _ stkWs0 hcap

private theorem crpLoopInv_init_sub {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {targetPair nInsts : BitVec 64} {stkWs0 : List (BitVec 32)}
    {stkBase : BitVec 64} {Rframe : Mem 64 → Prop} {m2 : Mem 64}
    (hcap : 2 ≤ stkWs0.length) (hnPos : 1 ≤ insts.length)
    (hnm1 : (nInsts - (1 : Val i64)).toNat = insts.length - 1)
    (ht2Some : (BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32) = false)
    (hlast3 : insts[insts.length - 1]'(by omega) = 3#64)
    (ht1 : (BitVec.setWidth 32 targetPair).toNat < d.nNodes)
    (ht1Sort : d.nodeSortExt (BitVec.setWidth 32 targetPair).toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (ht2Lt : (BitVec.setWidth 32 (targetPair >>> 32)).toNat < d.nNodes)
    (ht2Sort : d.nodeSortExt (BitVec.setWidth 32 (targetPair >>> 32)).toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hm2 : (array (t := i32) stkBase ((stkWs0.set 0 (BitVec.setWidth 32 targetPair)).set 1
        (BitVec.setWidth 32 (targetPair >>> 32))) ⋆ Rframe) m2) :
    CrpLoopInv d prof vmapTids insts (BitVec.setWidth 32 targetPair).toNat
      (if BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32 then none
       else some (BitVec.setWidth 32 (targetPair >>> 32)).toNat)
      stkWs0.length stkBase Rframe (2#64, nInsts - (1 : Val i64), ()) m2 := by
  refine ⟨(stkWs0.set 0 (BitVec.setWidth 32 targetPair)).set 1
      (BitVec.setWidth 32 (targetPair >>> 32)),
    by simp, by show 2 ≤ stkWs0.length; omega, by rw [hnm1]; omega,
    fun k _ hlt => ?_, ?_, hm2⟩
  · rcases (by change k < 2 at hlt; omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [List.getElem_set_ne (by decide), List.getElem_set_self]; exact ⟨ht1, ht1Sort⟩
    · simp only [List.getElem_set_self]; exact ⟨ht2Lt, ht2Sort⟩
  · simp only [ht2Some, Bool.false_eq_true, ↓reduceIte]
    rw [show (2#64 : BitVec 64).toNat = 2 from rfl, hnm1]
    exact crpStackSem_init_sub _ _ _ insts _ _ stkWs0 hcap hnPos hlast3

public theorem cpc_crp_match_rpn_wp (Γ : Env) (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hConst : Γ.Has "cpc_crp_const_matches" cpcCrpConstMatchesSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec) :
    ∀ xs m Q X, cpcCrpMatchRpnSpec xs m Q X → Func.wp Γ cpc_crp_match_rpn_body xs m Q X := by
  rintro ⟨workPtr, rpnPtr, nInsts, vmapPtr, nvAndProf, targetPair, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, rpnOff, vmapOff, insts, F,
     hctx, hworkFit, hwlLe, hstEq, hnVarsLe, hprofLe, ht1, ht1Sort, ht2Opt,
     hrpnPtr, hinstsLen, hrpnBnd, hrpnBytes, hvmapPtr, hvmapBnd, hvmapOk, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    have ht := hdagC.2.2.2.2; rw [← hinv.2.2.1, ← hinv.2.2.2.1] at ht
    exact Nat.lt_trans ht (by decide)
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  dsimp only at hwp hwlLe hm hQ
  have hmWorkFront : (CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
      (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := sep_cast hm (by ac_rfl)
  obtain ⟨stkWs0, Rrest, hstk0Len, hmCarved, hRestore⟩ :=
    cpcWork_carve_scratch_u32 htotN32 hworkFit hwlLe hmWorkFront
  generalize hwl : computeWorkLayout p.header.nNodes.toNat c.header = wl
    at hwp hwlLe hm hQ hmWorkFront hstk0Len hmCarved hRestore
  have hcapLt62 : stkWs0.length < 2 ^ 62 := by have := workLen.isLt; omega
  have hret0 : ∀ (stkWs' : List (BitVec 32)) (m' : Mem 64), stkWs'.length = stkWs0.length →
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs' ⋆
        (bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m' →
      Q (0#64, ()) m' := fun stkWs' m' hlen' hm' => by
    have hm1 : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs' ⋆
        bytes workPtr ws.state.toBytes ⋆ Rrest ⋆
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m' := by framecalc using hm'
    exact hQ 0#64 m' (Or.inl rfl) (sep_cast (hRestore stkWs' m' (hlen'.trans hstk0Len) hm1)
      (by ac_rfl)) (fun h => absurd h (by decide))
  have hmSt : (bytes workPtr ws.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs0 ⋆ Rrest ⋆
       bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := by framecalc using hmCarved
  have hmArr0 : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs0 ⋆
      (bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := by
    framecalc using hmCarved
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstWLen : ws.state.work_len = workLen := by rw [hstEq]; rfl
  have hstScr : ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]; rw [hwl]
  unfold Func.wp cpc_crp_match_rpn_body; refine wp_load_state_0 hmSt rfl ?_; c0_hstraight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  c0_hstraight; rw [hstIn0, hstCert]; refine wp_jnz_err herr0 fun hnNzB => ?_
  have hnPos : 1 ≤ insts.length := by
    have hne : nInsts ≠ 0#64 := of_decide_eq_false (by dsimp only [Arg.val] at hnNzB; exact hnNzB)
    have : nInsts.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
    omega
  c0_hstraight
  refine wp_load_state_u64 40 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len ?_
  c0_hstraight
  refine wp_load_state_u64 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  c0_hstraight; rw [hstWLen, hstScr]
  have hremBv : (workLen - BitVec.ofNat 64 wl.scratchOff).toNat =
      workLen.toNat - wl.scratchOff := by
    have hle : wl.scratchOff ≤ workLen.toNat := Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
    have hltScr : wl.scratchOff < 2 ^ 64 := Nat.lt_of_le_of_lt hle workLen.isLt
    rw [BitVec.toNat_sub_of_le
      (BitVec.le_def.mpr (by rw [bv64_ofNat_toNat_of_lt hltScr]; exact hle)),
      bv64_ofNat_toNat_of_lt hltScr]
  have hcapBv : ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (2 : Nat)).toNat =
      stkWs0.length := by
    rw [BitVec.toNat_ushiftRight, hremBv, Nat.shiftRight_eq_div_pow, hstk0Len]
  refine wp_jnz_err herr0 fun hcapGe4B => ?_
  have hcapGe4 : 4 ≤ stkWs0.length := by
    dsimp only [Arg.val] at hcapGe4B
    have : ¬ ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (2 : Nat)).toNat < 4 := by
      simpa [BitVec.ult] using hcapGe4B
    omega
  refine wp_ternary3_select 0 1 73#32 34#32 53#32 fun _ opAdd hopAdd => ?_
  dsimp only [Blocks.get_here]
  refine wp_ternary3_select 0 1 74#32 35#32 54#32 fun _ opSub hopSub => ?_
  dsimp only [Blocks.get_here]
  refine wp_ternary3_select 0 1 65#32 32#32 51#32 fun _ opNeg hopNeg => ?_
  dsimp only [Blocks.get_here]
  refine wp_ternary3_select 0 1 75#32 36#32 55#32 fun _ opMul hopMul => ?_
  dsimp only [Blocks.get_here]; change opAdd = crpOpAdd (nvAndProf >>> 32).toNat at hopAdd
  change opSub = crpOpSub (nvAndProf >>> 32).toNat at hopSub
  change opNeg = crpOpNeg (nvAndProf >>> 32).toNat at hopNeg
  change opMul = crpOpMul (nvAndProf >>> 32).toNat at hopMul; c0_hstraight
  refine wp_load_state_u64 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  c0_hstraight; rw [hstScr]
  let LoopInv := CrpLoopInv ⟨p, c⟩ (nvAndProf >>> 32).toNat
    (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
    insts (BitVec.setWidth 32 targetPair).toNat
    (if BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32 then none
     else some (BitVec.setWidth 32 (targetPair >>> 32)).toNat)
    stkWs0.length (workPtr + BitVec.ofNat 64 wl.scratchOff)
    (bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)
  refine wp_join_group LoopInv (fun _ ⟨sp0, rpos0, ⟨⟩⟩ mInit hInit => ?_) (fun _ hJinit => ?_)
  · dsimp only [Blocks.get_here]
    refine wp_loop_inv (ts := [i64, i64]) LoopInv (fun (_, rpos, ()) _ => rpos.toNat)
      (fun _ hJloop => by c0_hfast_nogrp_nobound; exact hJloop (sp0, rpos0, ()) mInit hInit)
      (fun _ ⟨sp, rpos, ⟨⟩⟩ ml hinvL ih => ?_)
    dsimp only [Blocks.get_here]
    rcases hinvL with ⟨stkWs, hstkLen, hspLe, hrposLe, hstkOk, hsem, hml⟩
    refine wp_join0_same (sp = 0#64 ∨ rpos = 0#64) (fun _ _ => ?_) (fun _ hJexit => ?_)
    · dsimp only [Blocks.get_here]; c0_hfast_nobound
      · subst sp rpos; change CrpStackSem _ _ _ _ _ _ 0 0 stkWs at hsem
        have hml1 : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs ⋆
            bytes workPtr ws.state.toBytes ⋆ Rrest ⋆
            (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) ml := by framecalc using hml
        exact hQ 1#64 ml (Or.inr rfl)
          (sep_cast (hRestore stkWs ml (hstkLen.trans hstk0Len) hml1) (by ac_rfl))
          (fun _ => crpRpnMatchesDag_of_sem_zero hnPos hsem)
      · exact hret0 stkWs ml hstkLen hml
      · exact hret0 stkWs ml hstkLen hml
    · c0_hstraight; refine wp_jnz_split' (fun hspPosB => ?_) (fun hsp0B => ?_)
      · c0_hstraight; refine wp_jnz_split' (fun hrposPosB => ?_) (fun hrpos0B => ?_)
        · have hspPos : 0 < sp.toNat := by
            dsimp only [Arg.val] at hspPosB; simpa [BitVec.ult] using hspPosB
          have hrposPos : 0 < rpos.toNat := by
            dsimp only [Arg.val] at hrposPosB; simpa [BitVec.ult] using hrposPosB
          have hsp'Nat := bv64_sub1_toNat hspPos; have hrpos'Nat := bv64_sub1_toNat hrposPos
          have hsp'Lt : (sp - (1 : Val i64)).toNat < stkWs.length := by omega
          have hrpos'Lt : (rpos - (1 : Val i64)).toNat < insts.length := by omega
          c0_hstraight; refine wp_load_u32_arr _ (sp - (1 : Val i64)).toNat hsp'Lt hml
            (by dsimp only [Arg.val]; exact u32_stk_addr _ _ (by omega)) ?_
          c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
          have hrposShl : ((rpos - (1 : Val i64)) <<< (OfNat.ofNat 3 : Nat)).toNat =
              8 * (rpos - (1 : Val i64)).toNat := by
            change ((rpos - (1 : Val i64)) <<< (3 : Nat)).toNat = _
            rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
          have hmCertL : (bytes certPtr cert ⋆
              (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs ⋆
               bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ F)) ml := by
            framecalc using hml
          refine ⟨certPtr, cert, rpnOff, _, hrpnPtr, hcertFit, by rw [hrposShl]; omega, hmCertL, ?_⟩
          rw [hrposShl, auxRd64_slice_i64 hrpnBnd hrpnBytes hrpos'Lt]
          rcases hstkOk _ hsp'Lt (by omega) with ⟨htidLt, htidSort⟩
          have hsp'Succ : (sp - (1 : Val i64)).toNat + 1 = sp.toNat := by omega
          have hrpos'Succ : (rpos - (1 : Val i64)).toNat + 1 = rpos.toNat := by omega
          c0_hstraight; refine wp_join_group
            (fun (spNext, ()) mNext => LoopInv (spNext, rpos - (1 : Val i64), ()) mNext)
            (fun _ ⟨spNext, ⟨⟩⟩ mNext hNext => by
              dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
              exact ih (spNext, rpos - (1 : Val i64), ()) mNext (by dsimp only; omega) hNext)
            (fun _ hJnext => ?_)
          c0_hstraight; refine wp_jnz_split' (fun hop0B => ?_) (fun _ => ?_)
          · have hop0 : (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64) = 0#64 :=
              of_decide_eq_true (by dsimp only [Arg.val] at hop0B; exact hop0B)
            c0_hstraight; refine wp_jnz_err (hret0 stkWs ml hstkLen hml) fun hargLtB => ?_
            have hargLt : (insts[(rpos - (1 : Val i64)).toNat] >>> 8).toNat <
                (nvAndProf &&& 0xFFFFFFFF#64).toNat := by
              dsimp only [Arg.val] at hargLtB; simpa [BitVec.ule] using hargLtB
            c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
            have hvmapIdx :
                (((1 : Val i64) + (insts[(rpos - (1 : Val i64)).toNat] >>> (OfNat.ofNat 8 : Nat)))
                  <<< (OfNat.ofNat 2 : Nat)).toNat =
                4 * (1 + (insts[(rpos - (1 : Val i64)).toNat] >>> 8).toNat) := by
              change ((1#64 + (insts[(rpos - (1 : Val i64)).toNat] >>> 8)) <<< (2 : Nat)).toNat = _
              have h1 : (1#64 + (insts[(rpos - (1 : Val i64)).toNat] >>> 8)).toNat =
                  1 + (insts[(rpos - (1 : Val i64)).toNat] >>> 8).toNat := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
            refine ⟨certPtr, cert, vmapOff, _, hvmapPtr, hcertFit,
              by rw [hvmapIdx]; omega, hmCertL, ?_⟩
            rw [hvmapIdx]; c0_hstraight
            refine wp_jnz_err (hret0 stkWs ml hstkLen hml) fun hvEqB => ?_
            have hvEq : auxRd32 cert
                (vmapOff + 4 * (1 + (insts[(rpos - (1 : Val i64)).toNat] >>> 8).toNat)) =
                BitVec.setWidth 64 (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt) :=
              bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hvEqB; exact hvEqB)
            c0_hfast_nogrp_nobound
            refine hJnext (sp - (1 : Val i64), ()) ml ⟨stkWs, hstkLen, by omega, by omega,
              fun k hk hlt => hstkOk k hk (by omega), ?_, hml⟩
            rw [← hsp'Succ, ← hrpos'Succ] at hsem
            exact crpStackSem_step_var hprofLe hsp'Lt hrpos'Lt hop0 hargLt hvEq hsem
          · refine wp_join_group
              (fun (spNext, ()) mNext => LoopInv (spNext, rpos - (1 : Val i64), ()) mNext)
              (fun _ ⟨spNext, ⟨⟩⟩ mNext hNext => by
                dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
                exact hJnext (spNext, ()) mNext hNext) (fun _ hJnext1 => ?_)
            c0_hstraight; refine wp_jnz_split' (fun hop1B => ?_) (fun _ => ?_)
            · have hop1 : (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64) = 1#64 :=
                of_decide_eq_true (by dsimp only [Arg.val] at hop1B; exact hop1B)
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hConst
              have harg56 :
                  (insts[(rpos - (1 : Val i64)).toNat] >>> (OfNat.ofNat 8 : Nat)).toNat <
                  2 ^ 56 := by
                change (insts[(rpos - (1 : Val i64)).toNat] >>> 8).toNat < 2 ^ 56
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                have := (insts[(rpos - (1 : Val i64)).toNat]).isLt; omega
              have hmIn0CertL : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
                  (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs ⋆
                   bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ F)) ml := by framecalc using hml
              refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
                hctx, htidLt, harg56, hprofLe, htidSort, hmIn0CertL, fun rc hrc01 hrcOk => ?_⟩
              c0_hstraight; refine wp_jnz_err (hret0 stkWs ml hstkLen hml) fun hrcNzB => ?_
              have hrc1 : rc = 1#64 := by
                rcases hrc01 with rfl | rfl
                · dsimp only [Arg.val] at hrcNzB; simp at hrcNzB
                · rfl
              c0_hfast_nogrp_nobound
              refine hJnext1 (sp - (1 : Val i64), ()) ml ⟨stkWs, hstkLen, by omega, by omega,
                fun k hk hlt => hstkOk k hk (by omega), ?_, hml⟩
              rw [← hsp'Succ, ← hrpos'Succ] at hsem
              exact crpStackSem_step_const hprofLe hsp'Lt hrpos'Lt hop1 (hrcOk hrc1) hsem
            · refine wp_join_group
                (fun (spNext, ()) mNext => LoopInv (spNext, rpos - (1 : Val i64), ()) mNext)
                (fun _ ⟨spNext, ⟨⟩⟩ mNext hNext => by
                  dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
                  exact hJnext1 (spNext, ()) mNext hNext) (fun _ hJnext2 => ?_)
              c0_hstraight; refine wp_jnz_split' (fun hop4B => ?_) (fun _ => ?_)
              · have hop4 : (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64) = 4#64 :=
                  of_decide_eq_true (by dsimp only [Arg.val] at hop4B; exact hop4B)
                c0_hstraight; refine wp_jnz_err (hret0 stkWs ml hstkLen hml) fun harg0B => ?_
                have harg0 : (insts[(rpos - (1 : Val i64)).toNat] >>> 8) = 0#64 :=
                  bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at harg0B; exact harg0B)
                have hw4 : (insts[(rpos - (1 : Val i64)).toNat]).toNat = 4 :=
                  word_eq_of_op_arg0 (by decide) hop4 harg0
                apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
                have htidRaw : (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat <
                    rawNodeBound true in0 cert := by
                  unfold rawNodeBound; simp only [↓reduceIte, ← hinv.2.2.1, ← hinv.2.2.2.1]
                  rw [← hinv.2.2.2.2.2.2.1, ← hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact htidLt
                have hmBufsL : (cpcBufs true in0Ptr in0 certPtr cert ⋆
                    (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs ⋆
                     bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ F)) ml := by
                  unfold cpcBufs; simp only [↓reduceIte]; framecalc using hml
                refine ⟨true, in0, cert, _, hdag, htidRaw, hmBufsL, ?_⟩
                obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag htidRaw hmBufsL
                let nr := rawNodeRec in0 cert (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat
                change (bytes (rawNodeAddr in0Ptr certPtr in0 cert _) nr.toBytes ⋆ Rnode)
                  ml at hmNode
                c0_hstraight; refine wp_load_bytes_off 8 rfl (by decide) hmNode
                  (congrArg (_ + ·) rfl) (by rw [nr.toBytes_length]; decide)
                  (by rw [nr.toBytes_length]; decide) nr.slice_op_ar ?_
                c0_hstraight; refine wp_jnz_err (hret0 stkWs ml hstkLen hml) fun hopArB => ?_
                have hopAr : nr.op_ar = (crpOpNeg (nvAndProf >>> 32).toNat ||| (1#32 <<< 16)) := by
                  rw [← hopNeg]
                  exact bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hopArB; exact hopArB)
                c0_hstraight; refine wp_jnz_err (hret0 stkWs ml hstkLen hml) fun _ => ?_
                refine wp_load_bytes_zero rfl (by decide) hmNode rfl
                  (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide)
                  nr.slice_a0 ?_
                refine wp_store_u32_arr _ (sp - (1 : Val i64)).toNat hsp'Lt hml
                  (by dsimp only [Arg.val]; exact u32_stk_addr _ _ (by omega)) fun m1 hm1 => ?_
                c0_hfast_nogrp_nobound
                rcases crp_neg_node_props hctx hprofLe htidLt htidSort hopAr with
                  ⟨hc0Lt, hc0Sort, hneg0, hneg1, hneg2⟩
                exact hJnext2 ((sp - (1 : Val i64)) + 1#64, ()) m1
                  (crpLoopInv_step_neg hprofLe hstkLen hspLe hrposLe hspPos hrposPos hstkOk
                    hsp'Lt hrpos'Lt hw4 hc0Lt hc0Sort hneg0 hneg1 hneg2 hsem hm1)
              · refine wp_join0_same
                  ((insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)).toNat = 2 ∨
                   (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)).toNat = 3 ∨
                   (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)).toNat = 5)
                  (fun _ hopC => ?_) (fun _ hJbin => ?_)
                · dsimp only [Blocks.get_here]; c0_hstraight
                  refine wp_jnz_err (hret0 stkWs ml hstkLen hml) fun harg0B => ?_
                  have harg0 : (insts[(rpos - (1 : Val i64)).toNat] >>> 8) = 0#64 :=
                    bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at harg0B; exact harg0B)
                  have hwOp : (insts[(rpos - (1 : Val i64)).toNat]).toNat =
                      (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)).toNat := by
                    have hlt256 : (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)).toNat
                        < 256 := by rcases hopC with h | h | h <;> omega
                    have hopEq : (insts[(rpos - (1 : Val i64)).toNat] &&& 0xFF#64) =
                        BitVec.ofNat 64
                          (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)).toNat := by
                      rw [BitVec.ofNat_toNat]; rfl
                    exact word_eq_of_op_arg0 hlt256 hopEq harg0
                  refine wp_ternary3_select 2 3 opAdd opSub opMul fun _ wantW hwant => ?_
                  dsimp only [Blocks.get_here]; rw [hopAdd, hopSub, hopMul] at hwant
                  change ((insts[(rpos - (1 : Val i64)).toNat] &&& 255#64).toNat = 2 ∨
                          (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64).toNat = 3 ∨
                          (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64).toNat = 5) at hopC
                  change wantW =
                    (if (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64).toNat = 2 then
                       crpOpAdd (nvAndProf >>> 32).toNat
                     else if (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64).toNat = 3 then
                       crpOpSub (nvAndProf >>> 32).toNat
                     else crpOpMul (nvAndProf >>> 32).toNat) at hwant
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBin
                  have hwantLt16 : wantW.toNat < 2 ^ 16 := by
                    rw [hwant]
                    rcases hopC with ho | ho | ho <;> rw [ho] <;>
                      rcases (by omega : (nvAndProf >>> 32).toNat = 0 ∨
                          (nvAndProf >>> 32).toNat = 1 ∨ (nvAndProf >>> 32).toNat = 2) with
                        hp | hp | hp <;> rw [hp] <;> decide
                  have hmIn0CertL : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
                      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs ⋆
                       bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ F)) ml := by framecalc using hml
                  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
                    hctx, htidLt, hwantLt16, hmIn0CertL, ?_⟩
                  c0_hstraight; refine wp_jnz_err (hret0 stkWs ml hstkLen hml) fun habGoodB => ?_
                  cases hbinEq : dagBinChildren? ⟨p, c⟩
                      (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat
                      (UInt16.ofNat wantW.toNat) with
                  | none =>
                    dsimp only [Arg.val] at habGoodB; rw [hbinEq] at habGoodB; simp at habGoodB
                  | some pair =>
                    rcases pair with ⟨c0, c1⟩; dsimp only; c0_hstraight
                    refine wp_jnz_err (hret0 stkWs ml hstkLen hml) fun hsp2CapB => ?_
                    have hsp'2 := bv64_sub1_add_toNat 2 hspPos (by omega)
                    have hsp2Cap : (sp - (1 : Val i64)).toNat + 2 ≤ stkWs0.length := by
                      dsimp only [Arg.val] at hsp2CapB
                      have hnot : ¬ ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (2 : Nat)).toNat
                          < ((sp - (1 : Val i64)) + 2#64).toNat := by
                        simpa [BitVec.ult] using hsp2CapB
                      rw [hcapBv, hsp'2] at hnot; omega
                    rcases unpack_packed_pair64 c0 c1 with ⟨habLo, habHi, _⟩
                    c0_hstraight; rw [habLo]
                    refine wp_store_u32_arr _ (sp - (1 : Val i64)).toNat hsp'Lt hml
                      (by dsimp only [Arg.val]; exact u32_stk_addr _ _ (by omega))
                      fun m1 hm1 => ?_
                    c0_hstraight; rw [habHi]; have hsp'1 := bv64_sub1_add_toNat 1 hspPos (by omega)
                    refine wp_store_u32_arr _ ((sp - (1 : Val i64)).toNat + 1)
                      (by simp [hstkLen]; omega) hm1
                      (by dsimp only [Arg.val]
                          have h1 : ((sp - (1 : Val i64)) + (1 : Val i64)).toNat =
                              (sp - (1 : Val i64)).toNat + 1 := by
                            change ((sp - (1 : Val i64)) + 1#64).toNat = _; omega
                          rw [u32_stk_addr _ ((sp - (1 : Val i64)) + (1 : Val i64))
                            (by rw [h1]; omega), h1])
                      fun m2 hm2 => ?_
                    c0_hfast_nogrp_nobound; rw [hwant] at hbinEq
                    rcases crp_bin_node_props hctx hprofLe hopC htidLt htidSort hbinEq with
                      ⟨hc0Lt, hc1Lt, hc0Sort, hc1Sort, hbin0, hbin1, hbin2⟩
                    exact hJnext2 ((sp - (1 : Val i64)) + 2#64, ()) m2
                      (crpLoopInv_step_bin hprofLe hopC hstkLen hrposLe hspPos hrposPos hsp2Cap
                        (by omega) hstkOk hsp'Lt hrpos'Lt hwOp hc0Lt hc1Lt hc0Sort hc1Sort
                        hbin0 hbin1 hbin2 hsem hm2)
                · c0_hstraight; refine wp_jnz_split' (fun h2B => ?_) (fun _ => ?_)
                  · c0_hfast_nogrp_nobound
                    have heq : (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)) = 2#64 :=
                      of_decide_eq_true (by dsimp only [Arg.val] at h2B; exact h2B)
                    exact hJbin (Or.inl (by rw [heq]; rfl))
                  · c0_hstraight; refine wp_jnz_split' (fun h3B => ?_) (fun _ => ?_)
                    · c0_hfast_nogrp_nobound
                      have heq : (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)) = 3#64 :=
                        of_decide_eq_true (by dsimp only [Arg.val] at h3B; exact h3B)
                      exact hJbin (Or.inr (Or.inl (by rw [heq]; rfl)))
                    · c0_hstraight; refine wp_jnz_split' (fun h5B => ?_) (fun _ => ?_)
                      · c0_hfast_nogrp_nobound
                        have heq : (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)) =
                            5#64 :=
                          of_decide_eq_true (by dsimp only [Arg.val] at h5B; exact h5B)
                        exact hJbin (Or.inr (Or.inr (by rw [heq]; rfl)))
                      · c0_hfast_nogrp_nobound; exact hret0 stkWs ml hstkLen hml
        · c0_hfast_nogrp_nobound
          have hr0 : rpos = 0#64 := by
            dsimp only [Arg.val] at hrpos0B
            have : ¬ 0 < rpos.toNat := by simpa [BitVec.ult] using hrpos0B
            exact BitVec.eq_of_toNat_eq (by change rpos.toNat = 0; omega)
          exact hJexit (Or.inr hr0)
      · c0_hfast_nogrp_nobound
        have hs0 : sp = 0#64 := by
          dsimp only [Arg.val] at hsp0B; have : ¬ 0 < sp.toNat := by simpa [BitVec.ult] using hsp0B
          exact BitVec.eq_of_toNat_eq (by change sp.toNat = 0; omega)
        exact hJexit (Or.inl hs0)
  · c0_hstraight
    refine wp_jnz_split' (fun ht2NoneB => ?_) (fun ht2SomeB => ?_)
    · have ht2None : (BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32) = true := by
        dsimp only [Arg.val] at ht2NoneB; exact beq_iff_eq.mpr (of_decide_eq_true ht2NoneB)
      c0_hstraight
      refine wp_store_u32_arr _ 0 (by omega) hmArr0
        (by dsimp only [Arg.val]; simp) fun m1 hm1 => ?_
      c0_hfast_nogrp_nobound
      exact hJinit (1#64, nInsts, ()) m1
        (crpLoopInv_init_single (by omega) hinstsLen ht2None ht1 ht1Sort hm1)
    · have ht2Some : (BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32) = false := by
        dsimp only [Arg.val] at ht2SomeB
        exact Bool.eq_false_iff.mpr fun h => of_decide_eq_false ht2SomeB (beq_iff_eq.mp h)
      rcases ht2Opt (BitVec.setWidth 32 (targetPair >>> 32)).toNat (by simp [ht2Some]) with
        ⟨ht2Lt, ht2Sort⟩
      c0_hstraight; refine wp_jnz_err herr0 fun hnGe3B => ?_
      have hnGe3 : 3 ≤ insts.length := by
        dsimp only [Arg.val] at hnGe3B
        have : ¬ nInsts.toNat < 3 := by simpa [BitVec.ult] using hnGe3B
        omega
      c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
      have hnm1 : (nInsts - (1 : Val i64)).toNat = insts.length - 1 := by
        rw [bv64_sub1_toNat (by omega), hinstsLen]
      have hnm1Shl : ((nInsts - (1 : Val i64)) <<< (OfNat.ofNat 3 : Nat)).toNat =
          8 * (insts.length - 1) := by
        change ((nInsts - (1 : Val i64)) <<< (3 : Nat)).toNat = _
        rw [BitVec.toNat_shiftLeft, hnm1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
      have hmCert0 : (bytes certPtr cert ⋆
          (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs0 ⋆
           bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ F)) m := by
        framecalc using hmCarved
      refine ⟨certPtr, cert, rpnOff, _, hrpnPtr, hcertFit, by rw [hnm1Shl]; omega, hmCert0, ?_⟩
      rw [hnm1Shl, auxRd64_slice_i64 hrpnBnd hrpnBytes (by omega)]; c0_hstraight
      refine wp_jnz_err herr0 fun hlast3B => ?_
      have hlast3 : insts[insts.length - 1]'(by omega) = 3#64 :=
        bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hlast3B; exact hlast3B)
      c0_hstraight
      refine wp_store_u32_arr _ 0 (by omega) hmArr0
        (by dsimp only [Arg.val]; simp) fun m1 hm1 => ?_
      c0_hstraight
      refine wp_store_u32_arr _ 1 (by simp; omega) hm1
        (by dsimp only [Arg.val]; rfl) fun m2 hm2 => ?_
      c0_hfast_nogrp_nobound
      exact hJinit (2#64, nInsts - (1 : Val i64), ()) m2
        (crpLoopInv_init_sub (by omega) hnPos hnm1 ht2Some hlast3 ht1 ht1Sort ht2Lt ht2Sort hm2)

#assert_std3 cpc_crp_match_rpn_wp

/-! ## 5. `cpc_crp_justify_item` WP Soundness -/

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
    have hbud'Nat := bv64_sub1_toNat hbudPos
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
