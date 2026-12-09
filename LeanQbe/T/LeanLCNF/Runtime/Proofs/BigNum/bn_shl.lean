/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_shl
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_zero
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_copy
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr

/-!
# WP Soundness Proof for `bn_shl` (`Runtime.Proofs.BigNum.bn_shl`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem shl_inv_step {outP aP ws i bs w carry carryNext ld : Nat}
    (hInv : outP + 2 ^ (64 * (ws + i)) * carry = aP <<< (64 * ws + bs))
    (hStep : w + 2 ^ 64 * carryNext = ld * 2 ^ bs + carry) :
    (outP + 2 ^ (64 * (ws + i)) * w) + 2 ^ (64 * (ws + (i + 1))) * carryNext =
      (aP + 2 ^ (64 * i) * ld) <<< (64 * ws + bs) := by
  have hp1 : 2 ^ (64 * (ws + (i + 1))) = 2 ^ (64 * (ws + i)) * 2 ^ 64 := by
    rw [show 64 * (ws + (i + 1)) = 64 * (ws + i) + 64 by omega, Nat.pow_add]
  have hp2 : 2 ^ (64 * (ws + i)) * 2 ^ bs = 2 ^ (64 * i) * 2 ^ (64 * ws + bs) := by
    rw [Nat.mul_add, Nat.pow_add, Nat.pow_add]; ac_rfl
  simp only [Nat.shiftLeft_eq] at hInv ⊢
  calc (outP + 2 ^ (64 * (ws + i)) * w) + 2 ^ (64 * (ws + (i + 1))) * carryNext
    _ = outP + 2 ^ (64 * (ws + i)) * (w + 2 ^ 64 * carryNext) := by
        rw [hp1, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
    _ = (outP + 2 ^ (64 * (ws + i)) * carry) + (2 ^ (64 * (ws + i)) * 2 ^ bs) * ld := by
        rw [hStep, Nat.mul_add]; ac_rfl
    _ = (aP + 2 ^ (64 * i) * ld) * 2 ^ (64 * ws + bs) := by
        rw [hInv, hp2, Nat.add_mul]; ac_rfl

/-- WP soundness proof for `bn_shl` against `bnShlSpec`. -/
public theorem bn_shl_wp (Γ : Env) (hZero : Γ.Has "bn_zero" bnZeroSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, bnShlSpec xs m Q X → Func.wp Γ bn_shl_body xs m Q X := by
  intro ⟨a, na, ws, bs, out, ⟨⟩⟩ m Q X ⟨aXs, outXs, R, hna, hbs, houtOr, hbound, hm, hQ⟩
  have haLenMax : aXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (sep_cast hm (sep_assoc _ _ _))
  have hoLenMax : outXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (sep_pick2_3 hm)
  unfold Func.wp bn_shl_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hna0 : na = 0#64 := by assumption
        have hres0 : limbsVal (aXs.take na.toNat) <<< (64 * ws.toNat + bs.toNat) = 0 := by
          simp [hna0]
        rw [hres0] at hQ
        exact hQ outXs m rfl (by simp [limbLenNat]) (by simp [limbLenNat]) hm
    · tactic =>
        have hnaPos : 0 < na.toNat := bv64_pos_of_ne_zero (by assumption)
        have houtLe : ws.toNat + na.toNat + 1 ≤ outXs.length := by
          rcases houtOr with h0 | hle
          · exact absurd h0 (Nat.ne_of_gt hnaPos)
          · exact hle
        have hwsLe : ws.toNat ≤ outXs.length :=
          Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) houtLe
        refine bn_zero_call_wp hZero hwsLe (sep_pick2_3 hm) fun m0 hm0 => ?_
        let out0 := List.replicate ws.toNat 0#64 ++ outXs.drop ws.toNat
        have hout0Len : out0.length = outXs.length := by
          dsimp [out0]; rw [List.length_append, List.length_replicate, List.length_drop,
            Nat.add_sub_of_le hwsLe]
        have hwsnaEq : (ws + na).toNat = ws.toNat + na.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_succ_self _) hbound)]
        have hwsna1Eq : (ws + na + 1).toNat = ws.toNat + na.toNat + 1 := by
          rw [BitVec.toNat_add, hwsnaEq, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt hbound]
        sym =>
          fsteps_nogrp
          · tactic =>
              have hbs0 : bs = 0#64 := by assumption
              dsimp only
              have hsp := array64_split2 out out0 ws.toNat (hout0Len.symm ▸ hwsLe)
              rw [← bv64_mul8_eq] at hsp
              have hmSplit : (array64 (out + 8 * ws) (out0.drop ws.toNat) ⋆
                  array64 a aXs ⋆ (array64 out (out0.take ws.toNat) ⋆ R)) m0 := by
                rw [hsp] at hm0; exact sep_ac hm0
              refine bn_copy_call_wp hCopy (by rw [List.length_drop, hout0Len]; omega)
                hna hmSplit fun m1 hm1 => ?_
              let dstTail := aXs.take na.toNat ++ (out0.drop ws.toNat).drop na.toNat
              let out1 := out0.take ws.toNat ++ dstTail
              have hout1Len : out1.length = outXs.length := by
                dsimp [out1, dstTail]; simp [List.length_take, List.length_drop, hout0Len]; omega
              have hmJoined : (array64 out out1 ⋆ (array64 a aXs ⋆ R)) m1 := by
                have hlenWs : (out0.take ws.toNat).length = ws.toNat :=
                  List.length_take_of_le (hout0Len.symm ▸ hwsLe)
                have happ := array64_append out (out0.take ws.toNat) dstTail
                rw [hlenWs, ← bv64_mul8_eq] at happ
                have hm1' : ((array64 out (out0.take ws.toNat) ⋆
                    array64 (out + 8 * ws) dstTail) ⋆ (array64 a aXs ⋆ R)) m1 := sep_ac hm1
                rwa [← happ] at hm1'
              have hout1LenMax : out1.length ≤ 2 ^ 61 := hout1Len.symm ▸ hoLenMax
              clear hm1 hmSplit
              sym =>
                fsteps
                tactic =>
                  rename_i mPost pk hpk_eq _ hmPost
                  rw [hpk_eq, Nat.add_comm na.toNat ws.toNat] at hmPost
                  let out2 := out1.set (ws.toNat + na.toNat) 0#64
                  have hout2Val : limbsVal (out2.take (ws.toNat + na.toNat + 1)) =
                      limbsVal (aXs.take na.toNat) <<< (64 * ws.toNat + bs.toNat) := by
                    dsimp [out2]
                    rw [limbsVal_take_set_succ out1 0#64 (by rw [hout1Len]; omega),
                      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]
                    have hout0Take : out0.take ws.toNat = List.replicate ws.toNat 0#64 := by
                      dsimp [out0]
                      rw [List.take_append_of_le_length (by simp), List.take_replicate,
                        Nat.min_self]
                    have hout1Take : out1.take (ws.toNat + na.toNat) =
                        List.replicate ws.toNat 0#64 ++ aXs.take na.toNat := by
                      dsimp [out1, dstTail]
                      rw [hout0Take, List.take_append, List.take_of_length_le (by simp),
                        List.length_replicate,
                        show ws.toNat + na.toNat - ws.toNat = na.toNat by omega,
                        List.take_append, List.take_of_length_le
                          (by rw [List.length_take_of_le hna]; exact Nat.le_refl _),
                        List.length_take_of_le hna, Nat.sub_self, List.take_zero, List.append_nil]
                    rw [hout1Take, limbsVal_append, limbsVal_replicate_zero, Nat.zero_add,
                      List.length_replicate, show bs.toNat = 0 by simp [hbs0], Nat.add_zero,
                      Nat.shiftLeft_eq, Nat.mul_comm]
                  dsimp only
                  rw [← bv64_ofNat_toNat (ws + na + 1), hwsna1Eq]
                  exact bn_trim_tail_wp hTrim hbound (by simp [hout1Len, houtLe])
                    hmPost hout2Val fun hLenLe hTakeEq =>
                      hQ out2 mPost (by simp [out2, hout1Len])
                        (by rw [List.length_set, hout1Len] at hLenLe; exact hLenLe)
                        hTakeEq (sep_unpick2_3 hmPost)
          · tactic =>
              have hbsPos : 0 < bs.toNat := bv64_pos_of_ne_zero (by assumption)
              have hbsMod : bs.toNat % 64 = bs.toNat := Nat.mod_eq_of_lt hbs
              have hsub64Nat : (64#64 - bs).toNat = 64 - bs.toNat :=
                BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hbs))
              have hsub64Mod : (64 - bs).toNat % 64 = 64 - bs.toNat := by
                rw [show (64 : BitVec 64) - bs = 64#64 - bs from rfl, hsub64Nat]
                exact Nat.mod_eq_of_lt (Nat.sub_lt (by decide) hbsPos)
              refine wp_pair_up_loop 0 na.toNat na.isLt (α := List (BitVec 64))
                (fun iNat carry outXs' mL => outXs'.length = outXs.length ∧
                  carry.toNat < 2 ^ bs.toNat ∧
                  limbsVal (outXs'.take (ws.toNat + iNat)) +
                      2 ^ (64 * (ws.toNat + iNat)) * carry.toNat =
                    limbsVal (aXs.take iNat) <<< (64 * ws.toNat + bs.toNat) ∧
                  (array64 out outXs' ⋆ (array64 a aXs ⋆ R)) mL)
                (fun J hJ => by
                  sym =>
                    fsteps
                    tactic =>
                      refine hJ 0#64 out0 m0 (Nat.zero_le _)
                        ⟨hout0Len, Nat.two_pow_pos _, ?_, hm0⟩
                      have htake0 : out0.take ws.toNat = List.replicate ws.toNat 0#64 := by
                        dsimp [out0]
                        rw [List.take_append_of_le_length (by simp), List.take_replicate,
                          Nat.min_self]
                      rw [Nat.add_zero, htake0, limbsVal_replicate_zero, limbsVal_take_zero]
                      simp)
                ?_
              intro J iNat carry outXs' mL hiLe _ hiToNat
                ⟨hlenOut', hcarryLt, hShlInv, hmL⟩ hRec
              dsimp only [Blocks.get_here]
              sym =>
                fsteps
                · tactic =>
                    have hltNa : iNat < na.toNat :=
                      hiToNat ▸ (by assumption : (BitVec.ofNat 64 iNat).toNat < na.toNat)
                    let ld := aXs[iNat]'(Nat.lt_of_lt_of_le hltNa hna)
                    let w := (ld <<< bs) ||| carry
                    let carryNext := ld >>> (64#64 - bs)
                    have hstep := shl_step_nat ld bs carry hbs hcarryLt
                    rename_i mPost pk hpk_eq _ hmPost
                    rw [hpk_eq] at hmPost
                    simp only [hbsMod] at hmPost
                    rw [← BitVec.shiftLeft_eq'] at hmPost
                    simp only [hsub64Mod, ← hsub64Nat, ← BitVec.ushiftRight_eq']
                    refine hRec carryNext (outXs'.set (ws.toNat + iNat) w) mPost hltNa
                      ⟨by simp [hlenOut'], hstep.2, ?_, hmPost⟩
                    rw [show ws.toNat + (iNat + 1) = (ws.toNat + iNat) + 1 from rfl,
                      limbsVal_take_set_succ outXs' w (by omega),
                      limbsVal_take_succ (Nat.lt_of_lt_of_le hltNa hna)]
                    exact shl_inv_step hShlInv hstep.1
                · tactic =>
                    rename_i mPost pk hpk_eq _ hmPost
                    have hiEqNa : iNat = na.toNat := Nat.le_antisymm hiLe (Nat.le_of_not_lt
                      (hiToNat ▸ (by assumption : ¬ (BitVec.ofNat 64 iNat).toNat < na.toNat)))
                    subst hiEqNa
                    rw [hpk_eq, Nat.add_comm na.toNat ws.toNat] at hmPost
                    let out2 := outXs'.set (ws.toNat + na.toNat) carry
                    have hout2Len : out2.length = outXs.length := by simp [out2, hlenOut']
                    have hout2Val : limbsVal (out2.take (ws.toNat + na.toNat + 1)) =
                        limbsVal (aXs.take na.toNat) <<< (64 * ws.toNat + bs.toNat) := by
                      dsimp [out2]
                      rw [limbsVal_take_set_succ outXs' carry (by omega), hShlInv]
                    dsimp only
                    rw [← bv64_ofNat_toNat (ws + na + 1), hwsna1Eq]
                    exact bn_trim_tail_wp hTrim hbound (hout2Len.symm ▸ houtLe)
                      hmPost hout2Val fun hLenLe hTakeEq =>
                        hQ out2 mPost hout2Len (hout2Len ▸ hLenLe)
                          hTakeEq (sep_unpick2_3 hmPost)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
