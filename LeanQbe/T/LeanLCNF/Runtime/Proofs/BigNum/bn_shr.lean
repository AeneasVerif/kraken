/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_shr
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
# WP Soundness Proof for `bn_shr` (`Runtime.Proofs.BigNum.bn_shr`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem bv64_testBit_lshr (v : BitVec 64) {bs r : Nat} :
    (v >>> bs).toNat.testBit r = if r + bs < 64 then v.toNat.testBit (bs + r) else false := by
  rw [BitVec.toNat_ushiftRight, Nat.testBit_shiftRight]
  by_cases hlt : r + bs < 64
  · simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    exact nat_testBit_false_of_lt (Nat.lt_of_lt_of_le v.isLt
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt (Nat.add_comm r bs ▸ hlt))))

private theorem bv64_testBit_shl_sub (v : BitVec 64) {bs r : Nat} (hbsLt : bs < 64)
    (hrLt : r < 64) :
    (v <<< (64 - bs)).toNat.testBit r =
      if r + bs < 64 then false else v.toNat.testBit (r + bs - 64) := by
  rw [BitVec.toNat_shiftLeft, Nat.testBit_mod_two_pow, decide_eq_true hrLt, Bool.true_and,
    Nat.testBit_shiftLeft]
  by_cases hlt : r + bs < 64
  · have hnot : ¬ (64 - bs ≤ r) := by omega
    simp only [hlt, ↓reduceIte, decide_eq_false hnot, Bool.false_and]
  · have hge : 64 - bs ≤ r := by omega
    simp only [hlt, ↓reduceIte, decide_eq_true hge, Bool.true_and,
      show r - (64 - bs) = r + bs - 64 by omega]

private theorem shr_limbs_eq_of_lim (aXs outXs' : List (BitVec 64)) (na ws bs nres : Nat)
    (hbsLt : bs < 64) (hwsLt : ws < na) (hnres : nres = na - ws)
    (hna : na ≤ aXs.length) (hnout : nres ≤ outXs'.length)
    (hlast : outXs'[nres - 1]'(by omega) = (aXs[na - 1]'(by omega)) >>> bs)
    (hinit : ∀ j (hj : j + 1 < nres),
      outXs'[j]'(by omega) =
        ((aXs[ws + j]'(by omega)) >>> bs) ||| ((aXs[ws + j + 1]'(by omega)) <<< (64 - bs))) :
    limbsVal (outXs'.take nres) = limbsVal (aXs.take na) >>> (64 * ws + bs) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight, limbsVal_take_testBit _ hnout, limbsVal_take_testBit _ hna]
  have hrLt : k % 64 < 64 := Nat.mod_lt _ (by decide)
  by_cases hj : k / 64 < nres
  · simp only [hj, ↓reduceDIte]
    by_cases hj1 : k / 64 + 1 < nres
    · rw [hinit (k / 64) hj1, BitVec.toNat_or, Nat.testBit_or,
        bv64_testBit_lshr, bv64_testBit_shl_sub _ hbsLt hrLt]
      by_cases hrb : k % 64 + bs < 64
      · simp only [hrb, ↓reduceIte, Bool.or_false,
          show (64 * ws + bs + k) / 64 = ws + k / 64 by omega,
          show (64 * ws + bs + k) % 64 = bs + k % 64 by omega,
          show ws + k / 64 < na by omega, ↓reduceDIte]
      · simp only [hrb, ↓reduceIte, Bool.false_or,
          show (64 * ws + bs + k) / 64 = ws + (k / 64) + 1 by omega,
          show (64 * ws + bs + k) % 64 = k % 64 + bs - 64 by omega,
          show ws + (k / 64) + 1 < na by omega, ↓reduceDIte]
    · simp only [show k / 64 = nres - 1 by omega]
      rw [hlast, bv64_testBit_lshr]
      by_cases hrb : k % 64 + bs < 64
      · simp only [hrb, ↓reduceIte,
          show (64 * ws + bs + k) / 64 = na - 1 by omega,
          show (64 * ws + bs + k) % 64 = bs + k % 64 by omega,
          show na - 1 < na by omega, ↓reduceDIte]
      · simp only [hrb, ↓reduceIte, show ¬ (64 * ws + bs + k) / 64 < na by omega, ↓reduceDIte]
  · simp only [hj, ↓reduceDIte, show ¬ (64 * ws + bs + k) / 64 < na by omega]

/-- WP soundness proof for `bn_shr` against `bnShrSpec`. -/
public theorem bn_shr_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, bnShrSpec xs m Q X → Func.wp Γ bn_shr_body xs m Q X := by
  intro ⟨a, na, ws, bs, out, ⟨⟩⟩ m Q X ⟨aXs, outXs, R, hna, hbs, houtOr, hm, hQ⟩
  have haLenMax : aXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (sep_cast hm (sep_assoc _ _ _))
  have hoLenMax : outXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (sep_pick2_3 hm)
  unfold Func.wp bn_shr_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hleWs : na.toNat ≤ ws.toNat := by assumption
        have hltPow : limbsVal (aXs.take na.toNat) < 2 ^ (64 * ws.toNat + bs.toNat) :=
          Nat.lt_of_lt_of_le (limbsVal_take_lt_pow aXs na.toNat)
            (Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.mul_le_mul_left 64 hleWs)
              (Nat.le_add_right _ _)))
        have hres0 : limbsVal (aXs.take na.toNat) >>> (64 * ws.toNat + bs.toNat) = 0 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hltPow]
        rw [hres0] at hQ
        exact hQ outXs m rfl (by simp [limbLenNat]) (by simp [limbLenNat]) hm
    · ftactic =>
        have hwsLtNa : ws.toNat < na.toNat := Nat.lt_of_not_le (by assumption)
        let nres := na.toNat - ws.toNat
        have hnresLeOut : nres ≤ outXs.length := by rcases houtOr with hle | hle <;> omega
        have hnresLt64 : nres < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) na.isLt
        have hsubEq : (na - ws).toNat = nres := BitVec.toNat_sub_of_le (Nat.le_of_lt hwsLtNa)
        have hbs0 : bs = 0#64 := by assumption
        dsimp only
        have hsp := array64_split2 a aXs ws.toNat (Nat.le_trans (Nat.le_of_lt hwsLtNa) hna)
        rw [← bv64_mul8_eq] at hsp
        have hmSplit : (array64 out outXs ⋆ array64 (a + 8 * ws) (aXs.drop ws.toNat) ⋆
            (array64 a (aXs.take ws.toNat) ⋆ R)) m := by
          rw [hsp] at hm; exact sep_ac hm
        refine bn_copy_call_wp hCopy (by rw [hsubEq]; exact hnresLeOut)
          (by rw [hsubEq, List.length_drop]; exact Nat.sub_le_sub_right hna _) hmSplit
          fun m1 hm1 => ?_
        rw [hsubEq] at hm1
        let out1 := (aXs.drop ws.toNat).take nres ++ outXs.drop nres
        have hout1Len : out1.length = outXs.length := by
          dsimp [out1]; simp [List.length_take, List.length_drop]; omega
        have hmRestored : (array64 out out1 ⋆ (array64 a aXs ⋆ R)) m1 := by
          have hjoin : (array64 a (aXs.take ws.toNat) ⋆
              array64 (a + 8 * ws) (aXs.drop ws.toNat) ⋆
              (array64 out out1 ⋆ R)) m1 := sep_ac hm1
          rw [← sep_assoc, ← hsp] at hjoin
          exact sep_ac hjoin
        have hout1Val : limbsVal (out1.take nres) =
            limbsVal (aXs.take na.toNat) >>> (64 * ws.toNat + bs.toNat) := by
          have hout1Take : out1.take nres = (aXs.drop ws.toNat).take nres := by
            dsimp [out1]
            rw [List.take_append_of_le_length (by simp [List.length_drop]; omega),
              List.take_take, Nat.min_self]
          have haSplit : aXs.take na.toNat =
              aXs.take ws.toNat ++ (aXs.drop ws.toNat).take nres := by
            rw [show na.toNat = ws.toNat + nres by dsimp [nres]; omega, List.take_add]
          have haApp := congrArg limbsVal haSplit
          rw [limbsVal_append, List.length_take_of_le (Nat.le_trans (Nat.le_of_lt hwsLtNa) hna)]
            at haApp
          rw [hout1Take, show bs.toNat = 0 by simp [hbs0], Nat.add_zero,
            Nat.shiftRight_eq_div_pow, haApp, Nat.add_comm (limbsVal (aXs.take ws.toNat)),
            Nat.mul_add_div (Nat.two_pow_pos _),
            Nat.div_eq_of_lt (limbsVal_take_lt_pow aXs ws.toNat), Nat.add_zero]
        rw [← bv64_ofNat_toNat (na - ws), hsubEq]
        exact bn_trim_tail_wp hTrim hnresLt64 (hout1Len.symm ▸ hnresLeOut) hmRestored
          hout1Val fun hLenLe hTakeEq =>
            hQ out1 m1 hout1Len (hout1Len ▸ hLenLe) hTakeEq (sep_unpick2_3 hmRestored)
    · ftactic =>
        have hwsLtNa : ws.toNat < na.toNat := Nat.lt_of_not_le (by assumption)
        let nres := na.toNat - ws.toNat
        have hnresPos : 0 < nres := Nat.sub_pos_of_lt hwsLtNa
        have hnresLeOut : nres ≤ outXs.length := by rcases houtOr with hle | hle <;> omega
        have hnresLt64 : nres < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) na.isLt
        have hsubEq : (na - ws).toNat = nres := BitVec.toNat_sub_of_le (Nat.le_of_lt hwsLtNa)
        have hmodR : (2 ^ 64 - ws.toNat + na.toNat) % 2 ^ 64 = nres :=
          (BitVec.toNat_sub na ws).symm.trans hsubEq
        have hbsPos : 0 < bs.toNat := bv64_pos_of_ne_zero (by assumption)
        have hbsMod : bs.toNat % 64 = bs.toNat := Nat.mod_eq_of_lt hbs
        have hsub64Mod : (64#64 - bs).toNat % 64 = 64 - bs.toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hbs))]
          exact Nat.mod_eq_of_lt (Nat.sub_lt (by decide) hbsPos)
        refine wp_cursor_up_loop 0 (nres - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hnresLt64)
          (α := List (BitVec 64))
          (fun iNat outXs' mL => outXs'.length = outXs.length ∧
            (∀ j (hj : j < iNat) (hja : ws.toNat + j + 1 < aXs.length)
              (hjo : j < outXs'.length), outXs'[j]'hjo =
                ((aXs[ws.toNat + j]'(Nat.lt_of_succ_lt hja)) >>> bs.toNat) |||
                  ((aXs[ws.toNat + j + 1]'hja) <<< (64 - bs.toNat))) ∧
            (array64 out outXs' ⋆ (array64 a aXs ⋆ R)) mL)
          (fun J hJ => by
            sym =>
              fsteps
              ftactic =>
                exact hJ outXs m (Nat.zero_le _)
                  ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _), sep_pick2_3 hm⟩)
          ?_
        intro J iNat outXs' mL hiLe hiLt64 _ ⟨hlenOut', hShrInv, hmL⟩ hRec
        have hmodL : (iNat + (1 : BitVec 64).toNat) % 2 ^ 64 = iNat + 1 :=
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
            (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hiLe (Nat.sub_lt hnresPos Nat.one_pos)))
            hnresLt64)
        dsimp only [Blocks.get_here]
        sym =>
          fsteps
          · tactic =>
              rename_i hc mPost pk hpk_eq _ hmPost
              have hi1Lt : iNat + 1 < nres := by rwa [hmodL, hmodR] at hc
              subst hpk_eq
              simp only [hbsMod, hsub64Mod] at hmPost
              refine hRec _ mPost (Nat.le_sub_one_of_lt hi1Lt)
                ⟨by simp [hlenOut'], fun j hj hja hjOut => ?_, hmPost⟩
              by_cases hjEq : j = iNat
              · subst hjEq; rw [List.getElem_set_self]
              · rw [List.getElem_set_ne (Ne.symm hjEq)]
                exact hShrInv j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjEq) hja
                  (by rw [List.length_set] at hjOut; exact hjOut)
          · tactic =>
              rename_i hc mPost pk hpk_eq _ hmPost
              have hnotLt : ¬ iNat + 1 < nres := by rwa [hmodL, hmodR] at hc
              have hiEqLast : iNat + 1 = nres := by omega
              subst hpk_eq
              simp only [hbsMod] at hmPost
              let out2 := outXs'.set (nres - 1) ((aXs[na.toNat - 1]'(by omega)) >>> bs.toNat)
              have hout2Len : out2.length = outXs.length := by simp [out2, hlenOut']
              have hout2Val : limbsVal (out2.take nres) =
                  limbsVal (aXs.take na.toNat) >>> (64 * ws.toNat + bs.toNat) :=
                shr_limbs_eq_of_lim aXs out2 na.toNat ws.toNat bs.toNat nres hbs
                  hwsLtNa rfl hna (hout2Len.symm ▸ hnresLeOut)
                  (by dsimp [out2]; rw [List.getElem_set_self])
                  fun j hj => by
                    dsimp [out2]; rw [List.getElem_set_ne (by omega)]
                    exact hShrInv j (by omega) (by dsimp [nres] at *; omega) (by omega)
              rw [← bv64_ofNat_toNat (na - ws), hsubEq]
              exact bn_trim_tail_wp hTrim hnresLt64 (hout2Len.symm ▸ hnresLeOut)
                hmPost hout2Val fun hLenLe hTakeEq =>
                  hQ out2 mPost hout2Len (hout2Len ▸ hLenLe) hTakeEq (sep_unpick2_3 hmPost)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
