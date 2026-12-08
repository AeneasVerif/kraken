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

private theorem shr_limbs_eq_of_lim (aXs outXs' : List (BitVec 64)) (na ws bs nres : Nat)
    (hbsLt : bs < 64) (hwsLt : ws < na) (hnres : nres = na - ws)
    (hna : na ≤ aXs.length) (hnout : nres ≤ outXs'.length)
    (hlast : outXs'[nres - 1]'(by omega) = (aXs[ws + (nres - 1)]'(by omega)) >>> bs)
    (hinit : ∀ j (hj : j + 1 < nres),
      outXs'[j]'(by omega) =
        ((aXs[ws + j]'(by omega)) >>> bs) ||| ((aXs[ws + j + 1]'(by omega)) <<< (64 - bs))) :
    limbsVal (outXs'.take nres) = limbsVal (aXs.take na) >>> (64 * ws + bs) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight, limbsVal_take_testBit _ hnout, limbsVal_take_testBit _ hna]
  let j := k / 64
  let r := k % 64
  have hrLt : r < 64 := Nat.mod_lt _ (by omega)
  by_cases hj : j < nres
  · have hj' : k / 64 < nres := hj
    simp only [hj', ↓reduceDIte]
    have bitR_lshr : ∀ (v : BitVec 64), (v >>> bs).toNat.testBit r =
        if r + bs < 64 then v.toNat.testBit (bs + r) else false := by
      intro v
      rw [BitVec.toNat_ushiftRight, Nat.testBit_shiftRight]
      by_cases hlt : r + bs < 64
      · simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        exact nat_testBit_false_of_lt
          (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    have bitR_shl : ∀ (v : BitVec 64), (v <<< (64 - bs)).toNat.testBit r =
        if r + bs < 64 then false else v.toNat.testBit (r + bs - 64) := by
      intro v
      rw [BitVec.toNat_shiftLeft, Nat.testBit_mod_two_pow,
          show decide (r < 64) = true by exact decide_eq_true hrLt, Bool.true_and,
          Nat.testBit_shiftLeft]
      by_cases hlt : r + bs < 64
      · have hnot : ¬ (64 - bs ≤ r) := by omega
        simp only [hlt, ↓reduceIte, decide_eq_false hnot, Bool.false_and]
      · have hge : 64 - bs ≤ r := by omega
        have hsub : r - (64 - bs) = r + bs - 64 := by omega
        simp only [hlt, ↓reduceIte, decide_eq_true hge, Bool.true_and, hsub]
    by_cases hj1 : j + 1 < nres
    · rw [hinit j hj1, BitVec.toNat_or, Nat.testBit_or, bitR_lshr, bitR_shl]
      by_cases hrb : r + bs < 64
      · simp only [hrb, ↓reduceIte, Bool.or_false]
        have hdiv : (64 * ws + bs + k) / 64 = ws + j := by omega
        have hmod : (64 * ws + bs + k) % 64 = bs + r := by omega
        have hltNa : ws + j < na := by omega
        simp only [hdiv, hmod, hltNa, ↓reduceDIte]
      · simp only [hrb, ↓reduceIte, Bool.false_or]
        have hdiv : (64 * ws + bs + k) / 64 = ws + j + 1 := by omega
        have hmod : (64 * ws + bs + k) % 64 = r + bs - 64 := by omega
        have hltNa : ws + j + 1 < na := by omega
        simp only [hdiv, hmod, hltNa, ↓reduceDIte]
    · have hjEq : k / 64 = nres - 1 := by omega
      simp only [hjEq]
      rw [hlast, bitR_lshr]
      by_cases hrb : r + bs < 64
      · simp only [hrb, ↓reduceIte]
        have hdiv : (64 * ws + bs + k) / 64 = ws + (nres - 1) := by omega
        have hmod : (64 * ws + bs + k) % 64 = bs + r := by omega
        have hltNa : ws + (nres - 1) < na := by omega
        simp only [hdiv, hmod, hltNa, ↓reduceDIte]
      · simp only [hrb, ↓reduceIte]
        have hgeNa : ¬ (64 * ws + bs + k) / 64 < na := by omega
        simp only [hgeNa, ↓reduceDIte]
  · have hj' : ¬ k / 64 < nres := hj
    simp only [hj', ↓reduceDIte]
    have hgeNa : ¬ (64 * ws + bs + k) / 64 < na := by omega
    simp only [hgeNa, ↓reduceDIte]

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
    · tactic =>
        have hleWs : na.toNat ≤ ws.toNat := by bv_omega
        have hltPow : limbsVal (aXs.take na.toNat) < 2 ^ (64 * ws.toNat + bs.toNat) :=
          Nat.lt_of_lt_of_le (limbsVal_take_lt_pow aXs na.toNat)
            (Nat.pow_le_pow_right (by omega) (by omega))
        have hres0 : limbsVal (aXs.take na.toNat) >>> (64 * ws.toNat + bs.toNat) = 0 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hltPow]
        rw [hres0] at hQ
        exact hQ outXs m rfl (by simp [limbLenNat]) (by simp [limbLenNat]) hm
    · tactic =>
        have hwsLtNa : ws.toNat < na.toNat := by bv_omega
        let nres := na.toNat - ws.toNat
        have hnresPos : 0 < nres := by dsimp [nres]; omega
        have hnresLeOut : nres ≤ outXs.length := by rcases houtOr with hle | hle <;> omega
        have hnresLt64 : nres < 2 ^ 64 := by dsimp [nres]; omega
        have hsubEq : (na - ws).toNat = nres := BitVec.toNat_sub_of_le (Nat.le_of_lt hwsLtNa)
        have hbs0 : bs = 0#64 := by assumption
        dsimp only
        have hsp := array64_split2 a aXs ws.toNat (by omega)
        rw [← bv64_mul8_eq] at hsp
        have hmSplit : (array64 out outXs ⋆ array64 (a + 8 * ws) (aXs.drop ws.toNat) ⋆
            (array64 a (aXs.take ws.toNat) ⋆ R)) m := by
          rw [hsp] at hm; exact sep_ac hm
        refine bn_copy_call_wp hCopy (by rw [hsubEq]; exact hnresLeOut)
          (by rw [hsubEq, List.length_drop]; dsimp [nres]; omega) hmSplit fun m1 hm1 => ?_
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
          rw [limbsVal_append, List.length_take_of_le (by omega)] at haApp
          rw [hout1Take, show bs.toNat = 0 by simp [hbs0], Nat.add_zero,
            Nat.shiftRight_eq_div_pow, haApp, Nat.add_comm (limbsVal (aXs.take ws.toNat)),
            Nat.mul_add_div (Nat.two_pow_pos _),
            Nat.div_eq_of_lt (limbsVal_take_lt_pow aXs ws.toNat), Nat.add_zero]
        rw [← bv64_ofNat_toNat (na - ws), hsubEq]
        exact bn_trim_tail_wp hTrim hnresLt64 (by rw [hout1Len]; exact hnresLeOut) hmRestored
          hout1Val fun hLenLe hTakeEq =>
            hQ out1 m1 hout1Len (by rw [hout1Len] at hLenLe; exact hLenLe)
              hTakeEq (sep_unpick2_3 hmRestored)
    · tactic =>
              have hwsLtNa : ws.toNat < na.toNat := by bv_omega
              let nres := na.toNat - ws.toNat
              have hnresPos : 0 < nres := by dsimp [nres]; omega
              have hnresLeOut : nres ≤ outXs.length := by rcases houtOr with hle | hle <;> omega
              have hnresLt64 : nres < 2 ^ 64 := by dsimp [nres]; omega
              have hsubEq : (na - ws).toNat = nres :=
                BitVec.toNat_sub_of_le (Nat.le_of_lt hwsLtNa)
              have hbsPos : 0 < bs.toNat := by bv_omega
              have hbsMod : bs.toNat % 64 = bs.toNat := Nat.mod_eq_of_lt hbs
              have hsub64Nat : (64#64 - bs).toNat = 64 - bs.toNat := by
                rw [BitVec.toNat_sub_of_le (by change bs.toNat ≤ 64; omega)]; rfl
              have hsub64Mod : (64#64 - bs).toNat % 64 = 64 - bs.toNat := by
                rw [hsub64Nat]
                exact Nat.mod_eq_of_lt (by omega)
              refine wp_cursor_up_loop 0 (nres - 1) (by omega) (α := List (BitVec 64))
                (fun iNat outXs' mL => outXs'.length = outXs.length ∧
                  (∀ j (hj : j < iNat) (hja : ws.toNat + j + 1 < aXs.length)
                    (hjo : j < outXs'.length), outXs'[j]'hjo =
                      ((aXs[ws.toNat + j]'(by omega)) >>> bs.toNat) |||
                        ((aXs[ws.toNat + j + 1]) <<< (64 - bs.toNat))) ∧
                  (array64 out outXs' ⋆ (array64 a aXs ⋆ R)) mL)
                (fun J hJ => by
                  sym =>
                    fsteps
                    tactic =>
                      exact hJ outXs m (Nat.zero_le _)
                        ⟨rfl, fun _ hj _ _ => by omega, sep_pick2_3 hm⟩)
                ?_
              intro J iNat outXs' mL hiLe hiLt64 hiToNat ⟨hlenOut', hShrInv, hmL⟩ hRec
              simp only [Blocks.get]
              sym =>
                fsteps
                · tactic =>
                    have hi1Lt : iNat + 1 < nres := by
                      rw [show (1 : BitVec 64).toNat = 1 from rfl] at hc
                      bv_omega
                    have hwsi : (ws + BitVec.ofNat 64 iNat).toNat = ws.toNat + iNat := by
                      bv_omega
                    have hwsi1 : (ws + BitVec.ofNat 64 iNat + 1#64).toNat =
                        ws.toNat + iNat + 1 := by
                      bv_omega
                    have hi8 : (BitVec.ofNat 64 iNat * 8#64).toNat / 8 = iNat := by
                      rw [bv64_mul8_toNat, hiToNat, Nat.mod_eq_of_lt (by omega),
                        Nat.mul_div_right _ (by decide)]
                    have hwsi8 : ((ws + BitVec.ofNat 64 iNat) * 8#64).toNat / 8 =
                        ws.toNat + iNat := by
                      rw [bv64_mul8_toNat, hwsi, Nat.mod_eq_of_lt (by omega),
                        Nat.mul_div_right _ (by decide)]
                    have hwsi18 : ((ws + BitVec.ofNat 64 iNat + 1#64) * 8#64).toNat / 8 =
                        ws.toNat + iNat + 1 := by
                      rw [bv64_mul8_toNat, hwsi1, Nat.mod_eq_of_lt (by omega),
                        Nat.mul_div_right _ (by decide)]
                    let w := ((aXs[ws.toNat + iNat]'(by omega)) >>> bs.toNat) |||
                      ((aXs[ws.toNat + iNat + 1]'(by omega)) <<< (64 - bs.toNat))
                    rename_i mPost pk hpk_eq hpkLen hmPost
                    rw [hpk_eq] at hmPost
                    simp only [hi8, hwsi8, hwsi18, hbsMod, hsub64Mod] at hmPost
                    refine hRec (outXs'.set iNat w) mPost (by omega)
                      ⟨by simp [hlenOut'], fun j hj hja hjOut => ?_, hmPost⟩
                    by_cases hjEq : j = iNat
                    · subst hjEq; rw [List.getElem_set_self]
                    · rw [List.getElem_set_ne (by omega)]
                      exact hShrInv j (by omega) hja (by rw [List.length_set] at hjOut; exact hjOut)
                · tactic =>
                    have hiEqLast : iNat + 1 = nres := by bv_omega
                    have hresSub : (na - ws - 1#64).toNat = nres - 1 := by
                      rw [BitVec.toNat_sub_of_le
                        (by rw [BitVec.le_def, hsubEq]; change 1 ≤ nres; omega), hsubEq]; rfl
                    have hwsResSub : (ws + (na - ws) - 1#64).toNat =
                        ws.toNat + (nres - 1) := by
                      rw [show ws + (na - ws) = na from by
                          apply BitVec.eq_of_toNat_eq
                          rw [BitVec.toNat_add, hsubEq, Nat.add_sub_of_le (Nat.le_of_lt hwsLtNa),
                            Nat.mod_eq_of_lt na.isLt],
                        BitVec.toNat_sub_of_le (by change 1 ≤ na.toNat; omega)]
                      dsimp [nres]; omega
                    have hresSub8 : ((na - ws - 1#64) * 8#64).toNat / 8 = nres - 1 := by
                      rw [bv64_mul8_toNat, hresSub, Nat.mod_eq_of_lt (by omega),
                        Nat.mul_div_right _ (by decide)]
                    have hwsResSub8 :
                        ((ws + (na - ws) - 1#64) * 8#64).toNat / 8 =
                          ws.toNat + (nres - 1) := by
                      rw [bv64_mul8_toNat, hwsResSub, Nat.mod_eq_of_lt (by omega),
                        Nat.mul_div_right _ (by decide)]
                    rename_i mPost pk hpk_eq hpkLen hmPost
                    rw [hpk_eq] at hmPost
                    simp only [hresSub8, hwsResSub8, hbsMod] at hmPost
                    let wLast := (aXs[ws.toNat + (nres - 1)]'(by omega)) >>> bs.toNat
                    let out2 := outXs'.set (nres - 1) wLast
                    have hout2Len : out2.length = outXs.length := by simp [out2, hlenOut']
                    have hout2Val : limbsVal (out2.take nres) =
                        limbsVal (aXs.take na.toNat) >>> (64 * ws.toNat + bs.toNat) := by
                      refine shr_limbs_eq_of_lim aXs out2 na.toNat ws.toNat bs.toNat nres hbs
                        hwsLtNa rfl hna (by rw [hout2Len]; exact hnresLeOut)
                        (by dsimp [out2, wLast]; rw [List.getElem_set_self])
                        fun j hj => by
                          dsimp [out2]; rw [List.getElem_set_ne (by omega)]
                          exact hShrInv j (by omega) (by dsimp [nres] at *; omega) (by omega)
                    rw [← bv64_ofNat_toNat (na - ws), hsubEq]
                    exact bn_trim_tail_wp hTrim hnresLt64 (by rw [hout2Len]; exact hnresLeOut)
                      hmPost hout2Val fun hLenLe hTakeEq =>
                        hQ out2 mPost hout2Len (by rw [hout2Len] at hLenLe; exact hLenLe)
                          hTakeEq (sep_unpick2_3 hmPost)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
