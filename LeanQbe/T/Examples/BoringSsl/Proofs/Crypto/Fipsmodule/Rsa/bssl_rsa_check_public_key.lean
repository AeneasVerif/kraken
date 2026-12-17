/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_rsa_check_public_key`

Proves `bssl_rsa_check_public_key_wp` against `bsslRsaCheckPublicKeySpec`: validates modulus
bit-width (`[2048, 4096]`), limb count, odd modulus, odd 32-bit public exponent `≥ 3`, exact
top bit, and zero upper padding limbs `[expected_limbs .. 64)` matching `rsaPubKeyStructValid`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open scoped LeanQbe.T.FC

private theorem list_getD_eq_getElem {α : Type _} (xs : List α) (d : α) (i : Nat)
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  simp [List.getD, hi]

private theorem bv32_exp_limbs_toNat (nb : BitVec 32) (hlo : 2048 ≤ nb.toNat)
    (hhi : nb.toNat ≤ 4096) :
    ((nb + (63 : BitVec 32)) >>> ((6 : BitVec 32).toNat % 32)).toNat = (nb.toNat + 63) / 64 := by
  have h6 : (6 : BitVec 32).toNat % 32 = 6 := rfl
  have hadd : (nb + (63 : BitVec 32)).toNat = nb.toNat + 63 := by
    rw [BitVec.toNat_add, show (63 : BitVec 32).toNat = 63 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [h6, BitVec.toNat_ushiftRight, hadd, Nat.shiftRight_eq_div_pow]

private theorem bv32_top_bit_toNat (nb : BitVec 32) (hlo : 2048 ≤ nb.toNat)
    (hhi : nb.toNat ≤ 4096) :
    ((nb - (1 : BitVec 32)) &&& (63 : BitVec 32)).toNat = (nb.toNat - 1) % 64 := by
  have hsub : (nb - (1 : BitVec 32)).toNat = nb.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ nb.toNat; omega)]
    rfl
  rw [BitVec.toNat_and, hsub, show (63 : BitVec 32).toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- FrameCalc V2.9 WP proof for `bssl_rsa_check_public_key`. -/
public theorem bssl_rsa_check_public_key_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslRsaCheckPublicKeySpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_check_public_key_body a m Q X := by
  rintro ⟨pubPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_rsa_check_public_key_body
  dsimp only [bsslRsaCheckPublicKeySpec] at hspec
  by_cases hp0 : pubPtr = 0#64
  · subst hp0; rw [ite_eq_left rfl] at hspec; sym => fsteps_nogrp
  · rw [ite_eq_right hp0] at hspec
    rcases hspec with ⟨nLimbs, e, nBits, nLimbsCnt, R, hnL, hm, hQ⟩
    have hmax64 : rsaMaxLimbs = 64 := rfl
    have hminB : rsaMinBits = 2048 := rfl
    have hmaxB : rsaMaxBits = 4096 := rfl
    have hmaxE : rsaMaxPublicExp = 0xffffffff := rfl
    have hldBits : loadVal (roLoadMem ro.mem m) i32 (pubPtr + 520#64) = some nBits := by
      dsimp only [BsslRsaPubKeyMem] at hm; exact load_cell32_ro (by fperm hm)
    have hldCnt : loadVal (roLoadMem ro.mem m) i32 (pubPtr + 524#64) = some nLimbsCnt := by
      dsimp only [BsslRsaPubKeyMem] at hm; exact load_cell32_ro (by fperm hm)
    have hldE : loadVal (roLoadMem ro.mem m) i64 (pubPtr + 512#64) = some e := by
      dsimp only [BsslRsaPubKeyMem] at hm; exact load_cell64_ro (by fperm hm)
    have hldLimb : ∀ (i : Nat) (hi : i < 64),
        loadVal (roLoadMem ro.mem m) i64 (pubPtr + BitVec.ofNat 64 (8 * i)) =
          some (nLimbs[i]'(by omega)) := by
      intro i hi; dsimp only [BsslRsaPubKeyMem] at hm
      exact load_u64_array64_ro i (by omega) (by fperm hm)
    have hldN0 : loadVal (roLoadMem ro.mem m) i64
        (pubPtr + BitVec.signExtend 64 (0 : BitVec 32) * 8#64) = some (nLimbs[0]'(by omega)) := by
      have hz : BitVec.signExtend 64 (0 : BitVec 32) * 8#64 = BitVec.ofNat 64 (8 * 0) := by decide
      rw [hz]; exact hldLimb 0 (by omega)
    sym => fsteps_nogrp; tactic =>
      refine ⟨nBits, hldBits, ?_⟩
      by_cases hlt2048 : nBits.toNat < 2048
      · have hvF : rsaPubKeyStructValid nLimbs e nBits nLimbsCnt = false := by
          unfold rsaPubKeyStructValid; simp [hminB, hlt2048]
        rw [hvF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
        sym => fsteps_nogrp
      · sym => fsteps_nogrp; tactic =>
          refine ⟨nBits, hldBits, ?_⟩
          by_cases hgt4096 : nBits.toNat > 4096
          · have hvF : rsaPubKeyStructValid nLimbs e nBits nLimbsCnt = false := by
              unfold rsaPubKeyStructValid; simp [hmaxB, hgt4096]
            rw [hvF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
            sym => fsteps_nogrp
          · have hlo : 2048 ≤ nBits.toNat := by omega
            have hhi : nBits.toNat ≤ 4096 := by omega
            let expLimbs : Nat := (nBits.toNat + 63) / 64
            have hexpRange : 32 ≤ expLimbs ∧ expLimbs ≤ 64 := by dsimp only [expLimbs]; omega
            let expBv : BitVec 32 := (nBits + (63 : BitVec 32)) >>> ((6 : BitVec 32).toNat % 32)
            have hexpToNat : expBv.toNat = expLimbs := bv32_exp_limbs_toNat nBits hlo hhi
            have hbitsF : (decide (nBits.toNat < rsaMinBits) ||
                decide (nBits.toNat > rsaMaxBits)) = false := by
              simp [hminB, hmaxB]; omega
            sym => fsteps_nogrp; tactic =>
              refine ⟨nBits, hldBits, nLimbsCnt, hldCnt, ?_⟩
              by_cases hcnt : nLimbsCnt.toNat ≠ expLimbs
              · have hvF : rsaPubKeyStructValid nLimbs e nBits nLimbsCnt = false := by
                  unfold rsaPubKeyStructValid
                  simp only [hbitsF, Bool.false_eq_true, ↓reduceIte]
                  have hne : (nLimbsCnt.toNat != (nBits.toNat + 63) / 64) = true :=
                    bne_iff_ne.mpr hcnt
                  simp only [hne, ↓reduceIte]
                rw [hvF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                have hcntNe : nLimbsCnt ≠ expBv := fun h => hcnt (by rw [h, hexpToNat])
                sym => fsteps_nogrp
              · have hcntEq : nLimbsCnt = expBv := BitVec.eq_of_toNat_eq (by omega)
                have hcntF : (nLimbsCnt.toNat != (nBits.toNat + 63) / 64) = false := by
                  simp; omega
                have hnLenF : (nLimbs.length != rsaMaxLimbs) = false := by simp [hnL]
                let n0 := nLimbs[0]'(by omega)
                have hn0D : nLimbs.getD 0 0#64 = n0 := list_getD_eq_getElem nLimbs 0#64 0 (by omega)
                sym => fsteps_nogrp; tactic =>
                  refine ⟨n0, hldN0, ?_⟩
                  by_cases hn0Even : (n0 &&& 1#64) = 0#64
                  · have hvF : rsaPubKeyStructValid nLimbs e nBits nLimbsCnt = false := by
                      unfold rsaPubKeyStructValid
                      simp only [hbitsF, hcntF, hnLenF, hn0D, hn0Even, BEq.rfl,
                        Bool.false_eq_true, ↓reduceIte]
                    rw [hvF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                    sym => fsteps_nogrp
                  · have hn0F : ((n0 &&& 1#64) == 0#64) = false :=
                      beq_eq_false_iff_ne.mpr hn0Even
                    sym => fsteps_nogrp; tactic =>
                      refine ⟨e, hldE, ?_⟩
                      by_cases he1 : e.toNat < 3
                      · have hvF : rsaPubKeyStructValid nLimbs e nBits nLimbsCnt = false := by
                          unfold rsaPubKeyStructValid
                          simp [hbitsF, hcntF, hnLenF, he1]
                        rw [hvF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                        sym => fsteps_nogrp
                      · sym => fsteps_nogrp; tactic =>
                          refine ⟨e, hldE, ?_⟩
                          by_cases he2 : (e &&& 1#64) = 0#64
                          · have hvF : rsaPubKeyStructValid nLimbs e nBits nLimbsCnt = false := by
                              unfold rsaPubKeyStructValid
                              simp [hbitsF, hcntF, hnLenF, he2]
                            rw [hvF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                            sym => fsteps_nogrp
                          · sym => fsteps_nogrp; tactic =>
                              refine ⟨e, hldE, ?_⟩
                              by_cases he3 : e.toNat > 0xffffffff
                              · have hvF :
                                    rsaPubKeyStructValid nLimbs e nBits nLimbsCnt = false := by
                                  unfold rsaPubKeyStructValid
                                  simp [hbitsF, hcntF, hnLenF, hmaxE, he3]
                                rw [hvF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                                sym => fsteps_nogrp
                              · have heF : (decide (e.toNat < 3) || ((e &&& 1#64) == 0#64) ||
                                    decide (e.toNat > rsaMaxPublicExp)) = false := by
                                  simp [hmaxE, he1, he2, he3]
                                let topBit : Nat := (nBits.toNat - 1) % 64
                                let topBitBv : BitVec 32 :=
                                  (nBits - (1 : BitVec 32)) &&& (63 : BitVec 32)
                                have htopBitToNat : topBitBv.toNat = topBit :=
                                  bv32_top_bit_toNat nBits hlo hhi
                                have htopIdx : expLimbs - 1 < 64 := by omega
                                let topLimb := nLimbs[expLimbs - 1]'(by omega)
                                have htopD : nLimbs.getD (expLimbs - 1) 0#64 = topLimb :=
                                  list_getD_eq_getElem nLimbs 0#64 (expLimbs - 1) (by omega)
                                have htopAddr :
                                    BitVec.setWidth 64 (expBv - (1 : BitVec 32)) * 8#64 =
                                      BitVec.ofNat 64 (8 * (expLimbs - 1)) := by
                                  have hsub : (expBv - (1 : BitVec 32)).toNat = expLimbs - 1 := by
                                    have hle1 : (1 : BitVec 32) ≤ expBv := by
                                      rw [BitVec.le_def, hexpToNat]; change 1 ≤ expLimbs; omega
                                    rw [BitVec.toNat_sub_of_le hle1, hexpToNat]; rfl
                                  have hsw : (BitVec.setWidth 64
                                      (expBv - (1 : BitVec 32))).toNat = expLimbs - 1 := by
                                    rw [BitVec.toNat_setWidth, hsub, Nat.mod_eq_of_lt (by omega)]
                                  rw [bv64_mul8_eq_ofNat _ (by rw [hsw]; omega), hsw]
                                have hldTop : loadVal (roLoadMem ro.mem m) i64
                                    (pubPtr + BitVec.setWidth 64 (expBv - (1 : BitVec 32)) *
                                      8#64) = some topLimb := by
                                  rw [htopAddr]; exact hldLimb (expLimbs - 1) htopIdx
                                have hshTop :
                                    (BitVec.setWidth 64 topBitBv).toNat % 64 = topBit := by
                                  rw [BitVec.toNat_setWidth, htopBitToNat,
                                    Nat.mod_eq_of_lt (by omega),
                                    Nat.mod_eq_of_lt (by dsimp only [topBit]; omega)]
                                sym => fsteps_nogrp; tactic =>
                                  refine ⟨nBits, hldBits, topLimb, hldTop, ?_⟩
                                  by_cases htop0 : ((topLimb >>> topBit) &&& 1#64) = 0#64
                                  · have hvF : rsaPubKeyStructValid nLimbs e nBits nLimbsCnt =
                                        false := by
                                      unfold rsaPubKeyStructValid
                                      simp only [hbitsF, hcntF, hnLenF, hn0D, hn0F, heF,
                                        Bool.false_eq_true, ↓reduceIte]
                                      change (if ((nLimbs.getD (expLimbs - 1) 0#64 >>> topBit) &&&
                                        1#64) == 0#64 then false else _) = false
                                      rw [htopD, htop0]; rfl
                                    rw [hvF] at hQ
                                    simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                                    have htopEq :
                                        ((topLimb >>> ((BitVec.setWidth 64 topBitBv).toNat % 64))
                                          &&& 1#64) = 0#64 := by rw [hshTop]; exact htop0
                                    sym => fsteps_nogrp
                                  · have htopF : (((topLimb >>> topBit) &&& 1#64) == 0#64) =
                                        false := beq_eq_false_iff_ne.mpr htop0
                                    have htopNe :
                                        ((topLimb >>> ((BitVec.setWidth 64 topBitBv).toNat % 64))
                                          &&& 1#64) ≠ 0#64 := by rw [hshTop]; exact htop0
                                    by_cases hhiNz : topBit < 63 ∧
                                        (topLimb >>> (topBit + 1)) ≠ 0#64
                                    · have hvF : rsaPubKeyStructValid nLimbs e nBits nLimbsCnt =
                                          false := by
                                        unfold rsaPubKeyStructValid
                                        simp only [hbitsF, hcntF, hnLenF, hn0D, hn0F, heF,
                                          Bool.false_eq_true, ↓reduceIte]
                                        change (if ((nLimbs.getD (expLimbs - 1) 0#64 >>> topBit) &&&
                                          1#64) == 0#64 then false else if decide (topBit < 63) &&
                                            ((nLimbs.getD (expLimbs - 1) 0#64 >>> (topBit + 1)) !=
                                              0#64) then false else _) = false
                                        rw [htopD, htopF]
                                        simp only [Bool.false_eq_true, ↓reduceIte, hhiNz.1,
                                          decide_true, Bool.true_and, bne_iff_ne.mpr hhiNz.2]
                                      rw [hvF] at hQ
                                      simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                                      have hshTop1 :
                                          (BitVec.setWidth 64
                                            (topBitBv + (1 : BitVec 32))).toNat % 64 =
                                            topBit + 1 := by
                                        have hadd : (topBitBv + (1 : BitVec 32)).toNat =
                                            topBit + 1 := by
                                          rw [BitVec.toNat_add, htopBitToNat,
                                            show (1 : BitVec 32).toNat = 1 from rfl,
                                            Nat.mod_eq_of_lt (by omega)]
                                        rw [BitVec.toNat_setWidth, hadd,
                                          Nat.mod_eq_of_lt (by omega),
                                          Nat.mod_eq_of_lt (by omega)]
                                      have hhiTest :
                                          (topLimb >>> ((BitVec.setWidth 64
                                            (topBitBv + (1 : BitVec 32))).toNat % 64)) ≠ 0#64 := by
                                        rw [hshTop1]; exact hhiNz.2
                                      sym => fsteps_nogrp
                                    · have hvEq : rsaPubKeyStructValid nLimbs e nBits nLimbsCnt =
                                          (nLimbs.drop expLimbs).all (· == 0#64) := by
                                        unfold rsaPubKeyStructValid
                                        simp only [hbitsF, hcntF, hnLenF, hn0D, hn0F, heF,
                                          Bool.false_eq_true, ↓reduceIte]
                                        change (if ((nLimbs.getD (expLimbs - 1) 0#64 >>> topBit) &&&
                                          1#64) == 0#64 then false else if decide (topBit < 63) &&
                                            ((nLimbs.getD (expLimbs - 1) 0#64 >>> (topBit + 1)) !=
                                              0#64) then false
                                          else (nLimbs.drop expLimbs).all (· == 0#64)) = _
                                        rw [htopD, htopF]
                                        have hcF : (decide (topBit < 63) &&
                                            ((topLimb >>> (topBit + 1)) != 0#64)) = false := by
                                          by_cases hlt63 : topBit < 63
                                          · have heq0 : topLimb >>> (topBit + 1) = 0#64 :=
                                              Classical.byContradiction fun hne =>
                                                hhiNz ⟨hlt63, hne⟩
                                            simp [hlt63, heq0]
                                          · simp [hlt63]
                                        simp [hcF]
                                      rw [hvEq] at hQ
                                      have hExpSw :
                                          (BitVec.setWidth 64 expBv).toNat = expLimbs := by
                                        rw [BitVec.toNat_setWidth, hexpToNat,
                                          Nat.mod_eq_of_lt (by omega)]
                                      sym => fsteps_nogrp; all_goals tactic =>
                                        first
                                        | (exfalso
                                           have hlt63 : topBit < 63 := by
                                             have h1 : (nBits - (1 : BitVec 32) &&&
                                                 (63 : BitVec 32)).toNat <
                                                 (63 : BitVec 32).toNat := by assumption
                                             change topBitBv.toNat < 63 at h1; omega
                                           have hhi0 : topLimb >>> (topBit + 1) = 0#64 :=
                                             Classical.byContradiction fun hne => hhiNz ⟨hlt63, hne⟩
                                           have hne : topLimb >>>
                                               (((nBits - (1 : BitVec 32) &&&
                                                 (63 : BitVec 32)).toNat + (1 : BitVec 32).toNat) %
                                                 2 ^ 32 % 2 ^ 64 % 64) ≠ 0 := by assumption
                                           have hshEq :
                                               (((nBits - (1 : BitVec 32) &&&
                                                 (63 : BitVec 32)).toNat + (1 : BitVec 32).toNat) %
                                                 2 ^ 32 % 2 ^ 64 % 64) = topBit + 1 := by
                                             change ((topBitBv.toNat + 1) % 2 ^ 32 % 2 ^ 64 % 64) =
                                               topBit + 1
                                             rw [htopBitToNat, Nat.mod_eq_of_lt (by omega),
                                               Nat.mod_eq_of_lt (by omega),
                                               Nat.mod_eq_of_lt (by omega)]
                                           rw [hshEq] at hne; exact hne hhi0)
                                        | (let Inv : Tup Val [i64] → Mem 64 → Prop :=
                                             fun (idx, ()) m' =>
                                               m' = m ∧ expLimbs ≤ idx.toNat ∧ idx.toNat ≤ 64 ∧
                                               (nLimbs.drop expLimbs).all (· == 0#64) =
                                                 (nLimbs.drop idx.toNat).all (· == 0#64)
                                           refine rsa_wpRoInd_loop_inv Inv
                                             (fun (idx, ()) _ => 64 - idx.toNat)
                                             (fun J hJ => hJ (BitVec.setWidth 64 expBv, ()) m
                                               ⟨rfl, by rw [hExpSw]; exact Nat.le_refl _,
                                                 by rw [hExpSw]; omega, by rw [hExpSw]⟩)
                                             (fun J (idx, ()) m' ⟨hm', hge, hle, hallEq⟩ ih => ?_)
                                           cases hm'
                                           dsimp only [Blocks.get]
                                           by_cases hlt : idx.toNat < 64
                                           · have hmul : idx * 8#64 =
                                                 BitVec.ofNat 64 (8 * idx.toNat) :=
                                               bv64_mul8_eq_ofNat idx (by omega)
                                             have hldI : loadVal (roLoadMem ro.mem m) i64
                                                 (pubPtr + idx * 8#64) =
                                                 some (nLimbs[idx.toNat]'(by omega)) := by
                                               rw [hmul]; exact hldLimb idx.toNat hlt
                                             have hdrop : nLimbs.drop idx.toNat =
                                                 nLimbs[idx.toNat]'(by omega) ::
                                                   nLimbs.drop (idx.toNat + 1) :=
                                               List.drop_eq_getElem_cons (by omega)
                                             rw [hdrop, List.all_cons] at hallEq
                                             have hidx1 :
                                                 (idx + BitVec.signExtend 64
                                                   (1 : BitVec 32)).toNat = idx.toNat + 1 := by
                                               have hs1 : BitVec.signExtend 64 (1 : BitVec 32) =
                                                   1#64 := by decide
                                               rw [hs1, BitVec.toNat_add,
                                                 show (1#64 : BitVec 64).toNat = 1 from rfl,
                                                 Nat.mod_eq_of_lt (by omega)]
                                             have hdec :
                                                 64 - (idx + BitVec.signExtend 64
                                                   (1 : BitVec 32)).toNat < 64 - idx.toNat := by
                                               rw [hidx1]; omega
                                             sym => fsteps_nogrp; tactic =>
                                               refine ⟨nLimbs[idx.toNat]'(by omega), hldI, ?_⟩
                                               by_cases hnz : nLimbs[idx.toNat]'(by omega) ≠ 0#64
                                               · have hbF :
                                                     (nLimbs[idx.toNat]'(by omega) == 0#64) =
                                                       false := beq_eq_false_iff_ne.mpr hnz
                                                 rw [hbF, Bool.false_and] at hallEq
                                                 rw [hallEq] at hQ
                                                 simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                                                 sym => fsteps_nogrp
                                               · have hz : nLimbs[idx.toNat]'(by omega) = 0#64 :=
                                                   Classical.not_not.mp hnz
                                                 rw [hz, BEq.rfl, Bool.true_and] at hallEq
                                                 sym =>
                                                   fsteps_nogrp
                                                   tactic => exact hdec
                                                   tactic => exact ⟨rfl, by rw [hidx1]; omega,
                                                     by rw [hidx1]; omega,
                                                     by rw [hidx1]; exact hallEq⟩
                                           · have hi64 : idx.toNat = 64 := by omega
                                             have hdropNil : nLimbs.drop idx.toNat = [] := by
                                               rw [hi64]
                                               exact List.drop_eq_nil_of_le
                                                 (by rw [hnL, hmax64]; exact Nat.le_refl _)
                                             rw [hdropNil, List.all_nil] at hallEq
                                             rw [hallEq] at hQ
                                             simp only [↓reduceIte] at hQ
                                             sym => fsteps_nogrp)

#assert_std3 bssl_rsa_check_public_key_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
