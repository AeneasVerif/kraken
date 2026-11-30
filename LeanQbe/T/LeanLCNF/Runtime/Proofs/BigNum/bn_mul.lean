/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_mul
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_zero
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bn_mul` (`Runtime.Proofs.BigNum.bn_mul`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem mul_inner_step_eq {outPre outNew aPrev carry carry' av cur s2 bj bPre bNext : Nat}
    {i j : Nat}
    (houtSwap : outNew + 2 ^ (64 * (i + j)) * cur = outPre + 2 ^ (64 * (i + j)) * s2)
    (hmac : s2 + 2 ^ 64 * carry' = cur + carry + av * bj)
    (hinv : outPre + 2 ^ (64 * (i + j)) * carry = aPrev + 2 ^ (64 * i) * (av * bPre))
    (hbNext : bNext = bPre + 2 ^ (64 * j) * bj) :
    outNew + 2 ^ (64 * (i + (j + 1))) * carry' = aPrev + 2 ^ (64 * i) * (av * bNext) := by
  have hpow : 2 ^ (64 * (i + (j + 1))) = 2 ^ (64 * (i + j)) * 2 ^ 64 := by
    rw [show 64 * (i + (j + 1)) = 64 * (i + j) + 64 by omega, Nat.pow_add]
  have hsplit : 2 ^ (64 * (i + j)) = 2 ^ (64 * i) * 2 ^ (64 * j) := by
    rw [Nat.mul_add, Nat.pow_add]
  have h0 : 2 ^ (64 * (i + j)) * (s2 + 2 ^ 64 * carry') =
      2 ^ (64 * (i + j)) * (cur + carry + av * bj) := congrArg (2 ^ (64 * (i + j)) * ·) hmac
  rw [Nat.mul_add (2 ^ (64 * (i + j))), ← Nat.mul_assoc, ← hpow,
      Nat.mul_add (2 ^ (64 * (i + j))), Nat.mul_add (2 ^ (64 * (i + j))),
      show 2 ^ (64 * (i + j)) * (av * bj) = 2 ^ (64 * i) * (av * (2 ^ (64 * j) * bj)) from by
        rw [hsplit]; ac_rfl] at h0
  have hnext : 2 ^ (64 * i) * (av * bNext) =
      2 ^ (64 * i) * (av * bPre) + 2 ^ (64 * i) * (av * (2 ^ (64 * j) * bj)) := by
    rw [hbNext, Nat.mul_add av, Nat.mul_add (2 ^ (64 * i))]
  rw [hnext]
  omega

private theorem bv64_mac_step_eq (a b cur carry : BitVec 64) :
    let lo := a * b
    let s1 := cur + lo + BitVec.ofNat 64 false.toNat
    let c1 := decide (2 ^ 64 ≤ cur.toNat + lo.toNat + false.toNat)
    let s2 := s1 + carry + BitVec.ofNat 64 false.toNat
    let c2 := decide (2 ^ 64 ≤ s1.toNat + carry.toNat + false.toNat)
    s2.toNat + 2 ^ 64 * ((BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) +
        (if c1 then (1 : BitVec 64) else 0)) +
        (if c2 then (1 : BitVec 64) else 0)).toNat =
      cur.toNat + carry.toNat + a.toNat * b.toNat := by
  have hlo : a * b = BitVec.ofNat 64 (a.toNat * b.toNat) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]
  have hadd : ∀ x y : BitVec 64, x + y = BitVec.ofNat 64 (x.toNat + y.toNat) := by
    intro x y; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hm0 := mac_step_nat a b cur carry
  dsimp only at hm0 ⊢
  rw [show BitVec.ofNat 64 false.toNat = 0#64 from rfl, show false.toNat = 0 from rfl]
  simp only [Nat.add_zero, BitVec.add_zero, ← Nat.shiftRight_eq_div_pow]
  rw [hadd, hadd, hlo]
  simpa [← hlo, show (1 : BitVec 64) = 1#64 from rfl, show (0 : BitVec 64) = 0#64 from rfl] using
    hm0

/-- WP soundness proof for `bn_mul` against `bnMulSpec`. -/
public theorem bn_mul_wp (Γ : Env)
    (hZero : Γ.Has "bn_zero" bnZeroSpec) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, bnMulSpec xs m Q X → Func.wp Γ bn_mul_body xs m Q X := by
  intro ⟨a, na, b, nb, out, ⟨⟩⟩ m Q X ⟨aXs, bXs, outXs, R, hna, hnb, hnout, hsum64, hm, hQ⟩
  have haLenMax : aXs.length ≤ 2 ^ 61 := by
    rw [sep_assoc, sep_assoc] at hm; exact array64_length_le_pow61 hm
  have hbLenMax : bXs.length ≤ 2 ^ 61 := by
    rw [sep_comm (array64 a aXs), sep_assoc, sep_assoc] at hm; exact array64_length_le_pow61 hm
  have hoLenMax : outXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (sep_pick3_4 hm)
  unfold Func.wp bn_mul_body
  sym =>
    fsteps
    tactic =>
      dsimp only
      have hsum : (na + nb).toNat = na.toNat + nb.toNat := by c0_bv_omega
      refine bn_zero_call_wp hZero (by omega) (sep_pick3_4 hm) fun m0 hm0 => ?_
      let nsum := na.toNat + nb.toNat
      rw [hsum] at hm0
      let out0 := List.replicate nsum 0#64 ++ outXs.drop nsum
      have hout0Len : out0.length = outXs.length := by
        dsimp [out0]; simp [List.length_drop]; omega
      have hout0Zero : ∀ k (hk : k < nsum), out0[k]'(by omega) = 0#64 := fun k hk => by
        dsimp [out0]; rw [List.getElem_append_left (by simp [hk]), List.getElem_replicate]
      sym =>
        fsteps_nogrp
        · tactic =>
            have hna0 : na.toNat = 0 := by c0_bv_omega
            have hprod0 : limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat) = 0 := by
              simp [hna0]
            rw [hprod0] at hQ
            exact hQ out0 m0 hout0Len (by simp [limbLenNat]) (by simp [limbLenNat])
              (sep_unpick3_4 hm0)
        · tactic =>
            have hnb0 : nb.toNat = 0 := by c0_bv_omega
            have hprod0 : limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat) = 0 := by
              simp [hnb0]
            rw [hprod0] at hQ
            exact hQ out0 m0 hout0Len (by simp [limbLenNat]) (by simp [limbLenNat])
              (sep_unpick3_4 hm0)
        · tactic =>
            have hnaPos : 0 < na.toNat := by c0_bv_omega
            have hnbPos : 0 < nb.toNat := by c0_bv_omega
            refine wp_cursor_up_loop 0 na.toNat na.isLt (α := List (BitVec 64))
              (fun iNat outXs' mL => outXs'.length = outXs.length ∧
                (∀ k (hk : k < nsum), iNat + nb.toNat ≤ k → ∀ (hko : k < outXs'.length),
                  outXs'[k]'hko = 0#64) ∧
                limbsVal (outXs'.take (iNat + nb.toNat)) =
                  limbsVal (aXs.take iNat) * limbsVal (bXs.take nb.toNat) ∧
                (array64 out outXs' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mL)
              (fun J hJ => by
                sym =>
                  fsteps
                  tactic =>
                    refine hJ out0 m0 (Nat.zero_le _)
                      ⟨hout0Len, fun k hk _ _ => hout0Zero k hk, ?_, hm0⟩
                    have htake0 : out0.take nb.toNat = List.replicate nb.toNat 0#64 := by
                      dsimp [out0]
                      rw [List.take_append_of_le_length (by simp; dsimp [nsum]; omega),
                        List.take_replicate, Nat.min_eq_left (by dsimp [nsum]; omega)]
                    rw [Nat.zero_add, htake0, limbsVal_replicate_zero, limbsVal_take_zero,
                      Nat.zero_mul])
              ?_
            intro J iNat outXs' mL hiLe hiLt64 hiToNat ⟨hlenOut', hZeroTail, hProdInv, hmL⟩ hRec
            simp only [Blocks.get]
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hltNa : iNat < na.toNat := by c0_bv_omega
                  have hi8 : (BitVec.ofNat 64 iNat * 8#64).toNat / 8 = iNat := by
                    rw [bv64_mul8_toNat, hiToNat, Nat.mod_eq_of_lt (by omega),
                      Nat.mul_div_right _ (by decide)]
                  simp only [hi8]
                  let av := aXs[iNat]'(Nat.lt_of_lt_of_le hltNa hna)
                  refine wp_pair_up_loop 0 nb.toNat nb.isLt (α := List (BitVec 64))
                    (fun jNat carry outXs'' mIn => outXs''.length = outXs.length ∧
                      (∀ k (hk : k < nsum), iNat + nb.toNat ≤ k → ∀ (hko : k < outXs''.length),
                        outXs''[k]'hko = 0#64) ∧
                      limbsVal (outXs''.take (iNat + nb.toNat)) +
                          2 ^ (64 * (iNat + jNat)) * carry.toNat =
                        limbsVal (aXs.take iNat) * limbsVal (bXs.take nb.toNat) +
                          2 ^ (64 * iNat) * (av.toNat * limbsVal (bXs.take jNat)) ∧
                      (array64 out outXs'' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) mIn)
                    (fun J1 hJ1 => by
                      sym =>
                        fsteps
                        tactic =>
                          exact hJ1 0#64 outXs' mL (Nat.zero_le _)
                            ⟨hlenOut', hZeroTail, by simp [hProdInv], hmL⟩)
                    ?_
                  intro J1 jNat carry outXs'' mIn hjLe hjLt64 hjToNat
                    ⟨hlenOut'', hZeroIn, hMacInv, hmIn⟩ hRecIn
                  simp only [Blocks.get]
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hltNb : jNat < nb.toNat := by c0_bv_omega
                        have hj8 : (BitVec.ofNat 64 jNat * 8#64).toNat / 8 = jNat := by
                          rw [bv64_mul8_toNat, hjToNat, Nat.mod_eq_of_lt (by omega),
                            Nat.mul_div_right _ (by decide)]
                        have hijEq : (BitVec.ofNat 64 iNat + BitVec.ofNat 64 jNat).toNat =
                            iNat + jNat := by
                          c0_bv_omega
                        have hij8 :
                            ((BitVec.ofNat 64 iNat + BitVec.ofNat 64 jNat) * 8#64).toNat / 8 =
                              iNat + jNat := by
                          rw [bv64_mul8_toNat, hijEq, Nat.mod_eq_of_lt (by omega),
                            Nat.mul_div_right _ (by decide)]
                        rename_i mPost pk hpk_eq hpkLen hmPost
                        rw [hpk_eq] at hmPost
                        simp only [hj8, hij8] at hmPost ⊢
                        let bj := bXs[jNat]'(Nat.lt_of_lt_of_le hltNb hnb)
                        let cur := outXs''[iNat + jNat]'(by omega)
                        let lo := av * bj
                        let s1 := cur + lo + BitVec.ofNat 64 false.toNat
                        let c1 := decide (2 ^ 64 ≤ cur.toNat + lo.toNat + false.toNat)
                        let s2 := s1 + carry + BitVec.ofNat 64 false.toNat
                        let c2 := decide (2 ^ 64 ≤ s1.toNat + carry.toNat + false.toNat)
                        let cNext := BitVec.ofNat 64 (av.toNat * bj.toNat / 2 ^ 64) +
                          (if c1 then (1 : BitVec 64) else 0) +
                          (if c2 then (1 : BitVec 64) else 0)
                        have hc1Eq : c1 = decide (2 ^ 64 ≤ outXs''[iNat + jNat].toNat +
                            aXs[iNat].toNat * bXs[jNat].toNat % 2 ^ 64 + false.toNat) := by
                          dsimp only [c1, cur, lo, av, bj]; rw [BitVec.toNat_mul]
                        have hc2Eq : c2 = decide (2 ^ 64 ≤ (outXs''[iNat + jNat].toNat +
                            aXs[iNat].toNat * bXs[jNat].toNat + false.toNat) % 2 ^ 64 +
                            carry.toNat + false.toNat) := by
                          dsimp only [c2, s1, cur, lo, av, bj]
                          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul]; simp
                        refine wp_join_tup _ _
                          (fun p m1 => p.1 = (if c1 then (1 : BitVec 64) else 0) ∧ m1 = mPost) ?_ ?_
                        · rintro ⟨w1, ⟨⟩⟩ m1 ⟨hw1, hm1⟩
                          dsimp only at hw1 hm1; rw [hw1, hm1] at *
                          sym =>
                            fsteps_nogrp
                            tactic =>
                              refine wp_join_tup _ _
                                (fun p m2 => p.1 = (if c2 then (1 : BitVec 64) else 0) ∧
                                  m2 = mPost)
                                ?_ ?_
                              · rintro ⟨w2, ⟨⟩⟩ m2 ⟨hw2, hm2⟩
                                dsimp only at hw2 hm2; rw [hw2, hm2] at *
                                sym =>
                                  fsteps
                                  tactic =>
                                    refine hRecIn cNext (outXs''.set (iNat + jNat) s2) mPost hltNb
                                      ⟨by simp [hlenOut''], fun k hk hik hko => by
                                        rw [List.getElem_set_ne (by omega)]
                                        exact hZeroIn k hk hik _, ?_, ?_⟩
                                    · exact mul_inner_step_eq
                                        (limbsVal_take_set_of_lt outXs'' s2 (p := iNat + jNat)
                                          (M := iNat + nb.toNat) (by omega) (by omega))
                                        (bv64_mac_step_eq av bj cur carry) hMacInv
                                        (limbsVal_take_succ (Nat.lt_of_lt_of_le hltNb hnb))
                                    · dsimp only [s2, s1, lo, cur, av, bj]
                                      rw [← sep_assoc (array64 a aXs)] at hmPost
                                      exact hmPost
                              · intro Jc2 hJc2
                                sym =>
                                  fsteps
                                  · tactic =>
                                      exact hJc2 (1#64, ()) mPost
                                        ⟨by rw [hc2Eq, decide_eq_true (by assumption)]; rfl, rfl⟩
                                  · tactic =>
                                      exact hJc2 (0#64, ()) mPost
                                        ⟨by rw [hc2Eq, decide_eq_false (by assumption)]; rfl, rfl⟩
                        · intro Jc1 hJc1
                          sym =>
                            fsteps
                            · tactic =>
                                exact hJc1 (1#64, ()) mPost
                                  ⟨by rw [hc1Eq, decide_eq_true (by assumption)]; rfl, rfl⟩
                            · tactic =>
                                exact hJc1 (0#64, ()) mPost
                                  ⟨by rw [hc1Eq, decide_eq_false (by assumption)]; rfl, rfl⟩
                    · tactic =>
                        have hjEqNb : jNat = nb.toNat := by c0_bv_omega
                        subst hjEqNb
                        have inbToNat : (BitVec.ofNat 64 iNat + nb).toNat = iNat + nb.toNat := by
                          c0_bv_omega
                        have hinb8 : ((BitVec.ofNat 64 iNat + nb) * 8#64).toNat / 8 =
                            iNat + nb.toNat := by
                          rw [bv64_mul8_toNat, inbToNat, Nat.mod_eq_of_lt (by omega),
                            Nat.mul_div_right _ (by decide)]
                        sym =>
                          fsteps
                          tactic =>
                            rename_i mPost pk hpk_eq hpkLen hmPost
                            rw [hpk_eq] at hmPost
                            simp only [hinb8] at hmPost
                            refine hRec (outXs''.set (iNat + nb.toNat) carry) mPost hltNa
                              ⟨by simp [hlenOut''], fun k hk hik hko => by
                                rw [List.getElem_set_ne (by omega)]
                                exact hZeroIn k hk (by omega) _, ?_, sep_ac hmPost⟩
                            rw [show iNat + 1 + nb.toNat = (iNat + nb.toNat) + 1 by omega,
                              limbsVal_take_set_succ outXs'' carry (by omega), hMacInv,
                              limbsVal_take_succ (Nat.lt_of_lt_of_le hltNa hna)]
                            dsimp [av]; rw [← Nat.mul_assoc, ← Nat.add_mul]
              · tactic =>
                  have hiEqNa : iNat = na.toNat := by c0_bv_omega
                  subst hiEqNa
                  sym =>
                    fsteps
                    tactic =>
                      dsimp only
                      rw [← bv64_ofNat_toNat (na + nb), hsum]
                      exact bn_trim_tail_wp hTrim hsum64 (by omega) hmL hProdInv
                        fun hLenLe hTakeEq =>
                          hQ outXs' mL hlenOut' (by rw [hlenOut'] at hLenLe; exact hLenLe)
                            hTakeEq (sep_unpick3_4 hmL)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
