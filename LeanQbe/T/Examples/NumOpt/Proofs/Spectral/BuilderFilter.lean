/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderFilter2
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.BuilderFilter`: Memory-Safety WP Proofs (`6` Filter & Cholesky Fns)

Proves pure memory-safety + termination WP theorems (`<= std3`, zero `sorry`) for `6` Part-B
builder functions of `bwen_spectral_cond.h`:
1. `bwen_sc_build_edge_extrap_wp`
2. `bwen_sc_compose_filter_wp`
3. `bwen_sc_colored_var_banded_wp`
4. `bwen_sc_ar_levinson_durbin_wp`
5. `bwen_sc_cap_sigma_and_spikes_wp`
6. `bwen_sc_form_normal_and_chol_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderFilter

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Src.Spectral
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.Tactics
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

public section

/-! ## 1. Shared BitVec & Array Framing Helpers -/

private theorem bv64_toNat_0 : ((0 : BitVec 64)).toNat = 0 := rfl
private theorem bv64_toNat_1 : ((1 : BitVec 64)).toNat = 1 := rfl
private theorem bv64_toNat_2 : ((2 : BitVec 64)).toNat = 2 := rfl
private theorem bv64_toNat_3 : ((3 : BitVec 64)).toNat = 3 := rfl
private theorem bv64_toNat_7 : ((7 : BitVec 64)).toNat = 7 := rfl
private theorem bv64_toNat_8 : ((8 : BitVec 64)).toNat = 8 := rfl
private theorem bv64_toNat_32 : ((32 : BitVec 64)).toNat = 32 := rfl
private theorem bv64_toNat_64 : ((64 : BitVec 64)).toNat = 64 := rfl
private theorem bv64_toNat_maxDim : ((1048576 : BitVec 64)).toNat = 1048576 := rfl

private theorem bv64_toNat_ne_zero {x : BitVec 64} (h : x ≠ 0#64) : 1 ≤ x.toNat := by
  have : x.toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq h0)
  omega

private theorem bv64_add_small {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_sub_small {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

private theorem bv64_mul_small {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

private theorem bv64_and_lo32 (x : BitVec 64) :
    (x &&& 0xFFFFFFFF#64).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_ushr_nat (x : BitVec 64) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_ushr32 (x : BitVec 64) :
    (x >>> 32#64).toNat = x.toNat / 2 ^ 32 := bv64_ushr_nat x 32

private theorem bv64_ushr40 (x : BitVec 64) :
    (x >>> 40#64).toNat = x.toNat / 2 ^ 40 := bv64_ushr_nat x 40

private theorem bv64_and_255 (x : BitVec 64) :
    (x &&& 255#64).toNat = x.toNat % 256 := by
  rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_ushr1 (x : BitVec 64) :
    (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_mul8_eq (k : BitVec 64) {n : Nat} (hk : k.toNat = n) :
    k * (8 : BitVec 64) = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, hk, BitVec.toNat_ofNat,
    show ((8 : BitVec 64)).toNat = 8 from rfl, Nat.mul_comm]

private theorem array64_slice_split (base : BitVec 64) (xs : List (BitVec 64))
    (off len : Nat) (h : off + len ≤ xs.length) :
    array64 base xs =
      (array64 base (xs.take off) ⋆
        array64 (base + BitVec.ofNat 64 (8 * off)) ((xs.drop off).take len) ⋆
        array64 (base + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len))) := by
  rw [array64_split_at base xs off (by omega),
    array64_split_add base (xs.drop off) off len (by simp only [List.length_drop]; omega),
    List.drop_drop, sep_assoc]

private theorem array64_slice_join (base : BitVec 64) {off len : Nat}
    (l0 l1 l2 : List (BitVec 64)) (h0 : l0.length = off) (h1 : l1.length = len) :
    (array64 base l0 ⋆
      array64 (base + BitVec.ofNat 64 (8 * off)) l1 ⋆
      array64 (base + BitVec.ofNat 64 (8 * (off + len))) l2) =
      array64 base (l0 ++ l1 ++ l2) := by
  rw [array64_append, array64_append]
  simp only [List.length_append, h0, h1, sep_assoc]

private theorem array64_split2 (base : BitVec 64) (xs : List (BitVec 64))
    (k : Nat) (h : k ≤ xs.length) :
    array64 base xs =
      (array64 base (xs.take k) ⋆
        array64 (base + BitVec.ofNat 64 (8 * k)) (xs.drop k)) :=
  array64_split_at base xs k h

private theorem array64_join2 (base : BitVec 64) {k : Nat}
    (l0 l1 : List (BitVec 64)) (h0 : l0.length = k) :
    (array64 base l0 ⋆ array64 (base + BitVec.ofNat 64 (8 * k)) l1) =
      array64 base (l0 ++ l1) := by
  rw [array64_append, h0]

/-! ## 2. `bwen_sc_ar_levinson_durbin_wp` -/

private def ArLdState (aPtr ivPtr rnPtr : BitVec 64) (aLen ivLen : Nat)
    (rws : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ aws ivws : List (BitVec 64),
    aws.length = aLen ∧ ivws.length = ivLen ∧
    (array64 aPtr aws ⋆ array64 ivPtr ivws ⋆ array64 rnPtr rws ⋆ R) m

public theorem bwen_sc_ar_levinson_durbin_wp (Γ : Env) :
    ∀ xs m Q X, bwenScArLevinsonDurbinSpec xs m Q X →
      Func.wp Γ bwen_sc_ar_levinson_durbin_body xs m Q X := by
  rintro ⟨rnPtr, q, aPtr, ivPtr, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  unfold Func.wp bwen_sc_ar_levinson_durbin_body
  have h8 := bv64_toNat_8
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (by omega)))
    · ftactic =>
        have hRnNe : rnPtr ≠ 0#64 := by assumption
        have hANe : aPtr ≠ 0#64 := by assumption
        have hIvNe : ivPtr ≠ 0#64 := by assumption
        have hqLe : q.toNat ≤ 8 := by omega
        obtain ⟨rws, aws0, ivws0, R, hm0, hrLen, haLen, hivLen, hQ⟩ :=
          hGood hRnNe hANe hIvNe hqLe
        have h0r : 0 < rws.length := by omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              fjoin_same
              · sym =>
                  fsteps_nogrp
                  ftactic =>
                    floop_inv
                      (inv := fun (_, k, ()) ml =>
                        1 ≤ k.toNat ∧ k.toNat ≤ q.toNat + 1 ∧
                        ArLdState aPtr ivPtr rnPtr aws0.length ivws0.length rws R ml)
                      (μ := fun (_, k, ()) => q.toNat + 1 - k.toNat)
                    · fjump
                      have h1 := bv64_toNat_1
                      exact ⟨by omega, by omega, aws0, _, rfl, by assumption,
                        sep_cast (by assumption) (by fperm)⟩
                    · rename_i ml ihk hk1 hkLe hSt
                      rcases hSt with ⟨aws, ivws, haL, hivL, hml⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hkLeQ : k.toNat ≤ q.toNat := by omega
                            have hkInc := bv64_add1_toNat k (by omega)
                            floop_inv
                              (inv := fun (_, j, ()) mj =>
                                mj = ml ∧ 1 ≤ j.toNat ∧ j.toNat ≤ k.toNat)
                              (μ := fun (_, j, ()) => k.toNat - j.toNat)
                            · fjump
                              have h1 := bv64_toNat_1
                              exact ⟨rfl, by omega, by omega⟩
                            · rename_i ihj1 hj1 hjLe
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have hjInc := bv64_add1_toNat j (by omega)
                                    rw [hjInc]; omega
                                · tactic =>
                                    have hjInc := bv64_add1_toNat j (by omega)
                                    exact ⟨rfl, by rw [hjInc]; omega, by rw [hjInc]; omega⟩
                                · fjoin_same
                                  · fsteps_nogrp
                                    fjoin_same
                                    · fjoin_same
                                      · floop_inv
                                          (inv := fun (j, ()) mj2 =>
                                            j.toNat < k.toNat ∧
                                            ArLdState aPtr ivPtr rnPtr aws0.length ivws0.length
                                              rws R mj2)
                                          (μ := fun (j, ()) => k.toNat - j.toNat)
                                        · fjump
                                          tactic =>
                                            have h0 := bv64_toNat_0
                                            exact ⟨by omega, aws, ivws, haL, hivL, hml⟩
                                        · ftactic =>
                                            rename_i mj2 ihj2 hjLt hSt2
                                            rcases hSt2 with ⟨aws2, ivws2, haL2, hivL2, hmj2⟩
                                            sym =>
                                              fsteps_nogrp
                                              · tactic =>
                                                  have hjInc := bv64_add1_toNat j (by omega)
                                                  rw [hjInc]; omega
                                              · tactic =>
                                                  have hjInc := bv64_add1_toNat j (by omega)
                                                  refine ⟨by rw [hjInc]; omega, _, ivws2, ?_,
                                                    hivL2, sep_cast (by assumption) (by fperm)⟩
                                                  omega
                                              · fsteps_nogrp
                                                fjoin_same
                                                · fsteps_nogrp
                                                  · tactic => rw [hkInc]; omega
                                                  · tactic =>
                                                      refine ⟨by rw [hkInc]; omega,
                                                        by rw [hkInc]; omega, _, _, ?_, ?_,
                                                        sep_cast (by assumption) (by fperm)⟩ <;>
                                                        omega
                                                · fsteps_nogrp
                                      · fsteps_nogrp
                                    · fsteps_nogrp
                                  · fsteps_nogrp
                        · tactic => exact hQ true aws ivws ml haL hivL hml
              · sym => fsteps_nogrp
          · tactic => exact hQ false aws0 ivws0 mem rfl rfl hm0

/-! ## 3. `bwen_sc_colored_var_banded_wp` -/

private def ColoredVarState (vPtr tmpPtr fPtr sigPtr rnPtr : BitVec 64)
    (vLen tLen : Nat) (fws sws rws : List (BitVec 64)) (R : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  ∃ vws tws : List (BitVec 64),
    vws.length = vLen ∧ tws.length = tLen ∧
    (array64 vPtr vws ⋆ array64 tmpPtr tws ⋆ array64 fPtr fws ⋆
      array64 sigPtr sws ⋆ array64 rnPtr rws ⋆ R) m

public theorem bwen_sc_colored_var_banded_wp (Γ : Env) :
    ∀ xs m Q X, bwenScColoredVarBandedSpec xs m Q X →
      Func.wp Γ bwen_sc_colored_var_banded_body xs m Q X := by
  rintro ⟨fPtr, sigPtr, rnPtr, nAndM, vPtr, tmpPtr, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  unfold Func.wp bwen_sc_colored_var_banded_body
  have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1
  have h2 := bv64_toNat_2
  have h32 := bv64_toNat_32
  have hnDef := bv64_and_lo32 nAndM
  have hmDef := bv64_ushr32 nAndM
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inl (by assumption))))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by assumption)))))
    · tactic =>
        have hEq : (nAndM &&& 0xFFFFFFFF#64) = 0#64 := by assumption
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hEq]; rfl))))))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · ftactic =>
        have hFNe : fPtr ≠ 0#64 := by assumption
        have hSigNe : sigPtr ≠ 0#64 := by assumption
        have hRnNe : rnPtr ≠ 0#64 := by assumption
        have hVNe : vPtr ≠ 0#64 := by assumption
        have hTmpNe : tmpPtr ≠ 0#64 := by assumption
        have hn1 : 1 ≤ (nAndM &&& 0xFFFFFFFF#64).toNat := bv64_toNat_ne_zero (by assumption)
        have hmLe : (nAndM >>> 32#64).toNat ≤ 32 := by omega
        obtain ⟨hnMax, fws, sws, rws, vws0, tws0, R, hm0, hfLen, hsLen, hrLen, hvLen, htLen, hQ⟩ :=
          hGood hFNe hSigNe hRnNe hVNe hTmpNe hn1 hmLe
        unfold bwenMaxDim at hnMax
        rw [hnDef] at hn1 hnMax hfLen hsLen hrLen hvLen
        rw [hmDef] at hmLe hfLen htLen
        let n : Nat := nAndM.toNat % 2 ^ 32
        let mv : Nat := nAndM.toNat / 2 ^ 32
        let w : Nat := 2 * mv + 1
        have hmShr : (nAndM >>> (32 : Nat)).toNat = mv := bv64_ushr_nat nAndM 32
        have hwBV : ((2 : BitVec 64) * (nAndM >>> (32 : Nat)) + 1).toNat = w := by
          have h2m : ((2 : BitVec 64) * (nAndM >>> (32 : Nat))).toNat = 2 * mv := by
            rw [bv64_mul_small (by rw [h2, hmShr]; omega), h2, hmShr]
          rw [bv64_add_small (by rw [h2m, h1]; omega), h2m, h1]
        sym =>
          fsteps_nogrp
          floop_inv
            (inv := fun (i, ()) ml =>
              i.toNat ≤ n ∧
              ColoredVarState vPtr tmpPtr fPtr sigPtr rnPtr vws0.length tws0.length fws sws rws R
                ml)
            (μ := fun (i, ()) => n - i.toNat)
          · fjump
            tactic => exact ⟨by omega, vws0, tws0, rfl, rfl, hm0⟩
          · ftactic =>
              rename_i ml ihi hiLe hSt
              rcases hSt with ⟨vws, tws, hvL, htL, hml⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hiLt : i.toNat < n := by assumption
                    have hiInc := bv64_add1_toNat i (by omega)
                    have hrowBd : i.toNat * w + w ≤ fws.length := by
                      have hmul : (i.toNat + 1) * w ≤ n * w := Nat.mul_le_mul_right w hiLt
                      rw [Nat.succ_mul] at hmul
                      exact Nat.le_trans hmul hfLen
                    have hrowOff : (i * (2 * (nAndM >>> (32 : Nat)) + 1)).toNat =
                        i.toNat * w := by
                      have hbd : i.toNat * w ≤ 1048576 * 65 :=
                        Nat.mul_le_mul (by omega) (by omega)
                      rw [bv64_mul_small (by rw [hwBV]; omega), hwBV]
                    let rowPtr : BitVec 64 := fPtr + i * (2 * (nAndM >>> (32 : Nat)) + 1) * 8
                    have hrowPtr : fPtr + BitVec.ofNat 64 (8 * (i.toNat * w)) = rowPtr := by
                      dsimp only [rowPtr]; rw [bv64_mul8_eq _ hrowOff]
                    let rowWs := (fws.drop (i.toNat * w)).take w
                    have hrowLen : rowWs.length = w := by
                      simp only [rowWs, List.length_take, List.length_drop]; omega
                    let Rrow : Mem 64 → Prop :=
                      array64 fPtr (fws.take (i.toNat * w)) ⋆
                        array64 (fPtr + BitVec.ofNat 64 (8 * (i.toNat * w + w)))
                          (fws.drop (i.toNat * w + w)) ⋆ R
                    have hFsplit : array64 fPtr fws =
                        (array64 rowPtr rowWs ⋆ array64 fPtr (fws.take (i.toNat * w)) ⋆
                          array64 (fPtr + BitVec.ofNat 64 (8 * (i.toNat * w + w)))
                            (fws.drop (i.toNat * w + w))) := by
                      rw [array64_slice_split fPtr fws (i.toNat * w) w hrowBd, hrowPtr]; fperm
                    sym =>
                      fjoin_same (fun (j0 : BitVec 64) =>
                        j0.toNat = if mv < i.toNat then i.toNat - mv else 0)
                      · ftactic =>
                          rename_i j0 hj0
                          sym =>
                            fsteps_nogrp
                            fjoin_same (fun (j1 : BitVec 64) =>
                              j1.toNat = min n (i.toNat + mv + 1))
                            · ftactic =>
                                rename_i j1 hj1
                                have hj0Lo : i.toNat ≤ j0.toNat + mv := by split at hj0 <;> omega
                                have hj0Le1 : j0.toNat ≤ j1.toNat := by split at hj0 <;> omega
                                have hlenEq : (j1 - j0).toNat = j1.toNat - j0.toNat :=
                                  bv64_sub_small hj0Le1
                                have hlenW : (j1 - j0).toNat ≤ w := by
                                  split at hj0 <;> omega
                                have hlenN : (j1 - j0).toNat ≤ n := by omega
                                have hj1LeN : j1.toNat ≤ n := by omega
                                have hj1LeIM : j1.toNat ≤ i.toNat + mv + 1 := by omega
                                sym =>
                                  fsteps_nogrp
                                  floop_inv
                                    (inv := fun (a, ()) ma =>
                                      a.toNat ≤ (j1 - j0).toNat ∧
                                      ∃ tws1 : List (BitVec 64), tws1.length = tws0.length ∧
                                        (array64 vPtr vws ⋆ array64 tmpPtr tws1 ⋆
                                          array64 rowPtr rowWs ⋆
                                          array64 sigPtr sws ⋆ array64 rnPtr rws ⋆ Rrow) ma)
                                    (μ := fun (a, ()) => (j1 - j0).toNat - a.toNat)
                                  · fjump
                                    tactic =>
                                      refine ⟨by omega, tws, htL, ?_⟩
                                      rw [hFsplit] at hml
                                      exact sep_cast hml (by dsimp only [Rrow]; fperm)
                                  · ftactic =>
                                      rename_i ma iha haLe tws1 htL1 hma
                                      sym =>
                                        fsteps_nogrp
                                        · tactic =>
                                            have haInc := bv64_add1_toNat a (by omega)
                                            rw [haInc]; omega
                                        · tactic =>
                                            have haInc := bv64_add1_toNat a (by omega)
                                            refine ⟨by rw [haInc]; omega, _, ?_,
                                              sep_cast (by assumption) (by fperm)⟩
                                            omega
                                        · ftactic =>
                                            have hmaFull :
                                                (array64 vPtr vws ⋆ array64 tmpPtr tws1 ⋆
                                                  array64 fPtr fws ⋆ array64 sigPtr sws ⋆
                                                  array64 rnPtr rws ⋆ R) ma := by
                                              rw [hFsplit]
                                              exact sep_cast hma (by dsimp only [Rrow]; fperm)
                                            clear hma
                                            sym =>
                                              floop_inv
                                                (inv := fun (a, _, ()) mb =>
                                                  mb = ma ∧ a.toNat ≤ (j1 - j0).toNat)
                                                (μ := fun (a, _, ()) => (j1 - j0).toNat - a.toNat)
                                              · fjump
                                                tactic => exact ⟨rfl, by omega⟩
                                              · ftactic =>
                                                  rename_i ihb haLe2
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        have haLt2 : a.toNat < (j1 - j0).toNat :=
                                                          by omega
                                                        have haInc := bv64_add1_toNat a (by omega)
                                                        sym =>
                                                          floop_inv
                                                            (inv := fun (_, bb, ()) mc =>
                                                              mc = ma ∧ a.toNat + 1 ≤ bb.toNat ∧
                                                              bb.toNat ≤ (j1 - j0).toNat)
                                                            (μ := fun (_, bb, ()) =>
                                                              (j1 - j0).toNat - bb.toNat)
                                                          · fjump
                                                            tactic =>
                                                              exact ⟨rfl, by rw [haInc]; omega,
                                                                by rw [haInc]; omega⟩
                                                          · ftactic =>
                                                              rename_i ihc hbbLo hbbHi
                                                              sym =>
                                                                fsteps_nogrp
                                                                · tactic =>
                                                                    have hbbInc :=
                                                                      bv64_add1_toNat bb (by omega)
                                                                    rw [hbbInc]; omega
                                                                · tactic =>
                                                                    have hbbInc :=
                                                                      bv64_add1_toNat bb (by omega)
                                                                    exact ⟨rfl,
                                                                      by rw [hbbInc]; omega,
                                                                      by rw [hbbInc]; omega⟩
                                                                · tactic => rw [haInc]; omega
                                                                · tactic =>
                                                                    exact ⟨rfl,
                                                                      by rw [haInc]; omega⟩
                                                    · fsteps_nogrp
                                                      fjoin_same
                                                      · fsteps_nogrp
                                                        · tactic => rw [hiInc]; omega
                                                        · tactic =>
                                                            refine ⟨by rw [hiInc]; omega, _, tws1,
                                                              ?_, htL1,
                                                              sep_cast (by assumption) (by fperm)⟩
                                                            omega
                                                      · fsteps_nogrp
                            · fsteps_nogrp
                              · tactic =>
                                  have hnAnd : (nAndM &&& (4294967295 : BitVec 64)).toNat = n :=
                                    hnDef
                                  rw [hnAnd]; omega
                              · tactic =>
                                  have him : (i + (nAndM >>> (32 : Nat)) + 1).toNat =
                                      i.toNat + mv + 1 := by
                                    have h1a := bv64_add_small
                                      (a := i) (b := nAndM >>> (32 : Nat))
                                      (by rw [hmShr]; omega)
                                    rw [bv64_add_small (by rw [h1a, hmShr, h1]; omega),
                                      h1a, hmShr, h1]
                                  rw [him]; omega
                      · fsteps_nogrp
                        · tactic =>
                            have his := bv64_sub_small
                              (a := i) (b := nAndM >>> (32 : Nat)) (by rw [hmShr]; omega)
                            rw [his, hmShr]; split <;> omega
                        · tactic => split <;> omega
                · tactic => exact hQ true vws tws ml hvL htL hml

/-! ## 4. `bwen_sc_compose_filter_wp` -/

private def ComposeState (outPtr kerPtr extPtr : BitVec 64) (oLen : Nat)
    (kws ews : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ ows : List (BitVec 64), ows.length = oLen ∧
    (array64 outPtr ows ⋆ array64 kerPtr kws ⋆
      (if extPtr = 0#64 then emp else array64 extPtr ews) ⋆ R) m

private def ComposeRowState (rowPtr kerPtr extPtr : BitVec 64) (w : Nat)
    (kws ews : List (BitVec 64)) (Rrow : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ rowWs : List (BitVec 64), rowWs.length = w ∧
    (array64 rowPtr rowWs ⋆ array64 kerPtr kws ⋆
      (if extPtr = 0#64 then emp else array64 extPtr ews) ⋆ Rrow) m

private def ComposeExtState (rowPtr kerPtr erowPtr : BitVec 64) (w : Nat)
    (kws erowWs : List (BitVec 64)) (Rext : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ rowWs : List (BitVec 64), rowWs.length = w ∧
    (array64 rowPtr rowWs ⋆ array64 kerPtr kws ⋆ array64 erowPtr erowWs ⋆ Rext) m

private theorem bv64_add_mul8_eq (base a b : BitVec 64) {na nb : Nat}
    (ha : a.toNat = na) (hb : b.toNat = nb) :
    base + a * (8 : BitVec 64) + b * (8 : BitVec 64) =
      base + BitVec.ofNat 64 (8 * (na + nb)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, ha, hb, BitVec.toNat_ofNat,
    show ((8 : BitVec 64)).toNat = 8 from rfl]
  rw [show na * 8 % 2 ^ 64 = (8 * na) % 2 ^ 64 by rw [Nat.mul_comm],
    show nb * 8 % 2 ^ 64 = (8 * nb) % 2 ^ 64 by rw [Nat.mul_comm],
    ← Nat.add_mod, ← Nat.mul_add]

private theorem compose_ext_split {rowPtr kerPtr extPtr erowPtr : BitVec 64}
    {w off me : Nat} {rws kws ews : List (BitVec 64)} {Rrow : Mem 64 → Prop} {m : Mem 64}
    (hExtNe : extPtr ≠ 0#64) (hBd : off + me ≤ ews.length)
    (hPtr : extPtr + BitVec.ofNat 64 (8 * off) = erowPtr)
    (hm : (array64 rowPtr rws ⋆ array64 kerPtr kws ⋆
      (if extPtr = 0#64 then emp else array64 extPtr ews) ⋆ Rrow) m) :
    ∃ (erowWs : List (BitVec 64)) (Rext : Mem 64 → Prop),
      erowWs.length = me ∧
      (array64 rowPtr rws ⋆ array64 kerPtr kws ⋆ array64 erowPtr erowWs ⋆ Rext) m ∧
      (∀ (rws' : List (BitVec 64)) (m' : Mem 64), rws'.length = w →
        (array64 rowPtr rws' ⋆ array64 kerPtr kws ⋆ array64 erowPtr erowWs ⋆ Rext) m' →
        ComposeRowState rowPtr kerPtr extPtr w kws ews Rrow m') := by
  let erowWs := (ews.drop off).take me
  let Rext : Mem 64 → Prop :=
    array64 extPtr (ews.take off) ⋆
      array64 (extPtr + BitVec.ofNat 64 (8 * (off + me))) (ews.drop (off + me)) ⋆ Rrow
  have hEsplit : array64 extPtr ews =
      (array64 erowPtr erowWs ⋆ array64 extPtr (ews.take off) ⋆
        array64 (extPtr + BitVec.ofNat 64 (8 * (off + me))) (ews.drop (off + me))) := by
    rw [array64_slice_split extPtr ews off me hBd, hPtr]; fperm
  refine ⟨erowWs, Rext, by simp only [erowWs, List.length_take, List.length_drop]; omega, ?_, ?_⟩
  · rw [ite_eq_right hExtNe, hEsplit] at hm
    exact sep_cast hm (by dsimp only [Rext]; fperm)
  · intro rws' m' hrL' hm'
    refine ⟨rws', hrL', ?_⟩
    rw [ite_eq_right hExtNe, hEsplit]
    exact sep_cast hm' (by dsimp only [Rext]; fperm)

private c0_subexpr! composeElseSub from bwen_sc_compose_filter_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 1, jnzT, to_group 1, entry, body 0]

private theorem compose_else_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {kerPtr extPtr n mv wBV me extR i rowPtr : BitVec 64}
    {J : Tup Cont [[i64]]} {kws ews : List (BitVec 64)} {Rrow : Mem 64 → Prop} {m0 : Mem 64}
    (hnMax : n.toNat ≤ 1048576) (hmLe : mv.toNat ≤ 32)
    (hwBV : wBV.toNat = 2 * mv.toNat + 1)
    (hme : me.toNat = min n.toNat (max (mv.toNat + 1) 2))
    (hmme : (mv * me).toNat = mv.toNat * me.toNat)
    (hextR : extR = extPtr + mv * me * 8)
    (hiLt : i.toNat < n.toNat)
    (hkLen : 2 * mv.toNat + 1 ≤ kws.length)
    (heLen : extPtr ≠ 0#64 → 2 * mv.toNat * min n.toNat (max (mv.toNat + 1) 2) ≤ ews.length)
    (hSt0 : ComposeRowState rowPtr kerPtr extPtr (2 * mv.toNat + 1) kws ews Rrow m0)
    (hJ : ∀ (t : BitVec 64) (m' : Mem 64),
      ComposeRowState rowPtr kerPtr extPtr (2 * mv.toNat + 1) kws ews Rrow m' → J.1 (t, ()) m') :
    wp Γ Q X (composeElseSub kerPtr extPtr n mv wBV me extR i rowPtr J) m0 := by
  unfold composeElseSub
  let w : Nat := 2 * mv.toNat + 1
  have h0 := bv64_toNat_0
  have hme33 : me.toNat ≤ 33 := by omega
  have hmeN : me.toNat ≤ n.toNat := by omega
  sym =>
    floop_inv
      (inv := fun (t, ()) mt =>
        t.toNat ≤ w ∧ ComposeRowState rowPtr kerPtr extPtr w kws ews Rrow mt)
      (μ := fun (t, ()) => w - t.toNat)
    · fjump
      tactic => exact ⟨by omega, hSt0⟩
    · ftactic =>
        rename_i mt iht htLe hStt
        rcases hStt with ⟨rws, hrL, hmt⟩
        sym =>
          fsteps_nogrp
          · tactic =>
              have htInc := bv64_add1_toNat t (by omega)
              rw [htInc]; omega
          · tactic =>
              have htInc := bv64_add1_toNat t (by omega)
              refine ⟨by rw [htInc]; omega, _, ?_, sep_cast (by assumption) (by fperm)⟩; omega
          · floop_inv
              (inv := fun (t, ()) mt2 =>
                t.toNat ≤ w ∧ ComposeRowState rowPtr kerPtr extPtr w kws ews Rrow mt2)
              (μ := fun (t, ()) => w - t.toNat)
            · fjump
              tactic => exact ⟨by omega, rws, hrL, hmt⟩
            · ftactic =>
                rename_i mt2 iht2 htLe2 hStt2
                rcases hStt2 with ⟨rws2, hrL2, hmt2⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have htLt : t.toNat < w := by omega
                      have htInc := bv64_add1_toNat t (by omega)
                      have hCur : ComposeRowState rowPtr kerPtr extPtr w kws ews Rrow mt2 :=
                        ⟨rws2, hrL2, hmt2⟩
                      sym =>
                        fjoin0 (ComposeRowState rowPtr kerPtr extPtr w kws ews Rrow)
                        · ftactic =>
                            rename_i mT hStT
                            sym =>
                              fsteps_nogrp
                              · tactic => rw [htInc]; omega
                              · tactic => exact ⟨by rw [htInc]; omega, hStT⟩
                        · fsteps_nogrp
                          · -- `eidx < m`
                            fjoin0 (ComposeRowState rowPtr kerPtr extPtr w kws ews Rrow)
                            · ftactic =>
                                rename_i mT hStT
                                sym => fsteps_nogrp; tactic => exact hStT
                            · fsteps_nogrp
                              · ftactic =>
                                  have hExtNe : extPtr ≠ 0#64 := by assumption
                                  have hewsLen := heLen hExtNe
                                  have heidx : (i + t).toNat = i.toNat + t.toNat :=
                                    bv64_add_small (by omega)
                                  have heidxLt : i.toNat + t.toNat < mv.toNat := by omega
                                  have heMulBd : (i.toNat + t.toNat) * me.toNat ≤ 32 * 33 :=
                                    Nat.mul_le_mul (by omega) hme33
                                  have heOff : ((i + t) * me).toNat =
                                      (i.toNat + t.toNat) * me.toNat := by
                                    rw [bv64_mul_small (by
                                      rw [heidx]; exact Nat.lt_of_le_of_lt heMulBd (by decide)),
                                      heidx]
                                  have heBd : (i.toNat + t.toNat) * me.toNat + me.toNat ≤
                                      ews.length := by
                                    have h1m : (i.toNat + t.toNat + 1) * me.toNat ≤
                                        mv.toNat * me.toNat := Nat.mul_le_mul_right _ heidxLt
                                    rw [Nat.succ_mul] at h1m
                                    have h2m : mv.toNat * me.toNat ≤ 2 * mv.toNat * me.toNat := by
                                      rw [Nat.mul_assoc]; omega
                                    rw [hme] at h1m h2m ⊢; omega
                                  let erowPtr := extPtr + (i + t) * me * 8
                                  have herowPtr :
                                      extPtr + BitVec.ofNat 64
                                        (8 * ((i.toNat + t.toNat) * me.toNat)) = erowPtr := by
                                    dsimp only [erowPtr]; rw [bv64_mul8_eq _ heOff]
                                  obtain ⟨erowWs, Rext, herowL, hmtE, hExtBack⟩ :=
                                    compose_ext_split (w := w) hExtNe heBd herowPtr hmt2
                                  sym =>
                                    fsteps_nogrp
                                    floop_inv
                                      (inv := fun (c, ()) mc =>
                                        c.toNat ≤ me.toNat ∧
                                        ComposeExtState rowPtr kerPtr erowPtr w kws erowWs Rext mc)
                                      (μ := fun (c, ()) => me.toNat - c.toNat)
                                    · fjump
                                      tactic => exact ⟨by omega, rws2, hrL2, hmtE⟩
                                    · ftactic =>
                                        rename_i mc ihc hcLe hStc
                                        rcases hStc with ⟨rwsC, hrLC, hmc⟩
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hcInc := bv64_add1_toNat c (by omega)
                                              sym =>
                                                fjoin0 (ComposeExtState rowPtr kerPtr erowPtr w kws
                                                  erowWs Rext)
                                                · ftactic =>
                                                    rename_i m' hS
                                                    sym =>
                                                      fsteps_nogrp
                                                      · tactic => rw [hcInc]; omega
                                                      · tactic => exact ⟨by rw [hcInc]; omega, hS⟩
                                                · fsteps_nogrp
                                                  tactic =>
                                                    refine ⟨_, ?_,
                                                      sep_cast (by assumption) (by fperm)⟩; omega
                                          · tactic => exact hExtBack rwsC mc hrLC hmc
                              · tactic => exact hCur
                          · -- `¬(eidx < m)`
                            fjoin0 (ComposeRowState rowPtr kerPtr extPtr w kws ews Rrow)
                            · ftactic =>
                                rename_i mT hStT
                                sym => fsteps_nogrp; tactic => exact hStT
                            · fsteps_nogrp
                              · -- `eidx >= n + m`
                                fjoin0 (ComposeRowState rowPtr kerPtr extPtr w kws ews Rrow)
                                · ftactic =>
                                    rename_i mT hStT
                                    sym => fsteps_nogrp; tactic => exact hStT
                                · fsteps_nogrp
                                  · ftactic =>
                                      have hExtNe : extPtr ≠ 0#64 := by assumption
                                      have hewsLen := heLen hExtNe
                                      have heidx : (i + t).toNat = i.toNat + t.toNat :=
                                        bv64_add_small (by omega)
                                      have hnm : (n + mv).toNat = n.toNat + mv.toNat :=
                                        bv64_add_small (by omega)
                                      let rIdx := i.toNat + t.toNat - (n.toNat + mv.toNat)
                                      have hrIdxLt : rIdx < mv.toNat := by dsimp only [rIdx]; omega
                                      have hrSub : (i + t - (n + mv)).toNat = rIdx := by
                                        rw [bv64_sub_small (by rw [heidx, hnm]; omega), heidx, hnm]
                                      have hrMulBd : rIdx * me.toNat ≤ 32 * 33 :=
                                        Nat.mul_le_mul (by omega) hme33
                                      have hrOff : ((i + t - (n + mv)) * me).toNat =
                                          rIdx * me.toNat := by
                                        rw [bv64_mul_small (by
                                          rw [hrSub]; exact Nat.lt_of_le_of_lt hrMulBd (by decide)),
                                          hrSub]
                                      let totOff := mv.toNat * me.toNat + rIdx * me.toNat
                                      have heBd : totOff + me.toNat ≤ ews.length := by
                                        have h1m : (rIdx + 1) * me.toNat ≤ mv.toNat * me.toNat :=
                                          Nat.mul_le_mul_right _ hrIdxLt
                                        rw [Nat.succ_mul] at h1m
                                        have h2m : mv.toNat * me.toNat + mv.toNat * me.toNat =
                                            2 * mv.toNat * me.toNat := by
                                          rw [Nat.two_mul, Nat.add_mul]
                                        dsimp only [totOff]; rw [hme] at h1m h2m ⊢; omega
                                      let erowPtr := extR + (i + t - (n + mv)) * me * 8
                                      have herowPtr :
                                          extPtr + BitVec.ofNat 64 (8 * totOff) = erowPtr := by
                                        dsimp only [erowPtr, totOff]; rw [hextR]
                                        exact (bv64_add_mul8_eq extPtr (mv * me)
                                          ((i + t - (n + mv)) * me) hmme hrOff).symm
                                      obtain ⟨erowWs, Rext, herowL, hmtE, hExtBack⟩ :=
                                        compose_ext_split (w := w) hExtNe heBd herowPtr hmt2
                                      sym =>
                                        fsteps_nogrp
                                        floop_inv
                                          (inv := fun (c, ()) mc =>
                                            c.toNat ≤ me.toNat ∧
                                            ComposeExtState rowPtr kerPtr erowPtr w kws erowWs
                                              Rext mc)
                                          (μ := fun (c, ()) => me.toNat - c.toNat)
                                        · fjump
                                          tactic => exact ⟨by omega, rws2, hrL2, hmtE⟩
                                        · ftactic =>
                                            rename_i mc ihc hcLe hStc
                                            rcases hStc with ⟨rwsC, hrLC, hmc⟩
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hcInc := bv64_add1_toNat c (by omega)
                                                  sym =>
                                                    fjoin0 (ComposeExtState rowPtr kerPtr erowPtr w
                                                      kws erowWs Rext)
                                                    · ftactic =>
                                                        rename_i m' hS
                                                        sym =>
                                                          fsteps_nogrp
                                                          · tactic => rw [hcInc]; omega
                                                          · tactic =>
                                                              exact ⟨by rw [hcInc]; omega, hS⟩
                                                    · fsteps_nogrp
                                                      tactic =>
                                                        refine ⟨_, ?_,
                                                          sep_cast (by assumption) (by fperm)⟩
                                                        omega
                                              · tactic => exact hExtBack rwsC mc hrLC hmc
                                  · tactic => exact hCur
                              · -- interior `eidx`
                                fsteps_nogrp
                                fjoin0 (ComposeRowState rowPtr kerPtr extPtr w kws ews Rrow)
                                · ftactic =>
                                    rename_i mT hStT
                                    sym => fsteps_nogrp; tactic => exact hStT
                                · fsteps_nogrp
                                  tactic =>
                                    refine ⟨_, ?_, sep_cast (by assumption) (by fperm)⟩; omega
                  · tactic => exact hJ t mt2 ⟨rws2, hrL2, hmt2⟩

public theorem bwen_sc_compose_filter_wp (Γ : Env) :
    ∀ xs m Q X, bwenScComposeFilterSpec xs m Q X →
      Func.wp Γ bwen_sc_compose_filter_body xs m Q X := by
  rintro ⟨kerPtr, extPtr, n, mv, outPtr, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  unfold Func.wp bwen_sc_compose_filter_body
  have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1
  have h2 := bv64_toNat_2
  have h32 := bv64_toNat_32
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (by omega)))
    · ftactic =>
        have hKerNe : kerPtr ≠ 0#64 := by assumption
        have hOutNe : outPtr ≠ 0#64 := by assumption
        have hn1 : 1 ≤ n.toNat := bv64_toNat_ne_zero (by assumption)
        have hmLe : mv.toNat ≤ 32 := by omega
        obtain ⟨hnMax, kws, ews, ows0, R, hm0, hkLen, heLen, hoLen, hQ⟩ :=
          hGood hKerNe hOutNe hn1 hmLe
        unfold bwenMaxDim at hnMax
        let w : Nat := 2 * mv.toNat + 1
        have hwBV : ((2 : BitVec 64) * mv + 1).toNat = w := by
          have h2m : ((2 : BitVec 64) * mv).toNat = 2 * mv.toNat :=
            bv64_mul_small (by rw [h2]; omega)
          rw [bv64_add_small (by rw [h2m, h1]; omega), h2m, h1]
        sym =>
          fsteps_nogrp
          fjoin_same (fun (mx : BitVec 64) => mx.toNat = max (mv.toNat + 1) 2)
          · ftactic =>
              rename_i mx hmx
              sym =>
                fjoin_same (fun (me : BitVec 64) =>
                  me.toNat = min n.toNat (max (mv.toNat + 1) 2))
                · ftactic =>
                    rename_i me hme
                    have hme1 : 1 ≤ me.toNat := by omega
                    have hmeN : me.toNat ≤ n.toNat := by omega
                    have hme33 : me.toNat ≤ 33 := by omega
                    have hmmeLe : mv.toNat * me.toNat ≤ 32 * 33 := Nat.mul_le_mul hmLe hme33
                    have hmme : (mv * me).toNat = mv.toNat * me.toNat :=
                      bv64_mul_small (by omega)
                    sym =>
                      fsteps_nogrp
                      floop_inv
                        (inv := fun (i, ()) ml =>
                          i.toNat ≤ n.toNat ∧
                          ComposeState outPtr kerPtr extPtr ows0.length kws ews R ml)
                        (μ := fun (i, ()) => n.toNat - i.toNat)
                      · fjump
                        tactic => exact ⟨by omega, ows0, rfl, hm0⟩
                      · ftactic =>
                          rename_i ml ihi hiLe hSt
                          rcases hSt with ⟨ows, hoL, hml⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hiLt : i.toNat < n.toNat := by assumption
                                have hiInc := bv64_add1_toNat i (by omega)
                                have hrowBd : i.toNat * w + w ≤ ows.length := by
                                  have hmul : (i.toNat + 1) * w ≤ n.toNat * w :=
                                    Nat.mul_le_mul_right w hiLt
                                  rw [Nat.succ_mul] at hmul
                                  exact Nat.le_trans hmul (hoL.symm ▸ hoLen)
                                have hrowOff : (i * (2 * mv + 1)).toNat = i.toNat * w := by
                                  have hbd : i.toNat * w ≤ 1048576 * 65 :=
                                    Nat.mul_le_mul (by omega) (by omega)
                                  rw [bv64_mul_small (by rw [hwBV]; omega), hwBV]
                                let rowPtr : BitVec 64 := outPtr + i * (2 * mv + 1) * 8
                                have hrowPtr : outPtr + BitVec.ofNat 64 (8 * (i.toNat * w)) =
                                    rowPtr := by
                                  dsimp only [rowPtr]; rw [bv64_mul8_eq _ hrowOff]
                                let row0 := (ows.drop (i.toNat * w)).take w
                                have hrow0L : row0.length = w := by
                                  simp only [row0, List.length_take, List.length_drop]; omega
                                let preWs := ows.take (i.toNat * w)
                                let postWs := ows.drop (i.toNat * w + w)
                                have hpreL : preWs.length = i.toNat * w :=
                                  List.length_take_of_le (by omega)
                                let Rrow : Mem 64 → Prop :=
                                  array64 outPtr preWs ⋆
                                    array64 (outPtr + BitVec.ofNat 64 (8 * (i.toNat * w + w)))
                                      postWs ⋆ R
                                have hOsplit : array64 outPtr ows =
                                    (array64 rowPtr row0 ⋆ array64 outPtr preWs ⋆
                                      array64 (outPtr + BitVec.ofNat 64 (8 * (i.toNat * w + w)))
                                        postWs) := by
                                  rw [array64_slice_split outPtr ows (i.toNat * w) w hrowBd,
                                    hrowPtr]; fperm
                                have hRowInit :
                                    ComposeRowState rowPtr kerPtr extPtr w kws ews Rrow ml := by
                                  refine ⟨row0, hrow0L, ?_⟩
                                  rw [hOsplit] at hml
                                  exact sep_cast hml (by dsimp only [Rrow]; fperm)
                                have hRowExit : ∀ m',
                                    ComposeRowState rowPtr kerPtr extPtr w kws ews Rrow m' →
                                    ComposeState outPtr kerPtr extPtr ows0.length kws ews R m' := by
                                  rintro m' ⟨rws, hrL, hm'⟩
                                  refine ⟨preWs ++ rws ++ postWs, by
                                    simp only [List.length_append, hpreL, hrL, postWs,
                                      List.length_drop]; omega, ?_⟩
                                  rw [← array64_slice_join outPtr preWs rws postWs hpreL hrL,
                                    hrowPtr]
                                  exact sep_cast hm' (by dsimp only [Rrow]; fperm)
                                clear hml
                                sym =>
                                  fjoin (fun (_, ()) m' =>
                                    ComposeRowState rowPtr kerPtr extPtr w kws ews Rrow m')
                                  · ftactic =>
                                      rename_i m1 hSt1
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => rw [hiInc]; omega
                                        · tactic => exact ⟨by rw [hiInc]; omega, hRowExit m1 hSt1⟩
                                  · fjoin0 (ComposeRowState rowPtr kerPtr extPtr w kws ews Rrow)
                                    · ftactic =>
                                        rename_i hJ1 _ mE hStE
                                        exact compose_else_wp hnMax hmLe hwBV hme hmme rfl hiLt
                                          hkLen heLen hStE fun t m' h => hJ1 (t, ()) m' h
                                    · fsteps_nogrp
                                      · floop_inv
                                          (inv := fun (t, ()) mt =>
                                            t.toNat ≤ w ∧
                                            ComposeRowState rowPtr kerPtr extPtr w kws ews Rrow mt)
                                          (μ := fun (t, ()) => w - t.toNat)
                                        · fjump
                                          tactic => exact ⟨by omega, hRowInit⟩
                                        · ftactic =>
                                            rename_i mt iht htLe hStt
                                            rcases hStt with ⟨rws, hrL, hmt⟩
                                            sym =>
                                              fsteps_nogrp
                                              · tactic =>
                                                  have htInc := bv64_add1_toNat t (by omega)
                                                  rw [htInc]; omega
                                              · tactic =>
                                                  have htInc := bv64_add1_toNat t (by omega)
                                                  refine ⟨by rw [htInc]; omega, _, ?_,
                                                    sep_cast (by assumption) (by fperm)⟩; omega
                                              · tactic => exact ⟨rws, hrL, hmt⟩
                                      · tactic => exact hRowInit
                                      · tactic => exact hRowInit
                            · tactic => exact hQ true ows ml hoL hml
                · fsteps_nogrp
                  · tactic => omega
                  · tactic => omega
          · fsteps_nogrp
            · tactic =>
                have hm1 := bv64_add1_toNat mv (by omega)
                rw [hm1]; omega
            · tactic => omega

/-! ## 5. `bwen_sc_build_edge_extrap_wp` -/

private theorem array64_split4_64 (p : BitVec 64) (xs : List (BitVec 64)) (h : 256 ≤ xs.length) :
    array64 p xs =
      (array64 p (xs.take 64) ⋆
        array64 (p + 512#64) ((xs.drop 64).take 64) ⋆
        array64 (p + 1024#64) ((xs.drop 128).take 64) ⋆
        array64 (p + 1536#64) ((xs.drop 192).take 64) ⋆
        array64 (p + 2048#64) (xs.drop 256)) := by
  rw [array64_split_at p xs 64 (by omega),
    array64_split_add p (xs.drop 64) 64 64 (by simp only [List.length_drop]; omega),
    List.drop_drop,
    array64_split_add p (xs.drop 128) 128 64 (by simp only [List.length_drop]; omega),
    List.drop_drop,
    array64_split_add p (xs.drop 192) 192 64 (by simp only [List.length_drop]; omega),
    List.drop_drop]
  change (array64 p (xs.take 64) ⋆
      (array64 (p + 512#64) ((xs.drop 64).take 64) ⋆
        (array64 (p + 1024#64) ((xs.drop 128).take 64) ⋆
          (array64 (p + 1536#64) ((xs.drop 192).take 64) ⋆
            array64 (p + 2048#64) (xs.drop 256))))) = _
  sep_perm

private theorem array64_join4_64 (p : BitVec 64) (s0 s1 s2 s3 s4 : List (BitVec 64))
    (h0 : s0.length = 64) (h1 : s1.length = 64) (h2 : s2.length = 64) (h3 : s3.length = 64) :
    (array64 p s0 ⋆ array64 (p + 512#64) s1 ⋆ array64 (p + 1024#64) s2 ⋆
      array64 (p + 1536#64) s3 ⋆ array64 (p + 2048#64) s4) =
      array64 p (s0 ++ s1 ++ s2 ++ s3 ++ s4) := by
  rw [array64_append, array64_append, array64_append, array64_append]
  simp only [List.length_append, h0, h1, h2, h3, sep_assoc]

private def EdgeState (outPtr scrPtr gridPtr : BitVec 64) (oLen : Nat)
    (gws : List (BitVec 64)) (Rscr : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ ows ge gt ew uu : List (BitVec 64),
    ows.length = oLen ∧ ge.length = 64 ∧ gt.length = 64 ∧ ew.length = 64 ∧ uu.length = 64 ∧
    (array64 outPtr ows ⋆ array64 scrPtr ge ⋆ array64 (scrPtr + 512#64) gt ⋆
      array64 (scrPtr + 1024#64) ew ⋆ array64 (scrPtr + 1536#64) uu ⋆
      (if gridPtr = 0#64 then emp else array64 gridPtr gws) ⋆ Rscr) m

private def EdgeSideState (outPtrS scrPtr gridPtr : BitVec 64) (sLen : Nat)
    (gws : List (BitVec 64)) (Rside : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ owsS ge gt ew uu : List (BitVec 64),
    owsS.length = sLen ∧ ge.length = 64 ∧ gt.length = 64 ∧ ew.length = 64 ∧ uu.length = 64 ∧
    (array64 outPtrS owsS ⋆ array64 scrPtr ge ⋆ array64 (scrPtr + 512#64) gt ⋆
      array64 (scrPtr + 1024#64) ew ⋆ array64 (scrPtr + 1536#64) uu ⋆
      (if gridPtr = 0#64 then emp else array64 gridPtr gws) ⋆ Rside) m

private c0_subexpr! edgeLoopSub from bwen_sc_build_edge_extrap_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1]

private theorem edge_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSinCos : Γ.Has "bwen_sc_sin_cos" bwenScSinCosSpec)
    {gridPtr n mv outPtr scrPtr me g0l dl gn1 dr : BitVec 64}
    {oLen : Nat} {gws : List (BitVec 64)} {Rscr : Mem 64 → Prop} {m0 : Mem 64}
    (hn1 : 1 ≤ n.toNat) (hnMax : n.toNat ≤ 1048576)
    (hm1 : 1 ≤ mv.toNat) (hmLe : mv.toNat ≤ 32)
    (hme : me.toNat = min n.toNat (max (mv.toNat + 1) 2))
    (hgLen : gridPtr ≠ 0#64 → gws.length = n.toNat)
    (hoLen : 2 * mv.toNat * min n.toNat (max (mv.toNat + 1) 2) ≤ oLen)
    (hSt0 : EdgeState outPtr scrPtr gridPtr oLen gws Rscr m0)
    (hQ : ∀ m', EdgeState outPtr scrPtr gridPtr oLen gws Rscr m' → Q (true, ()) m') :
    wp Γ Q X (edgeLoopSub gridPtr n mv outPtr scrPtr me
      (scrPtr + 512#64) (scrPtr + 1024#64) (scrPtr + 1536#64) g0l dl gn1 dr) m0 := by
  unfold edgeLoopSub
  have h0 := bv64_toNat_0
  have h2 := bv64_toNat_2
  have hme1 : 1 ≤ me.toNat := by omega
  have hmeN : me.toNat ≤ n.toNat := by omega
  have hme33 : me.toNat ≤ 33 := by omega
  have hmmeLe : mv.toNat * me.toNat ≤ 32 * 33 := Nat.mul_le_mul hmLe hme33
  have hmme : (mv * me).toNat = mv.toNat * me.toNat := bv64_mul_small (by omega)
  let sLen : Nat := mv.toNat * me.toNat
  have h2sLen : 2 * sLen ≤ oLen := by dsimp only [sLen]; rw [hme, ← Nat.mul_assoc]; exact hoLen
  sym =>
    floop_inv
      (inv := fun (side, ()) ml =>
        side.toNat ≤ 2 ∧ EdgeState outPtr scrPtr gridPtr oLen gws Rscr ml)
      (μ := fun (side, ()) => 2 - side.toNat)
    · fjump
      tactic => exact ⟨by omega, hSt0⟩
    · ftactic =>
        rename_i ml ihs hsideLe hSt
        rcases hSt with ⟨ows, ge0, gt0, ew0, uu0, hoL, hgeL, hgtL, hewL, huuL, hml⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hsideLt : side.toNat < 2 := by omega
              have hsideInc := bv64_add1_toNat side (by omega)
              have hsOff : (side * (mv * me)).toNat = side.toNat * sLen := by
                have hbd : side.toNat * sLen ≤ 2 * (32 * 33) :=
                  Nat.mul_le_mul (by omega) hmmeLe
                rw [bv64_mul_small (by
                  rw [hmme]; exact Nat.lt_of_le_of_lt hbd (by decide)), hmme]
              have hsBd : side.toNat * sLen + sLen ≤ ows.length := by
                have hmul : (side.toNat + 1) * sLen ≤ 2 * sLen :=
                  Nat.mul_le_mul_right sLen hsideLt
                rw [Nat.succ_mul] at hmul; omega
              let outPtrS : BitVec 64 := outPtr + side * (mv * me) * 8
              have houtPtrS : outPtr + BitVec.ofNat 64 (8 * (side.toNat * sLen)) = outPtrS := by
                dsimp only [outPtrS]; rw [bv64_mul8_eq _ hsOff]
              let preO := ows.take (side.toNat * sLen)
              let curO := (ows.drop (side.toNat * sLen)).take sLen
              let postO := ows.drop (side.toNat * sLen + sLen)
              have hpreOL : preO.length = side.toNat * sLen := List.length_take_of_le (by omega)
              have hcurOL : curO.length = sLen := by
                simp only [curO, List.length_take, List.length_drop]; omega
              let Rside : Mem 64 → Prop :=
                array64 outPtr preO ⋆
                  array64 (outPtr + BitVec.ofNat 64 (8 * (side.toNat * sLen + sLen))) postO ⋆
                  Rscr
              have hOsplit : array64 outPtr ows =
                  (array64 outPtrS curO ⋆ array64 outPtr preO ⋆
                    array64 (outPtr + BitVec.ofNat 64 (8 * (side.toNat * sLen + sLen))) postO) := by
                rw [array64_slice_split outPtr ows (side.toNat * sLen) sLen hsBd, houtPtrS]; fperm
              have hSideInit : EdgeSideState outPtrS scrPtr gridPtr sLen gws Rside ml := by
                refine ⟨curO, ge0, gt0, ew0, uu0, hcurOL, hgeL, hgtL, hewL, huuL, ?_⟩
                rw [hOsplit] at hml
                exact sep_cast hml (by dsimp only [Rside]; fperm)
              have hSideExit : ∀ m', EdgeSideState outPtrS scrPtr gridPtr sLen gws Rside m' →
                  EdgeState outPtr scrPtr gridPtr oLen gws Rscr m' := by
                rintro m' ⟨owsS, ge', gt', ew', uu', hsL, h1, h2, h3, h4, hm'⟩
                refine ⟨preO ++ owsS ++ postO, ge', gt', ew', uu', by
                  simp only [List.length_append, hpreOL, hsL, postO, List.length_drop]; omega,
                  h1, h2, h3, h4, ?_⟩
                rw [← array64_slice_join outPtr preO owsS postO hpreOL hsL, houtPtrS]
                exact sep_cast hm' (by dsimp only [Rside]; fperm)
              clear hml
              sym =>
                fsteps_nogrp
                floop_inv
                  (inv := fun (j, ()) mj =>
                    j.toNat ≤ me.toNat ∧ EdgeSideState outPtrS scrPtr gridPtr sLen gws Rside mj)
                  (μ := fun (j, ()) => me.toNat - j.toNat)
                · fjump
                  tactic => exact ⟨by omega, hSideInit⟩
                · ftactic =>
                    rename_i mj ihj hjLe hStj
                    rcases hStj with ⟨owsS, ge, gt, ew, uu, hsL, hge, hgt, hew, huu, hmj⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hjLt : j.toNat < me.toNat := by assumption
                          have hjInc := bv64_add1_toNat j (by omega)
                          sym =>
                            fcall hSinCos; rename_i sc _
                            fsteps_nogrp
                            fjoin_same
                            · fjoin0 (EdgeSideState outPtrS scrPtr gridPtr sLen gws Rside)
                              · ftactic =>
                                  rename_i m1 hSt1
                                  sym =>
                                    fsteps_nogrp
                                    · tactic => rw [hjInc]; omega
                                    · tactic => exact ⟨by rw [hjInc]; omega, hSt1⟩
                              · fsteps_nogrp
                                · fjoin_same
                                  · fsteps_nogrp
                                    tactic =>
                                      refine ⟨owsS, _, gt, _, uu, hsL, ?_, hgt, ?_, huu,
                                        sep_cast (by assumption) (by fperm)⟩ <;> omega
                                  · fsteps_nogrp
                                    ftactic =>
                                      have hGNe : gridPtr ≠ 0#64 := by assumption
                                      have hGL := hgLen hGNe
                                      rw [ite_eq_right hGNe] at hmj
                                      sym => fsteps_nogrp
                                · fsteps_nogrp
                                  fjoin_same
                                  · fsteps_nogrp
                                    tactic =>
                                      refine ⟨owsS, _, gt, _, uu, hsL, ?_, hgt, ?_, huu,
                                        sep_cast (by assumption) (by fperm)⟩ <;> omega
                                  · fsteps_nogrp
                                    ftactic =>
                                      have hGNe : gridPtr ≠ 0#64 := by assumption
                                      have hGL := hgLen hGNe
                                      rw [ite_eq_right hGNe] at hmj
                                      sym => fsteps_nogrp
                            · fsteps_nogrp
                      · -- Loop 2: `while (r < m)` fill `gt[r]`
                        floop_inv
                          (inv := fun (r, ()) mr =>
                            r.toNat ≤ mv.toNat ∧
                            EdgeSideState outPtrS scrPtr gridPtr sLen gws Rside mr)
                          (μ := fun (r, ()) => mv.toNat - r.toNat)
                        · fjump
                          tactic => exact ⟨by omega, owsS, ge, gt, ew, uu, hsL, hge, hgt, hew,
                            huu, hmj⟩
                        · ftactic =>
                            rename_i mr ihr hrLe hStr
                            rcases hStr with ⟨owsS2, ge2, gt2, ew2, uu2, hsL2, hge2, hgt2, hew2,
                              huu2, hmr⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hrInc := bv64_add1_toNat r (by omega)
                                  sym =>
                                    fjoin_same
                                    · fsteps_nogrp
                                      · tactic => rw [hrInc]; omega
                                      · tactic =>
                                          refine ⟨by rw [hrInc]; omega, owsS2, ge2, _, ew2, uu2,
                                            hsL2, hge2, ?_, hew2, huu2,
                                            sep_cast (by assumption) (by fperm)⟩; omega
                                    · fsteps_nogrp
                              · -- Loop 3 (`scale`), Loop 4 (`sw/su/suu`), Loop 5/6 (`out`)
                                fsteps_nogrp
                                floop_inv
                                  (inv := fun (j, _, ()) ms => ms = mr ∧ j.toNat ≤ me.toNat)
                                  (μ := fun (j, _, ()) => me.toNat - j.toNat)
                                · fjump
                                  tactic => exact ⟨rfl, by omega⟩
                                · ftactic =>
                                    rename_i ihsc hjLe3
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hjInc := bv64_add1_toNat j (by omega)
                                          sym =>
                                            fjoin_same
                                            · fsteps_nogrp
                                              · tactic => rw [hjInc]; omega
                                              · tactic => exact ⟨rfl, by rw [hjInc]; omega⟩
                                            · fsteps_nogrp
                                      · -- Loop 4: `uu[j]`, `sw`, `su`, `suu`
                                        floop_inv
                                          (inv := fun (j, _, _, _, ()) mu =>
                                            j.toNat ≤ me.toNat ∧
                                            EdgeSideState outPtrS scrPtr gridPtr sLen gws Rside mu)
                                          (μ := fun (j, _, _, _, ()) => me.toNat - j.toNat)
                                        · fjump
                                          tactic =>
                                            exact ⟨by omega, owsS2, ge2, gt2, ew2, uu2, hsL2, hge2,
                                              hgt2, hew2, huu2, hmr⟩
                                        · ftactic =>
                                            rename_i mu ihu hjLe4 hStu
                                            rcases hStu with ⟨owsS3, ge3, gt3, ew3, uu3, hsL3, hge3,
                                              hgt3, hew3, huu3, hmu⟩
                                            sym =>
                                              fsteps_nogrp
                                              · tactic =>
                                                  have hjInc := bv64_add1_toNat j (by omega)
                                                  rw [hjInc]; omega
                                              · tactic =>
                                                  have hjInc := bv64_add1_toNat j (by omega)
                                                  refine ⟨by rw [hjInc]; omega, owsS3, ge3, gt3,
                                                    ew3, _, hsL3, hge3, hgt3, hew3, ?_,
                                                    sep_cast (by assumption) (by fperm)⟩; omega
                                              · -- Loop 5: `while (r < m)`
                                                fsteps_nogrp
                                                floop_inv
                                                  (inv := fun (_, r5, ()) mo =>
                                                    r5.toNat ≤ mv.toNat ∧
                                                    EdgeSideState outPtrS scrPtr gridPtr sLen gws
                                                      Rside mo)
                                                  (μ := fun (_, r5, ()) => mv.toNat - r5.toNat)
                                                · fjump
                                                  tactic =>
                                                    exact ⟨by omega, owsS3, ge3, gt3, ew3, uu3,
                                                      hsL3, hge3, hgt3, hew3, huu3, hmu⟩
                                                · ftactic =>
                                                    rename_i mo iho hrLe5 hSto
                                                    rcases hSto with ⟨owsS4, ge4, gt4, ew4, uu4,
                                                      hsL4, hge4, hgt4, hew4, huu4, hmo⟩
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          have hrLt5 : r5.toNat < mv.toNat :=
                                                            by assumption
                                                          have hrInc :=
                                                            bv64_add1_toNat r5 (by omega)
                                                          have hrMeBd : r5.toNat * me.toNat +
                                                              me.toNat ≤ sLen := by
                                                            have hmul : (r5.toNat + 1) * me.toNat ≤
                                                                mv.toNat * me.toNat :=
                                                              Nat.mul_le_mul_right _ hrLt5
                                                            rw [Nat.succ_mul] at hmul; exact hmul
                                                          sym =>
                                                            floop_inv
                                                              (inv := fun (j, ()) mj5 =>
                                                                j.toNat ≤ me.toNat ∧
                                                                EdgeSideState outPtrS scrPtr gridPtr
                                                                  sLen gws Rside mj5)
                                                              (μ := fun (j, ()) =>
                                                                me.toNat - j.toNat)
                                                            · fjump
                                                              tactic =>
                                                                exact ⟨by omega, owsS4, ge4, gt4,
                                                                  ew4, uu4, hsL4, hge4, hgt4, hew4,
                                                                  huu4, hmo⟩
                                                            · ftactic =>
                                                                rename_i mj5 ihj5 hjLe5 hStj5
                                                                rcases hStj5 with ⟨owsS5, ge5, gt5,
                                                                  ew5, uu5, hsL5, hge5, hgt5, hew5,
                                                                  huu5, hmj5⟩
                                                                sym =>
                                                                  fsteps_nogrp
                                                                  · ftactic =>
                                                                      have hjInc :=
                                                                        bv64_add1_toNat j (by omega)
                                                                      sym =>
                                                                        fjoin0 (EdgeSideState
                                                                          outPtrS scrPtr gridPtr
                                                                          sLen gws Rside)
                                                                        · ftactic =>
                                                                            rename_i m' hS
                                                                            sym =>
                                                                              fsteps_nogrp
                                                                              · tactic =>
                                                                                  rw [hjInc]; omega
                                                                              · tactic =>
                                                                                  exact ⟨by
                                                                                    rw [hjInc]
                                                                                    omega, hS⟩
                                                                        · fsteps_nogrp
                                                                          · fjoin_same
                                                                            · fsteps_nogrp
                                                                              tactic =>
                                                                                refine ⟨_, ge5, gt5,
                                                                                  ew5, uu5, ?_,
                                                                                  hge5, hgt5, hew5,
                                                                                  huu5, sep_cast
                                                                                    (by assumption)
                                                                                    (by fperm)⟩
                                                                                omega
                                                                            · fsteps_nogrp
                                                                          · tactic =>
                                                                              refine ⟨_, ge5, gt5,
                                                                                ew5, uu5, ?_, hge5,
                                                                                hgt5, hew5, huu5,
                                                                                sep_cast
                                                                                  (by assumption)
                                                                                  (by fperm)⟩
                                                                              omega
                                                                  · tactic => rw [hrInc]; omega
                                                                  · tactic =>
                                                                      exact ⟨by rw [hrInc]; omega,
                                                                        owsS5, ge5, gt5, ew5, uu5,
                                                                        hsL5, hge5, hgt5, hew5,
                                                                        huu5, hmj5⟩
                                                      · tactic => rw [hsideInc]; omega
                                                      · tactic =>
                                                          exact ⟨by rw [hsideInc]; omega,
                                                            hSideExit mo ⟨owsS4, ge4, gt4, ew4, uu4,
                                                              hsL4, hge4, hgt4, hew4, huu4, hmo⟩⟩
          · tactic =>
              exact ⟨ows, ge0, gt0, ew0, uu0, hoL, hgeL, hgtL, hewL, huuL, hml⟩

public theorem bwen_sc_build_edge_extrap_wp (Γ : Env)
    (hSinCos : Γ.Has "bwen_sc_sin_cos" bwenScSinCosSpec) :
    ∀ xs m Q X, bwenScBuildEdgeExtrapSpec xs m Q X →
      Func.wp Γ bwen_sc_build_edge_extrap_body xs m Q X := by
  rintro ⟨gridPtr, n, mv, outPtr, scrPtr, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  unfold Func.wp bwen_sc_build_edge_extrap_body
  have h0 := bv64_toNat_0
  have h1 := bv64_toNat_1
  have h2 := bv64_toNat_2
  have h32 := bv64_toNat_32
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (by omega)))
    · tactic =>
        have hOutNe : outPtr ≠ 0#64 := by assumption
        have hScrNe : scrPtr ≠ 0#64 := by assumption
        have hn1 : 1 ≤ n.toNat := bv64_toNat_ne_zero (by assumption)
        have hmLe : mv.toNat ≤ 32 := by omega
        obtain ⟨_, _, ows0, sws0, _, hm0, _, _, _, hQ⟩ := hGood hOutNe hScrNe hn1 hmLe
        exact hQ true ows0 sws0 mem rfl rfl hm0
    · ftactic =>
        have hOutNe : outPtr ≠ 0#64 := by assumption
        have hScrNe : scrPtr ≠ 0#64 := by assumption
        have hn1 : 1 ≤ n.toNat := bv64_toNat_ne_zero (by assumption)
        have hmLe : mv.toNat ≤ 32 := by omega
        have hm1 : 1 ≤ mv.toNat := bv64_toNat_ne_zero (by assumption)
        obtain ⟨hnMax, gws, ows0, sws0, R, hm0, hgLen, hoLen, hsLen, hQ⟩ :=
          hGood hOutNe hScrNe hn1 hmLe
        unfold bwenMaxDim at hnMax
        sym =>
          fjoin_same (fun (mx : BitVec 64) => mx.toNat = max (mv.toNat + 1) 2)
          · ftactic =>
              rename_i mx hmx
              sym =>
                fjoin_same (fun (me : BitVec 64) =>
                  me.toNat = min n.toNat (max (mv.toNat + 1) 2))
                · ftactic =>
                    rename_i me hme
                    sym =>
                      fsteps_nogrp
                      fjoin_same
                      · fjoin_same
                        · fjoin_same
                          · fjoin_same
                            · fjoin_same
                              · fjoin_same
                                · ftactic =>
                                    let restWs := sws0.drop 256
                                    let Rscr : Mem 64 → Prop :=
                                      array64 (scrPtr + 2048#64) restWs ⋆ R
                                    have hSsplit := array64_split4_64 scrPtr sws0 hsLen
                                    have hSt0 :
                                        EdgeState outPtr scrPtr gridPtr ows0.length gws
                                          Rscr mem := by
                                      refine ⟨ows0, sws0.take 64, (sws0.drop 64).take 64,
                                        (sws0.drop 128).take 64, (sws0.drop 192).take 64,
                                        rfl, List.length_take_of_le (by omega),
                                        by simp only [List.length_take, List.length_drop]; omega,
                                        by simp only [List.length_take, List.length_drop]; omega,
                                        by simp only [List.length_take, List.length_drop]; omega,
                                        ?_⟩
                                      rw [hSsplit] at hm0
                                      exact sep_cast hm0 (by dsimp only [Rscr]; fperm)
                                    exact edge_loop_wp hSinCos hn1 hnMax hm1 hmLe hme hgLen
                                      hoLen hSt0 fun m' hSt' => by
                                        rcases hSt' with ⟨ows', ge', gt', ew', uu', hoL',
                                          h0L, h1L, h2L, h3L, hm'⟩
                                        refine hQ true ows' (ge' ++ gt' ++ ew' ++ uu' ++
                                          restWs) m' hoL' (by
                                            simp only [List.length_append, h0L, h1L, h2L,
                                              h3L, restWs, List.length_drop]; omega) ?_
                                        rw [← array64_join4_64 scrPtr ge' gt' ew' uu' restWs
                                          h0L h1L h2L h3L]
                                        exact sep_cast hm' (by dsimp only [Rscr]; fperm)
                                · fsteps_nogrp
                              · fjoin0_same
                                · fsteps_nogrp
                                · fsteps_nogrp
                                  ftactic =>
                                    have hGNe : gridPtr ≠ 0#64 := by assumption
                                    have hGL := hgLen hGNe
                                    rw [ite_eq_right hGNe] at hm0
                                    sym => fsteps_nogrp
                            · fsteps_nogrp
                              ftactic =>
                                have hGNe : gridPtr ≠ 0#64 := by assumption
                                have hGL := hgLen hGNe
                                rw [ite_eq_right hGNe] at hm0
                                sym => fsteps_nogrp
                          · fsteps_nogrp
                        · fsteps_nogrp
                          ftactic =>
                            have hGNe : gridPtr ≠ 0#64 := by assumption
                            have hGL := hgLen hGNe
                            rw [ite_eq_right hGNe] at hm0
                            sym => fsteps_nogrp
                      · fsteps_nogrp
                        ftactic =>
                          have hGNe : gridPtr ≠ 0#64 := by assumption
                          have hGL := hgLen hGNe
                          rw [ite_eq_right hGNe] at hm0
                          sym => fsteps_nogrp
                · fsteps_nogrp
                  · tactic => omega
                  · tactic => omega
          · fsteps_nogrp
            · tactic =>
                have hmInc := bv64_add1_toNat mv (by omega)
                rw [hmInc]; omega
            · tactic => omega

/-! ## 6. Re-exported WP Proofs from `BuilderFilter2` -/

public theorem bwen_sc_cap_sigma_and_spikes_wp (Γ : Env)
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec) :
    ∀ xs m Q X, bwenScCapSigmaAndSpikesSpec xs m Q X →
      Func.wp Γ bwen_sc_cap_sigma_and_spikes_body xs m Q X :=
  BuilderFilter2.bwen_sc_cap_sigma_and_spikes_wp Γ hSort

public theorem bwen_sc_form_normal_and_chol_wp (Γ : Env) :
    ∀ xs m Q X, bwenScFormNormalAndCholSpec xs m Q X →
      Func.wp Γ bwen_sc_form_normal_and_chol_body xs m Q X :=
  BuilderFilter2.bwen_sc_form_normal_and_chol_wp Γ

#assert_std3 bwen_sc_build_edge_extrap_wp
#assert_std3 bwen_sc_compose_filter_wp
#assert_std3 bwen_sc_colored_var_banded_wp
#assert_std3 bwen_sc_ar_levinson_durbin_wp
#assert_std3 bwen_sc_cap_sigma_and_spikes_wp
#assert_std3 bwen_sc_form_normal_and_chol_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderFilter
