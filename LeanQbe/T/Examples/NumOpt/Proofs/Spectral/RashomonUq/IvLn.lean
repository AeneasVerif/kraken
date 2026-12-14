/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Helpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Grind
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.RashomonUq.IvLn`: FrameCalc V2 WP Proof for `iv_ln_f64` (`<= std3`)

Verifies `iv_ln_f64(x, lo_out, hi_out)` against `ivLnF64Spec` via `c0_subexpr!`-sliced phases
(`lnAfterNorm`, `lnAfterNum`, `lnLoopSub`, `lnPostSub`):
1. Fails closed on non-finite or `≤ 0.0` input.
2. Exact IEEE-754 subnormal normalization (`* 2^54`) and mantissa range reduction into
   `m ∈ [√2/2, √2] ⊂ [7/10, 15/10]`.
3. Outward-rounded odd Taylor loop `d = 3, 5, ..., 13` enclosing `atanhPolyQ 13`, exact rational
   remainder `2 * v_hi^15 / (15 * (1 - v_hi^2))`, sign reflection for `m < 1`, and exponent
   recombination `e * [LN2_LO, LN2_HI]` into `LnBracket`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.IvLn

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Src.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.RatBridge
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Odd-Taylor Loop Invariant & Helper Lemmas -/

private def atanhHalfSumQ (v : Rat) (cnt : Nat) : Rat :=
  (List.range cnt).foldl
    (fun acc j => acc + ratPow v (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) 0

private theorem ratPow_one_eq (v : Rat) : ratPow v 1 = v := by
  rw [ratPow_succ, ratPow_zero]; grind

private theorem atanhHalfSumQ_one (v : Rat) : atanhHalfSumQ v 1 = v := by
  unfold atanhHalfSumQ
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil,
    Nat.mul_zero, Nat.zero_add, ratPow_one_eq]
  change 0 + v / ((1 : Nat) : Rat) = v
  rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind

private theorem atanhHalfSumQ_succ (v : Rat) (cnt : Nat) :
    atanhHalfSumQ v (cnt + 1) =
      atanhHalfSumQ v cnt + ratPow v (2 * cnt + 1) / ((2 * cnt + 1 : Nat) : Rat) := by
  unfold atanhHalfSumQ; rw [List.range_succ, List.foldl_append]; rfl

private theorem ratPow_add_two (a : Rat) (k : Nat) :
    ratPow a (k + 2) = ratPow a k * ratSq a := by
  rw [show k + 2 = (k + 1) + 1 by omega, ratPow_succ, ratPow_succ]; unfold ratSq; grind

private theorem rat_abs_div_pos {a b : Rat} (hb : 0 < b) : (a / b).abs = a.abs / b := by
  rw [rat_abs_eq, rat_abs_eq]
  by_cases ha : 0 ≤ a
  · have hq : 0 ≤ a / b := rat_div_nonneg ha hb
    simp only [ha, hq, ↓reduceIte]
  · have hq : ¬(0 ≤ a / b) := fun h => by
      have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hb)
      have hcan : a / b * b = a := by grind
      rw [hcan] at hm; grind
    simp only [ha, hq, ↓reduceIte]; grind

private theorem vLo_div_bound {mB numLo denHi vLo : Rat}
    (hmLo : 7 / 10 ≤ mB) (hnlLe : numLo ≤ (mB - 1).abs)
    (hdhGe : mB + 1 ≤ denHi) (hvLoLe : vLo ≤ numLo / denHi) :
    vLo ≤ ((mB - 1) / (mB + 1)).abs := by
  have hmpPos : (0 : Rat) < mB + 1 := by grind
  have hdhPos : (0 : Rat) < denHi := by grind
  rw [rat_abs_div_pos hmpPos]
  refine Rat.le_trans hvLoLe ?_
  rw [rat_div_le_iff hdhPos]
  have hm := Rat.mul_le_mul_of_nonneg_left hdhGe (rat_div_nonneg (rat_abs_nonneg (mB - 1)) hmpPos)
  have hcan : (mB - 1).abs / (mB + 1) * (mB + 1) = (mB - 1).abs := by grind
  rw [hcan] at hm; grind

private theorem vHi_div_bound {mB numHi denLo vHi : Rat}
    (_hmLo : 7 / 10 ≤ mB) (hnhGe : (mB - 1).abs ≤ numHi)
    (hdlPos : 0 < denLo) (hdlLe : denLo ≤ mB + 1) (hvHiGe : numHi / denLo ≤ vHi) :
    ((mB - 1) / (mB + 1)).abs ≤ vHi := by
  have hmpPos : (0 : Rat) < mB + 1 := by grind
  rw [rat_abs_div_pos hmpPos]
  refine Rat.le_trans ?_ hvHiGe
  rw [rat_div_le_iff hmpPos]
  have hm := Rat.mul_le_mul_of_nonneg_left hdlLe
    (rat_div_nonneg (Rat.le_trans (rat_abs_nonneg (mB - 1)) hnhGe) hdlPos)
  have hcan : numHi / denLo * denLo = numHi := by grind
  rw [hcan] at hm; grind

private def lnLoopInv (vLo vHi pLo pHi sLo sHi d : BitVec 64) : Prop :=
  d.toNat % 2 = 1 ∧ 3 ≤ d.toNat ∧ d.toNat ≤ 15 ∧
  let cnt := (d.toNat - 1) / 2
  (f64IsFinite pLo = true →
    0 ≤ f64ValRat pLo ∧ f64ValRat pLo ≤ ratPow (f64ValRat vLo) (2 * cnt - 1)) ∧
  (f64IsFinite sLo = true → f64ValRat sLo ≤ atanhHalfSumQ (f64ValRat vLo) cnt) ∧
  (f64IsFinite pHi = true → ratPow (f64ValRat vHi) (2 * cnt - 1) ≤ f64ValRat pHi) ∧
  (f64IsFinite sHi = true → atanhHalfSumQ (f64ValRat vHi) cnt ≤ f64ValRat sHi)

private theorem lnLoopInv_init {vLo vHi : BitVec 64} (hvLoNN : 0 ≤ f64ValRat vLo) :
    lnLoopInv vLo vHi vLo vHi vLo vHi 3#64 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro _; rw [show 2 * (((3#64 : BitVec 64).toNat - 1) / 2) - 1 = 1 by decide, ratPow_one_eq]
    exact ⟨hvLoNN, Rat.le_refl⟩
  · intro _; rw [show ((3#64 : BitVec 64).toNat - 1) / 2 = 1 by decide, atanhHalfSumQ_one]
    exact Rat.le_refl
  · intro _; rw [show 2 * (((3#64 : BitVec 64).toNat - 1) / 2) - 1 = 1 by decide, ratPow_one_eq]
    exact Rat.le_refl
  · intro _; rw [show ((3#64 : BitVec 64).toNat - 1) / 2 = 1 by decide, atanhHalfSumQ_one]
    exact Rat.le_refl

private theorem lnLoopInv_step
    {vLo v2Lo vHi v2Hi pLo pHi sLo sHi d pLo' pHi' qLo qHi sLo' sHi' : BitVec 64}
    (hinv : lnLoopInv vLo vHi pLo pHi sLo sHi d) (hdLe : d.toNat ≤ 13)
    (hvLoNN : 0 ≤ f64ValRat vLo)
    (hv2LoNN : 0 ≤ f64ValRat v2Lo) (hv2LoLe : f64ValRat v2Lo ≤ ratSq (f64ValRat vLo))
    (hvHiNN : 0 ≤ f64ValRat vHi) (hv2HiGe : ratSq (f64ValRat vHi) ≤ f64ValRat v2Hi)
    (hpLoStep : f64IsFinite pLo' = true →
      0 ≤ f64ValRat pLo' ∧
      (f64ValRat pLo' = 0 ∨
        (f64IsFinite pLo = true ∧ f64ValRat pLo' ≤ f64ValRat pLo * f64ValRat v2Lo)))
    (hpHiStep : f64IsFinite pHi' = true →
      f64IsFinite pHi = true ∧ f64ValRat pHi * f64ValRat v2Hi ≤ f64ValRat pHi')
    (hqLoStep : f64IsFinite qLo = true →
      f64IsFinite pLo' = true ∧ f64ValRat qLo ≤ f64ValRat pLo' / (d.toNat : Rat))
    (hqHiStep : f64IsFinite qHi = true →
      f64IsFinite pHi' = true ∧ f64ValRat pHi' / (d.toNat : Rat) ≤ f64ValRat qHi)
    (hsLoStep : f64IsFinite sLo' = true →
      f64IsFinite sLo = true ∧ f64IsFinite qLo = true ∧
      f64ValRat sLo' ≤ f64ValRat sLo + f64ValRat qLo)
    (hsHiStep : f64IsFinite sHi' = true →
      f64IsFinite sHi = true ∧ f64IsFinite qHi = true ∧
      f64ValRat sHi + f64ValRat qHi ≤ f64ValRat sHi') :
    lnLoopInv vLo vHi pLo' pHi' sLo' sHi' (d + 2#64) := by
  rcases hinv with ⟨hodd, hd3, hd15, hpLoI, hsLoI, hpHiI, hsHiI⟩
  have hd2 : (d + 2#64).toNat = d.toNat + 2 := by
    rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  let cnt := (d.toNat - 1) / 2
  have hcnt1 : ((d + 2#64).toNat - 1) / 2 = cnt + 1 := by rw [hd2]; omega
  have h2cnt : 2 * cnt + 1 = d.toNat := by omega
  have hdPos : (0 : Rat) < (d.toNat : Rat) := Rat.natCast_pos.mpr (by omega)
  have hpLoBd : f64IsFinite pLo' = true →
      0 ≤ f64ValRat pLo' ∧ f64ValRat pLo' ≤ ratPow (f64ValRat vLo) d.toNat := fun hf => by
    obtain ⟨hnn, hcase⟩ := hpLoStep hf
    refine ⟨hnn, ?_⟩
    rw [← h2cnt, show 2 * cnt + 1 = (2 * cnt - 1) + 2 by omega, ratPow_add_two]
    rcases hcase with h0 | ⟨hpF, hmul⟩
    · rw [h0]; exact Rat.mul_nonneg (ratPow_nonneg hvLoNN _) (ratSq_nonneg _)
    · obtain ⟨hpNN, hpLe⟩ := hpLoI hpF
      exact Rat.le_trans hmul
        (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hpLe hv2LoNN)
          (Rat.mul_le_mul_of_nonneg_left hv2LoLe (Rat.le_trans hpNN hpLe)))
  have hpHiBd : f64IsFinite pHi' = true →
      ratPow (f64ValRat vHi) d.toNat ≤ f64ValRat pHi' := fun hf => by
    obtain ⟨hpF, hmul⟩ := hpHiStep hf
    have hpGe := hpHiI hpF
    rw [← h2cnt, show 2 * cnt + 1 = (2 * cnt - 1) + 2 by omega, ratPow_add_two]
    exact Rat.le_trans
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hpGe (ratSq_nonneg _))
        (Rat.mul_le_mul_of_nonneg_left hv2HiGe (Rat.le_trans (ratPow_nonneg hvHiNN _) hpGe)))
      hmul
  refine ⟨by rw [hd2]; omega, by rw [hd2]; omega, by rw [hd2]; omega, ?_, ?_, ?_, ?_⟩
  · intro hf; rw [hcnt1, show 2 * (cnt + 1) - 1 = d.toNat by omega]; exact hpLoBd hf
  · intro hf
    obtain ⟨hsF, hqF, hadd⟩ := hsLoStep hf
    obtain ⟨hpF', hdiv⟩ := hqLoStep hqF
    have hsLe := hsLoI hsF
    have hpLe := (hpLoBd hpF').2
    rw [hcnt1, atanhHalfSumQ_succ, h2cnt]
    have hqBd : f64ValRat qLo ≤ ratPow (f64ValRat vLo) d.toNat / (d.toNat : Rat) := by
      refine Rat.le_trans hdiv ?_
      rw [rat_div_le_iff hdPos]
      have : ratPow (f64ValRat vLo) d.toNat / (d.toNat : Rat) * (d.toNat : Rat) =
          ratPow (f64ValRat vLo) d.toNat := by grind
      rw [this]; exact hpLe
    grind
  · intro hf; rw [hcnt1, show 2 * (cnt + 1) - 1 = d.toNat by omega]; exact hpHiBd hf
  · intro hf
    obtain ⟨hsF, hqF, hadd⟩ := hsHiStep hf
    obtain ⟨hpF', hdiv⟩ := hqHiStep hqF
    have hsGe := hsHiI hsF
    have hpGe := hpHiBd hpF'
    rw [hcnt1, atanhHalfSumQ_succ, h2cnt]
    have hqBd : ratPow (f64ValRat vHi) d.toNat / (d.toNat : Rat) ≤ f64ValRat qHi := by
      refine Rat.le_trans ?_ hdiv
      rw [rat_div_le_iff hdPos]
      have : f64ValRat pHi' / (d.toNat : Rat) * (d.toNat : Rat) = f64ValRat pHi' := by grind
      rw [this]; exact hpGe
    grind

private theorem assemble_lnBracket
    {x mB vLo vHi v2Hi pHi sLo sHi sLo2 sHi2 p15Hi oneSubV2 remDen twoP15 remHi
      mlo0 mhi0 mlo mhi elnLo elnHi loRes hiRes : BitVec 64} {eInt : Int}
    (hxPos : 0 < f64ValRat x)
    (hmLo : 7 / 10 ≤ f64ValRat mB) (hmHi : f64ValRat mB ≤ 15 / 10)
    (hxDecomp : f64ValRat x = f64ValRat mB * pow2Z eInt)
    (hvLoNN : 0 ≤ f64ValRat vLo)
    (hvLoLe : f64ValRat vLo ≤ ((f64ValRat mB - 1) / (f64ValRat mB + 1)).abs)
    (hvHiGe : ((f64ValRat mB - 1) / (f64ValRat mB + 1)).abs ≤ f64ValRat vHi)
    (hv2HiGe : ratSq (f64ValRat vHi) ≤ f64ValRat v2Hi)
    (hinvExit :
      (f64IsFinite sLo = true → f64ValRat sLo ≤ atanhHalfSumQ (f64ValRat vLo) 7) ∧
      (f64IsFinite pHi = true → ratPow (f64ValRat vHi) 13 ≤ f64ValRat pHi) ∧
      (f64IsFinite sHi = true → atanhHalfSumQ (f64ValRat vHi) 7 ≤ f64ValRat sHi))
    (hsLo2 : f64IsFinite sLo2 = true →
      f64IsFinite 0x4000000000000000#64 = true ∧ f64IsFinite sLo = true ∧
      f64ValRat sLo2 ≤ f64ValRat 0x4000000000000000#64 * f64ValRat sLo)
    (hsHi2 : f64IsFinite sHi2 = true →
      f64IsFinite 0x4000000000000000#64 = true ∧ f64IsFinite sHi = true ∧
      f64ValRat 0x4000000000000000#64 * f64ValRat sHi ≤ f64ValRat sHi2)
    (hp15Hi : f64IsFinite p15Hi = true →
      f64IsFinite pHi = true ∧ f64IsFinite v2Hi = true ∧
      f64ValRat pHi * f64ValRat v2Hi ≤ f64ValRat p15Hi)
    (honeSubV2 : f64IsFinite oneSubV2 = true →
      f64IsFinite 0x3FF0000000000000#64 = true ∧ f64IsFinite v2Hi = true ∧
      f64ValRat oneSubV2 ≤ f64ValRat 0x3FF0000000000000#64 - f64ValRat v2Hi)
    (hremDenF : f64IsFinite remDen = true) (hremDenPos : 0 < f64ValRat remDen)
    (hremDen : f64IsFinite remDen = true →
      f64IsFinite 0x402E000000000000#64 = true ∧ f64IsFinite oneSubV2 = true ∧
      f64ValRat remDen ≤ f64ValRat 0x402E000000000000#64 * f64ValRat oneSubV2)
    (htwoP15 : f64IsFinite twoP15 = true →
      f64IsFinite 0x4000000000000000#64 = true ∧ f64IsFinite p15Hi = true ∧
      f64ValRat 0x4000000000000000#64 * f64ValRat p15Hi ≤ f64ValRat twoP15)
    (hremHi : f64IsFinite remHi = true →
      f64IsFinite twoP15 = true ∧ f64IsFinite remDen = true ∧ f64ValRat remDen ≠ 0 ∧
      f64ValRat twoP15 / f64ValRat remDen ≤ f64ValRat remHi)
    (hmlo0 : f64IsFinite mlo0 = true →
      f64IsFinite sLo2 = true ∧ f64IsFinite remHi = true ∧
      f64ValRat mlo0 ≤ f64ValRat sLo2 - f64ValRat remHi)
    (hmhi0 : f64IsFinite mhi0 = true →
      f64IsFinite sHi2 = true ∧ f64IsFinite remHi = true ∧
      f64ValRat sHi2 + f64ValRat remHi ≤ f64ValRat mhi0)
    (hmRefl : f64IsFinite mlo = true → f64IsFinite mhi = true →
      f64IsFinite mlo0 = true ∧ f64IsFinite mhi0 = true ∧
      f64ValRat mlo = (if f64ValRat mB < 1 then -(f64ValRat mhi0) else f64ValRat mlo0) ∧
      f64ValRat mhi = (if f64ValRat mB < 1 then -(f64ValRat mlo0) else f64ValRat mhi0))
    (helnLo : f64IsFinite elnLo = true →
      f64ValRat elnLo ≤
        if 0 ≤ eInt then (eInt : Rat) * f64ValRat ruqLn2LoBits
        else (eInt : Rat) * f64ValRat ruqLn2HiBits)
    (helnHi : f64IsFinite elnHi = true →
      (if 0 ≤ eInt then (eInt : Rat) * f64ValRat ruqLn2HiBits
       else (eInt : Rat) * f64ValRat ruqLn2LoBits) ≤ f64ValRat elnHi)
    (hloF : f64IsFinite loRes = true) (hhiF : f64IsFinite hiRes = true)
    (hloRes : f64IsFinite loRes = true →
      f64IsFinite mlo = true ∧ f64IsFinite elnLo = true ∧
      f64ValRat loRes ≤ f64ValRat mlo + f64ValRat elnLo)
    (hhiRes : f64IsFinite hiRes = true →
      f64IsFinite mhi = true ∧ f64IsFinite elnHi = true ∧
      f64ValRat mhi + f64ValRat elnHi ≤ f64ValRat hiRes) :
    LnBracket (f64ValRat x) (f64ValRat loRes) (f64ValRat hiRes) := by
  have hvHiNN : 0 ≤ f64ValRat vHi := Rat.le_trans (rat_abs_nonneg _) hvHiGe
  obtain ⟨hmloF, helLoF, hloAdd⟩ := hloRes hloF
  obtain ⟨hmhiF, helHiF, hhiAdd⟩ := hhiRes hhiF
  obtain ⟨hmlo0F, hmhi0F, hmloEq, hmhiEq⟩ := hmRefl hmloF hmhiF
  obtain ⟨hsLo2F, hremHiF, hmlo0Le⟩ := hmlo0 hmlo0F
  obtain ⟨hsHi2F, _, hmhi0Ge⟩ := hmhi0 hmhi0F
  obtain ⟨_, hsLoF, hsLo2Le⟩ := hsLo2 hsLo2F
  obtain ⟨_, hsHiF, hsHi2Ge⟩ := hsHi2 hsHi2F
  rw [f64ValRat_two] at hsLo2Le hsHi2Ge
  obtain ⟨h2p15F, _, _, hremDiv⟩ := hremHi hremHiF
  obtain ⟨_, hp15F, h2p15Ge⟩ := htwoP15 h2p15F
  rw [f64ValRat_two] at h2p15Ge
  obtain ⟨hpHiF, _, hp15Ge⟩ := hp15Hi hp15F
  obtain ⟨_, h1sF, hremDenLe⟩ := hremDen hremDenF
  rw [f64ValRat_15] at hremDenLe
  obtain ⟨_, _, h1sLe⟩ := honeSubV2 h1sF
  rw [f64ValRat_one] at h1sLe
  have hsLoBd : f64ValRat sLo2 ≤ atanhPolyQ 13 (f64ValRat vLo) := by
    have h1 := hinvExit.1 hsLoF
    unfold atanhPolyQ; change f64ValRat sLo2 ≤ 2 * atanhHalfSumQ (f64ValRat vLo) 7; grind
  have hsHiBd : atanhPolyQ 13 (f64ValRat vHi) ≤ f64ValRat sHi2 := by
    have h1 := hinvExit.2.2 hsHiF
    unfold atanhPolyQ; change 2 * atanhHalfSumQ (f64ValRat vHi) 7 ≤ f64ValRat sHi2; grind
  have hp15Bd : ratPow (f64ValRat vHi) 15 ≤ f64ValRat p15Hi := by
    have h1 := hinvExit.2.1 hpHiF
    rw [show (15 : Nat) = 13 + 2 by omega, ratPow_add_two]
    exact Rat.le_trans
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 (ratSq_nonneg _))
        (Rat.mul_le_mul_of_nonneg_left hv2HiGe (Rat.le_trans (ratPow_nonneg hvHiNN 13) h1)))
      hp15Ge
  have hremDenUpper : f64ValRat remDen ≤ 15 * (1 - ratSq (f64ValRat vHi)) := by grind
  have hv2Lt1 : ratSq (f64ValRat vHi) < 1 := by grind
  have hremBd :
      2 * ratPow (f64ValRat vHi) 15 / (15 * (1 - ratSq (f64ValRat vHi))) ≤ f64ValRat remHi := by
    have hdenExactPos : 0 < 15 * (1 - ratSq (f64ValRat vHi)) := by grind
    refine Rat.le_trans ?_ hremDiv
    rw [rat_div_le_iff hdenExactPos]
    have h2pNN : 0 ≤ f64ValRat twoP15 :=
      Rat.le_trans (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 2) (ratPow_nonneg hvHiNN 15))
        (Rat.le_trans (by grind : 2 * ratPow (f64ValRat vHi) 15 ≤ 2 * f64ValRat p15Hi) h2p15Ge)
    have hm := Rat.mul_le_mul_of_nonneg_left hremDenUpper (rat_div_nonneg h2pNN hremDenPos)
    have hcan : f64ValRat twoP15 / f64ValRat remDen * f64ValRat remDen = f64ValRat twoP15 := by
      grind
    rw [hcan] at hm
    have h2pGe : 2 * ratPow (f64ValRat vHi) 15 ≤ f64ValRat twoP15 := by grind
    exact Rat.le_trans h2pGe hm
  have helLoLe := helnLo helLoF
  have helHiGe := helnHi helHiF
  refine ⟨hxPos, eInt, f64ValRat mB, f64ValRat vLo, f64ValRat vHi, f64ValRat sLo2,
    f64ValRat sHi2, f64ValRat remHi, hmLo, hmHi, hxDecomp, hvLoNN, hvLoLe, hvHiGe, hv2Lt1,
    hsLoBd, hsHiBd, hremBd, ?_, ?_⟩
  · rw [hmloEq] at hloAdd
    by_cases hneg : f64ValRat mB < 1 <;> simp only [hneg, ↓reduceIte] at hloAdd ⊢ <;> grind
  · rw [hmhiEq] at hhiAdd
    by_cases hneg : f64ValRat mB < 1 <;> simp only [hneg, ↓reduceIte] at hhiAdd ⊢ <;> grind

private theorem exp_diff_cast_nonneg {expU bias : BitVec 64}
    (hb : bias.toNat ≤ 1077) (he : expU.toNat ≤ 2047) (hge : bias.toNat ≤ expU.toNat) :
    ((expU - bias).toNat : Rat) = (((expU.toNat : Int) - (bias.toNat : Int)) : Rat) := by
  have hdiff : (expU - bias).toNat = expU.toNat - bias.toNat := by
    rw [BitVec.toNat_sub]
    have : 2 ^ 64 = 18446744073709551616 := by decide
    omega
  rw [hdiff, ← Rat.intCast_natCast, ← Rat.intCast_sub]
  exact congrArg (Int.cast (R := Rat)) (by omega)

private theorem exp_diff_cast_neg {expU bias : BitVec 64}
    (hb : bias.toNat ≤ 1077) (hlt : expU.toNat < bias.toNat) :
    ((bias - expU).toNat : Rat) = -(((expU.toNat : Int) - (bias.toNat : Int)) : Rat) := by
  have hdiff : (bias - expU).toNat = bias.toNat - expU.toNat := by
    rw [BitVec.toNat_sub]
    have : 2 ^ 64 = 18446744073709551616 := by decide
    omega
  rw [hdiff, ← Rat.intCast_natCast, ← Rat.intCast_sub, ← Rat.intCast_neg]
  exact congrArg (Int.cast (R := Rat)) (by omega)

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) for `iv_ln_f64` -/

private c0_subexpr! lnAfterNorm from iv_ln_f64_body at
  [to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1, body 0]

private c0_subexpr! lnAfterMant from lnAfterNorm at [to_group 1, body 0]

private c0_subexpr! lnAfterNum from lnAfterMant at [to_group 1, body 0]

private c0_subexpr! lnLoopSub from lnAfterNum at [to_loop 1]

private c0_subexpr! lnPostSub from lnLoopSub at [to_group 1, body 0, to_jnz 1, jnzF]

/-! ## 3. Phase 4: Post-Loop Remainder, Sign Reflection, & Exponent Recombination -/

private theorem iv_ln_post_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {x loPtr hiPtr bias expU mB vLo vHi v2Hi pHi sLo sHi lo0 hi0 : BitVec 64}
    {neg : Bool} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (cell64 loPtr lo0 ⋆ (cell64 hiPtr hi0 ⋆ R)) mem)
    (_hxFin : f64IsFinite x = true) (hxPos : 0 < f64ValRat x)
    (hbiasLe : bias.toNat ≤ 1077) (hexpUBd : expU.toNat ≤ 2047)
    (hmLo : 7 / 10 ≤ f64ValRat mB) (hmHi : f64ValRat mB ≤ 15 / 10)
    (hnegEq : neg = decide (f64ValRat mB < 1))
    (hxDecomp : f64ValRat x = f64ValRat mB * pow2Z ((expU.toNat : Int) - (bias.toNat : Int)))
    (hvLoNN : 0 ≤ f64ValRat vLo)
    (hvLoLe : f64ValRat vLo ≤ ((f64ValRat mB - 1) / (f64ValRat mB + 1)).abs)
    (hvHiGe : ((f64ValRat mB - 1) / (f64ValRat mB + 1)).abs ≤ f64ValRat vHi)
    (hv2HiGe : ratSq (f64ValRat vHi) ≤ f64ValRat v2Hi)
    (hExit :
      (f64IsFinite sLo = true → f64ValRat sLo ≤ atanhHalfSumQ (f64ValRat vLo) 7) ∧
      (f64IsFinite pHi = true → ratPow (f64ValRat vHi) 13 ≤ f64ValRat pHi) ∧
      (f64IsFinite sHi = true → atanhHalfSumQ (f64ValRat vHi) 7 ≤ f64ValRat sHi))
    (hFail : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' → Q (false, ()) m')
    (hOk : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' →
      f64IsFinite lo' = true → f64IsFinite hi' = true →
      LnBracket (f64ValRat x) (f64ValRat lo') (f64ValRat hi') → Q (true, ()) m') :
    wp Γ Q X (lnPostSub loPtr hiPtr bias expU neg v2Hi pHi sLo sHi) mem := by
  unfold lnPostSub
  sym =>
    fcall hMulLo; rename_i sLo2 hsLo2; fsteps_nogrp
    fcall hMulHi; rename_i sHi2 hsHi2; fsteps_nogrp
    fcall hMulHi; rename_i p15Hi hp15Hi; fsteps_nogrp
    fcall hSubLo; rename_i oneSubV2 honeSubV2; fsteps_nogrp
    fcall hMulLo; rename_i remDen hremDen; fsteps_nogrp
    ftactic =>
      fjoin_tup (fun (_ : Tup Val []) m' => m' = mem)
      · rintro ⟨⟩ m' hm'; subst m'
        sym => fsteps; tactic => exact hFail _ _ _ (by assumption)
      intro JsR hJsR
      sym =>
        fsteps_nogrp
        · fcall hMulHi; rename_i twoP15 htwoP15; fsteps_nogrp
          fcall hDivHi; rename_i remHi hremHi; fsteps_nogrp
          fcall hSubLo; rename_i mlo0 hmlo0; fsteps_nogrp
          fcall hAddHi; rename_i mhi0 hmhi0; fsteps_nogrp
          ftactic =>
            have hremDenF : f64IsFinite remDen = true :=
              (f64IsFinite_iff_expMask remDen).mpr (by assumption)
            have hremDenPos : 0 < f64ValRat remDen :=
              (fcmpLeaf_gt_zero_iff hremDenF).mp (by assumption)
            refine wp_join_let _ _ (fun (mlo, mhi, ()) m' =>
              m' = mem ∧ (f64IsFinite mlo = true → f64IsFinite mhi = true →
                f64IsFinite mlo0 = true ∧ f64IsFinite mhi0 = true ∧
                f64ValRat mlo = (if f64ValRat mB < 1 then -(f64ValRat mhi0) else f64ValRat mlo0) ∧
                f64ValRat mhi = (if f64ValRat mB < 1 then -(f64ValRat mlo0) else f64ValRat mhi0)))
              ?_ ?_
            · intro JsN hJsN
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hlt1 : f64ValRat mB < 1 := by
                      have hnt : neg = true := by assumption
                      rw [hnegEq] at hnt; exact of_decide_eq_true hnt
                    exact hJsN _ mem ⟨rfl, fun hf1 hf2 =>
                      ⟨by rwa [f64IsFinite_fneg] at hf2, by rwa [f64IsFinite_fneg] at hf1,
                       by rw [f64ValRat_neg]; simp only [hlt1, ↓reduceIte],
                       by rw [f64ValRat_neg]; simp only [hlt1, ↓reduceIte]⟩⟩
                · tactic =>
                    have hge1 : ¬(f64ValRat mB < 1) := by
                      have hnf : neg = false := by assumption
                      rw [hnegEq] at hnf; exact of_decide_eq_false hnf
                    exact hJsN _ mem ⟨rfl, fun hf1 hf2 =>
                      ⟨hf1, hf2, by simp only [hge1, ↓reduceIte],
                       by simp only [hge1, ↓reduceIte]⟩⟩
            rintro ⟨mlo, mhi, ⟨⟩⟩ m' ⟨hm', hmRefl⟩; subst m'
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_let _ _ (fun (elnLo, elnHi, ()) m' =>
                  m' = mem ∧
                  let eInt : Int := (expU.toNat : Int) - (bias.toNat : Int)
                  (f64IsFinite elnLo = true →
                    f64ValRat elnLo ≤ if 0 ≤ eInt then (eInt : Rat) * f64ValRat ruqLn2LoBits
                    else (eInt : Rat) * f64ValRat ruqLn2HiBits) ∧
                  (f64IsFinite elnHi = true →
                    (if 0 ≤ eInt then (eInt : Rat) * f64ValRat ruqLn2HiBits
                     else (eInt : Rat) * f64ValRat ruqLn2LoBits) ≤ f64ValRat elnHi)) ?_ ?_
                · intro JsE hJsE
                  sym =>
                    fsteps_nogrp
                    · fcall hMulLo; rename_i elLo helLo; fsteps_nogrp
                      fcall hMulHi; rename_i elHi helHi; fsteps_nogrp
                      tactic =>
                        have hge : bias.toNat ≤ expU.toNat := by assumption
                        have hex := uitofp64_exact_lt_2_53 (expU - bias).toNat (by
                          rw [BitVec.toNat_sub]
                          have : 2 ^ 64 = 18446744073709551616 := by decide
                          omega)
                        have hsubN : (expU - bias).toNat = expU.toNat - bias.toNat := by
                          rw [BitVec.toNat_sub]
                          have : 2 ^ 64 = 18446744073709551616 := by decide
                          omega
                        have he0 : 0 ≤ (expU.toNat : Int) - (bias.toNat : Int) := by omega
                        have hc := exp_diff_cast_nonneg hbiasLe hexpUBd hge
                        have hv : f64ValRat (packFloat .d (Float.Model.UnpackedFloat.ofInt
                            .binary64 ((expU.toNat - bias.toNat : Nat) : Int))) =
                            (((expU.toNat : Int) - (bias.toNat : Int)) : Rat) := by
                          rw [← hsubN]; exact hex.2.trans hc
                        have hlnLoEq : f64ValRat (0x3FE62E42FEFA39EE : BitVec 64) =
                            f64ValRat ruqLn2LoBits := rfl
                        have hlnHiEq : f64ValRat (0x3FE62E42FEFA39F1 : BitVec 64) =
                            f64ValRat ruqLn2HiBits := rfl
                        have hcast :
                            (IntCast.intCast ((expU.toNat : Int) - (bias.toNat : Int)) : Rat) =
                              ((expU.toNat : Int) : Rat) - ((bias.toNat : Int) : Rat) :=
                          Rat.intCast_sub (expU.toNat : Int) (bias.toNat : Int)
                        exact hJsE _ mem ⟨rfl,
                          fun hf => by
                            obtain ⟨_, _, h1⟩ := helLo hf; rw [hv, hlnLoEq] at h1
                            simp only [he0, ↓reduceIte]; rw [hcast]; exact h1,
                          fun hf => by
                            obtain ⟨_, _, h1⟩ := helHi hf; rw [hv, hlnHiEq] at h1
                            simp only [he0, ↓reduceIte]; rw [hcast]; exact h1⟩
                    · fcall hMulHi; rename_i elHi0 helHi0; fsteps_nogrp
                      fcall hMulLo; rename_i elLo0 helLo0; fsteps_nogrp
                      tactic =>
                        have hlt : expU.toNat < bias.toNat := by omega
                        have hex := uitofp64_exact_lt_2_53 (bias - expU).toNat (by
                          rw [BitVec.toNat_sub]
                          have : 2 ^ 64 = 18446744073709551616 := by decide
                          omega)
                        have hsubN : (bias - expU).toNat = bias.toNat - expU.toNat := by
                          rw [BitVec.toNat_sub]
                          have : 2 ^ 64 = 18446744073709551616 := by decide
                          omega
                        have hn0 : ¬(0 ≤ (expU.toNat : Int) - (bias.toNat : Int)) := by omega
                        have hc := exp_diff_cast_neg hbiasLe hlt
                        have hv : f64ValRat (packFloat .d (Float.Model.UnpackedFloat.ofInt
                            .binary64 ((bias.toNat - expU.toNat : Nat) : Int))) =
                            -(((expU.toNat : Int) - (bias.toNat : Int)) : Rat) := by
                          rw [← hsubN]; exact hex.2.trans hc
                        have hlnLoEq : f64ValRat (0x3FE62E42FEFA39EE : BitVec 64) =
                            f64ValRat ruqLn2LoBits := rfl
                        have hlnHiEq : f64ValRat (0x3FE62E42FEFA39F1 : BitVec 64) =
                            f64ValRat ruqLn2HiBits := rfl
                        exact hJsE _ mem ⟨rfl,
                          fun hf => by
                            have hf0 : f64IsFinite elHi0 = true := by rwa [f64IsFinite_fneg] at hf
                            obtain ⟨_, _, h1⟩ := helHi0 hf0; rw [hv, hlnHiEq] at h1
                            rw [f64ValRat_neg]; simp only [hn0, ↓reduceIte]; grind,
                          fun hf => by
                            have hf0 : f64IsFinite elLo0 = true := by rwa [f64IsFinite_fneg] at hf
                            obtain ⟨_, _, h1⟩ := helLo0 hf0; rw [hv, hlnLoEq] at h1
                            rw [f64ValRat_neg]; simp only [hn0, ↓reduceIte]; grind⟩
                rintro ⟨elnLo, elnHi, ⟨⟩⟩ m' ⟨hm', helnLo, helnHi⟩; subst m'
                sym =>
                  fsteps_nogrp
                  fcall hAddLo; rename_i loRes hloRes; fsteps_nogrp
                  fcall hAddHi; rename_i hiRes hhiRes; fsteps_nogrp
                  ftactic =>
                    fjoin_tup (fun (_ : Tup Val []) m' => m' = mem)
                    · rintro ⟨⟩ m' hm'; subst m'
                      sym => fsteps; tactic => exact hFail _ _ _ (by assumption)
                    intro JsF hJsF
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hloF : f64IsFinite loRes = true :=
                            (f64IsFinite_iff_expMask loRes).mpr (by assumption)
                          have hhiF : f64IsFinite hiRes = true :=
                            (f64IsFinite_iff_expMask hiRes).mpr (by assumption)
                          exact hOk _ _ _ (by assumption) hloF hhiF
                            (assemble_lnBracket hxPos hmLo hmHi hxDecomp hvLoNN hvLoLe hvHiGe
                              hv2HiGe hExit hsLo2 hsHi2 hp15Hi honeSubV2 hremDenF hremDenPos
                              hremDen htwoP15 hremHi hmlo0 hmhi0 hmRefl helnLo helnHi hloF hhiF
                              hloRes hhiRes)
                      · tactic => exact hJsF () mem rfl
                      · tactic => exact hJsF () mem rfl
        · tactic => exact hJsR () mem rfl
        · tactic => exact hJsR () mem rfl

/-! ## 4. Phase 3: Odd Taylor Loop `while (d <= 13ULL)` -/

private theorem iv_ln_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {x loPtr hiPtr bias expU mB vLo vHi v2Lo v2Hi lo0 hi0 : BitVec 64}
    {neg : Bool} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (cell64 loPtr lo0 ⋆ (cell64 hiPtr hi0 ⋆ R)) mem)
    (hxFin : f64IsFinite x = true) (hxPos : 0 < f64ValRat x)
    (hbiasLe : bias.toNat ≤ 1077) (hexpUBd : expU.toNat ≤ 2047)
    (hmLo : 7 / 10 ≤ f64ValRat mB) (hmHi : f64ValRat mB ≤ 15 / 10)
    (hnegEq : neg = decide (f64ValRat mB < 1))
    (hxDecomp : f64ValRat x = f64ValRat mB * pow2Z ((expU.toNat : Int) - (bias.toNat : Int)))
    (hvLoNN : 0 ≤ f64ValRat vLo)
    (hvLoLe : f64ValRat vLo ≤ ((f64ValRat mB - 1) / (f64ValRat mB + 1)).abs)
    (hvHiGe : ((f64ValRat mB - 1) / (f64ValRat mB + 1)).abs ≤ f64ValRat vHi)
    (hv2LoNN : 0 ≤ f64ValRat v2Lo) (hv2LoLe : f64ValRat v2Lo ≤ ratSq (f64ValRat vLo))
    (hv2HiGe : ratSq (f64ValRat vHi) ≤ f64ValRat v2Hi)
    (hFail : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' → Q (false, ()) m')
    (hOk : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' →
      f64IsFinite lo' = true → f64IsFinite hi' = true →
      LnBracket (f64ValRat x) (f64ValRat lo') (f64ValRat hi') → Q (true, ()) m') :
    wp Γ Q X (lnLoopSub loPtr hiPtr bias expU neg vLo vHi v2Lo v2Hi) mem := by
  have hvHiNN : 0 ≤ f64ValRat vHi := Rat.le_trans (rat_abs_nonneg _) hvHiGe
  unfold lnLoopSub
  refine wp_loop_inv_same (ts := [f64, f64, f64, f64, i64])
    (fun (pLo, pHi, sLo, sHi, d, ()) => lnLoopInv vLo vHi pLo pHi sLo sHi d)
    (fun (_, _, _, _, d, ()) => 15 - d.toNat)
    (fun J hJ => ?_) (fun J (pLo, pHi, sLo, sHi, d, ()) hinv ih => ?_)
  · sym => fsteps; tactic => exact lnLoopInv_init hvLoNN
  · sym =>
      fsteps_nogrp
      · fcall hMulLo; rename_i pLo0 hpLo0; fsteps_nogrp
        ftactic =>
          refine wp_join_let _ _ (fun (pLo', ()) m' =>
            m' = mem ∧ (f64IsFinite pLo' = true → 0 ≤ f64ValRat pLo' ∧
              (f64ValRat pLo' = 0 ∨
                (f64IsFinite pLo = true ∧ f64ValRat pLo' ≤ f64ValRat pLo * f64ValRat v2Lo))))
            ?_ ?_
          · intro JsP hJsP
            sym =>
              fsteps_nogrp
              · tactic => exact hJsP _ mem ⟨rfl, fun _ =>
                  ⟨by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
                   Or.inl f64ValRat_zero⟩⟩
              · tactic => exact hJsP _ mem ⟨rfl, fun hf => by
                  obtain ⟨hpF, _, hmul⟩ := hpLo0 hf
                  have hge := fcmpLeaf_lt_false_ge hf f64IsFinite_zero_c (by assumption)
                  rw [f64ValRat_zero] at hge; exact ⟨hge, Or.inr ⟨hpF, hmul⟩⟩⟩
          rintro ⟨pLo', ⟨⟩⟩ m' ⟨hm', hpLo'Spec⟩; subst m'
          sym =>
            fsteps_nogrp
            fcall hMulHi; rename_i pHi' hpHi'; fsteps_nogrp
            fcall hDivLo; rename_i qLo hqLo; fsteps_nogrp
            fcall hAddLo; rename_i sLo' hsLo'; fsteps_nogrp
            fcall hDivHi; rename_i qHi hqHi; fsteps_nogrp
            fcall hAddHi; rename_i sHi' hsHi'; fsteps_nogrp
            · tactic =>
                have hdLe : d.toNat ≤ 13 := by
                  have h : d.toNat ≤ (13 : BitVec 64).toNat := by assumption
                  simpa using h
                have hd2 : (d + 2).toNat = d.toNat + 2 := by
                  rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                rw [hd2]; omega
            · tactic =>
                have hdLe : d.toNat ≤ 13 := by
                  have h : d.toNat ≤ (13 : BitVec 64).toNat := by assumption
                  simpa using h
                have hdfEx := uitofp64_exact_lt_2_53 d.toNat (by omega)
                have hv : f64ValRat (packFloat .d
                    (Float.Model.UnpackedFloat.ofInt .binary64 (d.toNat : Int))) =
                      (d.toNat : Rat) :=
                  hdfEx.2
                exact lnLoopInv_step hinv hdLe hvLoNN hv2LoNN hv2LoLe hvHiNN hv2HiGe hpLo'Spec
                  (fun hf => ⟨(hpHi' hf).1, (hpHi' hf).2.2⟩)
                  (fun hf => by obtain ⟨h1, _, _, h4⟩ := hqLo hf; rw [hv] at h4; exact ⟨h1, h4⟩)
                  (fun hf => by obtain ⟨h1, _, _, h4⟩ := hqHi hf; rw [hv] at h4; exact ⟨h1, h4⟩)
                  hsLo' hsHi'
      · ftactic =>
          have hdEq15 : d.toNat = 15 := by
            have hnot : ¬d.toNat ≤ (13 : BitVec 64).toNat := by assumption
            have h13 : (13 : BitVec 64).toNat = 13 := rfl
            have ⟨hodd, _, hd15, _⟩ := hinv; omega
          have hExit :
              (f64IsFinite sLo = true → f64ValRat sLo ≤ atanhHalfSumQ (f64ValRat vLo) 7) ∧
              (f64IsFinite pHi = true → ratPow (f64ValRat vHi) 13 ≤ f64ValRat pHi) ∧
              (f64IsFinite sHi = true → atanhHalfSumQ (f64ValRat vHi) 7 ≤ f64ValRat sHi) := by
            rcases hinv with ⟨_, _, _, _, h1, h2, h3⟩
            rw [hdEq15] at h1 h2 h3; exact ⟨h1, h2, h3⟩
          exact iv_ln_post_wp hAddLo hAddHi hSubLo hMulLo hMulHi hDivHi hm hxFin hxPos hbiasLe
            hexpUBd hmLo hmHi hnegEq hxDecomp hvLoNN hvLoLe hvHiGe hv2HiGe hExit hFail hOk

/-! ## 5. Phase 2: Denominator `m + 1`, `v_lo`/`v_hi`, and `v2_lo`/`v2_hi` -/

private theorem iv_ln_v_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {x loPtr hiPtr bias expU mB numLo numHi lo0 hi0 : BitVec 64}
    {neg : Bool} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (cell64 loPtr lo0 ⋆ (cell64 hiPtr hi0 ⋆ R)) mem)
    (hxFin : f64IsFinite x = true) (hxPos : 0 < f64ValRat x)
    (hbiasLe : bias.toNat ≤ 1077) (hexpUBd : expU.toNat ≤ 2047)
    (hmLo : 7 / 10 ≤ f64ValRat mB) (hmHi : f64ValRat mB ≤ 15 / 10)
    (hnegEq : neg = decide (f64ValRat mB < 1))
    (hxDecomp : f64ValRat x = f64ValRat mB * pow2Z ((expU.toNat : Int) - (bias.toNat : Int)))
    (hnumLo : f64IsFinite numLo = true →
      0 ≤ f64ValRat numLo ∧ f64ValRat numLo ≤ (f64ValRat mB - 1).abs)
    (hnumHi : f64IsFinite numHi = true → (f64ValRat mB - 1).abs ≤ f64ValRat numHi)
    (hFail : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' → Q (false, ()) m')
    (hOk : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' →
      f64IsFinite lo' = true → f64IsFinite hi' = true →
      LnBracket (f64ValRat x) (f64ValRat lo') (f64ValRat hi') → Q (true, ()) m') :
    wp Γ Q X (lnAfterNum loPtr hiPtr bias expU mB neg numLo numHi) mem := by
  unfold lnAfterNum
  sym =>
    fcall hAddLo; rename_i denLo hdenLo; fsteps_nogrp
    fcall hAddHi; rename_i denHi hdenHi; fsteps_nogrp
    ftactic =>
      fjoin_tup (fun (_ : Tup Val []) m' => m' = mem)
      · rintro ⟨⟩ m' hm'; subst m'
        sym => fsteps; tactic => exact hFail _ _ _ (by assumption)
      intro JsD hJsD
      sym =>
        fsteps_nogrp
        · fcall hDivLo; rename_i vLo0 hvLo0; fsteps_nogrp
          ftactic =>
            have hdenLoF : f64IsFinite denLo = true :=
              (f64IsFinite_iff_expMask denLo).mpr (by assumption)
            have hdenLoPos : 0 < f64ValRat denLo :=
              (fcmpLeaf_gt_zero_iff hdenLoF).mp (by assumption)
            have hdenHiF : f64IsFinite denHi = true :=
              (f64IsFinite_iff_expMask denHi).mpr (by assumption)
            obtain ⟨_, _, hdenLoLe⟩ := hdenLo hdenLoF
            obtain ⟨_, _, hdenHiGe⟩ := hdenHi hdenHiF
            have h1rat : f64ValRat (0x3FF0000000000000 : BitVec 64) = 1 := f64ValRat_one
            rw [h1rat] at hdenLoLe hdenHiGe
            refine wp_join_let _ _ (fun (vLo, ()) m' =>
              m' = mem ∧ (f64IsFinite vLo = true →
                0 ≤ f64ValRat vLo ∧
                f64ValRat vLo ≤ ((f64ValRat mB - 1) / (f64ValRat mB + 1)).abs)) ?_ ?_
            · intro JsV hJsV
              sym =>
                fsteps_nogrp
                · tactic => exact hJsV _ mem ⟨rfl, fun _ =>
                    ⟨by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
                     by change f64ValRat 0#64 ≤ _; rw [f64ValRat_zero]; exact rat_abs_nonneg _⟩⟩
                · tactic => exact hJsV _ mem ⟨rfl, fun hf => by
                    obtain ⟨hnlF, _, _, hdiv⟩ := hvLo0 hf
                    have hge := fcmpLeaf_lt_false_ge hf f64IsFinite_zero_c (by assumption)
                    rw [f64ValRat_zero] at hge
                    exact ⟨hge, vLo_div_bound hmLo (hnumLo hnlF).2 hdenHiGe hdiv⟩⟩
            rintro ⟨vLo, ⟨⟩⟩ m' ⟨hm', hvLoBd⟩; subst m'
            sym =>
              fsteps_nogrp
              fcall hDivHi; rename_i vHi hvHi; fsteps_nogrp
              fcall hMulLo; rename_i v2Lo0 hv2Lo0; fsteps_nogrp
              ftactic =>
                refine wp_join_let _ _ (fun (v2Lo, ()) m' =>
                  m' = mem ∧ (f64IsFinite v2Lo = true →
                    0 ≤ f64ValRat v2Lo ∧ f64ValRat v2Lo ≤ ratSq (f64ValRat vLo))) ?_ ?_
                · intro JsV2 hJsV2
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hJsV2 _ mem ⟨rfl, fun _ =>
                        ⟨by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
                         by change f64ValRat 0#64 ≤ _; rw [f64ValRat_zero]; exact ratSq_nonneg _⟩⟩
                    · tactic => exact hJsV2 _ mem ⟨rfl, fun hf => by
                        obtain ⟨_, _, hmul⟩ := hv2Lo0 hf
                        have hge := fcmpLeaf_lt_false_ge hf f64IsFinite_zero_c (by assumption)
                        rw [f64ValRat_zero] at hge
                        exact ⟨hge, by unfold ratSq; exact hmul⟩⟩
                rintro ⟨v2Lo, ⟨⟩⟩ m' ⟨hm', hv2LoBd⟩; subst m'
                sym =>
                  fsteps_nogrp
                  fcall hMulHi; rename_i v2Hi hv2Hi; fsteps_nogrp
                  ftactic =>
                    fjoin_tup (fun (_ : Tup Val []) m' => m' = mem)
                    · rintro ⟨⟩ m' hm'; subst m'
                      sym => fsteps; tactic => exact hFail _ _ _ (by assumption)
                    intro JsVF hJsVF
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hvLoF : f64IsFinite vLo = true :=
                            (f64IsFinite_iff_expMask vLo).mpr (by assumption)
                          have hvHiF : f64IsFinite vHi = true :=
                            (f64IsFinite_iff_expMask vHi).mpr (by assumption)
                          have hv2LoF : f64IsFinite v2Lo = true :=
                            (f64IsFinite_iff_expMask v2Lo).mpr (by assumption)
                          have hv2HiF : f64IsFinite v2Hi = true :=
                            (f64IsFinite_iff_expMask v2Hi).mpr (by assumption)
                          obtain ⟨hvLoNN, hvLoLe⟩ := hvLoBd hvLoF
                          obtain ⟨hv2LoNN, hv2LoLe⟩ := hv2LoBd hv2LoF
                          obtain ⟨_, _, hv2HiGe⟩ := hv2Hi hv2HiF
                          have hvHiGe :
                              ((f64ValRat mB - 1) / (f64ValRat mB + 1)).abs ≤ f64ValRat vHi := by
                            obtain ⟨hnhF, _, _, hdiv⟩ := hvHi hvHiF
                            exact vHi_div_bound hmLo (hnumHi hnhF) hdenLoPos hdenLoLe hdiv
                          exact iv_ln_loop_wp hAddLo hAddHi hSubLo hMulLo hMulHi hDivLo hDivHi
                            hm hxFin hxPos hbiasLe hexpUBd hmLo hmHi hnegEq hxDecomp hvLoNN hvLoLe
                            hvHiGe hv2LoNN hv2LoLe hv2HiGe hFail hOk
                      · tactic => exact hJsVF () mem rfl
                      · tactic => exact hJsVF () mem rfl
                      · tactic => exact hJsVF () mem rfl
                      · tactic => exact hJsVF () mem rfl
        · tactic => exact hJsD () mem rfl
        · tactic => exact hJsD () mem rfl
        · tactic => exact hJsD () mem rfl

/-! ## 6. Phase 1a & 1b: Mantissa Range Reduction (`lnAfterNorm`) & Numerator (`lnAfterMant`) -/

private theorem f64ValRat_zero_le_abs (a : Rat) : f64ValRat (0 : BitVec 64) ≤ a.abs := by
  change f64ValRat 0#64 ≤ a.abs; rw [f64ValRat_zero]; exact rat_abs_nonneg a

private theorem iv_ln_num_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {x loPtr hiPtr bias expU mB lo0 hi0 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (cell64 loPtr lo0 ⋆ (cell64 hiPtr hi0 ⋆ R)) mem)
    (hxFin : f64IsFinite x = true) (hxPos : 0 < f64ValRat x)
    (hbiasLe : bias.toNat ≤ 1077) (hexpUBd : expU.toNat ≤ 2047)
    (hmF : f64IsFinite mB = true) (hmLo : 7 / 10 ≤ f64ValRat mB) (hmHi : f64ValRat mB ≤ 15 / 10)
    (hxDecomp : f64ValRat x = f64ValRat mB * pow2Z ((expU.toNat : Int) - (bias.toNat : Int)))
    (hFail : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' → Q (false, ()) m')
    (hOk : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' →
      f64IsFinite lo' = true → f64IsFinite hi' = true →
      LnBracket (f64ValRat x) (f64ValRat lo') (f64ValRat hi') → Q (true, ()) m') :
    wp Γ Q X (lnAfterMant loPtr hiPtr bias expU mB) mem := by
  unfold lnAfterMant
  have hnegEq : fcmpLeaf .lt .d mB 0x3FF0000000000000#64 = decide (f64ValRat mB < 1) := by
    by_cases hlt : f64ValRat mB < 1
    · rw [decide_eq_true hlt]
      exact (fcmpLeaf_eq_rat_lt hmF f64IsFinite_one_c).mpr (by rwa [f64ValRat_one])
    · rw [decide_eq_false hlt]
      cases hc : fcmpLeaf .lt .d mB 0x3FF0000000000000#64
      · rfl
      · exfalso
        have h := (fcmpLeaf_eq_rat_lt hmF f64IsFinite_one_c).mp hc
        rw [f64ValRat_one] at h; exact hlt h
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_let _ _ (fun (numLo, numHi, ()) m' =>
        m' = mem ∧
        (f64IsFinite numLo = true →
          0 ≤ f64ValRat numLo ∧ f64ValRat numLo ≤ (f64ValRat mB - 1).abs) ∧
        (f64IsFinite numHi = true → (f64ValRat mB - 1).abs ≤ f64ValRat numHi)) ?_ ?_
      · intro Js3 hJs3
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join_let _ _ (fun (nLo0, nHi0, ()) m' =>
                m' = mem ∧
                (f64IsFinite nLo0 = true → f64ValRat nLo0 ≤ (f64ValRat mB - 1).abs) ∧
                (f64IsFinite nHi0 = true → (f64ValRat mB - 1).abs ≤ f64ValRat nHi0)) ?_ ?_
              · intro Js3a hJs3a
                sym =>
                  fsteps_nogrp
                  · fcall hSubLo; rename_i sl hsl; fsteps_nogrp
                    fcall hSubHi; rename_i sh hsh; fsteps_nogrp
                    tactic =>
                      have hlt1 : f64ValRat mB < 1 := by
                        have h := (fcmpLeaf_eq_rat_lt hmF f64IsFinite_one_c).mp (by assumption)
                        rwa [f64ValRat_one] at h
                      have habs : (f64ValRat mB - 1).abs = 1 - f64ValRat mB := by
                        rw [rat_abs_eq]; simp [show ¬(0 ≤ f64ValRat mB - 1) by grind]; grind
                      have h1rat : f64ValRat (0x3FF0000000000000 : BitVec 64) = 1 := f64ValRat_one
                      exact hJs3a _ mem ⟨rfl,
                        fun hf => by obtain ⟨_, _, hle⟩ := hsl hf; rw [h1rat] at hle; rwa [habs],
                        fun hf => by obtain ⟨_, _, hge⟩ := hsh hf; rw [h1rat] at hge; rwa [habs]⟩
                  · fcall hSubLo; rename_i sl hsl; fsteps_nogrp
                    fcall hSubHi; rename_i sh hsh; fsteps_nogrp
                    tactic =>
                      have hge1 : 1 ≤ f64ValRat mB := by
                        have h := fcmpLeaf_lt_false_ge hmF f64IsFinite_one_c (by assumption)
                        rwa [f64ValRat_one] at h
                      have habs : (f64ValRat mB - 1).abs = f64ValRat mB - 1 := by
                        rw [rat_abs_eq]; simp [show 0 ≤ f64ValRat mB - 1 by grind]
                      have h1rat : f64ValRat (0x3FF0000000000000 : BitVec 64) = 1 := f64ValRat_one
                      exact hJs3a _ mem ⟨rfl,
                        fun hf => by obtain ⟨_, _, hle⟩ := hsl hf; rw [h1rat] at hle; rwa [habs],
                        fun hf => by obtain ⟨_, _, hge⟩ := hsh hf; rw [h1rat] at hge; rwa [habs]⟩
              rintro ⟨nLo0, nHi0, ⟨⟩⟩ m' ⟨hm', hnLo0, hnHi0⟩; subst m'
              sym =>
                fsteps
                · tactic =>
                    exact hJs3 (0#64, nHi0, ()) mem ⟨rfl,
                      fun _ => ⟨by rw [f64ValRat_zero]; exact Rat.le_refl,
                                by rw [f64ValRat_zero]; exact rat_abs_nonneg (f64ValRat mB - 1)⟩,
                      hnHi0⟩
                · tactic =>
                    exact hJs3 (nLo0, nHi0, ()) mem ⟨rfl,
                      fun hf => by
                        have hge := fcmpLeaf_lt_false_ge hf f64IsFinite_zero_c (by assumption)
                        rw [f64ValRat_zero] at hge; exact ⟨hge, hnLo0 hf⟩,
                      hnHi0⟩
          · tactic =>
              have heq1 : f64ValRat mB = 1 := by
                by_cases h1 : f64ValRat mB = 1
                · exact h1
                · exfalso
                  have hne := (fcmpLeaf_eq_rat_ne hmF f64IsFinite_one_c).mpr
                    (by rwa [f64ValRat_one])
                  have hf : fcmpLeaf .ne .d mB 0x3FF0000000000000#64 = false := by assumption
                  rw [hf] at hne; cases hne
              have habs0 : (f64ValRat mB - 1).abs = 0 := by
                rw [heq1, show (1 : Rat) - 1 = 0 by grind]; decide
              exact hJs3 _ mem ⟨rfl, fun _ =>
                ⟨by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl,
                 by change f64ValRat 0#64 ≤ _; rw [f64ValRat_zero, habs0]; exact Rat.le_refl⟩,
                fun _ => by
                  change _ ≤ f64ValRat 0#64; rw [f64ValRat_zero, habs0]; exact Rat.le_refl⟩
      rintro ⟨numLo, numHi, ⟨⟩⟩ m' ⟨hm', hnumLo, hnumHi⟩; subst m'
      exact iv_ln_v_wp hAddLo hAddHi hSubLo hMulLo hMulHi hDivLo hDivHi hm hxFin hxPos hbiasLe
        hexpUBd hmLo hmHi hnegEq hxDecomp hnumLo hnumHi hFail hOk

private theorem iv_ln_norm_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    {x loPtr hiPtr x1 bias lo0 hi0 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (cell64 loPtr lo0 ⋆ (cell64 hiPtr hi0 ⋆ R)) mem)
    (hxFin : f64IsFinite x = true) (hxPos : 0 < f64ValRat x)
    (hx1F : f64IsFinite x1 = true) (hx1S : f64Sign x1 = false) (hx1E : 1 ≤ f64Exp x1)
    (hbiasLe : bias.toNat ≤ 1077)
    (hx1Eq : f64ValRat x = f64ValRat x1 * pow2Z (1023 - (bias.toNat : Int)))
    (hFail : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' → Q (false, ()) m')
    (hOk : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' →
      f64IsFinite lo' = true → f64IsFinite hi' = true →
      LnBracket (f64ValRat x) (f64ValRat lo') (f64ValRat hi') → Q (true, ()) m') :
    wp Γ Q X (lnAfterNorm loPtr hiPtr x1 bias) mem := by
  have hmantMod : (x1 &&& 0x000FFFFFFFFFFFFF#64).toNat = x1.toNat % 2 ^ 52 := by
    rw [BitVec.toNat_and, show (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  unfold lnAfterNorm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_let _ _ (fun (expU, mB, ()) m' =>
        m' = mem ∧ expU.toNat ≤ 2047 ∧ f64IsFinite mB = true ∧
        7 / 10 ≤ f64ValRat mB ∧ f64ValRat mB ≤ 15 / 10 ∧
        f64ValRat x = f64ValRat mB * pow2Z ((expU.toNat : Int) - (bias.toNat : Int))) ?_ ?_
      · intro Js2 hJs2
        sym =>
          fsteps_nogrp
          · tactic =>
              have hdec := ln_mant_decomp_exact (bias := bias.toNat) hx1F hx1S hx1E
              have hsq : ruqSqrt2Mant.toNat = 0x0006A09E667F3BCD := by decide
              have hge : ruqSqrt2Mant ≤ (x1 &&& 0x000FFFFFFFFFFFFF#64) := by
                change ruqSqrt2Mant.toNat ≤ (x1 &&& 0x000FFFFFFFFFFFFF#64).toNat
                rw [hsq, hmantMod]; omega
              simp only [hge, decide_true, ↓reduceIte] at hdec
              exact hJs2 _ mem ⟨rfl, hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2.1,
                hx1Eq.trans hdec.2.2.2.2⟩
          · tactic =>
              have hdec := ln_mant_decomp_exact (bias := bias.toNat) hx1F hx1S hx1E
              have hsq : ruqSqrt2Mant.toNat = 0x0006A09E667F3BCD := by decide
              have hlt : ¬(ruqSqrt2Mant ≤ (x1 &&& 0x000FFFFFFFFFFFFF#64)) := by
                change ¬(ruqSqrt2Mant.toNat ≤ (x1 &&& 0x000FFFFFFFFFFFFF#64).toNat)
                rw [hsq, hmantMod]; omega
              simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hdec
              exact hJs2 _ mem ⟨rfl, hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2.1,
                hx1Eq.trans hdec.2.2.2.2⟩
      rintro ⟨expU, mB, ⟨⟩⟩ m' ⟨hm', hexpUBd, hmF, hmLo, hmHi, hxDecomp⟩; subst m'
      exact iv_ln_num_wp hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hDivLo hDivHi hm hxFin hxPos
        hbiasLe hexpUBd hmF hmLo hmHi hxDecomp hFail hOk

private theorem floatResultRel_eq_pack_of_pack_finite {res : Float.Model.UnpackedFloat}
    {r : BitVec 64} (hr : floatResultRel .d res r)
    (hfin : f64IsFinite (packFloat .d res) = true) :
    r = packFloat .d res := by
  apply floatResultRel_eq_pack_of_res_not_nan hr
  cases res with
  | notANumber =>
      exfalso
      have hbad : f64IsFinite (packFloat .d Float.Model.UnpackedFloat.notANumber) = false := by
        decide
      rw [hbad] at hfin; cases hfin
  | _ => rfl

/-! ## 7. Top-Level WP Theorem (`iv_ln_f64_wp`, `<= std3`) -/

/-- `iv_ln_f64` satisfies `ivLnF64Spec` (`<= std3`, `0` sorry, `0` maxHeartbeats). -/
public theorem iv_ln_f64_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec) :
    ∀ xs m Q X, ivLnF64Spec xs m Q X → Func.wp Γ iv_ln_f64_body xs m Q X := by
  rintro ⟨x, loPtr, hiPtr, ⟨⟩⟩ mem Q X ⟨lo0, hi0, R, hMem, hPost⟩
  have hMemR : (cell64 loPtr lo0 ⋆ (cell64 hiPtr hi0 ⋆ R)) mem := sep_cast hMem (by fperm)
  have hFail : ∀ lo' hi' m',
      (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' → Q (false, ()) m' := fun lo' hi' m' hm =>
    hPost false lo' hi' m' (sep_cast hm (by fperm)) (fun h => Bool.noConfusion h)
  unfold Func.wp iv_ln_f64_body
  sym =>
    fsteps_nogrp
    ftactic =>
      fjoin_tup (fun (_ : Tup Val []) m' => m' = mem)
      · rintro ⟨⟩ m' hm'; subst m'
        sym => fsteps; tactic => exact hFail _ _ _ (by assumption)
      intro Js0 hJs0
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hxFin : f64IsFinite x = true := (f64IsFinite_iff_expMask x).mpr (by assumption)
            have hxPos : 0 < f64ValRat x := (fcmpLeaf_gt_zero_iff hxFin).mp (by assumption)
            have hxSign : f64Sign x = false := f64Sign_false_of_val_pos hxPos
            have hOk : ∀ lo' hi' m', (cell64 loPtr lo' ⋆ (cell64 hiPtr hi' ⋆ R)) m' →
                f64IsFinite lo' = true → f64IsFinite hi' = true →
                LnBracket (f64ValRat x) (f64ValRat lo') (f64ValRat hi') → Q (true, ()) m' :=
              fun lo' hi' m' hm hloF hhiF hbr =>
                hPost true lo' hi' m' (sep_cast hm (by fperm)) fun _ =>
                  ⟨hxFin, hxPos, hloF, hhiF, hbr⟩
            refine wp_join_let _ _ (fun (x1, bits1, bias, ()) m' =>
              m' = mem ∧ bits1 = x1 ∧ f64IsFinite x1 = true ∧ f64Sign x1 = false ∧
              1 ≤ f64Exp x1 ∧ bias.toNat ≤ 1077 ∧
              f64ValRat x = f64ValRat x1 * pow2Z (1023 - (bias.toNat : Int))) ?_ ?_
            · intro Js1 hJs1
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hsub : (x &&& ivExpMask) = 0#64 := by assumption
                    obtain ⟨hyF, hyS, hyE, hyEq⟩ := subnormal_mul_pow2_54_exact hxFin hxPos hsub
                    have hrel : floatResultRel .d (Float.Model.UnpackedFloat.mul .binary64
                        (unpackFloat .d x) (unpackFloat .d ruqPow2_54Bits)) r := by assumption
                    have hreq : r = f64Mul x ruqPow2_54Bits :=
                      floatResultRel_eq_pack_of_pack_finite hrel hyF
                    rw [hreq]
                    exact hJs1 _ mem ⟨rfl, rfl, hyF, hyS, hyE, by decide, by
                      rw [hyEq, show (1023 - ((1077 : BitVec 64).toNat : Int)) = -54 by decide,
                        Rat.mul_assoc, ← pow2Z_add]
                      change f64ValRat x = f64ValRat x * pow2Z 0
                      rw [pow2Z_zero]; grind⟩
                · tactic =>
                    have hne : (x &&& ivExpMask) ≠ 0#64 := by assumption
                    have hexpPos : 1 ≤ f64Exp x := by
                      by_cases h0 : f64Exp x = 0
                      · exact absurd ((f64Exp_eq_zero_iff_mask x).mpr h0) hne
                      · omega
                    exact hJs1 _ mem ⟨rfl, rfl, hxFin, hxSign, hexpPos, by decide, by
                      rw [show (1023 - ((1023 : BitVec 64).toNat : Int)) = 0 by decide, pow2Z_zero]
                      grind⟩
            rintro ⟨x1, bits1, bias, ⟨⟩⟩ m' ⟨hm', hbx, hx1F, hx1S, hx1E, hbiasLe, hx1Eq⟩
            subst m'; subst bits1
            exact iv_ln_norm_wp hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hDivLo hDivHi hMemR
              hxFin hxPos hx1F hx1S hx1E hbiasLe hx1Eq hFail hOk
        · tactic => exact hJs0 () mem rfl
        · tactic => exact hJs0 () mem rfl

#assert_std3 iv_ln_f64_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.IvLn
