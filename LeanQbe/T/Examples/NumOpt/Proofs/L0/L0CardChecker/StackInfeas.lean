/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.StackInfeas`: WP Proof for `l0c1_step_infeas_collapse` (`<= std3`)

Verifies `l0c1_step_infeas_collapse` (`OP_INFEAS`, `OP_COLLAPSE0`, `OP_COLLAPSE1`) via
`StepHelpers.{l0c1_poolInv_infeas, l0c1_poolInv_collapse0, l0c1_poolInv_collapse1}` using
`c0_subexpr_slice!` phase slicing, `HeadCore` (`fsteps_straight`), and flat `InfRowMem`
combinators.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StackInfeas

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Spec Src.L0CardChecker Proofs CheckerHelpers L0CardSpecs Specs FrameHelpers MathHelpers
open StepHelpers Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit (bv_sub1_toNat)
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers.Kit (bv8_eq_3_add
  bv8_eq_of_setWidth32_eq bv8_ne_of_setWidth32_ne bv_pos_of_ne0 finCount_fin64_step finCount_lt_full
  finCount_lt_zero i8_row_take_getD i8_row_take_len n_le_align8 n_lt_succ_iff_ne
  n_lt_succ_ne n_sub1_add1 n_sub1_lt n_sub_lt sos1_prod_lt)

/-! ## 1. Pure Helpers: Support Bounds, Box Infeasibility, & Bit-Test Lemmas -/

private theorem rat_ite01_nn (c : Prop) [Decidable c] : (0 : Rat) ≤ if c then (1 : Rat) else 0 :=
  if h : c then (ite_eq_left h) ▸ (by decide : (0 : Rat) ≤ 1)
  else (ite_eq_right h) ▸ Rat.le_refl

private theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c :=
  Rat.not_le.mp fun hca => Rat.not_le.mpr hab (Rat.le_trans hbc hca)

private theorem rat_neg_lt_of_lt_neg {a b : Rat} (h : -a < b) : -b < a := by
  have h1 : -a + a < b + a := Rat.add_lt_add_right.mpr h
  rw [Rat.neg_add_cancel] at h1
  have h2 : (-b) + 0 < (-b) + (b + a) := Rat.add_lt_add_left.mpr h1
  rw [Rat.add_zero, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add] at h2
  exact h2

private theorem bit_test_ne_zero_iff {actMask : BitVec 64} {t : Nat} :
    (((actMask >>> t) &&& 1#64) ≠ 0#64) ↔ (((actMask >>> t) &&& 1#64) = 1#64) := by
  constructor
  · intro hne
    apply BitVec.eq_of_getLsbD_eq; intro b
    cases b with
    | zero =>
      simp only [BitVec.getLsbD_one]
      cases hv : ((actMask >>> t) &&& 1#64).getLsbD 0
      · exfalso; apply hne
        apply BitVec.eq_of_getLsbD_eq; intro k
        cases k with
        | zero => simpa using hv
        | succ k' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      · simp
    | succ b' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
  · intro h; rw [h]; decide

private theorem finCount_lt_step_eq {p j : Nat} (hj : j < p) (q : Fin p → Bool) :
    finCount (fun k : Fin p => decide (k.val < j + 1) && q k) =
      finCount (fun k : Fin p => decide (k.val < j) && q k) + (if q ⟨j, hj⟩ then 1 else 0) := by
  have hrat : (finCount (fun k : Fin p => decide (k.val < j + 1) && q k) : Rat) =
      (finCount (fun k : Fin p => decide (k.val < j) && q k) : Rat) +
        (if q ⟨j, hj⟩ then (1 : Rat) else 0) := by
    rw [finCount_cast_rat, finCount_cast_rat,
      show (if q ⟨j, hj⟩ then (1 : Rat) else 0) =
        finSum (fun k : Fin p => if k = ⟨j, hj⟩ then (if q ⟨j,
          hj⟩ then (1 : Rat) else 0) else 0) from
        (finSum_ite_eq ⟨j, hj⟩ _).symm, ← finSum_add]
    refine finSum_congr fun k => ?_
    by_cases hk : k.val = j
    · have hkf : k = ⟨j, hj⟩ := Fin.ext hk; subst hkf
      cases hq : q ⟨j, hj⟩ <;> simp [Rat.add_zero, Rat.zero_add]
    · have hne : k ≠ ⟨j, hj⟩ := fun h => hk (congrArg Fin.val h)
      simp [hne, n_lt_succ_iff_ne hk, Rat.add_zero]
  have hcast : ((finCount (fun k : Fin p => decide (k.val < j) && q k) +
      (if q ⟨j, hj⟩ then 1 else 0) : Nat) : Rat) =
      (finCount (fun k : Fin p => decide (k.val < j) && q k) : Rat) +
        (if q ⟨j, hj⟩ then (1 : Rat) else 0) := by
    cases q ⟨j, hj⟩ <;> simp [Rat.natCast_add, Rat.add_zero]
  exact Rat.natCast_inj.mp (hrat.trans hcast.symm)

private theorem bv64_add1 (a : BitVec 64) (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := bv64_add1_toNat a h

private theorem bv8_ge3_of_ne012 {a : BitVec 8} (h0 : a ≠ 0#8) (h1 : a ≠ 1#8) (h2 : a ≠ 2#8) :
    3 ≤ a.toNat := by
  match hm : a.toNat with
  | 0 => exact absurd (BitVec.eq_of_toNat_eq hm) h0
  | 1 => exact absurd (BitVec.eq_of_toNat_eq hm) h1
  | 2 => exact absurd (BitVec.eq_of_toNat_eq hm) h2
  | n + 3 => exact Nat.le_add_left 3 n

private theorem bv8_eq1_of_lt3 {a : BitVec 8} (hlt : a.toNat < 3) (h0 : a ≠ 0#8) (h2 : a ≠ 2#8) :
    a = 1#8 := by
  match hm : a.toNat with
  | 0 => exact absurd (BitVec.eq_of_toNat_eq hm) h0
  | 1 => exact BitVec.eq_of_toNat_eq hm
  | 2 => exact absurd (BitVec.eq_of_toNat_eq hm) h2
  | n + 3 => rw [hm] at hlt; exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 3 n))

private theorem decodeL0C1Stack_congr {p stride : Nat}
    {a1 a2 : List (BitVec 8)} {m1 m2 : List (BitVec 64)} :
    ∀ k : Nat,
      (∀ r < k, ∀ j : Fin p, a1.getD (r * stride + j.val) 0#8 = a2.getD (r * stride + j.val) 0#8) →
      (∀ r < k, m1.getD r 0#64 = m2.getD r 0#64) →
      decodeL0C1Stack p stride a1 m1 k = decodeL0C1Stack p stride a2 m2 k
  | 0, _, _ => rfl
  | k + 1, ha, hm => by
    simp only [decodeL0C1Stack]; congr 1
    · unfold decodeL0C1Node; congr 1
      · funext j; exact ha k (Nat.lt_succ_self k) j
      · exact hm k (Nat.lt_succ_self k)
    · exact decodeL0C1Stack_congr k
        (fun r hr => ha r (Nat.lt_succ_of_lt hr)) (fun r hr => hm r (Nat.lt_succ_of_lt hr))

private theorem supportCount_ge_k1_add_mp {p : Nat} {nd : L0C1Node p} {β : RVec p}
    (hcons : L0C1NodeConsistent nd β) :
    finCount (fun j : Fin p => nd.raw j == 2#8) +
      finCount (fun g : Fin 64 => bit64Test nd.mm g.val) ≤ supportCount β := by
  have hrat : ((finCount (fun j : Fin p => nd.raw j == 2#8) +
      finCount (fun g : Fin 64 => bit64Test nd.mm g.val) : Nat) : Rat) ≤
      (supportCount β : Rat) := by
    rw [Rat.natCast_add, finCount_cast_rat, finCount_cast_rat]
    unfold supportCount; rw [finCount_cast_rat]
    have hmpLe :
        finSum (fun g : Fin 64 => if bit64Test nd.mm g.val = true then (1 : Rat) else 0) ≤
        finSum (fun j : Fin p => if nd.raw j ≠ 2#8 ∧ β j ≠ 0 then (1 : Rat) else 0) := by
      have h1 :
          finSum (fun g : Fin 64 => if bit64Test nd.mm g.val = true then (1 : Rat) else 0) ≤
          finSum (fun g : Fin 64 => finSum (fun j : Fin p =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0 then (1 : Rat) else 0)) := by
        refine finSum_le fun g => ?_
        by_cases hbt : bit64Test nd.mm g.val = true
        · simp only [hbt, ↓reduceIte]
          obtain ⟨j0, hj0r, hj0nz⟩ := hcons.2.2 g ((bit64Test_eq_true _ _).mp hbt)
          exact calc (1 : Rat) = finSum (fun j : Fin p => if j = j0 then (1 : Rat) else 0) :=
              (finSum_ite_eq j0 (1 : Rat)).symm
            _ ≤ _ := finSum_le fun j => by
              by_cases hjj : j = j0
              · subst hjj; simp [hj0r, hj0nz]
              · rw [ite_eq_right hjj]; exact rat_ite01_nn _
        · simp only [hbt]
          exact calc (0 : Rat) = finSum (fun _ : Fin p => (0 : Rat)) := finSum_zero.symm
            _ ≤ _ := finSum_le fun j => rat_ite01_nn _
      have h2 : finSum (fun g : Fin 64 => finSum (fun j : Fin p =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0 then (1 : Rat) else 0)) =
          finSum (fun j : Fin p => finSum (fun g : Fin 64 =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0 then (1 : Rat) else 0)) :=
        finSum_swap _
      have h3 : finSum (fun j : Fin p => finSum (fun g : Fin 64 =>
            if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0 then (1 : Rat) else 0)) ≤
          finSum (fun j : Fin p => if nd.raw j ≠ 2#8 ∧ β j ≠ 0 then (1 : Rat) else 0) := by
        refine finSum_le fun j => ?_
        by_cases hMP : ∃ g0 : Fin 64, nd.raw j = BitVec.ofNat 8 (3 + g0.val) ∧ β j ≠ 0
        · rcases hMP with ⟨g0, hg0r, hg0nz⟩
          have hne2 : nd.raw j ≠ 2#8 := by rw [hg0r]; exact (bv8_3_add_ne g0).2.2
          rw [ite_eq_left ⟨hne2, hg0nz⟩]
          have hleG : finSum (fun g : Fin 64 =>
              if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0 then (1 : Rat) else 0) ≤
              finSum (fun g : Fin 64 => if g = g0 then (1 : Rat) else 0) :=
            finSum_le fun g => by
              by_cases hgg : g = g0
              · subst hgg; simp [hg0r, hg0nz]
              · simp only [hgg, ↓reduceIte]
                have hneTag : nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) := fun heq =>
                  hgg (bv8_3_add_inj (hg0r.symm.trans heq)).symm
                simp [hneTag]
          rw [finSum_ite_eq g0 (1 : Rat)] at hleG; exact hleG
        · have hz : (fun g : Fin 64 => if nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧
              β j ≠ 0 then (1 : Rat) else 0) = fun _ => 0 := funext fun g => by
            have hnot : ¬ (nd.raw j = BitVec.ofNat 8 (3 + g.val) ∧ β j ≠ 0) := fun h => hMP ⟨g, h⟩
            simp [hnot]
          rw [hz, finSum_zero]; exact rat_ite01_nn _
      exact Rat.le_trans h1 (h2 ▸ h3)
    have hsum : finSum (fun j : Fin p => if (nd.raw j == 2#8) = true then (1 : Rat) else 0) +
        finSum (fun j : Fin p => if nd.raw j ≠ 2#8 ∧ β j ≠ 0 then (1 : Rat) else 0) ≤
        finSum (fun j : Fin p => if (if β j = 0 then false else true) =
          true then (1 : Rat) else 0) := by
      rw [← finSum_add]
      refine finSum_le fun j => ?_
      by_cases h2 : nd.raw j = 2#8
      · have hnz := hcons.2.1 j h2
        simp [h2, hnz, Rat.add_zero]
      · by_cases hnz : β j = 0
        · simp [h2, hnz, Rat.add_zero]
        · simp [h2, hnz, Rat.zero_add]
    exact Rat.le_trans (Rat.add_le_add_left.mpr hmpLe) hsum
  exact Rat.natCast_le_natCast.mp hrat

private theorem supportCount_le_k1_add_und {p : Nat} {nd : L0C1Node p} {β : RVec p}
    (hcons : L0C1NodeConsistent nd β) :
    supportCount β ≤
      finCount (fun k : Fin p => nd.raw k == 2#8) +
      finCount (fun k : Fin p => nd.raw k == 0#8 || decide (3 ≤ (nd.raw k).toNat)) := by
  have hle : (supportCount β : Rat) ≤
      ((finCount (fun k : Fin p => nd.raw k == 2#8) +
        finCount (fun k : Fin p => nd.raw k == 0#8 || decide (3 ≤
          (nd.raw k).toNat)) : Nat) : Rat) := by
    unfold supportCount
    simp only [Rat.natCast_add, finCount_cast_rat, ← finSum_add]
    refine finSum_le fun k => ?_
    by_cases hnz : β k = 0
    · simp only [hnz, ↓reduceIte, Bool.false_eq_true]
      exact Rat.add_nonneg (rat_ite01_nn _) (rat_ite01_nn _)
    · have hne1 : nd.raw k ≠ 1#8 := fun h1 => hnz (hcons.1 k h1)
      simp only [hnz, ↓reduceIte]
      by_cases h2 : nd.raw k = 2#8
      · simp only [h2, beq_self_eq_true, ↓reduceIte]
        have hnn : (0 : Rat) ≤ if ((2#8 == 0#8) || decide (3 ≤ (2#8 : BitVec 8).toNat)) = true
            then (1 : Rat) else 0 := rat_ite01_nn _
        exact Rat.le_trans (by rw [Rat.add_zero]; exact Rat.le_refl) (Rat.add_le_add_left.mpr hnn)
      · by_cases h0 : nd.raw k = 0#8
        · simp [h0, Rat.zero_add]
        · have hge3 : 3 ≤ (nd.raw k).toNat := bv8_ge3_of_ne012 h0 hne1 h2
          simp [h2, hge3, Rat.zero_add]
  exact Rat.natCast_le_natCast.mp hle

private theorem box_infeas_minEff {loBit hiBit dminBit : BitVec 64} {loO hiO : Option Rat}
    (hloD : decodeLoBound loBit = some loO) (hhiD : decodeHiBound hiBit = some hiO)
    (hdF : f64IsFinite dminBit = true)
    (hgt : fcmpLeaf .gt .d loBit (dminBit ^^^ 0x8000000000000000#64) = true)
    (hlt : fcmpLeaf .lt .d hiBit dminBit = true) :
    ∀ z : Rat, loSat loO z → hiSat hiO z → f64ValRat dminBit ≤ z.abs → False := by
  have hloF : f64IsFinite loBit = true ∧ loO = some (f64ValRat loBit) := by
    unfold decodeLoBound at hloD
    by_cases hf : f64IsFinite loBit = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hloD; exact ⟨hf, hloD.symm⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hloD
      by_cases heq : (loBit == ivNInfBits) = true
      · have hni : loBit = ivNInfBits := beq_iff_eq.mp heq
        subst hni
        have hndF : f64IsFinite (dminBit ^^^ 0x8000000000000000#64) = true := by
          rw [f64IsFinite_fneg]; exact hdF
        have hfa : (unpackFloat .d (dminBit ^^^ 0x8000000000000000#64)).isFinite = true :=
          (f64IsFinite_iff_isFinite _).symm.trans hndF
        unfold fcmpLeaf at hgt
        rw [show ivNInfBits = 0xFFF0000000000000#64 from rfl, unpack_ninf] at hgt
        cases hu : unpackFloat .d (dminBit ^^^ 0x8000000000000000#64) with
        | notANumber | infinity _ => rw [hu] at hfa; cases hfa
        | zero _ | finite _ _ _ _ => rw [hu] at hgt; cases hgt
      · dsimp only [ivNInfBits] at heq; rw [ite_eq_right heq] at hloD; cases hloD
  have hhiF : f64IsFinite hiBit = true ∧ hiO = some (f64ValRat hiBit) := by
    unfold decodeHiBound at hhiD
    by_cases hf : f64IsFinite hiBit = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hhiD; exact ⟨hf, hhiD.symm⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hhiD
      by_cases heq : (hiBit == ivPInfBits) = true
      · have hpi : hiBit = ivPInfBits := beq_iff_eq.mp heq
        subst hpi
        have hfa : (unpackFloat .d dminBit).isFinite = true :=
          (f64IsFinite_iff_isFinite _).symm.trans hdF
        unfold fcmpLeaf at hlt
        rw [show ivPInfBits = 0x7FF0000000000000#64 from rfl, unpack_pinf] at hlt
        cases hu : unpackFloat .d dminBit with
        | notANumber | infinity _ => rw [hu] at hfa; cases hfa
        | zero _ | finite _ _ _ _ => rw [hu] at hlt; cases hlt
      · dsimp only [ivPInfBits] at heq; rw [ite_eq_right heq] at hhiD; cases hhiD
  have hndF : f64IsFinite (dminBit ^^^ 0x8000000000000000#64) = true := by rwa [f64IsFinite_fneg]
  have hloGt : -f64ValRat dminBit < f64ValRat loBit := by
    have h := (fcmpLeaf_eq_rat_gt hloF.1 hndF).mp hgt
    rwa [f64ValRat_neg] at h
  have hhiLt : f64ValRat hiBit < f64ValRat dminBit := (fcmpLeaf_eq_rat_lt hhiF.1 hdF).mp hlt
  intro z hlo hhi habs
  rw [hloF.2] at hlo; rw [hhiF.2] at hhi
  change f64ValRat loBit ≤ z at hlo; change z ≤ f64ValRat hiBit at hhi
  rw [rat_abs_eq] at habs
  by_cases hnn : 0 ≤ z
  · rw [ite_eq_left hnn] at habs
    exact Rat.not_lt.mpr (Rat.le_trans habs hhi) hhiLt
  · rw [ite_eq_right hnn] at habs
    have hnegzLt : -z < f64ValRat dminBit := rat_neg_lt_of_lt_neg (rat_lt_of_lt_of_le hloGt hlo)
    exact Rat.not_lt.mpr habs hnegzLt

private theorem box_infeas_zero {loBit hiBit : BitVec 64} {loO hiO : Option Rat}
    (hloD : decodeLoBound loBit = some loO) (hhiD : decodeHiBound hiBit = some hiO)
    (heqL : fcmpLeaf .eq .d loBit 0#64 = true) (heqH : fcmpLeaf .eq .d hiBit 0#64 = true) :
    ∀ z : Rat, loSat loO z → hiSat hiO z → z = 0 := by
  have hloF : f64IsFinite loBit = true ∧ loO = some (f64ValRat loBit) := by
    unfold decodeLoBound at hloD
    by_cases hf : f64IsFinite loBit = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hloD; exact ⟨hf, hloD.symm⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hloD
      by_cases heq : (loBit == ivNInfBits) = true
      · have hni : loBit = ivNInfBits := beq_iff_eq.mp heq
        subst hni; exact absurd heqL (by decide)
      · dsimp only [ivNInfBits] at heq; rw [ite_eq_right heq] at hloD; cases hloD
  have hhiF : f64IsFinite hiBit = true ∧ hiO = some (f64ValRat hiBit) := by
    unfold decodeHiBound at hhiD
    by_cases hf : f64IsFinite hiBit = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hhiD; exact ⟨hf, hhiD.symm⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hhiD
      by_cases heq : (hiBit == ivPInfBits) = true
      · have hpi : hiBit = ivPInfBits := beq_iff_eq.mp heq
        subst hpi; exact absurd heqH (by decide)
      · dsimp only [ivPInfBits] at heq; rw [ite_eq_right heq] at hhiD; cases hhiD
  have hl0 : f64ValRat loBit = 0 := by
    have h := (fcmpLeaf_eq_rat_eq hloF.1 f64IsFinite_zero).mp heqL
    rwa [f64ValRat_zero] at h
  have hh0 : f64ValRat hiBit = 0 := by
    have h := (fcmpLeaf_eq_rat_eq hhiF.1 f64IsFinite_zero).mp heqH
    rwa [f64ValRat_zero] at h
  intro z hlo hhi
  rw [hloF.2, hl0] at hlo; rw [hhiF.2, hh0] at hhi
  change (0 : Rat) ≤ z at hlo; change z ≤ 0 at hhi
  exact Rat.le_antisymm hhi hlo

/-! ### Compatibility Export (`infStCells_fc_eq`) -/

private def infStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta,
      st.pWork2n, st.pColNormHi, st.pColNormOk] ⋆
    array64 (stPtr + 112#64) [st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64,
      st.pTileClG, st.pTileMpMax] ⋆
    array64 (stPtr + 168#64) [st.pCjBuf, st.pTmpBeta] ⋆
    array64 (stPtr + 200#64) [st.poolM, st.maxDepth, st.nComps, st.nEvents] ⋆
    cell64 (stPtr + 240#64) st.poolLen ⋆
    array64 (stPtr + 256#64) [st.tileCnt, st.curPos, st.leavesChecked] ⋆
    array64 (stPtr + 288#64) [st.nCoeffHi, st.etaN, st.minDLo])

private abbrev infStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
  cell64 (stPtr + 160#64) st.pTileMpCnt ⋆ cell64 (stPtr + 184#64) st.flags ⋆
  cell64 (stPtr + 192#64) st.cardK ⋆ cell64 (stPtr + 232#64) st.stride ⋆
  cell64 (stPtr + 248#64) sp' ⋆ cell64 (stPtr + 280#64) st.deltaMin ⋆
  infStShield stPtr st

fc_unfold infStCells

/-! ## 2. Flat Memory Predicate (`InfRowMem`) & O(1) Combinators -/

private theorem sep_lc (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem bv64_addr_idx8 (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm j.toNat 8])

private theorem bv64_addr_idx1 (base j : BitVec 64) :
    base + j = base + BitVec.ofNat 64 (i8.bytes * j.toNat) := by
  have h1 : i8.bytes = 1 := rfl
  rw [h1, Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem ult_true_lt {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat :=
  of_decide_eq_true (BitVec.ult_eq_decide ▸ h)

private theorem ult_false_not_lt {a b : BitVec 64} (h : a.ult b = false) : ¬(a.toNat < b.toNat) :=
  of_decide_eq_false (BitVec.ult_eq_decide ▸ h)

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨ht, he⟩

private theorem wp_group_t {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs m', wp Γ Q X (cont xs) m' → J xs m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) entry) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J hJ

private theorem wp_group_unit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [] → Expr Val Cont rs} {entry : Tup Cont [[]] → Expr Val Cont rs}
    (h : ∀ J : Cont [], (∀ m', wp Γ Q X (cont ()) m' → J () m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) entry) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun m' hm' => hJ () m' hm')

private theorem loadVal_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + BitVec.ofNat 64 (8 * i)) = some xs[i] := by
  rw [array64_focus a xs hi, sep_assoc] at h
  exact loadVal_cell (t := f64) (by decide) h

private def infProbSh (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) : Mem 64 → Prop :=
  Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
    array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs)

private def infSaRest (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (p : Nat) : Mem 64 → Prop :=
  Shield (array (t := i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) *
    bwenAlign8 p)) ⋆
    array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 p +
      bwenAlign8 p))
      (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 p + bwenAlign8 p)))

private def InfRowMem (probPtr stPtr topPtr : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 st : BwenL0C1StateStruct) (mmWs mc : List (BitVec 64))
    (top : List (BitVec 8)) (Rest : Mem 64 → Prop) : Mem 64 → Prop :=
  BwenL0C1ProbMem probPtr ps ⋆ BwenL0C1StateMem stPtr st ⋆
    array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array64 st0.pStackMm mmWs ⋆ array64 st0.pTileMpCnt mc ⋆
    array (t := i8) topPtr top ⋆ Rest

private theorem wp_rm_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr topPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 st : BwenL0C1StateStruct} {mmWs mc : List (BitVec 64)} {top : List (BitVec 8)}
    {Rest : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs}
    (hm : InfRowMem probPtr stPtr topPtr ps pb st0 st mmWs mc top Rest m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 10)
    (hv : ps.toWords[i]'(list_lt 10 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m := by
  unfold InfRowMem BwenL0C1ProbMem at hm; simp only [sep_assoc] at hm
  exact ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 10 rfl hi) hm, hk⟩

private theorem wp_rm_ld_st_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr topPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 st : BwenL0C1StateStruct} {mmWs mc : List (BitVec 64)} {top : List (BitVec 8)}
    {Rest : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs}
    (hm : InfRowMem probPtr stPtr topPtr ps pb st0 st mmWs mc top Rest m)
    (ha : a.val = stPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 39)
    (hv : (l0c1StList st)[i]'(list_lt 39 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m := by
  unfold InfRowMem BwenL0C1StateMem at hm; rw [l0c1StList_eq] at hm; simp only [sep_assoc] at hm
  rw [sep_lc (BwenL0C1ProbMem probPtr ps)] at hm
  exact ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 39 rfl hi) hm, hk⟩

private theorem wp_rm_ld_st_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr topPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 st : BwenL0C1StateStruct} {mmWs mc : List (BitVec 64)} {top : List (BitVec 8)}
    {Rest : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64}
    {k : Val f64 → Expr Val Cont rs}
    (hm : InfRowMem probPtr stPtr topPtr ps pb st0 st mmWs mc top Rest m)
    (ha : a.val = stPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 39)
    (hv : (l0c1StList st)[i]'(list_lt 39 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load f64 a k) m := by
  unfold InfRowMem BwenL0C1StateMem at hm; rw [l0c1StList_eq] at hm; simp only [sep_assoc] at hm
  rw [sep_lc (BwenL0C1ProbMem probPtr ps)] at hm
  exact ⟨v, hv ▸ ha ▸ loadVal_f64_array64 (list_lt 39 rfl hi) hm, hk⟩

private theorem wp_rm_st_err {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr topPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 st : BwenL0C1StateStruct} {mmWs mc : List (BitVec 64)} {top : List (BitVec 8)}
    {Rest : Mem 64 → Prop} {v a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : InfRowMem probPtr stPtr topPtr ps pb st0 st mmWs mc top Rest m)
    (ha : a.val = stPtr + 32#64)
    (hk : ∀ m', InfRowMem probPtr stPtr topPtr ps pb st0
      { st with cert := { st.cert with err_code := v.val } } mmWs mc top Rest m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m := by
  unfold InfRowMem BwenL0C1StateMem at hm; rw [l0c1StList_eq] at hm; simp only [sep_assoc] at hm
  rw [sep_lc (BwenL0C1ProbMem probPtr ps)] at hm
  have hs := store_array64 (i := 4) v.val (list_lt 39 rfl (by decide)) hm
  have h2 := hs.2; rw [sep_lc (array64 stPtr _)] at h2
  exact ⟨ha ▸ hs.1, hk _ (by
    unfold InfRowMem BwenL0C1StateMem; rw [l0c1StList_eq]; simp only [sep_assoc]; exact ha ▸ h2)⟩

private theorem wp_rm_st_sp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr topPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 st : BwenL0C1StateStruct} {mmWs mc : List (BitVec 64)} {top : List (BitVec 8)}
    {Rest : Mem 64 → Prop} {v a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : InfRowMem probPtr stPtr topPtr ps pb st0 st mmWs mc top Rest m)
    (ha : a.val = stPtr + 248#64)
    (hk : ∀ m', InfRowMem probPtr stPtr topPtr ps pb st0
      { st with sp := v.val } mmWs mc top Rest m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m := by
  unfold InfRowMem BwenL0C1StateMem at hm; rw [l0c1StList_eq] at hm; simp only [sep_assoc] at hm
  rw [sep_lc (BwenL0C1ProbMem probPtr ps)] at hm
  have hs := store_array64 (i := 31) v.val (list_lt 39 rfl (by decide)) hm
  have h2 := hs.2; rw [sep_lc (array64 stPtr _)] at h2
  exact ⟨ha ▸ hs.1, hk _ (by
    unfold InfRowMem BwenL0C1StateMem; rw [l0c1StList_eq]; simp only [sep_assoc]; exact ha ▸ h2)⟩

private theorem sep_rm_lo_pull {P S L H M C T R : Mem 64 → Prop} :
    (P ⋆ S ⋆ L ⋆ H ⋆ M ⋆ C ⋆ T ⋆ R) = (L ⋆ (P ⋆ S ⋆ H ⋆ M ⋆ C ⋆ T ⋆ R)) := by
  simp only [sep_assoc]; rw [sep_lc S L, sep_lc P L]

private theorem sep_rm_hi_pull {P S L H M C T R : Mem 64 → Prop} :
    (P ⋆ S ⋆ L ⋆ H ⋆ M ⋆ C ⋆ T ⋆ R) = (H ⋆ (P ⋆ S ⋆ L ⋆ M ⋆ C ⋆ T ⋆ R)) := by
  simp only [sep_assoc]; rw [sep_lc L H, sep_lc S H, sep_lc P H]

private theorem sep_rm_mm_pull {P S L H M C T R : Mem 64 → Prop} :
    (P ⋆ S ⋆ L ⋆ H ⋆ M ⋆ C ⋆ T ⋆ R) = (M ⋆ (P ⋆ S ⋆ L ⋆ H ⋆ C ⋆ T ⋆ R)) := by
  simp only [sep_assoc]; rw [sep_lc H M, sep_lc L M, sep_lc S M, sep_lc P M]

private theorem sep_rm_mc_pull {P S L H M C T R : Mem 64 → Prop} :
    (P ⋆ S ⋆ L ⋆ H ⋆ M ⋆ C ⋆ T ⋆ R) = (C ⋆ (P ⋆ S ⋆ L ⋆ H ⋆ M ⋆ T ⋆ R)) := by
  simp only [sep_assoc]; rw [sep_lc M C, sep_lc H C, sep_lc L C, sep_lc S C, sep_lc P C]

private theorem sep_rm_top_pull {P S L H M C T R : Mem 64 → Prop} :
    (P ⋆ S ⋆ L ⋆ H ⋆ M ⋆ C ⋆ T ⋆ R) = (T ⋆ (P ⋆ S ⋆ L ⋆ H ⋆ M ⋆ C ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_lc C T, sep_lc M T, sep_lc H T, sep_lc L T, sep_lc S T, sep_lc P T]

private theorem wp_rm_ld_lo {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr topPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 st : BwenL0C1StateStruct} {mmWs mc : List (BitVec 64)} {top : List (BitVec 8)}
    {Rest : Mem 64 → Prop} (idx : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : InfRowMem probPtr stPtr topPtr ps pb st0 st mmWs mc top Rest m)
    (ha : a.val = ps.pLo + idx * 8#64) (hi : idx.toNat < pb.loWs.length)
    (hk : wp Γ Q X (k (pb.loWs[idx.toNat]'hi)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold InfRowMem at hm
  exact ⟨_, (ha.trans (bv64_addr_idx8 ps.pLo idx)) ▸ loadVal_f64_array64 hi (sep_rm_lo_pull ▸ hm),
    hk⟩

private theorem wp_rm_ld_hi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr topPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 st : BwenL0C1StateStruct} {mmWs mc : List (BitVec 64)} {top : List (BitVec 8)}
    {Rest : Mem 64 → Prop} (idx : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : InfRowMem probPtr stPtr topPtr ps pb st0 st mmWs mc top Rest m)
    (ha : a.val = ps.pHi + idx * 8#64) (hi : idx.toNat < pb.hiWs.length)
    (hk : wp Γ Q X (k (pb.hiWs[idx.toNat]'hi)) m) : wp Γ Q X (.load f64 a k) m := by
  unfold InfRowMem at hm
  exact ⟨_, (ha.trans (bv64_addr_idx8 ps.pHi idx)) ▸ loadVal_f64_array64 hi (sep_rm_hi_pull ▸ hm),
    hk⟩

private theorem wp_rm_ld_mm {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr topPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 st : BwenL0C1StateStruct} {mmWs mc : List (BitVec 64)} {top : List (BitVec 8)}
    {Rest : Mem 64 → Prop} (idx : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : InfRowMem probPtr stPtr topPtr ps pb st0 st mmWs mc top Rest m)
    (ha : a.val = st0.pStackMm + idx * 8#64) (hi : idx.toNat < mmWs.length)
    (hk : wp Γ Q X (k (mmWs[idx.toNat]'hi)) m) : wp Γ Q X (.load i64 a k) m := by
  unfold InfRowMem at hm
  exact ⟨_, (ha.trans (bv64_addr_idx8 st0.pStackMm idx)) ▸
    loadVal_array64 hi (sep_rm_mm_pull ▸ hm), hk⟩

private theorem wp_rm_ld_mc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr topPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 st : BwenL0C1StateStruct} {mmWs mc : List (BitVec 64)} {top : List (BitVec 8)}
    {Rest : Mem 64 → Prop} (idx : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : InfRowMem probPtr stPtr topPtr ps pb st0 st mmWs mc top Rest m)
    (ha : a.val = st0.pTileMpCnt + idx * 8#64) (hi : idx.toNat < mc.length)
    (hk : wp Γ Q X (k (mc[idx.toNat]'hi)) m) : wp Γ Q X (.load i64 a k) m := by
  unfold InfRowMem at hm
  exact ⟨_, (ha.trans (bv64_addr_idx8 st0.pTileMpCnt idx)) ▸
    loadVal_array64 hi (sep_rm_mc_pull ▸ hm), hk⟩

private theorem wp_rm_st_mc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr topPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 st : BwenL0C1StateStruct} {mmWs mc : List (BitVec 64)} {top : List (BitVec 8)}
    {Rest : Mem 64 → Prop} (idx : BitVec 64) {v a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : InfRowMem probPtr stPtr topPtr ps pb st0 st mmWs mc top Rest m)
    (ha : a.val = st0.pTileMpCnt + idx * 8#64) (hi : idx.toNat < mc.length)
    (hk : ∀ m', InfRowMem probPtr stPtr topPtr ps pb st0 st mmWs (mc.set idx.toNat v.val)
      top Rest m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m := by
  unfold InfRowMem at hm
  have hs := store_array64 v.val hi (sep_rm_mc_pull ▸ hm)
  have haddr : a.val = st0.pTileMpCnt + BitVec.ofNat 64 (8 * idx.toNat) :=
    ha.trans (bv64_addr_idx8 st0.pTileMpCnt idx)
  exact ⟨haddr ▸ hs.1, hk _ (by unfold InfRowMem; exact sep_rm_mc_pull.symm ▸ (haddr ▸ hs.2))⟩

private theorem wp_rm_ld_top {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr topPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 st : BwenL0C1StateStruct} {mmWs mc : List (BitVec 64)} {top : List (BitVec 8)}
    {Rest : Mem 64 → Prop} (idx : BitVec 64) {a : Arg Val i64} {k : Val i8 → Expr Val Cont rs}
    (hm : InfRowMem probPtr stPtr topPtr ps pb st0 st mmWs mc top Rest m)
    (ha : a.val = topPtr + idx) (hi : idx.toNat < top.length)
    (hk : wp Γ Q X (k (top[idx.toNat]'hi)) m) : wp Γ Q X (.load i8 a k) m := by
  unfold InfRowMem at hm
  exact ⟨_, (ha.trans (bv64_addr_idx1 topPtr idx)) ▸
    loadVal_array (t := i8) (by decide) hi (sep_rm_top_pull ▸ hm), hk⟩

private theorem wp_rm_st_top {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr topPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 st : BwenL0C1StateStruct} {mmWs mc : List (BitVec 64)} {top : List (BitVec 8)}
    {Rest : Mem 64 → Prop} (idx : BitVec 64) {v : Arg Val i8} {a : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : InfRowMem probPtr stPtr topPtr ps pb st0 st mmWs mc top Rest m)
    (ha : a.val = topPtr + idx) (hi : idx.toNat < top.length)
    (hk : ∀ m', InfRowMem probPtr stPtr topPtr ps pb st0 st mmWs mc
      (top.set idx.toNat v.val) Rest m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i8) v a cont) m := by
  unfold InfRowMem at hm
  have hs := store_array (t := i8) v.val (by decide) hi (sep_rm_top_pull ▸ hm)
  have haddr : a.val = topPtr + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
    ha.trans (bv64_addr_idx1 topPtr idx)
  exact ⟨haddr ▸ hs.1, hk _ (by unfold InfRowMem; exact sep_rm_top_pull.symm ▸ (haddr ▸ hs.2))⟩

/-! ## 3. Structural Sub-AST Slices (`c0_subexpr_slice!`) -/

private c0_subexpr_slice! infeasHeadSlice from l0c1_step_infeas_collapse_body at [] cut
  [kTag6 at [to_jnz 1, jnzF, to_jnz 1, jnzT],
   kTag7 at [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT],
   kTag8 at [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]]

private c0_subexpr_slice! infeasTag6L1Slice from l0c1_step_infeas_collapse_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzT] cut
  [kL2 at [to_loop 2]]

private c0_subexpr_slice! infeasTag6L2Slice from l0c1_step_infeas_collapse_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzT, to_loop 2] cut
  [kL3 at [to_loop 2]]

private c0_subexpr_slice! infeasTag6L3Slice from l0c1_step_infeas_collapse_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzT, to_loop 3] cut []

private c0_subexpr_slice! infeasTag7L1Slice from l0c1_step_infeas_collapse_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT] cut
  [kL2 at [to_loop 2]]

private c0_subexpr_slice! infeasTag7L2Slice from l0c1_step_infeas_collapse_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT, to_loop 2] cut
  [kL3 at [to_loop 2]]

private c0_subexpr_slice! infeasTag7L3Slice from l0c1_step_infeas_collapse_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT, to_loop 3] cut []

private c0_subexpr_slice! infeasTag8L1Slice from l0c1_step_infeas_collapse_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF] cut
  [kL2 at [to_loop 2]]

private c0_subexpr_slice! infeasTag8L2Slice from l0c1_step_infeas_collapse_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_loop 2] cut []

private theorem infeas_decomp (probPtr tag stPtr : BitVec 64) :
    l0c1_step_infeas_collapse_body Val Cont (probPtr, tag, stPtr, ()) =
      infeasHeadSlice probPtr tag stPtr
        (fun p K exactK minEff top mm =>
          infeasTag6L1Slice stPtr
            (infeasTag6L2Slice probPtr stPtr p minEff top fun k1 nUnd boxInf =>
              infeasTag6L3Slice stPtr K exactK mm k1 nUnd boxInf))
        (fun p K top mm =>
          infeasTag7L1Slice mm fun mpAct =>
            infeasTag7L2Slice stPtr p K top mpAct
              (infeasTag7L3Slice p top))
        (fun p K exactK top mm =>
          infeasTag8L1Slice stPtr p K exactK top mm
            (infeasTag8L2Slice p top)) :=
  rfl

private theorem wp_rm_err_ret {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {probPtr stPtr topPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 st : BwenL0C1StateStruct} {mmWs mc : List (BitVec 64)} {top : List (BitVec 8)}
    {Rest : Mem 64 → Prop}
    (hm : InfRowMem probPtr stPtr topPtr ps pb st0 st mmWs mc top Rest m)
    (hQ : ∀ m', InfRowMem probPtr stPtr topPtr ps pb st0
      { st with cert := { st.cert with err_code := 8#64 } } mmWs mc top Rest m' →
      Q (false, ()) m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var stPtr, .imm 32, ())⟩ fun p =>
      .store (t := i64) (.imm 8) (.var p.1) (.ret (.imm false, ()))) m := by
  fsteps_straight
  exact wp_rm_st_err hm rfl fun m' hm' => head_wp_ret rfl (hQ m' hm')

private theorem bv8_zext32_toNat (s : BitVec 8) : (BitVec.setWidth 32 s).toNat = s.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans s.isLt (by decide))]

private theorem bv8_sub3_zext64_toNat {s : BitVec 8} (h3 : 3 ≤ s.toNat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 s - 3#32)).toNat = s.toNat - 3 := by
  have h1 := bv8_zext32_toNat s
  have h2 : (BitVec.setWidth 32 s - 3#32).toNat = s.toNat - 3 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1]; exact h3)), h1]; rfl
  rw [BitVec.toNat_setWidth, h2, Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.sub_le _ 3) (Nat.lt_trans s.isLt (by decide)))]

private theorem bv8_ge3_of_uge3_true {s : BitVec 8}
    (h : BitVec.ule 3#32 (BitVec.setWidth 32 s) = true) : 3 ≤ s.toNat := by
  have hle : (3#32 : BitVec 32).toNat ≤ (BitVec.setWidth 32 s).toNat :=
    of_decide_eq_true (BitVec.ule_eq_decide ▸ h)
  rwa [bv8_zext32_toNat] at hle

private theorem bv8_lt3_of_uge3_false {s : BitVec 8}
    (h : BitVec.ule 3#32 (BitVec.setWidth 32 s) = false) : s.toNat < 3 := by
  have hnl : ¬((3#32 : BitVec 32).toNat ≤ (BitVec.setWidth 32 s).toNat) :=
    of_decide_eq_false (BitVec.ule_eq_decide ▸ h)
  rw [bv8_zext32_toNat] at hnl
  exact Nat.lt_of_not_ge hnl

private theorem bv64_eq_of_bne_false {a b : BitVec 64} (h : (a != b) = false) : a = b :=
  Classical.byContradiction fun hne => Bool.noConfusion ((bne_iff_ne.mpr hne).symm.trans h)

private theorem bv64_gt_of_ugt_true {a b : BitVec 64} (h : b.ult a = true) : b.toNat < a.toNat :=
  ult_true_lt h

private theorem bv64_lshr_eq_nat {x g : BitVec 64} (hg : g.toNat < 64) :
    x >>> (g.toNat % 64) = x >>> g.toNat := by
  rw [Nat.mod_eq_of_lt hg]

private theorem inf_mk_wf {n p M maxD : Nat} {sb0 : L0C1Bufs}
    {sa' : List (BitVec 8)} {mc' : List (BitVec 64)}
    (hsbWf : L0C1BufsWf n p M maxD sb0)
    (h1 : sa'.length = maxD * bwenAlign8 p) (h2 : mc'.length = l0c1TileB * 64) :
    L0C1BufsWf n p M maxD { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } :=
  ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
   h1, hsbWf.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1,
   hsbWf.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1,
   hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1, h2, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem inf_prob_split (probPtr : BitVec 64) (ps : BwenL0C1ProbStruct)
    (pb : L0C1ProbBufs) :
    L0C1ProbMem probPtr ps pb =
      (BwenL0C1ProbMem probPtr ps ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        infProbSh ps pb) := by
  have h1 : L0C1ProbMem probPtr ps pb =
      (BwenL0C1ProbMem probPtr ps ⋆
        (infProbSh ps pb ⋆ (array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs))) := by
    unfold L0C1ProbMem infProbSh Shield; simp only [sep_assoc]
  rw [h1, sep_comm (infProbSh ps pb)]; simp only [sep_assoc]

private def infSbShA (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) : Mem 64 → Prop :=
  array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
    array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
    array (t := i8) st0.pColNormOk sb0.colNormOkBs

private def infSbShB (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) : Mem 64 → Prop :=
  array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
    array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
    array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs

private def infSbShC (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) : Mem 64 → Prop :=
  array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs

private theorem sep_st6 {A SA MM B MC C : Mem 64 → Prop} :
    (A ⋆ SA ⋆ MM ⋆ B ⋆ MC ⋆ C) = (MM ⋆ MC ⋆ SA ⋆ A ⋆ B ⋆ C) := by
  simp only [sep_assoc]
  rw [sep_lc SA MM, sep_lc A MM, sep_lc B MC, sep_lc SA MC, sep_lc A MC, sep_lc A SA]

private theorem inf_state_split (stPtr : BitVec 64) (st0 st : BwenL0C1StateStruct)
    (sb0 : L0C1Bufs) (sa : List (BitVec 8)) (mc : List (BitVec 64)) (hPt : L0C1PtEq st st0) :
    L0C1StateMem stPtr st { sb0 with stackAssignBs := sa, tileMpCntWs := mc } =
      (BwenL0C1StateMem stPtr st ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array64 st0.pTileMpCnt mc ⋆ array (t := i8) st0.pStackAssign sa ⋆
        Shield (infSbShA st0 sb0 ⋆ infSbShB st0 sb0 ⋆ infSbShC st0 sb0)) := by
  have h1 : L0C1StateMem stPtr st { sb0 with stackAssignBs := sa, tileMpCntWs := mc } =
      (BwenL0C1StateMem stPtr st ⋆
        (infSbShA st0 sb0 ⋆ array (t := i8) st0.pStackAssign sa ⋆
          array64 st0.pStackMm sb0.stackMmWs ⋆ infSbShB st0 sb0 ⋆
          array64 st0.pTileMpCnt mc ⋆ infSbShC st0 sb0)) := by
    unfold L0C1StateMem infSbShA infSbShB infSbShC
    rw [hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1, hPt.2.2.2.2.1, hPt.2.2.2.2.2.1, hPt.2.2.2.2.2.2.1,
      hPt.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.1,
      hPt.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hPt.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hPt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [sep_assoc]
  rw [h1, sep_st6]; unfold Shield; simp only [sep_assoc]

private theorem inf_full_iff {probPtr stPtr : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 st : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {sa : List (BitVec 8)} {mc : List (BitVec 64)} {R : Mem 64 → Prop}
    (hPt : L0C1PtEq st st0) :
    (L0C1ProbMem probPtr ps pb ⋆
      L0C1StateMem stPtr st { sb0 with stackAssignBs := sa, tileMpCntWs := mc } ⋆ R) =
    InfRowMem probPtr stPtr st0.pStackAssign ps pb st0 st sb0.stackMmWs mc sa
      (infProbSh ps pb ⋆ Shield (infSbShA st0 sb0 ⋆ infSbShB st0 sb0 ⋆ infSbShC st0 sb0) ⋆ R) := by
  rw [inf_prob_split, inf_state_split stPtr st0 st sb0 sa mc hPt]
  unfold InfRowMem; simp only [sep_assoc]
  rw [sep_lc (infProbSh ps pb) (BwenL0C1StateMem stPtr st),
    sep_lc (array64 ps.pHi pb.hiWs) (BwenL0C1StateMem stPtr st),
    sep_lc (array64 ps.pLo pb.loWs) (BwenL0C1StateMem stPtr st),
    sep_lc (infProbSh ps pb) (array64 st0.pStackMm sb0.stackMmWs),
    sep_lc (infProbSh ps pb) (array64 st0.pTileMpCnt mc),
    sep_lc (infProbSh ps pb) (array (t := i8) st0.pStackAssign sa)]

private theorem inf_row_split_rm {probPtr stPtr : BitVec 64} {p : Nat}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {Rest0 : Mem 64 → Prop} {m : Mem 64}
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 p)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat)
    (hStrEq : st0.stride.toNat = bwenAlign8 p)
    (hProdLt : st0.maxDepth.toNat * bwenAlign8 p < 2 ^ 40)
    (hm : InfRowMem probPtr stPtr st0.pStackAssign ps pb st0 st0 sb0.stackMmWs sb0.tileMpCntWs
      sb0.stackAssignBs Rest0 m) :
    InfRowMem probPtr stPtr (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) ps pb st0 st0
      sb0.stackMmWs sb0.tileMpCntWs
      ((sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 p)).take (bwenAlign8 p))
      (infSaRest st0 sb0 p ⋆ Rest0) m := by
  have hSp := array_i8_row_split (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
    (sBV := st0.stride) hSaL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
  unfold InfRowMem at hm ⊢; rw [hSp, hspm1] at hm
  unfold infSaRest Shield; simp only [sep_assoc] at hm ⊢
  exact hm

private theorem inf_row_rejoin_rm {probPtr stPtr : BitVec 64} {p : Nat}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 st : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {top' : List (BitVec 8)} {mc' : List (BitVec 64)} {Rest0 : Mem 64 → Prop} {m : Mem 64}
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 p)
    (htopL : top'.length = bwenAlign8 p)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat)
    (hStrEq : st0.stride.toNat = bwenAlign8 p)
    (hProdLt : st0.maxDepth.toNat * bwenAlign8 p < 2 ^ 40)
    (hm : InfRowMem probPtr stPtr (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) ps pb st0 st
      sb0.stackMmWs mc' top' (infSaRest st0 sb0 p ⋆ Rest0) m) :
    InfRowMem probPtr stPtr st0.pStackAssign ps pb st0 st sb0.stackMmWs mc'
      (sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 p) ++ top' ++
        sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 p + bwenAlign8 p))
      Rest0 m := by
  have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
    (sBV := st0.stride) hSaL htopL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
  unfold InfRowMem infSaRest Shield at hm; rw [← hspm1] at hm
  unfold InfRowMem; rw [← hRej.2.2]; simp only [sep_assoc] at hm ⊢
  exact hm

/-! ## 4. Tag 6 (`OP_INFEAS`): Three Sliced Loop Phases -/

private theorem infeas_tag6_l1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr topPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {mmWs mc0 : List (BitVec 64)} {top : List (BitVec 8)}
    {Rest : Mem 64 → Prop} {kL2 : Expr Val Cont [.bool]} {m0 : Mem 64}
    (hMcL : mc0.length = l0c1TileB * 64)
    (hm0 : InfRowMem probPtr stPtr topPtr ps pb st0 st0 mmWs mc0 top Rest m0)
    (hkL2 : ∀ (mc1 : List (BitVec 64)) (m1 : Mem 64),
      mc1.length = l0c1TileB * 64 →
      (∀ g : Fin 64, (mc1.getD g.val 0#64).toNat = 0) →
      InfRowMem probPtr stPtr topPtr ps pb st0 st0 mmWs mc1 top Rest m1 →
      wp Γ Q X kL2 m1) :
    wp Γ Q X (infeasTag6L1Slice stPtr kL2) m0 := by
  unfold infeasTag6L1Slice
  refine wp_loop_inv (ts := [i64])
    (fun (gBV, ()) m1 =>
      ∃ mc1 : List (BitVec 64),
        InfRowMem probPtr stPtr topPtr ps pb st0 st0 mmWs mc1 top Rest m1 ∧
        mc1.length = l0c1TileB * 64 ∧ gBV.toNat ≤ 64 ∧
        ∀ g : Fin 64, g.val < gBV.toNat → (mc1.getD g.val 0#64).toNat = 0)
    (fun (gBV, ()) _ => 64 - gBV.toNat)
    (fun J1 hJ1 => by
      fsteps_straight
      exact hJ1 (0#64, ()) m0 ⟨mc0, hm0, hMcL, Nat.zero_le _,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun J1 (gBV, ()) m1 ⟨mc1, hm1, hmc1L, hgLe1, hzero1⟩ ih1 => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hgUlt => ?_) (fun hgNot => ?_)
  · have hgLt : gBV.toNat < 64 := ult_true_lt hgUlt
    have hg1 := bv64_add1 gBV (Nat.lt_trans (Nat.add_lt_add_right hgLt 1) (by decide))
    have hgMc : gBV.toNat < mc1.length := by
      rw [hmc1L]; exact Nat.lt_trans hgLt (by decide)
    fsteps_straight
    refine wp_rm_ld_st_i64 20 st0.pTileMpCnt hm1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_rm_st_mc gBV hm1 rfl hgMc fun m2 hm2 => ?_
    fsteps_straight
    refine ih1 (gBV + 1#64, ()) m2 (by dsimp only; rw [hg1]; exact n_sub_lt hgLt) ?_
    refine ⟨mc1.set gBV.toNat 0#64, hm2, by rw [List.length_set, hmc1L], hg1 ▸ hgLt, fun g hg => ?_⟩
    rw [hg1] at hg; rw [list_set_getD_eq _ _ _ _ _ hgMc]
    by_cases hgg : g.val = gBV.toNat
    · simp [hgg]
    · simp [hgg]; exact hzero1 g (n_lt_succ_ne hg hgg)
  · have hgDone : 64 ≤ gBV.toNat := Nat.le_of_not_lt (ult_false_not_lt hgNot)
    exact hkL2 mc1 m1 hmc1L (fun g => hzero1 g (Nat.lt_of_lt_of_le g.isLt hgDone)) hm1

private theorem infeas_tag6_l2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr topPtr : BitVec 64} {minEffB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {compId : Fin P.p → Nat}
    {st0 : BwenL0C1StateStruct} {mmWs mc1 : List (BitVec 64)} {top : List (BitVec 8)}
    {ndTop : L0C1Node P.p} {Rest : Mem 64 → Prop}
    {kL3 : Val i64 → Val i64 → Val .bool → Expr Val Cont [.bool]} {m1 : Mem 64}
    (hVal : ValidatedL0C1Prob ps pb P) (hpM : P.p ≤ l0c1MaxP)
    (hMinEffEq : minEffB = l0c1HasMinEff st0.flags)
    (hMinEff : l0c1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (htopL : top.length = bwenAlign8 P.p)
    (hTopEq : ∀ k : Fin P.p, top.getD k.val 0#8 = ndTop.raw k)
    (hmc1L : mc1.length = l0c1TileB * 64)
    (hzeroAll : ∀ g : Fin 64, (mc1.getD g.val 0#64).toNat = 0)
    (hm1 : InfRowMem probPtr stPtr topPtr ps pb st0 st0 mmWs mc1 top Rest m1)
    (hkL3 : ∀ (k1 nUnd : BitVec 64) (boxInf : Bool) (mc2 : List (BitVec 64)) (m2 : Mem 64),
      mc2.length = l0c1TileB * 64 →
      k1.toNat = finCount (fun k : Fin P.p => ndTop.raw k == 2#8) →
      nUnd.toNat = finCount (fun k : Fin P.p =>
        ndTop.raw k == 0#8 || decide (3 ≤ (ndTop.raw k).toNat)) →
      (∀ g : Fin 64, (mc2.getD g.val 0#64).toNat =
        finCount (fun k : Fin P.p => ndTop.raw k == BitVec.ofNat 8 (3 + g.val))) →
      (boxInf = true → ∀ β : RVec P.p,
        L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
        ¬ L0C1NodeConsistent ndTop β) →
      InfRowMem probPtr stPtr topPtr ps pb st0 st0 mmWs mc2 top Rest m2 →
      wp Γ Q X (kL3 k1 nUnd boxInf) m2) :
    wp Γ Q X (infeasTag6L2Slice probPtr stPtr ps.p minEffB topPtr kL3) m1 := by
  unfold infeasTag6L2Slice
  have hPp := hVal.hp; have hloL := hVal.hloL; have hhiL := hVal.hhiL
  have hStrGe : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
  have h0BV : (0#64 : BitVec 64).toNat = 0 := rfl
  have h0n : (0#8 : BitVec 8).toNat = 0 := rfl
  have h1n : (1#8 : BitVec 8).toNat = 1 := rfl
  have h2n : (2#8 : BitVec 8).toNat = 2 := rfl
  refine wp_loop_inv (ts := [i64, i64, .bool, i64])
    (fun (k1, nUnd, boxInf, jBV, ()) m2 =>
      ∃ mc2 : List (BitVec 64),
        InfRowMem probPtr stPtr topPtr ps pb st0 st0 mmWs mc2 top Rest m2 ∧
        mc2.length = l0c1TileB * 64 ∧ jBV.toNat ≤ P.p ∧
        k1.toNat = finCount (fun k : Fin P.p =>
          decide (k.val < jBV.toNat) && (ndTop.raw k == 2#8)) ∧
        nUnd.toNat = finCount (fun k : Fin P.p => decide (k.val < jBV.toNat) &&
          (ndTop.raw k == 0#8 || decide (3 ≤ (ndTop.raw k).toNat))) ∧
        (∀ g : Fin 64, (mc2.getD g.val 0#64).toNat =
          finCount (fun k : Fin P.p => decide (k.val < jBV.toNat) &&
            (ndTop.raw k == BitVec.ofNat 8 (3 + g.val)))) ∧
        (boxInf = true → ∀ β : RVec P.p,
          L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
          ¬ L0C1NodeConsistent ndTop β))
    (fun (_, _, _, jBV, ()) _ => P.p - jBV.toNat)
    (fun J2 hJ2 => by
      fsteps_straight
      exact hJ2 (0#64, 0#64, false, 0#64, ()) m1 ⟨mc1, hm1, hmc1L, Nat.zero_le _,
        by rw [h0BV, finCount_lt_zero], by rw [h0BV, finCount_lt_zero],
        fun g => by rw [hzeroAll g, h0BV, finCount_lt_zero], fun h => nomatch h⟩)
    (fun J2 (k1, nUnd, boxInf, jBV, ()) m2
      ⟨mc2, hm2, hmc2L, hjLe2, hk1Eq, hnuEq, hmcEq, hboxOk⟩ ih2 => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hjUlt => ?_) (fun hjNot => ?_)
  · have hjLt : jBV.toNat < P.p := hPp ▸ ult_true_lt hjUlt
    have hj1 := bv64_add1 jBV
      (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hpM (by decide)))
    let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
    have hjTop : jBV.toNat < top.length := htopL ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq]; exact finCount_le_card _
    have hnuB : nUnd.toNat ≤ P.p := by rw [hnuEq]; exact finCount_le_card _
    have hk1Inc : (k1 + 1#64).toNat = k1.toNat + 1 :=
      bv64_add1 k1 (Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.le_trans hk1B hpM) 1) (by decide))
    have hnuInc : (nUnd + 1#64).toNat = nUnd.toNat + 1 :=
      bv64_add1 nUnd (Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.le_trans hnuB hpM) 1) (by decide))
    fsteps_straight
    refine wp_rm_ld_top jBV hm2 rfl hjTop ?_
    let s := top[jBV.toNat]'hjTop
    have hsRaw : s = ndTop.raw jF := by
      dsimp only [s]; rw [getElem_eq_getD top 0#8 hjTop rfl]; exact hTopEq jF
    fsteps_straight
    refine wp_group_t (ts := [i64, i64, .bool]) fun Jstep hJstep => ?_
    have hNext : ∀ (k1' nUnd' : BitVec 64) (box' : Bool) (mc' : List (BitVec 64)) (m' : Mem 64),
        InfRowMem probPtr stPtr topPtr ps pb st0 st0 mmWs mc' top Rest m' →
        mc'.length = l0c1TileB * 64 →
        k1'.toNat = finCount (fun k : Fin P.p =>
          decide (k.val < jBV.toNat + 1) && (ndTop.raw k == 2#8)) →
        nUnd'.toNat = finCount (fun k : Fin P.p => decide (k.val < jBV.toNat + 1) &&
          (ndTop.raw k == 0#8 || decide (3 ≤ (ndTop.raw k).toNat))) →
        (∀ g : Fin 64, (mc'.getD g.val 0#64).toNat =
          finCount (fun k : Fin P.p => decide (k.val < jBV.toNat + 1) &&
            (ndTop.raw k == BitVec.ofNat 8 (3 + g.val)))) →
        (box' = true → ∀ β : RVec P.p,
          L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
          ¬ L0C1NodeConsistent ndTop β) →
        Jstep (k1', nUnd', box', ()) m' := fun k1' nUnd' box' mc' m' hm' hml hk' hn' hmc' hb' =>
      hJstep (k1', nUnd', box', ()) m' (by
        fsteps_straight
        exact ih2 (k1', nUnd', box', jBV + 1#64, ()) m'
          (by dsimp only; rw [hj1]; exact n_sub_lt hjLt)
          ⟨mc', hm', hml, hj1 ▸ hjLt, hj1.symm ▸ hk', hj1.symm ▸ hn',
            fun g => hj1.symm ▸ hmc' g, hb'⟩)
    clear hJstep
    fsteps_straight
    refine wp_jnz_split (fun hs2B => ?_) (fun hsNe2B => ?_)
    · have hs2 : ndTop.raw jF = 2#8 := by
        rw [← hsRaw]; exact bv8_eq_of_setWidth32_eq (b := 2#8) (beq_iff_eq.mp hs2B)
      have hk1' : (k1 + 1#64).toNat = finCount (fun k : Fin P.p =>
          decide (k.val < jBV.toNat + 1) && (ndTop.raw k == 2#8)) := by
        rw [hk1Inc, finCount_lt_step_eq hjLt, hk1Eq]; simp [jF, hs2]
      have hnu' : nUnd.toNat = finCount (fun k : Fin P.p => decide (k.val < jBV.toNat + 1) &&
          (ndTop.raw k == 0#8 || decide (3 ≤ (ndTop.raw k).toNat))) := by
        rw [finCount_lt_step_eq hjLt, hnuEq]; simp [jF, hs2, h2n]
      have hmc' : ∀ g : Fin 64, (mc2.getD g.val 0#64).toNat =
          finCount (fun k : Fin P.p => decide (k.val < jBV.toNat + 1) &&
            (ndTop.raw k == BitVec.ofNat 8 (3 + g.val))) := fun g => by
        rw [finCount_lt_step_eq hjLt, hmcEq g]; simp [jF, hs2, (bv8_3_add_ne g).2.2.symm]
      fsteps_straight
      refine wp_group_t (ts := [.bool]) fun Jbox hJbox => ?_
      have hDoBox : ∀ (box' : Bool),
          (box' = true → ∀ β : RVec P.p,
            L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
            ¬ L0C1NodeConsistent ndTop β) →
          Jbox (box', ()) m2 := fun box' hb' =>
        hJbox (box', ()) m2 (by
          fsteps_straight
          exact hNext (k1 + 1#64) nUnd box' mc2 m2 hm2 hmc2L hk1' hnu' hmc' hb')
      clear hJbox
      have hjLo : jBV.toNat < pb.loWs.length := hloL ▸ hjLt
      have hjHi : jBV.toNat < pb.hiWs.length := hhiL ▸ hjLt
      have hloE := getElem_eq_getD pb.loWs 0#64 hjLo rfl
      have hhiE := getElem_eq_getD pb.hiWs 0#64 hjHi rfl
      fsteps_straight
      refine wp_jnz_split (fun hmfB => ?_) (fun _ => ?_)
      · fsteps_straight
        refine wp_group_t (ts := [.bool]) fun Jm hJm => ?_
        have hDoM : ∀ (box' : Bool),
            (box' = true → ∀ β : RVec P.p,
              L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
              ¬ L0C1NodeConsistent ndTop β) →
            Jm (box', ()) m2 := fun box' hb' =>
          hJm (box', ()) m2 (by fsteps_straight; exact hDoBox box' hb')
        clear hJm
        fsteps_straight
        refine wp_rm_ld_prob 8 ps.pLo hm2 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_rm_ld_lo jBV hm2 rfl hjLo ?_
        fsteps_straight
        refine wp_rm_ld_st_f64 35 st0.deltaMin hm2 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_jnz_split (fun hgt => ?_) (fun _ => by fsteps_straight; exact hDoM boxInf hboxOk)
        fsteps_straight
        refine wp_rm_ld_prob 9 ps.pHi hm2 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_rm_ld_hi jBV hm2 rfl hjHi ?_
        fsteps_straight
        refine wp_rm_ld_st_f64 35 st0.deltaMin hm2 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_jnz_split (fun hlt => ?_) (fun _ => by fsteps_straight; exact hDoM boxInf hboxOk)
        fsteps_straight
        exact hDoM true fun _ β hβ hcons => by
          have hmf : l0c1HasMinEff st0.flags = true := hMinEffEq ▸ hmfB
          exact box_infeas_minEff (hVal.hloDec jF) (hVal.hhiDec jF) (hMinEff hmf).1
            (hloE ▸ hgt) (hhiE ▸ hlt) (β jF) (hβ.1 jF).1 (hβ.1 jF).2
            ((hβ.2.2.1 hmf jF).resolve_left (hcons.2.1 jF hs2))
      · fsteps_straight
        refine wp_group_t (ts := [.bool]) fun Jz hJz => ?_
        have hDoZ : ∀ (box' : Bool),
            (box' = true → ∀ β : RVec P.p,
              L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
              ¬ L0C1NodeConsistent ndTop β) →
            Jz (box', ()) m2 := fun box' hb' =>
          hJz (box', ()) m2 (by fsteps_straight; exact hDoBox box' hb')
        clear hJz
        fsteps_straight
        refine wp_rm_ld_prob 8 ps.pLo hm2 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_rm_ld_lo jBV hm2 rfl hjLo ?_
        fsteps_straight
        refine wp_jnz_split (fun heqL => ?_) (fun _ => by fsteps_straight; exact hDoZ boxInf hboxOk)
        fsteps_straight
        refine wp_rm_ld_prob 9 ps.pHi hm2 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_rm_ld_hi jBV hm2 rfl hjHi ?_
        fsteps_straight
        refine wp_jnz_split (fun heqH => ?_) (fun _ => by fsteps_straight; exact hDoZ boxInf hboxOk)
        fsteps_straight
        exact hDoZ true fun _ β hβ hcons =>
          (hcons.2.1 jF hs2) (box_infeas_zero (hVal.hloDec jF) (hVal.hhiDec jF)
            (hloE ▸ heqL) (hhiE ▸ heqH) (β jF) (hβ.1 jF).1 (hβ.1 jF).2)
    · have hne2 : ndTop.raw jF ≠ 2#8 := by
        rw [← hsRaw]; exact bv8_ne_of_setWidth32_ne (b := 2#8) (beq_eq_false_iff_ne.mp hsNe2B)
      have hk1' : k1.toNat = finCount (fun k : Fin P.p =>
          decide (k.val < jBV.toNat + 1) && (ndTop.raw k == 2#8)) := by
        rw [finCount_lt_step_eq hjLt, hk1Eq]; simp [jF, hne2]
      fsteps_straight
      refine wp_group_t (ts := [i64]) fun Jelse hJelse => ?_
      have hDoElse : ∀ (nUnd' : BitVec 64) (mc' : List (BitVec 64)) (m' : Mem 64),
          InfRowMem probPtr stPtr topPtr ps pb st0 st0 mmWs mc' top Rest m' →
          mc'.length = l0c1TileB * 64 →
          nUnd'.toNat = finCount (fun k : Fin P.p => decide (k.val < jBV.toNat + 1) &&
            (ndTop.raw k == 0#8 || decide (3 ≤ (ndTop.raw k).toNat))) →
          (∀ g : Fin 64, (mc'.getD g.val 0#64).toNat =
            finCount (fun k : Fin P.p => decide (k.val < jBV.toNat + 1) &&
              (ndTop.raw k == BitVec.ofNat 8 (3 + g.val)))) →
          Jelse (nUnd', ()) m' := fun nUnd' mc' m' hm' hml hn' hmc' =>
        hJelse (nUnd', ()) m' (by
          fsteps_straight; exact hNext k1 nUnd' boxInf mc' m' hm' hml hk1' hn' hmc' hboxOk)
      clear hJelse
      fsteps_straight
      refine wp_jnz_split (fun hs0B => ?_) (fun hsNe0B => ?_)
      · have hs0 : ndTop.raw jF = 0#8 := by
          rw [← hsRaw]; exact bv8_eq_of_setWidth32_eq (b := 0#8) (beq_iff_eq.mp hs0B)
        fsteps_straight
        exact hDoElse (nUnd + 1#64) mc2 m2 hm2 hmc2L
          (by rw [hnuInc, finCount_lt_step_eq hjLt, hnuEq]; simp [jF, hs0, h0n])
          (fun g => by rw [finCount_lt_step_eq hjLt, hmcEq g]; simp [jF, hs0,
            (bv8_3_add_ne g).1.symm])
      · have hne0 : ndTop.raw jF ≠ 0#8 := by
          rw [← hsRaw]; exact bv8_ne_of_setWidth32_ne (b := 0#8) (beq_eq_false_iff_ne.mp hsNe0B)
        fsteps_straight
        refine wp_group_t (ts := [i64]) fun Jmp hJmp => ?_
        have hDoMp : ∀ (nUnd' : BitVec 64) (mc' : List (BitVec 64)) (m' : Mem 64),
            InfRowMem probPtr stPtr topPtr ps pb st0 st0 mmWs mc' top Rest m' →
            mc'.length = l0c1TileB * 64 →
            nUnd'.toNat = finCount (fun k : Fin P.p => decide (k.val < jBV.toNat + 1) &&
              (ndTop.raw k == 0#8 || decide (3 ≤ (ndTop.raw k).toNat))) →
            (∀ g : Fin 64, (mc'.getD g.val 0#64).toNat =
              finCount (fun k : Fin P.p => decide (k.val < jBV.toNat + 1) &&
                (ndTop.raw k == BitVec.ofNat 8 (3 + g.val)))) →
            Jmp (nUnd', ()) m' := fun nUnd' mc' m' hm' hml hn' hmc' =>
          hJmp (nUnd', ()) m' (by fsteps_straight; exact hDoElse nUnd' mc' m' hm' hml hn' hmc')
        clear hJmp
        fsteps_straight
        refine wp_jnz_split (fun hge3B => ?_) (fun hlt3B => ?_)
        · have hsGe3 : 3 ≤ (ndTop.raw jF).toNat := by
            rw [← hsRaw]; exact bv8_ge3_of_uge3_true hge3B
          have hnu' : (nUnd + 1#64).toNat = finCount (fun k : Fin P.p =>
              decide (k.val < jBV.toNat + 1) &&
                (ndTop.raw k == 0#8 || decide (3 ≤ (ndTop.raw k).toNat))) := by
            rw [hnuInc, finCount_lt_step_eq hjLt, hnuEq]; simp [jF, hsGe3]
          let mgBV : BitVec 64 := BitVec.setWidth 64 (BitVec.setWidth 32 s - 3#32)
          have hmgEq : mgBV.toNat = (ndTop.raw jF).toNat - 3 := by
            rw [← hsRaw]; exact bv8_sub3_zext64_toNat (hsRaw ▸ hsGe3)
          fsteps_straight
          refine wp_group_unit fun Jc hJc => ?_
          have hDoC : ∀ (mc' : List (BitVec 64)) (m' : Mem 64),
              InfRowMem probPtr stPtr topPtr ps pb st0 st0 mmWs mc' top Rest m' →
              mc'.length = l0c1TileB * 64 →
              (∀ g : Fin 64, (mc'.getD g.val 0#64).toNat =
                finCount (fun k : Fin P.p => decide (k.val < jBV.toNat + 1) &&
                  (ndTop.raw k == BitVec.ofNat 8 (3 + g.val)))) →
              Jc () m' := fun mc' m' hm' hml hmc' =>
            hJc m' (by fsteps_straight; exact hDoMp (nUnd + 1#64) mc' m' hm' hml hnu' hmc')
          clear hJc
          fsteps_straight
          refine wp_jnz_split (fun hmgUlt => ?_) (fun hmgNot => ?_)
          · have hmgLt : (ndTop.raw jF).toNat - 3 < 64 := hmgEq ▸ ult_true_lt hmgUlt
            let mgF : Fin 64 := ⟨(ndTop.raw jF).toNat - 3, hmgLt⟩
            have hsEqG : ndTop.raw jF = BitVec.ofNat 8 (3 + mgF.val) := bv8_eq_3_add hsGe3
            have hIdxMc : mgBV.toNat < mc2.length := by
              rw [hmc2L, hmgEq]; exact Nat.lt_trans hmgLt (by decide)
            have hmcInc : ((mc2.getD mgF.val 0#64) + 1#64).toNat =
                (mc2.getD mgF.val 0#64).toNat + 1 := by
              have hb : (mc2.getD mgF.val 0#64).toNat ≤ P.p := by
                rw [hmcEq mgF]; exact finCount_le_card _
              exact bv64_add1 _
                (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hb hpM) 1) (by decide))
            fsteps_straight
            refine wp_rm_ld_st_i64 20 st0.pTileMpCnt hm2 rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_rm_ld_st_i64 20 st0.pTileMpCnt hm2 rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_rm_ld_mc mgBV hm2 rfl hIdxMc ?_
            fsteps_straight
            refine wp_rm_st_mc mgBV hm2 rfl hIdxMc fun m3 hm3 => ?_
            fsteps_straight
            refine hDoC (mc2.set mgBV.toNat ((mc2[mgBV.toNat]'hIdxMc) + 1#64)) m3
              hm3 (by rw [List.length_set, hmc2L]) fun g => ?_
            rw [finCount_lt_step_eq hjLt, ← hmcEq g, list_set_getD_eq _ _ _ _ _ hIdxMc]
            by_cases hgg : g = mgF
            · subst hgg
              rw [ite_eq_left hmgEq.symm, getElem_eq_getD mc2 0#64 hIdxMc rfl, hmgEq, hmcInc]
              simp [jF, hsEqG]
            · have hneV : g.val ≠ mgBV.toNat := fun h => hgg (Fin.ext (h.trans hmgEq))
              have hneT : ndTop.raw jF ≠ BitVec.ofNat 8 (3 + g.val) := fun heq =>
                hgg (bv8_3_add_inj (hsEqG.symm.trans heq)).symm
              rw [ite_eq_right hneV]; simp [jF, hneT]
          · have hmgGe : 64 ≤ (ndTop.raw jF).toNat - 3 :=
              Nat.le_of_not_lt (hmgEq ▸ ult_false_not_lt hmgNot)
            have hneG : ∀ g : Fin 64, ndTop.raw jF ≠ BitVec.ofNat 8 (3 + g.val) := fun g h => by
              have h1 := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at h1
              rw [Nat.mod_eq_of_lt
                (Nat.lt_of_lt_of_le (Nat.add_lt_add_left g.isLt 3) (by decide))] at h1
              rw [h1, Nat.add_sub_cancel_left] at hmgGe
              exact Nat.not_lt_of_ge hmgGe g.isLt
            fsteps_straight
            exact hDoC mc2 m2 hm2 hmc2L fun g => by
              rw [finCount_lt_step_eq hjLt, hmcEq g]; simp [jF, hneG g]
        · have hs1 : ndTop.raw jF = 1#8 :=
            bv8_eq1_of_lt3 (hsRaw ▸ bv8_lt3_of_uge3_false hlt3B) hne0 hne2
          fsteps_straight
          exact hDoMp nUnd mc2 m2 hm2 hmc2L
            (by rw [finCount_lt_step_eq hjLt, hnuEq]; simp [jF, hs1, h1n])
            (fun g => by rw [finCount_lt_step_eq hjLt, hmcEq g]; simp [jF, hs1,
              (bv8_3_add_ne g).2.1.symm])
  · have hjEq : jBV.toNat = P.p :=
      Nat.le_antisymm hjLe2 (Nat.le_of_not_lt (hPp ▸ ult_false_not_lt hjNot))
    rw [hjEq, finCount_lt_full] at hk1Eq hnuEq
    have hmcFull : ∀ g : Fin 64, (mc2.getD g.val 0#64).toNat =
        finCount (fun k : Fin P.p => ndTop.raw k == BitVec.ofNat 8 (3 + g.val)) := fun g => by
      have h := hmcEq g; rwa [hjEq, finCount_lt_full] at h
    exact hkL3 k1 nUnd boxInf mc2 m2 hmc2L hk1Eq hnuEq hmcFull hboxOk hm2

private theorem infeas_tag6_l3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr topPtr k1 nUnd : BitVec 64} {exactKB boxInf : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {compId : Fin P.p → Nat}
    {st0 : BwenL0C1StateStruct} {mmWs mc2 : List (BitVec 64)} {top : List (BitVec 8)}
    {ndTop : L0C1Node P.p} {Rest : Mem 64 → Prop} {m2 : Mem 64}
    (hpM : P.p ≤ l0c1MaxP) (hExactEq : exactKB = l0c1HasExactK st0.flags)
    (hmc2L : mc2.length = l0c1TileB * 64)
    (hk1Eq : k1.toNat = finCount (fun k : Fin P.p => ndTop.raw k == 2#8))
    (hnuEq : nUnd.toNat = finCount (fun k : Fin P.p =>
      ndTop.raw k == 0#8 || decide (3 ≤ (ndTop.raw k).toNat)))
    (hmcAll : ∀ g : Fin 64, (mc2.getD g.val 0#64).toNat =
      finCount (fun k : Fin P.p => ndTop.raw k == BitVec.ofNat 8 (3 + g.val)))
    (hboxOk : boxInf = true → ∀ β : RVec P.p,
      L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
      ¬ L0C1NodeConsistent ndTop β)
    (hm2 : InfRowMem probPtr stPtr topPtr ps pb st0 st0 mmWs mc2 top Rest m2)
    (hErr : ∀ m', InfRowMem probPtr stPtr topPtr ps pb st0
      { st0 with cert := { st0.cert with err_code := 8#64 } } mmWs mc2 top Rest m' →
      Q (false, ()) m')
    (hPop : ∀ m', InfRowMem probPtr stPtr topPtr ps pb st0
      { st0 with sp := st0.sp - 1#64 } mmWs mc2 top Rest m' →
      (∀ β : RVec P.p,
        L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
        ¬ L0C1NodeConsistent ndTop β) →
      Q (true, ()) m') :
    wp Γ Q X (infeasTag6L3Slice stPtr st0.cardK exactKB ndTop.mm k1 nUnd boxInf) m2 := by
  unfold infeasTag6L3Slice
  have h0BV : (0#64 : BitVec 64).toNat = 0 := rfl
  refine wp_loop_inv_same (ts := [i64, i64, .bool])
    (fun (gBV, mpAct, empMp, ()) =>
      gBV.toNat ≤ 64 ∧
      mpAct.toNat = finCount (fun g : Fin 64 =>
        decide (g.val < gBV.toNat) && bit64Test ndTop.mm g.val) ∧
      (empMp = true → ∀ β : RVec P.p,
        L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
        ¬ L0C1NodeConsistent ndTop β))
    (fun (gBV, _, _, ()) => 64 - gBV.toNat)
    (fun J3 hJ3 => by
      fsteps_straight
      exact hJ3 (0#64, 0#64, false, ()) ⟨Nat.zero_le _, by rw [h0BV, finCount_lt_zero],
        fun h => nomatch h⟩)
    (fun J3 (gBV, mpAct, empMp, ()) ⟨hgLe, hmpEq, hempOk⟩ ih3 => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hgUlt => ?_) (fun hgNot => ?_)
  · have hgLt : gBV.toNat < 64 := ult_true_lt hgUlt
    have hg1 := bv64_add1 gBV (Nat.lt_trans (Nat.add_lt_add_right hgLt 1) (by decide))
    let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
    have hmpB : mpAct.toNat ≤ 64 := by rw [hmpEq]; exact finCount_le_card _
    have hmp1 : (mpAct + 1#64).toNat = mpAct.toNat + 1 :=
      bv64_add1 mpAct (Nat.lt_of_le_of_lt (Nat.add_le_add_right hmpB 1) (by decide))
    have hgMc : gBV.toNat < mc2.length := by rw [hmc2L]; exact Nat.lt_trans hgLt (by decide)
    fsteps_straight
    refine wp_group_t (ts := [i64, .bool]) fun Jstep hJstep => ?_
    have hNext : ∀ (mp' : BitVec 64) (emp' : Bool),
        mp'.toNat = finCount (fun g : Fin 64 =>
          decide (g.val < gBV.toNat + 1) && bit64Test ndTop.mm g.val) →
        (emp' = true → ∀ β : RVec P.p,
          L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
          ¬ L0C1NodeConsistent ndTop β) →
        Jstep (mp', emp', ()) m2 := fun mp' emp' hmp' hemp' =>
      hJstep (mp', emp', ()) m2 (by
        fsteps_straight
        exact ih3 (gBV + 1#64, mp', emp', ()) (by dsimp only; rw [hg1]; exact n_sub_lt hgLt)
          ⟨hg1 ▸ hgLt, hg1.symm ▸ hmp', hemp'⟩)
    clear hJstep
    fsteps_straight
    refine wp_jnz_split (fun hbtB => ?_) (fun hbtF0 => ?_)
    · have hne0 : ((ndTop.mm >>> gBV.toNat) &&& 1#64) ≠ 0#64 := by
        have h := bne_iff_ne.mp hbtB; rwa [bv64_lshr_eq_nat hgLt] at h
      have hbt : bit64Test ndTop.mm gBV.toNat = true :=
        (bit64Test_eq_true _ _).mpr (bit_test_ne_zero_iff.mp hne0)
      have hmp' : (mpAct + 1#64).toNat = finCount (fun g : Fin 64 =>
          decide (g.val < gBV.toNat + 1) && bit64Test ndTop.mm g.val) := by
        rw [hmp1, finCount_fin64_step hgLt, hmpEq]; simp [hbt]
      fsteps_straight
      refine wp_group_t (ts := [.bool]) fun Jemp hJemp => ?_
      have hDoEmp : ∀ (emp' : Bool),
          (emp' = true → ∀ β : RVec P.p,
            L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
            ¬ L0C1NodeConsistent ndTop β) →
          Jemp (emp', ()) m2 := fun emp' hemp' =>
        hJemp (emp', ()) m2 (by fsteps_straight; exact hNext (mpAct + 1#64) emp' hmp' hemp')
      clear hJemp
      fsteps_straight
      refine wp_rm_ld_st_i64 20 st0.pTileMpCnt hm2 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_rm_ld_mc gBV hm2 rfl hgMc ?_
      fsteps_straight
      refine wp_jnz_split (fun hmc0B => ?_) (fun _ => by fsteps_straight; exact hDoEmp empMp hempOk)
      fsteps_straight
      exact hDoEmp true fun _ β _ hcons => by
        obtain ⟨j0, hj0r, _⟩ := hcons.2.2 gF ((bit64Test_eq_true _ _).mp hbt)
        have hmc0 : (mc2.getD gF.val 0#64).toNat = 0 := by
          rw [← getElem_eq_getD mc2 0#64 hgMc rfl, beq_iff_eq.mp hmc0B]; rfl
        have hc0 := hmcAll gF; rw [hmc0] at hc0
        have hrat : (0 : Rat) = finSum (fun k : Fin P.p =>
            if (ndTop.raw k == BitVec.ofNat 8 (3 + gF.val)) = true then (1 : Rat) else 0) := by
          rw [← finCount_cast_rat, ← hc0]; rfl
        have hge1 : finSum (fun k : Fin P.p => if k = j0 then (1 : Rat) else 0) ≤
            finSum (fun k : Fin P.p =>
              if (ndTop.raw k == BitVec.ofNat 8 (3 + gF.val)) = true then (1 : Rat) else 0) :=
          finSum_le fun k => by
            by_cases hkj : k = j0
            · subst hkj; simp [hj0r]
            · rw [ite_eq_right hkj]; exact rat_ite01_nn _
        rw [finSum_ite_eq, ← hrat] at hge1
        exact absurd hge1 (by decide)
    · have hbtF : bit64Test ndTop.mm gBV.toNat = false :=
        Bool.eq_false_iff.mpr fun h => by
          rw [bit64Test_eq_true] at h
          have h0 : ((ndTop.mm >>> gBV.toNat) &&& 1#64) = 0#64 := by
            have := bv64_eq_of_bne_false hbtF0; rwa [bv64_lshr_eq_nat hgLt] at this
          rw [h0] at h; cases h
      fsteps_straight
      exact hNext mpAct empMp (by rw [finCount_fin64_step hgLt, hmpEq]; simp [hbtF]) hempOk
  · have hgEq : gBV.toNat = 64 := Nat.le_antisymm hgLe (Nat.le_of_not_lt (ult_false_not_lt hgNot))
    rw [hgEq, finCount_lt_full] at hmpEq
    have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq]; exact finCount_le_card _
    have hnuB : nUnd.toNat ≤ P.p := by rw [hnuEq]; exact finCount_le_card _
    have hmpB : mpAct.toNat ≤ 64 := by rw [hmpEq]; exact finCount_le_card _
    have hAddMp : (k1 + mpAct).toNat = k1.toNat + mpAct.toNat := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.add_le_add (Nat.le_trans hk1B hpM) hmpB) (by decide))
    have hAddNu : (k1 + nUnd).toNat = k1.toNat + nUnd.toNat := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.add_le_add (Nat.le_trans hk1B hpM) (Nat.le_trans hnuB hpM)) (by decide))
    refine wp_group_unit fun Jpop hJpop => ?_
    have hDoPop : (∀ β : RVec P.p,
        L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
        ¬ L0C1NodeConsistent ndTop β) → Jpop () m2 := fun hNo =>
      hJpop m2 (by
        fsteps_straight
        refine wp_rm_ld_st_i64 31 st0.sp hm2 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_rm_st_sp hm2 rfl fun m3 hm3 => head_wp_ret rfl (hPop m3 hm3 hNo))
    clear hJpop
    fsteps_straight
    refine wp_jnz_split (fun hboxT => by fsteps_straight; exact hDoPop (hboxOk hboxT)) (fun _ => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hempT => by fsteps_straight; exact hDoPop (hempOk hempT)) (fun _ => ?_)
    fsteps_straight
    refine wp_jnz_split (fun hgtB => ?_) (fun _ => ?_)
    · fsteps_straight
      exact hDoPop fun β hβ hcons => by
        have hgt : st0.cardK.toNat < k1.toNat + mpAct.toNat := hAddMp ▸ bv64_gt_of_ugt_true hgtB
        have hge := supportCount_ge_k1_add_mp hcons
        have hcard := hβ.2.1; unfold l0c1CardMode at hcard
        rw [hk1Eq, hmpEq] at hgt
        by_cases hx : l0c1HasExactK st0.flags = true
        · simp only [hx, ↓reduceIte, CardFeas] at hcard
          exact Nat.not_lt_of_ge (hcard ▸ hge) hgt
        · simp only [Bool.eq_false_iff.mpr hx, Bool.false_eq_true, ↓reduceIte, CardFeas] at hcard
          exact Nat.not_lt_of_ge (Nat.le_trans hge hcard) hgt
    · refine wp_group_unit fun Jerr hJerr => ?_
      have hDoErr : Jerr () m2 := hJerr m2 (wp_rm_err_ret hm2 hErr)
      clear hJerr
      fsteps_straight
      refine wp_jnz_split (fun hexT => ?_) (fun _ => by fsteps_straight; exact hDoErr)
      fsteps_straight
      refine wp_jnz_split (fun hltB => ?_) (fun _ => by fsteps_straight; exact hDoErr)
      fsteps_straight
      exact hDoPop fun β hβ hcons => by
        have hlt : k1.toNat + nUnd.toNat < st0.cardK.toNat := hAddNu ▸ ult_true_lt hltB
        have hex : l0c1HasExactK st0.flags = true := hExactEq ▸ hexT
        have hle := supportCount_le_k1_add_und hcons
        have hcard := hβ.2.1; unfold l0c1CardMode at hcard
        simp only [hex, ↓reduceIte, CardFeas] at hcard
        rw [hk1Eq, hnuEq, ← hcard] at hlt
        exact Nat.not_lt_of_ge hle hlt

/-! ## 5. Tag 7 (`OP_COLLAPSE0`) & Tag 8 (`OP_COLLAPSE1`): Sliced Loop Phases -/

private theorem infeas_tag7_l1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {mm : BitVec 64} {kL2 : Val i64 → Expr Val Cont [.bool]}
    (hkL2 : ∀ mpAct : BitVec 64,
      mpAct.toNat = finCount (fun g : Fin 64 => bit64Test mm g.val) →
      wp Γ Q X (kL2 mpAct) m) :
    wp Γ Q X (infeasTag7L1Slice mm kL2) m := by
  unfold infeasTag7L1Slice
  have h0BV : (0#64 : BitVec 64).toNat = 0 := rfl
  refine wp_loop_inv_same (ts := [i64, i64])
    (fun (mpAct, gBV, ()) => gBV.toNat ≤ 64 ∧
      mpAct.toNat = finCount (fun g : Fin 64 =>
        decide (g.val < gBV.toNat) && bit64Test mm g.val))
    (fun (_, gBV, ()) => 64 - gBV.toNat)
    (fun J1 hJ1 => by
      fsteps_straight
      exact hJ1 (0#64, 0#64, ()) ⟨Nat.zero_le _, by rw [h0BV, finCount_lt_zero]⟩)
    (fun J1 (mpAct, gBV, ()) ⟨hgLe, hmpEq⟩ ih1 => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hgUlt => ?_) (fun hgNot => ?_)
  · have hgLt : gBV.toNat < 64 := ult_true_lt hgUlt
    have hg1 := bv64_add1 gBV (Nat.lt_trans (Nat.add_lt_add_right hgLt 1) (by decide))
    have hmpB : mpAct.toNat ≤ 64 := by rw [hmpEq]; exact finCount_le_card _
    have hmp1 : (mpAct + 1#64).toNat = mpAct.toNat + 1 :=
      bv64_add1 mpAct (Nat.lt_of_le_of_lt (Nat.add_le_add_right hmpB 1) (by decide))
    fsteps_straight
    refine wp_group_t (ts := [i64]) fun Js hJs => ?_
    have hNext : ∀ mp' : BitVec 64,
        mp'.toNat = finCount (fun g : Fin 64 =>
          decide (g.val < gBV.toNat + 1) && bit64Test mm g.val) →
        Js (mp', ()) m := fun mp' hmp' =>
      hJs (mp', ()) m (by
        fsteps_straight
        exact ih1 (mp', gBV + 1#64, ()) (by dsimp only; rw [hg1]; exact n_sub_lt hgLt)
          ⟨hg1 ▸ hgLt, hg1.symm ▸ hmp'⟩)
    clear hJs
    fsteps_straight
    refine wp_jnz_split (fun hbtB => ?_) (fun hbtF0 => ?_)
    · have hne0 : ((mm >>> gBV.toNat) &&& 1#64) ≠ 0#64 := by
        have h := bne_iff_ne.mp hbtB; rwa [bv64_lshr_eq_nat hgLt] at h
      have hbt : bit64Test mm gBV.toNat = true :=
        (bit64Test_eq_true _ _).mpr (bit_test_ne_zero_iff.mp hne0)
      fsteps_straight
      exact hNext (mpAct + 1#64) (by rw [hmp1, finCount_fin64_step hgLt, hmpEq]; simp [hbt])
    · have hbtF : bit64Test mm gBV.toNat = false :=
        Bool.eq_false_iff.mpr fun h => by
          rw [bit64Test_eq_true] at h
          have h0 : ((mm >>> gBV.toNat) &&& 1#64) = 0#64 := by
            have := bv64_eq_of_bne_false hbtF0; rwa [bv64_lshr_eq_nat hgLt] at this
          rw [h0] at h; cases h
      fsteps_straight
      exact hNext mpAct (by rw [finCount_fin64_step hgLt, hmpEq]; simp [hbtF])
  · have hgEq : gBV.toNat = 64 := Nat.le_antisymm hgLe (Nat.le_of_not_lt (ult_false_not_lt hgNot))
    rw [hgEq, finCount_lt_full] at hmpEq
    exact hkL2 mpAct hmpEq

private theorem infeas_tag7_l2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr topPtr mpAct : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct} {mmWs mc : List (BitVec 64)} {top : List (BitVec 8)}
    {ndTop : L0C1Node P.p} {Rest : Mem 64 → Prop} {kL3 : Expr Val Cont [.bool]} {m : Mem 64}
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (htopL : top.length = bwenAlign8 P.p)
    (hTopEq : ∀ k : Fin P.p, top.getD k.val 0#8 = ndTop.raw k)
    (hmpEq : mpAct.toNat = finCount (fun g : Fin 64 => bit64Test ndTop.mm g.val))
    (hm : InfRowMem probPtr stPtr topPtr ps pb st0 st0 mmWs mc top Rest m)
    (hErr : ∀ m', InfRowMem probPtr stPtr topPtr ps pb st0
      { st0 with cert := { st0.cert with err_code := 8#64 } } mmWs mc top Rest m' →
      Q (false, ()) m')
    (hkL3 : finCount (fun k : Fin P.p => ndTop.raw k == 2#8) +
        finCount (fun g : Fin 64 => bit64Test ndTop.mm g.val) = st0.cardK.toNat →
      wp Γ Q X kL3 m) :
    wp Γ Q X (infeasTag7L2Slice stPtr ps.p st0.cardK topPtr mpAct kL3) m := by
  unfold infeasTag7L2Slice
  have hStrGe : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
  have h0BV : (0#64 : BitVec 64).toNat = 0 := rfl
  refine wp_loop_inv_same (ts := [i64, i64])
    (fun (k1, jBV, ()) => jBV.toNat ≤ P.p ∧
      k1.toNat = finCount (fun k : Fin P.p =>
        decide (k.val < jBV.toNat) && (ndTop.raw k == 2#8)))
    (fun (_, jBV, ()) => P.p - jBV.toNat)
    (fun J2 hJ2 => by
      fsteps_straight
      exact hJ2 (0#64, 0#64, ()) ⟨Nat.zero_le _, by rw [h0BV, finCount_lt_zero]⟩)
    (fun J2 (k1, jBV, ()) ⟨hjLe, hk1Eq⟩ ih2 => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hjUlt => ?_) (fun hjNot => ?_)
  · have hjLt : jBV.toNat < P.p := hPp ▸ ult_true_lt hjUlt
    have hj1 := bv64_add1 jBV
      (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hpM (by decide)))
    let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
    have hjTop : jBV.toNat < top.length := htopL ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq]; exact finCount_le_card _
    have hk1Inc : (k1 + 1#64).toNat = k1.toNat + 1 :=
      bv64_add1 k1 (Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.le_trans hk1B hpM) 1) (by decide))
    fsteps_straight
    refine wp_group_t (ts := [i64]) fun Js hJs => ?_
    have hNext : ∀ k1' : BitVec 64,
        k1'.toNat = finCount (fun k : Fin P.p =>
          decide (k.val < jBV.toNat + 1) && (ndTop.raw k == 2#8)) →
        Js (k1', ()) m := fun k1' hk1' =>
      hJs (k1', ()) m (by
        fsteps_straight
        exact ih2 (k1', jBV + 1#64, ()) (by dsimp only; rw [hj1]; exact n_sub_lt hjLt)
          ⟨hj1 ▸ hjLt, hj1.symm ▸ hk1'⟩)
    clear hJs
    fsteps_straight
    refine wp_rm_ld_top jBV hm rfl hjTop ?_
    have hsRaw : top[jBV.toNat]'hjTop = ndTop.raw jF := by
      rw [getElem_eq_getD top 0#8 hjTop rfl]; exact hTopEq jF
    fsteps_straight
    refine wp_jnz_split (fun hs2B => ?_) (fun hsNe2B => ?_)
    · have hs2 : ndTop.raw jF = 2#8 :=
        hsRaw ▸ bv8_eq_of_setWidth32_eq (b := 2#8) (beq_iff_eq.mp hs2B)
      fsteps_straight
      exact hNext (k1 + 1#64) (by rw [hk1Inc, finCount_lt_step_eq hjLt, hk1Eq]; simp [jF, hs2])
    · have hne2 : ndTop.raw jF ≠ 2#8 :=
        hsRaw ▸ bv8_ne_of_setWidth32_ne (b := 2#8) (beq_eq_false_iff_ne.mp hsNe2B)
      fsteps_straight
      exact hNext k1 (by rw [finCount_lt_step_eq hjLt, hk1Eq]; simp [jF, hne2])
  · have hjEq : jBV.toNat = P.p :=
      Nat.le_antisymm hjLe (Nat.le_of_not_lt (hPp ▸ ult_false_not_lt hjNot))
    rw [hjEq, finCount_lt_full] at hk1Eq
    have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq]; exact finCount_le_card _
    have hmpB : mpAct.toNat ≤ 64 := by rw [hmpEq]; exact finCount_le_card _
    have hAdd : (k1 + mpAct).toNat = k1.toNat + mpAct.toNat := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.add_le_add (Nat.le_trans hk1B hpM) hmpB) (by decide))
    fsteps_straight
    refine wp_jnz_split (fun _ => wp_rm_err_ret hm hErr) (fun hEqB => ?_)
    have hFull : finCount (fun k : Fin P.p => ndTop.raw k == 2#8) +
        finCount (fun g : Fin 64 => bit64Test ndTop.mm g.val) = st0.cardK.toNat := by
      have heq := congrArg BitVec.toNat (bv64_eq_of_bne_false hEqB)
      rwa [hAdd, hk1Eq, hmpEq] at heq
    exact hkL3 hFull

private theorem infeas_rewrite_zero_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr topPtr : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct} {mmWs mc : List (BitVec 64)} {topInit : List (BitVec 8)}
    {ndTop : L0C1Node P.p} {Rest : Mem 64 → Prop} {m : Mem 64} (newVal : BitVec 8)
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (htopL : topInit.length = bwenAlign8 P.p)
    (hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 = ndTop.raw k)
    (hm : InfRowMem probPtr stPtr topPtr ps pb st0 st0 mmWs mc topInit Rest m)
    (hDone : ∀ (topFin : List (BitVec 8)) (m' : Mem 64),
      topFin.length = bwenAlign8 P.p →
      (∀ k : Fin P.p, topFin.getD k.val 0#8 = if ndTop.raw k = 0#8 then newVal else ndTop.raw k) →
      InfRowMem probPtr stPtr topPtr ps pb st0 st0 mmWs mc topFin Rest m' →
      Q (true, ()) m') :
    wp Γ Q X (.group (sig := [[i64]])
      (fun Js => .cons (fun p =>
        .let_ ⟨.cmp .ult i64 .bool (by decide), (.var p.1, .var ps.p, ())⟩ fun p1 =>
        .jnz (.var p1.1)
          (.group (sig := [[]])
            (fun _ => .cons (fun _ =>
              .let_ ⟨.add i64, (.var p.1, .imm 1, ())⟩ fun p2 =>
              .jump Js.1 (.var p2.1, ())) .nil)
            fun Js1 =>
              .let_ ⟨.add i64, (.var topPtr, .var p.1, ())⟩ fun p2 =>
              .load i8 (.var p2.1) fun ld =>
              .let_ ⟨.zext 8 32, (.var ld, ())⟩ fun p3 =>
              .let_ ⟨.cmp .eq i32 .bool (by decide), (.var p3.1, .imm 0, ())⟩ fun p4 =>
              .jnz (.var p4.1)
                (.let_ ⟨.add i64, (.var topPtr, .var p.1, ())⟩ fun p5 =>
                 .let_ ⟨.trunc 32 8, (.imm (BitVec.setWidth 32 newVal), ())⟩ fun p6 =>
                 .store (t := i8) (.var p6.1) (.var p5.1) (.jump Js1.1 ()))
                (.jump Js1.1 ()))
          (.ret (.imm true, ()))) .nil)
      fun Js => .jump Js.1 (.imm 0, ())) m := by
  have hStrGe : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
  have h0BV : (0#64 : BitVec 64).toNat = 0 := rfl
  have hTrunc : BitVec.setWidth 8 (BitVec.setWidth 32 newVal) = newVal := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans newVal.isLt (by decide)),
      Nat.mod_eq_of_lt newVal.isLt]
  refine wp_loop_inv (ts := [i64])
    (fun (jBV, ()) m3 =>
      ∃ top3 : List (BitVec 8),
        InfRowMem probPtr stPtr topPtr ps pb st0 st0 mmWs mc top3 Rest m3 ∧
        top3.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
        ∀ k : Fin P.p, top3.getD k.val 0#8 =
          if k.val < jBV.toNat ∧ ndTop.raw k = 0#8 then newVal else ndTop.raw k)
    (fun (jBV, ()) _ => P.p - jBV.toNat)
    (fun J3 hJ3 => by
      fsteps_straight
      exact hJ3 (0#64, ()) m ⟨topInit, hm, htopL, Nat.zero_le _, fun k => by
        simp only [h0BV, Nat.not_lt_zero, false_and, ↓reduceIte]; exact hTopEq k⟩)
    (fun J3 (jBV, ()) m3 ⟨top3, hm3, htop3L, hjLe3, htop3Eq⟩ ih3 => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hjUlt => ?_) (fun hjNot => ?_)
  · have hjLt : jBV.toNat < P.p := hPp ▸ ult_true_lt hjUlt
    have hj1 := bv64_add1 jBV
      (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hpM (by decide)))
    let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
    have hjTop : jBV.toNat < top3.length := htop3L ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    have hcurJ : top3.getD jBV.toNat 0#8 = ndTop.raw jF := by
      have h := htop3Eq jF; dsimp only [jF] at h
      simp only [Nat.lt_irrefl, false_and, ↓reduceIte] at h; exact h
    fsteps_straight
    refine wp_group_unit fun Js hJs => ?_
    have hNext : ∀ (top' : List (BitVec 8)) (m' : Mem 64),
        InfRowMem probPtr stPtr topPtr ps pb st0 st0 mmWs mc top' Rest m' →
        top'.length = bwenAlign8 P.p →
        (∀ k : Fin P.p, top'.getD k.val 0#8 =
          if k.val < jBV.toNat + 1 ∧ ndTop.raw k = 0#8 then newVal else ndTop.raw k) →
        Js () m' := fun top' m' hm' hl' heq' =>
      hJs m' (by
        fsteps_straight
        exact ih3 (jBV + 1#64, ()) m' (by dsimp only; rw [hj1]; exact n_sub_lt hjLt)
          ⟨top', hm', hl', hj1 ▸ hjLt, fun k => hj1.symm ▸ heq' k⟩)
    clear hJs
    fsteps_straight
    refine wp_rm_ld_top jBV hm3 rfl hjTop ?_
    have hsRaw : top3[jBV.toNat]'hjTop = ndTop.raw jF := by
      rw [getElem_eq_getD top3 0#8 hjTop rfl]; exact hcurJ
    fsteps_straight
    refine wp_jnz_split (fun hs0B => ?_) (fun hsNe0B => ?_)
    · have hs0 : ndTop.raw jF = 0#8 :=
        hsRaw ▸ bv8_eq_of_setWidth32_eq (b := 0#8) (beq_iff_eq.mp hs0B)
      fsteps_straight
      refine wp_rm_st_top jBV hm3 rfl hjTop fun m4 hm4 => ?_
      fsteps_straight
      refine hNext _ m4 hm4 (by rw [List.length_set, htop3L]) fun k => ?_
      rw [list_set_getD_eq _ _ _ _ _ hjTop, hTrunc]
      by_cases hkj : k.val = jBV.toNat
      · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [hkj]; simp [hs0]
      · simp only [hkj, ↓reduceIte, htop3Eq k, n_lt_succ_iff_ne hkj]
    · have hne0 : ndTop.raw jF ≠ 0#8 :=
        hsRaw ▸ bv8_ne_of_setWidth32_ne (b := 0#8) (beq_eq_false_iff_ne.mp hsNe0B)
      fsteps_straight
      refine hNext top3 m3 hm3 htop3L fun k => ?_
      rw [htop3Eq k]
      by_cases hkj : k.val = jBV.toNat
      · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [hkj]; simp [hne0]
      · simp [n_lt_succ_iff_ne hkj]
  · have hjDone : P.p ≤ jBV.toNat := Nat.le_of_not_lt (hPp ▸ ult_false_not_lt hjNot)
    exact head_wp_ret rfl (hDone top3 m3 htop3L
      (fun k => by rw [htop3Eq k]; simp [Nat.lt_of_lt_of_le k.isLt hjDone]) hm3)

private theorem infeas_tag8_l1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr topPtr : BitVec 64} {exactKB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct} {mmWs mc : List (BitVec 64)} {top : List (BitVec 8)}
    {ndTop : L0C1Node P.p} {Rest : Mem 64 → Prop} {kL2 : Expr Val Cont [.bool]} {m : Mem 64}
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hExactEq : exactKB = l0c1HasExactK st0.flags)
    (htopL : top.length = bwenAlign8 P.p)
    (hTopEq : ∀ k : Fin P.p, top.getD k.val 0#8 = ndTop.raw k)
    (hm : InfRowMem probPtr stPtr topPtr ps pb st0 st0 mmWs mc top Rest m)
    (hErr : ∀ m', InfRowMem probPtr stPtr topPtr ps pb st0
      { st0 with cert := { st0.cert with err_code := 8#64 } } mmWs mc top Rest m' →
      Q (false, ()) m')
    (hkL2 : l0c1HasExactK st0.flags = true → ndTop.mm = 0#64 →
      (∀ k : Fin P.p, ndTop.raw k = 0#8 ∨ ndTop.raw k = 1#8 ∨ ndTop.raw k = 2#8) →
      finCount (fun k : Fin P.p => ndTop.raw k == 2#8) +
        finCount (fun k : Fin P.p => ndTop.raw k == 0#8) = st0.cardK.toNat →
      wp Γ Q X kL2 m) :
    wp Γ Q X (infeasTag8L1Slice stPtr ps.p st0.cardK exactKB topPtr ndTop.mm kL2) m := by
  unfold infeasTag8L1Slice
  have hStrGe : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
  have h0BV : (0#64 : BitVec 64).toNat = 0 := rfl
  refine wp_group_unit fun Jerr hJerr => ?_
  have hDoErr : Jerr () m := hJerr m (wp_rm_err_ret hm hErr)
  clear hJerr
  fsteps_straight
  refine wp_jnz_split (fun hexT => ?_) (fun _ => by fsteps_straight; exact hDoErr)
  have hex : l0c1HasExactK st0.flags = true := hExactEq ▸ hexT
  fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hDoErr) (fun hmm0B => ?_)
  have hmm0 : ndTop.mm = 0#64 := bv64_eq_of_bne_false hmm0B
  refine wp_loop_inv_same (ts := [i64, i64, i64])
    (fun (k1, nUnd, jBV, ()) => jBV.toNat ≤ P.p ∧
      k1.toNat = finCount (fun k : Fin P.p =>
        decide (k.val < jBV.toNat) && (ndTop.raw k == 2#8)) ∧
      nUnd.toNat = finCount (fun k : Fin P.p =>
        decide (k.val < jBV.toNat) && (ndTop.raw k == 0#8)) ∧
      ∀ k : Fin P.p, k.val < jBV.toNat →
        ndTop.raw k = 0#8 ∨ ndTop.raw k = 1#8 ∨ ndTop.raw k = 2#8)
    (fun (_, _, jBV, ()) => P.p - jBV.toNat)
    (fun J1 hJ1 => by
      fsteps_straight
      exact hJ1 (0#64, 0#64, 0#64, ()) ⟨Nat.zero_le _, by rw [h0BV, finCount_lt_zero],
        by rw [h0BV, finCount_lt_zero], fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun J1 (k1, nUnd, jBV, ()) ⟨hjLe, hk1Eq, hnuEq, hnoMp⟩ ih1 => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hjUlt => ?_) (fun hjNot => ?_)
  · have hjLt : jBV.toNat < P.p := hPp ▸ ult_true_lt hjUlt
    have hj1 := bv64_add1 jBV
      (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hpM (by decide)))
    let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
    have hjTop : jBV.toNat < top.length := htopL ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq]; exact finCount_le_card _
    have hnuB : nUnd.toNat ≤ P.p := by rw [hnuEq]; exact finCount_le_card _
    have hk1Inc : (k1 + 1#64).toNat = k1.toNat + 1 :=
      bv64_add1 k1 (Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.le_trans hk1B hpM) 1) (by decide))
    have hnuInc : (nUnd + 1#64).toNat = nUnd.toNat + 1 :=
      bv64_add1 nUnd (Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.le_trans hnuB hpM) 1) (by decide))
    fsteps_straight
    refine wp_group_t (ts := [i64, i64]) fun Jstep hJstep => ?_
    have hNext : ∀ (k1' nUnd' : BitVec 64),
        k1'.toNat = finCount (fun k : Fin P.p =>
          decide (k.val < jBV.toNat + 1) && (ndTop.raw k == 2#8)) →
        nUnd'.toNat = finCount (fun k : Fin P.p =>
          decide (k.val < jBV.toNat + 1) && (ndTop.raw k == 0#8)) →
        (ndTop.raw jF = 0#8 ∨ ndTop.raw jF = 1#8 ∨ ndTop.raw jF = 2#8) →
        Jstep (k1', nUnd', ()) m := fun k1' nUnd' hk1' hnu' hvalJ =>
      hJstep (k1', nUnd', ()) m (by
        fsteps_straight
        refine ih1 (k1', nUnd', jBV + 1#64, ()) (by dsimp only; rw [hj1]; exact n_sub_lt hjLt)
          ⟨hj1 ▸ hjLt, hj1.symm ▸ hk1', hj1.symm ▸ hnu', fun k hk => ?_⟩
        rw [hj1] at hk
        by_cases hkj : k.val = jBV.toNat
        · have : k = jF := Fin.ext hkj; subst this; exact hvalJ
        · exact hnoMp k (n_lt_succ_ne hk hkj))
    clear hJstep
    fsteps_straight
    refine wp_rm_ld_top jBV hm rfl hjTop ?_
    have hsRaw : top[jBV.toNat]'hjTop = ndTop.raw jF := by
      rw [getElem_eq_getD top 0#8 hjTop rfl]; exact hTopEq jF
    fsteps_straight
    refine wp_jnz_split (fun hs2B => ?_) (fun hsNe2B => ?_)
    · have hs2 : ndTop.raw jF = 2#8 :=
        hsRaw ▸ bv8_eq_of_setWidth32_eq (b := 2#8) (beq_iff_eq.mp hs2B)
      fsteps_straight
      exact hNext (k1 + 1#64) nUnd
        (by rw [hk1Inc, finCount_lt_step_eq hjLt, hk1Eq]; simp [jF, hs2])
        (by rw [finCount_lt_step_eq hjLt, hnuEq]; simp [jF, hs2])
        (Or.inr (Or.inr hs2))
    · have hne2 : ndTop.raw jF ≠ 2#8 :=
        hsRaw ▸ bv8_ne_of_setWidth32_ne (b := 2#8) (beq_eq_false_iff_ne.mp hsNe2B)
      fsteps_straight
      refine wp_group_t (ts := [i64]) fun Jelse hJelse => ?_
      have hDoElse : ∀ nUnd' : BitVec 64,
          nUnd'.toNat = finCount (fun k : Fin P.p =>
            decide (k.val < jBV.toNat + 1) && (ndTop.raw k == 0#8)) →
          (ndTop.raw jF = 0#8 ∨ ndTop.raw jF = 1#8 ∨ ndTop.raw jF = 2#8) →
          Jelse (nUnd', ()) m := fun nUnd' hnu' hvalJ =>
        hJelse (nUnd', ()) m (by
          fsteps_straight
          exact hNext k1 nUnd' (by rw [finCount_lt_step_eq hjLt, hk1Eq]; simp [jF, hne2])
            hnu' hvalJ)
      clear hJelse
      fsteps_straight
      refine wp_rm_ld_top jBV hm rfl hjTop ?_
      fsteps_straight
      refine wp_jnz_split (fun hs0B => ?_) (fun hsNe0B => ?_)
      · have hs0 : ndTop.raw jF = 0#8 :=
          hsRaw ▸ bv8_eq_of_setWidth32_eq (b := 0#8) (beq_iff_eq.mp hs0B)
        fsteps_straight
        exact hDoElse (nUnd + 1#64)
          (by rw [hnuInc, finCount_lt_step_eq hjLt, hnuEq]; simp [jF, hs0]) (Or.inl hs0)
      · have hne0 : ndTop.raw jF ≠ 0#8 :=
          hsRaw ▸ bv8_ne_of_setWidth32_ne (b := 0#8) (beq_eq_false_iff_ne.mp hsNe0B)
        fsteps_straight
        refine wp_rm_ld_top jBV hm rfl hjTop ?_
        fsteps_straight
        refine wp_jnz_split (fun _ => wp_rm_err_ret hm hErr) (fun hlt3B => ?_)
        have hs1 : ndTop.raw jF = 1#8 :=
          bv8_eq1_of_lt3 (hsRaw ▸ bv8_lt3_of_uge3_false hlt3B) hne0 hne2
        fsteps_straight
        exact hDoElse nUnd (by rw [finCount_lt_step_eq hjLt, hnuEq]; simp [jF, hs1])
          (Or.inr (Or.inl hs1))
  · have hjEq : jBV.toNat = P.p :=
      Nat.le_antisymm hjLe (Nat.le_of_not_lt (hPp ▸ ult_false_not_lt hjNot))
    rw [hjEq, finCount_lt_full] at hk1Eq hnuEq
    have hk1B : k1.toNat ≤ P.p := by rw [hk1Eq]; exact finCount_le_card _
    have hnuB : nUnd.toNat ≤ P.p := by rw [hnuEq]; exact finCount_le_card _
    have hAdd : (k1 + nUnd).toNat = k1.toNat + nUnd.toNat := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.add_le_add (Nat.le_trans hk1B hpM) (Nat.le_trans hnuB hpM)) (by decide))
    fsteps_straight
    refine wp_jnz_split (fun _ => wp_rm_err_ret hm hErr) (fun hEqB => ?_)
    have hFull : finCount (fun k : Fin P.p => ndTop.raw k == 2#8) +
        finCount (fun k : Fin P.p => ndTop.raw k == 0#8) = st0.cardK.toNat := by
      have heq := congrArg BitVec.toNat (bv64_eq_of_bne_false hEqB)
      rwa [hAdd, hk1Eq, hnuEq] at heq
    exact hkL2 hex hmm0 (fun k => hnoMp k (hjEq.symm ▸ k.isLt)) hFull

/-! ## 6. Public Entrypoint: `l0c1_step_infeas_collapse_wp` -/

public section

theorem l0c1_step_infeas_collapse_wp (Γ : Env) :
    ∀ xs m Q X, l0c1StepInfeasCollapseSpec xs m Q X →
      Func.wp Γ l0c1_step_infeas_collapse_body xs m Q X := by
  rintro ⟨probPtr, tag, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, compId, st0, sb0, tileLeaves, tol, extra, R, hm, hTag, hVal, hsbWf, hStrEq,
     hspLe, hmdLe, _hKLe, hMinEff, _hTileM, hInv0, hQ⟩
  unfold Func.wp; rw [infeas_decomp]; unfold infeasHeadSlice
  have hPp := hVal.hp; have hpM := hVal.hpM
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hPtSelf : L0C1PtEq st0 st0 := l0c1PtEq_refl st0
  have hStrGe : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := sos1_prod_lt hp16k hmdLe
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  have hMcL : sb0.tileMpCntWs.length = l0c1TileB * 64 := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let Rest0 : Mem 64 → Prop :=
    infProbSh ps pb ⋆ Shield (infSbShA st0 sb0 ⋆ infSbShB st0 sb0 ⋆ infSbShC st0 sb0) ⋆ R
  have hm0 : InfRowMem probPtr stPtr st0.pStackAssign ps pb st0 st0 sb0.stackMmWs
      sb0.tileMpCntWs sb0.stackAssignBs Rest0 mem :=
    (inf_full_iff (sb0 := sb0) (sa := sb0.stackAssignBs) (mc := sb0.tileMpCntWs) hPtSelf) ▸ hm
  have hErrFull : ∀ (sa' : List (BitVec 8)) (mc' : List (BitVec 64)) (m' : Mem 64),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mc'.length = l0c1TileB * 64 →
      InfRowMem probPtr stPtr st0.pStackAssign ps pb st0
        { st0 with cert := { st0.cert with err_code := 8#64 } } sb0.stackMmWs mc' sa' Rest0 m' →
      Q (false, ()) m' := fun sa' mc' m' h1 h2 hm' =>
    hQ false { st0 with cert := { st0.cert with err_code := 8#64 } }
      { sb0 with stackAssignBs := sa', tileMpCntWs := mc' } m'
      hPtSelf rfl rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (inf_mk_wf hsbWf h1 h2)
      ((inf_full_iff (st := { st0 with cert := { st0.cert with err_code := 8#64 } })
        (sb0 := sb0) (sa := sa') (mc := mc') hPtSelf).symm ▸ hm')
      (fun h => nomatch h)
  fsteps_straight
  refine wp_rm_ld_st_i64 31 st0.sp hm0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_jnz_split (fun hsp0B => wp_rm_err_ret hm0 fun m' hm' =>
    hErrFull sb0.stackAssignBs sb0.tileMpCntWs m' hSaL hMcL hm') (fun hspNe0B => ?_)
  have hspPos : 0 < st0.sp.toNat := bv_pos_of_ne0 (beq_eq_false_iff_ne.mp hspNe0B)
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := bv_sub1_toNat hspPos
  have hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
    Nat.lt_of_lt_of_le (n_sub1_lt hspPos) hspLe
  have hspM1Mm : (st0.sp - 1#64).toNat < sb0.stackMmWs.length := hMmL ▸ hspm1.symm ▸ hspM1Lt
  let topPtr := st0.pStackAssign + (st0.sp - 1#64) * st0.stride
  let topInit := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) *
    bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have htopL : topInit.length = bwenAlign8 P.p := i8_row_take_len hSaL hspM1Lt
  let RestR : Mem 64 → Prop := infSaRest st0 sb0 P.p ⋆ Rest0
  have hmRow : InfRowMem probPtr stPtr topPtr ps pb st0 st0 sb0.stackMmWs sb0.tileMpCntWs
      topInit RestR mem :=
    inf_row_split_rm hSaL hspm1 hspM1Lt hStrEq hProdLt hm0
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
    sb0.stackMmWs (st0.sp.toNat - 1)
  have hStackDecomp : decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
      st0.sp.toNat = ndTop :: restStack := by rw [hStrEq, n_sub1_add1 hspPos]; rfl
  rw [hStackDecomp] at hInv0
  have hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 = ndTop.raw k := fun k => by
    dsimp only [topInit]; exact i8_row_take_getD (Nat.lt_of_lt_of_le k.isLt hStrGe)
  have hmmEq : sb0.stackMmWs[(st0.sp - 1#64).toNat]'hspM1Mm = ndTop.mm := by
    rw [getElem_eq_getD sb0.stackMmWs 0#64 hspM1Mm rfl, hspm1]; rfl
  have hErrRow : ∀ (mc' : List (BitVec 64)) (m' : Mem 64), mc'.length = l0c1TileB * 64 →
      InfRowMem probPtr stPtr topPtr ps pb st0
        { st0 with cert := { st0.cert with err_code := 8#64 } } sb0.stackMmWs mc' topInit
        RestR m' → Q (false, ()) m' := fun mc' m' hmc' hm' =>
    hErrFull _ mc' m' (array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
      (sBV := st0.stride) hSaL htopL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt).1 hmc'
      (inf_row_rejoin_rm hSaL htopL hspm1 hspM1Lt hStrEq hProdLt hm')
  have hRowFin : ∀ (topFin : List (BitVec 8)) (m' : Mem 64), topFin.length = bwenAlign8 P.p →
      InfRowMem probPtr stPtr topPtr ps pb st0 st0 sb0.stackMmWs sb0.tileMpCntWs
        topFin RestR m' →
      (let saFin := sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 P.p) ++
          topFin ++ sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p)
       L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
         st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
         (decodeL0C1Node P.p (bwenAlign8 P.p) saFin sb0.stackMmWs (st0.sp.toNat - 1) :: restStack)
         tileLeaves extra) →
      Q (true, ()) m' := fun topFin m' htfL hm' hInvF => by
    have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
      (sBV := st0.stride) hSaL htfL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
    let saFin := sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 P.p) ++
      topFin ++ sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p)
    refine hQ true st0 { sb0 with stackAssignBs := saFin } m'
      hPtSelf rfl rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (inf_mk_wf hsbWf hRej.1 hMcL)
      ((inf_full_iff (st := st0) (sb0 := sb0) (sa := saFin) (mc := sb0.tileMpCntWs)
        hPtSelf).symm ▸ inf_row_rejoin_rm hSaL htfL hspm1 hspM1Lt hStrEq hProdLt hm')
      fun _ => ?_
    have hStFin : decodeL0C1Stack P.p st0.stride.toNat saFin sb0.stackMmWs st0.sp.toNat =
        decodeL0C1Node P.p (bwenAlign8 P.p) saFin sb0.stackMmWs (st0.sp.toNat - 1) ::
          restStack := by
      rw [hStrEq, n_sub1_add1 hspPos]; simp only [decodeL0C1Stack]; congr 1
      refine decodeL0C1Stack_congr (st0.sp.toNat - 1) (fun r hr j => ?_) (fun _ _ => rfl)
      rw [hRej.2.1 r (Nat.lt_trans hr hspM1Lt) j.val (Nat.lt_of_lt_of_le j.isLt hStrGe), hspm1]
      simp [Nat.ne_of_lt hr]
    rw [hStFin]; exact hInvF
  fsteps_straight
  refine wp_rm_ld_prob 1 ps.p hmRow rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_rm_ld_st_i64 24 st0.cardK hmRow rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_rm_ld_st_i64 23 st0.flags hmRow rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_rm_ld_st_i64 23 st0.flags hmRow rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_rm_ld_st_i64 12 st0.pStackAssign hmRow rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_rm_ld_st_i64 31 st0.sp hmRow rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_rm_ld_st_i64 29 st0.stride hmRow rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_rm_ld_st_i64 13 st0.pStackMm hmRow rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_rm_ld_st_i64 31 st0.sp hmRow rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_rm_ld_mm (st0.sp - 1#64) hmRow rfl hspM1Mm ?_
  rw [hmmEq]
  have hExactEq : ((st0.flags &&& 1#64) != 0#64) = l0c1HasExactK st0.flags := rfl
  have hMinEffEq : ((st0.flags &&& 4#64) != 0#64) = l0c1HasMinEff st0.flags := rfl
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun _ => ?_)
  · -- Tag 6 (`OP_INFEAS`)
    refine infeas_tag6_l1_wp hMcL hmRow fun mc1 m1 hmc1L hzeroAll hm1 => ?_
    refine infeas_tag6_l2_wp (compId := compId) hVal hpM hMinEffEq hMinEff htopL hTopEq hmc1L
      hzeroAll hm1 fun k1 nUnd boxInf mc2 m2 hmc2L hk1Eq hnuEq hmcFull hboxOk hm2 => ?_
    refine infeas_tag6_l3_wp (compId := compId) hpM hExactEq hmc2L hk1Eq hnuEq hmcFull hboxOk hm2
      (fun m' hm' => hErrRow mc2 m' hmc2L hm') fun m' hm' hNoInf => ?_
    have hSaEq : sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 P.p) ++
        topInit ++ sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p +
          bwenAlign8 P.p) = sb0.stackAssignBs := by
      rw [hspm1]; dsimp only [topInit]
      rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    refine hQ true { st0 with sp := st0.sp - 1#64 } { sb0 with tileMpCntWs := mc2 } m'
      hPtSelf rfl rfl rfl rfl rfl (hspm1.symm ▸ Nat.le_trans (Nat.sub_le _ 1) hspLe)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (inf_mk_wf hsbWf hSaL hmc2L)
      ((inf_full_iff (st := { st0 with sp := st0.sp - 1#64 }) (sb0 := sb0)
        (sa := sb0.stackAssignBs) (mc := mc2) hPtSelf).symm ▸
        (hSaEq ▸ inf_row_rejoin_rm hSaL htopL hspm1 hspM1Lt hStrEq hProdLt hm'))
      fun _ => by rw [hStrEq, hspm1]; exact l0c1_poolInv_infeas hInv0 hNoInf
  · fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun _ => ?_)
    · -- Tag 7 (`OP_COLLAPSE0`)
      refine infeas_tag7_l1_wp fun mpAct hmpEq => ?_
      refine infeas_tag7_l2_wp hPp hpM htopL hTopEq hmpEq hmRow
        (fun m' hm' => hErrRow sb0.tileMpCntWs m' hMcL hm') fun hFull => ?_
      unfold infeasTag7L3Slice
      refine infeas_rewrite_zero_wp 1#8 hPp hpM htopL hTopEq hmRow fun topFin m' htfL htfEq hm' =>
        hRowFin topFin m' htfL hm' (by
          have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
            (sBV := st0.stride) hSaL htfL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
          refine l0c1_poolInv_collapse0 hInv0 hFull rfl fun k => ?_
          dsimp only [decodeL0C1Node]
          rw [hRej.2.1 (st0.sp.toNat - 1) hspM1Lt k.val (Nat.lt_of_lt_of_le k.isLt hStrGe), hspm1]
          simp only [↓reduceIte]; exact htfEq k)
    · -- Tag 8 (`OP_COLLAPSE1`)
      refine infeas_tag8_l1_wp hPp hpM hExactEq htopL hTopEq hmRow
        (fun m' hm' => hErrRow sb0.tileMpCntWs m' hMcL hm') fun hexT hmm0 hnoMp hFull => ?_
      unfold infeasTag8L2Slice
      refine infeas_rewrite_zero_wp 2#8 hPp hpM htopL hTopEq hmRow fun topFin m' htfL htfEq hm' =>
        hRowFin topFin m' htfL hm' (by
          have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
            (sBV := st0.stride) hSaL htfL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
          refine l0c1_poolInv_collapse1 hInv0 hexT hnoMp hFull hmm0 fun k => ?_
          dsimp only [decodeL0C1Node]
          rw [hRej.2.1 (st0.sp.toNat - 1) hspM1Lt k.val (Nat.lt_of_lt_of_le k.isLt hStrGe), hspm1]
          simp only [↓reduceIte]; exact htfEq k)

end

#assert_std3 l0c1_step_infeas_collapse_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StackInfeas
