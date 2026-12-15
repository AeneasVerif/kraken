/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.LeafPrimalBound`: WP Proofs for `half_conj_hi` & `leaf_primal_upper`

Verifies functions 7 & 8 of `bwen_l0_verified_solver.h` (`<= std3`, zero `sorry`):
1. `bwen_l0_vsolv_half_conj_hi_wp`: outward-rounded soundness + `L0CompleteRegime` tightness &
   no-overflow for `bwen_l0_vsolv_half_conj_hi`.
2. `bwen_l0_vsolv_leaf_primal_upper_wp`: outward-rounded soundness (`P_hi ≥ unifiedL0Obj P lam0 β`)
   + `L0CompleteRegime` tightness (`ok = true ∧ P_hi ≤ unifiedL0Obj P lam0 β + l0LeafPrimalFpErr`)
   for `bwen_l0_vsolv_leaf_primal_upper`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Sound-Rounding & Primal Tightness Helpers (`<= std3`) -/

public theorem sound_nextUp_fadd {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextUp r) = true) :
    f64ValRat a + f64ValRat b ≤ f64ValRat (ivNextUp r) := by
  obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
  have hseq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan hrel hnan
  exact hseq ▸ le_ivNextUp_of_nearestOrOverflow hno (hseq ▸ hf)

public theorem sound_nextDn_fadd {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextDn r) = true) :
    f64ValRat (ivNextDn r) ≤ f64ValRat a + f64ValRat b := by
  obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
  have hseq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan hrel hnan
  exact hseq ▸ ivNextDn_le_of_nearestOrOverflow hno (hseq ▸ hf)

public theorem sound_nextUp_fsub {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextUp r) = true) :
    f64ValRat a - f64ValRat b ≤ f64ValRat (ivNextUp r) := by
  obtain ⟨hnan, hno⟩ := fsub_nearestOrOverflow ha hb
  have hseq : r = f64Sub a b := floatResultRel_eq_pack_of_res_not_nan hrel hnan
  exact hseq ▸ le_ivNextUp_of_nearestOrOverflow hno (hseq ▸ hf)

public theorem sound_nextDn_fsub {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextDn r) = true) :
    f64ValRat (ivNextDn r) ≤ f64ValRat a - f64ValRat b := by
  obtain ⟨hnan, hno⟩ := fsub_nearestOrOverflow ha hb
  have hseq : r = f64Sub a b := floatResultRel_eq_pack_of_res_not_nan hrel hnan
  exact hseq ▸ ivNextDn_le_of_nearestOrOverflow hno (hseq ▸ hf)

public theorem sound_nextUp_fmul {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextUp r) = true) :
    f64ValRat a * f64ValRat b ≤ f64ValRat (ivNextUp r) := by
  obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
  have hseq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan hrel hnan
  exact hseq ▸ le_ivNextUp_of_nearestOrOverflow hno (hseq ▸ hf)

public theorem sound_nextDn_fmul {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextDn r) = true) :
    f64ValRat (ivNextDn r) ≤ f64ValRat a * f64ValRat b := by
  obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
  have hseq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan hrel hnan
  exact hseq ▸ ivNextDn_le_of_nearestOrOverflow hno (hseq ▸ hf)

public theorem sound_nextUp_fdiv {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) (hb0 : f64ValRat b ≠ 0)
    (hrel : floatResultRel .d (UnpackedFloat.div .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextUp r) = true) :
    f64ValRat a / f64ValRat b ≤ f64ValRat (ivNextUp r) := by
  obtain ⟨hnan, hno⟩ := fdiv_nearestOrOverflow ha hb hb0
  have hseq : r = f64Div a b := floatResultRel_eq_pack_of_res_not_nan hrel hnan
  exact hseq ▸ le_ivNextUp_of_nearestOrOverflow hno (hseq ▸ hf)

private theorem bv64_msb_zero_iff (x : BitVec 64) :
    (x &&& 0x8000000000000000#64) = 0#64 ↔ x.toNat < 2 ^ 63 := by
  constructor
  · intro h0
    by_cases hge : 2 ^ 63 ≤ x.toNat
    · have hs : f64Sign x = true := (f64Sign_iff_ge x).mpr hge
      exact absurd h0 ((f64Sign_iff_mask x).mp hs)
    · omega
  · intro hlt
    by_cases hne : (x &&& 0x8000000000000000#64) ≠ 0#64
    · have hs : f64Sign x = true := (f64Sign_iff_mask x).mpr hne
      have hge := (f64Sign_iff_ge x).mp hs
      omega
    · exact Classical.byContradiction hne

private theorem ivNextDn_ne_pinf (x : BitVec 64) : ivNextDn x ≠ 0x7FF0000000000000#64 := by
  unfold ivNextDn; dsimp only
  by_cases h1 : 0x7FF0000000000000#64 < (x &&& 0x7FFFFFFFFFFFFFFF#64)
  · simp only [h1, ↓reduceIte]; decide
  · simp only [h1, ↓reduceIte]
    have hleAbs : (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≤ 0x7FF0000000000000 := by
      by_cases hgt : (0x7FF0000000000000#64 : BitVec 64).toNat < (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat
      · exact absurd (BitVec.lt_def.mpr hgt) h1
      · simp only [BitVec.toNat_ofNat] at hgt; omega
    rw [f64AbsBits_toNat] at hleAbs
    by_cases h2 : x == 0xFFF0000000000000#64
    · simp only [h2, ↓reduceIte]; rw [beq_iff_eq.mp h2]; decide
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (x &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64
      · simp only [h3, ↓reduceIte]; decide
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        have hneAbs : x.toNat % 2 ^ 63 ≠ 0 := by
          intro h0; apply h3; apply beq_iff_eq.mpr
          apply BitVec.eq_of_toNat_eq; rw [f64AbsBits_toNat, h0]; rfl
        by_cases h4 : (x &&& 0x8000000000000000#64) == 0#64
        · simp only [h4, ↓reduceIte]
          have hlt63 : x.toNat < 2 ^ 63 := (bv64_msb_zero_iff x).mp (beq_iff_eq.mp h4)
          rw [Nat.mod_eq_of_lt hlt63] at hleAbs hneAbs
          intro heq
          have heqN := congrArg BitVec.toNat heq
          rw [BitVec.toNat_sub] at heqN; simp only [BitVec.toNat_ofNat] at heqN
          omega
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          have hge63 : 2 ^ 63 ≤ x.toNat := by
            by_cases hlt : x.toNat < 2 ^ 63
            · exact absurd (beq_iff_eq.mpr ((bv64_msb_zero_iff x).mpr hlt)) h4
            · omega
          have hlt64 := x.isLt
          intro heq
          have heqN := congrArg BitVec.toNat heq
          rw [BitVec.toNat_add] at heqN; simp only [BitVec.toNat_ofNat] at heqN
          omega

private theorem ivNextUp_ne_ninf (x : BitVec 64) : ivNextUp x ≠ 0xFFF0000000000000#64 := by
  unfold ivNextUp; dsimp only
  by_cases h1 : 0x7FF0000000000000#64 < (x &&& 0x7FFFFFFFFFFFFFFF#64)
  · simp only [h1, ↓reduceIte]; decide
  · simp only [h1, ↓reduceIte]
    have hleAbs : (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≤ 0x7FF0000000000000 := by
      by_cases hgt : (0x7FF0000000000000#64 : BitVec 64).toNat < (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat
      · exact absurd (BitVec.lt_def.mpr hgt) h1
      · simp only [BitVec.toNat_ofNat] at hgt; omega
    rw [f64AbsBits_toNat] at hleAbs
    by_cases h2 : x == 0x7FF0000000000000#64
    · simp only [h2, ↓reduceIte]; rw [beq_iff_eq.mp h2]; decide
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (x &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64
      · simp only [h3, ↓reduceIte]; decide
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        have hneAbs : x.toNat % 2 ^ 63 ≠ 0 := by
          intro h0; apply h3; apply beq_iff_eq.mpr
          apply BitVec.eq_of_toNat_eq; rw [f64AbsBits_toNat, h0]; rfl
        by_cases h4 : (x &&& 0x8000000000000000#64) != 0#64
        · simp only [h4, ↓reduceIte]
          have hge63 : 2 ^ 63 ≤ x.toNat := by
            by_cases hlt : x.toNat < 2 ^ 63
            · exact absurd ((bv64_msb_zero_iff x).mpr hlt) (bne_iff_ne.mp h4)
            · omega
          have hlt64 := x.isLt
          by_cases h5 : (x - 1#64) == 0x8000000000000000#64
          · simp only [h5, ↓reduceIte]; decide
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            intro heq
            have heqN := congrArg BitVec.toNat heq
            rw [BitVec.toNat_sub] at heqN; simp only [BitVec.toNat_ofNat] at heqN
            omega
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          have hlt63 : x.toNat < 2 ^ 63 := by
            by_cases hlt : x.toNat < 2 ^ 63
            · exact hlt
            · exfalso; apply h4; apply bne_iff_ne.mpr
              intro h0; exact hlt ((bv64_msb_zero_iff x).mp h0)
          rw [Nat.mod_eq_of_lt hlt63] at hleAbs
          intro heq
          have heqN := congrArg BitVec.toNat heq
          rw [BitVec.toNat_add] at heqN; simp only [BitVec.toNat_ofNat] at heqN
          omega

private theorem unpack_ne_pinf_of_ne {b : BitVec 64} (hne : b ≠ 0x7FF0000000000000#64) :
    unpackFloat .d b ≠ .infinity .positive := by
  intro hu
  apply hne
  have hcmp : fcmpLeaf .eq .d b 0x7FF0000000000000#64 = true := by
    unfold fcmpLeaf; rw [hu, unpack_pinf]; rfl
  exact (fcmpLeaf_eq_pinf_iff b).mp hcmp

private theorem unpack_ne_ninf_of_ne {b : BitVec 64} (hne : b ≠ 0xFFF0000000000000#64) :
    unpackFloat .d b ≠ .infinity .negative := by
  intro hu
  apply hne
  have hnf : f64IsFinite b = false := by
    rw [Bool.eq_false_iff]; intro hf
    rw [f64IsFinite_iff_isFinite, hu] at hf; cases hf
  have hnan : isFloatNaN .d b = false := by unfold isFloatNaN; rw [hu]; rfl
  have hexp2047 : f64Exp b = 2047 := by
    have hge : 2047 ≤ f64Exp b := by
      by_cases hlt : f64Exp b < 2047
      · exact absurd ((f64IsFinite_iff_exp_lt b).mpr hlt) (by rw [hnf]; decide)
      · omega
    have hle : f64Exp b < 2048 := by
      unfold f64Exp; rw [BitVec.toNat_and]
      have := Nat.and_le_right (n := (b >>> 52).toNat) (m := (0x7FF#64 : BitVec 64).toNat)
      have h7 : (0x7FF#64 : BitVec 64).toNat = 2047 := rfl
      omega
    omega
  have hmant0 : f64Mant b = 0 := by
    have hnotgt : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) := fun h => by
      have := (f64IsNaN_iff b).mpr h; rw [hnan] at this; cases this
    have hexp := f64AbsBits_eq_exp_mant b
    have hle : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≤ 0x7FF0000000000000 := by
      by_cases hgt : (0x7FF0000000000000#64 : BitVec 64).toNat < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat
      · exact absurd (BitVec.lt_def.mpr hgt) hnotgt
      · simp only [BitVec.toNat_ofNat] at hgt; omega
    omega
  have habsEq : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = 2047 * 2 ^ 52 := by
    rw [f64AbsBits_eq_exp_mant, hexp2047, hmant0]
  have hlt64 := b.isLt
  rw [f64AbsBits_toNat] at habsEq
  by_cases hlt : b.toNat < 2 ^ 63
  · exfalso
    have hpi : b = 0x7FF0000000000000#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [Nat.mod_eq_of_lt hlt] at habsEq; exact habsEq
    rw [hpi, unpack_pinf] at hu; cases hu
  · apply BitVec.eq_of_toNat_eq
    have hmod : b.toNat % 2 ^ 63 = b.toNat - 2 ^ 63 := by omega
    rw [hmod] at habsEq
    change b.toNat = 2 ^ 63 + 2047 * 2 ^ 52
    omega

private theorem unpack_pos_of_valRat_pos {a : BitVec 64}
    (ha : f64IsFinite a = true) (hpos : 0 < f64ValRat a) :
    ∃ m e hm, unpackFloat .d a = .finite .positive m e hm := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
  cases hu : unpackFloat .d a with
  | notANumber | infinity _ => rw [hu] at hfa; cases hfa
  | zero s =>
    rw [hu] at hva; simp only [unpackedToRat?, Option.some.injEq] at hva; grind
  | finite s m e hm =>
    rw [hu] at hva; simp only [unpackedToRat?, Option.some.injEq] at hva
    cases s with
    | positive => exact ⟨m, e, hm, rfl⟩
    | negative =>
      exfalso
      have hmPos : (0 : Rat) < (m : Rat) := by
        have h1 : (1 : Rat) ≤ (m : Rat) := Rat.natCast_le_natCast.mpr hm; grind
      have hePos := pow2Z_pos e
      have hprod := rat_mul_pos hmPos hePos
      unfold signRat at hva; grind

private theorem f64IsFinite_operands_of_nextUp_sub {a b r : BitVec 64}
    (hrel : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextUp r) = true)
    (haNe : a ≠ 0xFFF0000000000000#64) (hbNe : b ≠ 0x7FF0000000000000#64) :
    f64IsFinite a = true ∧ f64IsFinite b = true := by
  rw [f64IsFinite_iff_isFinite a, f64IsFinite_iff_isFinite b]
  have hna : unpackFloat .d a ≠ .infinity .negative := unpack_ne_ninf_of_ne haNe
  have hnb : unpackFloat .d b ≠ .infinity .positive := unpack_ne_pinf_of_ne hbNe
  cases hua : unpackFloat .d a with
  | notANumber =>
    rw [hua] at hrel; unfold UnpackedFloat.sub floatResultRel at hrel
    rw [f64IsFinite_ivNextUp_false_of_nan hrel] at hf; cases hf
  | infinity sa =>
    cases sa with
    | negative => exact absurd hua hna
    | positive =>
      cases hub : unpackFloat .d b with
      | notANumber =>
        rw [hua, hub] at hrel; unfold UnpackedFloat.sub floatResultRel at hrel
        rw [f64IsFinite_ivNextUp_false_of_nan hrel] at hf; cases hf
      | infinity sb =>
        cases sb with
        | positive => exact absurd hub hnb
        | negative =>
          rw [hua, hub] at hrel
          have hpi : r = 0x7FF0000000000000#64 :=
            floatResultRel_eq_pack_of_res_not_nan hrel (by unfold UnpackedFloat.sub; rfl)
          rw [hpi] at hf; exact absurd hf (by decide)
      | zero _ | finite _ _ _ _ =>
        rw [hua, hub] at hrel
        have hpi : r = 0x7FF0000000000000#64 :=
          floatResultRel_eq_pack_of_res_not_nan hrel (by unfold UnpackedFloat.sub; rfl)
        rw [hpi] at hf; exact absurd hf (by decide)
  | zero _ | finite _ _ _ _ =>
    cases hub : unpackFloat .d b with
    | notANumber =>
      rw [hua, hub] at hrel; unfold UnpackedFloat.sub floatResultRel at hrel
      rw [f64IsFinite_ivNextUp_false_of_nan hrel] at hf; cases hf
    | infinity sb =>
      cases sb with
      | positive => exact absurd hub hnb
      | negative =>
        rw [hua, hub] at hrel
        have hpi : r = 0x7FF0000000000000#64 :=
          floatResultRel_eq_pack_of_res_not_nan hrel (by unfold UnpackedFloat.sub; rfl)
        rw [hpi] at hf; exact absurd hf (by decide)
    | zero _ | finite _ _ _ _ => exact ⟨rfl, rfl⟩

private theorem f64IsFinite_rhs_of_nextDn_pos_mul {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (haPos : 0 < f64ValRat a)
    (hrel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextDn r) = true) (hbNe : b ≠ 0x7FF0000000000000#64) :
    f64IsFinite b = true := by
  obtain ⟨m, e, hm, hua⟩ := unpack_pos_of_valRat_pos ha haPos
  have hnb : unpackFloat .d b ≠ .infinity .positive := unpack_ne_pinf_of_ne hbNe
  rw [f64IsFinite_iff_isFinite b]
  cases hub : unpackFloat .d b with
  | notANumber =>
    rw [hua, hub] at hrel; unfold UnpackedFloat.mul floatResultRel at hrel
    rw [f64IsFinite_ivNextDn_false_of_nan hrel] at hf; cases hf
  | infinity sb =>
    cases sb with
    | positive => exact absurd hub hnb
    | negative =>
      rw [hua, hub] at hrel
      have hni : r = 0xFFF0000000000000#64 :=
        floatResultRel_eq_pack_of_res_not_nan hrel (by unfold UnpackedFloat.mul; rfl)
      rw [hni] at hf; exact absurd hf (by decide)
  | zero _ | finite _ _ _ _ => rfl

private theorem f64IsFinite_lhs_of_nextUp_pos_div {a b r : BitVec 64}
    (hb : f64IsFinite b = true) (hbPos : 0 < f64ValRat b)
    (hrel : floatResultRel .d (UnpackedFloat.div .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextUp r) = true) (haNe : a ≠ 0xFFF0000000000000#64) :
    f64IsFinite a = true := by
  obtain ⟨m, e, hm, hub⟩ := unpack_pos_of_valRat_pos hb hbPos
  have hna : unpackFloat .d a ≠ .infinity .negative := unpack_ne_ninf_of_ne haNe
  rw [f64IsFinite_iff_isFinite a]
  cases hua : unpackFloat .d a with
  | notANumber =>
    rw [hua, hub] at hrel; unfold UnpackedFloat.div floatResultRel at hrel
    rw [f64IsFinite_ivNextUp_false_of_nan hrel] at hf; cases hf
  | infinity sa =>
    cases sa with
    | negative => exact absurd hua hna
    | positive =>
      rw [hua, hub] at hrel
      have hpi : r = 0x7FF0000000000000#64 :=
        floatResultRel_eq_pack_of_res_not_nan hrel (by unfold UnpackedFloat.div; rfl)
      rw [hpi] at hf; exact absurd hf (by decide)
  | zero _ | finite _ _ _ _ => rfl

public theorem loSat_of_fcmpLe {loBit bj : BitVec 64} {loOpt : Option Rat}
    (hdec : decodeLoBound loBit = some loOpt) (hbF : f64IsFinite bj = true)
    (hle : fcmpLeaf .le .d loBit bj = true) : loSat loOpt (f64ValRat bj) := by
  unfold decodeLoBound at hdec
  by_cases hf : f64IsFinite loBit = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    rw [← hdec]; exact (fcmpLeaf_eq_rat_le hf hbF).mp hle
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · cases hdec; trivial
    · cases hdec

public theorem hiSat_of_fcmpLe {hiBit bj : BitVec 64} {hiOpt : Option Rat}
    (hdec : decodeHiBound hiBit = some hiOpt) (hbF : f64IsFinite bj = true)
    (hle : fcmpLeaf .le .d bj hiBit = true) : hiSat hiOpt (f64ValRat bj) := by
  unfold decodeHiBound at hdec
  by_cases hf : f64IsFinite hiBit = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    rw [← hdec]; exact (fcmpLeaf_eq_rat_le hbF hf).mp hle
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · cases hdec; trivial
    · cases hdec

public theorem fcmpLe_of_loSat {loBit bj : BitVec 64} {loOpt : Option Rat}
    (hdec : decodeLoBound loBit = some loOpt) (hbF : f64IsFinite bj = true)
    (hsat : loSat loOpt (f64ValRat bj)) : fcmpLeaf .le .d loBit bj = true := by
  unfold decodeLoBound at hdec
  by_cases hf : f64IsFinite loBit = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    rw [← hdec] at hsat; exact (fcmpLeaf_eq_rat_le hf hbF).mpr hsat
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · rename_i hni
      rw [beq_iff_eq.mp hni]
      exact fcmpLeaf_ninf_le hbF
    · cases hdec

public theorem fcmpLe_of_hiSat {hiBit bj : BitVec 64} {hiOpt : Option Rat}
    (hdec : decodeHiBound hiBit = some hiOpt) (hbF : f64IsFinite bj = true)
    (hsat : hiSat hiOpt (f64ValRat bj)) : fcmpLeaf .le .d bj hiBit = true := by
  unfold decodeHiBound at hdec
  by_cases hf : f64IsFinite hiBit = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    rw [← hdec] at hsat; exact (fcmpLeaf_eq_rat_le hbF hf).mpr hsat
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · rename_i hpi
      rw [beq_iff_eq.mp hpi]
      exact fcmpLeaf_le_pinf hbF
    · cases hdec

public theorem f64IsFinite_pinf_false : f64IsFinite 0x7FF0000000000000#64 = false := by decide
public theorem f64IsFinite_half : f64IsFinite 0x3FE0000000000000#64 = true := by decide
public theorem f64IsFinite_two : f64IsFinite 0x4000000000000000#64 = true := by decide

public theorem pow2Z_12_eq : pow2Z 12 = 4096 := by
  change pow2Z ((12 : Nat) : Int) = _; rw [pow2Z_ofNat_eq 12]; decide
public theorem pow2Z_20_eq : pow2Z 20 = 1048576 := by
  change pow2Z ((20 : Nat) : Int) = _; rw [pow2Z_ofNat_eq 20]; decide
public theorem pow2Z_15_eq : pow2Z 15 = 32768 := by
  change pow2Z ((15 : Nat) : Int) = _; rw [pow2Z_ofNat_eq 15]; decide
public theorem pow2Z_neg4_eq : pow2Z (-4) = 1 / 16 := by
  have h1 : pow2Z (-4) * pow2Z 4 = 1 := by rw [← pow2Z_add]; rfl
  rw [pow2Z_4_eq] at h1; grind
public theorem pow2Z_neg5_eq : pow2Z (-5) = 1 / 32 := by
  have h1 : pow2Z (-5) * pow2Z 5 = 1 := by rw [← pow2Z_add]; rfl
  rw [pow2Z_5_eq] at h1; grind

private theorem u64_nn : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
private theorem eta64_nn : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem pow2Z_nn (k : Int) : (0 : Rat) ≤ pow2Z k := Rat.le_of_lt (pow2Z_pos k)
private theorem rat_half_pos : (0 : Rat) < 1 / 2 := pow2Z_neg_one ▸ pow2Z_pos (-1)
private theorem rat_half_nn : (0 : Rat) ≤ 1 / 2 := Rat.le_of_lt rat_half_pos
private theorem rat_3_2_nn : (0 : Rat) ≤ 3 / 2 := by grind
private theorem mul_u64_nn (c : Rat) (hc : 0 ≤ c) : 0 ≤ c * u64 :=
  Rat.mul_nonneg hc u64_nn
private theorem mul_eta64_nn (c : Rat) (hc : 0 ≤ c) : 0 ≤ c * eta64 :=
  Rat.mul_nonneg hc eta64_nn
private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem ratSq_abs (x : Rat) : ratSq x.abs = ratSq x := by
  unfold ratSq; rw [rat_abs_eq]; split <;> grind

private theorem ratSq_le_of_abs_le {x b : Rat} (h : x.abs ≤ b) : ratSq x ≤ ratSq b := by
  rw [← ratSq_abs]; exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) h h

private theorem pow2Z_step_mul (k m : Int) (h : k + 1 = m) :
    pow2Z m = 2 * pow2Z k := h ▸ pow2Z_add_one k

private theorem pow2Z_4u_le : 4 * u64 ≤ 1 / 16 := by
  rw [four_u64_eq, ← pow2Z_neg4_eq]; exact pow2Z_le_of_le (by decide)

private theorem pow2Z_8u_le : 8 * u64 ≤ pow2Z (-50) := by
  have h4 := four_u64_eq
  have h50 : pow2Z (-50) = 2 * pow2Z (-51) := pow2Z_step_mul (-51) (-50) (by decide)
  grind

private theorem pow2Z_32u_le : 32 * u64 ≤ pow2Z (-48) := by
  rw [← pow2Z_5_eq]; unfold u64; rw [← pow2Z_add]; exact Rat.le_refl

private theorem pow2Z_16u_le : 16 * u64 ≤ pow2Z (-49) := by
  rw [← pow2Z_4_eq]; unfold u64; rw [← pow2Z_add]; exact Rat.le_refl

private theorem pow2Z_8e_le : 8 * eta64 ≤ pow2Z (-1072) := by
  have h4 := four_eta64_eq
  have h72 : pow2Z (-1072) = 2 * pow2Z (-1073) := pow2Z_step_mul (-1073) (-1072) (by decide)
  grind

private theorem pow2Z_20e_le (k : Int) (hk : (-1069 : Int) ≤ k) : 20 * eta64 ≤ pow2Z k := by
  have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) eta64_nn
    (by rw [pow2Z_5_eq]; decide : (20 : Rat) ≤ pow2Z 5) eta64_le_pow2Z (c := -1069) (by decide)
  exact Rat.le_trans h1 (pow2Z_le_of_le hk)

private theorem pow2Z_add_20e_le (k : Int) (hk : (-1069 : Int) ≤ k) :
    pow2Z k + 20 * eta64 ≤ pow2Z (k + 1) := by
  have h20 := pow2Z_20e_le k hk
  rw [pow2Z_step_mul k (k + 1) rfl]; grind

private theorem rat_le_of_half_add {x y k : Int} {a b : Rat}
    (ha : a ≤ (3 / 2) * pow2Z k) (hb : b ≤ pow2Z x) (hx : x ≤ k - 1) (hy : k + 1 = y) :
    a + b ≤ pow2Z y := by
  have h1 : pow2Z x ≤ pow2Z (k - 1) := pow2Z_le_of_le hx
  have h2 : pow2Z k = 2 * pow2Z (k - 1) := pow2Z_step_mul (k - 1) k (Int.sub_add_cancel k 1)
  have h3 : pow2Z y = 2 * pow2Z k := pow2Z_step_mul k y hy
  rw [h3]; grind

private theorem l1_mul_abs_eq (a b x : Rat) :
    (if 0 < x then a else b) * x.abs = a * ratPosPart x + b * ratNegPart x := by
  unfold ratPosPart ratNegPart; rw [rat_abs_eq]; split <;> split <;> grind

private theorem wp_blocks_get_here {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ts : List Ty} {ss : List (List Ty)}
    {b : Tup Val ts → Expr Val Cont rs} {bs : Blocks Val Cont rs ss}
    {xs : Tup Val ts} (h : wp Γ Q X (b xs) m) :
    wp Γ Q X ((Blocks.cons b bs).get Member.here xs) m := h

private theorem rat_abs_le_max_of_mem {x lo hi : Rat} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    x.abs ≤ if lo.abs > hi.abs then lo.abs else hi.abs := by
  rw [rat_abs_eq x, rat_abs_eq lo, rat_abs_eq hi]; split <;> split <;> split <;> grind

private theorem rat_abs_le_add_of_bounds {x y d : Rat} (h1 : x - d ≤ y) (h2 : y ≤ x + d) :
    y.abs ≤ x.abs + d := by
  rw [rat_abs_le_iff, rat_abs_eq x]; split <;> grind

private theorem boxFeas_abs_le {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {β : RVec P.p} (hβ : P.BoxFeas β) (q : Fin P.p) : (β q).abs ≤ R.M_β := by
  have hq := hβ q; rw [hlo q, hhi q] at hq
  have hloB := (R.hbox q).1; have hhiB := (R.hbox q).2
  rw [rat_abs_le_iff] at hloB hhiB ⊢
  exact ⟨Rat.le_trans hloB.1 hq.1, Rat.le_trans hq.2 hhiB.2⟩

public theorem finSum_abs_le {k : Nat} (f : Fin k → Rat) :
    (finSum f).abs ≤ finSum (fun i => (f i).abs) := by
  rw [rat_abs_le_iff]
  constructor
  · have hneg : -finSum (fun i => (f i).abs) = finSum (fun i => -(f i).abs) := by
      have h1 : finSum (fun i => -(f i).abs) = (-1) * finSum (fun i => (f i).abs) := by
        rw [← finSum_mul_left]; exact finSum_congr fun i => by grind
      grind
    rw [hneg]
    exact finSum_le fun i => ((rat_abs_le_iff (x := f i) (b := (f i).abs)).mp Rat.le_refl).1
  · exact finSum_le fun i => ((rat_abs_le_iff (x := f i) (b := (f i).abs)).mp Rat.le_refl).2

public theorem leaf_primal_res_partial_abs {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {β : RVec P.p} (hβ : P.BoxFeas β) (i : Fin P.n) (k : Nat) (hk : k ≤ P.p) :
    (P.y i - rangeSum 0 k (fun q => P.X i q * β q)).abs ≤ R.M_r := by
  have hsum : (rangeSum 0 k (fun q => P.X i q * β q)).abs ≤ (P.p : Rat) * R.M_X * R.M_β := by
    have h1 := finSum_abs_le (fun q : Fin P.p =>
      if 0 ≤ q.val ∧ q.val < k then P.X i q * β q else 0)
    have h2 : finSum (fun q : Fin P.p =>
        (if 0 ≤ q.val ∧ q.val < k then P.X i q * β q else 0).abs) ≤
        finSum (fun _ : Fin P.p => R.M_X * R.M_β) := by
      refine finSum_le fun q => ?_
      by_cases hqk : 0 ≤ q.val ∧ q.val < k
      · simp only [hqk.1, hqk.2, and_self, ↓reduceIte, rat_abs_mul]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i q) (boxFeas_abs_le hβ q)
      · simp only [hqk, ↓reduceIte]
        have : (0 : Rat).abs = 0 := by decide
        rw [this]; exact Rat.mul_nonneg R.hMX R.hMβ
    rw [finSum_const] at h2
    exact Rat.le_trans h1 (by grind)
  have htri : (P.y i - rangeSum 0 k (fun q => P.X i q * β q)).abs ≤
      (P.y i).abs + (rangeSum 0 k (fun q => P.X i q * β q)).abs := by
    have h := rat_abs_add_le (P.y i) (-(rangeSum 0 k (fun q => P.X i q * β q)))
    have heq : P.y i + -(rangeSum 0 k (fun q => P.X i q * β q)) =
        P.y i - rangeSum 0 k (fun q => P.X i q * β q) := by grind
    rw [heq, rat_abs_neg] at h; exact h
  have hy : (P.y i).abs ≤ R.M_y := R.hy i; unfold BwenBoxRegime.M_r; have _ := hk; grind

public theorem leaf_primal_prod_abs {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {β : RVec P.p} (hβ : P.BoxFeas β) (i : Fin P.n) (j : Fin P.p) :
    (P.X i j * β j).abs ≤ R.M_r := by
  have h1 : (P.X i j * β j).abs ≤ R.M_X * R.M_β := by
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (boxFeas_abs_le hβ j)
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr R.hDims.2.2.1
  have h2 := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.mul_nonneg R.hMX R.hMβ)
  unfold BwenBoxRegime.M_r; have := R.hMy; grind

private theorem res_abs_le_Mr {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {β : RVec P.p} (hβ : P.BoxFeas β) (i : Fin P.n) : (P.res β i).abs ≤ R.M_r := by
  have h := leaf_primal_res_partial_abs (R := R) hβ i P.p (Nat.le_refl P.p)
  have heq : P.y i - rangeSum 0 P.p (fun q => P.X i q * β q) = P.res β i := by
    unfold UnifiedProb.res vecSub UnifiedProb.matVec rangeSum
    congr 1; exact finSum_congr fun q => by
      have : 0 ≤ q.val ∧ q.val < P.p := ⟨Nat.zero_le _, q.isLt⟩; simp [this]
  rwa [heq] at h

private theorem primal_res_err_bounds {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    (hL0 : L0ValidProb P lam0) :
    let Δr := l0LeafPrimalResErr R
    0 ≤ Δr ∧ Δr ≤ (1 / 16) * R.M_r + pow2Z (-1057) ∧
    R.M_r + Δr ≤ pow2Z 414 ∧ ratSq (R.M_r + Δr) ≤ pow2Z 828 := by
  intro Δr
  have hMr413 : R.M_r ≤ pow2Z 413 := (l0_regime_pow2_bounds R hL0.2.2.1).1
  have hpLe : (P.p : Rat) ≤ pow2Z 12 := pow2Z_12_eq ▸ Rat.natCast_le_natCast.mpr hL0.2.2.1
  have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
  have h20pu : (P.p : Rat) * (20 * u64) ≤ 1 / 16 := by
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) u64_nn h20 u64_le_pow2Z
      (c := -48) (by decide)
    have h2 := pow2Z_mul_le Rat.natCast_nonneg (mul_u64_nn 20 (by decide)) hpLe h1
      (c := -36) (by decide)
    exact Rat.le_trans h2 (pow2Z_neg4_eq ▸ pow2Z_le_of_le (by decide))
  have h20pe : (P.p : Rat) * (20 * eta64) ≤ pow2Z (-1057) := by
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) eta64_nn h20 eta64_le_pow2Z
      (c := -1070) (by decide)
    exact pow2Z_mul_le Rat.natCast_nonneg (mul_eta64_nn 20 (by decide)) hpLe h1
      (c := -1057) (by decide)
  have hΔrNN : 0 ≤ Δr := by
    dsimp only [Δr, l0LeafPrimalResErr]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg
      (Rat.mul_nonneg (mul_u64_nn 20 (by decide)) R.M_r_nonneg) (mul_eta64_nn 20 (by decide)))
  have hΔrLe : Δr ≤ (1 / 16) * R.M_r + pow2Z (-1057) := by
    dsimp only [Δr, l0LeafPrimalResErr]
    have hm := Rat.mul_le_mul_of_nonneg_right h20pu R.M_r_nonneg; grind
  have hMrΔ414 : R.M_r + Δr ≤ pow2Z 414 := by
    have h1 : R.M_r + (1 / 16) * R.M_r ≤ (3 / 2) * pow2Z 413 := by
      have := R.M_r_nonneg; have := pow2Z_pos 413; grind
    have h2 := rat_le_of_half_add h1 Rat.le_refl (x := -1057) (k := 413) (y := 414)
      (by decide) rfl
    grind
  have hMrΔNN : 0 ≤ R.M_r + Δr := Rat.add_nonneg R.M_r_nonneg hΔrNN
  exact ⟨hΔrNN, hΔrLe, hMrΔ414,
    pow2Z_mul_le hMrΔNN hMrΔNN hMrΔ414 hMrΔ414 (c := 828) (by decide)⟩

private theorem fit_row_err_small_alg {Mr Δr : Rat} (hMr : 0 ≤ Mr) (hΔ : 0 ≤ Δr)
    (hΔLe : Δr ≤ (1 / 16) * Mr + pow2Z (-1057)) :
    2 * Mr * Δr + ratSq Δr + 4 * u64 * ratSq (Mr + Δr) + 4 * eta64 ≤
      (1 / 3) * ratSq (Mr + Δr) + 5 * eta64 := by
  have hMrSqLe : ratSq Mr ≤ ratSq (Mr + Δr) :=
    rat_mul_le_mul hMr hMr (by grind) (by grind)
  have hamgm : 2 * Mr * pow2Z (-1057) ≤ (1 / 8) * ratSq Mr + 8 * ratSq (pow2Z (-1057)) := by
    have hsq := ratSq_nonneg (Mr / 2 - 4 * pow2Z (-1057)); unfold ratSq at *; grind
  have hΔsq : ratSq Δr ≤ (1 / 128) * ratSq Mr + 2 * ratSq (pow2Z (-1057)) := by
    have h1 := rat_mul_le_mul hΔ hΔ hΔLe hΔLe
    have h2 := ratSq_nonneg ((1 / 16) * Mr - pow2Z (-1057)); unfold ratSq at *; grind
  have hc2Eta : 10 * ratSq (pow2Z (-1057)) ≤ eta64 := by
    have h1 : ratSq (pow2Z (-1057)) = pow2Z (-2114) := by unfold ratSq; rw [← pow2Z_add]; rfl
    rw [h1]
    have h2 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 10) (pow2Z_nn (-2114))
      (by rw [pow2Z_4_eq]; decide) Rat.le_refl (c := -2110) (by decide)
    unfold eta64; exact Rat.le_trans h2 (pow2Z_le_of_le (by decide))
  have h2MrΔ : 2 * Mr * Δr ≤ (1 / 8) * ratSq Mr + 2 * Mr * pow2Z (-1057) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hΔLe (by grind : 0 ≤ 2 * Mr)
    unfold ratSq; grind
  have h4uR2 := Rat.mul_le_mul_of_nonneg_right pow2Z_4u_le (ratSq_nonneg (Mr + Δr))
  have := ratSq_nonneg Mr; have := ratSq_nonneg (Mr + Δr); grind

private theorem fit_sum_le_alg {n i : Nat} {r2Max fitRowErr fitHi r2Val prevSum curSq : Rat}
    (hi : i < n) (hMfNN : 0 ≤ (n : Rat) * r2Max) (hfrNN : 0 ≤ fitRowErr)
    (hPrevU : fitHi ≤
      prevSum + (i : Rat) * (fitRowErr + (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)))
    (hr2T : r2Val ≤ curSq + fitRowErr)
    (hExLe : prevSum + curSq ≤ (n : Rat) * r2Max)
    (hFRSmall : fitRowErr ≤ (1 / 3) * r2Max + 5 * eta64)
    (h8nu : (n : Rat) * (8 * u64) ≤ 1 / 16)
    (h13ne : (n : Rat) * (13 * eta64) ≤ pow2Z (-1050)) :
    fitHi + r2Val ≤ (3 / 2) * ((n : Rat) * r2Max) + pow2Z (-1050) := by
  have hi1 : ((i + 1 : Nat) : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hi
  have hi0 : (i : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt hi)
  have hcast : ((i + 1 : Nat) : Rat) = (i : Rat) + 1 := by simp [Rat.natCast_add]
  have haddNN : 0 ≤ 8 * u64 * ((n : Rat) * r2Max) + 8 * eta64 :=
    Rat.add_nonneg (Rat.mul_nonneg (mul_u64_nn 8 (by decide)) hMfNN) (mul_eta64_nn 8 (by decide))
  have h1 := Rat.mul_le_mul_of_nonneg_right hi1 hfrNN
  have h2 := Rat.mul_le_mul_of_nonneg_right hi0 haddNN
  have h3 := Rat.mul_le_mul_of_nonneg_left hFRSmall (Rat.natCast_nonneg (a := n))
  have h4 := Rat.mul_le_mul_of_nonneg_right h8nu hMfNN
  grind

private theorem penCoord_bounds {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0) (hReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {β : RVec P.p} (hβ : P.BoxFeas β) (q : Fin P.p) :
    0 ≤ P.penCoord q (β q) + (if β q = 0 then 0 else lam0 q) ∧
    P.penCoord q (β q) + (if β q = 0 then 0 else lam0 q) ≤ l0LeafCoordPenMax R M_lam0 := by
  have hlamNN : 0 ≤ P.lamPos q ∧ 0 ≤ P.lamNeg q := R.hlamNN q
  have hlamHi : P.lamPos q ≤ R.M_lam ∧ P.lamNeg q ≤ R.M_lam := R.hlam q
  have hrhoHi : P.rho q ≤ R.M_ρ := R.hrhoHi q
  have hqa := boxFeas_abs_le (R := R) hβ q; have hqaB := rat_abs_le_iff.mp hqa
  have hl1 : 0 ≤ P.lamPos q * ratPosPart (β q) + P.lamNeg q * ratNegPart (β q) ∧
      P.lamPos q * ratPosPart (β q) + P.lamNeg q * ratNegPart (β q) ≤ R.M_lam * R.M_β := by
    unfold ratPosPart ratNegPart
    by_cases hpos : 0 ≤ β q
    · have h1 := rat_mul_le_mul hlamNN.1 hpos hlamHi.1 hqaB.2
      have h0 := Rat.mul_nonneg hlamNN.1 hpos
      split <;> split <;> grind
    · have hneg : 0 ≤ -β q := by grind
      have h1 := rat_mul_le_mul hlamNN.2 hneg hlamHi.2 (by grind : -β q ≤ R.M_β)
      have h0 := Rat.mul_nonneg hlamNN.2 hneg
      split <;> split <;> grind
  have hqNN : 0 ≤ (P.rho q / 2) * ratSq (β q) :=
    Rat.mul_nonneg (rat_div_nonneg (P.hrho q) (by decide)) (ratSq_nonneg _)
  have hqLe : (P.rho q / 2) * ratSq (β q) ≤ (1 / 2) * R.M_ρ * ratSq R.M_β := by
    have h1 := rat_mul_le_mul (P.hrho q) (ratSq_nonneg (β q)) hrhoHi (ratSq_le_of_abs_le hqa)
    grind
  have hl0q := hReg.2.2 q; have hl0NN := (hL0.2.2.2 q).2.2; have hMlam0NN := hReg.1
  unfold UnifiedProb.penCoord l0LeafCoordPenMax; split <;> grind

private theorem mPen1_bounds {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0) :
    0 ≤ l0LeafCoordPenMax R M_lam0 ∧ l0LeafCoordPenMax R M_lam0 ≤ pow2Z 602 := by
  unfold l0LeafCoordPenMax
  have h1 := pow2Z_mul_le R.hMlam R.hMβ R.hNoOverflow.2.2.2.1 R.hNoOverflow.2.2.1
    (c := 400) (by decide)
  have h2a := pow2Z_mul_le R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1
    (c := 400) (by decide)
  have h2b := pow2Z_mul_le R.hMρ (ratSq_nonneg _) R.hNoOverflow.2.2.2.2.1 h2a
    (c := 600) (by decide)
  have h2 : (1 / 2) * R.M_ρ * ratSq R.M_β ≤ pow2Z 600 := by have := pow2Z_pos 600; grind
  have h12 := pow2Z_sum_le h1 h2 (k := 600) (c := 601) (by decide) (by decide) (by decide)
  have hnn : 0 ≤ R.M_lam * R.M_β + (1 / 2) * R.M_ρ * ratSq R.M_β + M_lam0 :=
    Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg R.hMlam R.hMβ)
      (Rat.mul_nonneg (Rat.mul_nonneg rat_half_nn R.hMρ) (ratSq_nonneg _))) hReg.1
  exact ⟨hnn, pow2Z_sum_le h12 hReg.2.1 (k := 601) (c := 602) (by decide) (by decide) (by decide)⟩

/-- Pure step for row `i` of `bwen_l0_vsolv_leaf_primal_upper`: bounds `r2_i` and `fit_hi`
under `L0CompleteRegime` (even when `R.M_r = 0`, using AM-GM). -/
public theorem leaf_primal_fit_row_step {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (_hReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {β : RVec P.p} (hβ : P.BoxFeas β) (i : Fin P.n)
    {fitHi rLo rHi rR2 rFit : BitVec 64}
    (hfitF : f64IsFinite fitHi = true)
    (hrLoF : f64IsFinite rLo = true) (hrHiF : f64IsFinite rHi = true)
    (hrLoLo : P.res β i - l0LeafPrimalResErr R ≤ f64ValRat rLo)
    (hrLoHi : f64ValRat rLo ≤ P.res β i)
    (hrHiLo : P.res β i ≤ f64ValRat rHi)
    (hrHiHi : f64ValRat rHi ≤ P.res β i + l0LeafPrimalResErr R)
    (hR2 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (let aLo := rLo &&& 0x7FFFFFFFFFFFFFFF#64
                       let aHi := rHi &&& 0x7FFFFFFFFFFFFFFF#64
                       if fcmpLeaf .gt .d aLo aHi then aLo else aHi))
      (unpackFloat .d (let aLo := rLo &&& 0x7FFFFFFFFFFFFFFF#64
                       let aHi := rHi &&& 0x7FFFFFFFFFFFFFFF#64
                       if fcmpLeaf .gt .d aLo aHi then aLo else aHi))) rR2)
    (hFit : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d fitHi)
      (unpackFloat .d (ivNextUp rR2))) rFit)
    (hPrevL : rangeSum 0 i.val (fun k => ratSq (P.res β k)) ≤ f64ValRat fitHi)
    (hPrevU :
      let Δr := l0LeafPrimalResErr R
      let r2Max := ratSq (R.M_r + Δr)
      let fitRowErr := 2 * R.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
      f64ValRat fitHi ≤ rangeSum 0 i.val (fun k => ratSq (P.res β k)) +
        (i.val : Rat) * (fitRowErr + (8 * u64 * ((P.n : Rat) * r2Max) + 8 * eta64))) :
    let Δr := l0LeafPrimalResErr R
    let r2Max := ratSq (R.M_r + Δr)
    let fitRowErr := 2 * R.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
    f64IsFinite (ivNextUp rR2) = true ∧ f64IsFinite (ivNextUp rFit) = true ∧
    rangeSum 0 (i.val + 1) (fun k => ratSq (P.res β k)) ≤ f64ValRat (ivNextUp rFit) ∧
    f64ValRat (ivNextUp rFit) ≤ rangeSum 0 (i.val + 1) (fun k => ratSq (P.res β k)) +
      ((i.val + 1 : Nat) : Rat) *
        (fitRowErr + (8 * u64 * ((P.n : Rat) * r2Max) + 8 * eta64)) := by
  intro Δr r2Max fitRowErr
  have ⟨hΔrNN, hΔrLe, _, hr2Max828⟩ := primal_res_err_bounds (R := R) hL0
  have hnLe20 : (P.n : Rat) ≤ pow2Z 20 := pow2Z_20_eq ▸ Rat.natCast_le_natCast.mpr R.hDims.2.1
  have hResAbs : (P.res β i).abs ≤ R.M_r := res_abs_le_Mr (R := R) hβ i
  let aLo := rLo &&& 0x7FFFFFFFFFFFFFFF#64
  let aHi := rHi &&& 0x7FFFFFFFFFFFFFFF#64
  let rAbs := if fcmpLeaf .gt .d aLo aHi then aLo else aHi
  have haLoF : f64IsFinite aLo = true := by rw [f64IsFinite_fabs]; exact hrLoF
  have haHiF : f64IsFinite aHi = true := by rw [f64IsFinite_fabs]; exact hrHiF
  have hrAbsF : f64IsFinite rAbs = true := by dsimp only [rAbs]; split <;> assumption
  have hrAbsEq : f64ValRat rAbs =
      if (f64ValRat rLo).abs > (f64ValRat rHi).abs then (f64ValRat rLo).abs
      else (f64ValRat rHi).abs := by
    have hloV := f64ValRat_fabs rLo; have hhiV := f64ValRat_fabs rHi
    dsimp only [rAbs]; split
    · rename_i hgt
      have h := (fcmpLeaf_eq_rat_gt haLoF haHiF).mp hgt; rw [hloV, hhiV] at h
      rw [hloV, ite_eq_left h]
    · rename_i hngt
      have hle : ¬((f64ValRat rLo).abs > (f64ValRat rHi).abs) := fun hgt => by
        rw [← hloV, ← hhiV] at hgt
        exact hngt ((fcmpLeaf_eq_rat_gt haLoF haHiF).mpr hgt)
      rw [hhiV, ite_eq_right hle]
  have hrAbsGe : (P.res β i).abs ≤ f64ValRat rAbs := by
    rw [hrAbsEq]; exact rat_abs_le_max_of_mem hrLoHi hrHiLo
  have hrAbsLe : f64ValRat rAbs ≤ (P.res β i).abs + Δr := by
    rw [hrAbsEq]; split
    · exact rat_abs_le_add_of_bounds hrLoLo (Rat.le_trans hrLoHi (by grind))
    · exact rat_abs_le_add_of_bounds (Rat.le_trans (by grind) hrHiLo) hrHiHi
  have hrAbsNN : 0 ≤ f64ValRat rAbs := Rat.le_trans (rat_abs_nonneg _) hrAbsGe
  have hrAbsSqLe : ratSq (f64ValRat rAbs) ≤ r2Max :=
    rat_mul_le_mul hrAbsNN hrAbsNN (Rat.le_trans hrAbsLe (Rat.add_le_add_right.mpr hResAbs))
      (Rat.le_trans hrAbsLe (Rat.add_le_add_right.mpr hResAbs))
  have hrAbsSqBd : (f64ValRat rAbs * f64ValRat rAbs).abs ≤ pow2Z 828 := by
    rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hrAbsNN hrAbsNN)]
    exact Rat.le_trans hrAbsSqLe hr2Max828
  have ⟨hr2F, hr2Lo, hr2Hi⟩ :=
    ivNextUp_fmul_tight hrAbsF hrAbsF hR2 (Rat.le_trans hrAbsSqBd (pow2Z_le_of_le (by decide)))
  rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hrAbsNN hrAbsNN)] at hr2Hi
  have hResSqLe : ratSq (P.res β i) ≤ f64ValRat (ivNextUp rR2) :=
    Rat.le_trans (ratSq_le_of_abs_le hrAbsGe) hr2Lo
  have hr2Tight : f64ValRat (ivNextUp rR2) ≤ ratSq (P.res β i) + fitRowErr := by
    have hsqExp : ratSq (f64ValRat rAbs) ≤ ratSq (P.res β i) + 2 * R.M_r * Δr + ratSq Δr := by
      have h1 := rat_mul_le_mul hrAbsNN hrAbsNN hrAbsLe hrAbsLe
      have h2 := ratSq_abs (P.res β i)
      have h3 := Rat.mul_le_mul_of_nonneg_right hResAbs
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) hΔrNN)
      unfold ratSq at *; grind
    have h4u := Rat.mul_le_mul_of_nonneg_left hrAbsSqLe (mul_u64_nn 4 (by decide))
    dsimp only [fitRowErr]; unfold ratSq at *; grind
  have hFitRowSmall : fitRowErr ≤ (1 / 3) * r2Max + 5 * eta64 :=
    fit_row_err_small_alg R.M_r_nonneg hΔrNN hΔrLe
  let Mf := (P.n : Rat) * r2Max
  have hMfNN : 0 ≤ Mf := Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _)
  have hMf848 : Mf ≤ pow2Z 848 :=
    pow2Z_mul_le Rat.natCast_nonneg (ratSq_nonneg _) hnLe20 hr2Max828 (c := 848) (by decide)
  have hStepSplit : rangeSum 0 (i.val + 1) (fun k => ratSq (P.res β k)) =
      rangeSum 0 i.val (fun k => ratSq (P.res β k)) + ratSq (P.res β i) :=
    rangeSum_step (Nat.zero_le _) i.isLt (fun k => ratSq (P.res β k))
  have hExactLe : rangeSum 0 (i.val + 1) (fun k => ratSq (P.res β k)) ≤ Mf := by
    have h1 : rangeSum 0 (i.val + 1) (fun k => ratSq (P.res β k)) ≤
        finSum (fun _ : Fin P.n => r2Max) := by
      unfold rangeSum; refine finSum_le fun k => ?_
      split
      · exact ratSq_le_of_abs_le (Rat.le_trans (res_abs_le_Mr (R := R) hβ k) (by grind))
      · exact ratSq_nonneg _
    rwa [finSum_const] at h1
  have h8nu : (P.n : Rat) * (8 * u64) ≤ 1 / 16 :=
    Rat.le_trans (pow2Z_mul_le Rat.natCast_nonneg (mul_u64_nn 8 (by decide)) hnLe20 pow2Z_8u_le
      (c := -30) (by decide)) (pow2Z_neg4_eq ▸ pow2Z_le_of_le (by decide))
  have h13ne : (P.n : Rat) * (13 * eta64) ≤ pow2Z (-1050) := by
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 13) eta64_nn
      (by rw [pow2Z_4_eq]; decide) eta64_le_pow2Z (c := -1070) (by decide)
    exact pow2Z_mul_le Rat.natCast_nonneg (mul_eta64_nn 13 (by decide)) hnLe20 h1
      (c := -1050) (by decide)
  have hfrNN : 0 ≤ fitRowErr := Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) R.M_r_nonneg) hΔrNN) (ratSq_nonneg _))
    (Rat.mul_nonneg (mul_u64_nn 4 (by decide)) (ratSq_nonneg _))) (mul_eta64_nn 4 (by decide))
  have hSumLe : f64ValRat fitHi + f64ValRat (ivNextUp rR2) ≤ (3 / 2) * Mf + pow2Z (-1050) :=
    fit_sum_le_alg i.isLt hMfNN hfrNN hPrevU hr2Tight (hStepSplit ▸ hExactLe)
      hFitRowSmall h8nu h13ne
  have hSumNN : 0 ≤ f64ValRat fitHi + f64ValRat (ivNextUp rR2) :=
    Rat.add_nonneg (Rat.le_trans
      (finSum_nonneg fun _ => by split; exact ratSq_nonneg _; exact Rat.le_refl) hPrevL)
      (Rat.le_trans (ratSq_nonneg _) hResSqLe)
  have hSum849 : (3 / 2) * Mf + pow2Z (-1050) ≤ pow2Z 849 :=
    rat_le_of_half_add (Rat.mul_le_mul_of_nonneg_left hMf848 rat_3_2_nn) Rat.le_refl
      (x := -1050) (k := 848) (y := 849) (by decide) rfl
  have hSumAbs : (f64ValRat fitHi + f64ValRat (ivNextUp rR2)).abs ≤ pow2Z 849 := by
    rw [rat_abs_eq, ite_eq_left hSumNN]; exact Rat.le_trans hSumLe hSum849
  have ⟨hupF, hupL, hupU⟩ :=
    ivNextUp_fadd_tight hfitF hr2F hFit (Rat.le_trans hSumAbs (pow2Z_le_of_le (by decide)))
  rw [rat_abs_eq, ite_eq_left hSumNN] at hupU
  have h4uSum : 4 * u64 * (f64ValRat fitHi + f64ValRat (ivNextUp rR2)) + 4 * eta64 ≤
      8 * u64 * Mf + 8 * eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hSumLe (mul_u64_nn 4 (by decide))
    have h2 : 4 * u64 * pow2Z (-1050) ≤ eta64 := by
      rw [four_u64_eq, ← pow2Z_add]; unfold eta64; exact pow2Z_le_of_le (by decide)
    have h3 := Rat.mul_nonneg u64_nn hMfNN; have := eta64_nn; grind
  have hcast : ((i.val + 1 : Nat) : Rat) = (i.val : Rat) + 1 := by simp [Rat.natCast_add]
  refine ⟨hr2F, hupF, ?_, ?_⟩
  · rw [hStepSplit]; exact Rat.le_trans (rat_add_le_add hPrevL hResSqLe) hupL
  · rw [hStepSplit, hcast]; grind

private theorem quad_coord_tight_alg {ρ Mρ Mpen1 b2 rb2 q sqB : Rat}
    (hρ0 : 0 ≤ ρ) (hρHi : ρ ≤ Mρ) (hMρ0 : 0 ≤ Mρ) (hsq0 : 0 ≤ sqB) (hρb2Le : ρ * sqB ≤ 2 * Mpen1)
    (hb2Hi : b2 ≤ sqB + 4 * u64 * sqB + 4 * eta64)
    (hrb2Hi : rb2 ≤ ρ * b2 + 4 * u64 * (ρ * b2) + 4 * eta64)
    (hqHi : q ≤ (1 / 2) * rb2 + 4 * u64 * ((1 / 2) * rb2) + 4 * eta64) :
    q ≤ (ρ / 2) * sqB + 16 * u64 * Mpen1 + (3 * Mρ + 7) * eta64 := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hb2Hi hρ0
  have hr := Rat.mul_le_mul_of_nonneg_right hρHi (mul_eta64_nn 4 (by decide))
  have h2 : ρ * b2 ≤ ρ * sqB + 4 * u64 * (ρ * sqB) + 4 * Mρ * eta64 := by grind
  have hρb0 := Rat.mul_nonneg hρ0 hsq0
  have hRe0 := Rat.mul_nonneg hMρ0 eta64_nn
  have hm1 := Rat.mul_le_mul_of_nonneg_left h2 (mul_u64_nn 4 (by decide))
  have huρb0 := Rat.mul_nonneg u64_nn hρb0
  have ha1 := Rat.mul_le_mul_of_nonneg_right pow2Z_4u_le
    (Rat.mul_nonneg (mul_u64_nn 4 (by decide)) hρb0)
  have hb1 := Rat.mul_le_mul_of_nonneg_right pow2Z_4u_le
    (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) hRe0)
  have hrb2T : rb2 ≤ ρ * sqB + 9 * u64 * (ρ * sqB) + (5 * Mρ + 4) * eta64 := by grind
  have hm2 := Rat.mul_le_mul_of_nonneg_left hrb2T (mul_u64_nn 2 (by decide))
  have h10u : 10 * u64 ≤ 1 / 2 := by have := pow2Z_4u_le; have := u64_nn; grind
  have ha2 := Rat.mul_le_mul_of_nonneg_right
    (show 9 * u64 ≤ 1 / 2 by have := pow2Z_4u_le; have := u64_nn; grind)
    (Rat.mul_nonneg (mul_u64_nn 2 (by decide)) hρb0)
  have hb2 := Rat.mul_le_mul_of_nonneg_right h10u hRe0
  have hc2 := Rat.mul_le_mul_of_nonneg_right
    (show 8 * u64 ≤ 1 by have := pow2Z_4u_le; have := u64_nn; grind) eta64_nn
  have h5 := Rat.mul_le_mul_of_nonneg_left hρb2Le (mul_u64_nn 8 (by decide))
  have h6 := Rat.mul_nonneg u64_nn hρb0; have := eta64_nn; grind

/-- Tight quadratic-term bound for `q_hi = ivNextUp(0.5 * ivNextUp(rho_j * ivNextUp(bj^2)))`. -/
private theorem leaf_primal_quad_coord_tight {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    {β : RVec P.p} (j : Fin P.p)
    {bjW rhoW rB2 rRb2 rQ : BitVec 64}
    (hbjF : f64IsFinite bjW = true) (hbjEq : f64ValRat bjW = β j)
    (hrhoF : f64IsFinite rhoW = true) (hrhoEq : f64ValRat rhoW = P.rho j)
    (hB2 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d bjW)
      (unpackFloat .d bjW)) rB2)
    (hRb2 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d rhoW)
      (unpackFloat .d (ivNextUp rB2))) rRb2)
    (hQ : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d (ivNextUp rRb2))) rQ)
    (hβabsJ : (β j).abs ≤ R.M_β)
    (hCoordLeJ : P.penCoord j (β j) + (if β j = 0 then 0 else lam0 j) ≤
      l0LeafCoordPenMax R M_lam0) :
    let M_pen1 := l0LeafCoordPenMax R M_lam0
    f64IsFinite (ivNextUp rQ) = true ∧
    0 ≤ f64ValRat (ivNextUp rQ) ∧
    (P.rho j / 2) * ratSq (β j) ≤ f64ValRat (ivNextUp rQ) ∧
    f64ValRat (ivNextUp rQ) ≤
      (P.rho j / 2) * ratSq (β j) + 16 * u64 * M_pen1 + (3 * R.M_ρ + 7) * eta64 := by
  intro M_pen1
  have hMβb := R.hNoOverflow.2.2.1; have hMρb := R.hNoOverflow.2.2.2.2.1
  have hbjSqNN : 0 ≤ β j * β j := ratSq_nonneg (β j)
  have hbjSq400 : ratSq (β j) ≤ pow2Z 400 := Rat.le_trans (ratSq_le_of_abs_le hβabsJ)
    (pow2Z_mul_le R.hMβ R.hMβ hMβb hMβb (c := 400) (by decide))
  have hb2Bd : (f64ValRat bjW * f64ValRat bjW).abs ≤ pow2Z 400 := by
    rw [hbjEq, rat_abs_eq, ite_eq_left hbjSqNN]; exact hbjSq400
  have ⟨hb2F, hb2Lo, hb2Hi⟩ :=
    ivNextUp_fmul_tight hbjF hbjF hB2 (Rat.le_trans hb2Bd (pow2Z_le_of_le (by decide)))
  rw [hbjEq] at hb2Lo hb2Hi; rw [rat_abs_eq, ite_eq_left hbjSqNN] at hb2Hi
  have hb2NN : 0 ≤ f64ValRat (ivNextUp rB2) := Rat.le_trans hbjSqNN hb2Lo
  have hb2Le401 : f64ValRat (ivNextUp rB2) ≤ pow2Z 401 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hbjSq400
      (Rat.add_nonneg (by decide : (0 : Rat) ≤ 1) (mul_u64_nn 4 (by decide)))
    have h4u := Rat.mul_le_mul_of_nonneg_right pow2Z_4u_le (pow2Z_nn 400)
    have h3 : f64ValRat (ivNextUp rB2) ≤ (3 / 2) * pow2Z 400 + 4 * eta64 := by
      unfold ratSq at h1; have := pow2Z_pos 400; grind
    exact Rat.le_trans h3 (rat_le_of_half_add Rat.le_refl (four_eta64_eq ▸ Rat.le_refl)
      (x := -1073) (k := 400) (y := 401) (by decide) rfl)
  have hrb2NN : 0 ≤ f64ValRat rhoW * f64ValRat (ivNextUp rB2) :=
    Rat.mul_nonneg (hrhoEq ▸ P.hrho j) hb2NN
  have hrb2Le601 : P.rho j * f64ValRat (ivNextUp rB2) ≤ pow2Z 601 :=
    pow2Z_mul_le (P.hrho j) hb2NN (Rat.le_trans (R.hrhoHi j) hMρb) hb2Le401 (c := 601) (by decide)
  have hrb2Bd : (f64ValRat rhoW * f64ValRat (ivNextUp rB2)).abs ≤ pow2Z 601 := by
    rw [rat_abs_eq, ite_eq_left hrb2NN, hrhoEq]; exact hrb2Le601
  have ⟨hrb2F, hrb2Lo, hrb2Hi⟩ :=
    ivNextUp_fmul_tight hrhoF hb2F hRb2 (Rat.le_trans hrb2Bd (pow2Z_le_of_le (by decide)))
  rw [hrhoEq] at hrb2Lo; rw [rat_abs_eq, ite_eq_left hrb2NN, hrhoEq] at hrb2Hi
  have hrb2NN' : 0 ≤ f64ValRat (ivNextUp rRb2) := Rat.le_trans (hrhoEq ▸ hrb2NN) hrb2Lo
  have hrb2Le602 : f64ValRat (ivNextUp rRb2) ≤ pow2Z 602 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hrb2Le601
      (Rat.add_nonneg (by decide : (0 : Rat) ≤ 1) (mul_u64_nn 4 (by decide)))
    have h4u := Rat.mul_le_mul_of_nonneg_right pow2Z_4u_le (pow2Z_nn 601)
    have h3 : f64ValRat (ivNextUp rRb2) ≤ (3 / 2) * pow2Z 601 + 4 * eta64 := by
      have := pow2Z_pos 601; grind
    exact Rat.le_trans h3 (rat_le_of_half_add Rat.le_refl (four_eta64_eq ▸ Rat.le_refl)
      (x := -1073) (k := 601) (y := 602) (by decide) rfl)
  have hqNN : 0 ≤ f64ValRat 0x3FE0000000000000#64 * f64ValRat (ivNextUp rRb2) := by
    rw [f64ValRat_half]; exact Rat.mul_nonneg rat_half_nn hrb2NN'
  have hqBd : (f64ValRat 0x3FE0000000000000#64 * f64ValRat (ivNextUp rRb2)).abs ≤ pow2Z 602 := by
    rw [rat_abs_eq, ite_eq_left hqNN, f64ValRat_half]; have := pow2Z_pos 602; grind
  have ⟨hqF, hqLo, hqHi⟩ :=
    ivNextUp_fmul_tight f64IsFinite_half hrb2F hQ (Rat.le_trans hqBd (pow2Z_le_of_le (by decide)))
  rw [f64ValRat_half] at hqLo; rw [rat_abs_eq, ite_eq_left hqNN, f64ValRat_half] at hqHi
  have hqExactLe : (P.rho j / 2) * ratSq (β j) ≤ f64ValRat (ivNextUp rQ) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hb2Lo (P.hrho j); unfold ratSq at *; grind
  have hρb2Le : P.rho j * ratSq (β j) ≤ 2 * M_pen1 := by
    have hlamNNj := R.hlamNN j
    have hl1 : 0 ≤ P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j) :=
      Rat.add_nonneg (Rat.mul_nonneg hlamNNj.1 (by unfold ratPosPart; split <;> grind))
        (Rat.mul_nonneg hlamNNj.2 (by unfold ratNegPart; split <;> grind))
    have hl0NN := (hL0.2.2.2 j).2.2
    unfold UnifiedProb.penCoord at hCoordLeJ; split at hCoordLeJ <;> grind
  have hqTight := quad_coord_tight_alg (P.hrho j) (R.hrhoHi j) R.hMρ
    (ratSq_nonneg _) hρb2Le hb2Hi hrb2Hi hqHi
  rw [f64ValRat_half] at hqNN
  exact ⟨hqF, Rat.le_trans hqNN hqLo, hqExactLe, hqTight⟩

private theorem pen_add_cap_err_alg {p : Nat} {pM Mρ s : Rat}
    (hp4096 : p ≤ 4096) (hpM614 : pM ≤ pow2Z 614) (hMρ0 : 0 ≤ Mρ) (hMρb : Mρ ≤ pow2Z 200)
    (hsLe : s ≤ (5 / 4) * pM + (4 * (p : Rat) + 4) * Mρ * eta64 + pow2Z (-1053)) :
    s ≤ pow2Z 616 ∧
    4 * u64 * s + 4 * eta64 ≤ 5 * u64 * pM + (1 / 3) * Mρ * eta64 + (13 / 3) * eta64 := by
  let rhoCap := (4 * (p : Rat) + 4) * Mρ * eta64
  have h15 : 4 * (p : Rat) + 4 ≤ pow2Z 15 := by
    rw [pow2Z_15_eq]; have := Rat.natCast_le_natCast.mpr hp4096; grind
  have hp4NN : 0 ≤ 4 * (p : Rat) + 4 :=
    Rat.add_nonneg (Rat.mul_nonneg (by decide) (Rat.natCast_nonneg (a := p))) (by decide)
  have hrhoCapBd : rhoCap ≤ pow2Z (-858) := by
    have h2 := pow2Z_mul_le hp4NN hMρ0 h15 hMρb (c := 215) (by decide)
    exact pow2Z_mul_le (Rat.mul_nonneg hp4NN hMρ0) eta64_nn h2 eta64_le_pow2Z
      (c := -858) (by decide)
  have h616 : (5 / 4) * pM + rhoCap + pow2Z (-1053) ≤ pow2Z 616 := by
    have h2 := pow2Z_sum_le hrhoCapBd (Rat.le_refl (a := pow2Z (-1053))) (k := -858) (c := -857)
      (by decide) (by decide) (by decide)
    have h3 := Rat.le_trans h2 (pow2Z_le_of_le (by decide : (-857 : Int) ≤ 614))
    have h615 : pow2Z 615 = 2 * pow2Z 614 := pow2Z_step_mul 614 615 (by decide)
    have h616' : pow2Z 616 = 2 * pow2Z 615 := pow2Z_step_mul 615 616 (by decide)
    have := pow2Z_pos 614; grind
  have h4uRho : 4 * u64 * rhoCap ≤ (1 / 3) * Mρ * eta64 := by
    have h4u51 : 4 * u64 ≤ pow2Z (-51) := by rw [four_u64_eq]; exact Rat.le_refl
    have h2 := pow2Z_mul_le (mul_u64_nn 4 (by decide)) hp4NN h4u51 h15 (c := -36) (by decide)
    have h1 : 4 * u64 * (4 * (p : Rat) + 4) ≤ 1 / 3 :=
      Rat.le_trans h2 (Rat.le_trans (pow2Z_le_of_le (by decide : (-36 : Int) ≤ -2))
        (by rw [pow2Z_neg2_eq]; grind))
    have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.mul_nonneg hMρ0 eta64_nn)
    dsimp only [rhoCap]; grind
  have h4uE : 4 * u64 * pow2Z (-1053) ≤ (1 / 3) * eta64 := by
    rw [four_u64_eq, ← pow2Z_add]
    have ha : pow2Z (-1104) ≤ pow2Z (-1077) := pow2Z_le_of_le (by decide)
    have a1 : pow2Z (-1075) = 2 * pow2Z (-1076) := pow2Z_step_mul (-1076) (-1075) (by decide)
    have a2 : pow2Z (-1076) = 2 * pow2Z (-1077) := pow2Z_step_mul (-1077) (-1076) (by decide)
    unfold eta64; have := pow2Z_pos (-1077); grind
  have hmul := Rat.mul_le_mul_of_nonneg_left hsLe (mul_u64_nn 4 (by decide))
  exact ⟨Rat.le_trans hsLe h616, by dsimp only [rhoCap] at h4uRho; grind⟩

/-- Pure step for a nonzero coordinate `j` in the penalty loop of
`bwen_l0_vsolv_leaf_primal_upper`. -/
public theorem leaf_primal_pen_coord_step {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {β : RVec P.p} (hβ : P.BoxFeas β) (j : Fin P.p)
    {penHi bjW lamW rhoW lam0W rL1 rPen1 rB2 rRb2 rQ rPen2 rPen3 : BitVec 64}
    (hpenF : f64IsFinite penHi = true)
    (hbjF : f64IsFinite bjW = true) (hbjEq : f64ValRat bjW = β j) (hbjNe : β j ≠ 0)
    (hlamF : f64IsFinite lamW = true)
    (hlamEq : f64ValRat lamW = if 0 < β j then P.lamPos j else P.lamNeg j)
    (hrhoF : f64IsFinite rhoW = true) (hrhoEq : f64ValRat rhoW = P.rho j)
    (hl0F : f64IsFinite lam0W = true) (hl0Eq : f64ValRat lam0W = lam0 j)
    (hL1 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d lamW)
      (unpackFloat .d (if 0 < β j then bjW else bjW ^^^ 0x8000000000000000#64))) rL1)
    (hPen1 : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d penHi)
      (unpackFloat .d (ivNextUp rL1))) rPen1)
    (hB2 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d bjW)
      (unpackFloat .d bjW)) rB2)
    (hRb2 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d rhoW)
      (unpackFloat .d (ivNextUp rB2))) rRb2)
    (hQ : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d (ivNextUp rRb2))) rQ)
    (hPen2 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (ivNextUp rPen1)) (unpackFloat .d (ivNextUp rQ))) rPen2)
    (hPen3 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (ivNextUp rPen2)) (unpackFloat .d lam0W)) rPen3)
    (hPrevL : rangeSum 0 j.val (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) ≤
      f64ValRat penHi)
    (hPrevU :
      let M_pen1 := l0LeafCoordPenMax R M_lam0
      let penCoordErr := 32 * u64 * M_pen1 + (32 + 4 * R.M_ρ) * eta64
      let penStepErr := penCoordErr + 16 * u64 * ((P.p : Rat) * M_pen1) + 16 * eta64
      f64ValRat penHi ≤
        rangeSum 0 j.val (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) +
          (j.val : Rat) * penStepErr) :
    let M_pen1 := l0LeafCoordPenMax R M_lam0
    let penCoordErr := 32 * u64 * M_pen1 + (32 + 4 * R.M_ρ) * eta64
    let penStepErr := penCoordErr + 16 * u64 * ((P.p : Rat) * M_pen1) + 16 * eta64
    f64IsFinite (ivNextUp rPen3) = true ∧
    rangeSum 0 (j.val + 1) (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) ≤
      f64ValRat (ivNextUp rPen3) ∧
    f64ValRat (ivNextUp rPen3) ≤
      rangeSum 0 (j.val + 1) (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) +
        ((j.val + 1 : Nat) : Rat) * penStepErr := by
  intro M_pen1 penCoordErr penStepErr
  have hpLe4096 : (P.p : Rat) ≤ pow2Z 12 := pow2Z_12_eq ▸ Rat.natCast_le_natCast.mpr hL0.2.2.1
  have hCoordLe := fun q => penCoord_bounds hL0 hReg hβ q
  have ⟨hMpen1NN, hMpen1Bd⟩ := mPen1_bounds hReg
  -- 1. `l1_j`
  let abW := if 0 < β j then bjW else bjW ^^^ 0x8000000000000000#64
  have habF : f64IsFinite abW = true := by
    dsimp only [abW]; split; exact hbjF; rw [f64IsFinite_fneg]; exact hbjF
  have habEq : f64ValRat abW = (β j).abs := by
    dsimp only [abW]; split
    · rename_i hp; rw [hbjEq, rat_abs_eq, ite_eq_left (Rat.le_of_lt hp)]
    · rw [f64ValRat_neg, hbjEq, rat_abs_eq]; split <;> grind
  have hl1Exact : f64ValRat lamW * f64ValRat abW =
      P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j) := by
    rw [hlamEq, habEq]; exact l1_mul_abs_eq (P.lamPos j) (P.lamNeg j) (β j)
  have hl1NN : 0 ≤ f64ValRat lamW * f64ValRat abW := by
    rw [hlamEq, habEq]; split
    · exact Rat.mul_nonneg (R.hlamNN j).1 (rat_abs_nonneg _)
    · exact Rat.mul_nonneg (R.hlamNN j).2 (rat_abs_nonneg _)
  have hl1LeM : f64ValRat lamW * f64ValRat abW ≤ M_pen1 := by
    have h1 := (hCoordLe j).2
    have hqNN : 0 ≤ (P.rho j / 2) * ratSq (β j) :=
      Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide)) (ratSq_nonneg _)
    have hl0NN := (hL0.2.2.2 j).2.2
    rw [hl1Exact]; unfold UnifiedProb.penCoord at h1; split at h1 <;> grind
  have hl1Bd : (f64ValRat lamW * f64ValRat abW).abs ≤ pow2Z 602 := by
    rw [rat_abs_eq, ite_eq_left hl1NN]; exact Rat.le_trans hl1LeM hMpen1Bd
  have ⟨hl1F, hl1Lo, hl1Hi⟩ :=
    ivNextUp_fmul_tight hlamF habF hL1 (Rat.le_trans hl1Bd (pow2Z_le_of_le (by decide)))
  rw [rat_abs_eq, ite_eq_left hl1NN] at hl1Hi
  have hl1HiM : f64ValRat (ivNextUp rL1) ≤
      (P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j)) +
        4 * u64 * M_pen1 + 4 * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hl1LeM (mul_u64_nn 4 (by decide))
    rw [hl1Exact] at hl1Hi hm; grind
  -- 2. `q_hi`
  have ⟨hqF, hqValNN, hqExactLe, hqTight⟩ :=
    leaf_primal_quad_coord_tight hL0 j hbjF hbjEq hrhoF hrhoEq hB2 hRb2 hQ
      (boxFeas_abs_le (R := R) hβ j) (hCoordLe j).2
  -- 3. Bound the 3 additions (`pen1`, `pen2`, `pen3`) against `S_cap`
  let pM := (P.p : Rat) * M_pen1
  have hpMNN : 0 ≤ pM := Rat.mul_nonneg Rat.natCast_nonneg hMpen1NN
  have hpMBd : pM ≤ pow2Z 614 :=
    pow2Z_mul_le Rat.natCast_nonneg hMpen1NN hpLe4096 hMpen1Bd (c := 614) (by decide)
  have hStep :
      rangeSum 0 (j.val + 1) (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) =
      rangeSum 0 j.val (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) +
      (P.penCoord j (β j) + lam0 j) := by
    rw [rangeSum_step (Nat.zero_le _) j.isLt]; simp [hbjNe]
  have hPrevRangeLe :
      rangeSum 0 j.val (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) +
      (P.penCoord j (β j) + lam0 j) ≤ pM := by
    rw [← hStep]
    have h1 : rangeSum 0 (j.val + 1) (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) ≤
        finSum (fun _ : Fin P.p => M_pen1) := by
      unfold rangeSum; refine finSum_le fun q => ?_; split; exact (hCoordLe q).2; exact hMpen1NN
    rwa [finSum_const] at h1
  let rhoCap := (4 * (P.p : Rat) + 4) * R.M_ρ * eta64
  have hjStepBound : (j.val : Rat) * penStepErr ≤
      (1 / 8) * pM + 4 * (P.p : Rat) * R.M_ρ * eta64 + pow2Z (-1056) := by
    have hjLe : (j.val : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt j.isLt)
    have hpsNN : 0 ≤ penStepErr := Rat.add_nonneg (Rat.add_nonneg
      (Rat.add_nonneg (Rat.mul_nonneg (mul_u64_nn 32 (by decide)) hMpen1NN)
        (Rat.mul_nonneg (by have := R.hMρ; grind) eta64_nn))
      (Rat.mul_nonneg (mul_u64_nn 16 (by decide)) hpMNN)) (mul_eta64_nn 16 (by decide))
    have h1 := Rat.mul_le_mul_of_nonneg_right hjLe hpsNN
    have h32 : 32 * u64 ≤ 1 / 16 :=
      Rat.le_trans pow2Z_32u_le (pow2Z_neg4_eq ▸ pow2Z_le_of_le (by decide : (-48 : Int) ≤ -4))
    have h16pu : (P.p : Rat) * (16 * u64) ≤ 1 / 16 :=
      Rat.le_trans (pow2Z_mul_le Rat.natCast_nonneg (mul_u64_nn 16 (by decide))
        hpLe4096 pow2Z_16u_le
        (c := -37) (by decide)) (pow2Z_neg4_eq ▸ pow2Z_le_of_le (by decide : (-37 : Int) ≤ -4))
    have h48pe : (P.p : Rat) * (48 * eta64) ≤ pow2Z (-1056) := by
      have h48 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 48) eta64_nn
        (by rw [pow2Z_6_eq]; decide) eta64_le_pow2Z (c := -1068) (by decide)
      exact pow2Z_mul_le Rat.natCast_nonneg (mul_eta64_nn 48 (by decide)) hpLe4096 h48
        (c := -1056) (by decide)
    have h2 := Rat.mul_le_mul_of_nonneg_right h32 hpMNN
    have h3 := Rat.mul_le_mul_of_nonneg_right h16pu hpMNN
    dsimp only [penStepErr, penCoordErr, pM] at h1 h2 h3 ⊢; grind
  have h20uM : 20 * u64 * M_pen1 ≤ (1 / 16) * pM := by
    have hmp : M_pen1 ≤ pM := by
      have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr R.hDims.2.2.1) hMpen1NN
      dsimp only [pM]; grind
    have h20 : 20 * u64 ≤ 1 / 16 := by
      have : 32 * u64 ≤ 1 / 16 :=
        Rat.le_trans pow2Z_32u_le (pow2Z_neg4_eq ▸ pow2Z_le_of_le (by decide : (-48 : Int) ≤ -4))
      have := u64_nn; grind
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hmp (mul_u64_nn 20 (by decide)))
      (Rat.mul_le_mul_of_nonneg_right h20 hpMNN)
  have h10u : 10 * u64 * pM ≤ (1 / 32) * pM := by
    have : 10 * u64 ≤ 1 / 32 := by
      have : 16 * u64 ≤ 1 / 32 :=
        Rat.le_trans pow2Z_16u_le (pow2Z_neg5_eq ▸ pow2Z_le_of_le (by decide : (-49 : Int) ≤ -5))
      have := u64_nn; grind
    exact Rat.mul_le_mul_of_nonneg_right this hpMNN
  have hAddCapErr : ∀ s : Rat, s ≤ (5 / 4) * pM + rhoCap + pow2Z (-1053) →
      s ≤ pow2Z 616 ∧
      4 * u64 * s + 4 * eta64 ≤ 5 * u64 * pM + (1 / 3) * R.M_ρ * eta64 + (13 / 3) * eta64 :=
    fun _ hs => pen_add_cap_err_alg hL0.2.2.1 hpMBd R.hMρ R.hNoOverflow.2.2.2.2.1 hs
  have hPenNN : 0 ≤ f64ValRat penHi :=
    Rat.le_trans (finSum_nonneg fun q => by split; exact (hCoordLe q).1; exact Rat.le_refl) hPrevL
  have hl1ValNN : 0 ≤ f64ValRat (ivNextUp rL1) := Rat.le_trans hl1NN hl1Lo
  have hl0ValNN : 0 ≤ f64ValRat lam0W := hl0Eq ▸ (hL0.2.2.2 j).2.2
  have h1056 := pow2Z_add_20e_le (-1056) (by decide)
  have h1055 := pow2Z_add_20e_le (-1055) (by decide)
  have h1054 := pow2Z_add_20e_le (-1054) (by decide)
  have hpenJ : P.penCoord j (β j) =
      P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j) +
      (P.rho j / 2) * ratSq (β j) := rfl
  have hpenBd : f64ValRat penHi ≤
      rangeSum 0 j.val (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) +
        (1 / 8) * pM + 4 * (P.p : Rat) * R.M_ρ * eta64 + pow2Z (-1056) := by
    have := Rat.le_trans hPrevU (Rat.add_le_add_left.mpr hjStepBound); grind
  have hρ0 := Rat.mul_nonneg R.hMρ eta64_nn; have hu0 := Rat.mul_nonneg u64_nn hMpen1NN
  have hpMu := Rat.mul_nonneg u64_nn hpMNN; have he0 := eta64_nn
  have hq0 : 0 ≤ (P.rho j / 2) * ratSq (β j) :=
    Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)
  have hl00 : 0 ≤ lam0 j := (hL0.2.2.2 j).2.2
  -- Addition 1: `pen1 = ivNextUp (penHi + l1_j)`
  have hS1NN : 0 ≤ f64ValRat penHi + f64ValRat (ivNextUp rL1) := Rat.add_nonneg hPenNN hl1ValNN
  have hS1Le : f64ValRat penHi + f64ValRat (ivNextUp rL1) ≤
      (5 / 4) * pM + rhoCap + pow2Z (-1053) := by dsimp only [rhoCap]; grind
  have ⟨hS1Bd, hS1Err⟩ := hAddCapErr _ hS1Le
  have ⟨hp1F, hp1Lo, hp1Hi⟩ := ivNextUp_fadd_tight hpenF hl1F hPen1
    (by rw [rat_abs_eq, ite_eq_left hS1NN]; exact Rat.le_trans hS1Bd (pow2Z_le_of_le (by decide)))
  rw [rat_abs_eq, ite_eq_left hS1NN] at hp1Hi
  have hp1Step : f64ValRat (ivNextUp rPen1) ≤ f64ValRat penHi + f64ValRat (ivNextUp rL1) +
      (5 * u64 * pM + (1 / 3) * R.M_ρ * eta64 + (13 / 3) * eta64) := by grind
  -- Addition 2: `pen2 = ivNextUp (pen1 + q_hi)`
  have hS2NN : 0 ≤ f64ValRat (ivNextUp rPen1) + f64ValRat (ivNextUp rQ) :=
    Rat.add_nonneg (Rat.le_trans hS1NN hp1Lo) hqValNN
  have hS2Le : f64ValRat (ivNextUp rPen1) + f64ValRat (ivNextUp rQ) ≤
      (5 / 4) * pM + rhoCap + pow2Z (-1053) := by dsimp only [rhoCap]; grind
  have ⟨hS2Bd, hS2Err⟩ := hAddCapErr _ hS2Le
  have ⟨hp2F, hp2Lo, hp2Hi⟩ := ivNextUp_fadd_tight hp1F hqF hPen2
    (by rw [rat_abs_eq, ite_eq_left hS2NN]; exact Rat.le_trans hS2Bd (pow2Z_le_of_le (by decide)))
  rw [rat_abs_eq, ite_eq_left hS2NN] at hp2Hi
  have hp2Step : f64ValRat (ivNextUp rPen2) ≤ f64ValRat (ivNextUp rPen1) + f64ValRat (ivNextUp rQ) +
      (5 * u64 * pM + (1 / 3) * R.M_ρ * eta64 + (13 / 3) * eta64) := by grind
  -- Addition 3: `pen3 = ivNextUp (pen2 + lam0[j])`
  have hS3NN : 0 ≤ f64ValRat (ivNextUp rPen2) + f64ValRat lam0W :=
    Rat.add_nonneg (Rat.le_trans hS2NN hp2Lo) hl0ValNN
  have hS3Le : f64ValRat (ivNextUp rPen2) + f64ValRat lam0W ≤
      (5 / 4) * pM + rhoCap + pow2Z (-1053) := by dsimp only [rhoCap]; rw [hl0Eq]; grind
  have ⟨hS3Bd, hS3Err⟩ := hAddCapErr _ hS3Le
  have ⟨hp3F, hp3Lo, hp3Hi⟩ := ivNextUp_fadd_tight hp2F hl0F hPen3
    (by rw [rat_abs_eq, ite_eq_left hS3NN]; exact Rat.le_trans hS3Bd (pow2Z_le_of_le (by decide)))
  rw [rat_abs_eq, ite_eq_left hS3NN] at hp3Hi
  have hp3Step : f64ValRat (ivNextUp rPen3) ≤ f64ValRat (ivNextUp rPen2) + f64ValRat lam0W +
      (5 * u64 * pM + (1 / 3) * R.M_ρ * eta64 + (13 / 3) * eta64) := by grind
  have hcast : ((j.val + 1 : Nat) : Rat) = (j.val : Rat) + 1 := by simp [Rat.natCast_add]
  refine ⟨hp3F, ?_, ?_⟩
  · rw [hStep, hpenJ]; rw [hl1Exact] at hl1Lo; rw [hl0Eq] at hp3Lo; grind
  · rw [hStep, hcast, hpenJ]; rw [hl0Eq] at hp3Step
    dsimp only [penStepErr, penCoordErr, pM] at hPrevU hp1Step hp2Step hp3Step hpMu ⊢; grind

private theorem final_bounds_alg {n p : Nat} {Mr Δr Mpen1 Mρ : Rat}
    (hnLe : (n : Rat) ≤ pow2Z 20) (hpLe : (p : Rat) ≤ pow2Z 12)
    (hMr0 : 0 ≤ Mr) (hΔ0 : 0 ≤ Δr) (hr2Max828 : ratSq (Mr + Δr) ≤ pow2Z 828)
    (hMpen1NN : 0 ≤ Mpen1) (hMpen1Bd : Mpen1 ≤ pow2Z 602)
    (hMρ0 : 0 ≤ Mρ) (hMρb : Mρ ≤ pow2Z 200) :
    let r2Max := ratSq (Mr + Δr)
    let fitRowErr := 2 * Mr * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
    let fitSumErr := (n : Rat) * fitRowErr + (n : Rat) * (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)
    let M_fit := (n : Rat) * r2Max + fitSumErr
    let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
    let penCoordErr := 32 * u64 * Mpen1 + (32 + 4 * Mρ) * eta64
    let penSumErr := (p : Rat) * (penCoordErr + 16 * u64 * ((p : Rat) * Mpen1) + 16 * eta64)
    0 ≤ fitSumErr ∧ M_fit ≤ pow2Z 850 ∧
    (1 / 2) * M_fit + (p : Rat) * Mpen1 + halfFitErr + penSumErr ≤ pow2Z 855 := by
  intro r2Max fitRowErr fitSumErr M_fit halfFitErr penCoordErr penSumErr
  have hn0 : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have hp0 : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
  have hnrNN : 0 ≤ (n : Rat) * r2Max := Rat.mul_nonneg hn0 (ratSq_nonneg _)
  have hnr : (n : Rat) * r2Max ≤ pow2Z 848 :=
    pow2Z_mul_le hn0 (ratSq_nonneg _) hnLe hr2Max828 (c := 848) (by decide)
  have hfrNN : 0 ≤ fitRowErr := Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hMr0) hΔ0) (ratSq_nonneg _))
    (Rat.mul_nonneg (mul_u64_nn 4 (by decide)) (ratSq_nonneg _))) (mul_eta64_nn 4 (by decide))
  have hfr829 : fitRowErr ≤ pow2Z 829 := by
    have h1 : 2 * Mr * Δr + ratSq Δr ≤ r2Max := by
      have := ratSq_nonneg Mr; unfold r2Max ratSq at *; grind
    have h4u := Rat.mul_le_mul_of_nonneg_right pow2Z_4u_le (ratSq_nonneg (Mr + Δr))
    have h3 : fitRowErr ≤ (3 / 2) * pow2Z 828 + 4 * eta64 := by
      dsimp only [fitRowErr, r2Max] at hr2Max828 ⊢; have := pow2Z_pos 828; grind
    exact Rat.le_trans h3 (rat_le_of_half_add Rat.le_refl (four_eta64_eq ▸ Rat.le_refl)
      (x := -1073) (k := 828) (y := 829) (by decide) rfl)
  have hfs1 : (n : Rat) * fitRowErr ≤ pow2Z 849 :=
    pow2Z_mul_le hn0 hfrNN hnLe hfr829 (c := 849) (by decide)
  have hfs2NN : 0 ≤ 8 * u64 * ((n : Rat) * r2Max) + 8 * eta64 :=
    Rat.add_nonneg (Rat.mul_nonneg (mul_u64_nn 8 (by decide)) hnrNN) (mul_eta64_nn 8 (by decide))
  have hfs2 : (n : Rat) * (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64) ≤ pow2Z 848 := by
    have ha := pow2Z_mul_le (mul_u64_nn 8 (by decide)) hnrNN pow2Z_8u_le hnr (c := 798) (by decide)
    have hb := pow2Z_sum_le ha pow2Z_8e_le (k := 798) (c := 799) (by decide) (by decide) (by decide)
    exact Rat.le_trans (pow2Z_mul_le hn0 hfs2NN hnLe hb (c := 819) (by decide))
      (pow2Z_le_of_le (by decide))
  have hfsNN : 0 ≤ fitSumErr :=
    Rat.add_nonneg (Rat.mul_nonneg hn0 hfrNN) (Rat.mul_nonneg hn0 hfs2NN)
  have hMfit850 : M_fit ≤ pow2Z 850 := by
    have h849 : pow2Z 849 = 2 * pow2Z 848 := pow2Z_step_mul 848 849 (by decide)
    have h850 : pow2Z 850 = 2 * pow2Z 849 := pow2Z_step_mul 849 850 (by decide)
    dsimp only [M_fit, fitSumErr]; grind
  have hpM614 : (p : Rat) * Mpen1 ≤ pow2Z 614 :=
    pow2Z_mul_le hp0 hMpen1NN hpLe hMpen1Bd (c := 614) (by decide)
  have hhh851 : halfFitErr ≤ pow2Z 851 := by
    have hm := Rat.mul_le_mul_of_nonneg_right pow2Z_4u_le
      (Rat.mul_nonneg rat_half_nn (Rat.add_nonneg hnrNN hfsNN))
    have h3 : halfFitErr ≤ (3 / 2) * pow2Z 850 + 4 * eta64 := by
      dsimp only [halfFitErr, M_fit] at hm hMfit850 ⊢; have := pow2Z_pos 850; grind
    exact Rat.le_trans h3 (rat_le_of_half_add Rat.le_refl (four_eta64_eq ▸ Rat.le_refl)
      (x := -1073) (k := 850) (y := 851) (by decide) rfl)
  have hps620 : penSumErr ≤ pow2Z 620 := by
    have ha := pow2Z_mul_le (mul_u64_nn 32 (by decide)) hMpen1NN pow2Z_32u_le hMpen1Bd
      (c := 554) (by decide)
    have hρ : 32 + 4 * Mρ ≤ pow2Z 203 := by
      have h202 := pow2Z_mul_le (pow2Z_nn 2) hMρ0 Rat.le_refl hMρb (c := 202) (by decide)
      rw [pow2Z_2_eq] at h202
      have h32 : (32 : Rat) ≤ pow2Z 202 := by
        rw [← pow2Z_5_eq]; exact pow2Z_le_of_le (by decide)
      have h203 : pow2Z 203 = 2 * pow2Z 202 := pow2Z_step_mul 202 203 (by decide); grind
    have hb := pow2Z_mul_le (by grind) eta64_nn hρ eta64_le_pow2Z (c := -870) (by decide)
    have h1 : penCoordErr ≤ pow2Z 603 :=
      Rat.le_trans (pow2Z_sum_le ha hb (k := 554) (c := 555) (by decide) (by decide) (by decide))
        (pow2Z_le_of_le (by decide))
    have h16e : 16 * eta64 ≤ pow2Z (-1070) := by
      rw [← pow2Z_4_eq]; unfold eta64; rw [← pow2Z_add]; exact pow2Z_le_of_le (by decide)
    have h2 : 16 * u64 * ((p : Rat) * Mpen1) + 16 * eta64 ≤ pow2Z 603 :=
      Rat.le_trans (pow2Z_sum_le (pow2Z_mul_le (mul_u64_nn 16 (by decide))
        (Rat.mul_nonneg hp0 hMpen1NN) pow2Z_16u_le hpM614 (c := 565) (by decide))
        h16e (k := 565) (c := 566) (by decide) (by decide) (by decide)) (pow2Z_le_of_le (by decide))
    have h12 := pow2Z_sum_le h1 h2 (k := 603) (c := 604) (by decide) (by decide) (by decide)
    have hpcNN : 0 ≤ penCoordErr + 16 * u64 * ((p : Rat) * Mpen1) + 16 * eta64 :=
      Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg
        (Rat.mul_nonneg (mul_u64_nn 32 (by decide)) hMpen1NN)
        (Rat.mul_nonneg (by grind) eta64_nn))
        (Rat.mul_nonneg (mul_u64_nn 16 (by decide)) (Rat.mul_nonneg hp0 hMpen1NN)))
        (mul_eta64_nn 16 (by decide))
    have h12' : penCoordErr + 16 * u64 * ((p : Rat) * Mpen1) + 16 * eta64 ≤ pow2Z 604 := by grind
    exact Rat.le_trans (pow2Z_mul_le hp0 hpcNN hpLe h12' (c := 616) (by decide))
      (pow2Z_le_of_le (by decide))
  have ha := pow2Z_sum_le (by have := pow2Z_pos 850; grind : (1 / 2) * M_fit ≤ pow2Z 850) hpM614
    (k := 850) (c := 851) (by decide) (by decide) (by decide)
  have hb := pow2Z_sum_le hhh851 hps620 (k := 851) (c := 852) (by decide) (by decide) (by decide)
  have hc := pow2Z_sum_le ha hb (k := 852) (c := 853) (by decide) (by decide) (by decide)
  exact ⟨hfsNN, hMfit850, Rat.le_trans (by grind) (Rat.le_trans hc (pow2Z_le_of_le (by decide)))⟩

/-- Final combination step for `half_fit_hi` and `p_hi = ivNextUp(half_fit_hi + pen_hi)`
under `L0CompleteRegime`. -/
public theorem leaf_primal_final_step {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {β : RVec P.p} (hβ : P.BoxFeas β)
    {fitHi penHi rHalf rTot : BitVec 64}
    (hfitF : f64IsFinite fitHi = true) (hpenF : f64IsFinite penHi = true)
    (hHalf : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d fitHi)) rHalf)
    (hTot : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (ivNextUp rHalf)) (unpackFloat .d penHi)) rTot)
    (hFitL : normSq (P.res β) ≤ f64ValRat fitHi)
    (hFitU :
      let Δr := l0LeafPrimalResErr R
      let r2Max := ratSq (R.M_r + Δr)
      let fitRowErr := 2 * R.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
      let fitSumErr := (P.n : Rat) * fitRowErr +
        (P.n : Rat) * (8 * u64 * ((P.n : Rat) * r2Max) + 8 * eta64)
      f64ValRat fitHi ≤ normSq (P.res β) + fitSumErr)
    (hPenL : finSum (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) ≤
      f64ValRat penHi)
    (hPenU :
      let M_pen1 := l0LeafCoordPenMax R M_lam0
      let penCoordErr := 32 * u64 * M_pen1 + (32 + 4 * R.M_ρ) * eta64
      let penSumErr := (P.p : Rat) * (penCoordErr + 16 * u64 * ((P.p : Rat) * M_pen1) + 16 * eta64)
      f64ValRat penHi ≤
        finSum (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) + penSumErr) :
    f64IsFinite (ivNextUp rHalf) = true ∧ f64IsFinite (ivNextUp rTot) = true ∧
    unifiedL0Obj P lam0 β ≤ f64ValRat (ivNextUp rTot) ∧
    f64ValRat (ivNextUp rTot) ≤ unifiedL0Obj P lam0 β + l0LeafPrimalFpErr R M_lam0 := by
  have hpLe : (P.p : Rat) ≤ pow2Z 12 := pow2Z_12_eq ▸ Rat.natCast_le_natCast.mpr hL0.2.2.1
  have hnLe : (P.n : Rat) ≤ pow2Z 20 := pow2Z_20_eq ▸ Rat.natCast_le_natCast.mpr R.hDims.2.1
  let Δr := l0LeafPrimalResErr R
  let r2Max := ratSq (R.M_r + Δr)
  let fitRowErr := 2 * R.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
  let fitSumErr := (P.n : Rat) * fitRowErr +
    (P.n : Rat) * (8 * u64 * ((P.n : Rat) * r2Max) + 8 * eta64)
  let M_fit := (P.n : Rat) * r2Max + fitSumErr
  let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
  let M_pen1 := l0LeafCoordPenMax R M_lam0
  let penCoordErr := 32 * u64 * M_pen1 + (32 + 4 * R.M_ρ) * eta64
  let penSumErr := (P.p : Rat) * (penCoordErr + 16 * u64 * ((P.p : Rat) * M_pen1) + 16 * eta64)
  let M_tot := (1 / 2) * M_fit + (P.p : Rat) * M_pen1 + halfFitErr + penSumErr
  have ⟨hΔrNN, _, _, hr2Max828⟩ := primal_res_err_bounds (R := R) hL0
  have ⟨hMpen1NN, hMpen1Bd⟩ := mPen1_bounds hReg
  have ⟨hfsNN, hMfit850, hMtot855⟩ := final_bounds_alg hnLe hpLe R.M_r_nonneg hΔrNN hr2Max828
    hMpen1NN hMpen1Bd R.hMρ R.hNoOverflow.2.2.2.2.1
  have hNormSqLe : normSq (P.res β) ≤ (P.n : Rat) * r2Max := by
    have h1 : normSq (P.res β) ≤ finSum (fun _ : Fin P.n => r2Max) :=
      finSum_le fun i => ratSq_le_of_abs_le (Rat.le_trans (res_abs_le_Mr (R := R) hβ i) (by grind))
    rwa [finSum_const] at h1
  have hFitLeMfit : f64ValRat fitHi ≤ M_fit :=
    Rat.le_trans hFitU (Rat.add_le_add_right.mpr hNormSqLe)
  have hFitNN : 0 ≤ f64ValRat fitHi := Rat.le_trans (normSq_nonneg _) hFitL
  have hHalfNN : 0 ≤ f64ValRat 0x3FE0000000000000#64 * f64ValRat fitHi := by
    rw [f64ValRat_half]; exact Rat.mul_nonneg rat_half_nn hFitNN
  have hHalfBd : (f64ValRat 0x3FE0000000000000#64 * f64ValRat fitHi).abs ≤ pow2Z 850 := by
    rw [rat_abs_eq, ite_eq_left hHalfNN, f64ValRat_half]; have := pow2Z_pos 850; grind
  have ⟨hhF, hhLo, hhHi⟩ := ivNextUp_fmul_tight f64IsFinite_half hfitF hHalf
    (Rat.le_trans hHalfBd (pow2Z_le_of_le (by decide)))
  rw [f64ValRat_half] at hhLo; rw [rat_abs_eq, ite_eq_left hHalfNN, f64ValRat_half] at hhHi
  have hhTight : f64ValRat (ivNextUp rHalf) ≤ (1 / 2) * normSq (P.res β) + halfFitErr := by
    have hm := Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left hFitLeMfit rat_half_nn) (mul_u64_nn 4 (by decide))
    dsimp only [halfFitErr]; grind
  have hPenExactLe : finSum (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) ≤
      (P.p : Rat) * M_pen1 := by
    have h1 := finSum_le (f := fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q)
      (g := fun _ : Fin P.p => M_pen1) fun q => (penCoord_bounds hL0 hReg hβ q).2
    rwa [finSum_const] at h1
  have hPenNN : 0 ≤ f64ValRat penHi :=
    Rat.le_trans (finSum_nonneg fun q => (penCoord_bounds hL0 hReg hβ q).1) hPenL
  have hTotNN : 0 ≤ f64ValRat (ivNextUp rHalf) + f64ValRat penHi :=
    Rat.add_nonneg (Rat.le_trans (f64ValRat_half ▸ hHalfNN) hhLo) hPenNN
  have hTotLeMtot : f64ValRat (ivNextUp rHalf) + f64ValRat penHi ≤ M_tot := by
    dsimp only [M_tot, M_fit]; grind
  have ⟨htF, htLo, htHi⟩ := ivNextUp_fadd_tight hhF hpenF hTot
    (by rw [rat_abs_eq, ite_eq_left hTotNN]
        exact Rat.le_trans (Rat.le_trans hTotLeMtot hMtot855) (pow2Z_le_of_le (by decide)))
  rw [rat_abs_eq, ite_eq_left hTotNN] at htHi
  have h4uMtot := Rat.mul_le_mul_of_nonneg_left hTotLeMtot (mul_u64_nn 4 (by decide))
  have hObjEq : unifiedL0Obj P lam0 β = (1 / 2) * normSq (P.res β) +
      finSum (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) := by
    unfold unifiedL0Obj; congr 1; exact finSum_congr fun q => by grind
  refine ⟨hhF, htF, ?_, ?_⟩
  · rw [hObjEq]; grind
  · rw [hObjEq]; unfold l0LeafPrimalFpErr
    dsimp only [Δr, r2Max, fitRowErr, fitSumErr, M_fit, halfFitErr, M_pen1,
      penCoordErr, penSumErr, M_tot] at *; grind

/-! ## 2. `bwen_l0_vsolv_half_conj_hi_wp` -/

private theorem half_conj_err_nonneg {ρMin M_ρ M_β M_bar : Rat}
    (hρMinPos : 0 < ρMin) (hMρ : 0 ≤ M_ρ) (hMβ : 0 ≤ M_β) (hMbar : 0 ≤ M_bar) :
    0 ≤ ratSq (4 * u64 * (M_ρ * M_β) + 4 * eta64) / (2 * ρMin) ∧
    0 ≤ 32 * u64 * (M_bar * M_β + (1 / 2) * M_ρ * ratSq M_β) + (32 + 4 * M_ρ) * eta64 ∧
    0 ≤ 32 * u64 * (ratSq (M_ρ * M_β + 4 * u64 * (M_ρ * M_β) + 4 * eta64) / ρMin) +
        (32 + 4 / ρMin) * eta64 := by
  have hbdy := rat_div_nonneg (ratSq_nonneg (4 * u64 * (M_ρ * M_β) + 4 * eta64))
    (by grind : 0 < 2 * ρMin)
  have hlin : 0 ≤ M_bar * M_β + (1 / 2) * M_ρ * ratSq M_β :=
    Rat.add_nonneg (Rat.mul_nonneg hMbar hMβ)
      (Rat.mul_nonneg (Rat.mul_nonneg rat_half_nn hMρ) (ratSq_nonneg M_β))
  have hend := Rat.add_nonneg (Rat.mul_nonneg (mul_u64_nn 32 (by decide)) hlin)
    (Rat.mul_nonneg (by grind : 0 ≤ 32 + 4 * M_ρ) eta64_nn)
  have hint := Rat.add_nonneg
    (Rat.mul_nonneg (mul_u64_nn 32 (by decide))
      (rat_div_nonneg (ratSq_nonneg (M_ρ * M_β + 4 * u64 * (M_ρ * M_β) + 4 * eta64)) hρMinPos))
    (Rat.mul_nonneg (Rat.add_nonneg (by decide : (0 : Rat) ≤ 32)
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hρMinPos)) eta64_nn)
  exact ⟨hbdy, hend, hint⟩

private theorem half_conj_zero_ret {barC rhoJ b : BitVec 64} {mem : Mem 64}
    {Q : Post [f64]} {X : XPost}
    (hQ : bwenL0VsolvHalfConjHiSpec (barC, rhoJ, b, ()) mem Q X)
    (hbarF : f64IsFinite barC = true) (hrhoF : f64IsFinite rhoJ = true)
    (hbF : f64IsFinite b = true) (hrhoPos : 0 < f64ValRat rhoJ) (hbNN : 0 ≤ f64ValRat b)
    (hZero : f64ValRat barC ≤ 0 ∨ f64ValRat b = 0) :
    Q (0#64, ()) mem := by
  refine hQ 0#64 (fun _ => ⟨hbarF, hrhoF, hrhoPos, hbF, hbNN, fun c x hc hx0 hxb => ?_⟩)
    (fun ρMin M_ρ M_β M_bar _ _ _ hρMinPos _ hrhoLo hrhoHi _ _ hbHi _ hbarAbs _ => ?_)
  · rw [f64ValRat_zero]
    rcases hZero with hbarLe | hbEq0
    · have h1 : c * x ≤ 0 := by have := Rat.mul_nonneg (by grind : 0 ≤ -c) hx0; grind
      have h2 : 0 ≤ (f64ValRat rhoJ / 2) * ratSq x :=
        Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt hrhoPos) (by decide)) (ratSq_nonneg x)
      grind
    · have hx0' : x = 0 := by grind
      rw [hx0']; unfold ratSq; grind
  · have hMρNN : 0 ≤ M_ρ := Rat.le_trans (Rat.le_of_lt hρMinPos) (Rat.le_trans hrhoLo hrhoHi)
    have hMβNN : 0 ≤ M_β := Rat.le_trans hbNN hbHi
    have hMbarNN : 0 ≤ M_bar := Rat.le_trans (rat_abs_nonneg _) hbarAbs
    refine ⟨f64IsFinite_zero, by rw [f64ValRat_zero]; exact Rat.le_refl, ?_⟩
    rw [f64ValRat_zero]; unfold l0HalfConjExact; simp only [hZero, ↓reduceIte]
    have ⟨hbdy, hend, hint⟩ := half_conj_err_nonneg hρMinPos hMρNN hMβNN hMbarNN
    grind

private theorem half_conj_two_rho_tight {rhoJ r2r : BitVec 64} {ρMin M_ρ : Rat}
    (hrhoF : f64IsFinite rhoJ = true) (hρMinPos : 0 < ρMin) (hρMin200 : pow2Z (-200) ≤ ρMin)
    (hrhoLo : ρMin ≤ f64ValRat rhoJ) (hrhoHi : f64ValRat rhoJ ≤ M_ρ) (hMρB : M_ρ ≤ pow2Z 200)
    (hRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x4000000000000000#64) (unpackFloat .d rhoJ)) r2r) :
    f64IsFinite (ivNextDn r2r) = true ∧ 0 < f64ValRat (ivNextDn r2r) := by
  have hrhoPos : 0 < f64ValRat rhoJ := rat_lt_of_lt_of_le hρMinPos hrhoLo
  have h2rBd : (f64ValRat 0x4000000000000000#64 * f64ValRat rhoJ).abs ≤ pow2Z 201 := by
    rw [f64ValRat_two, rat_abs_eq, ite_eq_left (by grind : 0 ≤ 2 * f64ValRat rhoJ)]
    exact pow2Z_two_mul_le (Rat.le_trans hrhoHi hMρB) (c := 201) (by decide)
  have ⟨h2rF, _, h2rLo⟩ := ivNextDn_fmul_tight f64IsFinite_two hrhoF hRel
    (Rat.le_trans h2rBd (pow2Z_le_of_le (by decide)))
  rw [f64ValRat_two, rat_abs_eq, ite_eq_left (by grind : 0 ≤ 2 * f64ValRat rhoJ)] at h2rLo
  have h4e : 4 * eta64 ≤ u64 * (2 * f64ValRat rhoJ) := by
    rw [four_eta64_eq]
    have h1 : pow2Z (-253) = u64 * pow2Z (-200) := by unfold u64; rw [← pow2Z_add]; rfl
    have hb : pow2Z (-253) ≤ u64 * (2 * f64ValRat rhoJ) :=
      h1 ▸ Rat.mul_le_mul_of_nonneg_left (by grind) u64_nn
    exact Rat.le_trans (pow2Z_le_of_le (by decide : (-1073 : Int) ≤ -253)) hb
  have h5u : 5 * u64 ≤ 1 / 4 := by
    have h4 := pow2Z_4u_le; have := u64_nn; grind
  have hpos : 0 < f64ValRat (ivNextDn r2r) :=
    rat_lt_of_lt_of_le (by
      have hm := Rat.mul_le_mul_of_nonneg_right (show (1 / 2 : Rat) ≤ 1 - 5 * u64 by grind)
        (by grind : 0 ≤ 2 * f64ValRat rhoJ)
      grind) h2rLo
  exact ⟨h2rF, hpos⟩

private theorem half_conj_end_post {barC rhoJ b rRb rLin rB2 rRb2 rQ rOut : BitVec 64}
    {mem : Mem 64} {Q : Post [f64]} {X : XPost}
    (hQ : bwenL0VsolvHalfConjHiSpec (barC, rhoJ, b, ()) mem Q X)
    (hbarF : f64IsFinite barC = true) (hrhoF : f64IsFinite rhoJ = true)
    (hbF : f64IsFinite b = true) (hbarPos : 0 < f64ValRat barC)
    (hrhoPos : 0 < f64ValRat rhoJ) (hbPos : 0 < f64ValRat b)
    (hrbF : f64IsFinite (ivNextUp rRb) = true)
    (hbarGeRb : f64ValRat (ivNextUp rRb) ≤ f64ValRat barC)
    (hRb : floatResultRel .d
      (UnpackedFloat.mul .binary64 (unpackFloat .d rhoJ) (unpackFloat .d b)) rRb)
    (hLin : floatResultRel .d
      (UnpackedFloat.mul .binary64 (unpackFloat .d barC) (unpackFloat .d b)) rLin)
    (hB2 : floatResultRel .d
      (UnpackedFloat.mul .binary64 (unpackFloat .d b) (unpackFloat .d b)) rB2)
    (hRb2 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d rhoJ)
      (unpackFloat .d (ivNextDn rB2))) rRb2)
    (hQr : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d (ivNextDn rRb2))) rQ)
    (hOut : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (ivNextUp rLin)) (unpackFloat .d (ivNextDn rQ))) rOut) :
    Q (ivNextUp rOut, ()) mem := by
  have hbNN : 0 ≤ f64ValRat b := Rat.le_of_lt hbPos
  have hrbGe : f64ValRat rhoJ * f64ValRat b ≤ f64ValRat (ivNextUp rRb) :=
    sound_nextUp_fmul hrhoF hbF hRb hrbF
  refine hQ (ivNextUp rOut)
    (fun hOutF => ⟨hbarF, hrhoF, hrhoPos, hbF, hbNN, fun c x hc hx0 hxb => ?_⟩)
    (fun ρMin M_ρ M_β M_bar _ _ _ hρMinPos _ hrhoLo hrhoHi hMρB _ hbHi hMβB hbarAbs hMbarB => ?_)
  · have ⟨hlinF, hqF⟩ :=
      f64IsFinite_operands_of_nextUp_sub hOut hOutF (ivNextUp_ne_ninf _) (ivNextDn_ne_pinf _)
    have hrb2F := f64IsFinite_rhs_of_nextDn_pos_mul f64IsFinite_half
      (by rw [f64ValRat_half]; exact rat_half_pos) hQr hqF (ivNextDn_ne_pinf _)
    have hb2F := f64IsFinite_rhs_of_nextDn_pos_mul hrhoF hrhoPos hRb2 hrb2F (ivNextDn_ne_pinf _)
    have hlinGe := sound_nextUp_fmul hbarF hbF hLin hlinF
    have hb2Le := sound_nextDn_fmul hbF hbF hB2 hb2F
    have hrb2Le := sound_nextDn_fmul hrhoF hb2F hRb2 hrb2F
    have hqLe := sound_nextDn_fmul f64IsFinite_half hrb2F hQr hqF
    rw [f64ValRat_half] at hqLe
    have houtGe := sound_nextUp_fsub hlinF hqF hOut hOutF
    have hqLeExact : f64ValRat (ivNextDn rQ) ≤ (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) :=
      Rat.le_trans hqLe (by
        have h1 := Rat.mul_le_mul_of_nonneg_left hb2Le (Rat.le_of_lt hrhoPos)
        unfold ratSq; grind)
    have hEnd := half_conj_end_ineq hrhoPos hc (Rat.le_trans hrbGe hbarGeRb) hx0 hxb
    grind
  · have hT := half_conj_end_tight hbarF hrhoF hbF hbarPos hrhoPos hrhoHi hMρB hbPos
      hbHi hMβB hbarAbs hMbarB (Rat.le_trans hrbGe hbarGeRb) hLin hB2 hRb2 hQr hOut
    have ⟨hbdy, _, hint⟩ := half_conj_err_nonneg hρMinPos
      (Rat.le_trans (Rat.le_of_lt hrhoPos) hrhoHi) (Rat.le_trans hbNN hbHi)
      (Rat.le_trans (rat_abs_nonneg _) hbarAbs)
    exact ⟨hT.1, hT.2.1, by grind⟩

private theorem half_conj_int_post {barC rhoJ b rRb r2r rC2 rOut : BitVec 64}
    {mem : Mem 64} {Q : Post [f64]} {X : XPost}
    (hQ : bwenL0VsolvHalfConjHiSpec (barC, rhoJ, b, ()) mem Q X)
    (hbarF : f64IsFinite barC = true) (hrhoF : f64IsFinite rhoJ = true)
    (hbF : f64IsFinite b = true) (hbarPos : 0 < f64ValRat barC)
    (hrhoPos : 0 < f64ValRat rhoJ) (hbPos : 0 < f64ValRat b)
    (h2rF : f64IsFinite (ivNextDn r2r) = true) (h2rPos : 0 < f64ValRat (ivNextDn r2r))
    (hNotEnd : f64IsFinite (ivNextUp rRb) = true → fcmpLeaf .ge .d barC (ivNextUp rRb) = false)
    (hRb : floatResultRel .d
      (UnpackedFloat.mul .binary64 (unpackFloat .d rhoJ) (unpackFloat .d b)) rRb)
    (h2r : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x4000000000000000#64) (unpackFloat .d rhoJ)) r2r)
    (hC2 : floatResultRel .d
      (UnpackedFloat.mul .binary64 (unpackFloat .d barC) (unpackFloat .d barC)) rC2)
    (hOut : floatResultRel .d (UnpackedFloat.div .binary64
      (unpackFloat .d (ivNextUp rC2)) (unpackFloat .d (ivNextDn r2r))) rOut) :
    Q (ivNextUp rOut, ()) mem := by
  have hbNN : 0 ≤ f64ValRat b := Rat.le_of_lt hbPos
  refine hQ (ivNextUp rOut)
    (fun hOutF => ⟨hbarF, hrhoF, hrhoPos, hbF, hbNN, fun c x hc hx0 _ => ?_⟩)
    (fun ρMin M_ρ M_β M_bar _ _ _ hρMinPos hρMin200 hrhoLo hrhoHi hMρB _ hbHi hMβB hbarAbs _ => ?_)
  · have hc2F := f64IsFinite_lhs_of_nextUp_pos_div h2rF h2rPos hOut hOutF (ivNextUp_ne_ninf _)
    have hc2Ge := sound_nextUp_fmul hbarF hbarF hC2 hc2F
    have h2rLe := sound_nextDn_fmul f64IsFinite_two hrhoF h2r h2rF
    rw [f64ValRat_two] at h2rLe
    have houtGe := sound_nextUp_fdiv hc2F h2rF (by grind) hOut hOutF
    have h1 := rat_div_le_div_of_nonneg_right hc2Ge (by grind : 0 < 2 * f64ValRat rhoJ)
    have hinv := rat_one_div_le_one_div h2rPos h2rLe
    have hc2NN := Rat.le_trans (Rat.mul_nonneg (Rat.le_of_lt hbarPos) (Rat.le_of_lt hbarPos)) hc2Ge
    have h2 := Rat.mul_le_mul_of_nonneg_left hinv hc2NN
    have hqGe : ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) ≤ _ :=
      Rat.le_trans h1 (by
        have heq : ∀ u v : Rat, u * (1 / v) = u / v := fun u v => by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul]
        rw [heq, heq] at h2; exact h2)
    exact Rat.le_trans (half_conj_quad_ineq hrhoPos hc hx0) (Rat.le_trans hqGe houtGe)
  · have hrbBd : (f64ValRat rhoJ * f64ValRat b).abs ≤ pow2Z 400 := by
      rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg (Rat.le_of_lt hrhoPos) hbNN)]
      exact pow2Z_mul_le (Rat.le_of_lt hrhoPos) hbNN
        (Rat.le_trans hrhoHi hMρB) (Rat.le_trans hbHi hMβB) (c := 400) (by decide)
    have ⟨hrbF, _, hrbHi⟩ := ivNextUp_fmul_tight hrhoF hbF hRb
      (Rat.le_trans hrbBd (pow2Z_le_of_le (by decide)))
    rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg (Rat.le_of_lt hrhoPos) hbNN)] at hrbHi
    have hbarLtRbHi : f64ValRat barC ≤
        f64ValRat rhoJ * f64ValRat b + 4 * u64 * (f64ValRat rhoJ * f64ValRat b) + 4 * eta64 :=
      Classical.byContradiction fun hgt => by
        have htrue := (fcmpLeaf_eq_rat_ge hbarF hrbF).mpr (Rat.le_trans hrbHi (by grind))
        exact Bool.noConfusion (htrue.symm.trans (hNotEnd hrbF) : true = false)
    have hT := half_conj_int_tight hbarF hrhoF hbarPos hbPos hρMinPos hρMin200
      hrhoLo hrhoHi hMρB hbHi hMβB hbarLtRbHi h2r hC2 hOut
    have ⟨_, hend, _⟩ := half_conj_err_nonneg hρMinPos
      (Rat.le_trans (Rat.le_of_lt hrhoPos) hrhoHi) (Rat.le_trans hbNN hbHi)
      (Rat.le_trans (rat_abs_nonneg _) hbarAbs)
    exact ⟨hT.2.2.1, hT.2.2.2.1, by grind⟩

public theorem bwen_l0_vsolv_half_conj_hi_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, bwenL0VsolvHalfConjHiSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_half_conj_hi_body xs m Q X := by
  rintro ⟨barC, rhoJ, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bwen_l0_vsolv_half_conj_hi_body
  dsimp only [bwenL0VsolvHalfConjHiSpec] at hQ
  have hPinfRet : (∀ (ρMin M_ρ M_β M_bar : Rat),
      f64IsFinite barC = true → f64IsFinite rhoJ = true → f64IsFinite b = true →
      0 < ρMin → pow2Z (-200) ≤ ρMin → ρMin ≤ f64ValRat rhoJ →
      f64ValRat rhoJ ≤ M_ρ → M_ρ ≤ pow2Z 200 →
      0 ≤ f64ValRat b → f64ValRat b ≤ M_β → M_β ≤ pow2Z 200 →
      (f64ValRat barC).abs ≤ M_bar → M_bar ≤ pow2Z 645 → False) →
      Q (0x7FF0000000000000#64, ()) mem := fun hno =>
    hQ 0x7FF0000000000000#64
      (fun hf => by rw [f64IsFinite_pinf_false] at hf; cases hf)
      (fun ρMin M_ρ M_β M_bar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
        False.elim (hno ρMin M_ρ M_β M_bar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13))
  c0_hstep; fsteps_straight
  fguard => hbarFin hbarInf
  · fsteps_straight; fguard => hrhoFin hrhoInf
    · fsteps_straight; fguard => hrhoGt hrhoNgt
      · fsteps_straight; fguard => hbFin hbInf
        · fsteps_straight; fguard => hbGe hbNge
          · have hbarF := (f64IsFinite_iff_expMask barC).mpr hbarFin
            have hrhoF := (f64IsFinite_iff_expMask rhoJ).mpr hrhoFin
            have hbF := (f64IsFinite_iff_expMask b).mpr hbFin
            have hrhoPos := (fcmpLeaf_gt_zero_iff hrhoF).mp hrhoGt
            have hbNN := (fcmpLeaf_ge_zero_iff hbF).mp hbGe
            fsteps_straight; fguard => hbarLe hbarNle
            · fsteps_straight
              exact half_conj_zero_ret (X := X) hQ hbarF hrhoF hbF hrhoPos hbNN
                (Or.inl ((fcmpLeaf_le_zero_iff hbarF).mp hbarLe))
            fsteps_straight; fguard => hbEq hbNe
            · fsteps_straight
              exact half_conj_zero_ret (X := X) hQ hbarF hrhoF hbF hrhoPos hbNN
                (Or.inr ((fcmpLeaf_eq_zero_iff hbF).mp hbEq))
            have hbarPos : 0 < f64ValRat barC := Classical.byContradiction fun h => by
              exact Bool.noConfusion
                (((fcmpLeaf_le_zero_iff hbarF).mpr (by grind)).symm.trans hbarNle)
            have hbPos : 0 < f64ValRat b := Classical.byContradiction fun h => by
              exact Bool.noConfusion (((fcmpLeaf_eq_zero_iff hbF).mpr (by grind)).symm.trans hbNe)
            fsteps_straight; rename_i hRb; c0_hcall hUp; dsimp only [f64NextUpSpec]
            c0_hstep; fsteps_straight
            have hIntGoal :
                (f64IsFinite (ivNextUp _) = true → fcmpLeaf .ge .d barC (ivNextUp _) = false) →
                J () mem := fun hNotEnd => by
              apply hJ; apply wp_blocks_get_here; fsteps_straight
              rename_i h2r; c0_hcall hDn; dsimp only [f64NextDnSpec]
              c0_hstep; fsteps_straight
              fguard => h2rFin h2rInf
              · fsteps_straight; fguard => h2rGt h2rLe
                · fsteps_straight; rename_i hC2; c0_hcall hUp; dsimp only [f64NextUpSpec]
                  fsteps_straight; rename_i hOut; c0_hcall hUp; dsimp only [f64NextUpSpec]
                  fsteps_straight
                  have h2rF := (f64IsFinite_iff_expMask _).mpr h2rFin
                  exact half_conj_int_post (X := X) hQ hbarF hrhoF hbF hbarPos hrhoPos hbPos h2rF
                    ((fcmpLeaf_gt_zero_iff h2rF).mp h2rGt) hNotEnd hRb h2r hC2 hOut
                · fsteps_straight
                  exact hPinfRet fun _ _ _ _ _ hrhoF' _ hρP hρ2 hLo hHi hM _ _ _ _ _ => by
                    have ⟨h2rF, h2rPos⟩ := half_conj_two_rho_tight hrhoF' hρP hρ2 hLo hHi hM h2r
                    exact Bool.noConfusion
                      (((fcmpLeaf_gt_zero_iff h2rF).mpr h2rPos).symm.trans h2rLe)
              · fsteps_straight
                exact hPinfRet fun _ _ _ _ _ hrhoF' _ hρP hρ2 hLo hHi hM _ _ _ _ _ =>
                  ((f64IsFinite_iff_expMask _).mp
                    (half_conj_two_rho_tight hrhoF' hρP hρ2 hLo hHi hM h2r).1) h2rInf
            fguard => hrbFin hrbInf
            · fsteps_straight; fguard => hbarGe hbarNge
              · fsteps_straight; rename_i hLin; c0_hcall hUp; dsimp only [f64NextUpSpec]
                fsteps_straight; rename_i hB2; c0_hcall hDn; dsimp only [f64NextDnSpec]
                fsteps_straight; rename_i hRb2; c0_hcall hDn; dsimp only [f64NextDnSpec]
                fsteps_straight; rename_i hQr; c0_hcall hDn; dsimp only [f64NextDnSpec]
                fsteps_straight; rename_i hOut; c0_hcall hUp; dsimp only [f64NextUpSpec]
                fsteps_straight
                have hrbF := (f64IsFinite_iff_expMask _).mpr hrbFin
                exact half_conj_end_post (X := X) hQ hbarF hrhoF hbF hbarPos hrhoPos hbPos hrbF
                  ((fcmpLeaf_eq_rat_ge hbarF hrbF).mp hbarGe) hRb hLin hB2 hRb2 hQr hOut
              · exact hIntGoal fun _ => hbarNge
            · exact hIntGoal fun hf => False.elim (((f64IsFinite_iff_expMask _).mp hf) hrbInf)
          · fsteps_straight
            exact hPinfRet fun _ _ _ _ _ _ hbF _ _ _ _ _ hbNN _ _ _ _ =>
              Bool.noConfusion (((fcmpLeaf_ge_zero_iff hbF).mpr hbNN).symm.trans hbNge)
        · fsteps_straight
          exact hPinfRet fun _ _ _ _ _ _ hbF _ _ _ _ _ _ _ _ _ _ =>
            ((f64IsFinite_iff_expMask b).mp hbF) hbInf
      · fsteps_straight
        exact hPinfRet fun _ _ _ _ _ hrhoF _ hρP _ hLo _ _ _ _ _ _ _ =>
          Bool.noConfusion
            (((fcmpLeaf_gt_zero_iff hrhoF).mpr (rat_lt_of_lt_of_le hρP hLo)).symm.trans hrhoNgt)
    · fsteps_straight
      exact hPinfRet fun _ _ _ _ _ hrhoF _ _ _ _ _ _ _ _ _ _ _ =>
        ((f64IsFinite_iff_expMask rhoJ).mp hrhoF) hrhoInf
  · fsteps_straight
    exact hPinfRet fun _ _ _ _ hbarF _ _ _ _ _ _ _ _ _ _ _ _ =>
      ((f64IsFinite_iff_expMask barC).mp hbarF) hbarInf

/-! ## 3. `bwen_l0_vsolv_leaf_primal_upper_wp` -/

@[expose] public def LpuExpMem (probPtr lam0Ptr betaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws betaWs : List (BitVec 64))
    (outS : BwenCertOutStruct) (Rrest : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
    array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi,
      outS.tmp_lo, outS.tmp_hi, outS.certified, outS.screenedCount, outS.errCode] ⋆
    Rrest

public theorem lpu_mem_equiv (probPtr lam0Ptr betaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws betaWs : List (BitVec 64))
    (R : Mem 64 → Prop) :
    ∃ Rrest : Mem 64 → Prop, ∀ (outS : BwenCertOutStruct) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        BwenCertOutMem outPtr outS ⋆ R) m0 ↔
      LpuExpMem probPtr lam0Ptr betaPtr outPtr ps pb lam0Ws betaWs outS Rrest m0 := by
  refine ⟨(if ps.nGroups = 0#64 then emp
           else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                array64 ps.pGroupW pb.gWws) ⋆ R, fun outS m0 => ?_⟩
  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem
    BwenCertOutStruct.toWords LpuExpMem
  constructor <;> exact fun h => sep_cast h (by ac_rfl)

#assert_std3 leaf_primal_fit_row_step
#assert_std3 leaf_primal_pen_coord_step
#assert_std3 leaf_primal_final_step
#assert_std3 bwen_l0_vsolv_half_conj_hi_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound
