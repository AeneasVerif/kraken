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
  have hβabs : ∀ q : Fin P.p, (β q).abs ≤ R.M_β := fun q => by
    have hq := hβ q
    rw [hlo q, hhi q] at hq
    have hloB := (R.hbox q).1; have hhiB := (R.hbox q).2
    rw [rat_abs_le_iff] at hloB hhiB ⊢
    exact ⟨Rat.le_trans hloB.1 hq.1, Rat.le_trans hq.2 hhiB.2⟩
  have hsum : (rangeSum 0 k (fun q => P.X i q * β q)).abs ≤ (P.p : Rat) * R.M_X * R.M_β := by
    have h1 := finSum_abs_le (fun q : Fin P.p =>
      if 0 ≤ q.val ∧ q.val < k then P.X i q * β q else 0)
    have h2 : finSum (fun q : Fin P.p =>
        (if 0 ≤ q.val ∧ q.val < k then P.X i q * β q else 0).abs) ≤
        finSum (fun _ : Fin P.p => R.M_X * R.M_β) := by
      refine finSum_le fun q => ?_
      by_cases hqk : 0 ≤ q.val ∧ q.val < k
      · simp only [hqk.1, hqk.2, and_self, ↓reduceIte, rat_abs_mul]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i q) (hβabs q)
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
  have hy : (P.y i).abs ≤ R.M_y := R.hy i
  unfold BwenBoxRegime.M_r
  have _ := hk; grind

public theorem leaf_primal_prod_abs {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {β : RVec P.p} (hβ : P.BoxFeas β) (i : Fin P.n) (j : Fin P.p) :
    (P.X i j * β j).abs ≤ R.M_r := by
  have hβabs : (β j).abs ≤ R.M_β := by
    have hq := hβ j; rw [hlo j, hhi j] at hq
    have hloB := (R.hbox j).1; have hhiB := (R.hbox j).2
    rw [rat_abs_le_iff] at hloB hhiB ⊢
    exact ⟨Rat.le_trans hloB.1 hq.1, Rat.le_trans hq.2 hhiB.2⟩
  have h1 : (P.X i j * β j).abs ≤ R.M_X * R.M_β := by
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) hβabs
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := by
    have := R.hDims.2.2.1; exact Rat.natCast_le_natCast.mpr this
  have h2 := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.mul_nonneg R.hMX R.hMβ)
  unfold BwenBoxRegime.M_r; have := R.hMy; grind

/-- Pure step for row `i` of `bwen_l0_vsolv_leaf_primal_upper`: bounds `r2_i` and `fit_hi`
under `L0CompleteRegime` (even when `R.M_r = 0`, using AM-GM). -/
public theorem leaf_primal_fit_row_step {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (_hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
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
  have hBds := l0_regime_pow2_bounds R hL0.2.2.1
  have hMr413 : R.M_r ≤ pow2Z 413 := hBds.1
  have hpLe4096 : (P.p : Rat) ≤ pow2Z 12 := by
    rw [pow2Z_12_eq]; exact Rat.natCast_le_natCast.mpr hL0.2.2.1
  have hnLe20 : (P.n : Rat) ≤ pow2Z 20 := by
    rw [pow2Z_20_eq]; exact Rat.natCast_le_natCast.mpr R.hDims.2.1
  have h20pu : (P.p : Rat) * (20 * u64) ≤ 1 / 16 := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt u64_pos) h20 u64_le_pow2Z
      (c := -48) (by omega)
    have h2 := pow2Z_mul_le Rat.natCast_nonneg (by have := u64_pos; grind) hpLe4096 h1
      (c := -36) (by omega)
    exact Rat.le_trans h2 (pow2Z_neg4_eq ▸ pow2Z_le_of_le (by omega))
  have h20pe : (P.p : Rat) * (20 * eta64) ≤ pow2Z (-1057) := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt eta64_pos) h20
      eta64_le_pow2Z (c := -1070) (by omega)
    exact pow2Z_mul_le Rat.natCast_nonneg (by have := eta64_pos; grind) hpLe4096 h1
      (c := -1057) (by omega)
  have hΔrNN : 0 ≤ Δr := by
    dsimp only [Δr, l0LeafPrimalResErr]
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) R.M_r_nonneg
    have := eta64_pos; exact Rat.mul_nonneg Rat.natCast_nonneg (by grind)
  have hΔrLe : Δr ≤ (1 / 16) * R.M_r + pow2Z (-1057) := by
    dsimp only [Δr, l0LeafPrimalResErr]
    have hm := Rat.mul_le_mul_of_nonneg_right h20pu R.M_r_nonneg
    grind
  have hMrΔ414 : R.M_r + Δr ≤ pow2Z 414 := by
    have h1 : R.M_r + (1 / 16) * R.M_r ≤ (3 / 2) * pow2Z 413 := by
      have := R.M_r_nonneg; have := pow2Z_pos 413; grind
    have h2 : pow2Z (-1057) ≤ (1 / 2) * pow2Z 413 := by
      have ha := pow2Z_le_of_le (show (-1057 : Int) ≤ 412 by omega)
      have hb : pow2Z 413 = 2 * pow2Z 412 := by rw [← pow2Z_add_one]; rfl
      rw [hb]; grind
    have h414 : pow2Z 414 = 2 * pow2Z 413 := by rw [← pow2Z_add_one]; rfl
    rw [h414]; grind
  have hr2Max828 : r2Max ≤ pow2Z 828 :=
    pow2Z_mul_le (by have := R.M_r_nonneg; grind) (by have := R.M_r_nonneg; grind)
      hMrΔ414 hMrΔ414 (c := 828) (by omega)
  -- Row `i` residual magnitude & `r_abs`
  have hResAbs : (P.res β i).abs ≤ R.M_r := by
    have h := leaf_primal_res_partial_abs (R := R) hβ i P.p (Nat.le_refl P.p)
    have heq : P.y i - rangeSum 0 P.p (fun q => P.X i q * β q) = P.res β i := by
      unfold UnifiedProb.res vecSub UnifiedProb.matVec rangeSum
      congr 1; exact finSum_congr fun q => by
        have : 0 ≤ q.val ∧ q.val < P.p := ⟨Nat.zero_le _, q.isLt⟩; simp [this]
    rwa [heq] at h
  let aLo := rLo &&& 0x7FFFFFFFFFFFFFFF#64
  let aHi := rHi &&& 0x7FFFFFFFFFFFFFFF#64
  let rAbs := if fcmpLeaf .gt .d aLo aHi then aLo else aHi
  have haLoF : f64IsFinite aLo = true := by rw [f64IsFinite_fabs]; exact hrLoF
  have haHiF : f64IsFinite aHi = true := by rw [f64IsFinite_fabs]; exact hrHiF
  have hrAbsF : f64IsFinite rAbs = true := by
    dsimp only [rAbs]; split <;> assumption
  have hrAbsGe : (P.res β i).abs ≤ f64ValRat rAbs := by
    have hloV : f64ValRat aLo = (f64ValRat rLo).abs := f64ValRat_fabs rLo
    have hhiV : f64ValRat aHi = (f64ValRat rHi).abs := f64ValRat_fabs rHi
    dsimp only [rAbs]
    split
    · rename_i hgt
      have hge := (fcmpLeaf_eq_rat_gt haLoF haHiF).mp hgt
      rw [hloV, hhiV] at hge
      rw [hloV, rat_abs_eq (P.res β i), rat_abs_eq (f64ValRat rLo), rat_abs_eq (f64ValRat rHi)] at *
      split <;> split at hge <;> split at hge <;> grind
    · rename_i hngt
      have hle : f64ValRat aLo ≤ f64ValRat aHi := by
        have hfalse : fcmpLeaf .gt .d aLo aHi = false := Bool.eq_false_iff.mpr hngt
        exact Classical.byContradiction fun hlt => by
          have hgt : f64ValRat aHi < f64ValRat aLo := by grind
          have htrue := (fcmpLeaf_eq_rat_gt haLoF haHiF).mpr hgt
          rw [htrue] at hfalse; cases hfalse
      rw [hloV, hhiV] at hle
      rw [hhiV, rat_abs_eq (P.res β i), rat_abs_eq (f64ValRat rLo), rat_abs_eq (f64ValRat rHi)] at *
      split <;> split at hle <;> split at hle <;> grind
  have hrAbsLe : f64ValRat rAbs ≤ (P.res β i).abs + Δr := by
    have hloV : f64ValRat aLo = (f64ValRat rLo).abs := f64ValRat_fabs rLo
    have hhiV : f64ValRat aHi = (f64ValRat rHi).abs := f64ValRat_fabs rHi
    have h1 : (f64ValRat rLo).abs ≤ (P.res β i).abs + Δr := by
      rw [rat_abs_le_iff]; rw [rat_abs_eq (P.res β i)]; split <;> grind
    have h2 : (f64ValRat rHi).abs ≤ (P.res β i).abs + Δr := by
      rw [rat_abs_le_iff]; rw [rat_abs_eq (P.res β i)]; split <;> grind
    dsimp only [rAbs]; split
    · rw [hloV]; exact h1
    · rw [hhiV]; exact h2
  have hrAbsNN : 0 ≤ f64ValRat rAbs := Rat.le_trans (rat_abs_nonneg _) hrAbsGe
  have hrAbsLeTop : f64ValRat rAbs ≤ R.M_r + Δr := by grind
  have hrAbsSqLe : ratSq (f64ValRat rAbs) ≤ r2Max :=
    rat_mul_le_mul hrAbsNN hrAbsNN hrAbsLeTop hrAbsLeTop
  have hrAbsSqBd : (f64ValRat rAbs * f64ValRat rAbs).abs ≤ pow2Z 828 := by
    rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hrAbsNN hrAbsNN)]
    exact Rat.le_trans hrAbsSqLe hr2Max828
  have ⟨hr2F, hr2Lo, hr2Hi⟩ :=
    ivNextUp_fmul_tight hrAbsF hrAbsF hR2 (Rat.le_trans hrAbsSqBd (pow2Z_le_of_le (by omega)))
  rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hrAbsNN hrAbsNN)] at hr2Hi
  have hResSqLe : ratSq (P.res β i) ≤ f64ValRat (ivNextUp rR2) := by
    have h1 : ratSq (P.res β i) ≤ ratSq (f64ValRat rAbs) := by
      rw [show ratSq (P.res β i) = ratSq (P.res β i).abs by
        unfold ratSq; rw [rat_abs_eq]; split <;> grind]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hrAbsGe hrAbsGe
    exact Rat.le_trans h1 hr2Lo
  have hr2Tight : f64ValRat (ivNextUp rR2) ≤ ratSq (P.res β i) + fitRowErr := by
    have hsqExp : ratSq (f64ValRat rAbs) ≤ ratSq (P.res β i) + 2 * R.M_r * Δr + ratSq Δr := by
      have h1 := rat_mul_le_mul hrAbsNN hrAbsNN hrAbsLe hrAbsLe
      have h2 : ratSq ((P.res β i).abs + Δr) =
          ratSq (P.res β i) + 2 * (P.res β i).abs * Δr + ratSq Δr := by
        unfold ratSq; rw [rat_abs_eq]; split <;> grind
      have h3 := Rat.mul_le_mul_of_nonneg_right hResAbs (by grind : 0 ≤ 2 * Δr)
      unfold ratSq at *; grind
    have h4u := Rat.mul_le_mul_of_nonneg_left hrAbsSqLe (by have := u64_pos; grind : 0 ≤ 4 * u64)
    dsimp only [fitRowErr]; unfold ratSq at *; grind
  -- AM-GM bound on `fitRowErr`: `≤ (1/3) * r2Max + 5 * eta64`
  have hFitRowSmall : fitRowErr ≤ (1 / 3) * r2Max + 5 * eta64 := by
    have hMrSqLe : ratSq R.M_r ≤ r2Max :=
      rat_mul_le_mul R.M_r_nonneg R.M_r_nonneg (by grind) (by grind)
    have hamgm : 2 * R.M_r * pow2Z (-1057) ≤ (1 / 8) * ratSq R.M_r + 8 * ratSq (pow2Z (-1057)) := by
      have hsq : 0 ≤ ratSq (R.M_r / 2 - 4 * pow2Z (-1057)) := ratSq_nonneg _
      unfold ratSq at *; grind
    have hΔsq : ratSq Δr ≤ (1 / 128) * ratSq R.M_r + 2 * ratSq (pow2Z (-1057)) := by
      have h1 := rat_mul_le_mul hΔrNN hΔrNN hΔrLe hΔrLe
      have h2 : 0 ≤ ratSq ((1 / 16) * R.M_r - pow2Z (-1057)) := ratSq_nonneg _
      unfold ratSq at *; grind
    have hc2Eta : 10 * ratSq (pow2Z (-1057)) ≤ eta64 := by
      have h1 : ratSq (pow2Z (-1057)) = pow2Z (-2114) := by
        unfold ratSq; rw [← pow2Z_add]; rfl
      have h10 : (10 : Rat) ≤ pow2Z 4 := by rw [pow2Z_4_eq]; decide
      rw [h1]
      have h2 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 10) (Rat.le_of_lt (pow2Z_pos (-2114)))
        h10 Rat.le_refl (c := -2110) (by omega)
      unfold eta64; exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
    have h2MrΔ : 2 * R.M_r * Δr ≤ (1 / 8) * ratSq R.M_r + 2 * R.M_r * pow2Z (-1057) := by
      have hm := Rat.mul_le_mul_of_nonneg_left hΔrLe
        (by have := R.M_r_nonneg; grind : 0 ≤ 2 * R.M_r)
      unfold ratSq; grind
    have h4uLe : 4 * u64 ≤ 1 / 16 := by
      rw [four_u64_eq, ← pow2Z_neg4_eq]; exact pow2Z_le_of_le (by omega)
    have h4uR2 := Rat.mul_le_mul_of_nonneg_right h4uLe (ratSq_nonneg (R.M_r + Δr))
    have := ratSq_nonneg R.M_r; have := ratSq_nonneg (R.M_r + Δr)
    dsimp only [fitRowErr, r2Max] at *; grind
  -- Sum bound for `fitHi + ivNextUp rR2`
  let Mf := (P.n : Rat) * r2Max
  have hMfNN : 0 ≤ Mf := Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _)
  have hMf848 : Mf ≤ pow2Z 848 :=
    pow2Z_mul_le Rat.natCast_nonneg (ratSq_nonneg _) hnLe20 hr2Max828 (c := 848) (by omega)
  have hExactLe : rangeSum 0 (i.val + 1) (fun k => ratSq (P.res β k)) ≤ Mf := by
    have h1 : rangeSum 0 (i.val + 1) (fun k => ratSq (P.res β k)) ≤
        finSum (fun _ : Fin P.n => r2Max) := by
      unfold rangeSum
      refine finSum_le fun k => ?_
      by_cases hk : 0 ≤ k.val ∧ k.val < i.val + 1
      · simp only [hk.1, hk.2, and_self, ↓reduceIte]
        have hka : (P.res β k).abs ≤ R.M_r := by
          have h := leaf_primal_res_partial_abs (R := R) hβ k P.p (Nat.le_refl P.p)
          have heq : P.y k - rangeSum 0 P.p (fun q => P.X k q * β q) = P.res β k := by
            unfold UnifiedProb.res vecSub UnifiedProb.matVec rangeSum
            congr 1; exact finSum_congr fun q => by
              have : 0 ≤ q.val ∧ q.val < P.p := ⟨Nat.zero_le _, q.isLt⟩; simp [this]
          rwa [heq] at h
        have hsq : ratSq (P.res β k) = ratSq (P.res β k).abs := by
          unfold ratSq; rw [rat_abs_eq]; split <;> grind
        rw [hsq]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (by grind) (by grind)
      · simp only [hk, ↓reduceIte]; exact ratSq_nonneg _
    rw [finSum_const] at h1; exact h1
  have hStepSplit : rangeSum 0 (i.val + 1) (fun k => ratSq (P.res β k)) =
      rangeSum 0 i.val (fun k => ratSq (P.res β k)) + ratSq (P.res β i) :=
    rangeSum_step (Nat.zero_le _) i.isLt (fun k => ratSq (P.res β k))
  have h8nu : (P.n : Rat) * (8 * u64) ≤ 1 / 16 := by
    have h8u : 8 * u64 ≤ pow2Z (-50) := by
      have h4 := four_u64_eq
      have h50 : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
      grind
    have h1 := pow2Z_mul_le Rat.natCast_nonneg (by have := u64_pos; grind) hnLe20 h8u
      (c := -30) (by omega)
    exact Rat.le_trans h1 (pow2Z_neg4_eq ▸ pow2Z_le_of_le (by omega))
  have h13ne : (P.n : Rat) * (13 * eta64) ≤ pow2Z (-1050) := by
    have h13 : (13 : Rat) ≤ pow2Z 4 := by rw [pow2Z_4_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 13) (Rat.le_of_lt eta64_pos) h13
      eta64_le_pow2Z (c := -1070) (by omega)
    exact pow2Z_mul_le Rat.natCast_nonneg (by have := eta64_pos; grind) hnLe20 h1
      (c := -1050) (by omega)
  have hSumLe : f64ValRat fitHi + f64ValRat (ivNextUp rR2) ≤ (3 / 2) * Mf + pow2Z (-1050) := by
    have hi1 : ((i.val + 1 : Nat) : Rat) ≤ (P.n : Rat) := Rat.natCast_le_natCast.mpr i.isLt
    have hi0 : (i.val : Rat) ≤ (P.n : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt i.isLt)
    have hfrNN : 0 ≤ fitRowErr := by
      dsimp only [fitRowErr]
      have := Rat.mul_nonneg (by have := R.M_r_nonneg; grind : 0 ≤ 2 * R.M_r) hΔrNN
      have := ratSq_nonneg Δr
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) (ratSq_nonneg (R.M_r + Δr))
      have := eta64_pos; grind
    have haddNN : 0 ≤ 8 * u64 * Mf + 8 * eta64 := by
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64) hMfNN
      have := eta64_pos; grind
    have h1 := Rat.mul_le_mul_of_nonneg_right hi1 hfrNN
    have h2 := Rat.mul_le_mul_of_nonneg_right hi0 haddNN
    have h3 := Rat.mul_le_mul_of_nonneg_left hFitRowSmall (Rat.natCast_nonneg (a := P.n))
    have h4 := Rat.mul_le_mul_of_nonneg_right h8nu hMfNN
    have hcast : ((i.val + 1 : Nat) : Rat) = (i.val : Rat) + 1 := by simp [Rat.natCast_add]
    have hnf : (P.n : Rat) * ((1 / 3) * r2Max + 5 * eta64) =
        (1 / 3) * Mf + (P.n : Rat) * (5 * eta64) := by dsimp only [Mf]; grind
    have hna : (P.n : Rat) * (8 * u64 * Mf + 8 * eta64) =
        (P.n : Rat) * (8 * u64) * Mf + (P.n : Rat) * (8 * eta64) := by grind
    have hne : (P.n : Rat) * (5 * eta64) + (P.n : Rat) * (8 * eta64) =
        (P.n : Rat) * (13 * eta64) := by grind
    grind
  have hSumNN : 0 ≤ f64ValRat fitHi + f64ValRat (ivNextUp rR2) := by
    have h1 : 0 ≤ rangeSum 0 i.val (fun k => ratSq (P.res β k)) :=
      finSum_nonneg fun k => by split; exact ratSq_nonneg _; exact Rat.le_refl
    have h2 := ratSq_nonneg (P.res β i)
    grind
  have hSum849 : (3 / 2) * Mf + pow2Z (-1050) ≤ pow2Z 849 := by
    have h1 : (3 / 2) * Mf ≤ (3 / 2) * pow2Z 848 := by grind
    have h2 : pow2Z (-1050) ≤ (1 / 2) * pow2Z 848 := by
      have ha := pow2Z_le_of_le (show (-1050 : Int) ≤ 847 by omega)
      have hb : pow2Z 848 = 2 * pow2Z 847 := by rw [← pow2Z_add_one]; rfl
      rw [hb]; grind
    have h849 : pow2Z 849 = 2 * pow2Z 848 := by rw [← pow2Z_add_one]; rfl
    rw [h849]; grind
  have hSumAbs : (f64ValRat fitHi + f64ValRat (ivNextUp rR2)).abs ≤ pow2Z 849 := by
    rw [rat_abs_eq, ite_eq_left hSumNN]; exact Rat.le_trans hSumLe hSum849
  have ⟨hupF, hupL, hupU⟩ :=
    ivNextUp_fadd_tight hfitF hr2F hFit (Rat.le_trans hSumAbs (pow2Z_le_of_le (by omega)))
  rw [rat_abs_eq, ite_eq_left hSumNN] at hupU
  have h4uSum : 4 * u64 * (f64ValRat fitHi + f64ValRat (ivNextUp rR2)) + 4 * eta64 ≤
      8 * u64 * Mf + 8 * eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hSumLe (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h2 : 4 * u64 * pow2Z (-1050) ≤ eta64 := by
      rw [four_u64_eq, ← pow2Z_add]; unfold eta64; exact pow2Z_le_of_le (by omega)
    have h3 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMfNN
    have := eta64_pos; grind
  have hcast : ((i.val + 1 : Nat) : Rat) = (i.val : Rat) + 1 := by simp [Rat.natCast_add]
  refine ⟨hr2F, hupF, ?_, ?_⟩
  · rw [hStepSplit]; grind
  · rw [hStepSplit, hcast]; grind

set_option maxHeartbeats 400000 in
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
  have hMβb := R.hNoOverflow.2.2.1
  have hMρb := R.hNoOverflow.2.2.2.2.1
  have hbjSqNN : 0 ≤ β j * β j := ratSq_nonneg (β j)
  have hbjSqLe : ratSq (β j) ≤ ratSq R.M_β := by
    rw [show ratSq (β j) = ratSq (β j).abs by unfold ratSq; rw [rat_abs_eq]; split <;> grind]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hβabsJ hβabsJ
  have hb2Bd : (f64ValRat bjW * f64ValRat bjW).abs ≤ pow2Z 400 := by
    rw [hbjEq, rat_abs_eq, ite_eq_left hbjSqNN]
    exact Rat.le_trans hbjSqLe (pow2Z_mul_le R.hMβ R.hMβ hMβb hMβb (c := 400) (by omega))
  have ⟨hb2F, hb2Lo, hb2Hi⟩ :=
    ivNextUp_fmul_tight hbjF hbjF hB2 (Rat.le_trans hb2Bd (pow2Z_le_of_le (by omega)))
  rw [hbjEq] at hb2Lo hb2Hi
  rw [rat_abs_eq, ite_eq_left hbjSqNN] at hb2Hi
  have hb2NN : 0 ≤ f64ValRat (ivNextUp rB2) := Rat.le_trans (ratSq_nonneg (β j)) hb2Lo
  have h4uLe14 : 4 * u64 ≤ 1 / 16 := by
    rw [four_u64_eq, ← pow2Z_neg4_eq]; exact pow2Z_le_of_le (by omega)
  have hb2Le401 : f64ValRat (ivNextUp rB2) ≤ pow2Z 401 := by
    have h1 : f64ValRat (ivNextUp rB2) ≤ (1 + 4 * u64) * pow2Z 400 + 4 * eta64 := by
      have hm := Rat.mul_le_mul_of_nonneg_left
        (Rat.le_trans hbjSqLe (pow2Z_mul_le R.hMβ R.hMβ hMβb hMβb (c := 400) (by omega)))
        (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
      unfold ratSq at hm; grind
    have h2 : 4 * eta64 ≤ (1 / 2) * pow2Z 400 := by
      rw [four_eta64_eq]
      have ha := pow2Z_le_of_le (show (-1073 : Int) ≤ 399 by omega)
      have hb : pow2Z 400 = 2 * pow2Z 399 := by rw [← pow2Z_add_one]; rfl
      rw [hb]; grind
    have h401 : pow2Z 401 = 2 * pow2Z 400 := by rw [← pow2Z_add_one]; rfl
    have h4u400 := Rat.mul_le_mul_of_nonneg_right h4uLe14 (Rat.le_of_lt (pow2Z_pos 400))
    have := pow2Z_pos 400; rw [h401]; grind
  have hrb2NN : 0 ≤ f64ValRat rhoW * f64ValRat (ivNextUp rB2) :=
    Rat.mul_nonneg (hrhoEq ▸ P.hrho j) hb2NN
  have hrb2Bd : (f64ValRat rhoW * f64ValRat (ivNextUp rB2)).abs ≤ pow2Z 601 := by
    rw [rat_abs_eq, ite_eq_left hrb2NN, hrhoEq]
    exact pow2Z_mul_le (P.hrho j) hb2NN (Rat.le_trans (R.hrhoHi j) hMρb) hb2Le401
      (c := 601) (by omega)
  have ⟨hrb2F, hrb2Lo, hrb2Hi⟩ :=
    ivNextUp_fmul_tight hrhoF hb2F hRb2 (Rat.le_trans hrb2Bd (pow2Z_le_of_le (by omega)))
  rw [hrhoEq] at hrb2Lo
  rw [rat_abs_eq, ite_eq_left hrb2NN, hrhoEq] at hrb2Hi
  have hrb2NN' : 0 ≤ f64ValRat (ivNextUp rRb2) := Rat.le_trans (hrhoEq ▸ hrb2NN) hrb2Lo
  have hrb2Le602 : f64ValRat (ivNextUp rRb2) ≤ pow2Z 602 := by
    have h1 : f64ValRat (ivNextUp rRb2) ≤ (1 + 4 * u64) * pow2Z 601 + 4 * eta64 := by
      have hm := Rat.mul_le_mul_of_nonneg_left
        (by rw [rat_abs_eq, ite_eq_left hrb2NN, hrhoEq] at hrb2Bd; exact hrb2Bd)
        (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
      grind
    have h2 : 4 * eta64 ≤ (1 / 2) * pow2Z 601 := by
      rw [four_eta64_eq]
      have ha := pow2Z_le_of_le (show (-1073 : Int) ≤ 600 by omega)
      have hb : pow2Z 601 = 2 * pow2Z 600 := by rw [← pow2Z_add_one]; rfl
      rw [hb]; grind
    have h602 : pow2Z 602 = 2 * pow2Z 601 := by rw [← pow2Z_add_one]; rfl
    have h4u601 := Rat.mul_le_mul_of_nonneg_right h4uLe14 (Rat.le_of_lt (pow2Z_pos 601))
    have := pow2Z_pos 601; rw [h602]; grind
  have hqNN : 0 ≤ f64ValRat 0x3FE0000000000000#64 * f64ValRat (ivNextUp rRb2) := by
    rw [f64ValRat_half]; grind
  have hqBd : (f64ValRat 0x3FE0000000000000#64 * f64ValRat (ivNextUp rRb2)).abs ≤ pow2Z 602 := by
    rw [rat_abs_eq, ite_eq_left hqNN, f64ValRat_half]
    have := pow2Z_pos 602; grind
  have ⟨hqF, hqLo, hqHi⟩ :=
    ivNextUp_fmul_tight f64IsFinite_half hrb2F hQ (Rat.le_trans hqBd (pow2Z_le_of_le (by omega)))
  rw [f64ValRat_half] at hqLo
  rw [rat_abs_eq, ite_eq_left hqNN, f64ValRat_half] at hqHi
  have hqExactLe : (P.rho j / 2) * ratSq (β j) ≤ f64ValRat (ivNextUp rQ) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hb2Lo (P.hrho j)
    unfold ratSq at *; grind
  have hqTight : f64ValRat (ivNextUp rQ) ≤
      (P.rho j / 2) * ratSq (β j) + 16 * u64 * M_pen1 + (3 * R.M_ρ + 7) * eta64 := by
    have hρb2Le : P.rho j * ratSq (β j) ≤ 2 * M_pen1 := by
      have hlamNNj : 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j := R.hlamNN j
      have hl1 : 0 ≤ P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j) := by
        have := Rat.mul_nonneg hlamNNj.1
          (by unfold ratPosPart; split <;> grind : 0 ≤ ratPosPart (β j))
        have := Rat.mul_nonneg hlamNNj.2
          (by unfold ratNegPart; split <;> grind : 0 ≤ ratNegPart (β j))
        grind
      have hl0NN : 0 ≤ lam0 j := (hL0.2.2.2 j).2.2
      unfold UnifiedProb.penCoord at hCoordLeJ; split at hCoordLeJ <;> grind
    have h1 := Rat.mul_le_mul_of_nonneg_left hb2Hi (P.hrho j)
    have h2 : P.rho j * f64ValRat (ivNextUp rB2) ≤
        P.rho j * ratSq (β j) + 4 * u64 * (P.rho j * ratSq (β j)) + 4 * R.M_ρ * eta64 := by
      have hrhoHij : P.rho j ≤ R.M_ρ := R.hrhoHi j
      have hr := Rat.mul_le_mul_of_nonneg_right hrhoHij
        (by have := eta64_pos; grind : 0 ≤ 4 * eta64)
      unfold ratSq; grind
    have h3 : 4 * u64 * (P.rho j * f64ValRat (ivNextUp rB2)) ≤
        5 * u64 * (P.rho j * ratSq (β j)) + R.M_ρ * eta64 := by
      have hm := Rat.mul_le_mul_of_nonneg_left h2 (by have := u64_pos; grind : 0 ≤ 4 * u64)
      have hρbNN := Rat.mul_nonneg (P.hrho j) (ratSq_nonneg (β j))
      have huρbNN := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hρbNN
      have hReNN := Rat.mul_nonneg R.hMρ (Rat.le_of_lt eta64_pos)
      have ha := Rat.mul_le_mul_of_nonneg_right h4uLe14
        (by grind : 0 ≤ 4 * u64 * (P.rho j * ratSq (β j)))
      have hb := Rat.mul_le_mul_of_nonneg_right h4uLe14 (by grind : 0 ≤ 4 * R.M_ρ * eta64)
      grind
    have hrb2T : f64ValRat (ivNextUp rRb2) ≤
        P.rho j * ratSq (β j) + 9 * u64 * (P.rho j * ratSq (β j)) + (5 * R.M_ρ + 4) * eta64 := by
      grind
    have h4 : 4 * u64 * (1 / 2 * f64ValRat (ivNextUp rRb2)) ≤
        3 * u64 * (P.rho j * ratSq (β j)) + (1 / 2) * R.M_ρ * eta64 + eta64 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hrb2T (by have := u64_pos; grind : 0 ≤ 2 * u64)
      have ha := Rat.mul_le_mul_of_nonneg_right (show 9 * u64 ≤ 1 / 2 by grind)
        (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 2 * u64)
          (Rat.mul_nonneg (P.hrho j) (ratSq_nonneg (β j))))
      have hb := Rat.mul_le_mul_of_nonneg_right (show 10 * u64 ≤ 1 / 2 by grind)
        (Rat.mul_nonneg R.hMρ (Rat.le_of_lt eta64_pos))
      have hc := Rat.mul_le_mul_of_nonneg_right (show 8 * u64 ≤ 1 by grind) (Rat.le_of_lt eta64_pos)
      grind
    have h5 := Rat.mul_le_mul_of_nonneg_left hρb2Le (by have := u64_pos; grind : 0 ≤ 8 * u64)
    have h6 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ u64)
      (Rat.mul_nonneg (P.hrho j) (ratSq_nonneg (β j)))
    have := eta64_pos; grind
  rw [f64ValRat_half] at hqNN
  exact ⟨hqF, Rat.le_trans hqNN hqLo, hqExactLe, hqTight⟩

set_option maxHeartbeats 600000 in
/-- Pure step for a nonzero coordinate `j` in the penalty loop of
`bwen_l0_vsolv_leaf_primal_upper`. -/
public theorem leaf_primal_pen_coord_step {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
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
  have hMβb := R.hNoOverflow.2.2.1
  have hMlamB := R.hNoOverflow.2.2.2.1
  have hMρb := R.hNoOverflow.2.2.2.2.1
  have hMlam0B := hReg.2.2.2.1
  have hMlam0NN := hReg.2.2.1
  have hpLe4096 : (P.p : Rat) ≤ pow2Z 12 := by
    rw [pow2Z_12_eq]; exact Rat.natCast_le_natCast.mpr hL0.2.2.1
  have hβabs : ∀ q : Fin P.p, (β q).abs ≤ R.M_β := fun q => by
    have hq := hβ q; rw [hlo q, hhi q] at hq
    have hloB := (R.hbox q).1; have hhiB := (R.hbox q).2
    rw [rat_abs_le_iff] at hloB hhiB ⊢
    exact ⟨Rat.le_trans hloB.1 hq.1, Rat.le_trans hq.2 hhiB.2⟩
  have hCoordLe : ∀ q : Fin P.p,
      0 ≤ P.penCoord q (β q) + (if β q = 0 then 0 else lam0 q) ∧
      P.penCoord q (β q) + (if β q = 0 then 0 else lam0 q) ≤ M_pen1 := fun q => by
    have hlamNNq : 0 ≤ P.lamPos q ∧ 0 ≤ P.lamNeg q := R.hlamNN q
    have hlamHiq : P.lamPos q ≤ R.M_lam ∧ P.lamNeg q ≤ R.M_lam := R.hlam q
    have hrhoHiq : P.rho q ≤ R.M_ρ := R.hrhoHi q
    have hl1NN : 0 ≤ P.lamPos q * ratPosPart (β q) + P.lamNeg q * ratNegPart (β q) := by
      have h1 := Rat.mul_nonneg hlamNNq.1
        (by unfold ratPosPart; split <;> grind : 0 ≤ ratPosPart (β q))
      have h2 := Rat.mul_nonneg hlamNNq.2
        (by unfold ratNegPart; split <;> grind : 0 ≤ ratNegPart (β q))
      grind
    have hl1Le : P.lamPos q * ratPosPart (β q) + P.lamNeg q * ratNegPart (β q) ≤
        R.M_lam * R.M_β := by
      have hqa := hβabs q; rw [rat_abs_le_iff] at hqa
      unfold ratPosPart ratNegPart
      by_cases hpos : 0 ≤ β q
      · have h1 := rat_mul_le_mul hlamNNq.1 hpos hlamHiq.1 hqa.2
        split <;> split <;> grind
      · have hneg : 0 ≤ -β q := by grind
        have h1 := rat_mul_le_mul hlamNNq.2 hneg hlamHiq.2
          (show -β q ≤ R.M_β by have := hqa.1; grind)
        split <;> split <;> grind
    have hqNN : 0 ≤ (P.rho q / 2) * ratSq (β q) :=
      Rat.mul_nonneg (rat_div_nonneg (P.hrho q) (by decide)) (ratSq_nonneg _)
    have hqLe : (P.rho q / 2) * ratSq (β q) ≤ (1 / 2) * R.M_ρ * ratSq R.M_β := by
      have hsq : ratSq (β q) ≤ ratSq R.M_β := by
        rw [show ratSq (β q) = ratSq (β q).abs by unfold ratSq; rw [rat_abs_eq]; split <;> grind]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (hβabs q) (hβabs q)
      have h1 := rat_mul_le_mul (P.hrho q) (ratSq_nonneg (β q)) hrhoHiq hsq
      grind
    have hl0q := hReg.2.2.2.2 q
    have hl0NN : 0 ≤ lam0 q := (hL0.2.2.2 q).2.2
    unfold UnifiedProb.penCoord
    dsimp only [M_pen1, l0LeafCoordPenMax]
    split <;> grind
  have hMpen1NN : 0 ≤ M_pen1 := by
    have := hCoordLe j; grind
  have hMpen1Bd : M_pen1 ≤ pow2Z 602 := by
    dsimp only [M_pen1, l0LeafCoordPenMax]
    have h1 := pow2Z_mul_le R.hMlam R.hMβ hMlamB hMβb (c := 400) (by omega)
    have h2a := pow2Z_mul_le R.hMβ R.hMβ hMβb hMβb (c := 400) (by omega)
    have h2b := pow2Z_mul_le R.hMρ (ratSq_nonneg _) hMρb h2a (c := 600) (by omega)
    have h2 : (1 / 2) * R.M_ρ * ratSq R.M_β ≤ pow2Z 600 := by
      have := pow2Z_pos 600; grind
    have h12 := pow2Z_sum_le h1 h2 (k := 600) (c := 601) (by omega) (by omega) (by omega)
    exact pow2Z_sum_le h12 hMlam0B (k := 601) (c := 602) (by omega) (by omega) (by omega)
  -- 1. `l1_j`
  let abW := if 0 < β j then bjW else bjW ^^^ 0x8000000000000000#64
  have habF : f64IsFinite abW = true := by
    dsimp only [abW]; split
    · exact hbjF
    · rw [f64IsFinite_fneg]; exact hbjF
  have habEq : f64ValRat abW = (β j).abs := by
    dsimp only [abW]; split
    · rename_i hp; rw [hbjEq, rat_abs_eq, ite_eq_left (Rat.le_of_lt hp)]
    · rename_i hnp; rw [f64ValRat_neg, hbjEq, rat_abs_eq]; split <;> grind
  have hl1Exact : f64ValRat lamW * f64ValRat abW =
      P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j) := by
    rw [hlamEq, habEq]; unfold ratPosPart ratNegPart
    rw [rat_abs_eq]; split <;> split <;> grind
  have hl1NN : 0 ≤ f64ValRat lamW * f64ValRat abW := by
    rw [hlamEq, habEq]; split
    · exact Rat.mul_nonneg (R.hlamNN j).1 (rat_abs_nonneg _)
    · exact Rat.mul_nonneg (R.hlamNN j).2 (rat_abs_nonneg _)
  have hl1LeM : f64ValRat lamW * f64ValRat abW ≤ M_pen1 := by
    have h1 := hCoordLe j
    have hqNN : 0 ≤ (P.rho j / 2) * ratSq (β j) :=
      Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide)) (ratSq_nonneg _)
    have hl0NN : 0 ≤ lam0 j := (hL0.2.2.2 j).2.2
    rw [hl1Exact]; unfold UnifiedProb.penCoord at h1; split at h1 <;> grind
  have hl1Bd : (f64ValRat lamW * f64ValRat abW).abs ≤ pow2Z 602 := by
    rw [rat_abs_eq, ite_eq_left hl1NN]; exact Rat.le_trans hl1LeM hMpen1Bd
  have ⟨hl1F, hl1Lo, hl1Hi⟩ :=
    ivNextUp_fmul_tight hlamF habF hL1 (Rat.le_trans hl1Bd (pow2Z_le_of_le (by omega)))
  rw [rat_abs_eq, ite_eq_left hl1NN] at hl1Hi
  have hl1HiM : f64ValRat (ivNextUp rL1) ≤
      (P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j)) +
        4 * u64 * M_pen1 + 4 * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hl1LeM (by have := u64_pos; grind : 0 ≤ 4 * u64)
    rw [hl1Exact] at hl1Hi hm; grind
  -- 2. `b2_hi`, `rb2_hi`, `q_hi`
  have ⟨hqF, hqValNN, hqExactLe, hqTight⟩ :=
    leaf_primal_quad_coord_tight hL0 j hbjF hbjEq hrhoF hrhoEq hB2 hRb2 hQ
      (hβabs j) (hCoordLe j).2
  -- 3. Bound the 3 additions (`pen1`, `pen2`, `pen3`) against `S_cap`
  let pM := (P.p : Rat) * M_pen1
  have hpMNN : 0 ≤ pM := Rat.mul_nonneg Rat.natCast_nonneg hMpen1NN
  have hpMBd : pM ≤ pow2Z 614 :=
    pow2Z_mul_le Rat.natCast_nonneg hMpen1NN hpLe4096 hMpen1Bd (c := 614) (by omega)
  have h16pu : (P.p : Rat) * (16 * u64) ≤ 1 / 16 := by
    have h16 : (16 : Rat) ≤ pow2Z 4 := by rw [pow2Z_4_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 16) (Rat.le_of_lt u64_pos) h16 u64_le_pow2Z
      (c := -49) (by omega)
    have h2 := pow2Z_mul_le Rat.natCast_nonneg (by have := u64_pos; grind) hpLe4096 h1
      (c := -37) (by omega)
    exact Rat.le_trans h2 (pow2Z_neg4_eq ▸ pow2Z_le_of_le (by omega))
  have h48pe : (P.p : Rat) * (48 * eta64) ≤ pow2Z (-1056) := by
    have h48 : (48 : Rat) ≤ pow2Z 6 := by rw [pow2Z_6_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 48) (Rat.le_of_lt eta64_pos) h48
      eta64_le_pow2Z (c := -1068) (by omega)
    exact pow2Z_mul_le Rat.natCast_nonneg (by have := eta64_pos; grind) hpLe4096 h1
      (c := -1056) (by omega)
  have hPrevRangeLe :
      rangeSum 0 j.val (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) +
      (P.penCoord j (β j) + lam0 j) ≤ pM := by
    have hStep :
        rangeSum 0 (j.val + 1) (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) =
        rangeSum 0 j.val (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) +
        (P.penCoord j (β j) + lam0 j) := by
      rw [rangeSum_step (Nat.zero_le _) j.isLt]; simp [hbjNe]
    rw [← hStep]
    have h1 : rangeSum 0 (j.val + 1) (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) ≤
        finSum (fun _ : Fin P.p => M_pen1) := by
      unfold rangeSum
      refine finSum_le fun q => ?_
      split
      · exact (hCoordLe q).2
      · exact hMpen1NN
    rw [finSum_const] at h1; exact h1
  let rhoCap := (4 * (P.p : Rat) + 4) * R.M_ρ * eta64
  have hrhoCapNN : 0 ≤ rhoCap :=
    Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := P.p); grind) R.hMρ)
      (Rat.le_of_lt eta64_pos)
  have hrhoCapBd : rhoCap ≤ pow2Z (-858) := by
    have h1 : 4 * (P.p : Rat) + 4 ≤ pow2Z 15 := by
      have hp4096 : P.p ≤ 4096 := hL0.2.2.1
      rw [pow2Z_15_eq]; have := Rat.natCast_le_natCast.mpr hp4096; grind
    have h2 := pow2Z_mul_le (by have := Rat.natCast_nonneg (a := P.p); grind) R.hMρ h1 hMρb
      (c := 215) (by omega)
    exact pow2Z_mul_le
      (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := P.p); grind) R.hMρ)
      (Rat.le_of_lt eta64_pos) h2 eta64_le_pow2Z (c := -858) (by omega)
  have hjStepBound : (j.val : Rat) * penStepErr ≤
      (1 / 8) * pM + 4 * (P.p : Rat) * R.M_ρ * eta64 + pow2Z (-1056) := by
    have hjLe : (j.val : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt j.isLt)
    have hpsNN : 0 ≤ penStepErr := by
      dsimp only [penStepErr, penCoordErr]
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 32 * u64) hMpen1NN
      have := Rat.mul_nonneg (by have := R.hMρ; grind : 0 ≤ 32 + 4 * R.M_ρ) (Rat.le_of_lt eta64_pos)
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 16 * u64) hpMNN
      have := eta64_pos; grind
    have h1 := Rat.mul_le_mul_of_nonneg_right hjLe hpsNN
    have h2 : (P.p : Rat) * (32 * u64 * M_pen1) ≤ (1 / 16) * pM := by
      have h32 : 32 * u64 ≤ 1 / 16 := by
        have := four_u64_eq
        have h48 : pow2Z (-48) = 8 * pow2Z (-51) := by
          have a1 : pow2Z (-48) = 2 * pow2Z (-49) := by rw [← pow2Z_add_one]; rfl
          have a2 : pow2Z (-49) = 2 * pow2Z (-50) := by rw [← pow2Z_add_one]; rfl
          have a3 : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
          grind
        have hle := Rat.le_trans (show 32 * u64 ≤ pow2Z (-48) by grind)
          (pow2Z_neg4_eq ▸ pow2Z_le_of_le (show (-48 : Int) ≤ -4 by omega))
        exact hle
      have := Rat.mul_le_mul_of_nonneg_right h32 hpMNN; dsimp only [pM]; grind
    have h3 := Rat.mul_le_mul_of_nonneg_right h16pu hpMNN
    dsimp only [penStepErr, penCoordErr] at h1; grind
  have h20uM : 20 * u64 * M_pen1 ≤ (1 / 16) * pM := by
    have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr R.hDims.2.2.1
    have hmp : M_pen1 ≤ pM := by
      have := Rat.mul_le_mul_of_nonneg_right hp1 hMpen1NN; dsimp only [pM]; grind
    have h20 : 20 * u64 ≤ 1 / 16 := by
      have := four_u64_eq
      have h48 : pow2Z (-48) = 8 * pow2Z (-51) := by
        have a1 : pow2Z (-48) = 2 * pow2Z (-49) := by rw [← pow2Z_add_one]; rfl
        have a2 : pow2Z (-49) = 2 * pow2Z (-50) := by rw [← pow2Z_add_one]; rfl
        have a3 : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
        grind
      exact Rat.le_trans (show 20 * u64 ≤ pow2Z (-48) by have := u64_pos; grind)
        (pow2Z_neg4_eq ▸ pow2Z_le_of_le (show (-48 : Int) ≤ -4 by omega))
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hmp (by have := u64_pos; grind))
      (Rat.mul_le_mul_of_nonneg_right h20 hpMNN)
  have hAddCapErr : ∀ s : Rat, 0 ≤ s → s ≤ (5 / 4) * pM + rhoCap + pow2Z (-1053) →
      s ≤ pow2Z 616 ∧
      4 * u64 * s + 4 * eta64 ≤ 5 * u64 * pM + (1 / 3) * R.M_ρ * eta64 + (13 / 3) * eta64 := by
    intro s hs0 hsLe
    have h616 : (5 / 4) * pM + rhoCap + pow2Z (-1053) ≤ pow2Z 616 := by
      have h1 : (5 / 4) * pM ≤ (5 / 4) * pow2Z 614 := by grind
      have h2 := pow2Z_sum_le hrhoCapBd (Rat.le_refl (a := pow2Z (-1053))) (k := -858) (c := -857)
        (by omega) (by omega) (by omega)
      have h3 := Rat.le_trans h2 (pow2Z_le_of_le (show (-857 : Int) ≤ 614 by omega))
      have h615 : pow2Z 615 = 2 * pow2Z 614 := by rw [← pow2Z_add_one]; rfl
      have h616' : pow2Z 616 = 2 * pow2Z 615 := by rw [← pow2Z_add_one]; rfl
      have := pow2Z_pos 614; grind
    have h4uRho : 4 * u64 * rhoCap ≤ (1 / 3) * R.M_ρ * eta64 := by
      have h1 : 4 * u64 * (4 * (P.p : Rat) + 4) ≤ 1 / 3 := by
        have h15 : 4 * (P.p : Rat) + 4 ≤ pow2Z 15 := by
          have hp4096 : P.p ≤ 4096 := hL0.2.2.1
          rw [pow2Z_15_eq]; have := Rat.natCast_le_natCast.mpr hp4096; grind
        have h4u51 : 4 * u64 ≤ pow2Z (-51) := by rw [four_u64_eq]; exact Rat.le_refl
        have h2 := pow2Z_mul_le (by have := u64_pos; grind : 0 ≤ 4 * u64)
          (by have := Rat.natCast_nonneg (a := P.p); grind)
          h4u51 h15 (c := -36) (by omega)
        exact Rat.le_trans h2 (Rat.le_trans (pow2Z_le_of_le (show (-36 : Int) ≤ -2 by omega))
          (by rw [pow2Z_neg2_eq]; grind : pow2Z (-2) ≤ 1 / 3))
      have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.mul_nonneg R.hMρ (Rat.le_of_lt eta64_pos))
      dsimp only [rhoCap]; grind
    have h4uE : 4 * u64 * pow2Z (-1053) ≤ (1 / 3) * eta64 := by
      rw [four_u64_eq, ← pow2Z_add]
      have ha : pow2Z (-1104) ≤ pow2Z (-1077) := pow2Z_le_of_le (by omega)
      have hb : pow2Z (-1075) = 4 * pow2Z (-1077) := by
        have a1 : pow2Z (-1075) = 2 * pow2Z (-1076) := by rw [← pow2Z_add_one]; rfl
        have a2 : pow2Z (-1076) = 2 * pow2Z (-1077) := by rw [← pow2Z_add_one]; rfl
        grind
      unfold eta64; have := pow2Z_pos (-1077); grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hsLe (by have := u64_pos; grind : 0 ≤ 4 * u64)
    exact ⟨Rat.le_trans hsLe h616, by grind⟩
  have hPenNN : 0 ≤ f64ValRat penHi := by
    have h1 : 0 ≤ rangeSum 0 j.val (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) :=
      finSum_nonneg fun q => by split; exact (hCoordLe q).1; exact Rat.le_refl
    grind
  have hl1ValNN : 0 ≤ f64ValRat (ivNextUp rL1) := Rat.le_trans hl1NN hl1Lo
  have hl0ValNN : 0 ≤ f64ValRat lam0W := by rw [hl0Eq]; exact (hL0.2.2.2 j).2.2
  have h1056 : pow2Z (-1056) + 20 * eta64 ≤ pow2Z (-1055) := by
    have h20 : 20 * eta64 ≤ pow2Z (-1056) := by
      have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt eta64_pos)
        (by rw [pow2Z_5_eq]; decide : (20 : Rat) ≤ pow2Z 5) eta64_le_pow2Z (c := -1069) (by omega)
      exact Rat.le_trans h1 (pow2Z_le_of_le (by omega))
    have h55 : pow2Z (-1055) = 2 * pow2Z (-1056) := by rw [← pow2Z_add_one]; rfl
    rw [h55]; grind
  have h1055 : pow2Z (-1055) + 20 * eta64 ≤ pow2Z (-1054) := by
    have h20 : 20 * eta64 ≤ pow2Z (-1055) := by
      have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt eta64_pos)
        (by rw [pow2Z_5_eq]; decide : (20 : Rat) ≤ pow2Z 5) eta64_le_pow2Z (c := -1069) (by omega)
      exact Rat.le_trans h1 (pow2Z_le_of_le (by omega))
    have h54 : pow2Z (-1054) = 2 * pow2Z (-1055) := by rw [← pow2Z_add_one]; rfl
    rw [h54]; grind
  have h1054 : pow2Z (-1054) + 20 * eta64 ≤ pow2Z (-1053) := by
    have h20 : 20 * eta64 ≤ pow2Z (-1054) := by
      have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt eta64_pos)
        (by rw [pow2Z_5_eq]; decide : (20 : Rat) ≤ pow2Z 5) eta64_le_pow2Z (c := -1069) (by omega)
      exact Rat.le_trans h1 (pow2Z_le_of_le (by omega))
    have h53 : pow2Z (-1053) = 2 * pow2Z (-1054) := by rw [← pow2Z_add_one]; rfl
    rw [h53]; grind
  have hpenJ : P.penCoord j (β j) =
      P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j) +
      (P.rho j / 2) * ratSq (β j) := rfl
  have hpenBd : f64ValRat penHi ≤
      rangeSum 0 j.val (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) +
        (1 / 8) * pM + 4 * (P.p : Rat) * R.M_ρ * eta64 + pow2Z (-1056) := by
    dsimp only [penStepErr, penCoordErr] at hPrevU hjStepBound; grind
  -- Addition 1: `pen1 = ivNextUp (penHi + l1_j)`
  have hS1NN : 0 ≤ f64ValRat penHi + f64ValRat (ivNextUp rL1) := by grind
  have hS1Le : f64ValRat penHi + f64ValRat (ivNextUp rL1) ≤
      (5 / 4) * pM + rhoCap + pow2Z (-1053) := by
    have hq0 : 0 ≤ (P.rho j / 2) * ratSq (β j) :=
      Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)
    have hl00 : 0 ≤ lam0 j := (hL0.2.2.2 j).2.2
    have hρ0 := Rat.mul_nonneg R.hMρ (Rat.le_of_lt eta64_pos)
    have hu0 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMpen1NN
    have he0 := eta64_pos
    dsimp only [rhoCap]; grind
  have ⟨hS1Bd, hS1Err⟩ := hAddCapErr _ hS1NN hS1Le
  have hS1Abs : (f64ValRat penHi + f64ValRat (ivNextUp rL1)).abs ≤ pow2Z 616 := by
    rw [rat_abs_eq, ite_eq_left hS1NN]; exact hS1Bd
  have ⟨hp1F, hp1Lo, hp1Hi⟩ :=
    ivNextUp_fadd_tight hpenF hl1F hPen1 (Rat.le_trans hS1Abs (pow2Z_le_of_le (by omega)))
  rw [rat_abs_eq, ite_eq_left hS1NN] at hp1Hi
  have hp1Step : f64ValRat (ivNextUp rPen1) ≤ f64ValRat penHi + f64ValRat (ivNextUp rL1) +
      (5 * u64 * pM + (1 / 3) * R.M_ρ * eta64 + (13 / 3) * eta64) := by grind
  -- Addition 2: `pen2 = ivNextUp (pen1 + q_hi)`
  have hS2NN : 0 ≤ f64ValRat (ivNextUp rPen1) + f64ValRat (ivNextUp rQ) := by grind
  have hS2Le : f64ValRat (ivNextUp rPen1) + f64ValRat (ivNextUp rQ) ≤
      (5 / 4) * pM + rhoCap + pow2Z (-1053) := by
    have hl00 : 0 ≤ lam0 j := (hL0.2.2.2 j).2.2
    have h5u : 5 * u64 * pM ≤ (1 / 32) * pM := by
      have : 5 * u64 ≤ 1 / 32 := by
        have := four_u64_eq
        exact Rat.le_trans (show 5 * u64 ≤ pow2Z (-50) by
          have : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
          have := u64_pos; grind)
          (Rat.le_trans (pow2Z_le_of_le (show (-50 : Int) ≤ -5 by omega))
            (by rw [pow2Z_neg5_eq]; grind : pow2Z (-5) ≤ 1 / 32))
      exact Rat.mul_le_mul_of_nonneg_right this hpMNN
    have hρ0 := Rat.mul_nonneg R.hMρ (Rat.le_of_lt eta64_pos)
    have he0 := eta64_pos
    dsimp only [rhoCap]; grind
  have ⟨hS2Bd, hS2Err⟩ := hAddCapErr _ hS2NN hS2Le
  have hS2Abs : (f64ValRat (ivNextUp rPen1) + f64ValRat (ivNextUp rQ)).abs ≤ pow2Z 616 := by
    rw [rat_abs_eq, ite_eq_left hS2NN]; exact hS2Bd
  have ⟨hp2F, hp2Lo, hp2Hi⟩ :=
    ivNextUp_fadd_tight hp1F hqF hPen2 (Rat.le_trans hS2Abs (pow2Z_le_of_le (by omega)))
  rw [rat_abs_eq, ite_eq_left hS2NN] at hp2Hi
  have hp2Step : f64ValRat (ivNextUp rPen2) ≤
      f64ValRat (ivNextUp rPen1) + f64ValRat (ivNextUp rQ) +
      (5 * u64 * pM + (1 / 3) * R.M_ρ * eta64 + (13 / 3) * eta64) := by grind
  -- Addition 3: `pen3 = ivNextUp (pen2 + lam0[j])`
  have hS3NN : 0 ≤ f64ValRat (ivNextUp rPen2) + f64ValRat lam0W := by grind
  have hS3Le : f64ValRat (ivNextUp rPen2) + f64ValRat lam0W ≤
      (5 / 4) * pM + rhoCap + pow2Z (-1053) := by
    have h10u : 10 * u64 * pM ≤ (1 / 32) * pM := by
      have : 10 * u64 ≤ 1 / 32 := by
        have := four_u64_eq
        have h49 : pow2Z (-49) = 4 * pow2Z (-51) := by
          have a1 : pow2Z (-49) = 2 * pow2Z (-50) := by rw [← pow2Z_add_one]; rfl
          have a2 : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
          grind
        exact Rat.le_trans (show 10 * u64 ≤ pow2Z (-49) by have := u64_pos; grind)
          (Rat.le_trans (pow2Z_le_of_le (show (-49 : Int) ≤ -5 by omega))
            (by rw [pow2Z_neg5_eq]; grind : pow2Z (-5) ≤ 1 / 32))
      exact Rat.mul_le_mul_of_nonneg_right this hpMNN
    have hρ0 := Rat.mul_nonneg R.hMρ (Rat.le_of_lt eta64_pos)
    have he0 := eta64_pos
    dsimp only [rhoCap]; rw [hl0Eq]; grind
  have ⟨hS3Bd, hS3Err⟩ := hAddCapErr _ hS3NN hS3Le
  have hS3Abs : (f64ValRat (ivNextUp rPen2) + f64ValRat lam0W).abs ≤ pow2Z 616 := by
    rw [rat_abs_eq, ite_eq_left hS3NN]; exact hS3Bd
  have ⟨hp3F, hp3Lo, hp3Hi⟩ :=
    ivNextUp_fadd_tight hp2F hl0F hPen3 (Rat.le_trans hS3Abs (pow2Z_le_of_le (by omega)))
  rw [rat_abs_eq, ite_eq_left hS3NN] at hp3Hi
  have hp3Step : f64ValRat (ivNextUp rPen3) ≤
      f64ValRat (ivNextUp rPen2) + f64ValRat lam0W +
      (5 * u64 * pM + (1 / 3) * R.M_ρ * eta64 + (13 / 3) * eta64) := by grind
  have hStep :
      rangeSum 0 (j.val + 1) (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) =
      rangeSum 0 j.val (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) +
      (P.penCoord j (β j) + lam0 j) := by
    rw [rangeSum_step (Nat.zero_le _) j.isLt]; simp [hbjNe]
  have hcast : ((j.val + 1 : Nat) : Rat) = (j.val : Rat) + 1 := by simp [Rat.natCast_add]
  have hMu := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMpen1NN
  have hpMu := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hpMNN
  have hRe := Rat.mul_nonneg R.hMρ (Rat.le_of_lt eta64_pos)
  have he := eta64_pos
  refine ⟨hp3F, ?_, ?_⟩
  · rw [hStep, hpenJ]; rw [hl1Exact] at hl1Lo; rw [hl0Eq] at hp3Lo; grind
  · rw [hStep, hcast, hpenJ]
    rw [hl0Eq] at hp3Step
    dsimp only [penStepErr, penCoordErr, pM] at hPrevU hp1Step hp2Step hp3Step hpMu ⊢
    grind

/-- Final combination step for `half_fit_hi` and `p_hi = ivNextUp(half_fit_hi + pen_hi)`
under `L0CompleteRegime`. -/
public theorem leaf_primal_final_step {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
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
  have hBds := l0_regime_pow2_bounds R hL0.2.2.1
  have hMr413 : R.M_r ≤ pow2Z 413 := hBds.1
  have hpLe4096 : (P.p : Rat) ≤ pow2Z 12 := by
    rw [pow2Z_12_eq]; exact Rat.natCast_le_natCast.mpr hL0.2.2.1
  have hnLe20 : (P.n : Rat) ≤ pow2Z 20 := by
    rw [pow2Z_20_eq]; exact Rat.natCast_le_natCast.mpr R.hDims.2.1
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
  have hΔrNN : 0 ≤ Δr := by
    dsimp only [Δr, l0LeafPrimalResErr]
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) R.M_r_nonneg
    have := eta64_pos; exact Rat.mul_nonneg Rat.natCast_nonneg (by grind)
  have hMrΔ414 : R.M_r + Δr ≤ pow2Z 414 := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt u64_pos) h20 u64_le_pow2Z
      (c := -48) (by omega)
    have h2 := pow2Z_mul_le Rat.natCast_nonneg (by have := u64_pos; grind) hpLe4096 h1
      (c := -36) (by omega)
    have h3 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt eta64_pos) h20
      eta64_le_pow2Z (c := -1070) (by omega)
    have h4 := pow2Z_mul_le Rat.natCast_nonneg (by have := eta64_pos; grind) hpLe4096 h3
      (c := -1057) (by omega)
    have h2' : (P.p : Rat) * (20 * u64) ≤ 1 / 16 :=
      Rat.le_trans h2 (by rw [← pow2Z_neg4_eq]; exact pow2Z_le_of_le (by omega))
    have hm := Rat.mul_le_mul_of_nonneg_right h2' R.M_r_nonneg
    have he : pow2Z (-1057) ≤ (1 / 2) * pow2Z 413 := by
      have ha := pow2Z_le_of_le (show (-1057 : Int) ≤ 412 by omega)
      have hb : pow2Z 413 = 2 * pow2Z 412 := by rw [← pow2Z_add_one]; rfl
      rw [hb]; grind
    have h414 : pow2Z 414 = 2 * pow2Z 413 := by rw [← pow2Z_add_one]; rfl
    have := R.M_r_nonneg; have := pow2Z_pos 413
    dsimp only [Δr, l0LeafPrimalResErr]; rw [h414]; grind
  have hr2Max828 : r2Max ≤ pow2Z 828 :=
    pow2Z_mul_le (by have := R.M_r_nonneg; grind) (by have := R.M_r_nonneg; grind)
      hMrΔ414 hMrΔ414 (c := 828) (by omega)
  have hNormSqLe : normSq (P.res β) ≤ (P.n : Rat) * r2Max := by
    have h1 : normSq (P.res β) ≤ finSum (fun _ : Fin P.n => r2Max) := by
      unfold normSq
      refine finSum_le fun i => ?_
      have h := leaf_primal_res_partial_abs (R := R) hβ i P.p (Nat.le_refl P.p)
      have heq : P.y i - rangeSum 0 P.p (fun q => P.X i q * β q) = P.res β i := by
        unfold UnifiedProb.res vecSub UnifiedProb.matVec rangeSum
        congr 1; exact finSum_congr fun q => by
          have : 0 ≤ q.val ∧ q.val < P.p := ⟨Nat.zero_le _, q.isLt⟩; simp [this]
      rw [heq] at h
      rw [show ratSq (P.res β i) = ratSq (P.res β i).abs by
        unfold ratSq; rw [rat_abs_eq]; split <;> grind]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (by grind) (by grind)
    rw [finSum_const] at h1; exact h1
  have hFitLeMfit : f64ValRat fitHi ≤ M_fit := by dsimp only [M_fit]; grind
  have hMfit850 : M_fit ≤ pow2Z 850 := by
    have hnr : (P.n : Rat) * r2Max ≤ pow2Z 848 :=
      pow2Z_mul_le Rat.natCast_nonneg (ratSq_nonneg _) hnLe20 hr2Max828 (c := 848) (by omega)
    have hfr829 : fitRowErr ≤ pow2Z 829 := by
      have h1 : 2 * R.M_r * Δr + ratSq Δr ≤ r2Max := by
        have := ratSq_nonneg R.M_r; unfold r2Max ratSq at *; grind
      have h2 : 4 * u64 * r2Max ≤ (1 / 2) * pow2Z 828 := by
        have h4uH : 4 * u64 ≤ 1 / 2 := by
          rw [four_u64_eq, ← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
        have hmul := Rat.mul_le_mul_of_nonneg_right h4uH (ratSq_nonneg (R.M_r + Δr))
        dsimp only [r2Max] at hr2Max828 ⊢; grind
      have h3 : 4 * eta64 ≤ (1 / 2) * pow2Z 828 := by
        rw [four_eta64_eq]
        have ha := pow2Z_le_of_le (show (-1073 : Int) ≤ 827 by omega)
        have hb : pow2Z 828 = 2 * pow2Z 827 := by rw [← pow2Z_add_one]; rfl
        rw [hb]; grind
      have h829 : pow2Z 829 = 2 * pow2Z 828 := by rw [← pow2Z_add_one]; rfl
      dsimp only [fitRowErr]; rw [h829]; grind
    have hfs1 : (P.n : Rat) * fitRowErr ≤ pow2Z 849 := by
      have hfrNN : 0 ≤ fitRowErr := by
        dsimp only [fitRowErr]
        have := Rat.mul_nonneg (by have := R.M_r_nonneg; grind : 0 ≤ 2 * R.M_r) hΔrNN
        have := ratSq_nonneg Δr
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) (ratSq_nonneg (R.M_r + Δr))
        have := eta64_pos; grind
      exact pow2Z_mul_le Rat.natCast_nonneg hfrNN hnLe20 hfr829 (c := 849) (by omega)
    have hfs2 : (P.n : Rat) * (8 * u64 * ((P.n : Rat) * r2Max) + 8 * eta64) ≤ pow2Z 848 := by
      have h8u : 8 * u64 ≤ pow2Z (-50) := by
        have := four_u64_eq
        have : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
        grind
      have h8e : 8 * eta64 ≤ pow2Z (-1072) := by
        have := four_eta64_eq
        have : pow2Z (-1072) = 2 * pow2Z (-1073) := by rw [← pow2Z_add_one]; rfl
        grind
      have ha := pow2Z_mul_le (by have := u64_pos; grind : 0 ≤ 8 * u64)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg (R.M_r + Δr))) h8u hnr
        (c := 798) (by omega)
      have hb := pow2Z_sum_le ha h8e (k := 798) (c := 799) (by omega) (by omega) (by omega)
      have hnn : 0 ≤ 8 * u64 * ((P.n : Rat) * r2Max) + 8 * eta64 := by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64)
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg (R.M_r + Δr)))
        have := eta64_pos; dsimp only [r2Max]; grind
      have hc := pow2Z_mul_le Rat.natCast_nonneg hnn hnLe20 hb (c := 819) (by omega)
      exact Rat.le_trans hc (pow2Z_le_of_le (by omega))
    have h849 : pow2Z 849 = 2 * pow2Z 848 := by rw [← pow2Z_add_one]; rfl
    have h850 : pow2Z 850 = 2 * pow2Z 849 := by rw [← pow2Z_add_one]; rfl
    have := pow2Z_pos 848; dsimp only [M_fit, fitSumErr]; grind
  have hFitNN : 0 ≤ f64ValRat fitHi := Rat.le_trans (normSq_nonneg _) hFitL
  have hHalfNN : 0 ≤ f64ValRat 0x3FE0000000000000#64 * f64ValRat fitHi := by
    rw [f64ValRat_half]; grind
  have hHalfBd : (f64ValRat 0x3FE0000000000000#64 * f64ValRat fitHi).abs ≤ pow2Z 850 := by
    rw [rat_abs_eq, ite_eq_left hHalfNN, f64ValRat_half]
    have := pow2Z_pos 850; grind
  have ⟨hhF, hhLo, hhHi⟩ :=
    ivNextUp_fmul_tight f64IsFinite_half hfitF hHalf
      (Rat.le_trans hHalfBd (pow2Z_le_of_le (by omega)))
  rw [f64ValRat_half] at hhLo
  rw [rat_abs_eq, ite_eq_left hHalfNN, f64ValRat_half] at hhHi
  have hhTight : f64ValRat (ivNextUp rHalf) ≤ (1 / 2) * normSq (P.res β) + halfFitErr := by
    have hm := Rat.mul_le_mul_of_nonneg_left
      (by grind : (1 / 2) * f64ValRat fitHi ≤ (1 / 2) * M_fit)
      (by have := u64_pos; grind : 0 ≤ 4 * u64)
    dsimp only [halfFitErr]; grind
  -- Bound `penHi` & `M_tot`
  have hPenExactLe : finSum (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) ≤
      (P.p : Rat) * M_pen1 := by
    have h1 : finSum (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) ≤
        finSum (fun _ : Fin P.p => M_pen1) := by
      refine finSum_le fun q => ?_
      have hq := hβ q; rw [hlo q, hhi q] at hq
      have hloB := (R.hbox q).1; have hhiB := (R.hbox q).2
      rw [rat_abs_le_iff] at hloB hhiB
      have hqa : (β q).abs ≤ R.M_β := by
        rw [rat_abs_le_iff]; exact ⟨Rat.le_trans hloB.1 hq.1, Rat.le_trans hq.2 hhiB.2⟩
      have hlamNNq : 0 ≤ P.lamPos q ∧ 0 ≤ P.lamNeg q := R.hlamNN q
      have hlamHiq : P.lamPos q ≤ R.M_lam ∧ P.lamNeg q ≤ R.M_lam := R.hlam q
      have hrhoHiq : P.rho q ≤ R.M_ρ := R.hrhoHi q
      have hl1 : P.lamPos q * ratPosPart (β q) + P.lamNeg q * ratNegPart (β q) ≤
          R.M_lam * R.M_β := by
        unfold ratPosPart ratNegPart
        by_cases hpos : 0 ≤ β q
        · have h1 := rat_mul_le_mul hlamNNq.1 hpos hlamHiq.1
            (by rw [rat_abs_le_iff] at hqa; exact hqa.2)
          split <;> split <;> grind
        · have hneg : 0 ≤ -β q := by grind
          have h1 := rat_mul_le_mul hlamNNq.2 hneg hlamHiq.2
            (show -β q ≤ R.M_β by have := (rat_abs_le_iff.mp hqa).1; grind)
          split <;> split <;> grind
      have hsq : ratSq (β q) ≤ ratSq R.M_β := by
        rw [show ratSq (β q) = ratSq (β q).abs by unfold ratSq; rw [rat_abs_eq]; split <;> grind]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hqa hqa
      have hqLe := rat_mul_le_mul (P.hrho q) (ratSq_nonneg (β q)) hrhoHiq hsq
      have hl0q := hReg.2.2.2.2 q
      have hMlam0NN := hReg.2.2.1
      unfold UnifiedProb.penCoord; dsimp only [M_pen1, l0LeafCoordPenMax]; split <;> grind
    rw [finSum_const] at h1; exact h1
  have hPenNN : 0 ≤ f64ValRat penHi := by
    have h1 : 0 ≤ finSum (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) := by
      refine finSum_nonneg fun q => ?_
      have hlamNNq : 0 ≤ P.lamPos q ∧ 0 ≤ P.lamNeg q := R.hlamNN q
      have := Rat.mul_nonneg hlamNNq.1
        (by unfold ratPosPart; split <;> grind : 0 ≤ ratPosPart (β q))
      have := Rat.mul_nonneg hlamNNq.2
        (by unfold ratNegPart; split <;> grind : 0 ≤ ratNegPart (β q))
      have := Rat.mul_nonneg (rat_div_nonneg (P.hrho q) (by decide : (0 : Rat) < 2))
        (ratSq_nonneg (β q))
      have := (hL0.2.2.2 q).2.2
      unfold UnifiedProb.penCoord; split <;> grind
    grind
  have hTotNN : 0 ≤ f64ValRat (ivNextUp rHalf) + f64ValRat penHi := by grind
  have hTotLeMtot : f64ValRat (ivNextUp rHalf) + f64ValRat penHi ≤ M_tot := by
    dsimp only [M_tot, M_fit]
    have hfsNN : 0 ≤ fitSumErr := by
      dsimp only [fitSumErr, fitRowErr]
      have a1 := Rat.mul_nonneg (by have := R.M_r_nonneg; grind : 0 ≤ 2 * R.M_r) hΔrNN
      have a2 := ratSq_nonneg Δr
      have a3 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
        (ratSq_nonneg (R.M_r + Δr))
      have a4 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg (R.M_r + Δr)))
      have := eta64_pos
      have b1 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
        (by grind : 0 ≤ 2 * R.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64)
      have b2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
        (by grind : 0 ≤ 8 * u64 * ((P.n : Rat) * r2Max) + 8 * eta64)
      grind
    grind
  have hMtot855 : M_tot ≤ pow2Z 855 := by
    have hMpen1Bd : M_pen1 ≤ pow2Z 602 := by
      dsimp only [M_pen1, l0LeafCoordPenMax]
      have h1 := pow2Z_mul_le R.hMlam R.hMβ R.hNoOverflow.2.2.2.1 R.hNoOverflow.2.2.1
        (c := 400) (by omega)
      have h2a := pow2Z_mul_le R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1
        (c := 400) (by omega)
      have h2b := pow2Z_mul_le R.hMρ (ratSq_nonneg _) R.hNoOverflow.2.2.2.2.1 h2a
        (c := 600) (by omega)
      have h2 : (1 / 2) * R.M_ρ * ratSq R.M_β ≤ pow2Z 600 := by have := pow2Z_pos 600; grind
      have h12 := pow2Z_sum_le h1 h2 (k := 600) (c := 601) (by omega) (by omega) (by omega)
      exact pow2Z_sum_le h12 hReg.2.2.2.1 (k := 601) (c := 602)
        (by omega) (by omega) (by omega)
    have hMpen1NN : 0 ≤ M_pen1 := by
      dsimp only [M_pen1, l0LeafCoordPenMax]
      have := Rat.mul_nonneg R.hMlam R.hMβ
      have := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β)
      have := hReg.2.2.1; grind
    have hpM614 : (P.p : Rat) * M_pen1 ≤ pow2Z 614 :=
      pow2Z_mul_le Rat.natCast_nonneg hMpen1NN hpLe4096 hMpen1Bd (c := 614) (by omega)
    have hhh851 : halfFitErr ≤ pow2Z 851 := by
      have hfsLe : fitSumErr ≤ M_fit := by
        dsimp only [M_fit]
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg (R.M_r + Δr)); grind
      have h4uLe : 4 * u64 ≤ 1 := by
        rw [four_u64_eq, ← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have hMfitNN : 0 ≤ M_fit := by
        have := Rat.le_trans hFitNN hFitLeMfit; exact this
      have hm := Rat.mul_le_mul_of_nonneg_right h4uLe (by grind : 0 ≤ (1 / 2) * M_fit)
      have he : 4 * eta64 ≤ pow2Z 850 := by
        rw [four_eta64_eq]; exact pow2Z_le_of_le (by omega)
      have h851 : pow2Z 851 = 2 * pow2Z 850 := by rw [← pow2Z_add_one]; rfl
      dsimp only [halfFitErr]; rw [h851]; grind
    have hps620 : penSumErr ≤ pow2Z 620 := by
      have h1 : penCoordErr ≤ pow2Z 603 := by
        dsimp only [penCoordErr]
        have ha := pow2Z_mul_le (by have := u64_pos; grind : 0 ≤ 32 * u64) hMpen1NN
          (by rw [← pow2Z_5_eq]; unfold u64; rw [← pow2Z_add]; exact Rat.le_refl :
            32 * u64 ≤ pow2Z (-48)) hMpen1Bd (c := 554) (by omega)
        have hb : (32 + 4 * R.M_ρ) * eta64 ≤ pow2Z (-870) := by
          have hρ : 32 + 4 * R.M_ρ ≤ pow2Z 203 := by
            have h202 : 4 * R.M_ρ ≤ pow2Z 202 := by
              rw [← pow2Z_2_eq]; exact pow2Z_mul_le (Rat.le_of_lt (pow2Z_pos 2)) R.hMρ
                Rat.le_refl R.hNoOverflow.2.2.2.2.1 (c := 202) (by omega)
            have h32 : (32 : Rat) ≤ pow2Z 202 :=
              Rat.le_trans (by rw [pow2Z_5_eq]; exact Rat.le_refl)
              (pow2Z_le_of_le (by omega))
            have h203 : pow2Z 203 = 2 * pow2Z 202 := by rw [← pow2Z_add_one]; rfl
            rw [h203]; grind
          exact pow2Z_mul_le (by have := R.hMρ; grind) (Rat.le_of_lt eta64_pos) hρ eta64_le_pow2Z
            (c := -870) (by omega)
        have htot := pow2Z_sum_le ha hb (k := 554) (c := 555) (by omega) (by omega) (by omega)
        exact Rat.le_trans htot (pow2Z_le_of_le (by omega))
      have h2 : 16 * u64 * ((P.p : Rat) * M_pen1) + 16 * eta64 ≤ pow2Z 603 := by
        have h16u : 16 * u64 ≤ pow2Z (-49) := by
          rw [← pow2Z_4_eq]; unfold u64; rw [← pow2Z_add]; exact Rat.le_refl
        have h16e : 16 * eta64 ≤ pow2Z (-1070) := by
          rw [← pow2Z_4_eq]; unfold eta64; rw [← pow2Z_add]; exact pow2Z_le_of_le (by omega)
        have ha := pow2Z_mul_le (by have := u64_pos; grind : 0 ≤ 16 * u64)
          (Rat.mul_nonneg Rat.natCast_nonneg hMpen1NN) h16u hpM614 (c := 565) (by omega)
        have hb := pow2Z_sum_le ha h16e (k := 565) (c := 566) (by omega) (by omega) (by omega)
        exact Rat.le_trans hb (pow2Z_le_of_le (by omega))
      have h12 := pow2Z_sum_le h1 h2 (k := 603) (c := 604) (by omega) (by omega) (by omega)
      have hpcNN : 0 ≤ penCoordErr + 16 * u64 * ((P.p : Rat) * M_pen1) + 16 * eta64 := by
        dsimp only [penCoordErr]
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 32 * u64) hMpen1NN
        have := Rat.mul_nonneg (by have := R.hMρ; grind : 0 ≤ 32 + 4 * R.M_ρ)
          (Rat.le_of_lt eta64_pos)
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 16 * u64)
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hMpen1NN)
        have := eta64_pos; grind
      have h3 := pow2Z_mul_le Rat.natCast_nonneg hpcNN hpLe4096 (by grind : _ ≤ pow2Z 604)
        (c := 616) (by omega)
      exact Rat.le_trans h3 (pow2Z_le_of_le (by omega))
    have ha := pow2Z_sum_le (by have := pow2Z_pos 850; grind : (1 / 2) * M_fit ≤ pow2Z 850) hpM614
      (k := 850) (c := 851) (by omega) (by omega) (by omega)
    have hb := pow2Z_sum_le hhh851 hps620 (k := 851) (c := 852) (by omega) (by omega) (by omega)
    have hc := pow2Z_sum_le ha hb (k := 852) (c := 853) (by omega) (by omega) (by omega)
    exact Rat.le_trans (by dsimp only [M_tot]; grind) (Rat.le_trans hc (pow2Z_le_of_le (by omega)))
  have hTotAbs : (f64ValRat (ivNextUp rHalf) + f64ValRat penHi).abs ≤ pow2Z 855 := by
    rw [rat_abs_eq, ite_eq_left hTotNN]; exact Rat.le_trans hTotLeMtot hMtot855
  have ⟨htF, htLo, htHi⟩ :=
    ivNextUp_fadd_tight hhF hpenF hTot (Rat.le_trans hTotAbs (pow2Z_le_of_le (by omega)))
  rw [rat_abs_eq, ite_eq_left hTotNN] at htHi
  have h4uMtot := Rat.mul_le_mul_of_nonneg_left hTotLeMtot (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hObjEq : unifiedL0Obj P lam0 β =
      (1 / 2) * normSq (P.res β) +
      finSum (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) := by
    unfold unifiedL0Obj
    congr 1
    exact finSum_congr fun q => by grind
  refine ⟨hhF, htF, ?_, ?_⟩
  · rw [hObjEq]; grind
  · rw [hObjEq]; unfold l0LeafPrimalFpErr
    dsimp only [Δr, r2Max, fitRowErr, fitSumErr, M_fit, halfFitErr, M_pen1,
      penCoordErr, penSumErr, M_tot] at *
    grind

/-! ## 2. `bwen_l0_vsolv_half_conj_hi_wp` -/

set_option maxHeartbeats 600000 in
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
  sym =>
    fsteps
    · -- Goal 0: `bar_c <= 0.0` -> `0.0`
      tactic =>
        have hbarF : f64IsFinite barC = true := (f64IsFinite_iff_expMask barC).mpr (by assumption)
        have hrhoF : f64IsFinite rhoJ = true := (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
        have hbF : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hrhoPos : 0 < f64ValRat rhoJ := (fcmpLeaf_gt_zero_iff hrhoF).mp (by assumption)
        have hbNN : 0 ≤ f64ValRat b := (fcmpLeaf_ge_zero_iff hbF).mp (by assumption)
        have hbarLe : f64ValRat barC ≤ 0 := (fcmpLeaf_le_zero_iff hbarF).mp (by assumption)
        refine hQ 0#64 (fun _ => ⟨hbarF, hrhoF, hrhoPos, hbF, hbNN, fun c x hc hx0 _ => ?_⟩)
          (fun ρMin M_ρ M_β M_bar _ _ _ hρMinPos _ hrhoLo hrhoHi _ _ hbHi _ hbarAbs _ => ?_)
        · rw [f64ValRat_zero]
          have h1 : c * x ≤ 0 := by
            have := Rat.mul_nonneg (by grind : 0 ≤ -c) hx0; grind
          have h2 : 0 ≤ (f64ValRat rhoJ / 2) * ratSq x :=
            Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt hrhoPos) (by decide)) (ratSq_nonneg x)
          grind
        · have hMρNN : 0 ≤ M_ρ := by grind
          have hMβNN : 0 ≤ M_β := by grind
          have hMbarNN : 0 ≤ M_bar := Rat.le_trans (rat_abs_nonneg _) hbarAbs
          refine ⟨f64IsFinite_zero, by rw [f64ValRat_zero]; exact Rat.le_refl, ?_⟩
          rw [f64ValRat_zero]; unfold l0HalfConjExact
          simp only [hbarLe, true_or, ↓reduceIte]
          have hbdy : 0 ≤ ratSq (4 * u64 * (M_ρ * M_β) + 4 * eta64) / (2 * ρMin) :=
            rat_div_nonneg (ratSq_nonneg _) (by grind)
          have hlin : 0 ≤ M_bar * M_β + (1 / 2) * M_ρ * ratSq M_β := by
            have := Rat.mul_nonneg hMbarNN hMβNN
            have := Rat.mul_nonneg hMρNN (ratSq_nonneg M_β); grind
          have hend : 0 ≤ 32 * u64 * (M_bar * M_β + (1 / 2) * M_ρ * ratSq M_β) +
              (32 + 4 * M_ρ) * eta64 := by
            have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 32 * u64) hlin
            have := Rat.mul_nonneg (by grind : 0 ≤ 32 + 4 * M_ρ) (Rat.le_of_lt eta64_pos); grind
          have hint : 0 ≤ 32 * u64 *
              (ratSq (M_ρ * M_β + 4 * u64 * (M_ρ * M_β) + 4 * eta64) / ρMin) +
              (32 + 4 / ρMin) * eta64 := by
            have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 32 * u64)
              (rat_div_nonneg
                (ratSq_nonneg (M_ρ * M_β + 4 * u64 * (M_ρ * M_β) + 4 * eta64)) hρMinPos)
            have := Rat.mul_nonneg
              (by have := rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hρMinPos
                  grind : 0 ≤ 32 + 4 / ρMin)
              (Rat.le_of_lt eta64_pos)
            grind
          grind
    · -- Goal 1: `b == 0.0` -> `0.0`
      tactic =>
        have hbarF : f64IsFinite barC = true := (f64IsFinite_iff_expMask barC).mpr (by assumption)
        have hrhoF : f64IsFinite rhoJ = true := (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
        have hbF : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hrhoPos : 0 < f64ValRat rhoJ := (fcmpLeaf_gt_zero_iff hrhoF).mp (by assumption)
        have hbNN : 0 ≤ f64ValRat b := (fcmpLeaf_ge_zero_iff hbF).mp (by assumption)
        have hbEq0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hbF).mp (by assumption)
        refine hQ 0#64 (fun _ => ⟨hbarF, hrhoF, hrhoPos, hbF, hbNN, fun c x _ hx0 hxb => ?_⟩)
          (fun ρMin M_ρ M_β M_bar _ _ _ hρMinPos _ hrhoLo hrhoHi _ _ hbHi _ hbarAbs _ => ?_)
        · have hxEq : x = 0 := by grind
          rw [hxEq, f64ValRat_zero]; unfold ratSq; grind
        · have hMρNN : 0 ≤ M_ρ := by grind
          have hMβNN : 0 ≤ M_β := by grind
          have hMbarNN : 0 ≤ M_bar := Rat.le_trans (rat_abs_nonneg _) hbarAbs
          refine ⟨f64IsFinite_zero, by rw [f64ValRat_zero]; exact Rat.le_refl, ?_⟩
          rw [f64ValRat_zero]; unfold l0HalfConjExact
          simp only [hbEq0, or_true, ↓reduceIte]
          have hbdy : 0 ≤ ratSq (4 * u64 * (M_ρ * M_β) + 4 * eta64) / (2 * ρMin) :=
            rat_div_nonneg (ratSq_nonneg _) (by grind)
          have hlin : 0 ≤ M_bar * M_β + (1 / 2) * M_ρ * ratSq M_β := by
            have := Rat.mul_nonneg hMbarNN hMβNN
            have := Rat.mul_nonneg hMρNN (ratSq_nonneg M_β); grind
          have hend : 0 ≤ 32 * u64 * (M_bar * M_β + (1 / 2) * M_ρ * ratSq M_β) +
              (32 + 4 * M_ρ) * eta64 := by
            have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 32 * u64) hlin
            have := Rat.mul_nonneg (by grind : 0 ≤ 32 + 4 * M_ρ) (Rat.le_of_lt eta64_pos); grind
          have hint : 0 ≤ 32 * u64 *
              (ratSq (M_ρ * M_β + 4 * u64 * (M_ρ * M_β) + 4 * eta64) / ρMin) +
              (32 + 4 / ρMin) * eta64 := by
            have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 32 * u64)
              (rat_div_nonneg
                (ratSq_nonneg (M_ρ * M_β + 4 * u64 * (M_ρ * M_β) + 4 * eta64)) hρMinPos)
            have := Rat.mul_nonneg
              (by have := rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hρMinPos
                  grind : 0 ≤ 32 + 4 / ρMin)
              (Rat.le_of_lt eta64_pos)
            grind
          grind
    · -- Goal 2: Main body (`bar_c > 0 && b > 0`): `rb_hi = f64_next_up(rho_j * b)`
      fcall hUp
      fsteps
      · -- Branch 1: `iv_is_finite(rb_hi) && bar_c >= rb_hi`
        fcall hUp
        fsteps
        fcall hDn
        fsteps
        fcall hDn
        fsteps
        fcall hDn
        fsteps
        fcall hUp
        fsteps
        tactic =>
          have hbarF : f64IsFinite barC = true := (f64IsFinite_iff_expMask barC).mpr (by assumption)
          have hrhoF : f64IsFinite rhoJ = true := (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
          have hbF : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
          have hrhoPos : 0 < f64ValRat rhoJ := (fcmpLeaf_gt_zero_iff hrhoF).mp (by assumption)
          have hbNN : 0 ≤ f64ValRat b := (fcmpLeaf_ge_zero_iff hbF).mp (by assumption)
          have hbarPos : 0 < f64ValRat barC := Classical.byContradiction fun h => by
            have hleF : fcmpLeaf .le .d barC 0#64 = false := by assumption
            have htrue := (fcmpLeaf_le_zero_iff hbarF).mpr (by grind)
            rw [htrue] at hleF; cases hleF
          have hbPos : 0 < f64ValRat b := Classical.byContradiction fun h => by
            have heqF : fcmpLeaf .eq .d b 0#64 = false := by assumption
            have htrue := (fcmpLeaf_eq_zero_iff hbF).mpr (by grind)
            rw [htrue] at heqF; cases heqF
          have hrbF : f64IsFinite (ivNextUp _) = true :=
            (f64IsFinite_iff_expMask _).mpr (by assumption)
          have hbarGeRb : f64ValRat (ivNextUp _) ≤ f64ValRat barC :=
            (fcmpLeaf_eq_rat_ge hbarF hrbF).mp (by assumption)
          have hrbGe : f64ValRat rhoJ * f64ValRat b ≤ f64ValRat (ivNextUp _) :=
            sound_nextUp_fmul hrhoF hbF (by assumption) hrbF
          refine hQ _ (fun hOutF => ⟨hbarF, hrhoF, hrhoPos, hbF, hbNN, fun c x hc hx0 hxb => ?_⟩)
            (fun ρMin M_ρ M_β M_bar _ _ _ hρMinPos _
                hrhoLo hrhoHi hMρB _ hbHi hMβB hbarAbs hMbarB => ?_)
          · -- Soundness of endpoint branch
            have hSubF :=
              f64IsFinite_operands_of_nextUp_sub (by assumption) hOutF
                (ivNextUp_ne_ninf _) (ivNextDn_ne_pinf _)
            have hlinF := hSubF.1
            have hqF := hSubF.2
            have hrb2F :=
              f64IsFinite_rhs_of_nextDn_pos_mul f64IsFinite_half
                (by rw [f64ValRat_half]; grind) (by assumption) hqF (ivNextDn_ne_pinf _)
            have hb2F :=
              f64IsFinite_rhs_of_nextDn_pos_mul hrhoF hrhoPos
                (by assumption) hrb2F (ivNextDn_ne_pinf _)
            have hlinGe := sound_nextUp_fmul hbarF hbF (by assumption) hlinF
            have hb2Le := sound_nextDn_fmul hbF hbF (by assumption) hb2F
            have hrb2Le := sound_nextDn_fmul hrhoF hb2F (by assumption) hrb2F
            have hqLe := sound_nextDn_fmul f64IsFinite_half hrb2F (by assumption) hqF
            rw [f64ValRat_half] at hqLe
            have houtGe := sound_nextUp_fsub hlinF hqF (by assumption) hOutF
            have hqLeExact : _ ≤ (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) :=
              Rat.le_trans hqLe (by
                have h1 := Rat.mul_le_mul_of_nonneg_left hb2Le (Rat.le_of_lt hrhoPos)
                unfold ratSq; grind)
            have hEnd := half_conj_end_ineq hrhoPos hc (Rat.le_trans hrbGe hbarGeRb) hx0 hxb
            grind
          · -- Tightness of endpoint branch via `half_conj_end_tight`
            have hT := half_conj_end_tight hbarF hrhoF hbF hbarPos hrhoPos hrhoHi hMρB hbPos
              hbHi hMβB hbarAbs hMbarB (Rat.le_trans hrbGe hbarGeRb)
              (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            have hbdy : 0 ≤ ratSq (4 * u64 * (M_ρ * M_β) + 4 * eta64) / (2 * ρMin) :=
              rat_div_nonneg (ratSq_nonneg _) (by grind)
            have hint : 0 ≤ 32 * u64 *
                (ratSq (M_ρ * M_β + 4 * u64 * (M_ρ * M_β) + 4 * eta64) / ρMin) +
                (32 + 4 / ρMin) * eta64 := by
              have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 32 * u64)
                (rat_div_nonneg
                  (ratSq_nonneg (M_ρ * M_β + 4 * u64 * (M_ρ * M_β) + 4 * eta64)) hρMinPos)
              have := Rat.mul_nonneg
                (by have := rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hρMinPos
                    grind : 0 ≤ 32 + 4 / ρMin)
                (Rat.le_of_lt eta64_pos)
              grind
            exact ⟨hT.1, hT.2.1, by grind⟩
      -- Branch 2a/2b (`bar_c < rb_hi` or `!iv_is_finite(rb_hi)`): `two_rho_lo`
      all_goals
          fcall hDn
          fsteps
          · -- Valid interior branch: `c2_hi = f64_next_up(bar_c^2)`, `c2_hi / two_rho_lo`
            fcall hUp
            fsteps
            fcall hUp
            fsteps
            tactic =>
              have hbarF : f64IsFinite barC = true :=
                (f64IsFinite_iff_expMask barC).mpr (by assumption)
              have hrhoF : f64IsFinite rhoJ = true :=
                (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
              have hbF : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
              have hrhoPos : 0 < f64ValRat rhoJ := (fcmpLeaf_gt_zero_iff hrhoF).mp (by assumption)
              have hbNN : 0 ≤ f64ValRat b := (fcmpLeaf_ge_zero_iff hbF).mp (by assumption)
              have hbarPos : 0 < f64ValRat barC := Classical.byContradiction fun h => by
                have hleF : fcmpLeaf .le .d barC 0#64 = false := by assumption
                have htrue := (fcmpLeaf_le_zero_iff hbarF).mpr (by grind)
                rw [htrue] at hleF; cases hleF
              have hbPos : 0 < f64ValRat b := Classical.byContradiction fun h => by
                have heqF : fcmpLeaf .eq .d b 0#64 = false := by assumption
                have htrue := (fcmpLeaf_eq_zero_iff hbF).mpr (by grind)
                rw [htrue] at heqF; cases heqF
              have h2rF : f64IsFinite (ivNextDn _) = true :=
                (f64IsFinite_iff_expMask _).mpr (by assumption)
              have h2rPos : 0 < f64ValRat (ivNextDn _) :=
                (fcmpLeaf_gt_zero_iff h2rF).mp (by assumption)
              refine hQ _ (fun hOutF => ⟨hbarF, hrhoF, hrhoPos, hbF, hbNN, fun c x hc hx0 _ => ?_⟩)
                (fun ρMin M_ρ M_β M_bar _ _ _ hρMinPos hρMin200
                    hrhoLo hrhoHi hMρB _ hbHi hMβB hbarAbs _ => ?_)
              · -- Soundness of interior branch
                have hc2F :=
                  f64IsFinite_lhs_of_nextUp_pos_div h2rF h2rPos
                    (by assumption) hOutF (ivNextUp_ne_ninf _)
                have hc2Ge := sound_nextUp_fmul hbarF hbarF (by assumption) hc2F
                have h2rLe := sound_nextDn_fmul f64IsFinite_two hrhoF (by assumption) h2rF
                rw [f64ValRat_two] at h2rLe
                have houtGe := sound_nextUp_fdiv hc2F h2rF (by grind) (by assumption) hOutF
                have h1 := rat_div_le_div_of_nonneg_right hc2Ge (by grind : 0 < 2 * f64ValRat rhoJ)
                have hinv := rat_one_div_le_one_div h2rPos h2rLe
                have hc2NN := Rat.le_trans (Rat.mul_nonneg (Rat.le_of_lt hbarPos)
                  (Rat.le_of_lt hbarPos)) hc2Ge
                have h2 := Rat.mul_le_mul_of_nonneg_left hinv hc2NN
                have hqGe : ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) ≤ _ :=
                  Rat.le_trans h1 (by
                    have heq : ∀ u v : Rat, u * (1 / v) = u / v := fun u v => by
                      rw [Rat.div_def, Rat.div_def, Rat.one_mul]
                    rw [heq, heq] at h2; exact h2)
                have hQuad := half_conj_quad_ineq hrhoPos hc hx0
                exact Rat.le_trans hQuad (Rat.le_trans hqGe houtGe)
              · -- Tightness of interior branch via `half_conj_int_tight`
                have hrbBd : (f64ValRat rhoJ * f64ValRat b).abs ≤ pow2Z 400 := by
                  rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg (Rat.le_of_lt hrhoPos) hbNN)]
                  exact pow2Z_mul_le (Rat.le_of_lt hrhoPos) hbNN
                    (Rat.le_trans hrhoHi hMρB) (Rat.le_trans hbHi hMβB) (c := 400) (by omega)
                have hrbT :=
                  ivNextUp_fmul_tight hrhoF hbF (by assumption)
                    (Rat.le_trans hrbBd (pow2Z_le_of_le (by omega)))
                have hrbF := hrbT.1
                have hrbHi := hrbT.2.2
                rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg (Rat.le_of_lt hrhoPos) hbNN)] at hrbHi
                have hbarLtRbHi : f64ValRat barC ≤
                    f64ValRat rhoJ * f64ValRat b +
                      4 * u64 * (f64ValRat rhoJ * f64ValRat b) + 4 * eta64 :=
                  Classical.byContradiction fun hgt => by
                    have hge : _ ≤ f64ValRat barC := Rat.le_trans hrbHi (by grind)
                    have htrue := (fcmpLeaf_eq_rat_ge hbarF hrbF).mpr hge
                    have hfin := (f64IsFinite_iff_expMask _).mp hrbF
                    first
                    | exact hfin (by assumption)
                    | exact Bool.noConfusion (htrue.symm.trans (by assumption) : true = false)
                have hT := half_conj_int_tight hbarF hrhoF hbarPos hbPos hρMinPos hρMin200
                  hrhoLo hrhoHi hMρB hbHi hMβB hbarLtRbHi
                  (by assumption) (by assumption) (by assumption)
                have hMbarNN : 0 ≤ M_bar := Rat.le_trans (rat_abs_nonneg _) hbarAbs
                have hMρNN : 0 ≤ M_ρ := by grind
                have hMβNN : 0 ≤ M_β := by grind
                have hlin : 0 ≤ M_bar * M_β + (1 / 2) * M_ρ * ratSq M_β := by
                  have := Rat.mul_nonneg hMbarNN hMβNN
                  have := Rat.mul_nonneg hMρNN (ratSq_nonneg M_β); grind
                have hend : 0 ≤ 32 * u64 * (M_bar * M_β + (1 / 2) * M_ρ * ratSq M_β) +
                    (32 + 4 * M_ρ) * eta64 := by
                  have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 32 * u64) hlin
                  have := Rat.mul_nonneg (by grind : 0 ≤ 32 + 4 * M_ρ)
                    (Rat.le_of_lt eta64_pos); grind
                exact ⟨hT.2.2.1, hT.2.2.2.1, by grind⟩
          · -- `!(two_rho_lo > 0.0)` -> `iv_pinf()`
            tactic =>
              exact hPinfRet fun ρMin M_ρ M_β M_bar hbarF hrhoF hbF hρMinPos hρMin200
                  hrhoLo hrhoHi hMρB hbNN hbHi hMβB _ _ => by
                have h2rBd : (f64ValRat 0x4000000000000000#64 * f64ValRat rhoJ).abs ≤
                    pow2Z 201 := by
                  rw [f64ValRat_two, rat_abs_eq, ite_eq_left (by grind : 0 ≤ 2 * f64ValRat rhoJ)]
                  exact pow2Z_two_mul_le (Rat.le_trans hrhoHi hMρB) (c := 201) (by omega)
                have h2rT := ivNextDn_fmul_tight f64IsFinite_two hrhoF (by assumption)
                  (Rat.le_trans h2rBd (pow2Z_le_of_le (by omega)))
                have h2rF := h2rT.1
                have h2rLo := h2rT.2.2
                rw [f64ValRat_two, rat_abs_eq,
                  ite_eq_left (by grind : 0 ≤ 2 * f64ValRat rhoJ)] at h2rLo
                have h4e : 4 * eta64 ≤ u64 * (2 * f64ValRat rhoJ) := by
                  rw [four_eta64_eq]
                  have hb : pow2Z (-253) ≤ u64 * (2 * f64ValRat rhoJ) := by
                    have h1 : pow2Z (-253) = u64 * pow2Z (-200) := by
                      unfold u64; rw [← pow2Z_add]; rfl
                    rw [h1]
                    exact Rat.mul_le_mul_of_nonneg_left
                      (by grind : pow2Z (-200) ≤ 2 * f64ValRat rhoJ)
                      (Rat.le_of_lt u64_pos)
                  exact Rat.le_trans (pow2Z_le_of_le (show (-1073 : Int) ≤ -253 by omega)) hb
                have h5u : 5 * u64 ≤ 1 / 4 := by
                  have := four_u64_eq
                  exact Rat.le_trans (show 5 * u64 ≤ pow2Z (-50) by
                    have : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
                    have := u64_pos; grind)
                    (Rat.le_trans (pow2Z_le_of_le (show (-50 : Int) ≤ -2 by omega))
                      (by rw [pow2Z_neg2_eq]; exact Rat.le_refl : pow2Z (-2) ≤ 1 / 4))
                have hpos : (0 : Rat) < _ :=
                  rat_lt_of_lt_of_le (by
                    have hm := Rat.mul_le_mul_of_nonneg_right
                      (show (1 / 2 : Rat) ≤ 1 - 5 * u64 by grind)
                      (by grind : 0 ≤ 2 * f64ValRat rhoJ)
                    grind : 0 < 2 * f64ValRat rhoJ -
                      (4 * u64 * (2 * f64ValRat rhoJ) + 4 * eta64)) h2rLo
                have hgt := (fcmpLeaf_gt_zero_iff h2rF).mpr hpos
                exact Bool.noConfusion (hgt.symm.trans (by assumption) : true = false)
          · -- `!iv_is_finite(two_rho_lo)` -> `iv_pinf()`
            tactic =>
              exact hPinfRet fun ρMin M_ρ M_β M_bar hbarF hrhoF hbF hρMinPos hρMin200
                  hrhoLo hrhoHi hMρB hbNN hbHi hMβB _ _ => by
                have h2rBd : (f64ValRat 0x4000000000000000#64 * f64ValRat rhoJ).abs ≤
                    pow2Z 201 := by
                  rw [f64ValRat_two, rat_abs_eq, ite_eq_left (by grind : 0 ≤ 2 * f64ValRat rhoJ)]
                  exact pow2Z_two_mul_le (Rat.le_trans hrhoHi hMρB) (c := 201) (by omega)
                have h2rT := ivNextDn_fmul_tight f64IsFinite_two hrhoF (by assumption)
                  (Rat.le_trans h2rBd (pow2Z_le_of_le (by omega)))
                exact ((f64IsFinite_iff_expMask _).mp h2rT.1) (by assumption)
    · -- Goal 3: `!(b >= 0.0)` -> `iv_pinf()`
      tactic =>
        exact hPinfRet fun _ _ _ _ _ _ hbF _ _ _ _ _ hbNN _ _ _ _ => by
          have hge := (fcmpLeaf_ge_zero_iff hbF).mpr hbNN
          have hgeF : fcmpLeaf .ge .d b 0#64 = false := by assumption
          rw [hge] at hgeF; cases hgeF
    · -- Goal 4: `!iv_is_finite(b)` -> `iv_pinf()`
      tactic =>
        exact hPinfRet fun _ _ _ _ _ _ hbF _ _ _ _ _ _ _ _ _ _ =>
          ((f64IsFinite_iff_expMask b).mp hbF) (by assumption)
    · -- Goal 5: `!(rho_j > 0.0)` -> `iv_pinf()`
      tactic =>
        exact hPinfRet fun _ _ _ _ _ hrhoF _ hρMinPos _ hrhoLo _ _ _ _ _ _ _ => by
          have hgt := (fcmpLeaf_gt_zero_iff hrhoF).mpr (by grind)
          have hgtF : fcmpLeaf .gt .d rhoJ 0#64 = false := by assumption
          rw [hgt] at hgtF; cases hgtF
    · -- Goal 6: `!iv_is_finite(rho_j)` -> `iv_pinf()`
      tactic =>
        exact hPinfRet fun _ _ _ _ _ hrhoF _ _ _ _ _ _ _ _ _ _ _ =>
          ((f64IsFinite_iff_expMask rhoJ).mp hrhoF) (by assumption)
    · -- Goal 7: `!iv_is_finite(bar_c)` -> `iv_pinf()`
      tactic =>
        exact hPinfRet fun _ _ _ _ hbarF _ _ _ _ _ _ _ _ _ _ _ _ =>
          ((f64IsFinite_iff_expMask barC).mp hbarF) (by assumption)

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
